import Mathlib

namespace Erdos738

/-
# Erdős Problem 738

If $G$ has infinite chromatic number and is triangle-free (contains no $K_3$) then must $G$ contain
every tree as an induced subgraph?

The answer is **yes** for every finite tree. `erdos_738` deduces it from the Gyárfás--Sumner
conjecture, which is proved here for finite graphs, by a compactness argument.

The proof of the Gyárfás--Sumner conjecture was formalised by Jędrzej Hodor, Freddie Illingworth,
Piotr Micek and Raphael Steiner in `RaphaelSteiner21/gyarfas-sumner`, and the step to infinite
graphs by Hong Haomiao in `dumbjack/erdos-738-lean` (`Erdos738Bridge.lean`). The 69 modules forming
its import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. The statement of `erdos_738`, upstream the definition `Target`, is written out. A local
variable was renamed because its name is reserved when all of Mathlib is imported. One time limit is
raised. No mathematical content is changed.

Declarations that `erdos_738` does not depend on have been removed.
-/
/-! ### Upstream module `Targets.lean` -/

/-! ### Upstream module `GSProof/GS.lean` -/

/-! Definitions and reductions for Gyarfas-Sumner-simplified.pdf.
The propositions below are targets. There is no assumption that they hold.
The Registry and ByFunction definitions reproduce the mathematical statement in
google-deepmind/formal-conjectures at d8d031d4998c78575159ccab9a7a9e95ce043883
(FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean, Apache 2.0,
Copyright 2026 The Formal Conjectures Authors). -/
namespace GS
open _root_.SimpleGraph

def Bound {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.cliqueNum ≤ k → ¬ Nonempty (T ↪g G) → G.Colorable c

def Paper : Prop :=
  ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ∀ k : ℕ, 0 < k → Bound T k

def ByFunction {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

def Registry : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → ∃ f : ℕ → ℕ, ByFunction T f

theorem compatibility : Paper ↔ Registry := by
  classical
  constructor
  · intro hp W _ _ T _ ht
    have hb := fun n : ℕ => hp T ht (n+1) (Nat.succ_pos n)
    refine ⟨fun n => Classical.choose (hb n), ?_⟩
    intro V _ _ G _ hG
    exact (Classical.choose_spec (hb G.cliqueNum) G (Nat.le_succ _) hG).chromaticNumber_le
  · intro hr W _ T ht k _
    let := Fintype.ofFinite W
    obtain ⟨f,hf⟩ := hr T ht
    refine ⟨(Finset.range (k+1)).sup f, ?_⟩
    intro V _ G hk hG
    let := Fintype.ofFinite V
    exact (chromaticNumber_le_iff_colorable.mp (hf G hG)).mono
      (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem clique_iff {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.cliqueNum ≤ k ↔ G.CliqueFree (k+1) := by
  constructor
  · intro h s hs
    have hle := IsClique.card_le_cliqueNum (tc := hs.isClique)
    rw [hs.card_eq] at hle
    exact Nat.not_succ_le_self k (hle.trans h)
  · intro h
    by_contra! hlt
    obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
    exact h.mono hlt s hs

/-- Clique threshold and high chromatic number version, including forbidden K₁. -/
def Forcing : Prop :=
  ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
    ∀ t : ℕ, 0 < t → ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.CliqueFree t → ¬ G.Colorable c → T ⊴ G

theorem forcing_iff : Forcing ↔ Paper := by
  classical
  constructor
  · intro h W _ T ht k _
    obtain ⟨c,hc⟩ := h T ht (k+1) (Nat.succ_pos _)
    exact ⟨c, fun G hk hf => by_contra fun hn => hf (hc G ((clique_iff G k).mp hk) hn)⟩
  · intro h W _ T ht t hpos
    obtain ⟨c,hc⟩ := h T ht t hpos
    refine ⟨c, ?_⟩
    intro V _ G hf hn
    exact by_contra fun he => hn (hc G ((clique_iff G t).mpr (hf.mono (Nat.le_succ t))) he)

/- Page 1. Children are prepended, so the root has address []. -/
abbrev Addr (d h : ℕ) := {l : List (Fin d) // l.length ≤ h}

def Full (d h : ℕ) : SimpleGraph (Addr d h) where
  Adj x y := (∃ a, x.val = a :: y.val) ∨ (∃ a, y.val = a :: x.val)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro x hx
    rcases hx with ⟨a,e⟩ | ⟨a,e⟩ <;>
      have h := congrArg List.length e <;> simp at h

section Paths
variable {W : Type} {T : SimpleGraph W} {r x y : W}

theorem sameHead (p : T.Walk x r) (q : T.Walk y r) (e : p.support = q.support) :
    x = y := by
  cases p <;> cases q <;> simp at e <;> simp_all

theorem stepAdj (p : T.Walk x r) (q : T.Walk y r) (a : W)
    (e : p.support = a :: q.support) : T.Adj x y := by
  cases p with
  | nil => simp at e
  | cons h t =>
    have he := sameHead t q (List.cons.inj e).2
    exact he ▸ h

theorem adjStep (ht : T.IsTree) (p : T.Walk x r) (q : T.Walk y r)
    (hp : p.IsPath) (hq : q.IsPath) (h : T.Adj x y) :
    p.support = x :: q.support ∨ q.support = y :: p.support := by
  by_cases hy : y ∈ p.support
  · left
    have he := ht.isAcyclic.eq_snd_of_adj_start hp h hy
    cases p with
    | nil => exact (h.ne (by simpa using he.symm)).elim
    | @cons _ z _ hx t =>
      have hz : y = z := by simpa using he
      subst z
      have et := (ht.existsUnique_path _ _).unique
        ((Walk.cons_isPath_iff _ _).mp hp).1 hq
      rw [Walk.support_cons, et]
  · right
    have eq := (ht.existsUnique_path _ _).unique hq (hp.cons (h := h.symm) hy)
    rw [eq, Walk.support_cons]

theorem universal [Fintype W] (ht : T.IsTree) {d : ℕ} (f : W ↪ Fin d) :
    T ⊴ Full d (Fintype.card W) := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  choose p hp using fun x => ht.connected.exists_isPath x r
  let g : W → Addr d (Fintype.card W) := fun x =>
    ⟨(p x).support.map f, by
      rw [List.length_map]
      exact (hp x).support_nodup.length_le_card⟩
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro x y e
    exact sameHead _ _ (List.map_injective_iff.mpr f.injective (congrArg Subtype.val e) :
      (p x).support = (p y).support)
  · intro x y
    change ((∃ a, (p x).support.map f = a :: (p y).support.map f) ∨
      (∃ a, (p y).support.map f = a :: (p x).support.map f)) ↔ T.Adj x y
    have reflect : ∀ x y a, (p x).support.map f = a :: (p y).support.map f →
        T.Adj x y := by
      intro u v a e
      obtain ⟨b,l,el⟩ := List.exists_cons_of_ne_nil (p u).support_ne_nil
      rw [el,List.map_cons] at e
      have et := List.map_injective_iff.mpr f.injective (List.cons.inj e).2
      exact stepAdj _ _ b (by rw [el, et] : (p u).support = b :: (p v).support)
    constructor
    · rintro (⟨a,e⟩ | ⟨a,e⟩)
      · exact reflect x y a e
      · exact (reflect y x a e).symm
    · intro h
      rcases adjStep ht _ _ (hp x) (hp y) h with e | e
      · exact Or.inl ⟨f x, by rw [e,List.map_cons]⟩
      · exact Or.inr ⟨f y, by rw [e,List.map_cons]⟩
end Paths

/-- The two interlocking inductions on page 3. -/
theorem heights (V C : ℕ → Prop) (v0 : V 0) (v1 : V 1) (c0 : C 0)
    (c1 : V 1 → C 0 → C 1)
    (vertex : ∀ h, C (h+1) → V (h+2))
    (cover : ∀ h, V (h+2) → V h → C (h+1) → C h → C (h+2)) :
    ∀ h, V h ∧ C h := by
  suffices ∀ h, (V h ∧ C h) ∧ (V (h+1) ∧ C (h+1)) from fun h => (this h).1
  intro h
  induction h with
  | zero => exact ⟨⟨v0,c0⟩,v1,c1 v1 c0⟩
  | succ h ih =>
    have v := vertex h ih.2.2
    exact ⟨ih.2,v,cover h v ih.1.1 ih.2.2 ih.1.2⟩

/-- Observation 4. The inputs can have different vertex and symbol types.
The output bound is uniform. Even monotonicity of the size is unnecessary. -/
theorem eraseCommon {I : Type*} {X A : I → Type}
    (L : ∀ i, X i → Finset (A i)) (μ : ∀ i, Set (X i) → ℕ)
    (zero : ∀ i, μ i ∅ = 0) (r : ℕ) (width : ∀ i x, (L i x).card ≤ r)
    (large : ∀ n, ∃ i, n < μ i Set.univ) :
    ∃ b : ℕ, ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
      n < μ i U ∧ (∀ x ∈ U, D ⊆ L i x) ∧
      ∀ a ∉ D, μ i {x | x ∈ U ∧ a ∈ L i x} ≤ b := by
  classical
  let P := fun j : ℕ => ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
    n < μ i U ∧ (∀ x ∈ U, D ⊆ L i x) ∧ D.card = j
  have p0 : P 0 := by
    intro n
    obtain ⟨i,hi⟩ := large n
    exact ⟨i,Set.univ,∅,hi,fun _ _ => Finset.empty_subset _,rfl⟩
  have bounded : ∀ j, P j → j ≤ r := by
    intro j hj
    obtain ⟨i,U,D,hu,hd,rfl⟩ := hj 0
    have hu' : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,zero] at hu; exact Nat.lt_irrefl _ hu)
    obtain ⟨x,hx⟩ := hu'
    exact (Finset.card_le_card (hd x hx)).trans (width i x)
  obtain ⟨j,pj,pnext⟩ : ∃ j, P j ∧ ¬ P (j+1) := by
    by_contra! h
    have all : ∀ j, P j := fun j => Nat.rec p0 h j
    exact Nat.not_succ_le_self r (bounded _ (all (r+1)))
  by_contra! bad
  apply pnext
  intro b
  obtain ⟨n,hn⟩ := bad b
  obtain ⟨i,U,D,hu,hd,hj⟩ := pj n
  obtain ⟨a,ha,hm⟩ := hn i U D hu hd
  refine ⟨i,{x | x ∈ U ∧ a ∈ L i x},insert a D,hm,?_,by rw [Finset.card_insert_of_notMem ha,hj]⟩
  exact fun x hx => Finset.insert_subset hx.2 (hd x hx.1)

/- Observation 5. Use the preorder of restrictions. out x b is the maximum
output size at parameter at most b, or zero if none. -/
section Selection
variable {I : Type} [Preorder I]

def LargeClosed (size : I → ℕ) (S : Set I) : Prop :=
  (∀ n, ∃ x ∈ S, n < size x) ∧ ∀ ⦃x y⦄, x ∈ S → y ≤ x → y ∈ S

def Unavoidable (size : I → ℕ) (S : Set I) (out : I → ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ m, ∃ n, ∀ x ∈ S, n < size x → m < out x b

theorem selection (size : I → ℕ) (out : I → ℕ → ℕ)
    (restrict : ∀ {x y}, x ≤ y → ∀ b, out x b ≤ out y b)
    (large : ∀ n, ∃ x, n < size x)
    (supply : ∀ S, LargeClosed size S → ∃ b, ∀ m, ∃ x ∈ S, m < out x b) :
    ∃ S, LargeClosed size S ∧ ∃ b, Unavoidable size S out b := by
  classical
  by_contra! bad
  let Family := {S : Set I // LargeClosed size S}
  have step (b : ℕ) (S : Family) :
      ∃ R : Family, R.val ⊆ S.val ∧ ∃ m, ∀ x ∈ R.val, out x b ≤ m := by
    have h := bad S.val S.property b
    unfold Unavoidable at h
    push Not at h
    obtain ⟨m,hm⟩ := h
    let R := {x | x ∈ S.val ∧ out x b ≤ m}
    have hr : LargeClosed size R := by
      constructor
      · intro n
        obtain ⟨x,hx,hn,ho⟩ := hm n
        exact ⟨x,⟨hx,ho⟩,hn⟩
      · intro x y hx hy
        exact ⟨S.property.2 hx.1 hy, (restrict hy b).trans hx.2⟩
    exact ⟨⟨R,hr⟩, fun _ hx => hx.1,m,fun _ hx => hx.2⟩
  let first : Family := ⟨Set.univ,fun n => by
    obtain ⟨x,hx⟩ := large n
    exact ⟨x,Set.mem_univ _,hx⟩,fun _ _ _ _ => Set.mem_univ _⟩
  let S : ℕ → Family := Nat.rec first (fun b s => (step b s).choose)
  have down (n : ℕ) : (S (n+1)).val ⊆ (S n).val := (step n (S n)).choose_spec.1
  have nested : Antitone (fun n => (S n).val) := antitone_nat_of_succ_le down
  choose x hx hsize using fun n => (S n).property.1 n
  let D := {y | ∃ n, y ≤ x n}
  have hd : LargeClosed size D := by
    refine ⟨fun n => ⟨x n,⟨n,le_rfl⟩,hsize n⟩,?_⟩
    rintro y z ⟨n,hn⟩ hzy
    exact ⟨n,hzy.trans hn⟩
  obtain ⟨b,hb⟩ := supply D hd
  obtain ⟨m,hm⟩ : ∃ m, ∀ y ∈ (S (b+1)).val, out y b ≤ m := (step b (S b)).choose_spec.2
  let M := (Finset.range (b+1)).sup (fun n => out (x n) b)
  obtain ⟨y,⟨n,hn⟩,hy⟩ := hb (max m M)
  apply hy.not_ge
  apply (restrict hn b).trans
  by_cases he : n < b+1
  · exact le_max_of_le_right (Finset.le_sup (f := fun j => out (x j) b)
      (Finset.mem_range.mpr he))
  · exact le_max_of_le_left (hm _ (nested (le_of_not_gt he) (hx n)))
end Selection

/- Chromatic size on vertex subsets. A total function is convenient on the empty set. -/
section Size
variable {V : Type} (G : SimpleGraph V)
def Paint (S : Set V) (n : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ S, f x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

theorem paint_iff (S : Set V) (n : ℕ) :
    Paint G S n ↔ (G.induce S).Colorable n := by
  classical
  constructor
  · rintro ⟨f,h,p⟩
    exact ⟨Coloring.mk (fun x => ⟨f x, h x x.property⟩) fun {x y} e eq =>
      p x x.property y y.property e (congrArg Fin.val eq)⟩
  · rintro ⟨c⟩
    refine ⟨fun x => if h : x ∈ S then (c ⟨x,h⟩).val else 0,?_,?_⟩
    · intro x hx; simp [hx]
    · intro x hx y hy e
      simp only [dite_eq_left hx,dite_eq_left hy]
      exact fun eq => c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e) (Fin.ext eq)

theorem paintUnion {S U : Set V} {n m : ℕ} (p : Paint G S n) (q : Paint G U m) :
    Paint G (S ∪ U) (n+m) := by
  classical
  obtain ⟨f,hf,pf⟩ := p
  obtain ⟨g,hg,pg⟩ := q
  refine ⟨fun x => if x ∈ S then f x else n + g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact lt_of_lt_of_le (hf _ ‹_›) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (hg x (hx.resolve_left ‹_›)) n
  · intro x hx y hy e
    dsimp only
    split <;> split
    · exact pf x ‹_› y ‹_› e
    · exact ne_of_lt (lt_of_lt_of_le (hf x ‹_›) (Nat.le_add_right _ _))
    · exact ne_of_gt (lt_of_lt_of_le (hf y ‹_›) (Nat.le_add_right _ _))
    · exact fun he => pg x (hx.resolve_left ‹_›) y (hy.resolve_left ‹_›) e (Nat.add_left_cancel he)

variable [Finite V]
theorem paintExists (S : Set V) : ∃ n, Paint G S n := by
  classical
  let := Fintype.ofFinite S
  exact ⟨_, (paint_iff G S _).mpr (colorable_of_fintype _)⟩

noncomputable def χ (S : Set V) : ℕ := by
  classical
  exact Nat.find (paintExists G S)

theorem chi_le (S : Set V) (n : ℕ) : χ G S ≤ n ↔ Paint G S n := by
  classical
  constructor
  · intro h
    obtain ⟨f,hf,pf⟩ := Nat.find_spec (paintExists G S)
    exact ⟨f,fun x hx => lt_of_lt_of_le (hf x hx) h,pf⟩
  · exact Nat.find_min' (paintExists G S)

theorem chi_zero : χ G ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((chi_le G _ _).mpr ⟨fun _ => 0,by simp,by simp⟩)

theorem chi_mono {S U : Set V} (h : S ⊆ U) : χ G S ≤ χ G U := by
  obtain ⟨f,hf,pf⟩ := (chi_le G U _).mp le_rfl
  exact (chi_le G _ _).mpr ⟨f,fun x hx => hf x (h hx),fun x hx y hy => pf x (h hx) y (h hy)⟩

theorem chi_union (S U : Set V) : χ G (S ∪ U) ≤ χ G S + χ G U :=
  (chi_le G _ _).mpr (paintUnion G ((chi_le G S _).mp le_rfl) ((chi_le G U _).mp le_rfl))

theorem chi_cover {A : Type} (D : Finset A) (S : A → Set V) (b : ℕ)
    (h : ∀ a ∈ D, χ G (S a) ≤ b) :
    χ G {x | ∃ a ∈ D, x ∈ S a} ≤ D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    refine le_trans (chi_mono G (U := {x | ∃ i ∈ D, x ∈ S i} ∪ S a) ?_)
      ((chi_union G _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩
end Size

section Star
variable {V A : Type} (G : SimpleGraph V) (L : V → Finset A)

def Star (x : V) (d : ℕ) : Prop :=
  ∃ y : Fin d → V, Function.Injective y ∧
    (∀ i, G.Adj x (y i) ∧ Disjoint (L x) (L (y i))) ∧
    ∀ i j, i ≠ j → ¬ G.Adj (y i) (y j) ∧ Disjoint (L (y i)) (L (y j))

/-- Greedy alternative in a single independent neighbourhood colour class. -/
theorem greedy (x : V) (U : Set V) (adj : ∀ y ∈ U, G.Adj x y)
    (indep : ∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z)
    (r : ℕ) (width : ∀ y, (L y).card ≤ r) (ne : ∀ y, (L y).Nonempty)
    (d : ℕ) (no : ¬ Star G L x d) :
    ∃ H : Finset A, H.card ≤ (d+1)*r ∧ ∀ y ∈ U, ¬ Disjoint H (L y) := by
  classical
  have aux (n : ℕ) (D : Finset A) :
      (∃ H : Finset A, H.card ≤ D.card + n*r ∧ ∀ y ∈ U, ¬ Disjoint H (L y)) ∨
      (∃ f : Fin n → V, (∀ i, f i ∈ U ∧ Disjoint D (L (f i))) ∧
        ∀ i j, i ≠ j → Disjoint (L (f i)) (L (f j))) := by
    induction n generalizing D with
    | zero => exact Or.inr ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      by_cases hit : ∀ y ∈ U, ¬ Disjoint D (L y)
      · exact Or.inl ⟨D,Nat.le_add_right _ _,hit⟩
      push Not at hit
      obtain ⟨y,hy,dy⟩ := hit
      rcases ih (D ∪ L y) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
      · left
        refine ⟨H,?_,hh⟩
        rw [Nat.succ_mul]
        have := Finset.card_union_le D (L y)
        have := width y
        omega
      · right
        simp only [Finset.disjoint_union_left] at hf
        refine ⟨Fin.cons y f,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact ⟨hy,dy⟩
          | succ i => exact ⟨(hf i).1,(hf i).2.1⟩
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases
          · exact (hij rfl).elim
          · exact (hf _).2.2
          · exact (hf _).2.2.symm
          · exact pf _ _ fun e => hij (congrArg Fin.succ e)
  rcases aux d (L x) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
  · exact ⟨H,by rw [Nat.succ_mul]; have := width x; omega,hh⟩
  · exfalso
    refine no ⟨f,?_,fun i => ⟨adj _ (hf i).1,(hf i).2⟩,
      fun i j ij => ⟨indep _ (hf i).1 _ (hf j).1,pf i j ij⟩⟩
    intro i j e
    by_contra h
    obtain ⟨a,ha⟩ := ne (f i)
    exact Finset.disjoint_left.mp (pf i j h) ha (e ▸ ha)

/-- A failure of the star assertion yields uniformly short hitting lists. -/
theorem hitting (r b d : ℕ) (width : ∀ y, (L y).card ≤ r)
    (ne : ∀ y, (L y).Nonempty) (localBound : ∀ x, Paint G {y | G.Adj x y} b)
    (no : ∀ x, ¬ Star G L x d) :
    ∃ H : V → Finset A, (∀ x, (H x).card ≤ b*((d+1)*r)) ∧
      ∀ x y, G.Adj x y → ¬ Disjoint (H x) (L y) := by
  classical
  suffices ∀ x, ∃ H : Finset A, H.card ≤ b*((d+1)*r) ∧
      ∀ y, G.Adj x y → ¬ Disjoint H (L y) by
    choose H hs hh using this
    exact ⟨H,hs,hh⟩
  intro x
  obtain ⟨c,hc,pc⟩ := localBound x
  let U := fun i : ℕ => {y | G.Adj x y ∧ c y = i}
  have h (i : ℕ) := greedy G L x (U i) (fun _ hy => hy.1)
    (fun y hy z hz e => pc y hy.1 z hz.1 e (hy.2.trans hz.2.symm)) r width ne d (no x)
  choose B hb hit using h
  refine ⟨(Finset.range b).biUnion B, ?_, ?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hb i)).trans
      (by simp))
  · intro y hy e
    exact hit (c y) y ⟨hy,rfl⟩ (Disjoint.mono_left
      (Finset.subset_biUnion_of_mem B (Finset.mem_range.mpr (hc y hy))) e)
end Star

/-- Lemma 3 as a proposition, restricted to a fixed forbidden graph. -/
def ListBound {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ r b : ℕ, ∃ c : ℕ, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
    ¬ T ⊴ G → (∀ x, (L x).card ≤ r) →
    (∀ a, χ G {x | a ∈ L x} ≤ b) →
    (∀ x y, G.Adj x y → ¬ Disjoint (L x) (L y)) → G.Colorable c

theorem restrictLists {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b : ℕ) (U : Set V) (L : V → Finset A)
    (width : ∀ x, (L x).card ≤ r)
    (traces : ∀ a, χ G {x | x ∈ U ∧ a ∈ L x} ≤ b)
    (hit : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ¬ Disjoint (L x) (L y)) :
    χ G U ≤ (lb r b).choose := by
  classical
  rw [chi_le, paint_iff]
  apply (lb r b).choose_spec (G.induce U) (fun x => L x.val)
  · intro he
    exact free (he.trans ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩)
  · exact fun x => width x
  · intro a
    obtain ⟨f,hf,pf⟩ := (chi_le G _ _).mp (traces a)
    exact (chi_le _ _ _).mpr ⟨fun x => f x,fun x hx => hf x ⟨x.property,hx⟩,
      fun x hx y hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩
  · exact fun x y => hit x x.property y y.property

/-- Page 4. Once short hitting lists have bounded traces after the erasure,
discard vertices whose original lists met the erased symbols. -/
theorem afterErasure {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b s t : ℕ) (L H : V → Finset A)
    (width : ∀ x, (L x).card ≤ r) (short : ∀ x, (H x).card ≤ s)
    (traces : ∀ a, χ G {x | a ∈ L x} ≤ b)
    (hits : ∀ x y, G.Adj x y → ¬ Disjoint (H x) (L y))
    (U : Set V) (D : Finset A) (common : ∀ x ∈ U, D ⊆ H x)
    (remTraces : ∀ a ∉ D, χ G {x | x ∈ U ∧ a ∈ H x} ≤ t) :
    χ G U ≤ (lb (s+r) (t+b)).choose + s*b := by
  classical
  by_cases empty : U = ∅
  · simp [empty,chi_zero]
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let B := {y | ∃ a ∈ D, a ∈ L y}
  have small : χ G B ≤ s*b := (chi_cover G D (fun a => {y | a ∈ L y}) b
    (fun a _ => traces a)).trans (Nat.mul_le_mul_right _ ((Finset.card_le_card
      (common x hx)).trans (short x)))
  refine (chi_mono G (show U ⊆ (U \ B) ∪ B from fun y hy =>
    or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩)).trans ((chi_union G _ _).trans
      (Nat.add_le_add ?_ small))
  apply restrictLists lb G free (s+r) (t+b) (U \ B) (fun y => (H y \ D) ∪ L y)
  · intro y
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (short y)) (width y))
  · intro a
    let P := {y | y ∈ U ∧ a ∈ H y \ D}
    have hp : χ G P ≤ t := by
      by_cases ha : a ∈ D
      · have ep : P = ∅ := by ext; simp [P,ha]
        simp [ep,chi_zero]
      · exact (chi_mono G (S := P) (U := {y | y ∈ U ∧ a ∈ H y}) fun y hy => ⟨hy.1,(Finset.mem_sdiff.mp hy.2).1⟩).trans (remTraces a ha)
    refine (chi_mono G (U := P ∪ {y | a ∈ L y}) ?_).trans
      ((chi_union G _ _).trans (Nat.add_le_add hp (traces a)))
    rintro y ⟨hy,he⟩
    exact (Finset.mem_union.mp he).imp_left fun hm => ⟨hy.1,hm⟩
  · intro y _ z hz e
    obtain ⟨a,ha,hz'⟩ := Finset.not_disjoint_iff.mp (hits y z e)
    exact Finset.not_disjoint_iff.mpr ⟨a,Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨ha,fun h => hz.2 ⟨a,h,hz'⟩⟩),Finset.mem_union_right _ hz'⟩

/-- V₁ in a family. If some inputs have no such star, their chromatic
numbers are uniformly bounded (apply this result to that subfamily). -/
theorem starFromLists {W : Type} {I : Type*} {T : SimpleGraph W} (lb : ListBound T)
    {V A : I → Type} [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i))
    (L : ∀ i, V i → Finset (A i)) (r b q d : ℕ)
    (free : ∀ i, ¬ T ⊴ G i)
    (width : ∀ i x, (L i x).card ≤ r) (ne : ∀ i x, (L i x).Nonempty)
    (traces : ∀ i a, χ (G i) {x | a ∈ L i x} ≤ b)
    (localBound : ∀ i x, Paint (G i) {y | (G i).Adj x y} q)
    (large : ∀ n, ∃ i, n < χ (G i) Set.univ) :
    ∃ i x, Star (G i) (L i) x d := by
  classical
  by_contra! no
  choose H short hits using fun i =>
    hitting (G i) (L i) r q d (width i) (ne i) (localBound i) (no i)
  let s := q*((d+1)*r)
  obtain ⟨t,ht⟩ := eraseCommon H (fun i => χ (G i)) (fun i => chi_zero _) s short large
  obtain ⟨i,U,D,hu,hd,hr⟩ := ht ((lb (s+r) (t+b)).choose + s*b)
  exact hu.not_ge (afterErasure lb (G i) (free i) r b s t (L i) (H i)
    (width i) (short i) (traces i) (hits i) U D hd hr)

/- Section 2. The class is a predicate on bundled finite graphs. -/
structure Graph where
  V : Type
  fin : Finite V
  G : SimpleGraph V

attribute [instance] Graph.fin

def Graph.sub (g : Graph) (S : Set g.V) : Graph := ⟨S,inferInstance,g.G.induce S⟩

def Many (F : Graph → Prop) := ∀ n, ∃ g, F g ∧ n < χ g.G Set.univ

structure Normal {W : Type} (T : SimpleGraph W) (k : ℕ) (F : Graph → Prop)
    (β : ℕ → ℕ) : Prop where
  many : Many F
  hereditary : ∀ g, F g → ∀ S, F (g.sub S)
  free : ∀ g, F g → ¬ T ⊴ g.G
  clique : ∀ g, F g → g.G.cliqueNum ≤ k
  sparse : ∀ g, F g → ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S ∧ 1 ≤ (S ∩ g.G.neighborSet x).ncard ∧
      (S ∩ g.G.neighborSet x).ncard ≤ t} ≤ β t

theorem localFromM {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (g : Graph) (hg : F g) (x : g.V) : Paint g.G {y | g.G.Adj x y} (β 1) := by
  apply (chi_le _ _ _).mp
  refine le_trans (chi_mono _ ?_) (a.sparse g hg {x} 1)
  intro y hy
  have h : g.G.Adj x y := hy
  have e : ({x} : Set g.V) ∩ g.G.neighborSet y = {x} :=
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h.symm)
  exact ⟨h.ne.symm,by simp [e],by simp [e]⟩

def Private {V A : Type} (G : SimpleGraph V) (L : V → Finset A) (d h : ℕ) : Prop :=
  ∃ f : Full d h ↪g G, ∀ x : Addr d h, x.val.length = h →
    ∀ y, x ≠ y → Disjoint (L (f x)) (L (f y))

def Vertex (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r b : ℕ, ∃ n : ℕ, ∀ g, F g → n < χ g.G Set.univ →
    ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ r) →
      (∀ a, χ g.G {x | a ∈ L x} ≤ b) → Private g.G L d h

theorem addressZero {d : ℕ} (x : Addr d 0) : x.val = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero x.property)

theorem point {V : Type} (G : SimpleGraph V) (v : V) (d : ℕ) :
    ∃ f : Full d 0 ↪g G, ∀ x, f x = v := by
  have all (x y : Addr d 0) : x = y :=
    Subtype.ext ((addressZero x).trans (addressZero y).symm)
  refine ⟨⟨⟨fun _ => v, fun {x y} _ => all x y⟩,?_⟩,fun _ => rfl⟩
  intro x y
  rw [all x y]
  exact iff_of_false (G.loopless.irrefl _) ((Full d 0).loopless.irrefl _)

theorem vertexZero (F : Graph → Prop) : Vertex F 0 := by
  intro d _ r b
  refine ⟨0,?_⟩
  intro g _ h A L _ _
  have hv : Nonempty g.V := by
    by_contra! he
    have e : (Set.univ : Set g.V) = ∅ := Set.eq_empty_of_forall_notMem (fun x => isEmptyElim x)
    simp [e,chi_zero] at h
  obtain ⟨v⟩ := hv
  obtain ⟨f,_⟩ := point g.G v d
  exact ⟨f,fun x _ y he => (he (Subtype.ext ((addressZero x).trans (addressZero y).symm))).elim⟩

def root (d : ℕ) : Addr d 1 := ⟨[],by simp⟩
def tip {d : ℕ} (i : Fin d) : Addr d 1 := ⟨[i],by simp⟩

theorem heightOneCases {d : ℕ} (x : Addr d 1) : x = root d ∨ ∃ i, x = tip i := by
  rcases x with ⟨_ | ⟨i,_ | ⟨j,l⟩⟩,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
  · simp at h

theorem starPrivate {V A : Type} {G : SimpleGraph V} {L : V → Finset A}
    {d : ℕ} {x : V} (h : Star G L x d) : Private G L d 1 := by
  obtain ⟨y,inj,cen,pair⟩ := h
  let f : Addr d 1 → V := fun a => a.val.head?.elim x y
  have yn (i j : Fin d) : ¬ G.Adj (y i) (y j) := by
    by_cases e : i = j
    · subst j; simp
    · exact (pair i j e).1
  have fi : Function.Injective f := by
    intro a b e
    rcases heightOneCases a with rfl | ⟨i,rfl⟩ <;> rcases heightOneCases b with rfl | ⟨j,rfl⟩
    · rfl
    · exact ((cen j).1.ne e).elim
    · exact ((cen i).1.ne e.symm).elim
    · exact congrArg tip (inj e)
  have fa : ∀ {a b}, G.Adj (f a) (f b) ↔ (Full d 1).Adj a b := by
    intro a b
    rcases heightOneCases a with rfl | ⟨i,rfl⟩ <;> rcases heightOneCases b with rfl | ⟨j,rfl⟩
    · simp
    · exact iff_of_true (cen j).1 (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (cen i).1.symm (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (yn i j) (by simp [Full,tip])
  refine ⟨⟨⟨f,fi⟩,fa⟩,?_⟩
  intro a ha b ne
  change Disjoint (L (f a)) (L (f b))
  rcases heightOneCases a with rfl | ⟨i,rfl⟩
  · simp [root] at ha
  rcases heightOneCases b with rfl | ⟨j,rfl⟩
  · exact (cen i).2.symm
  · exact (pair i j (fun e => ne (congrArg tip e))).2

section Names
variable {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A)

noncomputable def named (x : V) : Finset (A ⊕ V) := by
  classical
  exact insert (.inr x) ((L x).map (Function.Embedding.inl))

omit [Finite V] in
theorem namedWidth {r : ℕ} (w : ∀ x, (L x).card ≤ r) (x : V) :
    (named L x).card ≤ r+1 := by
  classical
  unfold named
  exact (Finset.card_insert_le _ _).trans (by simpa using w x)

theorem nameTrace (x : V) : χ G {y | y = x} ≤ 1 := by
  refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
  intro y hy z hz e
  exact (e.ne ((show y = x from hy).trans (show z = x from hz).symm)).elim

omit [Finite V] in
theorem inlValue (a : A) : (Function.Embedding.inl : A ↪ A ⊕ V) a = Sum.inl a := rfl
omit [Finite V] in
theorem inrValue (v : V) : (Function.Embedding.inr : V ↪ A ⊕ V) v = Sum.inr v := rfl

theorem namedTrace {b : ℕ} (h : ∀ a, χ G {x | a ∈ L x} ≤ b) (a : A ⊕ V) :
    χ G {x | a ∈ named L x} ≤ b+1 := by
  classical
  cases a with
  | inl a =>
    simpa [named, inlValue] using (h a).trans (Nat.le_succ b)
  | inr v =>
    simpa [named, inlValue,eq_comm] using
      (nameTrace G v).trans (Nat.le_add_left 1 b)

omit [Finite V] in
theorem forgetNames {d h : ℕ} (p : Private G (named L) d h) : Private G L d h := by
  classical
  obtain ⟨f,hf⟩ := p
  refine ⟨f,fun x hx y ne => Finset.disjoint_left.mpr ?_⟩
  intro a ha hb
  have hm : Sum.inl a ∈ named L (f x) := by simp [named,ha]
  exact Finset.disjoint_left.mp (hf x hx y ne) hm (by simp [named,hb])
end Names

theorem vertexOne {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (lb : ListBound T) : Vertex F 1 := by
  classical
  intro d _ r b
  by_contra! h
  choose g hg hn A L hw ht hp using h
  obtain ⟨i,x,p⟩ := starFromLists lb (fun i => (g i).G) (fun i => named (L i))
    (r+1) (b+1) (β 1) d (fun i => a.free _ (hg i)) (fun i => namedWidth _ (hw i))
    (fun i x => ⟨Sum.inr x,by simp [named]⟩)
    (fun i => namedTrace _ _ (ht i)) (fun i => localFromM a _ (hg i))
    (fun n => ⟨n,hn n⟩)
  exact hp i (forgetNames _ _ (starPrivate p))

/-- Section 2. Each coordinate is a distinguished vertex. The proof of the
cover assertion uses only the distinguished vertices of each block. -/
structure Blocks (g : Graph) (r : ℕ) where
  X : Set g.V
  B : Type
  fin : Finite B
  pos : B × Fin r ↪ g.V
  outside : ∀ p, pos p ∉ X
  independent : ∀ i a b, ¬ g.G.Adj (pos (a,i)) (pos (b,i))
  ρ : Set B → ℕ
  mono : Monotone ρ
  subadd : ∀ U W, ρ (U ∪ W) ≤ ρ U + ρ W
  card : ∀ U, ρ U ≤ U.ncard

namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)

def support (x : g.V) : Set p.B := {b | ∃ i, g.G.Adj x (p.pos (b,i))}
def rows (U : Set p.B) : Set g.V := {x | x ∈ p.X ∧ ∃ b ∈ U, b ∈ p.support x}
def rowsAt (U : Set p.B) (i : Fin r) : Set g.V :=
  {x | x ∈ p.X ∧ ∃ b ∈ U, g.G.Adj x (p.pos (b,i))}

def Regular (σ : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ x ∈ p.X, χ g.G (p.rows (p.support x)) ≤ σ) ∧
  (∀ U i, χ g.G (p.rows U \ p.rowsAt U i) ≤ σ) ∧
  ∀ t U, t < p.ρ U → ∃ D ⊆ U, Set.ncard D ≤ w t ∧ t < p.ρ D

def kept (S : Set g.V) (x : g.V) : Set p.B :=
  {b | b ∈ p.support x ∧ ∀ y ∈ S, y ≠ x → b ∉ p.support y}

def Result (d h K : ℕ) : Prop :=
  ∃ (i : Fin r) (f : Full d h ↪g g.G),
    (∀ u, f u ∈ p.X ∨ ∃ b, f u = p.pos (b,i)) ∧
    ∀ u : Addr d h, u.val.length = h →
      f u ∈ p.X ∧ K < p.ρ (p.kept (Set.range f ∩ p.X) (f u))
end Blocks

def Cover (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ (σ K : ℕ) (w : ℕ → ℕ),
    ∃ n : ℕ, ∀ g, F g → ∀ p : Blocks g r, p.Regular σ w →
      n < χ g.G p.X → (∀ x ∈ p.X, n < p.ρ (p.support x)) → p.Result d h K

theorem coverZero (F : Graph → Prop) : Cover F 0 := by
  intro d _ r hr σ K w
  refine ⟨K,?_⟩
  intro g _ p _ hx hρ
  have hne : p.X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,chi_zero] at hx; omega)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hf⟩ := point g.G x d
  refine ⟨⟨0,hr⟩,f,fun u => Or.inl (by rw [hf]; exact hx),?_⟩
  intro u _
  rw [hf]
  refine ⟨hx,lt_of_lt_of_le (hρ x hx) (p.mono ?_)⟩
  intro b hb
  refine ⟨hb,?_⟩
  rintro y ⟨⟨z,rfl⟩,_⟩ ne
  exact (ne (hf z)).elim

theorem chi_univ {V : Type} [Finite V] (G : SimpleGraph V) (n : ℕ) :
    χ G Set.univ ≤ n ↔ G.Colorable n := by
  rw [chi_le]
  constructor
  · rintro ⟨f,hf,pf⟩
    exact ⟨Coloring.mk (fun x => ⟨f x,hf x trivial⟩) fun {x y} e he =>
      pf x trivial y trivial e (congrArg Fin.val he)⟩
  · rintro ⟨c⟩
    exact ⟨fun x => (c x).val,fun x _ => (c x).isLt,fun x _ y _ e he => c.valid e (Fin.ext he)⟩

/-- Last sentence of the induction on page 3. -/
theorem finish {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    {k F β} (a : Normal T k F β) (all : ∀ h, Vertex F h) : False := by
  classical
  let := Fintype.ofFinite W
  let d := Fintype.card W + 2
  let f : W ↪ Fin d := (Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by unfold d; omega))
  obtain ⟨n,hn⟩ := all (Fintype.card W) d (by unfold d; omega) 1 1
  obtain ⟨g,hg,he⟩ := a.many n
  obtain ⟨e,_⟩ := hn g hg he (fun x => {x} : g.V → Finset g.V) (by simp)
    (fun x => by simpa [eq_comm] using nameTrace g.G x)
  exact a.free g hg ((universal ht f).trans ⟨e⟩)

/-- Inputs to the reduction. Result.lean supplies their proofs. -/
def Normalization {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  Many (fun g => ¬ T ⊴ g.G ∧ g.G.cliqueNum ≤ k) → ∃ F β, Normal T k F β

structure Steps (F : Graph → Prop) : Prop where
  vertex : ∀ h, Cover F (h+1) → Vertex F (h+2)
  first : Vertex F 1 → Cover F 0 → Cover F 1
  cover : ∀ h, Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h → Cover F (h+2)

theorem conditionalBound {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (k : ℕ) (norm : Normalization T k) (lists : ListBound T)
    (steps : ∀ F β, Normal T k F β → Steps F) : Bound T k := by
  classical
  by_contra failure
  unfold Bound at failure
  push Not at failure
  have many : Many (fun g => ¬ T ⊴ g.G ∧ g.G.cliqueNum ≤ k) := by
    intro n
    obtain ⟨V,fin,G,hk,hf,hc⟩ := failure n
    exact ⟨⟨V,fin,G⟩,⟨fun ⟨e⟩ => hf.false e,hk⟩,lt_of_not_ge (fun h => hc ((chi_univ G n).mp h))⟩
  obtain ⟨F,β,a⟩ := norm many
  have s := steps F β a
  exact finish ht a fun h => (heights (Vertex F) (Cover F) (vertexZero F)
    (vertexOne a lists) (coverZero F) s.first s.vertex s.cover h).1

theorem conditionalRegistry
    (norm : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → Normalization T k)
    (lists : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ListBound T)
    (steps : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → ∀ F β, Normal T k F β → Steps F) : Registry := by
  apply compatibility.mp
  intro W _ T ht k hk
  exact conditionalBound ht k (norm T ht k hk) (lists T ht) (steps T ht k hk)

theorem chi_sub (g : Graph) (S : Set g.V) :
    χ (g.sub S).G Set.univ = χ g.G S := by
  apply Nat.le_antisymm
  · apply (chi_univ _ _).mpr
    exact (paint_iff _ _ _).mp ((chi_le _ _ _).mp le_rfl)
  · apply (chi_le _ _ _).mpr
    exact (paint_iff _ _ _).mpr ((chi_univ _ _).mp le_rfl)

theorem chi_trace_sub (g : Graph) (S U : Set g.V) :
    χ (g.sub S).G {x : S | x.val ∈ U} ≤ χ g.G (S ∩ U) := by
  obtain ⟨f,hf,pf⟩ := (chi_le g.G (S ∩ U) _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x : S => f x,fun (x : S) hx => hf x ⟨x.property,hx⟩,
    fun (x : S) hx (y : S) hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩

/-- Lemma 8, second erasure. Large domains with two short lists per row,
one of which has bounded traces, yield a tree with cross-disjoint lists. -/
theorem crossTree {I : Type*} {A : I → Type} {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (g : I → Graph) (hg : ∀ i, F (g i)) (U : ∀ i, Set (g i).V)
    (L R : ∀ i, (g i).V → Finset (A i)) (r t e : ℕ)
    (wl : ∀ i x, (L i x).card ≤ r) (wr : ∀ i x, (R i x).card ≤ t)
    (tr : ∀ i a, χ (g i).G {x | x ∈ U i ∧ a ∈ R i x} ≤ e)
    (large : ∀ n, ∃ i, n < χ (g i).G (U i)) :
    ∃ i, ∃ f : Full d h ↪g (g i).G, (∀ u, f u ∈ U i) ∧
      ∀ u : Addr d h, u.val.length = h → ∀ z, u ≠ z → Disjoint (L i (f u)) (R i (f z)) := by
  classical
  obtain ⟨b,hb⟩ := eraseCommon L (fun i S => χ (g i).G (S ∩ U i))
    (fun i => by simp [chi_zero]) r wl (by simpa using large)
  obtain ⟨n,hn⟩ := v d hd (r+t) (b+e)
  obtain ⟨i,Y,D,hy,com,rem⟩ := hb (n+r*e)
  have ny : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    rintro rfl; simp [chi_zero] at hy)
  obtain ⟨x,hx⟩ := ny
  let B := {y | ∃ a ∈ D, y ∈ U i ∧ a ∈ R i y}
  have small : χ (g i).G B ≤ r*e := (chi_cover _ D
    (fun a => {y | y ∈ U i ∧ a ∈ R i y}) e (fun a _ => tr i a)).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card (com x hx)).trans (wl i x)))
  let S := (Y ∩ U i) \ B
  have big : n < χ (g i).G S := by
    have sub : Y ∩ U i ⊆ S ∪ B := fun y hy => or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩
    have := (chi_mono _ sub).trans (chi_union (g i).G S B)
    omega
  let J := fun y => (L i y \ D) ∪ R i y
  have wj (y : S) : (J y).card ≤ r+t :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (wl i y)) (wr i y))
  have tj (a : A i) : χ ((g i).sub S).G {y : S | a ∈ J y} ≤ b+e := by
    apply (chi_trace_sub (g i) S {y | a ∈ J y}).trans
    let P := {y | y ∈ Y ∧ a ∈ L i y \ D} ∩ U i
    have hp : χ (g i).G P ≤ b := by
      by_cases ha : a ∈ D
      · simp [P,ha,chi_zero]
      · apply le_trans _ (rem a ha)
        exact chi_mono _ fun y h => ⟨⟨h.1.1,(Finset.mem_sdiff.mp h.1.2).1⟩,h.2⟩
    refine le_trans (chi_mono _ (U := P ∪ {y | y ∈ U i ∧ a ∈ R i y}) ?_)
      ((chi_union _ _ _).trans (Nat.add_le_add hp (tr i a)))
    rintro y ⟨hs,hj⟩
    exact (Finset.mem_union.mp hj).imp (fun ha => ⟨⟨hs.1.1,ha⟩,hs.1.2⟩) (fun ha => ⟨hs.1.2,ha⟩)
  obtain ⟨f,hf⟩ := hn _ (her _ (hg i) S) (by rw [chi_sub]; exact big)
    (fun y : S => J y) wj tj
  let inc : ((g i).sub S).G ↪g (g i).G := ⟨Function.Embedding.subtype _,Iff.rfl⟩
  refine ⟨i,inc.comp f,fun u => (f u).property.1.2,?_⟩
  intro u hu z ne
  apply Finset.disjoint_left.mpr
  intro a ha hz
  have nad : a ∉ D := fun ad => (f z).property.2 ⟨a,ad,(f z).property.1.2,hz⟩
  exact Finset.disjoint_left.mp (hf u hu z ne)
    (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,nad⟩)) (Finset.mem_union_right _ hz)

instance addrFinite (d h : ℕ) : Finite (Addr d h) := (List.finite_length_le (Fin d) h).to_subtype

namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)

theorem rhoCover {A : Type} (D : Finset A) (S : A → Set p.B) (b : ℕ)
    (h : ∀ a ∈ D, p.ρ (S a) ≤ b) :
    p.ρ {x | ∃ a ∈ D, x ∈ S a} ≤ D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have := p.card ∅
    simpa using this
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    refine le_trans (p.mono (show _ ⊆ {x | ∃ i ∈ D, x ∈ S i} ∪ S a from ?_))
      ((p.subadd _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩

/-- The threshold test for (3) avoids rounding or choosing a subsequence. -/
def small (W : Set p.B) (U : Set g.V) (e : ℕ) : Prop :=
  χ g.G {x | x ∈ U ∧ e < p.ρ (W ∩ p.support x)} ≤ e

theorem small_mono {W W' : Set p.B} {U U' : Set g.V} {e e' : ℕ}
    (hs : p.small W U e) (hw : W' ⊆ W) (hu : U' ⊆ U) (he : e ≤ e') :
    p.small W' U' e' := by
  unfold small at *
  exact le_trans (chi_mono g.G (S := {x | x ∈ U' ∧ e' < p.ρ (W' ∩ p.support x)}) (U := {x | x ∈ U ∧ e < p.ρ (W ∩ p.support x)}) fun x hx =>
    ⟨hu hx.1,lt_of_le_of_lt he (lt_of_lt_of_le hx.2 (p.mono (Set.inter_subset_inter hw (Set.Subset.refl _))))⟩)
    (hs.trans he)

theorem small_add {W W' : Set p.B} {U : Set g.V} {a b : ℕ}
    (h : p.small W U a) (h' : p.small W' U b) : p.small (W ∪ W') U (a+b) := by
  let S := {x | x ∈ U ∧ a < p.ρ (W ∩ p.support x)}
  let S' := {x | x ∈ U ∧ b < p.ρ (W' ∩ p.support x)}
  unfold small
  refine (chi_mono _ (U := S ∪ S') ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add h h'))
  rintro x ⟨hx,hx'⟩
  rw [Set.union_inter_distrib_right] at hx'
  by_cases ht : a < p.ρ (W ∩ p.support x)
  · exact Or.inl ⟨hx,ht⟩
  · exact Or.inr ⟨hx,by have := p.subadd (W ∩ p.support x) (W' ∩ p.support x); omega⟩

theorem small_add_rows {W : Set p.B} {U U' : Set g.V} {a b : ℕ}
    (h : p.small W U a) (h' : p.small W U' b) : p.small W (U ∪ U') (a+b) := by
  let S := {x | x ∈ U ∧ a < p.ρ (W ∩ p.support x)}
  let S' := {x | x ∈ U' ∧ b < p.ρ (W ∩ p.support x)}
  unfold small
  refine (chi_mono _ (U := S ∪ S') ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add h h'))
  rintro x ⟨hx|hx,he⟩
  · exact Or.inl ⟨hx,by omega⟩
  · exact Or.inr ⟨hx,by omega⟩

theorem privacy {d h K c : ℕ} (hr : 0 < r) (f : Full d h ↪g g.G)
    (rowsOnly : ∀ u, f u ∈ p.X) (D : g.V → Set p.B)
    (sub : ∀ u, D (f u) ⊆ p.support (f u))
    (big : ∀ u, K + Nat.card (Addr d h)*c < p.ρ (D (f u)))
    (bound : ∀ u : Addr d h, u.val.length = h → ∀ z, u ≠ z →
      p.ρ (D (f u) ∩ p.support (f z)) ≤ c) : p.Result d h K := by
  classical
  let := Fintype.ofFinite (Addr d h)
  refine ⟨⟨0,hr⟩,f,fun u => Or.inl (rowsOnly u),?_⟩
  intro u hu
  refine ⟨rowsOnly u,?_⟩
  let S := Set.range f ∩ p.X
  let J := Finset.univ.erase u
  let A := fun z => D (f u) ∩ p.support (f z)
  let E := {b | ∃ z ∈ J, b ∈ A z}
  have he : p.ρ E ≤ Nat.card (Addr d h)*c := by
    apply (p.rhoCover J A c (fun z hz => bound u hu z (Finset.ne_of_mem_erase hz).symm)).trans
    rw [Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_right c (Finset.card_le_univ J)
  have inc : D (f u) ⊆ p.kept S (f u) ∪ E := by
    intro b hb
    apply or_iff_not_imp_right.mpr
    intro hn
    refine ⟨sub u hb,?_⟩
    rintro y ⟨⟨z,rfl⟩,_⟩ ne hy
    exact hn ⟨z,Finset.mem_erase.mpr ⟨fun e => ne (congrArg f e),Finset.mem_univ _⟩,hb,hy⟩
  exact lt_of_not_ge fun hn =>
    (big u).not_ge ((p.mono inc).trans ((p.subadd _ _).trans (Nat.add_le_add hn he)))
end Blocks

/-- Data of (4) and (5), with the constants fixed over the family. -/
structure Description (F : Graph → Prop) (r s t e E : ℕ) where
  g : Graph
  member : F g
  p : Blocks g r
  U : Set g.V
  sub : U ⊆ p.X
  W : Set p.B
  A : Type
  I : p.B → Finset A
  R : g.V → Finset A
  wi : ∀ b, (I b).card ≤ s
  wr : ∀ x, (R x).card ≤ t
  traces : ∀ a, p.small {b | b ∈ W ∧ a ∈ I b} U e ∨
    χ g.G {x | x ∈ U ∧ a ∈ R x} ≤ e
  error : ∀ y ∈ U, p.ρ {b | b ∈ W ∩ p.support y ∧ Disjoint (I b) (R y)} ≤ E

namespace Description
variable {F : Graph → Prop} {r s t e E : ℕ} (j : Description F r s t e E)

def trace (a : j.A) := {b | b ∈ j.W ∧ a ∈ j.I b}
def retain (x : j.g.V) (a : j.A) :=
  j.p.small (j.trace a) j.U e → e < j.p.ρ (j.trace a ∩ j.p.support x)

noncomputable def right (x : j.g.V) : Finset j.A := by
  classical
  exact (j.R x).filter (j.retain x)

noncomputable def left (D : j.g.V → Finset j.p.B) (x : j.g.V) : Finset j.A := by
  classical
  exact ((D x).biUnion j.I).filter (j.retain x)

theorem rightWidth (x : j.g.V) : (j.right x).card ≤ t := by
  classical
  exact (Finset.card_filter_le _ _).trans (j.wr x)

theorem leftWidth (D : j.g.V → Finset j.p.B) {m : ℕ} (w : ∀ x, (D x).card ≤ m)
    (x : j.g.V) : (j.left D x).card ≤ m*s := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun b _ => j.wi b)).trans
      (by simpa using Nat.mul_le_mul_right s (w x))))

theorem rightTrace {Y : Set j.g.V} (hy : Y ⊆ j.U) (a : j.A) :
    χ j.g.G {x | x ∈ Y ∧ a ∈ j.right x} ≤ e := by
  classical
  rcases j.traces a with h | h
  · unfold Blocks.small at h
    apply le_trans _ h
    apply chi_mono
    rintro x ⟨hx,ha⟩
    exact ⟨hy hx,(Finset.mem_filter.mp ha).2 h⟩
  · apply le_trans _ h
    apply chi_mono
    rintro x ⟨hx,ha⟩
    exact ⟨hy hx,(Finset.mem_filter.mp ha).1⟩

/-- First erasure in the proof of Lemma 8. Each lost symbol costs at most e. -/
theorem overlap (D : j.g.V → Finset j.p.B) {x y : j.g.V} (hy : y ∈ j.U)
    (sub : ↑(D x) ⊆ j.W ∩ j.p.support x)
    (dis : Disjoint (j.left D x) (j.right y)) :
    j.p.ρ ((D x : Set j.p.B) ∩ j.p.support y) ≤ E + t*e := by
  classical
  let B := {b | b ∈ j.W ∩ j.p.support y ∧ Disjoint (j.I b) (j.R y)}
  let A := fun a => {b | b ∈ D x ∧ b ∈ j.p.support y ∧ a ∈ j.I b}
  have low : ∀ a ∈ j.R y, j.p.ρ (A a) ≤ e := by
    intro a ha
    by_contra! h
    have ht (z : j.g.V) (hz : A a ⊆ j.trace a ∩ j.p.support z) : j.retain z a :=
      fun _ => lt_of_lt_of_le h (j.p.mono hz)
    have tx : j.retain x a := ht x fun b hb =>
      ⟨⟨(sub hb.1).1,hb.2.2⟩,(sub hb.1).2⟩
    have ty : j.retain y a := ht y fun b hb =>
      ⟨⟨(sub hb.1).1,hb.2.2⟩,hb.2.1⟩
    have ne : (A a).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro he
      have hc := j.p.card (A a)
      rw [he,Set.ncard_empty] at hc
      rw [he] at h
      omega)
    obtain ⟨b,hb⟩ := ne
    have al : a ∈ j.left D x := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨b,hb.1,hb.2.2⟩,tx⟩
    exact Finset.disjoint_left.mp dis al (Finset.mem_filter.mpr ⟨ha,ty⟩)
  let C := {b | ∃ a ∈ j.R y, b ∈ A a}
  have inc : (D x : Set j.p.B) ∩ j.p.support y ⊆ B ∪ C := by
    rintro b ⟨hb,hby⟩
    by_cases h : Disjoint (j.I b) (j.R y)
    · exact Or.inl ⟨⟨(sub hb).1,hby⟩,h⟩
    obtain ⟨a,hb',ha⟩ := Finset.not_disjoint_iff.mp h
    exact Or.inr ⟨a,ha,hb,hby,hb'⟩
  exact (j.p.mono inc).trans ((j.p.subadd B C).trans (Nat.add_le_add (j.error y hy)
    ((j.p.rhoCover _ _ _ low).trans (Nat.mul_le_mul_right _ (j.wr y)))))
end Description

/-- Lemma 8. A uniform upper bound on (3) for all described inputs
whose ambient configuration has no successful tree. -/
theorem lemma8 {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (r s t e E σ K : ℕ) (hr : 0 < r) (w : ℕ → ℕ) :
    ∃ n, ∀ j : Description F r s t e E, j.p.Regular σ w →
      ¬ j.p.Result d h K → j.p.small j.W j.U n := by
  classical
  let m := K + Nat.card (Addr d h) * (E + t*e)
  by_contra! bad
  choose j reg fail big using fun n => bad (n+m)
  let Y := fun n => {x | x ∈ (j n).U ∧ n+m < (j n).p.ρ ((j n).W ∩ (j n).p.support x)}
  have large (n : ℕ) : n < χ (j n).g.G (Y n) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_not_ge (big n))
  have sub (n : ℕ) : Y n ⊆ (j n).U := fun _ h => h.1
  have wit (n : ℕ) (x : (j n).g.V) :
      ∃ D : Finset (j n).p.B, D.card ≤ w m ∧
        (x ∈ Y n → ↑D ⊆ (j n).W ∩ (j n).p.support x ∧ m < (j n).p.ρ D) := by
    by_cases hx : x ∈ Y n
    · let : Finite (j n).p.B := (j n).p.fin
      obtain ⟨S,hS,hs,hm⟩ := (reg n).2.2 m _ (lt_of_le_of_lt (Nat.le_add_left m n) hx.2)
      have fin := Set.toFinite S
      refine ⟨fin.toFinset,?_,fun _ => ?_⟩
      · simpa [Set.ncard_eq_toFinset_card S fin] using hs
      · rw [Set.Finite.coe_toFinset]
        exact ⟨hS,hm⟩
    exact ⟨∅,by simp,fun hy => (hx hy).elim⟩
  choose D dw dh using wit
  obtain ⟨n,f,fy,fd⟩ := crossTree her v hd (fun n => (j n).g) (fun n => (j n).member) Y
    (fun n => (j n).left (D n)) (fun n => (j n).right) (w m*s) t e
    (fun n => (j n).leftWidth _ (dw n)) (fun n => (j n).rightWidth)
    (fun n => (j n).rightTrace (sub n)) (fun n => ⟨n,large n⟩)
  apply fail n
  exact (j n).p.privacy (c := E+t*e) hr f (fun u => (j n).sub (sub n (fy u)))
    (fun x => ↑(D n x)) (fun u _ hb => ((dh n _ (fy u)).1 hb).2)
    (fun u => (dh n _ (fy u)).2)
    (fun u hu z ne => (j n).overlap (D n) (sub n (fy z)) (dh n _ (fy u)).1 (fd u hu z ne))

namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)

theorem small_exists (W : Set p.B) (U : Set g.V) : ∃ n, p.small W U n :=
  ⟨χ g.G U, chi_mono _ fun _ h => h.1⟩

/-- Equation (3). -/
noncomputable def κ (W : Set p.B) (U : Set g.V) : ℕ := by
  classical
  exact Nat.find (p.small_exists W U)

theorem kappa_le (W : Set p.B) (U : Set g.V) (n : ℕ) :
    p.κ W U ≤ n ↔ p.small W U n := by
  classical
  exact ⟨fun h => p.small_mono (Nat.find_spec (p.small_exists W U))
    (Set.Subset.refl _) (Set.Subset.refl _) h, Nat.find_min' (p.small_exists W U)⟩

theorem kappa_mono {W W' : Set p.B} {U U' : Set g.V} (hw : W ⊆ W') (hu : U ⊆ U') :
    p.κ W U ≤ p.κ W' U' :=
  (p.kappa_le _ _ _).mpr (p.small_mono ((p.kappa_le W' U' _).mp le_rfl) hw hu le_rfl)

theorem kappa_subadd (W W' : Set p.B) (U : Set g.V) :
    p.κ (W ∪ W') U ≤ p.κ W U + p.κ W' U :=
  (p.kappa_le _ _ _).mpr (p.small_add ((p.kappa_le W U _).mp le_rfl)
    ((p.kappa_le W' U _).mp le_rfl))

theorem kappa_subadd_rows (W : Set p.B) (U U' : Set g.V) :
    p.κ W (U ∪ U') ≤ p.κ W U + p.κ W U' :=
  (p.kappa_le _ _ _).mpr (p.small_add_rows ((p.kappa_le W U _).mp le_rfl)
    ((p.kappa_le W U' _).mp le_rfl))

theorem kappa_rows (W : Set p.B) (U : Set g.V) :
    p.κ W U ≤ χ g.G {x | x ∈ U ∧ ∃ b ∈ W, b ∈ p.support x} := by
  apply (p.kappa_le _ _ _).mpr
  apply chi_mono
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,?_⟩
  have hs : (W ∩ p.support x).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro h
    have hc := p.card (W ∩ p.support x)
    rw [h,Set.ncard_empty] at hc
    rw [h] at hx'
    omega)
  obtain ⟨b,hb,hb'⟩ := hs
  exact ⟨b,hb,hb'⟩

theorem kappa_large (W : Set p.B) (U : Set g.V) (n : ℕ) :
    n < p.κ W U ↔ ∃ Y ⊆ U, n < χ g.G Y ∧ ∀ y ∈ Y, n < p.ρ (W ∩ p.support y) := by
  rw [← not_le,p.kappa_le]
  unfold small
  constructor
  · intro h
    exact ⟨{x | x ∈ U ∧ n < p.ρ (W ∩ p.support x)},fun _ hx => hx.1,lt_of_not_ge h,fun _ hx => hx.2⟩
  · rintro ⟨Y,hy,hn,hρ⟩ h
    exact hn.not_ge ((chi_mono _ (S := Y) (U := {x | x ∈ U ∧ n < p.ρ (W ∩ p.support x)})
      fun x hx => ⟨hy hx,hρ x hx⟩).trans h)
end Blocks

/-- Equation (8) in uniform threshold form. The two block lists have
already been joined. A row exception is allowed to depend on the row.
The input row set is assumed large on every row at the returned threshold. -/
theorem avoidance {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (r s t e E σ K : ℕ) (hr : 0 < r) (w : ℕ → ℕ) :
    ∃ n, ∀ g, F g → ∀ p : Blocks g r, p.Regular σ w → ¬ p.Result d h K →
    ∀ (W : Set p.B) (U : Set g.V), U ⊆ p.X →
    (∀ x ∈ U, n < p.ρ (W ∩ p.support x)) →
    ∀ {A : Type} (J : p.B → Finset A), (∀ b, (J b).card ≤ s) →
    (∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ e) →
    χ g.G {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ t ∧
      p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E} ≤ n := by
  classical
  obtain ⟨n,hn⟩ := lemma8 her v hd r s t e E σ K hr w
  refine ⟨n,?_⟩
  intro g hg p reg fail W U sub big A J width trace
  let Y := {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ t ∧
    p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E}
  have select (x : g.V) : ∃ D : Finset A, D.card ≤ t ∧ (x ∈ Y →
      p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E) := by
    by_cases hx : x ∈ Y
    · obtain ⟨D,hd,he⟩ := hx.2
      exact ⟨D,hd,fun _ => he⟩
    · exact ⟨∅,by simp,fun h => (hx h).elim⟩
  choose R wr err using select
  let j : Description F r s t e E :=
    ⟨g,hg,p,Y,fun _ hx => sub hx.1,W,A,J,R,width,wr,
      fun a => Or.inl ((p.kappa_le _ _ _).mp
        ((p.kappa_mono (Set.Subset.refl _) (show Y ⊆ U from fun _ hx => hx.1)).trans
          (trace a))),err⟩
  have le := (p.kappa_le W Y n).mpr (hn j reg fail)
  exact le_of_not_gt fun h => le.not_gt ((p.kappa_large W Y n).mpr
    ⟨Y,Set.Subset.refl _,h,fun x hx => big x hx.1⟩)

/- The finite Ramsey estimate used in Appendix B, with k+1 and h+1
as the two target orders. -/
theorem ramsey {V : Type} (G : SimpleGraph V) (S : Finset V) (k h : ℕ)
    (size : (k+h).choose k ≤ S.card) :
    (∃ A ⊆ S, G.IsNClique (k+1) A) ∨
    (∃ A ⊆ S, A.card = h+1 ∧ G.IsIndepSet A) := by
  classical
  induction k generalizing h S with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using size : 0 < S.card)
    exact Or.inl ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp⟩
  | succ k ih =>
    induction h generalizing S with
    | zero =>
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using size : 0 < S.card)
      exact Or.inr ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp,by simp⟩
    | succ h jh =>
      have pos : 0 < S.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) size
      obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
      let U := (S.erase x).filter (G.Adj x)
      let D := (S.erase x).filter (fun y => ¬ G.Adj x y)
      have split : U.card + D.card = S.card - 1 :=
        (Finset.card_filter_add_card_filter_not (G.Adj x)).trans (Finset.card_erase_of_mem hx)
      have up : U ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have down : D ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      by_cases q : (k+(h+1)).choose k ≤ U.card
      · rcases ih U (h+1) q with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨insert x A, Finset.insert_subset hx (ha.trans up),
            hc.insert fun y hy => (Finset.mem_filter.mp (ha hy)).2⟩
        · exact Or.inr ⟨A,ha.trans up,hs,hc⟩
      · rw [show k+1+(h+1) = k+(h+1)+1 by omega,Nat.choose_succ_succ] at size
        have q' : (k+1+h).choose (k+1) ≤ D.card := by
          rw [show k+1+h = k+(h+1) by omega]
          change (k+(h+1)).choose k.succ ≤ D.card
          omega
        rcases jh D q' with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨A,ha.trans down,hc⟩
        · have hn : x ∉ A := fun he =>
            (Finset.ne_of_mem_erase (Finset.mem_filter.mp (ha he)).1) rfl
          refine Or.inr ⟨insert x A,Finset.insert_subset hx (ha.trans down),
            by rw [Finset.card_insert_of_notMem hn,hs],?_⟩
          rw [Finset.coe_insert,SimpleGraph.isIndepSet_iff]
          let : Std.Symm (fun x y => ¬ G.Adj x y) := ⟨fun _ _ h e => h e.symm⟩
          exact (G.isIndepSet_iff.mp hc).insert_of_symm fun y hy _ => (Finset.mem_filter.mp (ha hy)).2

theorem paint_of_degree {V : Type} (G : SimpleGraph V) (S : Finset V) (n : ℕ)
    [DecidableRel G.Adj] (degree : ∀ x, (S.filter (G.Adj x)).card < n) :
    Paint G S n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert x S hx ih =>
    have deg (y : V) : (S.filter (G.Adj y)).card < n :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_insert x S))) (degree y)
    obtain ⟨f,hf,pf⟩ := ih deg
    let B := (S.filter (G.Adj x)).image f
    have small : B.card < n := lt_of_le_of_lt Finset.card_image_le (deg x)
    obtain ⟨c,hc,hc'⟩ : ∃ c ∈ Finset.range n, c ∉ B := by
      by_contra! h
      have := Finset.card_le_card (show Finset.range n ⊆ B from fun y hy => h y hy)
      rw [Finset.card_range] at this
      omega
    have avoid (y : V) (hy : y ∈ S) (e : G.Adj x y) : c ≠ f y :=
      fun eq => hc' (eq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hy,e⟩))
    refine ⟨fun y => if y = x then c else f y,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact Finset.mem_range.mp hc
      · exact hf y ((Finset.mem_insert.mp hy).resolve_left ‹_›)
    · intro y hy z hz e
      dsimp only
      split <;> split
      · exact (e.ne (by subst_vars; rfl)).elim
      · subst y; exact avoid z ((Finset.mem_insert.mp hz).resolve_left ‹_›) e
      · subst z; exact (avoid y ((Finset.mem_insert.mp hy).resolve_left ‹_›) e.symm).symm
      · exact pf y ((Finset.mem_insert.mp hy).resolve_left ‹_›) z
          ((Finset.mem_insert.mp hz).resolve_left ‹_›) e

/-- A bounded family of mutually disjoint lists can hit a fixed set in
at most as many places as there are symbols in that set. -/
theorem countHits {A I : Type} (L : I → Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L i) (L j))
    (hit : ∀ i ∈ S, ¬ Disjoint (L i) D) : S.card ≤ D.card := by
  classical
  have h (i : S) : ∃ a : D, a.val ∈ L i := by
    obtain ⟨a,ha,hd⟩ := Finset.not_disjoint_iff.mp (hit i i.property)
    exact ⟨⟨a,hd⟩,ha⟩
  choose f hf using h
  apply Finset.card_le_card_of_injective (f := f)
  intro i j e
  by_contra ne
  have hne : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
  exact Finset.disjoint_left.mp (dis i i.property j j.property hne) (hf i) (by rw [e]; exact hf j)

/-- Common greedy selection step in Claim 7 and the final level on page 5. -/
theorem avoidUsed {A I : Type} (L : I → Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L i) (L j))
    (d : ℕ) (room : D.card + d ≤ S.card) :
    ∃ B ⊆ S, B.card = d ∧ ∀ i ∈ B, Disjoint (L i) D := by
  classical
  let P := fun i => Disjoint (L i) D
  have h := countHits L (S.filter fun i => ¬ P i) D
    (fun i hi j hj => dis i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have split := S.card_filter_add_card_filter_not P
  obtain ⟨B,hb,he⟩ := Finset.exists_subset_card_eq (s := S.filter P)
    (show d ≤ (S.filter P).card by omega)
  exact ⟨B,hb.trans (Finset.filter_subset _ _),he,fun i hi => (Finset.mem_filter.mp (hb hi)).2⟩

/-- Appendix A, inequality (25). S indexes the choices seen by the test
vertex. Each belongs to an exceptional symbol or a set in the representation.
No set of the representation can account for two distinct choices. -/
theorem inequality25 {A I : Type} (S : Finset I) (L : I → Finset A) (c : I → A)
    (C E : Finset A) (R : Finset (Finset A)) (a : A) (ha : a ∈ C)
    (missing : ∀ B ∈ R, a ∉ B) (size : ∀ B ∈ R, C.card ≤ B.card)
    (distinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≠ c j)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ b ∈ L i, b ∈ L j → b ∈ C)
    (rep : ∀ i ∈ S, c i ∈ E ∨ ∃ B ∈ R, B ⊆ L i) :
    S.card ≤ R.card + E.card := by
  classical
  let P := fun i => c i ∈ E
  have exc : (S.filter P).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn c
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · intro i hi j hj eq
      exact by_contra fun ne => distinct i (Finset.mem_filter.mp hi).1 j
        (Finset.mem_filter.mp hj).1 ne eq
  let Q := S.filter fun i => ¬ P i
  have get (i : Q) : ∃ B : R, B.val ⊆ L i := by
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp i.property
    obtain ⟨B,hb,h⟩ := (rep i hi).resolve_left hn
    exact ⟨⟨B,hb⟩,h⟩
  choose f hf using get
  have other : Q.card ≤ R.card := by
    apply Finset.card_le_card_of_injective (f := f)
    intro i j eq
    by_contra ne
    have sub : (f i).val ⊆ C := by
      intro b hb
      exact dis i (Finset.mem_filter.mp i.property).1 j (Finset.mem_filter.mp j.property).1
        (fun e => ne (Subtype.ext e)) b (hf i hb) (hf j (by rw [← eq]; exact hb))
    have e := Finset.eq_of_subset_of_card_le sub (size _ (f i).property)
    exact missing _ (f i).property (by rw [e]; exact ha)
  have split := S.card_filter_add_card_filter_not P
  unfold Q at other
  omega

/- Appendix A. Transfer (M) through arbitrary induced embeddings.
No local finiteness or implicit choice of a common ordering is used. -/
def Sparse (g : Graph) (β : ℕ → ℕ) : Prop :=
  ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S ∧ 1 ≤ (S ∩ g.G.neighborSet x).ncard ∧
      (S ∩ g.G.neighborSet x).ncard ≤ t} ≤ β t

theorem pullChi {g j : Graph} (f : g.G ↪g j.G) {S : Set g.V} {U : Set j.V}
    (maps : ∀ x ∈ S, f x ∈ U) : χ g.G S ≤ χ j.G U := by
  obtain ⟨c,hc,pc⟩ := (chi_le j.G U _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x => c (f x),fun x hx => hc _ (maps x hx),
    fun x hx y hy e => pc _ (maps x hx) _ (maps y hy) (f.map_rel_iff.mpr e)⟩

theorem pullSparse {g j : Graph} (f : g.G ↪g j.G) {β : ℕ → ℕ}
    (a : Sparse j β) : Sparse g β := by
  intro S t
  refine le_trans (pullChi f ?_) (a (f '' S) t)
  intro x hx
  have e : f '' (S ∩ g.G.neighborSet x) = (f '' S) ∩ j.G.neighborSet (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,f.map_rel_iff.mpr ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,f.map_rel_iff.mp ha⟩,rfl⟩
  have card := Set.ncard_image_of_injective (S ∩ g.G.neighborSet x) f.injective
  rw [e] at card
  refine ⟨?_,by rw [card]; exact hx.2.1,by rw [card]; exact hx.2.2⟩
  rintro ⟨y,hy,he⟩
  exact hx.1 (f.injective he ▸ hy)

/-- Ordinary case of Lemma 18 formulated for a sequence of graphs. -/
def Ordinary18 {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    (∀ n, n < χ (g n).G Set.univ) → ∃ β : ℕ → ℕ, ∀ m, ∃ (n : ℕ) (S : Set (g n).V),
      m < χ (g n).G S ∧ Sparse ((g n).sub S) β

theorem subContained (g : Graph) (S : Set g.V) : (g.sub S).G ⊴ g.G :=
  ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩

theorem pullClique {g j : Graph} {k : ℕ} (h : g.G ⊴ j.G)
    (b : j.G.cliqueNum ≤ k) : g.G.cliqueNum ≤ k :=
  (clique_iff _ _).mpr (((clique_iff _ _).mp b).comap h.isContained)

theorem lemma2 {W : Type} {T : SimpleGraph W} {k : ℕ}
    (ordinary : Ordinary18 T k) : Normalization T k := by
  classical
  intro large
  unfold Many at large
  choose g hg hn using large
  obtain ⟨β,hβ⟩ := ordinary g (fun i => (hg i).1) (fun i => (hg i).2) hn
  let F := fun j : Graph => (¬ T ⊴ j.G) ∧ j.G.cliqueNum ≤ k ∧ Sparse j β
  refine ⟨F,β,?_,?_,fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2⟩
  · intro m
    obtain ⟨n,S,hm,hs⟩ := hβ m
    have inc := subContained (g n) S
    exact ⟨(g n).sub S,⟨fun he => (hg n).1 (he.trans inc),
      pullClique inc (hg n).2,hs⟩,by rw [chi_sub]; exact hm⟩
  · intro j hj S
    have inc := subContained j S
    exact ⟨fun he => hj.1 (he.trans inc),pullClique inc hj.2.1,
      pullSparse (Classical.choice inc) hj.2.2⟩
end GS

namespace GS
/-- Final reduction invoked by Result.lean. The quantification over trees here
only ranges over the original finite targets. None of these three arguments
is supplied by this file. -/
theorem fromOrdinary18
    (ordinary : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → Ordinary18 T k)
    (lists : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ListBound T)
    (steps : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → ∀ F β, Normal T k F β → Steps F) : Paper ∧ Registry ∧ Forcing := by
  have reg : Registry := conditionalRegistry (fun T ht k hk => lemma2 (ordinary T ht k hk)) lists steps
  have pap : Paper := compatibility.mpr reg
  exact ⟨pap,reg,forcing_iff.mpr pap⟩
end GS

/-! ### Upstream module `GSProof/Expanded.lean` -/

/-! ### Upstream module `GSProof/Reference.lean` -/

/-! Adapted from FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean
at google-deepmind/formal-conjectures d8d031d4998c78575159ccab9a7a9e95ce043883.
This isolated file uses direct Mathlib imports and contains only the
predicate and the type of the main conjecture. The proof is in Result.lean.
Project annotations, commentary and unrelated variants were omitted. -/

/-! ### Upstream module `GSProof/Vertex.lean` -/

namespace GS
open _root_.SimpleGraph

/-! Section 2. The one-level extension of an induced full tree and the
monochromatic pruning used at the end of the vertex assertion. -/

abbrev EndPt (d h : ℕ) := {x : Addr d h // x.val.length = h}

namespace Layer

variable {d h : ℕ} {V A : Type} {G : SimpleGraph V}

def up (x : Addr d h) : Addr d (h+1) := ⟨x.val,Nat.le_succ_of_le x.property⟩

def child (z : EndPt d h × Fin d) : Addr d (h+1) :=
  ⟨z.2 :: z.1.val.val, by simp [z.1.property]⟩

theorem child_depth (z : EndPt d h × Fin d) : (child z).val.length = h+1 := by
  simp [child,z.1.property]

theorem child_inj : Function.Injective (@child d h) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  exact Prod.ext (Subtype.ext (Subtype.ext (List.cons.inj (congrArg Subtype.val he)).2))
    (List.cons.inj (congrArg Subtype.val he)).1

theorem exact_depth (u : EndPt d (h+1)) : ∃ z, u.val = child z := by
  rcases u with ⟨⟨_ | ⟨a,l⟩,h⟩,hu⟩
  · simp at hu
  have e : l.length = _ := Nat.succ.inj hu
  exact ⟨(⟨⟨l,e.le⟩,e⟩,a),rfl⟩

theorem split (x : Addr d (h+1)) : (∃ y : Addr d h, x = up y) ∨ ∃ z, x = child z := by
  by_cases h' : x.val.length ≤ h
  · exact Or.inl ⟨⟨x.val,h'⟩,rfl⟩
  exact Or.inr (exact_depth ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge h')⟩)

theorem adj_up_child (x : Addr d h) (z : EndPt d h × Fin d) :
    (Full d (h+1)).Adj (up x) (child z) ↔ x = z.1.val := by
  constructor
  · rintro (⟨i,e⟩|⟨i,e⟩)
    · have h' := congrArg List.length e
      rw [List.length_cons,child_depth] at h'
      have := x.property
      change x.val.length = _ at h'
      omega
    · exact Subtype.ext (List.cons.inj e).2.symm
  · rintro rfl
    exact Or.inr ⟨z.2,rfl⟩

theorem child_indep (z w : EndPt d h × Fin d) :
    ¬ (Full d (h+1)).Adj (child z) (child w) := by
  rintro (⟨i,e⟩|⟨i,e⟩) <;> have el := congrArg List.length e <;>
    simp [child_depth] at el

theorem graft (f : Full d h ↪g G) (s : EndPt d h × Fin d → V)
    (inj : Function.Injective s)
    (diff : ∀ x z, f x ≠ s z)
    (attach : ∀ x z, G.Adj (f x) (s z) ↔ x = z.1.val)
    (indep : ∀ z w, ¬ G.Adj (s z) (s w)) :
    ∃ f' : Full d (h+1) ↪g G, (∀ x, f' (up x) = f x) ∧ ∀ z, f' (child z) = s z := by
  classical
  let j := fun x : Addr d (h+1) =>
    if hx : x.val.length ≤ h then f ⟨x.val,hx⟩ else
      s (exact_depth (d := d) (h := h) ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge hx)⟩).choose
  have old (x : Addr d h) : j (up x) = f x := by simp [j,up,x.property]
  have new (z : EndPt d h × Fin d) : j (child z) = s z := by
    unfold j
    rw [dite_eq_right (by rw [child_depth]; omega)]
    apply congrArg s
    apply child_inj
    exact (exact_depth ⟨child z,child_depth z⟩).choose_spec.symm
  refine ⟨⟨⟨j,?_⟩,?_⟩,old,new⟩
  · intro a b he
    rcases split a with ⟨x,rfl⟩|⟨z,rfl⟩ <;>
      rcases split b with ⟨y,rfl⟩|⟨w,rfl⟩ <;> simp only [old,new] at he
    · exact congrArg up (f.injective he)
    · exact (diff _ _ he).elim
    · exact (diff _ _ he.symm).elim
    · exact congrArg child (inj he)
  · intro a b
    change G.Adj (j a) (j b) ↔ _
    rcases split a with ⟨x,rfl⟩|⟨z,rfl⟩ <;>
      rcases split b with ⟨y,rfl⟩|⟨w,rfl⟩ <;> simp only [old,new]
    · exact f.map_rel_iff
    · exact (attach x w).trans (adj_up_child _ _).symm
    · rw [G.adj_comm,(Full d (h+1)).adj_comm]
      exact (attach y z).trans (adj_up_child _ _).symm
    · exact iff_of_false (indep _ _) (child_indep _ _)
end Layer
end GS

/-! ### Upstream module `GSProof/Lists.lean` -/

namespace GS
open _root_.SimpleGraph

/-- Weak form of Appendix A Theorem 17: at most a distinct colours in each
neighbourhood, and the colour classes themselves are b-colourable. -/
def Local17 {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ a b : ℕ, ∃ n, ∀ (g : Graph), ¬ T ⊴ g.G → ∀ (A : Type) (c : g.V → A)
    (E : g.V → Finset A) (X : Set g.V), (∀ x ∈ X, (E x).card ≤ a) →
    (∀ x ∈ X, ∀ y ∈ X, g.G.Adj x y → c y ∈ E x) →
    (∀ s, χ g.G {x | c x = s} ≤ b) → χ g.G X ≤ n

namespace Lists

/-!
We keep one label at each vertex and a short set of forbidden symbols, with
no trace bound needed on the latter. The label of a leaf must avoid the
forbidden sets everywhere else. When passing up a level we choose a new
label from the core of a family of candidate children. We add to a parent's
forbidden set all symbols of the representatives of all its candidates.
This costs a bounded amount since the number of candidates F is fixed
before invoking the height induction. Inequality (25) now controls extra
edges to a different parent's children. A single finite union bound grafts
the final level. Candidates at a given parent are in one trace, so they
can be thinned to an independent set using its b-colouring.
-/

open _root_.Finset

/-- Elementary finite union bound. Restore a free coordinate by overwriting
the coordinate belonging to the first endpoint of each tested pair. -/
theorem sample {I : Type} [Fintype I] {k F : ℕ}
    (room : Fintype.card (I × I) * k < F)
    (bad : I → I → Fin F → Fin F → Prop)
    (diag : ∀ i x y, ¬ bad i i x y)
    (low : ∀ i j y, ∀ S : Finset (Fin F), (∀ x ∈ S, bad i j x y) → S.card ≤ k) :
    ∃ f : I → Fin F, ∀ i j, ¬ bad i j (f i) (f j) := by
  classical
  have : NeZero F := ⟨by omega⟩
  let Ω := I → Fin F
  let B := fun p : I × I => univ.filter (fun f : I → Fin F => bad p.1 p.2 (f p.1) (f p.2))
  have bound (p : I × I) : (B p).card * F ≤ Fintype.card (I → Fin F) * k := by
    rcases p with ⟨i,j⟩
    let E := fun y => univ.filter (fun x => bad i j x y)
    let code (y : Fin F) : E y ↪ Fin k := (Fintype.equivFin (E y)).toEmbedding.trans
      (Fin.castLEEmb (by
        rw [Fintype.card_coe]
        exact low i j y _ (fun _ hx => (mem_filter.mp hx).2)))
    let send (z : B (i,j) × Fin F) : (I → Fin F) × Fin k :=
      (Function.update z.1.val i z.2,code (z.1.val j)
        ⟨z.1.val i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp z.1.property).2⟩⟩)
    have inj : Function.Injective send := by
      rintro ⟨⟨f,hf⟩,a⟩ ⟨⟨g,hg⟩,b⟩ h
      have he : Function.update f i a = Function.update g i b := congrArg Prod.fst h
      have eq (l : I) (ne : l ≠ i) : f l = g l := by
        simpa [Function.update_of_ne ne] using congrFun he l
      have ne : j ≠ i := by
        intro e; subst j; exact diag i _ _ (mem_filter.mp hf).2
      have hi : f i = g i := by
        have hh := congrArg Prod.snd h
        dsimp only [send] at hh
        generalize_proofs ha hb at hh
        have aux : ∀ y z, y = z → ∀ (x : E y) (w : E z), code y x = code z w → x.val = w.val := by
          rintro y _ rfl x w h; exact congrArg Subtype.val ((code y).injective h)
        exact aux _ _ (eq j ne) _ _ hh
      exact Prod.ext (Subtype.ext (funext fun l => by
        by_cases e : l = i
        · exact e.symm ▸ hi
        · exact eq l e)) (by simpa using congrFun he i)
    simpa using Fintype.card_le_of_injective send inj
  by_contra! h
  have incl : (univ : Finset (I → Fin F)) ⊆ univ.biUnion B := by
    intro f _
    obtain ⟨i,j,hf⟩ := h f
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  have up := Nat.mul_le_mul_right F ((card_le_card incl).trans card_biUnion_le)
  rw [card_univ,Finset.sum_mul] at up
  apply (Nat.mul_lt_mul_of_pos_left room (Fintype.card_pos (α := I → Fin F))).not_ge
  apply up.trans
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    (Finset.sum_le_card_nsmul (univ : Finset (I × I)) _ _
      (fun i _ => bound i))

variable {W : Type} {T : SimpleGraph W} {r b d h t : ℕ}

structure Data (T : SimpleGraph W) (r b t : ℕ) where
  g : Graph
  free : ¬ T ⊴ g.G
  A : Type
  S : g.V → Finset A
  c : g.V → A
  K : g.V → Finset A
  width : ∀ x, (S x).card ≤ r
  trace : ∀ a, χ g.G {x | a ∈ S x} ≤ b
  hit : ∀ x y, g.G.Adj x y → ¬ Disjoint (S x) (S y)
  label : ∀ x, c x ∈ S x
  own : ∀ x, c x ∈ K x
  cap : ∀ x, (K x).card ≤ t

variable (D : Data T r b t)

def Tree (X : Set D.g.V) (d h : ℕ) := ∃ f : Full d h ↪g D.g.G, (∀ u, f u ∈ X) ∧
  ∀ u : EndPt d h, ∀ v, v ≠ u.val → D.c (f u.val) ∉ D.K (f v)

def Force (T : SimpleGraph W) (r b d h : ℕ) := ∀ t, ∃ n,
  ∀ D : Data T r b t, ∀ X, n < χ D.g.G X → Tree D X d h

abbrev Slot (d h : ℕ) := (EndPt d h × Fin d) ⊕ Addr d h

def Conflict (z : D.g.V) (P : Prop) (y : D.g.V) :=
  D.c y ∈ D.K z ∨ (P ∧ D.g.G.Adj z y)

theorem conflictSize {F k : ℕ} (z : D.g.V) (P : Prop)
    (L : Fin F → D.g.V) (inj : Function.Injective (fun i => D.c (L i)))
    (hb : P → ∀ S : Finset D.g.V, (∀ y ∈ S, (∃ i, y = L i) ∧ D.g.G.Adj z y) → S.card ≤ k)
    (S : Finset (Fin F)) (hs : ∀ i ∈ S, Conflict D z P (L i)) : S.card ≤ t+k := by
  classical
  let Q := fun i => D.c (L i) ∈ D.K z
  rw [← S.card_filter_add_card_filter_not Q]
  apply Nat.add_le_add
  · exact (card_le_card_of_injOn (fun i => D.c (L i))
      (fun _ hi => (mem_filter.mp hi).2) inj.injOn).trans (D.cap z)
  · let B := S.filter (fun i => ¬ Q i)
    have hh (i) (hi : i ∈ B) := (hs i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2
    by_cases hp : P
    · have hi : Function.Injective L := fun i j he => inj (congrArg D.c he)
      rw [← card_image_of_injective B hi]
      apply hb hp
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨⟨i,rfl⟩,(hh i hi).2⟩
    · have e : B = ∅ := eq_empty_of_forall_notMem fun i hi => hp (hh i hi).1
      exact (show B.card ≤ k from by simp [e])

theorem graftStep {X : Set D.g.V} (f : Full d h ↪g D.g.G)
    (fx : ∀ u, f u ∈ X) {F k : ℕ} (room : Nat.card (Slot d h × Slot d h) * (t+k) < F)
    (L : EndPt d h → Fin F → D.g.V)
    (lx : ∀ u i, L u i ∈ X)
    (ladj : ∀ u i, D.g.G.Adj (f u.val) (L u i))
    (linj : ∀ u, Function.Injective (fun i => D.c (L u i)))
    (ind : ∀ u i j, ¬ D.g.G.Adj (L u i) (L u j))
    (low : ∀ u v, v ≠ u.val → ∀ z, (z = f v ∨ ∃ (w : EndPt d h) (i : Fin F), w.val = v ∧ z = L w i) →
      ∀ S : Finset D.g.V, (∀ y ∈ S, (∃ i, y = L u i) ∧ D.g.G.Adj z y) → S.card ≤ k) :
    Tree D X d (h+1) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let := Fintype.ofFinite (EndPt d h)
  let := Fintype.ofFinite (Slot d h)
  let bad : Slot d h → Slot d h → Fin F → Fin F → Prop
    | .inl a, .inl c, i, j => a ≠ c ∧ Conflict D (L c.1 j) (c.1.val ≠ a.1.val) (L a.1 i)
    | .inl a, .inr v, i, _ => Conflict D (f v) (v ≠ a.1.val) (L a.1 i)
    | .inr _, _, _, _ => False
  have hl : ∀ a c j, ∀ S : Finset (Fin F), (∀ i ∈ S, bad a c i j) → S.card ≤ t+k := by
    rintro (a|a) (c|c) j S hs
    · exact conflictSize D _ _ _ (linj a.1) (fun he => low a.1 c.1.val he _
        (Or.inr ⟨c.1,j,rfl,rfl⟩)) S (fun i hi => (hs i hi).2)
    · exact conflictSize D _ _ _ (linj a.1) (fun he => low a.1 c he _ (Or.inl rfl)) S hs
    all_goals
      have : S = ∅ := eq_empty_of_forall_notMem fun i hi => hs i hi
      simp [this]
  obtain ⟨s,hs⟩ := sample (by rwa [← Nat.card_eq_fintype_card]) bad
    (by rintro (i|i) x y <;> simp [bad]) hl
  let g (z : EndPt d h × Fin d) := L z.1 (s (.inl z))
  have old (z : EndPt d h × Fin d) (v : Addr d h) :
      ¬ Conflict D (f v) (v ≠ z.1.val) (g z) := hs (.inl z) (.inr v)
  have new (z w : EndPt d h × Fin d) (ne : z ≠ w) :
      ¬ Conflict D (g w) (w.1.val ≠ z.1.val) (g z) :=
    fun he => hs (.inl z) (.inl w) ⟨ne,he⟩
  have inj : Function.Injective g := by
    intro z w e
    exact by_contra fun ne => new z w ne (Or.inl (by rw [e]; exact D.own _))
  have diff (v z) : f v ≠ g z := fun e => old z v (Or.inl (by rw [← e]; exact D.own _))
  have attach (v z) : D.g.G.Adj (f v) (g z) ↔ v = z.1.val := by
    exact ⟨fun e => by_contra fun ne => old z v (Or.inr ⟨ne,e⟩),fun he => he.symm ▸ ladj _ _⟩
  have independent (z w) : ¬ D.g.G.Adj (g z) (g w) := by
    by_cases e : w.1.val = z.1.val
    · have h : w.1 = z.1 := Subtype.ext e
      unfold g
      rw [h]
      exact ind _ _ _
    · exact fun he => new z w (fun eq => e (eq ▸ rfl)) (Or.inr ⟨e,he.symm⟩)
  obtain ⟨f',up,child⟩ := Layer.graft f g inj diff attach independent
  refine ⟨f',?_,?_⟩
  · intro v
    rcases Layer.split v with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [up]; exact fx a
    · rw [child]; exact lx _ _
  · intro z v ne
    obtain ⟨a,ha⟩ := Layer.exact_depth z
    rw [ha,child]
    rcases Layer.split v with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [up]; exact fun he => old a w (Or.inl he)
    · rw [child]
      exact fun he => new a w (fun e => ne ((congrArg Layer.child e.symm).trans ha.symm)) (Or.inl he)

structure Rep (X : Set D.g.V) (x : D.g.V) (a m u e : ℕ) where
  R : Finset (Finset D.A)
  E : Finset D.A
  width : R.card ≤ u
  cap : E.card ≤ e
  small : (R.filter fun B => B.card = a).card ≤ m
  size : ∀ B ∈ R, a ≤ B.card ∧ B.card ≤ r
  meet : ∀ B ∈ R, ¬ Disjoint B (D.S x)
  account : ∀ y ∈ X, D.g.G.Adj x y → D.c y ∈ E ∨ ∃ B ∈ R, B ⊆ D.S y

def Pool (X : Set D.g.V) (x : D.g.V) (C : Finset D.A) (Y : Finset D.g.V) :=
  (∀ y ∈ Y, y ∈ X ∧ D.g.G.Adj x y ∧ C ⊆ D.S y) ∧
  ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → D.c y ≠ D.c z ∧ ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C

def Ready (X : Set D.g.V) (x : D.g.V) (a F : ℕ) :=
  ∃ (C : Finset D.A) (p : D.A) (L : Fin F → D.g.V), C.card = a ∧ p ∈ C ∧ p ∈ D.S x ∧
    (∀ i, L i ∈ X ∧ D.g.G.Adj x (L i)) ∧ (∀ i j, ¬ D.g.G.Adj (L i) (L j)) ∧
    Function.Injective (fun i => D.c (L i)) ∧
    ∀ y z, (∃ i, y = L i) → (∃ j, z = L j) → y ≠ z →
      ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C

variable {D} {X : Set D.g.V} {x : D.g.V} {a u e m F : ℕ}

theorem ready_of_pool {C : Finset D.A} {Y : Finset D.g.V}
    (hc : C.card = a) (meet : ¬ Disjoint C (D.S x)) (hy : Pool D X x C Y)
    (big : b*F < Y.card) : Ready D X x a F := by
  classical
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp meet
  obtain ⟨c,hc',pc⟩ := (chi_le _ _ _).mp (D.trace p)
  let B := fun i => Y.filter (fun y => c y = i)
  have : ∃ i, F ≤ (B i).card := by
    by_contra! h
    have inc : Y ⊆ (range b).biUnion B := by
      intro y hy'
      exact mem_biUnion.mpr ⟨c y,mem_range.mpr (hc' y ((hy.1 y hy').2.2 hp)),mem_filter.mpr ⟨hy',rfl⟩⟩
    apply big.not_ge
    apply ((card_le_card inc).trans card_biUnion_le).trans
    simpa using (sum_le_card_nsmul (range b) _ F (fun i _ => (h i).le))
  obtain ⟨i,hi⟩ := this
  obtain ⟨Z,hz,sz⟩ := exists_subset_card_eq hi
  let f := (Fintype.equivFinOfCardEq (by simpa using sz : Fintype.card Z = F)).symm
  let L := fun j => (f j).val
  have l (j) : L j ∈ Y ∧ c (L j) = i := mem_filter.mp (hz (f j).property)
  have hl (j) : L j ∈ X ∧ D.g.G.Adj x (L j) ∧ C ⊆ D.S (L j) := hy.1 _ (l j).1
  refine ⟨C,p,L,hc,hp,hp',fun j => ⟨(hl j).1,(hl j).2.1⟩,?_,?_,?_⟩
  · exact fun j k hadj => pc _ ((hl j).2.2 hp) _ ((hl k).2.2 hp) hadj ((l j).2.trans (l k).2.symm)
  · intro j k he
    apply f.injective
    exact Subtype.ext (by_contra fun ne => (hy.2 _ (l j).1 _ (l k).1 ne).1 he)
  · rintro _ _ ⟨j,rfl⟩ ⟨k,rfl⟩ ne
    exact (hy.2 _ (l j).1 _ (l k).1 ne).2

/-- At a failing vertex, a maximal family as in Appendix A gives a
replacement for one size-a representative by sets of size a+1. -/
theorem lower (R : Rep D X x a (m+1) u e) (bad : ¬ Ready D X x a F) :
    Nonempty (Rep D X x a m (u+b*F*r) (e+b*F)) := by
  classical
  by_cases cc : ∃ C ∈ R.R, C.card = a
  case neg =>
    have z : (R.R.filter fun B => B.card = a) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun B h => cc ⟨B,mem_filter.mp h⟩
    exact ⟨⟨R.R,R.E, R.width.trans (Nat.le_add_right _ _), R.cap.trans (Nat.le_add_right _ _),
      by simp [z], R.size,R.meet,R.account⟩⟩
  obtain ⟨C,hc,sz⟩ := cc
  let := Fintype.ofFinite D.g.V
  let K := univ.filter (Pool D X x C)
  have hn : K.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _, by simp [Pool]⟩⟩
  obtain ⟨Y,hY,maximal⟩ := K.exists_max_image Finset.card hn
  have hy := (mem_filter.mp hY).2
  have le : Y.card ≤ b*F := le_of_not_gt fun h => bad (ready_of_pool sz (R.meet C hc) hy h)
  let W := (Y.biUnion D.S) \ C
  let P := (W.image fun i => insert i C).filter fun B => B.card ≤ r
  have hp {B} (hb : B ∈ P) : C ⊆ B ∧ B.card = a+1 ∧ B.card ≤ r := by
    obtain ⟨hi,hs⟩ := mem_filter.mp hb
    obtain ⟨i,hi2,rfl⟩ := mem_image.mp hi
    exact ⟨subset_insert _ _,by rw [card_insert_of_notMem (mem_sdiff.mp hi2).2,sz],hs⟩
  have pc : P.card ≤ b*F*r := by
    apply ((card_filter_le _ _).trans card_image_le).trans
    apply (card_le_card (show W ⊆ Y.biUnion D.S from sdiff_subset)).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul Y _ r (fun y _ => D.width y)).trans
    simpa using Nat.mul_le_mul_right r le
  refine ⟨⟨R.R.erase C ∪ P,R.E ∪ Y.image D.c,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card (erase_subset _ _)).trans R.width) pc)
  · exact (card_union_le _ _).trans (Nat.add_le_add R.cap (card_image_le.trans le))
  · have sub : ((R.R.erase C ∪ P).filter fun B => B.card = a) ⊆
        (R.R.filter fun B => B.card = a).erase C := by
      intro B hb
      obtain ⟨hs,he⟩ := mem_filter.mp hb
      rcases mem_union.mp hs with h|h
      · exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_filter.mpr ⟨(mem_erase.mp h).2,he⟩⟩
      · exact (Nat.succ_ne_self a ((hp h).2.1.symm.trans he)).elim
    apply (card_le_card sub).trans
    rw [card_erase_of_mem (mem_filter.mpr ⟨hc,sz⟩)]
    have := R.small
    omega
  · intro B hb
    rcases mem_union.mp hb with h|h
    · exact R.size _ (mem_erase.mp h).2
    · exact ⟨by rw [(hp h).2.1]; omega,(hp h).2.2⟩
  · intro B hb
    rcases mem_union.mp hb with h|h
    · exact R.meet _ (mem_erase.mp h).2
    · exact fun he => R.meet C hc (Disjoint.mono_left (hp h).1 he)
  · intro y hyx adj
    rcases R.account y hyx adj with h|⟨B,hb,sub⟩
    · exact Or.inl (mem_union_left _ h)
    by_cases he : B = C
    case neg => exact Or.inr ⟨B,mem_union_left _ (mem_erase.mpr ⟨he,hb⟩),sub⟩
    subst B
    by_cases ex : D.c y ∈ Y.image D.c
    · exact Or.inl (mem_union_right _ ex)
    right
    by_contra fail
    have yn : y ∉ Y := fun h => ex (mem_image_of_mem D.c h)
    have pair (z) (hz : z ∈ Y) : D.c y ≠ D.c z ∧ ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C := by
      refine ⟨fun e => ex (mem_image.mpr ⟨z,hz,e.symm⟩),?_⟩
      intro i hi hj
      by_contra hn
      have wi : i ∈ W := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,hz,hj⟩,hn⟩
      have sub' := insert_subset hi sub
      exact fail ⟨insert i C,mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ wi,
        (card_le_card sub').trans (D.width _)⟩),sub'⟩
    have ins : Pool D X x C (insert y Y) := by
      constructor
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨hyx,adj,sub⟩
        · exact hy.1 z hz
      intro z hz w hw ne
      rcases mem_insert.mp hz with rfl|hz2 <;> rcases mem_insert.mp hw with rfl|hw
      · exact (ne rfl).elim
      · exact pair _ hw
      · exact ⟨(pair _ hz2).1.symm,fun i hi hj => (pair _ hz2).2 i hj hi⟩
      · exact hy.2 z hz2 w hw ne
    have hh := maximal (insert y Y) (mem_filter.mpr ⟨mem_univ _,ins⟩)
    rw [card_insert_of_notMem yn] at hh
    omega

noncomputable def roomFor (d h t u e : ℕ) := Nat.card (Slot d h × Slot d h) * (t+(u+e)) + 1

theorem good (ind : Force T r b d h) (t u e : ℕ) :
    ∃ n, ∀ (D : Data T r b t) (X : Set D.g.V) (a m : ℕ)
      (_rec : ∀ x ∈ X, Nonempty (Rep D X x a m u e)),
      ¬ Tree D X d (h+1) →
      χ D.g.G {x | x ∈ X ∧ Ready D X x a (roomFor d h t u e)} ≤ n := by
  classical
  let F := roomFor d h t u e
  obtain ⟨n,hn⟩ := ind (1 + (u*r + F*(u*r)))
  refine ⟨n,?_⟩
  intro D X a m rec no
  let Y := {x | x ∈ X ∧ Ready D X x a F}
  let R (z) := if hz : z ∈ X then (Classical.choice (rec z hz)).R else ∅
  let U := fun z => (R z).biUnion id
  have uw (z) : (U z).card ≤ u*r := by
    by_cases hz : z ∈ X
    · let B := Classical.choice (rec z hz)
      change ((R z).biUnion id).card ≤ u*r
      rw [show R z = B.R by simp [R,hz,B]]
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul B.R _ r (fun C hc => (B.size C hc).2)).trans
      simpa using Nat.mul_le_mul_right r B.width
    · simp [U,R,hz]
  choose C p L hc hp hx hy hi hj hk using fun z : Y => z.property.2
  let q := fun z => if hz : z ∈ Y then p ⟨z,hz⟩ else D.c z
  let P := fun z i => if hz : z ∈ Y then L ⟨z,hz⟩ i else z
  let H := fun z => ({q z} : Finset D.A) ∪ (U z ∪ univ.biUnion fun i => U (P z i))
  have hw (z) : (H z).card ≤ 1 + (u*r + F*(u*r)) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (by simp)
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (uw _)
    apply card_biUnion_le.trans
    simpa using (sum_le_card_nsmul (univ : Finset (Fin F)) _ (u*r) (fun i _ => uw (P z i)))
  have ql (z) : q z ∈ D.S z := by
    by_cases hz : z ∈ Y
    · exact (show q z = _ from dite_eq_left hz).symm ▸ hx ⟨z,hz⟩
    · simpa [q,hz] using D.label z
  let D' : Data T r b (1+(u*r + F*(u*r))) :=
    ⟨D.g,D.free,D.A,D.S,q,H,D.width,D.trace,D.hit,ql,
      fun _ => mem_union_left _ (mem_singleton_self _),hw⟩
  by_contra! ht
  obtain ⟨f,hf,privateL⟩ := hn D' Y ht
  let Z := fun z => (⟨f z,hf z⟩ : Y)
  apply no
  apply graftStep D (k := u+e) f (fun z => (Z z).property.1)
    (Nat.lt_succ_self _) (fun w => L (Z w.val))
    (fun w i => (hy (Z w.val) i).1) (fun w i => (hy (Z w.val) i).2) (fun w => hj (Z w.val)) (fun w => hi (Z w.val))
  intro w v ne z hz S seen
  let W := Z w.val
  have hz' : z ∈ X ∧ p W ∉ U z := by
    have miss : q (f w.val) ∉ H (f v) := privateL w v ne
    rw [show q (f w.val) = p W from dite_eq_left (hf w.val)] at miss
    rcases hz with rfl|⟨v',i,rfl,rfl⟩
    · exact ⟨(Z v).property.1,fun h => miss (mem_union_right _ (mem_union_left _ h))⟩
    · refine ⟨(hy _ i).1,fun h => miss (mem_union_right _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)))⟩
      rw [show P (f v'.val) i = L (Z v'.val) i from dite_eq_left (hf v'.val)]
      exact h
  let B := Classical.choice (rec z hz'.1)
  apply le_trans _ (Nat.add_le_add B.width B.cap)
  apply inequality25 S D.S D.c (C W) B.E B.R (p W) (hp W)
  · intro T hT hh
    apply hz'.2
    exact mem_biUnion.mpr ⟨T,by simpa [R,hz'.1,B] using hT,hh⟩
  · intro T hT
    rw [hc]
    exact (B.size _ hT).1
  · intro y sy z sz ne he
    obtain ⟨i,rfl⟩ := (seen y sy).1
    obtain ⟨j,rfl⟩ := (seen z sz).1
    exact ne (congrArg (L W) (hj W he))
  · intro y sy z sz ne
    exact hk W y z (seen y sy).1 (seen z sz).1 ne
  · intro y sy
    obtain ⟨⟨i,rfl⟩,adj⟩ := seen y sy
    exact B.account _ (hy W i).1 adj

/-- Quantitative substitute for the lexicographic minimum in Appendix A.
Here a is the minimum allowed size, and m bounds the number of size-a
representatives. Decrease m at a failed vertex. When m reaches zero,
increase a. The budget for larger representatives may grow at either step. -/
theorem repBound (loc : Local17 T) (ind : Force T r b d h)
    (t a m u e : ℕ) :
    ∃ n, ∀ (D : Data T r b t) (X : Set D.g.V), (∀ x ∈ X, Nonempty (Rep D X x a m u e)) →
      ¬ Tree D X d (h+1) → χ D.g.G X ≤ n := by
  classical
  by_cases stop : r < a
  · obtain ⟨n,hn⟩ := loc e b
    refine ⟨n,?_⟩
    intro D X rep _
    let E (z) := if hz : z ∈ X then (Classical.choice (rep z hz)).E else ∅
    apply hn D.g D.free D.A D.c E
    · intro z hz
      simpa [E,hz] using (Classical.choice (rep z hz)).cap
    · intro z hz y hy hzy
      let B := Classical.choice (rep z hz)
      rcases B.account y hy hzy with h|⟨C,hc,_⟩
      · simpa [E,hz,B] using h
      · exact (stop.not_ge ((B.size C hc).1.trans (B.size C hc).2)).elim
    · intro i
      apply le_trans _ (D.trace i)
      exact chi_mono _ fun z hz => (show D.c z = i from hz) ▸ D.label z
  cases m with
  | zero =>
    obtain ⟨n,hn⟩ := repBound loc ind t (a+1) u u e
    refine ⟨n,?_⟩
    intro D X rep no
    apply hn D X _ no
    intro x hx
    obtain ⟨B⟩ := rep x hx
    refine ⟨⟨B.R,B.E,B.width,B.cap,(card_filter_le _ _).trans B.width,
      fun C hc => ⟨?_,(B.size C hc).2⟩,B.meet,B.account⟩⟩
    refine Nat.lt_of_le_of_ne (B.size C hc).1 ?_
    intro eq
    exact (not_lt_of_ge B.small) (card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,eq.symm⟩⟩)
  | succ m =>
    let F := roomFor d h t u e
    obtain ⟨n,hn⟩ := good ind t u e
    obtain ⟨n',hn'⟩ := repBound loc ind t a m (u+b*F*r) (e+b*F)
    refine ⟨n+n',?_⟩
    intro D X rep no
    let Y := {x | x ∈ X ∧ Ready D X x a F}
    have sub : X ⊆ Y ∪ (X \ Y) := fun x hx => or_iff_not_imp_left.mpr fun hy => ⟨hx,hy⟩
    apply (chi_mono _ sub).trans
    apply (chi_union _ _ _).trans
    apply Nat.add_le_add (hn D X a (m+1) rep no)
    apply hn' D (X \ Y)
    · intro x hx
      have bad : ¬ Ready D X x a F := fun he => hx.2 ⟨hx.1,he⟩
      obtain ⟨B⟩ := lower (Classical.choice (rep x hx.1)) bad
      exact ⟨⟨B.R,B.E,B.width,B.cap,B.small,B.size,B.meet,fun y hy => B.account y hy.1⟩⟩
    · rintro ⟨f,hf,hp⟩
      exact no ⟨f,fun z => (hf z).1,hp⟩
termination_by (r+1-a,m)

theorem forcing (loc : Local17 T) (r b d h : ℕ) : Force T r b d h := by
  classical
  induction h with
  | zero =>
    intro t
    refine ⟨0,?_⟩
    intro D X large
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show X ≠ ∅ from by
      rintro rfl; simp [chi_zero] at large)
    obtain ⟨f,hf⟩ := point D.g.G x d
    refine ⟨f,fun z => by rw [hf]; exact hx,?_⟩
    intro u v ne
    exact (ne (Subtype.ext ((addressZero v).trans (addressZero u.val).symm))).elim
  | succ h ih =>
    intro t
    obtain ⟨n,hn⟩ := repBound loc ih t 1 r r 0
    refine ⟨n,?_⟩
    intro D X large
    by_contra no
    apply large.not_ge
    apply hn D X _ no
    intro x _
    let R := (D.S x).image (fun i => ({i} : Finset D.A))
    have width : R.card ≤ r := card_image_le.trans (D.width x)
    refine ⟨⟨R,∅,width,by simp,(card_filter_le _ _).trans width,?_,?_,?_⟩⟩
    · intro B hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      simpa using Nat.succ_le_iff.mpr <| (card_pos.mpr (show (D.S x).Nonempty from ⟨i,hi⟩)).trans_le (D.width x)
    · intro B hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact not_disjoint_iff.mpr ⟨i,mem_singleton_self _,hi⟩
    · intro y _ hxy
      obtain ⟨i,hx,hy⟩ := not_disjoint_iff.mp (D.hit x y hxy)
      exact Or.inr ⟨{i},mem_image_of_mem _ hx,singleton_subset_iff.mpr hy⟩

end Lists

open _root_.Finset
theorem listBound_of_local17 {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (loc : Local17 T) : ListBound T := by
  classical
  let := Fintype.ofFinite W
  let d := Fintype.card W
  have emb := universal ht (Fintype.equivFin W).toEmbedding
  intro r b
  obtain ⟨n,hn⟩ := Lists.forcing loc (r+1) (b+1) d d 1
  refine ⟨n,?_⟩
  intro V A _ G L free width trace hit
  apply (chi_univ G _).mp
  let D : Lists.Data T (r+1) (b+1) 1 :=
    ⟨⟨V,inferInstance,G⟩,free,A ⊕ V,named L,Sum.inr,fun x => {Sum.inr x},
      namedWidth _ width,namedTrace G _ trace,
      fun x y e => by
        obtain ⟨i,hx,hy⟩ := not_disjoint_iff.mp (hit x y e)
        exact not_disjoint_iff.mpr ⟨Sum.inl i,by simp [named,hx],
          by simp [named,hy]⟩,
      fun x => by simp [named],fun x => by simp,fun x => by simp⟩
  by_contra! large
  obtain ⟨f,_⟩ := hn D Set.univ large
  exact free (emb.trans ⟨f⟩)

/-- Theorem 17, specialized to the natural numbers for the linearly ordered
palette. Every finite ordered palette embeds in this one. -/
def Ordered17 {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ a : ℕ, ∃ n : ℕ, ∀ (g : Graph), ¬ T ⊴ g.G → ∀ γ : g.V → ℕ,
    (∀ x y, g.G.Adj x y → γ x ≠ γ y) →
    (∀ x, {k | ∃ y, g.G.Adj x y ∧ γ y = k ∧ k < γ x}.ncard ≤ a) →
    g.G.Colorable n

theorem local_of_ordered17 {W : Type} {T : SimpleGraph W}
    (ordered : Ordered17 T) : Local17 T := by
  classical
  intro a b
  obtain ⟨n,hn⟩ := ordered (a*b)
  refine ⟨n,?_⟩
  intro g free A c E X width acc tr
  choose f bound proper using fun i => (chi_le _ _ _).mp (tr i)
  let tag := fun x => (c x,f (c x) x)
  let := (Set.finite_range tag).fintype
  let q := Fintype.equivFin (Set.range tag)
  let num := Function.extend (Subtype.val : Set.range tag → A × ℕ) (fun u => (q u).val)
    (fun _ => 0)
  have eq (x) : num (tag x) = (q (Set.rangeFactorization tag x)).val :=
    Subtype.val_injective.extend_apply _ _ (Set.rangeFactorization tag x)
  let γ := fun x : X => num (tag x.val)
  apply (chi_le _ _ _).mpr
  apply (paint_iff _ _ _).mpr
  apply hn (g.sub X) (fun h => free (h.trans (subContained _ _))) γ
  · intro x y e he
    change num (tag x.val) = num (tag y.val) at he
    rw [eq,eq] at he
    have h : tag x.val = tag y.val := congrArg Subtype.val (q.injective (Fin.ext he))
    have ec : c x.val = c y.val := congrArg Prod.fst h
    have ec' : f (c x.val) x.val = f (c y.val) y.val := congrArg Prod.snd h
    rw [ec] at ec'
    exact proper _ _ ec _ rfl e ec'
  · intro x
    let B := ((E x.val) ×ˢ range b).image num
    have small : B.card ≤ a*b := card_image_le.trans (by
      rw [card_product,card_range]
      exact Nat.mul_le_mul_right _ (width _ x.property))
    apply le_trans _ small
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet B)
    rintro k ⟨y,e,rfl,_⟩
    exact mem_image_of_mem num (mem_product.mpr
      ⟨acc _ x.property _ y.property e,mem_range.mpr (bound _ _ rfl)⟩)

theorem lemma3 {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (ordered : Ordered17 T) : ListBound T :=
  listBound_of_local17 ht (local_of_ordered17 ordered)

end GS

/-! ### Upstream module `GSProof/Arrows.lean` -/

namespace GS
open _root_.SimpleGraph

/-- Appendix A. Keep the minimum-colour arrows fixed when working on a
smaller vertex set. -/
structure Frame {W : Type} (T : SimpleGraph W) (a : ℕ) where
  g : Graph
  free : ¬ T ⊴ g.G
  γ : g.V → ℕ
  proper : ∀ x y, g.G.Adj x y → γ x ≠ γ y
  lower : ∀ x, {k | ∃ y, g.G.Adj x y ∧ γ y = k ∧ k < γ x}.ncard ≤ a
  D : g.V → g.V → Prop
  rule : ∀ {x y}, D x y ↔ g.G.Adj x y ∧ γ x < γ y ∧
    ∀ z, g.G.Adj z y → γ z < γ y → γ x ≤ γ z

namespace Frame
variable {W : Type} {T : SimpleGraph W} {a : ℕ} (f : Frame T a)

def H : SimpleGraph f.g.V where
  Adj x y := f.D x y ∨ f.D y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro x h
    exact ((f.rule.mp (h.elim id id)).1.ne rfl)

def dir (e : Bool) (x y : f.g.V) := if e then f.D x y else f.D y x

def sparse (e : Bool) (Y : Set f.g.V) (β : ℕ → ℕ) : Prop :=
  ∀ C ⊆ Y, ∀ t : ℕ, χ f.H {x | x ∈ Y ∧ x ∉ C ∧
    1 ≤ {y | y ∈ C ∧ f.dir e x y}.ncard ∧ {y | y ∈ C ∧ f.dir e x y}.ncard ≤ t} ≤ β t
end Frame

/-- Last part of Theorem 17, after the sparse inequalities in both directions. -/
def ProfileBound {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ β : ℕ → ℕ, ∃ n, ∀ f : Frame T a, ∀ Y, (∀ e, f.sparse e Y β) → χ f.H Y ≤ n

/-- Ordered setting of Lemma 18. X restricts the original arrows. -/
def Arrow18 {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ (e : Bool) (f : ℕ → Frame T a) (X : ∀ i, Set (f i).g.V),
    (∀ i, i < χ (f i).H (X i)) → ∃ β : ℕ → ℕ, ∀ m,
      ∃ i, ∃ Y ⊆ X i, m < χ (f i).H Y ∧ (f i).sparse e Y β

namespace Frame
variable {W : Type} {T : SimpleGraph W} {a : ℕ} (f : Frame T a)

/-- Forgetting orientations gives a subgraph of the starting graph. -/
theorem arrowSub : f.H ≤ f.g.G := by
  intro x y h
  rcases h with h|h
  · exact (f.rule.mp h).1
  · exact (f.rule.mp h).1.symm

theorem dir_symm (e : Bool) (x y : f.g.V) : f.dir (!e) x y ↔ f.dir e y x := by
  cases e <;> simp [dir]

theorem adj_iff_dir (e : Bool) (x y : f.g.V) :
    f.H.Adj x y ↔ f.dir e x y ∨ f.dir e y x := by
  cases e <;> simp [dir,H,or_comm]

/-- The set of colours below a vertex occurring on its neighbours. -/
def smaller (x : f.g.V) : Set ℕ :=
  {i | ∃ y, f.g.G.Adj x y ∧ f.γ y = i ∧ i < f.γ x}

theorem finite_smaller (x : f.g.V) : (f.smaller x).Finite := by
  apply (Set.finite_range f.γ).subset
  rintro i ⟨y,_,he,_⟩
  exact ⟨y,he⟩

/-- A largest-coloured vertex of a clique sees all the other colours
below it, and they are pairwise distinct. -/
theorem clique : f.g.G.cliqueNum ≤ a+1 := by
  classical
  obtain ⟨s,hs⟩ := f.g.G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  by_cases hn : s.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨x,hx,high⟩ := s.exists_max_image f.γ hn
  have inj : Set.InjOn f.γ (↑(s.erase x) : Set f.g.V) := by
    intro y hy z hz he
    exact by_contra fun ne => f.proper _ _
      (hs.isClique (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hz).2 ne) he
  have sub : (↑((s.erase x).image f.γ) : Set ℕ) ⊆ f.smaller x := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
    have e := hs.isClique hx hy ne.symm
    exact ⟨y,e,rfl,lt_of_le_of_ne (high y hy) (f.proper _ _ e.symm)⟩
  have h := (Set.ncard_le_ncard sub (f.finite_smaller x)).trans (f.lower x)
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn inj,Finset.card_erase_of_mem hx] at h
  omega

theorem hClique : f.H.cliqueNum ≤ a+1 :=
  (clique_iff _ _).mpr (((clique_iff _ _).mp f.clique).anti f.arrowSub)

/-- The minimum lower colour is absent inside an H-independent set. -/
theorem missesLeast {X : Set f.g.V} (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ f.H.Adj x y)
    (x : X) (hne : (f.smaller x).Nonempty) :
    ∃ i ∈ f.smaller x, ∀ y ∈ X, f.g.G.Adj x y → f.γ y ≠ i := by
  classical
  let i := Nat.find hne
  refine ⟨i,Nat.find_spec hne,?_⟩
  intro y hy adj eq
  have hi := Nat.find_spec hne
  obtain ⟨_,_,_,lt⟩ := hi
  have lt' : f.γ y < f.γ x := eq.symm ▸ lt
  apply ind x x.property y hy
  right
  apply f.rule.mpr
  refine ⟨adj.symm,lt',?_⟩
  intro z hz hz'
  rw [eq]
  exact Nat.find_min' hne ⟨z,hz.symm,rfl,hz'⟩

theorem lowerInClass {X : Set f.g.V} (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ f.H.Adj x y)
    (x : X) :
    {i | ∃ y : X, (f.g.G.induce X).Adj x y ∧ f.γ y = i ∧ i < f.γ x}.ncard ≤ a-1 := by
  let S := {i | ∃ y : X, (f.g.G.induce X).Adj x y ∧ f.γ y = i ∧ i < f.γ x}
  have sub : S ⊆ f.smaller x := by
    rintro i ⟨y,he,hc,hi⟩
    exact ⟨y,he,hc,hi⟩
  change S.ncard ≤ _
  by_cases hn : (f.smaller x).Nonempty
  · obtain ⟨i,hi,miss⟩ := f.missesLeast ind x hn
    have strict : S ⊂ f.smaller x := by
      refine ⟨sub,fun he => ?_⟩
      obtain ⟨y,ha,hc,_⟩ := he hi
      exact miss y y.property ha hc
    have := (Set.ncard_lt_ncard strict (f.finite_smaller x)).trans_le (f.lower x)
    omega
  · have e : S = ∅ := Set.eq_empty_of_forall_notMem (fun _ hs => hn ⟨_,sub hs⟩)
    simp [e]

theorem sparse_restrict {e : Bool} {Y Z : Set f.g.V} {β δ : ℕ → ℕ}
    (s : f.sparse e Y β) (sub : Z ⊆ Y) (le : ∀ t, β t ≤ δ t) :
    f.sparse e Z δ := by
  intro C hc t
  apply le_trans _ ((s C (hc.trans sub) t).trans (le t))
  apply chi_mono
  exact fun x hx => ⟨sub hx.1,hx.2⟩

end Frame

variable {W : Type} {T : SimpleGraph W} {a : ℕ}

/-- The two applications of ordered Lemma 18. We take a diagonal sequence
between them and replace the two resulting bounds by their maximum. -/
theorem bothSparse (thinning : Arrow18 T a) (profile : ProfileBound T a) :
    ∃ n : ℕ, ∀ f : Frame T a, χ f.H Set.univ ≤ n := by
  classical
  by_contra! large
  choose f big using large
  obtain ⟨β,hβ⟩ := thinning true f (fun _ => Set.univ) big
  choose j X _ hx s using hβ
  obtain ⟨δ,hδ⟩ := thinning false (fun i => f (j i)) X hx
  obtain ⟨m,hm⟩ := profile (fun t => max (β t) (δ t))
  obtain ⟨i,Y,sub,high,s'⟩ := hδ m
  apply high.not_ge
  apply hm (f (j i)) Y
  intro e
  cases e with
  | false =>
    exact (f (j i)).sparse_restrict s' (Set.Subset.refl _) (fun _ => le_max_right _ _)
  | true =>
    exact (f (j i)).sparse_restrict (s i) sub (fun _ => le_max_left _ _)

/-- The uniform chromatic bound at a fixed parameter of (20). -/
def ColourLevel (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∃ n, ∀ f : Frame T a, f.g.G.Colorable n

theorem colourZero (T : SimpleGraph W) : ColourLevel T 0 := by
  refine ⟨1,fun f => ⟨Coloring.mk (fun _ => 0) ?_⟩⟩
  have zero (x y : f.g.V) (adj : f.g.G.Adj x y) (lt : f.γ y < f.γ x) : False := by
    have h : (f.smaller x).Nonempty := ⟨f.γ y,y,adj,rfl,lt⟩
    exact (f.lower x).not_gt ((Set.ncard_pos (f.finite_smaller x)).mpr h)
  intro x y adj
  rcases lt_or_gt_of_ne (f.proper _ _ adj) with h|h
  · exact (zero y x adj.symm h).elim
  · exact (zero x y adj h).elim

/-- Restore all original edges on the colour classes of H. Each class
admits an ordered colouring with one fewer lower neighbour colour. -/
theorem colourSucc (prev : ColourLevel T a)
    (bound : ∃ c : ℕ, ∀ f : Frame T (a+1), χ f.H Set.univ ≤ c) :
    ColourLevel T (a+1) := by
  classical
  obtain ⟨n,hn⟩ := prev
  obtain ⟨c,hc⟩ := bound
  refine ⟨c*n,?_⟩
  intro f
  obtain ⟨p,hp,proper⟩ := (chi_le _ _ _).mp (hc f)
  let X := fun i => {x | p x = i}
  have small (i : ℕ) : χ f.g.G (X i) ≤ n := by
    have ind (x) (hx : x ∈ X i) (y) (hy : y ∈ X i) (h : f.H.Adj x y) : False :=
      proper _ trivial _ trivial h (Eq.trans hx (Eq.symm hy))
    let γ := fun x : X i => f.γ x
    let G := f.g.G.induce (X i)
    let F : Frame T a := ⟨f.g.sub (X i),
      fun e => f.free (e.trans (subContained _ _)),γ,fun (x y : X i) e => f.proper x y e,
      fun x => f.lowerInClass ind x,
      fun x y => G.Adj x y ∧ γ x < γ y ∧ ∀ z, G.Adj z y → γ z < γ y → γ x ≤ γ z,
      Iff.rfl⟩
    exact (chi_le _ _ _).mpr ((paint_iff _ _ _).mpr (hn F))
  apply (chi_univ _ _).mp
  have th := chi_cover f.g.G (Finset.range c) X n (fun i _ => small i)
  rw [Finset.card_range] at th
  apply le_trans _ th
  exact chi_mono _ fun x _ => ⟨p x,Finset.mem_range.mpr (hp x trivial),rfl⟩

theorem ordered17 (thinning : ∀ a, 0 < a → Arrow18 T a)
    (profile : ∀ a, 0 < a → ProfileBound T a) : Ordered17 T := by
  have all : ∀ a, ColourLevel T a := by
    intro a
    induction a with
    | zero => exact colourZero T
    | succ a ih =>
      exact colourSucc ih
        (bothSparse (thinning _ (Nat.succ_pos _)) (profile _ (Nat.succ_pos _)))
  intro a
  obtain ⟨n,hn⟩ := all a
  refine ⟨n,?_⟩
  intro g free γ proper lower
  exact hn ⟨g,free,γ,proper,lower,
    fun x y => g.G.Adj x y ∧ γ x < γ y ∧ ∀ z, g.G.Adj z y → γ z < γ y → γ x ≤ γ z,
    Iff.rfl⟩

end GS

/-! ### Upstream module `GSProof/Ordinary.lean` -/

/-!
Appendix A of Gyarfas-Sumner-simplified.pdf. Combinatorial components of
the ordinary case of Lemma 18, pp. 16–18. The middle extraction is assembled in Appendix.lean.
-/
namespace GS
open _root_.SimpleGraph

abbrev O18Rows (g : ℕ → Graph) := ∀ n, Set (g n).V

def O18Rich {g : ℕ → Graph} (X : O18Rows g) : Prop :=
  ∀ m : ℕ, ∃ n, m < χ (g n).G (X n)

def O18Goal (g : ℕ → Graph) : Prop :=
  ∃ β : ℕ → ℕ, ∀ m : ℕ, ∃ (n : ℕ) (S : Set (g n).V),
    m < χ (g n).G S ∧ Sparse ((g n).sub S) β

/-- Work on the summands directly. If a single layer has a uniform bound
for each positive threshold, then its restrictions solve the problem. -/
theorem o18Uniform {g : ℕ → Graph} {X : O18Rows g} (hx : O18Rich X)
    (h : ∀ t, ∃ b, ∀ n (C : Set (g n).V), C ⊆ X n →
      χ (g n).G {x | x ∈ X n ∧ x ∉ C ∧ 1 ≤ (C ∩ (g n).G.neighborSet x).ncard ∧
        (C ∩ (g n).G.neighborSet x).ncard ≤ t} ≤ b) : O18Goal g := by
  classical
  choose β bound using h
  refine ⟨β,fun m => ?_⟩
  obtain ⟨n,hn⟩ := hx m
  refine ⟨n,X n,hn,?_⟩
  intro S t
  let f : ((g n).sub (X n)).G ↪g (g n).G := ⟨Function.Embedding.subtype _,Iff.rfl⟩
  have sub : f '' S ⊆ X n := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine le_trans (pullChi (g := (g n).sub (X n)) (j := g n) f ?_)
    (bound t n (f '' S) sub)
  intro x hx'
  have eq : f '' (S ∩ ((g n).sub (X n)).G.neighborSet x) =
      (f '' S) ∩ (g n).G.neighborSet (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,f.map_rel_iff.mpr ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,f.map_rel_iff.mp ha⟩,rfl⟩
  have card := Set.ncard_image_of_injective (S ∩ ((g n).sub (X n)).G.neighborSet x) f.injective
  rw [eq] at card
  refine ⟨x.property,?_,by rw [card]; exact hx'.2.1,by rw [card]; exact hx'.2.2⟩
  rintro ⟨y,hy,he⟩
  exact hx'.1 (f.injective he ▸ hy)

/-- The next layer exists in every rich subfamily if Lemma 18 fails.
The choices C may vary with the summand. -/
theorem o18Next {g : ℕ → Graph} (no : ¬ O18Goal g) (X : O18Rows g) (hx : O18Rich X) :
    ∃ (b : ℕ) (A Y : O18Rows g), A ≤ X ∧ Y ≤ X ∧ O18Rich Y ∧
      ∀ n, ∀ x ∈ Y n, x ∉ A n ∧ 1 ≤ (A n ∩ (g n).G.neighborSet x).ncard ∧
        (A n ∩ (g n).G.neighborSet x).ncard ≤ b := by
  classical
  have fail := mt (o18Uniform hx) no
  push Not at fail
  obtain ⟨b,hb⟩ := fail
  let B := fun n (S : Set (g n).V) =>
    {x | x ∈ X n ∧ x ∉ S ∧ 1 ≤ (S ∩ (g n).G.neighborSet x).ncard ∧
      (S ∩ (g n).G.neighborSet x).ncard ≤ b}
  have maxC (n : ℕ) : ∃ C ⊆ X n, ∀ S ⊆ X n, χ (g n).G (B n S) ≤ χ (g n).G (B n C) := by
    let H := {S | S ⊆ X n}
    have fin : H.Finite := (Set.toFinite (X n)).powerset
    obtain ⟨C,hC,hmax⟩ := fin.toFinset.exists_max_image (fun S => χ (g n).G (B n S))
      ⟨∅,fin.mem_toFinset.mpr (Set.empty_subset _)⟩
    exact ⟨C,fin.mem_toFinset.mp hC,fun S hS => hmax S (fin.mem_toFinset.mpr hS)⟩
  choose A ha maj using maxC
  refine ⟨b,A,fun n => B n (A n),ha,fun n _ h => h.1,?_,fun _ _ h => h.2⟩
  intro m
  obtain ⟨n,C,hc,hn⟩ := hb m
  exact ⟨n,hn.trans_le (maj n C hc)⟩

/-- One of finitely many colors has unbounded chromatic size on the
summands. This works for any finite product of color tests. -/
theorem o18Thin {g : ℕ → Graph} {X : O18Rows g} (hx : O18Rich X)
    {α : Type} [Fintype α] (f : ∀ n, (g n).V → α) :
    ∃ a, O18Rich (g := g) (fun n => {x | x ∈ X n ∧ f n x = a}) := by
  classical
  by_contra! h
  unfold O18Rich at h
  push Not at h
  choose b hb using h
  let z := Finset.univ.sup b
  obtain ⟨n,hn⟩ := hx ((Finset.univ : Finset α).card * z : ℕ)
  have cover := chi_cover (g n).G Finset.univ (fun a : α => {x | x ∈ X n ∧ f n x = a}) z
    (fun a ha => (hb a n).trans (Finset.le_sup (f := b) ha))
  refine hn.not_ge (le_trans (chi_mono _ ?_) cover)
  exact fun x hx' => ⟨f n x,Finset.mem_univ _,hx',rfl⟩

/-- Nested rows and disjoint layers from p. 16. The transition can
apply a user-specified further thinning at every stage. -/
structure O18Tower (g : ℕ → Graph) where
  X : ℕ → O18Rows g
  A : ℕ → O18Rows g
  b : ℕ → ℕ
  rich : ∀ i, O18Rich (X i)
  nesting : Antitone X
  inside : ∀ i, A i ≤ X i
  layer : ∀ i n, ∀ x ∈ X (i+1) n,
    x ∉ A i n ∧ 1 ≤ (A i n ∩ (g n).G.neighborSet x).ncard ∧
      (A i n ∩ (g n).G.neighborSet x).ncard ≤ b i

/-- A thinning rule may read the entire history of preceding layers
(newest first), including their finite neighbour bounds. -/
abbrev O18History (g : ℕ → Graph) := List (O18Rows g × ℕ)

def O18Play (g : ℕ → Graph) : Prop :=
  ∀ rule : O18History g → O18Rows g → Prop,
    (∀ L Y, O18Rich (g := g) Y → ∃ Z ≤ Y, O18Rich Z ∧ rule L Z) →
    ∃ (t : O18Tower g) (L : ℕ → O18History g), L 0 = [] ∧
      ∀ i, L (i+1) = (t.A i,t.b i) :: L i ∧ rule (L (i+1)) (t.X (i+1))

theorem o18Tower {g : ℕ → Graph} (start : ∀ n, n < χ (g n).G Set.univ)
    (no : ¬ O18Goal g) : O18Play g := by
  classical
  intro rule thin
  let D := {X : O18Rows g // O18Rich X} × O18History g
  have step (X : D) :
      ∃ (Z : D) (b : ℕ) (A : O18Rows g), A ≤ X.1.val ∧ Z.1.val ≤ X.1.val ∧
        (Z.2 = (A,b) :: X.2 ∧ rule Z.2 Z.1.val) ∧
        ∀ n, ∀ x ∈ Z.1.val n, x ∉ A n ∧ 1 ≤ (A n ∩ (g n).G.neighborSet x).ncard ∧
          (A n ∩ (g n).G.neighborSet x).ncard ≤ b := by
    obtain ⟨b,A,Y,ha,hy,hY,h⟩ := o18Next no _ X.1.property
    obtain ⟨Z,hz,hZ,r⟩ := thin ((A,b)::X.2) Y hY
    exact ⟨(⟨Z,hZ⟩,(A,b)::X.2),b,A,ha,hz.trans hy,⟨rfl,r⟩,fun n x hx => h n x (hz n hx)⟩
  let base : D := (⟨fun _ => Set.univ,fun n => ⟨n,start n⟩⟩,[])
  let X : ℕ → D := Nat.rec base fun _ x => (step x).choose
  choose b A ha le r h using fun i => (step (X i)).choose_spec
  exact ⟨⟨fun i => (X i).1.val,A,b,fun i => (X i).1.property,
    antitone_nat_of_succ_le le,ha,h⟩,fun i => (X i).2,rfl,r⟩

/-- D(i,j) is the set of possible positive gaps.  `bounded` suffices
even if the entire collection is not already given as finsets. -/
structure O18Gaps where
  D : ℕ → ℕ → ℕ → Prop
  one : ∀ i j, i < j → D i j 1
  b : ℕ → ℕ
  bounded : ∀ i j, i < j → ∀ P : Finset ℕ, (∀ p ∈ P, D i j p) → P.card ≤ b i

def O18Often (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ j ∈ A, n < j

/-- At a fixed layer i choose a largest recurring finite pattern P,
pass to the j exhibiting P, and take p = max(P). Larger fixed gaps
then occur at only finitely many j in the retained set. -/
theorem o18Gap (a : O18Gaps) (i : ℕ) (A : Set ℕ) (large : O18Often A) :
    ∃ (p : ℕ) (B : Set ℕ), 0 < p ∧ B ⊆ A ∧ O18Often B ∧
      (∀ j ∈ B, i < j ∧ a.D i j p) ∧
      ∀ q, p < q → ∃ m : ℕ, ∀ j ∈ B, m < j → ¬ a.D i j q := by
  classical
  let V := fun P : Finset ℕ => {j | j ∈ A ∧ i < j ∧ ∀ p ∈ P, a.D i j p}
  let good := fun n => ∃ P : Finset ℕ, P.card = n ∧ O18Often (V P)
  have init : good 1 := by
    refine ⟨{1},rfl,fun n => ?_⟩
    obtain ⟨j,hj,hn⟩ := large (max i n)
    have ij : i < j := by omega
    exact ⟨j,⟨hj,ij,by simpa using a.one i j ij⟩,by omega⟩
  have stop : ∃ n, good n ∧ ¬ good (n+1) ∧ 1 ≤ n := by
    by_contra! cont
    have all (k : ℕ) : good (k+1) := by
      induction k with
      | zero => exact init
      | succ k ih => exact by_contra fun no => (cont _ ih no).not_ge (by omega)
    obtain ⟨P,hp,hh⟩ := all (a.b i)
    obtain ⟨j,⟨_,ij,hj⟩,_⟩ := hh i
    have := a.bounded i j ij P hj
    omega
  obtain ⟨n,⟨P,hp,hh⟩,hn,he⟩ := stop
  have pne : P.Nonempty := Finset.card_pos.mp (by omega)
  let p := P.max' pne
  have high : 1 ≤ p := by
    by_contra! h
    have no : 1 ∉ P := fun h1 => h.not_ge (Finset.le_max' _ _ h1)
    apply hn
    refine ⟨insert 1 P,by rw [Finset.card_insert_of_notMem no,hp],fun m => ?_⟩
    obtain ⟨j,⟨hj,ij,hg⟩,hm⟩ := hh m
    exact ⟨j,⟨hj,ij,by simpa using And.intro (a.one i j ij) hg⟩,hm⟩
  refine ⟨p,V P,high,fun _ h => h.1,hh,fun j h => ⟨h.2.1,h.2.2 p (P.max'_mem pne)⟩,?_⟩
  intro q hq
  by_contra! bad
  have nq : q ∉ P := fun h => hq.not_ge (Finset.le_max' _ _ h)
  apply hn
  refine ⟨insert q P,by rw [Finset.card_insert_of_notMem nq,hp],fun m => ?_⟩
  obtain ⟨j,⟨hj,ij,hg⟩,hm,hd⟩ := bad m
  exact ⟨j,⟨hj,ij,by simpa using And.intro hd hg⟩,hm⟩

/-- The shift t ↦ r+t is understood. Consecutive layer indices are
separated by the auxiliary j. Accumulated gaps are recorded as depths. -/
structure O18Path (a : O18Gaps) (h : ℕ) where
  i : ℕ → ℕ
  j : ℕ → ℕ
  t : ℕ → ℕ
  last : t h = 0
  between : ∀ l, l < h → i l < j l ∧ j l < i (l+1)
  lower : ∀ l m, l < m → m ≤ h → t m < t l
  edges : ∀ l m, l < m → m ≤ h → (a.D (i l) (i m) (t l - t m) ↔ m = l+1)
  aux : ∀ l, l < h → a.D (i l) (j l) (t l - t (l+1))

/-- Surviving layer indices forbid all previously accumulated gaps
plus any fixed positive extension, apart from a finite initial segment. -/
def O18Reservoir {a : O18Gaps} {h : ℕ} (x : O18Path a h) (A : Set ℕ) : Prop :=
  O18Often A ∧ ∀ l, l < h → ∀ q : ℕ, 0 < q → ∃ m, ∀ j ∈ A,
    m < j → ¬ a.D (x.i l) j (x.t l + q)

theorem o18Path (a : O18Gaps) (h : ℕ) : ∃ (x : O18Path a h) (A : Set ℕ),
    O18Reservoir x A := by
  classical
  induction h with
  | zero =>
    exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,rfl,by omega,by omega,by omega,by omega⟩,
      Set.univ,fun n => ⟨n+1,trivial,Nat.lt_succ_self _⟩,by omega⟩
  | succ h ih =>
    obtain ⟨x,A,ha,old⟩ := ih
    obtain ⟨p,B,hp,sub,hb,hnew,hfin⟩ := o18Gap a (x.i h) A ha
    choose M hm using fun l : Fin h => old l l.isLt p hp
    obtain ⟨u,hu,_⟩ := hb 0
    obtain ⟨v,hv,vbig⟩ := hb (max u (Finset.univ.sup M))
    let i := fun l => if l ≤ h then x.i l else v
    let j := fun l => if l < h then x.j l else u
    let t := fun l => if l ≤ h then x.t l + p else 0
    have last : t (h+1) = 0 := by simp [t]
    have inter (l : ℕ) (hl : l < h+1) : i l < j l ∧ j l < i (l+1) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
      · simpa [i,j,he,he.le,show l+1 ≤ h from he] using x.between l he
      · simp [i,j,(hnew u hu).1,show u < v by omega]
    have lower (l m : ℕ) (hl : l < m) (hm' : m ≤ h+1) : t m < t l := by
      by_cases low : m ≤ h
      · simpa [t,low,hl.le.trans low] using x.lower l m hl low
      · have em : m = h+1 := by omega
        rw [em,last]
        simp only [t,ite_eq_left (show l ≤ h by omega)]
        omega
    have edges (l m : ℕ) (hl : l < m) (hm' : m ≤ h+1) :
        a.D (i l) (i m) (t l - t m) ↔ m = l+1 := by
      by_cases low : m ≤ h
      · simp only [i,t,ite_eq_left low,ite_eq_left (hl.le.trans low),Nat.add_sub_add_right]
        exact x.edges l m hl low
      · have em : m = h+1 := by omega
        rw [em,last,Nat.sub_zero]
        simp only [i,t,ite_eq_left (show l ≤ h by omega),ite_eq_right (Nat.not_succ_le_self h)]
        rcases Nat.lt_or_eq_of_le (show l ≤ h by omega) with he | rfl
        · have bound : M ⟨l,he⟩ ≤ Finset.univ.sup M := Finset.le_sup (f := M) (Finset.mem_univ _)
          exact iff_of_false (hm ⟨l,he⟩ v (sub hv) (by omega)) (by omega)
        · simp [x.last,(hnew v hv).2]
    have aux (l : ℕ) (hl : l < h+1) : a.D (i l) (j l) (t l - t (l+1)) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
      · simp only [i,j,t,ite_eq_left he.le,ite_eq_left he,ite_eq_left (show l+1 ≤ h from he),
          Nat.add_sub_add_right]
        exact x.aux l he
      · simp [i,j,t,x.last,(hnew u hu).2]
    refine ⟨⟨i,j,t,last,inter,lower,edges,aux⟩,B,hb,?_⟩
    intro l hl q hq
    change ∃ m, ∀ z ∈ B, m < z → ¬ a.D (i l) z (t l + q)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
    · obtain ⟨m,em⟩ := old l he (p+q) (by omega)
      refine ⟨m,fun z hz hm' => ?_⟩
      simpa only [i,t,ite_eq_left he.le,Nat.add_assoc] using em z (sub hz) hm'
    · simpa [i,t,x.last] using hfin (p+q) (by omega)

/-- The late-word comparison data needed by the last paragraph of
Appendix A's proof of Lemma 18. Here V is a space of eventual values
modulo agreement, c i t stands for c_{i,r+t} after fixing r.

* shiftEq and shiftAdj express substitution by a common later index.
* ord can be obtained by recording comparisons in an arbitrary total
  ordering on each summand. This replaces the rotation partition (i).
* forced is (21) on reduced words after the second equality of (22).
* cap uses only the bounded number of neighbours in layer i.

We have not constructed these data from a tower. -/
structure O18Words (k h : ℕ) where
  V : Type
  G : SimpleGraph V
  clique : G.CliqueFree (k+1)
  c : ℕ → ℕ → V
  distinct : ∀ i j t u, c i t = c j u → i = j
  f : ℕ → V → V
  arrow : ∀ i j t, i < j → G.Adj (c j t) (f i (c j t))
  step : ∀ i j t, i < j → f i (c j t) = c i (t+1)
  shiftEq : ∀ i t u, c i t = c i u → c i (t+1) = c i (u+1)
  shiftAdj : ∀ i j t u, G.Adj (c j t) (c i u) ↔ G.Adj (c j (t+1)) (c i (u+1))
  ord : V → V → Prop
  ltNe : ∀ x y, ord x y → x ≠ y
  trans : ∀ x y z, ord x y → ord y z → ord x z
  compare : ∀ i t, c i t ≠ c i (t+1) → ord (c i t) (c i (t+1)) ∨ ord (c i (t+1)) (c i t)
  shiftOrd : ∀ i t u, ord (c i t) (c i u) → ord (c i (t+1)) (c i (u+1))
  b : ℕ → ℕ
  cap : ∀ i j, i < j → ∀ P : Finset ℕ, Set.InjOn (c i) P →
    (∀ p ∈ P, G.Adj (c j 0) (c i p)) → P.card ≤ b i
  forced : ∀ i t : ℕ → ℕ,
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l m, l < m → m ≤ h → t m < t l) →
    (∀ l m, l < m → m ≤ h → (G.Adj (c (i m) (t m)) (c (i l) (t l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      G.Adj (c j (t (l+1))) (c (i l) (t l)) →
      f j (c (i (l+1)) (t (l+1))) = c j (t (l+1)+1) →
      c j (t (l+1)) = c j (t (l+1)+1)

/-- Periodic tuples are constant. A single order comparison between
each pair of words suffices in place of coloring cyclic rotations. -/
theorem o18Rotate {k h : ℕ} (w : O18Words k h) (i t u : ℕ)
    (lt : t < u) (eq : w.c i t = w.c i u) : w.c i t = w.c i (t+1) := by
  by_contra ne
  rcases w.compare i t ne with up | down
  · have rise (s : ℕ) (hs : t < s) : w.ord (w.c i t) (w.c i s) := by
      induction hs with
      | refl => exact up
      | @step s _ ih => exact w.trans _ _ _ up (w.shiftOrd i t s ih)
    exact w.ltNe _ _ (rise u lt) eq
  · have fall (s : ℕ) (hs : t < s) : w.ord (w.c i s) (w.c i t) := by
      induction hs with
      | refl => exact down
      | @step s _ ih => exact w.trans _ _ _ (w.shiftOrd i s t ih) down
    exact w.ltNe _ _ (fall u lt) eq.symm

theorem o18Stable {k h : ℕ} (w : O18Words k h) (i t u : ℕ)
    (lt : t < u) (eq : w.c i t = w.c i u) :
    ∀ s, t ≤ s → w.c i s = w.c i (s+1) := by
  intro s hs
  induction hs with
  | refl => exact o18Rotate w i t u lt eq
  | step _ ih => exact w.shiftEq i _ _ ih

/-- All but finitely many indices have no equalities at distinct lengths.
An arbitrary common finite set of exceptions would give a clique. -/
theorem o18DistinctTail {k h : ℕ} (w : O18Words k h) :
    ∃ N, ∀ i : ℕ, N ≤ i → Function.Injective (w.c i) := by
  classical
  let B := {i | ¬ Function.Injective (w.c i)}
  have bound : B.Finite := by
    by_contra bad
    obtain ⟨S,sub,card⟩ := Set.Infinite.exists_subset_card_eq bad (k+1)
    have stage (i : S) : ∃ t, ∀ s, t ≤ s → w.c i s = w.c i (s+1) := by
      have nb : ¬ Function.Injective (w.c i) := sub i.property
      unfold Function.Injective at nb
      push Not at nb
      obtain ⟨x,y,e,ne⟩ := nb
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨x,o18Stable w i x y lt e⟩
      · exact ⟨y,o18Stable w i y x gt e.symm⟩
    choose start stable using stage
    let t := Finset.univ.sup start
    let c := fun i => w.c i t
    have inject : Function.Injective c := fun _ _ e => w.distinct _ _ _ _ e
    have edge (i j : ℕ) (hi : i ∈ S) (ij : i < j) : w.G.Adj (c j) (c i) := by
      have step := w.arrow i j t ij
      rw [w.step _ _ _ ij,← stable ⟨i,hi⟩ t (Finset.le_sup (f := start) (Finset.mem_univ _))] at step
      exact step
    apply w.clique (S.image c)
    refine ⟨?_,by rw [Finset.card_image_of_injective _ inject,card]⟩
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg c e)) with lt | gt
    · exact (edge i j hi lt).symm
    · exact edge j i hj gt
  let M := bound.toFinset.sup id
  refine ⟨M+1,fun i hi => ?_⟩
  by_contra b
  have le : i ≤ M := Finset.le_sup (f := id) (bound.mem_toFinset.mpr b)
  omega

theorem o18Translate {k h : ℕ} (w : O18Words k h) (i j s t : ℕ) (le : s ≤ t) :
    w.G.Adj (w.c j s) (w.c i t) ↔ w.G.Adj (w.c j 0) (w.c i (t-s)) := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [← w.shiftAdj, Nat.succ_sub_succ_eq_sub]
      exact ih t (by omega)

/-- Conclude the contradiction on page 18 from the comparison data.
The witness j at the forced step violates distinctness of lengths. -/
theorem o18Impossible {k h : ℕ} (w : O18Words k h) : False := by
  obtain ⟨N,tail⟩ := o18DistinctTail w
  let a : O18Gaps := {
    D := fun i j p => w.G.Adj (w.c (N+j) 0) (w.c (N+i) p)
    one := by
      intro i j ij
      have lt : N+i < N+j := by omega
      have edge := w.arrow (N+i) (N+j) 0 lt
      rw [w.step _ _ _ lt] at edge
      exact edge
    b := fun i => w.b (N+i)
    bounded := fun i j ij P mem => w.cap _ _ (by omega) P
      (tail (N+i) (by omega)).injOn mem }
  obtain ⟨x,_,_⟩ := o18Path a h
  let i := fun l => N + x.i l
  have mono (l : ℕ) (hl : l < h) : i l < i (l+1) :=
    Nat.add_lt_add_left ((x.between l hl).1.trans (x.between l hl).2) _
  have edges (l m : ℕ) (hl : l < m) (hm : m ≤ h) :
      w.G.Adj (w.c (i m) (x.t m)) (w.c (i l) (x.t l)) ↔ m = l+1 :=
    (o18Translate w _ _ _ _ (x.lower l m hl hm).le).trans (x.edges l m hl hm)
  obtain ⟨l,hl,force⟩ := w.forced i x.t mono x.lower edges
  have left : i l < N + x.j l := Nat.add_lt_add_left (x.between l hl).1 _
  have right : N + x.j l < i (l+1) := Nat.add_lt_add_left (x.between l hl).2 _
  have e := (o18Translate w (i l) (N+x.j l) _ _
    (x.lower l (l+1) (Nat.lt_succ_self _) hl).le).mpr (x.aux l hl)
  have collapse := force _ left right e (w.step _ _ _ right)
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (tail _ (Nat.le_add_right _ _) collapse)

/-- The outstanding middle part on pp. 17–18: from a thinning strategy
for any finite-stage partition, implement forest marking, the unwanted
edge argument, and the common-value construction through (22). Here
the height h can be any appropriate finite height. -/
def O18Middle {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ h : ℕ, Nonempty (O18Words k h)

theorem ordinary18FromMiddle {W : Type} {T : SimpleGraph W} {k : ℕ}
    (middle : O18Middle T k) : Ordinary18 T k := by
  intro g free clique large
  change O18Goal g
  by_contra bad
  obtain ⟨h,⟨w⟩⟩ := middle g free clique (o18Tower large bad)
  exact o18Impossible w

end GS

/-! ### Upstream module `GSProof/OrdinaryMore.lean` -/

/-!
Appendix A, pp. 17–18. From an unwanted edge and homogeneous finite
word tests through (22), to the reduced sequence used by Ordinary.lean.
-/

namespace GS
open _root_.SimpleGraph

def O18Inc (P : List ℕ) := P.Pairwise (· < ·)

/-- Comparison data before passing to common values.
The maps ext e represent substitution of the later variable f_e.
The law for ext e is required only for words with entries below e.
The forced field is the intermediate-index comparison (21). -/
structure O18Alphabet (k h : ℕ) where
  V : Type
  G : SimpleGraph V
  clique : G.CliqueFree (k+1)
  v : List ℕ → V
  f : ℕ → V → V
  ext : ℕ → V → V
  distinct : ∀ i j P Q, O18Inc (i::P) → O18Inc (j::Q) → v (i::P) = v (j::Q) → i = j
  arrow : ∀ i P, O18Inc (i::P) → G.Adj (v P) (f i (v P))
  cons : ∀ i P, O18Inc (i::P) → f i (v P) = v (i::P)
  append : ∀ P e, O18Inc (P ++ [e]) → ext e (v P) = v (P ++ [e])
  ord : V → V → Prop
  ltNe : ∀ x y, ord x y → x ≠ y
  trans : ∀ x y z, ord x y → ord y z → ord x z
  compare : ∀ x y, x ≠ y → ord x y ∨ ord y x
  shiftOrd : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    ord (v P) (v Q) → ord (ext e (v P)) (ext e (v Q))
  shiftAdj : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    (G.Adj (v P) (v Q) ↔ G.Adj (ext e (v P)) (ext e (v Q)))
  b : ℕ → ℕ
  cap : ∀ i Q, O18Inc Q → (∀ j ∈ Q, i < j) →
    ∀ S : Finset V, (∀ x ∈ S, ∃ U, O18Inc (i::U) ∧ v (i::U) = x) →
      (∀ x ∈ S, G.Adj (v Q) x) → S.card ≤ b i
  forced : ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∀ l m, l < m → m ≤ h →
      (G.Adj (v (i m :: P m)) (v (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      G.Adj (v (j :: W l j)) (v (i l :: P l)) →
      ∃ m, ∀ e, m ≤ e →
        f j (v (i (l+1) :: P (l+1))) = ext e (v (j :: W l j)) →
        v (j :: W l j) = ext e (v (j :: W l j))

/-- Auxiliary word length r. The two tests encode the unwanted edge
and the homogeneous comparison of words differing at just one slot.
In the equal-word transfer only the lengths of the two unchanged parts
matter. -/
structure O18Edge {k h : ℕ} (a : O18Alphabet k h) where
  U : List ℕ
  Q : List ℕ
  inc : O18Inc (0 :: U)
  incQ : O18Inc (0 :: Q)
  dis : U.Disjoint Q
  sibling : U = [] → ∃ q, Q = [q]
  reindex : ∀ σ : ℕ → ℕ, StrictMono σ →
    a.G.Adj (a.v (Q.map σ)) (a.v ((0 :: U).map σ))
  transfer : ∀ (i j x y z t : ℕ) (L R M N : List ℕ),
    L.length + 1 + R.length = U.length →
    L.length = M.length → R.length = N.length →
    x ≠ y → z ≠ t →
    O18Inc (i :: (L ++ x :: R)) → O18Inc (i :: (L ++ y :: R)) →
    O18Inc (j :: (M ++ z :: N)) → O18Inc (j :: (M ++ t :: N)) →
    a.v (i :: (L ++ x :: R)) = a.v (i :: (L ++ y :: R)) →
    a.v (j :: (M ++ z :: N)) = a.v (j :: (M ++ t :: N))

theorem o18IncMap {P : List ℕ} (hp : O18Inc P) {σ : ℕ → ℕ} (mono : StrictMono σ) :
    O18Inc (P.map σ) := by
  unfold O18Inc at *
  rw [List.pairwise_map]
  exact hp.imp (fun lt => mono lt)

theorem o18Prepend {i j : ℕ} {P : List ℕ} (lt : i < j) (h : O18Inc (j::P)) :
    O18Inc (i::j::P) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,h⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | tail
  · exact lt
  · exact lt.trans ((List.pairwise_cons.mp h).1 _ tail)

theorem o18Extend {P : List ℕ} (inc : O18Inc P) {e : ℕ} (big : ∀ x ∈ P, x < e) :
    O18Inc (P ++ [e]) := by
  exact List.pairwise_append.mpr ⟨inc,List.pairwise_singleton _ _,by simpa using big⟩

theorem o18Extension (P Q : List ℕ) (hp : O18Inc P) (hq : O18Inc Q) (n : ℕ) :
    ∃ e, n ≤ e ∧ O18Inc (P ++ [e]) ∧ O18Inc (Q ++ [e]) := by
  let M := (P ++ Q).toFinset.sup id
  have big (x : ℕ) (hx : x ∈ P ++ Q) : x < M + n + 1 :=
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) (List.mem_toFinset.mpr hx))
      (Nat.le_add_right _ _))
  exact ⟨M+n+1,by omega,o18Extend hp (fun x hx => big _ (List.mem_append_left _ hx)),
    o18Extend hq (fun x hx => big _ (List.mem_append_right _ hx))⟩

variable {k h : ℕ} {a : O18Alphabet k h}

/-- If the two vertices were siblings the retained one-letter words
would form arbitrary finite cliques. -/
theorem o18Nonsibling (E : O18Edge a) : 0 < E.U.length := by
  classical
  by_contra! bad
  have en := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bad)
  obtain ⟨q,hq⟩ := E.sibling en
  have qpos : 0 < q := (List.pairwise_cons.mp E.incQ).1 q (by simp [hq])
  let v := fun n => a.v [n*q]
  have inj : Function.Injective v := by
    intro i j he
    have eq : i*q = j*q := a.distinct _ _ _ _ (List.pairwise_singleton _ _)
      (List.pairwise_singleton _ _) he
    exact Nat.eq_of_mul_eq_mul_right qpos eq
  have edge (i j : ℕ) (ij : i < j) : a.G.Adj (v j) (v i) := by
    let σ := fun n => i*q + n*(j-i)
    have mono : StrictMono σ := fun x y lt =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt (by omega)) _
    have eq : σ q = j*q := by
      unfold σ
      rw [Nat.mul_comm q,← Nat.add_mul,Nat.add_sub_of_le ij.le]
    simpa [en,hq,eq,show σ 0 = i*q by simp [σ]] using E.reindex σ mono
  apply a.clique ((Finset.range (k+1)).image v)
  refine ⟨?_,by rw [Finset.card_image_of_injective _ inj,Finset.card_range]⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg v e)) with lt | gt
  · exact (edge i j lt).symm
  · exact edge j i gt

/-- Vary just one letter in an unwanted edge. The other endpoint
stays fixed. Its layer bound forces two values to coincide. -/
theorem o18Collision (E : O18Edge a) (L R : List ℕ) (z : ℕ) (ez : E.U = L ++ z :: R) :
    ∃ (M N : List ℕ) (x y : ℕ), L.length = M.length ∧ R.length = N.length ∧
      x ≠ y ∧ O18Inc (0 :: (M ++ x :: N)) ∧ O18Inc (0 :: (M ++ y :: N)) ∧
      a.v (0 :: (M ++ x :: N)) = a.v (0 :: (M ++ y :: N)) := by
  classical
  have inc := E.inc
  rw [ez] at inc
  have zip := List.pairwise_append.mp (List.pairwise_cons.mp inc).2
  have pos : 0 < z := (List.pairwise_cons.mp inc).1 z (by simp)
  have zl : z ∉ L := fun hz => (Nat.lt_irrefl z) (zip.2.2 z hz z (by simp))
  have zr : z ∉ R := fun hz => (Nat.lt_irrefl z) ((List.pairwise_cons.mp zip.2.1).1 z hz)
  have zq : z ∉ E.Q := E.dis (show z ∈ E.U by simp [ez])
  let n := a.b 0 + 1
  let σ (p : Fin n) (x : ℕ) := x*n + if x = z then p.val else 0
  let ρ := fun x => x*n
  have mono (p : Fin n) : StrictMono (σ p) := by
    intro i j ij
    have := Nat.mul_le_mul_right n (show i+1 ≤ j from ij)
    rw [Nat.succ_mul] at this
    unfold σ
    split <;> split <;> omega
  have fixed (p : Fin n) (S : List ℕ) (hs : z ∉ S) : S.map (σ p) = S.map ρ :=
    List.map_congr_left fun x hx => by simp [σ,ρ,show x ≠ z from fun e => hs (e ▸ hx)]
  have zero (p : Fin n) : σ p 0 = 0 := by simp [σ,pos.ne]
  let P := fun p => (L.map ρ ++ σ p z :: R.map ρ)
  have eq (p : Fin n) : (0::E.U).map (σ p) = 0 :: P p := by
    simp only [P,ez,List.map_cons,List.map_append,zero,fixed p L zl,fixed p R zr]
  have good (p : Fin n) : O18Inc (0 :: P p) := eq p ▸ o18IncMap E.inc (mono p)
  let v := fun p => a.v (0 :: P p)
  have fail : ¬ Function.Injective v := by
    intro inj
    have hp : O18Inc (0 :: E.Q.map ρ) := by
      let p : Fin n := ⟨0,Nat.zero_lt_succ _⟩
      simpa only [List.map_cons,zero,fixed p E.Q zq] using o18IncMap E.incQ (mono p)
    have b := a.cap 0 _ (List.pairwise_cons.mp hp).2 (List.pairwise_cons.mp hp).1
      (Finset.univ.image v) (by
        intro x hx
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        exact ⟨P p,good p,rfl⟩) (by
        intro x hx
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        simpa only [eq,fixed p E.Q zq] using E.reindex (σ p) (mono p))
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at b
    exact Nat.not_succ_le_self _ b
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨p,q,he,ne⟩ := fail
  exact ⟨L.map ρ,R.map ρ,σ p z,σ q z,by simp,by simp,
    fun e => ne (Fin.ext (by simpa [σ] using e)),good p,good q,he⟩

/-- A changed slot is immaterial at every retained index, by
homogeneity of equality for the two words. -/
theorem o18Change (E : O18Edge a) {i x y : ℕ} {L R : List ℕ}
    (size : L.length + 1 + R.length = E.U.length)
    (hx : O18Inc (i :: (L ++ x :: R))) (hy : O18Inc (i :: (L ++ y :: R))) :
    a.v (i :: (L ++ x :: R)) = a.v (i :: (L ++ y :: R)) := by
  by_cases same : x = y
  · rw [same]
  let P := E.U.take L.length
  let Q := E.U.drop L.length
  have eq : E.U = P ++ Q := (List.take_append_drop _ _).symm
  have len : P.length = L.length := by simp [P,Nat.min_eq_left (by omega : L.length ≤ E.U.length)]
  obtain ⟨z,R',hz⟩ := List.exists_cons_of_ne_nil (show Q ≠ [] from by
    intro h; rw [h,List.append_nil] at eq; have := congrArg List.length eq; omega)
  rw [hz] at eq
  have len' : R'.length = R.length := by
    have el := congrArg List.length eq
    rw [List.length_append,List.length_cons] at el
    omega
  obtain ⟨M,N,u,v,em,en,ne,hu,hv,h⟩ := o18Collision E P R' z eq
  exact E.transfer 0 i u v x y M N L R (by omega) (by omega) (by omega) ne same hu hv hx hy h

def O18Uniform (a : O18Alphabet k h) (t : ℕ) : Prop :=
  ∀ i P Q, P.length = t → Q.length = t → O18Inc (i::P) → O18Inc (i::Q) →
    a.v (i::P) = a.v (i::Q)

/-- Shift the next coordinate down to the smallest permissible value.
Doing this from left to right reaches the canonical tuple. -/
theorem o18Tighten (E : O18Edge a) (i : ℕ) (P L : List ℕ) (s : ℕ)
    (size : L.length + P.length = E.U.length)
    (inc : O18Inc (i :: (L ++ P)))
    (lower : ∀ x ∈ i :: L, x < s) (upper : ∀ x ∈ P, s ≤ x) :
    a.v (i :: (L ++ P)) = a.v (i :: (L ++ List.range' s P.length)) := by
  induction P generalizing L s with
  | nil => simp
  | cons x P ih =>
    have sx := upper x (by simp)
    have hp := (List.pairwise_append.mp (List.pairwise_cons.mp inc).2).2.1
    have hx := (List.pairwise_cons.mp hp).1
    have inc' : O18Inc (i :: (L ++ s :: P)) := by
      have fst := (List.pairwise_append.mp (show O18Inc ((i :: L) ++ x :: P) from inc)).1
      exact List.pairwise_append.mpr ⟨fst,List.pairwise_cons.mpr
        ⟨fun y hy => lt_of_le_of_lt sx (hx y hy),(List.pairwise_cons.mp hp).2⟩,by
          intro y hy z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lower y hy
          · exact lt_trans (lower y hy) (lt_of_le_of_lt sx (hx z hz))⟩
    rw [o18Change E (y := s) (by rw [List.length_cons] at size; omega) inc inc']
    have step := ih (L ++ [s]) (s+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using size) (by simpa using inc') (by
      intro y hy
      change y ∈ (i::L) ++ [s] at hy
      rcases List.mem_append.mp hy with prev | last
      · exact Nat.lt_succ_of_lt (lower y prev)
      · simp at last; omega) (fun y hy => lt_of_le_of_lt sx (hx y hy))
    simpa [List.range'_succ] using step

theorem o18Base (E : O18Edge a) : O18Uniform a E.U.length := by
  intro i P Q hp hq inc inc'
  have go (S : List ℕ) (hs : S.length = E.U.length) (good : O18Inc (i::S)) :
      a.v (i::S) = a.v (i :: List.range' (i+1) E.U.length) := by
    rw [← hs]
    exact o18Tighten E i S [] (i+1) (by simp [hs]) good (by simp)
      (fun x hx => (List.pairwise_cons.mp good).1 x hx)
  exact (go P hp inc).trans (go Q hq inc').symm

theorem o18Range (i n : ℕ) : O18Inc (i :: List.range' (i+1) n) := by
  rw [← List.range'_succ]
  exact List.pairwise_lt_range'

/-- Independence at t+1. Replace a word by another one with the same
first auxiliary letter, ending at a prescribed large e. Then use the
independence at t at the original layer and substitute e. -/
theorem o18Lift {t : ℕ} (positive : 0 < t) (u : O18Uniform a t) :
    O18Uniform a (t+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  intro i P Q lp lq gp gq
  obtain ⟨x,P,rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by intro ep; simp [ep] at lp)
  obtain ⟨y,Q,rfl⟩ := List.exists_cons_of_ne_nil (show Q ≠ [] by intro eq; simp [eq] at lq)
  let T := fun z => z :: List.range' (z+1) n
  have prep (z : ℕ) (hz : i < z) : O18Inc (i::T z) := o18Prepend hz (o18Range z n)
  have ix := (List.pairwise_cons.mp gp).1 x (by simp)
  have iy := (List.pairwise_cons.mp gq).1 y (by simp)
  obtain ⟨e,_,ex,ey⟩ := o18Extension _ _ (prep x ix) (prep y iy) 0
  have move (z : ℕ) (R : List ℕ) (lr : (z::R).length = (n+1)+1)
      (gr : O18Inc (i::z::R)) (he : O18Inc ((i::T z) ++ [e])) :
      a.v (i::z::R) = a.ext e (a.v (i::T z)) := by
    have rest : a.v (z::R) = a.v (T z ++ [e]) :=
      u z R _ (Nat.succ.inj lr) (by simp) (List.pairwise_cons.mp gr).2
        (List.pairwise_cons.mp he).2
    rw [a.append _ _ he]
    change a.v (i::z::R) = a.v (i::(T z ++ [e]))
    rw [← a.cons _ _ gr,← a.cons i (T z ++ [e]) he,rest]
  have middle := u i (T x) (T y) (by simp [T]) (by simp [T]) (prep x ix) (prep y iy)
  rw [move x P lp gp ex, move y Q lq gq ey,middle]

theorem o18All (E : O18Edge a) (t : ℕ) : O18Uniform a (E.U.length + t) := by
  induction t with
  | zero => exact o18Base E
  | succ t ih => exact o18Lift (t := E.U.length+t) (Nat.add_pos_left (o18Nonsibling E) _) ih

/-- A specific choice of representative for c_{i,r+t}. -/
def o18Rep (E : O18Edge a) (i t : ℕ) := i :: List.range' (i+1) (E.U.length+t)

theorem o18Good (E : O18Edge a) (i t : ℕ) : O18Inc (o18Rep E i t) :=
  o18Range _ _

theorem o18First22 (E : O18Edge a) (i j t : ℕ) (lt : i < j) :
    a.f i (a.v (o18Rep E j t)) = a.v (o18Rep E i (t+1)) := by
  have good := o18Prepend lt (o18Good E j t)
  rw [a.cons i (o18Rep E j t) good]
  exact o18All E (t+1) i (o18Rep E j t) (List.range' (i+1) (E.U.length+(t+1))) (by simp [o18Rep,Nat.add_assoc]) (by simp)
    good (o18Good E i (t+1))

theorem o18Second22 (E : O18Edge a) (i t e : ℕ) (late : O18Inc (o18Rep E i t ++ [e])) :
    a.ext e (a.v (o18Rep E i t)) = a.v (o18Rep E i (t+1)) := by
  rw [a.append _ _ late]
  exact o18All E (t+1) i (List.range' (i+1) (E.U.length+t) ++ [e])
    (List.range' (i+1) (E.U.length+(t+1))) (by simp [Nat.add_assoc]) (by simp)
    late (o18Good E i (t+1))

/-- Assemble the reduced comparison graph and instantiate (21). -/
theorem o18Reduce (E : O18Edge a) : Nonempty (O18Words k h) := by
  let c := fun i t => a.v (o18Rep E i t)
  refine ⟨{
    V := a.V
    G := a.G
    clique := a.clique
    c := c
    distinct := fun i j t u eq =>
      a.distinct i j _ _ (o18Good E i t) (o18Good E j u) eq
    f := a.f
    arrow := fun i j t lt => a.arrow _ _ (o18Prepend lt (o18Good E j t))
    step := o18First22 E
    shiftEq := ?_
    shiftAdj := ?_
    ord := a.ord
    ltNe := a.ltNe
    trans := a.trans
    compare := fun _ _ => a.compare _ _
    shiftOrd := ?_
    b := a.b
    cap := ?_
    forced := ?_ }⟩
  · intro i t u eq
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E i t) (o18Good E i u) 0
    unfold c at *
    rw [← o18Second22 E i t e et,← o18Second22 E i u e eu,eq]
  · intro i j t u
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E j t) (o18Good E i u) 0
    unfold c
    rw [← o18Second22 E j t e et,← o18Second22 E i u e eu]
    exact a.shiftAdj _ _ _ et eu
  · intro i t u cmp
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E i t) (o18Good E i u) 0
    unfold c
    rw [← o18Second22 E i t e et,← o18Second22 E i u e eu]
    exact a.shiftOrd _ _ _ et eu cmp
  · classical
    intro i j lt P inj adj
    have lower := (List.pairwise_cons.mp (o18Prepend lt (o18Good E j 0))).1
    rw [← Finset.card_image_of_injOn inj]
    apply a.cap i (o18Rep E j 0) (o18Good E j 0) lower
    · intro x hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨List.range' (i+1) (E.U.length+t),o18Good E i t,rfl⟩
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact adj t ht
  · intro i t mono _ edges
    let P := fun l => List.range' (i l+1) (E.U.length+t l)
    let W := fun l j => List.range' (j+1) (E.U.length+t (l+1))
    obtain ⟨l,hl,force⟩ := a.forced i P W mono
      (fun l => o18Good E (i l) (t l)) (fun l j => o18Good E j (t (l+1))) edges
    refine ⟨l,hl,?_⟩
    intro j lo hi adj step
    obtain ⟨m,hm⟩ := force j lo hi adj
    obtain ⟨e,he,late,_⟩ := o18Extension _ _ (o18Good E j (t (l+1)))
      (o18Good E j (t (l+1))) m
    have ex := o18Second22 E j (t (l+1)) e late
    exact (hm e he (step.trans ex.symm)).trans ex

/-- Outstanding steps in the ordinary argument. One must realize
the late-word comparison graph with the substitution and marking tests,
thin the indices, and exhibit the unwanted edge pair on disjoint
branches. This proposition does not assume common values or (22). -/
def O18RamseyStage {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ h, ∃ a : O18Alphabet k h, Nonempty (O18Edge a)

theorem o18MiddleFromRamsey {W : Type} {T : SimpleGraph W} {k : ℕ}
    (stage : O18RamseyStage T k) : O18Middle T k := by
  intro g free clique play
  obtain ⟨h,a,⟨edge⟩⟩ := stage g free clique play
  exact ⟨h,o18Reduce edge⟩

theorem ordinary18FromRamsey {W : Type} {T : SimpleGraph W} {k : ℕ}
    (stage : O18RamseyStage T k) : Ordinary18 T k :=
  ordinary18FromMiddle (o18MiddleFromRamsey stage)

/-- Marking rule in the superposition of paths, counting height
backwards from the bottom. Every marked vertex has M distinct children
marked one step earlier, unless its remaining height is zero. -/
def O18Marked {V : Type} (R : V → V → Prop) (M : ℕ) : ℕ → V → Prop
  | 0, _ => True
  | t+1, v => M ≤ Set.ncard {u | R v u ∧ O18Marked R M t u}

/-- Given unmarked roots, finitely many labels suffice to identify a
step and recover its child from its parent for every path. The decoding
is common to all the paths in the finite forest and uses hM labels. -/
theorem o18Mark {V : Type} [Finite V] (R : V → V → Prop) (M h : ℕ) :
    ∃ decode : Fin h → Fin M → V → V,
      ∀ p : ℕ → V, (∀ l, l < h → R (p l) (p (l+1))) → ¬ O18Marked R M h (p 0) →
        ∃ l : Fin h, ∃ c : Fin M, p (l.val+1) = decode l c (p l.val) := by
  classical
  let S := fun (l : Fin h) (v : V) =>
    {u | R v u ∧ O18Marked R M (h-(l.val+1)) u ∧ ¬ O18Marked R M (h-l.val) v}
  have bound (l : Fin h) (v : V) : Set.ncard (S l v) ≤ M := by
    by_cases hv : O18Marked R M (h-l.val) v
    · have empty : S l v = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => hu.2.2 hv
      simp [empty]
    · rw [show h-l.val = (h-(l.val+1))+1 by omega,O18Marked] at hv
      have sub : S l v ⊆ {u | R v u ∧ O18Marked R M (h-(l.val+1)) u} :=
        fun _ hu => ⟨hu.1,hu.2.1⟩
      exact (Set.ncard_le_ncard sub).trans (le_of_not_ge hv)
  have code (l : Fin h) (v : V) :
      ∃ f : Fin M → V, ∀ u ∈ S l v, ∃ c, u = f c := by
    let := Fintype.ofFinite (S l v)
    have sz : Fintype.card (S l v) ≤ Fintype.card (Fin M) := by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact bound l v
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le sz
    let r := fun c => if h : ∃ u, f u = c then h.choose.val else v
    refine ⟨r,fun x hx => ⟨f ⟨x,hx⟩,?_⟩⟩
    unfold r
    split
    next h => exact (congrArg Subtype.val (f.injective h.choose_spec)).symm
    next h => exact (h ⟨⟨x,hx⟩,rfl⟩).elim
  choose D hd using code
  refine ⟨fun l c v => D l v c,?_⟩
  intro p path root
  let P := fun l => O18Marked R M (h-l) (p l)
  have ex : ∃ l ≤ h, P l := ⟨h,le_rfl,by simp [P,O18Marked]⟩
  let m := Nat.find ex
  obtain ⟨le,yes⟩ := Nat.find_spec ex
  have bound' : m ≤ h := le
  have yes' : P m := yes
  have pos : 0 < m := by
    by_contra! bad
    have eq : m = 0 := Nat.eq_zero_of_le_zero bad
    rw [eq] at yes'
    exact root yes'
  let l : Fin h := ⟨m-1,by omega⟩
  have next : l.val+1 = m := Nat.sub_add_cancel pos
  have no : ¬ P l.val := by
    intro prev
    have hm : m ≤ l.val := Nat.find_min' ex ⟨l.isLt.le,prev⟩
    omega
  exact ⟨l,hd l (p l.val) (p (l.val+1)) ⟨path _ l.isLt,by rw [next]; exact yes',no⟩⟩

end GS

/-! ### Upstream module `GSProof/Ordered.lean` -/

/-!
Appendix A, Lemma 18 for either orientation of the minimum-colour arrows.
Use the same terminal argument as OrdinaryMore by retaining only arrows
from later to earlier layers before forgetting their direction.
-/

namespace GS
variable {W : Type} {T : SimpleGraph W} {a : ℕ}

abbrev A18Rows (f : ℕ → Frame T a) := ∀ n, Set (f n).g.V
abbrev A18Base (f : ℕ → Frame T a) (n : ℕ) : Graph := ⟨(f n).g.V,(f n).g.fin,(f n).H⟩
abbrev A18Rich {f : ℕ → Frame T a} (X : A18Rows f) := O18Rich (g := A18Base f) X
abbrev A18History (f : ℕ → Frame T a) := List (A18Rows f × ℕ)

def A18Goal (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) : Prop :=
  ∃ β : ℕ → ℕ, ∀ m, ∃ i, ∃ Y ⊆ X i, m < χ (f i).H Y ∧ (f i).sparse e Y β

/-- Preserve the original arrow relation on arbitrary restrictions. -/
structure A18Tower (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) where
  Y : ℕ → A18Rows f
  A : ℕ → A18Rows f
  b : ℕ → ℕ
  rich : ∀ i, A18Rich (f := f) (Y i)
  first : Y 0 = X
  nesting : Antitone Y
  inside : ∀ i, A i ≤ Y i
  layer : ∀ i n, ∀ x ∈ Y (i+1) n, x ∉ A i n ∧
    1 ≤ {y | y ∈ A i n ∧ (f n).dir e x y}.ncard ∧
    {y | y ∈ A i n ∧ (f n).dir e x y}.ncard ≤ b i

def A18Play (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) : Prop :=
  ∀ rule : A18History f → A18Rows f → Prop,
    (∀ L Y, A18Rich (f := f) Y → ∃ Z ≤ Y, A18Rich (f := f) Z ∧ rule L Z) →
    ∃ (t : A18Tower (f := f) e X) (L : ℕ → A18History f), L 0 = [] ∧
      ∀ i, L (i+1) = (t.A i,t.b i) :: L i ∧ rule (L (i+1)) (t.Y (i+1))

variable {e : Bool} {f : ℕ → Frame T a} {X : A18Rows f}

theorem a18Next (no : ¬ A18Goal (f := f) e X) (Y : A18Rows f) (sub : Y ≤ X)
    (hy : A18Rich (f := f) Y) :
    ∃ (b : ℕ) (A Z : A18Rows f), A ≤ Y ∧ Z ≤ Y ∧ A18Rich (f := f) Z ∧
      ∀ n, ∀ x ∈ Z n, x ∉ A n ∧ 1 ≤ {y | y ∈ A n ∧ (f n).dir e x y}.ncard ∧
        {y | y ∈ A n ∧ (f n).dir e x y}.ncard ≤ b := by
  classical
  let B := fun n (S : Set (f n).g.V) (t : ℕ) =>
    {x | x ∈ Y n ∧ x ∉ S ∧ 1 ≤ {y | y ∈ S ∧ (f n).dir e x y}.ncard ∧
      {y | y ∈ S ∧ (f n).dir e x y}.ncard ≤ t}
  have fail : ¬ ∀ t, ∃ b, ∀ n (S : Set (f n).g.V), S ⊆ Y n →
      χ (f n).H (B n S t) ≤ b := by
    intro h
    choose β bound using h
    apply no
    refine ⟨β,fun m => ?_⟩
    obtain ⟨n,hn⟩ := hy m
    exact ⟨n,Y n,sub n,hn,fun C hc t => bound t n C hc⟩
  push Not at fail
  obtain ⟨t,ht⟩ := fail
  have maxC (n : ℕ) : ∃ C ⊆ Y n, ∀ S ⊆ Y n, χ (f n).H (B n S t) ≤ χ (f n).H (B n C t) := by
    have fin : {S | S ⊆ Y n}.Finite := (Set.toFinite (Y n)).powerset
    obtain ⟨C,hC,hmax⟩ := fin.toFinset.exists_max_image (fun S => χ (f n).H (B n S t))
      ⟨∅,fin.mem_toFinset.mpr (Set.empty_subset _)⟩
    exact ⟨C,fin.mem_toFinset.mp hC,fun S hS => hmax S (fin.mem_toFinset.mpr hS)⟩
  choose A ha maj using maxC
  refine ⟨t,A,fun n => B n (A n) t,ha,fun n _ h => h.1,?_,fun _ _ h => h.2⟩
  intro m
  obtain ⟨n,C,hc,hn⟩ := ht m
  exact ⟨n,hn.trans_le (maj n C hc)⟩

theorem a18Tower (start : ∀ n, n < χ (f n).H (X n))
    (no : ¬ A18Goal (f := f) e X) : A18Play (f := f) e X := by
  classical
  intro rule thin
  let D := {Y : A18Rows f // Y ≤ X ∧ A18Rich (f := f) Y} × A18History f
  have step (J : D) :
      ∃ (K : D) (b : ℕ) (A : A18Rows f), A ≤ J.1.val ∧ K.1.val ≤ J.1.val ∧
        (K.2 = (A,b) :: J.2 ∧ rule K.2 K.1.val) ∧
        ∀ n, ∀ x ∈ K.1.val n, x ∉ A n ∧ 1 ≤ {y | y ∈ A n ∧ (f n).dir e x y}.ncard ∧
          {y | y ∈ A n ∧ (f n).dir e x y}.ncard ≤ b := by
    obtain ⟨b,A,Y,ha,hy,hY,h⟩ := a18Next no _ J.1.property.1 J.1.property.2
    obtain ⟨Z,hz,hZ,r⟩ := thin ((A,b)::J.2) Y hY
    exact ⟨(⟨Z,hz.trans (hy.trans J.1.property.1),hZ⟩,(A,b)::J.2),b,A,ha,hz.trans hy,
      ⟨rfl,r⟩,fun n x hx => h n x (hz n hx)⟩
  let base : D := (⟨X,le_rfl,fun n => ⟨n,start n⟩⟩,[])
  let Y : ℕ → D := Nat.rec base fun _ x => (step x).choose
  choose b A ha le r h using fun i => (step (Y i)).choose_spec
  exact ⟨⟨fun i => (Y i).1.val,A,b,fun i => (Y i).1.property.2,rfl,
    antitone_nat_of_succ_le le,ha,h⟩,fun i => (Y i).2,rfl,r⟩

end GS

/-! ### Upstream module `GSProof/Limit.lean` -/

/-! A limit of compatible finite word comparisons. No infinitary graph
compactness principle is added to the kernel. -/
namespace GS
namespace Limit

def Fits (P : List ℕ) (n : ℕ) := O18Inc P ∧ ∀ i ∈ P, i < n

structure Table (k h : ℕ) where
  g : ℕ → Graph
  val : ∀ n, List ℕ → (g n).V
  rank : ∀ n, (g n).V → ℕ
  mono : ∀ n, Function.Injective (rank n)
  clique : ∀ n, (g n).G.CliqueFree (k+1)
  b : ℕ → ℕ
  cap : ∀ n i Q, Fits (i::Q) n →
    ∀ S : Finset (g n).V, (∀ x ∈ S, ∃ U, Fits (i::U) n ∧ val n (i::U) = x) →
      (∀ x ∈ S, (g n).G.Adj (val n Q) x) → S.card ≤ b i
  sep : ∀ n i j P Q, Fits (i::P) n → Fits (j::Q) n → val n (i::P) = val n (j::Q) → i = j
  arrow : ∀ n i P, Fits (i::P) n → (g n).G.Adj (val n P) (val n (i::P))
  pre : ∀ n i P Q, Fits (i::P) n → Fits (i::Q) n → val n P = val n Q →
    val n (i::P) = val n (i::Q)
  agree : ∀ m n P Q, Fits P m → Fits Q m → m ≤ n →
    (rank m (val m P) < rank m (val m Q) ↔ rank n (val n P) < rank n (val n Q)) ∧
    ((g m).G.Adj (val m P) (val m Q) ↔ (g n).G.Adj (val n P) (val n Q))
  shift : ∀ n e P Q, Fits P e → Fits Q e → e < n →
    (rank n (val n P) < rank n (val n Q) ↔
      rank n (val n (P ++ [e])) < rank n (val n (Q ++ [e]))) ∧
    ((g n).G.Adj (val n P) (val n Q) ↔
      (g n).G.Adj (val n (P ++ [e])) (val n (Q ++ [e])))
  force : ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      ((g n).G.Adj (val n (i m :: P m)) (val n (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, (g n).G.Adj (val n (j :: W l j)) (val n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        val n (j :: i (l+1) :: P (l+1)) = val n ((j :: W l j) ++ [e]) →
        val n (j :: W l j) = val n ((j :: W l j) ++ [e])
end Limit
end GS

/-! ### Upstream module `GSProof/Batch.lean` -/

namespace GS.Batch
open _root_.SimpleGraph Limit

structure Ctx where
  g : ℕ → Graph
  R : ∀ n, (g n).V → (g n).V → Prop
  sub : ∀ n x y, R n x y → (g n).G.Adj x y

abbrev Rows (c : Ctx) := O18Rows c.g
abbrev Rich (c : Ctx) (Y : Rows c) := O18Rich (g := c.g) Y
variable (c : Ctx)

def Valid (m : ℕ) (A : ℕ → Rows c) (b : ℕ → ℕ) (Y : Rows c) :=
  ∀ i, i < m → ∀ n x, (x ∈ Y n ∨ ∃ j, i < j ∧ j < m ∧ x ∈ A j n) →
    x ∉ A i n ∧ 1 ≤ {y | y ∈ A i n ∧ c.R n x y}.ncard ∧
      {y | y ∈ A i n ∧ c.R n x y}.ncard ≤ b i

noncomputable def pick (S : Rows c) (n : ℕ) (x : (c.g n).V) : (c.g n).V := by
  classical
  exact if h : ∃ y ∈ S n, c.R n x y then h.choose else x

noncomputable def eval (A : ℕ → Rows c) (n : ℕ) : List ℕ → (c.g n).V → (c.g n).V
  | [], x => x
  | i::P, x => pick c (A i) n (eval A n P x)

/-- Formula (21), within one finite stage and for all intermediate words. -/
def Force (h m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, l ≤ h → Fits (i l :: P l) m) →
    (∀ n, ∀ x ∈ Y n, ∀ l r, l < r → r ≤ h →
      (c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) → ∀ W, Fits (j::W) m →
      ∀ n, ∀ x ∈ Y n, ∀ y ∈ Y n,
        c.R n (eval c A n (j::W) x) (eval c A n (i l :: P l) x) →
        eval c A n (j :: i (l+1) :: P (l+1)) x = eval c A n (j::W) y →
        eval c A n (j::W) x = eval c A n (j::W) y

def Unique (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ i j P Q, i < j → Fits (i::P) m → Fits (j::Q) m → ∀ n, ∀ x ∈ Y n, ∀ y ∈ Y n,
    c.R n (eval c A n (j::Q) x) (eval c A n (i::P) x) →
    c.R n (eval c A n (j::Q) y) (eval c A n (i::P) y) →
    eval c A n (j::Q) x = eval c A n (j::Q) y →
    eval c A n (i::P) x = eval c A n (i::P) y

def Stable (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ P Q, Fits P m → Fits Q m → ∀ n, ∀ x ∈ Y n, ∀ n', ∀ y ∈ Y n',
    (c.R n (eval c A n P x) (eval c A n Q x) ↔ c.R n' (eval c A n' P y) (eval c A n' Q y))

def Partition (h : ℕ) := ∀ m A b Y, Valid c m A b Y → Rich c Y → Unique c m A Y → Stable c m A Y →
  ∃ Z ≤ Y, Rich c Z ∧ Force c h m A Z

variable {c} {m n : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}

theorem lands (valid : Valid c m A b Y) {i : ℕ} {P : List ℕ}
    (fit : Fits (i::P) m) {x : (c.g n).V} (hx : x ∈ Y n) :
    eval c A n (i::P) x ∈ A i n ∧ c.R n (eval c A n P x) (eval c A n (i::P) x) := by
  classical
  induction P generalizing i with
  | nil =>
    have h := (valid i (fit.2 i List.mem_cons_self) n x (Or.inl hx)).2.1
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
    have ex : ∃ z ∈ A i n, c.R n x z := ⟨y,hy⟩
    change pick c (A i) n x ∈ A i n ∧ c.R n x (pick c (A i) n x)
    rw [pick,dite_eq_left ex]
    exact ex.choose_spec
  | cons j Q ih =>
    have ij := (List.pairwise_cons.mp fit.1).1 j List.mem_cons_self
    have fit' : Fits (j::Q) m :=
      ⟨(List.pairwise_cons.mp fit.1).2,fun t ht => fit.2 t (List.mem_cons_of_mem i ht)⟩
    have h := (valid i (fit.2 i List.mem_cons_self) n _
      (Or.inr ⟨j,ij,fit'.2 _ List.mem_cons_self,(ih fit').1⟩)).2.1
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
    have ex : ∃ z ∈ A i n, c.R n (eval c A n (j::Q) x) z := ⟨y,hy⟩
    rw [eval,pick,dite_eq_left ex]
    exact ex.choose_spec

abbrev Word (m : ℕ) := {P : List ℕ // Fits P m}

instance wordFinite (m : ℕ) : Finite (Word m) := by
  let map := fun P : Word m => (⟨P.val.toFinset,show P.val.toFinset ⊆ Finset.range m from
    fun _ hx => Finset.mem_range.mpr (P.property.2 _ (List.mem_toFinset.mp hx))⟩ :
      {S : Finset ℕ // S ⊆ Finset.range m})
  have : Finite {S : Finset ℕ // S ⊆ Finset.range m} := by
    exact Finite.of_injective (fun (S : {S : Finset ℕ // S ⊆ Finset.range m}) =>
      (⟨S.val, Finset.mem_powerset.mpr S.property⟩ : (Finset.range m).powerset)) (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
  apply Finite.of_injective map
  intro x y e
  have eq : x.val.toFinset = y.val.toFinset := congrArg Subtype.val e
  apply Subtype.ext
  exact List.SortedLT.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr x.property.1)
    (List.sortedLT_iff_pairwise.mpr y.property.1)
    (fun _ => by rw [← List.mem_toFinset,eq,List.mem_toFinset])

def ordinary (g : ℕ → Graph) : Ctx :=
  ⟨g,fun n => (g n).G.Adj,fun _ _ _ => id⟩

def arrow {W : Type} {T : SimpleGraph W} {k : ℕ} (e : Bool) (f : ℕ → Frame T k) : Ctx :=
  ⟨A18Base f,fun n => (f n).dir e,fun n _ _ r => ((f n).adj_iff_dir e _ _).mpr (Or.inl r)⟩

structure Tower (c : Ctx) (h : ℕ) where
  X : ℕ → Rows c
  A : ℕ → Rows c
  b : ℕ → ℕ
  nesting : Antitone X
  inside : ∀ i, A i ≤ X i
  valid : ∀ m, Valid c m A b (X m)
  stable : ∀ m, Stable c m A (X m)
  force : ∀ m, Force c h m A (X m)
  r : ℕ → ℕ
  x : ∀ m, (c.g (r m)).V
  mem : ∀ m, x m ∈ X m (r m)

variable {h : ℕ} (t : Tower c h)

noncomputable abbrev Tower.v (m : ℕ) (P : List ℕ) := eval c t.A (t.r m) P (t.x m)

def Tower.FinalForce :=
  ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      (c.R (t.r n) (t.v n (i m :: P m)) (t.v n (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, c.R (t.r n) (t.v n (j :: W l j)) (t.v n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        t.v n (j :: i (l+1) :: P (l+1)) = t.v n ((j :: W l j) ++ [e]) →
        t.v n (j :: W l j) = t.v n ((j :: W l j) ++ [e])

theorem eval_append (A : ℕ → Rows c) (n : ℕ) (P : List ℕ) (e : ℕ) (x : (c.g n).V) :
    eval c A n (P ++ [e]) x = eval c A n P (pick c (A e) n x) := by
  induction P with
  | nil => rfl
  | cons i P ih => simp only [List.cons_append,eval,ih]

end GS.Batch

/-! ### Upstream module `GSProof/Model.lean` -/

namespace GS.Limit
open _root_.SimpleGraph
noncomputable section
variable {k h : ℕ} (D : Table k h) {P Q : List ℕ} {m n : ℕ}

def size (P : List ℕ) := P.toFinset.sup (· + 1)

theorem fits (p : O18Inc P) (le : size P ≤ n) : Fits P n :=
  ⟨p,fun _ hi => (Finset.le_sup (f := (· + 1)) (List.mem_toFinset.mpr hi)).trans le⟩

theorem Fits.up (hp : Fits P m) (le : m ≤ n) : Fits P n :=
  ⟨hp.1,fun i hi => (hp.2 i hi).trans_le le⟩

theorem Fits.tail {i} (hp : Fits (i :: P) n) : Fits P n :=
  ⟨(List.pairwise_cons.mp hp.1).2,fun j hj => hp.2 j (by simp [hj])⟩

theorem Fits.append (hp : Fits P m) (lt : m < n) : Fits (P ++ [m]) n := by
  refine ⟨o18Extend hp.1 hp.2,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact (hp.2 i h).trans lt
  · rwa [List.mem_singleton.mp h]

theorem initial {e : ℕ} (p : O18Inc (P ++ [e])) : Fits P e := by
  obtain ⟨a,_,b⟩ := List.pairwise_append.mp p
  exact ⟨a, fun i hi => b i hi e (by simp)⟩

def Aliases (P : List ℕ) : Set (List ℕ) :=
  {Q | O18Inc Q ∧ ∃ m, ∀ n ≥ m, D.val n P = D.val n Q}

def Carrier := Set.range (fun p : {P : List ℕ // O18Inc P} => Aliases D p.val)

abbrev V := ↥(Carrier D)

def rep (x : V D) : List ℕ := (Classical.choose x.property).val

theorem valid (x : V D) : O18Inc (rep D x) := (Classical.choose x.property).property

theorem actual (x : V D) : Aliases D (rep D x) = x.val := Classical.choose_spec x.property

open scoped Classical in
def value (P : List ℕ) : V D :=
  if p : O18Inc P then ⟨Aliases D P, ⟨⟨P,p⟩,rfl⟩⟩
  else ⟨Aliases D [],⟨⟨[],List.Pairwise.nil⟩,rfl⟩⟩

theorem val_eq (hp : O18Inc P) : (value D P).val = Aliases D P := by
  simp [value,hp]

theorem represent (x : V D) : value D (rep D x) = x :=
  Subtype.ext ((val_eq D (valid D x)).trans (actual D x))

theorem eq_eventual (hp : O18Inc P) (hq : O18Inc Q) :
    value D P = value D Q ↔ ∃ m, ∀ n ≥ m, D.val n P = D.val n Q := by
  rw [Subtype.ext_iff,val_eq D hp,val_eq D hq]
  constructor
  · intro h
    have mem : Q ∈ Aliases D Q := ⟨hq,0,fun _ _ => rfl⟩
    rw [← h] at mem
    exact mem.2
  · rintro ⟨m,hm⟩
    ext R
    constructor
    · rintro ⟨hr,t,ht⟩
      exact ⟨hr,max m t,fun n hn => (hm n (by omega)).symm.trans (ht n (by omega))⟩
    · rintro ⟨hr,t,ht⟩
      exact ⟨hr,max m t,fun n hn => (hm n (by omega)).trans (ht n (by omega))⟩

theorem rankEq {α : Type} {r : α → ℕ} {x y : α} (inj : Function.Injective r) :
    x = y ↔ ¬ r x < r y ∧ ¬ r y < r x :=
  ⟨fun e => by simp [e],fun a => inj (by omega)⟩

theorem eq_at (hp : Fits P n) (hq : Fits Q n) :
    value D P = value D Q ↔ D.val n P = D.val n Q := by
  have iff (m : ℕ) (le : n ≤ m) : D.val n P = D.val n Q ↔ D.val m P = D.val m Q := by
    rw [rankEq (D.mono n),rankEq (D.mono m),(D.agree n m _ _ hp hq le).1,
      (D.agree n m _ _ hq hp le).1]
  rw [eq_eventual D hp.1 hq.1]
  exact ⟨fun ⟨m,h⟩ => (iff (max n m) (le_max_left _ _)).mpr (h _ (le_max_right _ _)),
    fun h => ⟨n,fun m le => (iff m le).mp h⟩⟩

def Event (r : ∀ n, (D.g n).V → (D.g n).V → Prop) (x y : V D) :=
  ∃ m, ∀ n ≥ m, r n (D.val n (rep D x)) (D.val n (rep D y))

theorem readAt (r : ∀ n, (D.g n).V → (D.g n).V → Prop)
    (hp : Fits P n) (hq : Fits Q n)
    (stable : ∀ t ≥ n, r n (D.val n P) (D.val n Q) ↔ r t (D.val t P) (D.val t Q)) :
    Event D r (value D P) (value D Q) ↔ r n (D.val n P) (D.val n Q) := by
  have aux (Z) (hz : O18Inc Z) := (eq_eventual D (valid D (value D Z)) hz).mp (represent D _)
  obtain ⟨m,hm⟩ := aux _ hp.1
  obtain ⟨u,hu⟩ := aux _ hq.1
  constructor
  · rintro ⟨v,hv⟩
    let t := n+m+u+v
    apply (stable t (by dsimp [t]; omega)).mpr
    rw [← hm t (by dsimp [t]; omega),← hu t (by dsimp [t]; omega)]
    exact hv t (by dsimp [t]; omega)
  · intro h
    refine ⟨n+m+u,fun t ht => ?_⟩
    rw [hm t (by omega),hu t (by omega)]
    exact (stable t (by omega)).mp h

def G : SimpleGraph (V D) where
  Adj := Event D (fun n => (D.g n).G.Adj)
  symm := ⟨fun _ _ ⟨m,hm⟩ => ⟨m,fun n hn => (hm n hn).symm⟩⟩
  loopless := ⟨fun _ ⟨m,hm⟩ => (hm m le_rfl).ne rfl⟩

def Lt := Event D (fun n x y => D.rank n x < D.rank n y)

theorem adj_at (hp : Fits P n) (hq : Fits Q n) :
    (G D).Adj (value D P) (value D Q) ↔ (D.g n).G.Adj (D.val n P) (D.val n Q) :=
  readAt D _ hp hq (fun t ht => (D.agree n t _ _ hp hq ht).2)

theorem lt_at (hp : Fits P n) (hq : Fits Q n) :
    Lt D (value D P) (value D Q) ↔ D.rank n (D.val n P) < D.rank n (D.val n Q) :=
  readAt D _ hp hq (fun t ht => (D.agree n t _ _ hp hq ht).1)

def atRow (n : ℕ) (x : V D) := D.val n (rep D x)

theorem row_eq (x y : V D) (a : size (rep D x) ≤ n) (b : size (rep D y) ≤ n) :
    x = y ↔ atRow D n x = atRow D n y := by
  simpa only [represent, atRow] using eq_at D (fits (valid D x) a) (fits (valid D y) b)

theorem row_adj (x y : V D) (a : size (rep D x) ≤ n) (b : size (rep D y) ≤ n) :
    (G D).Adj x y ↔ (D.g n).G.Adj (atRow D n x) (atRow D n y) := by
  simpa only [represent, atRow] using adj_at D (fits (valid D x) a) (fits (valid D y) b)

theorem free : (G D).CliqueFree (k+1) := by
  classical
  intro S h
  let n := S.sup (size ∘ rep D)
  have sz (x) (hx : x ∈ S) : size (rep D x) ≤ n := Finset.le_sup (f := size ∘ rep D) hx
  have inj : Set.InjOn (atRow D n) (↑S : Set (V D)) :=
    fun x hx y hy => (row_eq D x y (sz x hx) (sz y hy)).mpr
  apply D.clique n (S.image (atRow D n))
  refine ⟨?_,(Finset.card_image_of_injOn inj).trans h.card_eq⟩
  intro z hz t ht ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
  exact (row_adj D x y (sz x hx) (sz y hy)).mp
    (h.isClique hx hy (fun he => ne (congrArg _ he)))

theorem bound (i : ℕ) (q : O18Inc Q) (later : ∀ j ∈ Q, i < j)
    (S : Finset (V D)) (layer : ∀ x ∈ S, ∃ U, O18Inc (i::U) ∧ value D (i::U) = x)
    (meet : ∀ x ∈ S, (G D).Adj (value D Q) x) : S.card ≤ D.b i := by
  classical
  choose! U inc val using layer
  let n := (S.sup (fun x => size (i::U x))) + size (i::Q)
  have fq := fits (show O18Inc (i::Q) from List.pairwise_cons.mpr ⟨later,q⟩)
    (Nat.le_add_left _ _ : size (i::Q) ≤ n)
  have sz (x) (hx : x ∈ S) : Fits (i::U x) n :=
    fits (inc x hx) ((Finset.le_sup (f := fun x => size (i::U x)) hx).trans (Nat.le_add_right _ _))
  let f := fun x => D.val n (i::U x)
  have inj : Set.InjOn f (↑S : Set (V D)) := by
    intro x hx y hy he
    exact (val _ hx).symm.trans (((eq_at D (sz x hx) (sz y hy)).mpr he).trans (val _ hy))
  rw [← Finset.card_image_of_injOn inj]
  apply D.cap n i Q fq
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨U z,sz z hz,rfl⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (adj_at D fq.tail (sz z hz)).mp (by rw [val _ hz]; exact meet z hz)

open scoped Classical in
def act (r : List ℕ → List ℕ) (x : V D) :=
  if h : ∃ P, O18Inc (r P) ∧ value D P = x then value D (r h.choose) else x

theorem act_eq (r : List ℕ → List ℕ)
    (well : ∀ U Z, O18Inc (r U) → O18Inc (r Z) → value D U = value D Z →
      value D (r U) = value D (r Z))
    (p : O18Inc (r P)) : act D r (value D P) = value D (r P) := by
  have ex : ∃ Q, O18Inc (r Q) ∧ value D Q = value D P := ⟨P,p,rfl⟩
  unfold act
  rw [dite_eq_left ex]
  exact well _ _ ex.choose_spec.1 p ex.choose_spec.2

theorem cons {i} (p : O18Inc (i::P)) : act D (List.cons i) (value D P) = value D (i::P) := by
  refine act_eq D (List.cons i) ?_ p
  intro U Z a b eq
  let n := max (size (i::U)) (size (i::Z))
  have u : Fits (i::U) n := fits a (le_max_left _ _)
  have z : Fits (i::Z) n := fits b (le_max_right _ _)
  exact (eq_at D u z).mpr (D.pre _ _ _ _ u z ((eq_at D u.tail z.tail).mp eq))

theorem snoc {e} (p : O18Inc (P ++ [e])) :
    act D (· ++ [e]) (value D P) = value D (P ++ [e]) := by
  refine act_eq D (· ++ [e]) ?_ p
  intro U Z a b eq
  have lt := Nat.lt_succ_self e
  have u := initial a
  have z := initial b
  have eu := u.up lt.le
  have ez := z.up lt.le
  rw [eq_at D eu ez,rankEq (D.mono _)] at eq
  rw [eq_at D (u.append lt) (z.append lt),rankEq (D.mono _),
    ← (D.shift _ _ _ _ u z lt).1,← (D.shift _ _ _ _ z u lt).1]
  exact eq

theorem collapse (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (step : ∀ l, l < h → i l < i (l+1))
    (p : ∀ l, O18Inc (i l :: P l)) (w : ∀ l j, O18Inc (j :: W l j))
    (path : ∀ l m, l < m → m ≤ h →
      ((G D).Adj (value D (i m :: P m)) (value D (i l :: P l)) ↔ m = l+1)) :
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (G D).Adj (value D (j :: W l j)) (value D (i l :: P l)) →
      ∃ m, ∀ e, m ≤ e →
        act D (List.cons j) (value D (i (l+1) :: P (l+1))) =
          act D (· ++ [e]) (value D (j :: W l j)) →
        value D (j :: W l j) = act D (· ++ [e]) (value D (j :: W l j)) := by
  let N := (Finset.range (h+1)).sup (fun l => size (i l :: P l))
  have all (n) (hn : N ≤ n) (l) (hl : l ≤ h) : Fits (i l :: P l) n :=
    fits (p _) ((Finset.le_sup (f := fun l => size (i l :: P l))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans hn)
  obtain ⟨l,hl,c⟩ := D.force i P W step p w ⟨N,fun n hn l m lm mh =>
    (adj_at D (all _ hn m mh) (all _ hn l (by omega))).symm.trans (path _ _ lm mh)⟩
  refine ⟨l,hl,?_⟩
  intro j ij ji edge
  let A := j :: W l j
  let B := j :: i (l+1) :: P (l+1)
  have incB : O18Inc B := o18Prepend ji (p _)
  have incA : O18Inc A := w _ _
  obtain ⟨m,hm⟩ := c j ij ji ⟨N + size A,fun n hn =>
    (adj_at D (fits incA (by omega)) (all n (by omega) l hl.le)).mp edge⟩
  refine ⟨m + size A + size B,?_⟩
  intro e he
  have ta := fits incA (show size A ≤ e by omega)
  have tb := fits incB (show size B ≤ e+1 by omega)
  have te := ta.append (Nat.lt_succ_self e)
  rw [cons D incB,snoc D te.1]
  exact fun eq => (eq_at D (ta.up (Nat.le_succ _)) te).mpr
    (hm e (by omega) _ (Nat.lt_succ_self _) ((eq_at D tb te).mp eq))

def alphabet : O18Alphabet k h where
  V := V D
  G := G D
  clique := free D
  v := value D
  f := fun i => act D (List.cons i)
  ext := fun e => act D (· ++ [e])
  b := D.b
  distinct := by
    intro i j P Q a b eq
    have p := fits a (le_max_left _ (size (j::Q)))
    have q := fits b (le_max_right (size (i::P)) _)
    exact D.sep _ _ _ _ _ p q ((eq_at D p q).mp eq)
  arrow := by
    intro i P a
    have p := fits a le_rfl
    rw [cons D a, adj_at D p.tail p]
    exact D.arrow _ _ _ p
  cons := fun _ _ hp => cons D hp
  append := fun _ _ hp => snoc D hp
  ord := Lt D
  ltNe := by
    rintro x _ ⟨m,h⟩ rfl
    exact (h m le_rfl).ne rfl
  trans := by
    rintro x y z ⟨m,u⟩ ⟨n,v⟩
    exact ⟨m+n,fun t ht => (u t (by omega)).trans (v t (by omega))⟩
  compare := by
    intro x y ne
    have a := fits (valid D x) (le_max_left _ (size (rep D y)))
    have b := fits (valid D y) (le_max_right (size (rep D x)) _)
    rw [← represent D x,← represent D y,lt_at D a b,lt_at D b a]
    rw [← represent D x,← represent D y,ne_eq,eq_at D a b,rankEq (D.mono _)] at ne
    exact or_iff_not_imp_left.mpr (fun h => by_contra fun hn => ne ⟨h,hn⟩)
  shiftOrd := by
    intro P Q e hp hq
    have p := initial hp
    have q := initial hq
    have lt := Nat.lt_succ_self e
    rw [snoc D hp,snoc D hq,lt_at D (p.up lt.le) (q.up lt.le),
      lt_at D (p.append lt) (q.append lt)]
    exact (D.shift _ _ _ _ p q lt).1.mp
  shiftAdj := by
    intro P Q e hp hq
    have p := initial hp
    have q := initial hq
    have lt := Nat.lt_succ_self e
    rw [snoc D hp,snoc D hq,adj_at D (p.up lt.le) (q.up lt.le),
      adj_at D (p.append lt) (q.append lt)]
    exact (D.shift _ _ _ _ p q lt).2
  cap := fun _ _ => bound D _
  forced := collapse D
end
end GS.Limit

/-! ### Upstream module `GSProof/Stages.lean` -/

namespace GS.Batch
open _root_.SimpleGraph Limit
variable {c : Ctx} {m n h : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}

noncomputable def rank (c : Ctx) (n : ℕ) : (c.g n).V → ℕ :=
  letI := Fintype.ofFinite (c.g n).V
  fun x => ((Fintype.equivFin _ ) x).val

theorem rank_injective (c : Ctx) (n : ℕ) : Function.Injective (rank c n) := by
  let := Fintype.ofFinite (c.g n).V
  exact fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e)

def Ordered (c : Ctx) (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) : Prop :=
  ∀ P Q, Fits P m → Fits Q m → ∀ n, ∀ x ∈ Y n, ∀ n', ∀ y ∈ Y n',
    (rank c n (eval c A n P x) < rank c n (eval c A n Q x) ↔
      rank c n' (eval c A n' P y) < rank c n' (eval c A n' Q y))

def Tower.Sorted (t : Tower c h) := ∀ m, Ordered c m t.A (t.X m)

end GS.Batch

/-! ### Upstream module `GSProof/FinalForce.lean` -/

namespace GS.Batch
open Limit

/-- Passage from the finite-stage implication (21) to simultaneous
late comparisons. The freeness of the new index e lets us substitute an
argument from layer e in the same original summand. -/
theorem finalForce {c : Ctx} {h : ℕ} (t : Tower c h) : t.FinalForce := by
  rintro i P W inc hp hw ⟨N,path⟩
  let a := fun l => size (i l :: P l)
  let b := fun l j => size (j :: W l j)
  let r := fun l => (Finset.range (i (l+1))).sup (b l)
  let s := Finset.range (h+1)
  let M := N + s.sup a + s.sup r
  have le : N ≤ M := by unfold M; omega
  have p (l) (hl : l ≤ h) : Fits (i l :: P l) M := by
    have : a l ≤ s.sup a := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    exact fits (hp l) (this.trans (by unfold M; omega))
  have w (l) (hl : l < h) (j) (hj : j < i (l+1)) : Fits (j :: W l j) M := by
    have u : b l j ≤ r l := Finset.le_sup (f := b l) (Finset.mem_range.mpr hj)
    have v : r l ≤ s.sup r := Finset.le_sup (Finset.mem_range.mpr (by omega : l < h+1))
    exact fits (hw l j) ((u.trans v).trans (by unfold M; omega))
  have over_ (n) (hn : M ≤ n) : t.x n ∈ t.X M (t.r n) := t.nesting hn _ (t.mem n)
  obtain ⟨l,hl,step⟩ := t.force M i P inc p (by
    intro n x hx l u lu uh
    exact (t.stable M _ _ (p u uh) (p l (by omega)) n x hx _ _ (t.mem M)).trans
      (path M le l u lu uh))
  refine ⟨l,hl,?_⟩
  rintro j lt hi ⟨D,hd⟩
  have tw := w l hl j hi
  refine ⟨M,?_⟩
  intro e he n hn eq
  have hx := over_ n (he.trans hn.le)
  have fit : Fits [e] n := ⟨List.pairwise_singleton _ _,by simpa⟩
  have mem := (lands (t.valid n) fit (t.mem n)).1
  have hy : pick c (t.A e) (t.r n) (t.x n) ∈ t.X M (t.r n) :=
    t.nesting he _ (t.inside e _ mem)
  have meet := (t.stable M _ _ tw (p l hl.le) _ _ (over_ (M+D) (by omega)) _ _ hx).mp
    (hd (M+D) (by omega))
  unfold Tower.v at eq ⊢
  rw [eval_append] at eq ⊢
  exact step j lt hi _ tw _ _ hx _ hy meet eq

end GS.Batch

/-! ### Upstream module `GSProof/Infinite.lean` -/

/-!
Infinite Ramsey theorem, in the word form needed in Appendix A.
One colour may encode a finite table of comparisons of all pairs of
subsequences. Substituting a common increasing relabelling of letters
preserves the argument on lists of every retained length.
-/

namespace GS
namespace IndexRamsey
variable {C : Type} [Finite C]

def Fixed (c : List ℕ → C) (k : ℕ) (S : Set ℕ) (a : C) : Prop :=
  ∀ L : List ℕ, L.length = k → O18Inc L → (∀ x ∈ L, x ∈ S) → c L = a

abbrev Res := {S : Set ℕ // S.Infinite}

/-- The nested sets retain homogeneous tails for each possible first
letter. A final use of infinite pigeonhole makes these colours equal. -/
theorem one (k : ℕ) (S : Set ℕ) (hs : S.Infinite) (c : List ℕ → C) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ a, Fixed c k T a := by
  classical
  induction k generalizing S c with
  | zero =>
    refine ⟨S,Set.Subset.rfl,hs,c [],?_⟩
    intro L len _ _
    rw [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    have step (A : Res) : ∃ (i : ℕ) (B : Res) (a : C), i ∈ A.val ∧ B.val ⊆ A.val ∧
        (∀ j ∈ B.val, i < j) ∧ Fixed (fun L => c (i::L)) k B.val a := by
      obtain ⟨i,hi⟩ := A.property.nonempty
      obtain ⟨T,sub,inf,a,ha⟩ := ih _ (A.property.sdiff (Set.finite_le_nat i))
        (fun L => c (i::L))
      exact ⟨i,⟨T,inf⟩,a,hi,fun _ hj => (sub hj).1,
        fun j hj => lt_of_not_ge (sub hj).2,ha⟩
    choose first next col ok using step
    let seq : ℕ → Res := Nat.rec ⟨S,hs⟩ (fun _ A => next A)
    have nested : Antitone (fun n => (seq n).val) :=
      antitone_nat_of_succ_le fun n => (ok (seq n)).2.1
    let f := fun n => first (seq n)
    have mem (n) : f n ∈ (seq n).val := (ok (seq n)).1
    have later {i j : ℕ} (lt : i < j) : f j ∈ (next (seq i)).val :=
      nested (show i+1 ≤ j from lt) (mem j)
    have mono : StrictMono f := fun i j ij => (ok (seq i)).2.2.1 _ (later ij)
    obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber (fun n : ℕ => col (seq n))
    let B := {n | col (seq n) = b}
    have inf : B.Infinite := Set.infinite_coe_iff.mp hb
    refine ⟨f '' B,?_,inf.image mono.injective.injOn,b,?_⟩
    · rintro _ ⟨n,_,rfl⟩
      exact nested (Nat.zero_le n) (mem n)
    · rintro (_|⟨x,L⟩) len inc inL
      · simp at len
      obtain ⟨n,hn,rfl⟩ := inL x List.mem_cons_self
      obtain ⟨gt,rest⟩ := List.pairwise_cons.mp inc
      refine ((ok (seq n)).2.2.2 L (by simpa using len) rest ?_).trans hn
      intro y hy
      obtain ⟨j,_,rfl⟩ := inL y (List.mem_cons_of_mem _ hy)
      exact later (mono.lt_iff_lt.mp (gt (f j) hy))

theorem upto (n : ℕ) (S : Set ℕ) (hs : S.Infinite) (c : List ℕ → C) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ k ≤ n, ∃ a, Fixed c k T a := by
  induction n generalizing S with
  | zero =>
    obtain ⟨T,sub,inf,a,ha⟩ := one 0 S hs c
    refine ⟨T,sub,inf,fun k hk => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk]
    exact ⟨a,ha⟩
  | succ n ih =>
    obtain ⟨A,sub,inf,a,ha⟩ := one (n+1) S hs c
    obtain ⟨T,ts,ht,ok⟩ := ih A inf
    refine ⟨T,ts.trans sub,ht,?_⟩
    intro k hk
    rcases hk.eq_or_lt with rfl|lt
    · exact ⟨a,fun L len inc h => ha L len inc (fun x hx => ts (h x hx))⟩
    · exact ok k (by omega)

end IndexRamsey

/-- Simultaneous Ramsey thinning of all arities at most n. -/
theorem infiniteAll {C : Type} [Finite C] (n : ℕ) (c : List ℕ → C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ (P Q : List ℕ), O18Inc P → O18Inc Q →
      P.length = Q.length → P.length ≤ n → c (P.map σ) = c (Q.map σ) := by
  obtain ⟨T,_,inf,ok⟩ := IndexRamsey.upto n Set.univ Set.infinite_univ c
  have large (m : ℕ) : ∃ j > m, j ∈ T := by
    obtain ⟨j,hj,lt⟩ := (inf.sdiff (Set.finite_le_nat m)).nonempty
    exact ⟨j,lt_of_not_ge lt,hj⟩
  obtain ⟨σ,mono,mem⟩ := Nat.exists_strictMono_subsequence large
  have inT (P : List ℕ) : ∀ x ∈ P.map σ, x ∈ T := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact mem y
  refine ⟨σ,mono,?_⟩
  intro P Q p q len le
  obtain ⟨a,ha⟩ := ok P.length le
  exact (ha _ (by simp) (o18IncMap p mono) (inT P)).trans
    (ha _ (by simp [len]) (o18IncMap q mono) (inT Q)).symm

end GS

/-! ### Upstream module `GSProof/Unwanted.lean` -/

namespace GS
variable {k h : ℕ}

def O18Pair (a : O18Alphabet k h) : Prop :=
  ∃ (i : ℕ) (U Q : List ℕ), O18Inc (i::U) ∧ O18Inc (i::Q) ∧ U.Disjoint Q ∧
    (U = [] → ∃ q, Q = [q]) ∧ U.length ≤ h ∧ Q.length ≤ h ∧
    a.G.Adj (a.v Q) (a.v (i::U))

namespace Unwanted

variable (a : O18Alphabet k h) {σ : ℕ → ℕ}

/-- Restrict all word tests to an increasing sequence of layers.
For (21) fill unused intermediate layers with single-letter words. -/
noncomputable def restrict (mono : StrictMono σ) : O18Alphabet k h where
  V := a.V
  G := a.G
  clique := a.clique
  v := fun P => a.v (P.map σ)
  f := a.f ∘ σ
  ext := a.ext ∘ σ
  distinct := fun i j P Q hp hq e =>
    mono.injective (a.distinct _ _ _ _ (o18IncMap hp mono) (o18IncMap hq mono) e)
  arrow := fun i P hp => a.arrow _ _ (o18IncMap hp mono)
  cons := fun i P hp => a.cons _ _ (o18IncMap hp mono)
  append := fun P e hp => a.append _ _ (by simpa using o18IncMap hp mono) |>.trans
    (congrArg a.v (by simp))
  ord := a.ord
  ltNe := a.ltNe
  trans := a.trans
  compare := a.compare
  shiftOrd := fun P Q e hp hq => a.shiftOrd _ _ _
    (by simpa using o18IncMap hp mono) (by simpa using o18IncMap hq mono)
  shiftAdj := fun P Q e hp hq => a.shiftAdj _ _ _
    (by simpa using o18IncMap hp mono) (by simpa using o18IncMap hq mono)
  b := a.b ∘ σ
  cap := by
    intro i Q iq lo S layer adj
    refine a.cap (σ i) (Q.map σ) (o18IncMap iq mono) ?_ S ?_ adj
    · intro j hj
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
      exact mono (lo _ hr)
    · intro x hx
      obtain ⟨U,inc,eq⟩ := layer x hx
      exact ⟨U.map σ,o18IncMap inc mono,eq⟩
  forced := by
    classical
    intro i P W inc ip iw edges
    let D := fun l j => if hj : ∃ r, σ r = j then (W l hj.choose).map σ else []
    have onD (l j) : D l (σ j) = (W l j).map σ := by
      have ex : ∃ r, σ r = σ j := ⟨j,rfl⟩
      simp only [D,dite_eq_left ex,mono.injective ex.choose_spec]
    have id (l j) : O18Inc (j :: D l j) := by
      unfold D
      split
      next hj =>
        have hi := o18IncMap (iw l hj.choose) mono
        rw [List.map_cons,hj.choose_spec] at hi
        exact hi
      next => exact List.pairwise_singleton _ _
    obtain ⟨l,hl,force⟩ := a.forced (σ ∘ i) (fun l => (P l).map σ) D
      (fun l h => mono (inc l h)) (fun l => o18IncMap (ip l) mono) id edges
    refine ⟨l,hl,?_⟩
    intro j lo hi rel
    have res := force (σ j) (mono lo) (mono hi)
    rw [onD] at res
    obtain ⟨m,hm⟩ := res rel
    exact ⟨m,fun e he => hm (σ e) (he.trans (mono.id_le e))⟩

/-- Two lookup tables suffice. The first records adjacency on arbitrary
subsequences. The second records equality after either of two adjacent
positions is deleted. -/
abbrev Palette (n : ℕ) := (Addr n n → Addr n n → Prop) × (Fin n → Prop)

def read {n : ℕ} (A : Addr n n) (P : List ℕ) : List ℕ :=
  A.val.map fun i => P[i.val]?.getD 0

def color (n : ℕ) (P : List ℕ) : Palette n :=
  (fun A B => a.G.Adj (a.v (read A P)) (a.v (read B P)),
   fun i => a.v (P.eraseIdx i.val) = a.v (P.eraseIdx (i.val+1)))

def Stable (σ : ℕ → ℕ) (n : ℕ) :=
  ∀ (P Q : List ℕ), O18Inc P → O18Inc Q → P.length = Q.length → P.length ≤ n →
    color a n (P.map σ) = color a n (Q.map σ)

variable {n : ℕ}

/-- The mask for P inside L works for every simultaneous relabelling. -/
theorem indexMask (L P : List ℕ) (sub : ∀ x ∈ P, x ∈ L) (hl : L.length ≤ n)
    (hp : P.length ≤ n) :
    ∃ A : Addr n n, ∀ ρ : ℕ → ℕ, read A (L.map ρ) = P.map ρ := by
  let A := P.pmap (fun x (hx : x ∈ L) => (⟨L.idxOf x,
    (List.idxOf_lt_length_iff.mpr hx).trans_le hl⟩ : Fin n)) sub
  refine ⟨⟨A,by simpa [A]⟩,?_⟩
  intro ρ
  unfold read
  change A.map _ = P.map ρ
  unfold A
  rw [List.map_pmap]
  rw [← List.pmap_eq_map (f:=ρ) sub]
  apply List.pmap_congr_left
  intro x _ hx _
  simp only [List.getElem?_map,List.getElem?_idxOf hx]
  rfl

variable {a} {mono : StrictMono σ}

/-- Transport the first table through an arbitrary increasing reindexing. -/
theorem orderedAdj (stable : Stable a σ n) (P Q : List ℕ) (len : P.length + Q.length ≤ n)
    (τ : ℕ → ℕ) (inc : StrictMono τ) :
    (a.G.Adj (a.v (P.map σ)) (a.v (Q.map σ)) ↔
      a.G.Adj (a.v ((P.map τ).map σ)) (a.v ((Q.map τ).map σ))) := by
  let L := (P ++ Q).toFinset.sort (· ≤ ·)
  have hl : L.length ≤ n := by
    rw [show L = _ from rfl,Finset.length_sort]
    exact (List.toFinset_card_le _).trans (by simpa using len)
  have il : O18Inc L := (P ++ Q).toFinset.sortedLT_sort.pairwise
  obtain ⟨A,ha⟩ := indexMask L P (by simp only [L,Finset.mem_sort,List.mem_toFinset]; exact fun _ h => List.mem_append_left _ h) hl (by omega)
  obtain ⟨B,hb⟩ := indexMask L Q (by simp only [L,Finset.mem_sort,List.mem_toFinset]; exact fun _ h => List.mem_append_right _ h) hl (by omega)
  have eq := stable L (L.map τ) il (o18IncMap il inc) (by simp) hl
  have test := congrFun (congrFun (congrArg Prod.fst eq) A) B
  simp only [color,List.map_map,ha,hb] at test
  simpa only [List.map_map] using (iff_of_eq test)

theorem doubleInc {D R : List ℕ} {x y : ℕ}
    (hx : O18Inc (D ++ x::R)) (hy : O18Inc (D ++ y::R)) (lt : x < y) :
    O18Inc (D ++ x::y::R) := by
  obtain ⟨a,_,b⟩ := List.pairwise_append.mp hx
  obtain ⟨_,c,d⟩ := List.pairwise_append.mp hy
  apply List.pairwise_append.mpr
  refine ⟨a,List.pairwise_cons.mpr ⟨?_,c⟩,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact lt
    · exact lt.trans ((List.pairwise_cons.mp c).1 z hz)
  · intro z hz w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact b z hz _ List.mem_cons_self
    · exact d z hz _ hw

theorem eraseZero (D R : List ℕ) (x y : ℕ) :
    (D ++ x::y::R).eraseIdx D.length = D ++ y::R := by
  rw [List.eraseIdx_append_of_length_le le_rfl,Nat.sub_self]
  rfl

theorem eraseOne (D R : List ℕ) (x y : ℕ) :
    (D ++ x::y::R).eraseIdx (D.length+1) = D ++ x::R := by
  rw [List.eraseIdx_append_of_length_le (Nat.le_succ _),show D.length.succ-D.length = 1 by omega]
  rfl

/-- The second table removes dependence on the position of changed
letters in the global order, including changes in opposite directions. -/
theorem slot (a : O18Alphabet k h) (σ : ℕ → ℕ) (D R : List ℕ) (x y : ℕ)
    (hx : O18Inc (D ++ x::R)) (hy : O18Inc (D ++ y::R)) (ne : x ≠ y)
    (len : D.length + (R.length + 2) ≤ n) :
    ∃ P : List ℕ, O18Inc P ∧ P.length = D.length + (R.length+2) ∧
      ((a.v ((D ++ x::R).map σ) = a.v ((D ++ y::R).map σ)) ↔
        (color a n (P.map σ)).2 ⟨D.length,by omega⟩) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine ⟨_,doubleInc hx hy lt,by simp,?_⟩
    simp only [color,List.eraseIdx_map,eraseZero,eraseOne]
    exact eq_comm
  · refine ⟨_,doubleInc hy hx gt,by simp,?_⟩
    simp only [color,List.eraseIdx_map,eraseZero,eraseOne]

theorem transfer (stable : Stable a σ n) {i j x y z t : ℕ} {L R M N : List ℕ}
    (len : L.length + R.length + 3 ≤ n) (hl : L.length = M.length)
    (hr : R.length = N.length) (xy : x ≠ y) (zt : z ≠ t)
    (hx : O18Inc (i :: (L ++ x :: R))) (hy : O18Inc (i :: (L ++ y :: R)))
    (hz : O18Inc (j :: (M ++ z :: N))) (ht : O18Inc (j :: (M ++ t :: N))) :
    a.v ((i :: (L ++ x :: R)).map σ) = a.v ((i :: (L ++ y :: R)).map σ) →
    a.v ((j :: (M ++ z :: N)).map σ) = a.v ((j :: (M ++ t :: N)).map σ) := by
  obtain ⟨P,ip,hp,ep⟩ := slot (n := n) a σ (i::L) R x y hx hy xy
    (by simp only [List.length_cons]; omega)
  obtain ⟨Q,iq,hq,eq⟩ := slot (n := n) a σ (j::M) N z t hz ht zt
    (by simp only [List.length_cons]; omega)
  have ht := stable P Q ip iq (by simp only [List.length_cons] at hp hq; omega)
    (by simp only [List.length_cons] at hp; omega)
  rw [ht] at ep
  simp only [List.length_cons,hl] at ep eq
  exact fun h => eq.mpr (ep.mp h)

theorem lower {i : ℕ} {U : List ℕ} (inc : O18Inc (i::U)) :
    O18Inc (0 :: U.map (· - i)) ∧ (U.map (· - i)).map (· + i) = U := by
  have lo := (List.pairwise_cons.mp inc).1
  constructor
  · have good : O18Inc ((i::U).map (· - i)) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ inc
      intro x y hx _ xy
      have : i ≤ x := (List.mem_cons.mp hx).elim (fun e => e.ge) (fun h => (lo _ h).le)
      omega
    simpa using good
  · rw [List.map_map]
    exact List.map_congr_left (g := id) (fun x h => Nat.sub_add_cancel (lo x h).le)
      |>.trans (List.map_id _)

theorem edge (mono : StrictMono σ) (stable : Stable a σ (h+h+3))
    (pair : O18Pair (restrict a mono)) : Nonempty (O18Edge (restrict a mono)) := by
  obtain ⟨i,U,Q,iu,iq,dis,sib,lu,lq,adj⟩ := pair
  obtain ⟨u,eu⟩ := lower iu
  obtain ⟨q,eq⟩ := lower iq
  let P := U.map (· - i)
  let V := Q.map (· - i)
  have up : (0::P).map (· + i) = i::U := by simp [P,eu]
  have plen : P.length = U.length := List.length_map _
  have vlen : V.length = Q.length := List.length_map _
  refine ⟨⟨P,V,u,q,?_,?_,?_,?_⟩⟩
  · intro x hx hy
    exact dis (a:=x+i) (eu ▸ List.mem_map_of_mem (f:=(·+i)) hx)
      (eq ▸ List.mem_map_of_mem (f:=(·+i)) hy)
  · intro e
    obtain ⟨j,ej⟩ := sib (List.length_eq_zero_iff.mp (by rw [← plen,e]; rfl))
    exact ⟨j-i,by simp [V,ej]⟩
  · intro τ inc
    have len : V.length + (0::P).length ≤ h+h+3 := by rw [List.length_cons]; omega
    apply (orderedAdj stable V (0::P) len τ inc).mp
    apply (orderedAdj stable V (0::P) len (·+i) (fun x y lt => Nat.add_lt_add_right lt _)).mpr
    rw [up,show V.map (· + i) = Q from eq]
    exact adj
  · intro i j x y z t L R M N sz l r xy zt hx hy hz ht
    exact transfer stable (by omega) l r xy zt hx hy hz ht

theorem ramsey (a : O18Alphabet k h)
    (tree : ∀ (σ : ℕ → ℕ) (mono : StrictMono σ), O18Pair (restrict a mono)) :
    ∃ b : O18Alphabet k h, Nonempty (O18Edge b) := by
  obtain ⟨σ,mono,stable⟩ := infiniteAll (h+h+3) (color a (h+h+3))
  exact ⟨_,edge mono stable (tree σ mono)⟩

end Unwanted
end GS

/-! ### Upstream module `GSProof/Profiles.lean` -/

namespace GS
open _root_.SimpleGraph

namespace Degree
theorem paint {V : Type} [Finite V] (G : SimpleGraph V) (R : V → V → Prop)
    (orient : ∀ x y, G.Adj x y → R x y ∨ R y x)
    (rank : V → ℕ) (up : ∀ x y, R x y → rank x < rank y)
    (n : ℕ) (S : Set V) (deg : ∀ x ∈ S, {y | y ∈ S ∧ R x y}.ncard ≤ n) :
    χ G S ≤ n+1 := by
  classical
  rw [chi_le]
  suffices ∀ A : Finset V, ↑A ⊆ S → Paint G A (n+1) by
    simpa using this (Set.toFinite S).toFinset (by simp)
  intro A
  induction A using Finset.strongInductionOn
  rename_i A ih
  intro sub
  by_cases he : A.Nonempty
  · obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image A rank he
    obtain ⟨f,hf,pf⟩ := ih (A.erase x) (Finset.erase_ssubset hx)
      (fun _ hy => sub (Finset.mem_of_mem_erase hy))
    let B := ((A.erase x).filter (G.Adj x)).image f
    have small : B.card ≤ n := by
      refine Finset.card_image_le.trans ?_
      rw [← Set.ncard_coe_finset]
      apply le_trans _ (deg x (sub hx))
      refine Set.ncard_le_ncard ?_
      intro y hy
      obtain ⟨hm,e⟩ := Finset.mem_filter.mp hy
      have ha := Finset.mem_of_mem_erase hm
      exact ⟨sub ha,(orient x y e).resolve_right (fun r => (hmin y ha).not_gt (up _ _ r))⟩
    obtain ⟨c,hc,hb⟩ : ∃ c ∈ Finset.range (n+1), c ∉ B := by
      by_contra! hn
      have := Finset.card_le_card (show Finset.range (n+1) ⊆ B from fun u hu => hn u hu)
      rw [Finset.card_range] at this
      omega
    have avoid (y : V) (hy : y ∈ A) (e : G.Adj x y) : c ≠ f y :=
      fun eq => hb (eq.symm ▸ Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e.ne.symm,hy⟩,e⟩))
    refine ⟨fun y => if y = x then c else f y,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact Finset.mem_range.mp hc
      · exact hf y (Finset.mem_erase.mpr ⟨‹_›,hy⟩)
    · intro y hy z hz e
      dsimp only
      split <;> split
      · exact (e.ne (by subst_vars; rfl)).elim
      · subst y; exact avoid z hz e
      · subst z; exact (avoid y hy e.symm).symm
      · exact pf y (Finset.mem_erase.mpr ⟨‹_›,hy⟩) z (Finset.mem_erase.mpr ⟨‹_›,hz⟩) e
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _ => 0,by simp,by simp⟩
end Degree

namespace Profiles
variable {V : Type} [Finite V]

def Out (R : V → V → Prop) (A : Set V) : Set V := {y | ∃ x ∈ A, R x y}

def Lift (R : V → V → Prop) (l : ℕ) (A B : Set V) :=
  ∀ x ∈ A, l ≤ {y | y ∈ B ∧ R x y ∧ ∀ z ∈ A, R z y → z = x}.ncard

/-- Maximising the coverage surplus gives both a height increment
and the out-degree bound on uncovered vertices. -/
theorem improve (R : V → V → Prop) (l : ℕ) (C E : Set V) :
    ∃ A ⊆ C, Lift R l A E ∧
      ∀ x ∈ C, {y | y ∈ E \ Out R A ∧ R x y}.ncard ≤ l := by
  classical
  let score := fun A : Set V => ((E ∩ Out R A).ncard : ℤ) - l*A.ncard
  have ne : {A | A ⊆ C}.Nonempty := ⟨∅,Set.empty_subset _⟩
  obtain ⟨A,ha,hmax⟩ := Set.Finite.exists_maximalFor score {A | A ⊆ C} (Set.toFinite _) ne
  change A ⊆ C at ha
  have best (B : Set V) (sub : B ⊆ C) : score B ≤ score A :=
    le_of_not_gt fun h => h.not_ge (hmax sub h.le)
  refine ⟨A,ha,?_,?_⟩
  · intro x hx
    let D := {y | y ∈ E ∧ R x y ∧ ∀ z ∈ A, R z y → z = x}
    have inc : E ∩ Out R A ⊆ (E ∩ Out R (A \ {x})) ∪ D := by
      rintro y ⟨hy,z,hz,e⟩
      apply or_iff_not_imp_left.mpr
      intro h
      have uniq (w) (hw : w ∈ A) (he : R w y) : w = x :=
        by_contra fun ne => h ⟨hy,w,⟨hw,ne⟩,he⟩
      exact ⟨hy,uniq z hz e ▸ e,uniq⟩
    have n := (Set.ncard_le_ncard inc).trans (Set.ncard_union_le _ _)
    have opt := best (A \ {x}) (Set.sdiff_subset.trans ha)
    have eq : (A \ {x}).ncard + 1 = A.ncard := by
      rw [← Set.ncard_insert_of_notMem (show x ∉ A \ {x} by simp),Set.insert_sdiff_singleton,Set.insert_eq_of_mem hx]
    unfold score at opt
    rw [← eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at opt
    change l ≤ D.ncard
    omega
  · intro x hx
    let D := {y | y ∈ E \ Out R A ∧ R x y}
    have inc : (E ∩ Out R A) ∪ D ⊆ E ∩ Out R (insert x A) := by
      rintro y (⟨hy,z,hz,e⟩|⟨⟨hy,_⟩,e⟩)
      · exact ⟨hy,z,Or.inr hz,e⟩
      · exact ⟨hy,x,Or.inl rfl,e⟩
    have dis : Disjoint (E ∩ Out R A) D := Set.disjoint_left.mpr fun _ a b => b.1.2 a.2
    have n := Set.ncard_le_ncard inc
    rw [Set.ncard_union_eq dis] at n
    have opt := best (insert x A) (Set.insert_subset hx ha)
    have cost := Nat.mul_le_mul_left l (Set.ncard_insert_le x A)
    rw [Nat.mul_succ] at cost
    unfold score at opt
    change D.ncard ≤ l
    omega

def Height (R : V → V → Prop) (l : ℕ) (A : Set V) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ B, Lift R l A B ∧ Height R l B n

theorem height_sub {R : V → V → Prop} {l : ℕ} {A B : Set V} (sub : A ⊆ B) {n : ℕ}
    (h : Height R l B n) : Height R l A n := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨D,d,hd⟩ := h
    refine ⟨D,?_,hd⟩
    intro x hx
    refine (d x (sub hx)).trans (Set.ncard_le_ncard ?_)
    rintro y ⟨hy,e,p⟩
    exact ⟨hy,e,fun v hv => p v (sub hv)⟩

variable {W : Type} {T : SimpleGraph W} {a : ℕ}

abbrev Family (T : SimpleGraph W) (a : ℕ) := ∀ f : Frame T a, Set f.g.V → Prop

structure Large (P : Family T a) : Prop where
  many : ∀ n, ∃ f Y, P f Y ∧ n < χ f.H Y
  her : ∀ f Y, P f Y → ∀ Z ⊆ Y, P f Z

def Tall (f : Frame T a) (l : ℕ) (p : Bool → ℕ) (A : Set f.g.V) : Prop :=
  ∀ e, Height (f.dir e) l A (p e)

theorem tall_sub {f : Frame T a} {l : ℕ} {p : Bool → ℕ} {A B : Set f.g.V}
    (h : Tall f l p B) (s : A ⊆ B) : Tall f l p A :=
  fun e => height_sub s (h e)

def Control (P : Family T a) (l : ℕ) (p : Bool → ℕ) (e : Bool) : Prop :=
  ∀ m, ∃ n, ∀ f Y, P f Y → n < χ f.H Y →
    ∃ A ⊆ Y, Tall f l p A ∧ m < χ f.H (Y ∩ Out (f.dir e) A)

def Limited (P : Family T a) (l : ℕ) (p : Bool → ℕ) (e : Bool) (b : ℕ) : Prop :=
  ∀ f Y, P f Y → ∀ A ⊆ Y, Tall f l p A → χ f.H (Y ∩ Out (f.dir e) A) ≤ b

theorem low_sub {P : Family T a} {l : ℕ} {p : Bool → ℕ} {e : Bool} (large : Large P)
    (h : ¬ Control P l p e) :
    ∃ Q : Family T a, Q ≤ P ∧ Large Q ∧ ∃ b, Limited Q l p e b := by
  classical
  unfold Control at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  let Q : Family T a := fun f Y => P f Y ∧ ∀ A ⊆ Y, Tall f l p A →
    χ f.H (Y ∩ Out (f.dir e) A) ≤ b
  refine ⟨Q,fun _ _ h => h.1,⟨?_,?_⟩,b,fun _ _ h => h.2⟩
  · intro n
    obtain ⟨f,Y,hy,big,h⟩ := hb n
    exact ⟨f,Y,⟨hy,h⟩,big⟩
  · intro f Y h Z sub
    exact ⟨large.her f Y h.1 Z sub,fun A ha ht =>
      (chi_mono _ (Set.inter_subset_inter sub (Set.Subset.refl _))).trans
      (h.2 A (ha.trans sub) ht)⟩

def raiseAt (p : Bool → ℕ) (e b : Bool) := if b = e then p b + 1 else p b

theorem starting (P : Family T a) (l : ℕ) : Control P l (fun _ => 0) true := by
  intro m
  refine ⟨m+1,?_⟩
  intro f Y _ h
  let A := Y ∩ Out (f.dir true) Y
  have low : χ f.H (Y \ A) ≤ 1 := by
    refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro u hu v hv e
    rcases (f.adj_iff_dir true u v).mp e with e|e
    · exact (hv.2 ⟨hv.1,u,hu.1,e⟩).elim
    · exact (hu.2 ⟨hu.1,v,hv.1,e⟩).elim
  refine ⟨Y,Set.Subset.refl _,fun _ => trivial,?_⟩
  have sub : Y ⊆ A ∪ (Y \ A) := fun _ hy => or_iff_not_imp_left.mpr fun h => ⟨hy,h⟩
  exact lt_of_not_ge fun le =>
    h.not_ge ((chi_mono _ sub).trans ((chi_union _ _ _).trans (Nat.add_le_add le low)))

def Short (T : SimpleGraph W) (a l h : ℕ) :=
  ∀ (f : Frame T a) e A n, (A : Set f.g.V).Nonempty → Height (f.dir e) l A n → n < h

/-- The maximizing profile is taken across hereditary subfamilies. This
avoids choosing a separate controlling dichotomy for unused parameters. -/
theorem maximal {P : Family T a} {l h : ℕ} (large : Large P) (short : Short T a l h) :
    ∃ (Q : Family T a) (p : Bool → ℕ) (e : Bool) (b : ℕ), Q ≤ P ∧ Large Q ∧ Control Q l p e ∧
      ∀ u v, Limited Q l (raiseAt p u) v b := by
  classical
  let can := fun n : ℕ => ∃ (Q : Family T a) (p : Bool → ℕ) (e : Bool), Q ≤ P ∧ Large Q ∧
    Control Q l p e ∧ p true + p false = n
  have bounded (n) (hn : can n) : n < h+h := by
    obtain ⟨Q,p,e,_,big,ctrl,rfl⟩ := hn
    obtain ⟨t,ht⟩ := ctrl 0
    obtain ⟨f,Y,hy,sz⟩ := big.many t
    obtain ⟨A,_,tall,gt⟩ := ht f Y hy sz
    have ne : A.Nonempty := by
      by_contra! emp
      simp [emp,Out,chi_zero] at gt
    exact Nat.add_lt_add (short f true A _ ne (tall true)) (short f false A _ ne (tall false))
  have ex : ∃ n, can n ∧ ¬ can (n+1) := by
    by_contra! fail
    have all (n : ℕ) : can n := Nat.rec
      (show can 0 from ⟨P,_,_,le_rfl,large,starting P l,rfl⟩) fail n
    exact Nat.lt_irrefl _ (bounded _ (all (h+h)))
  obtain ⟨n,⟨Q,p,e,sub,big,c,rfl⟩,no⟩ := ex
  have lower (R : Family T a) (s : R ≤ Q) (r : Large R) (u v : Bool) :
      ∃ D : Family T a, D ≤ R ∧ Large D ∧ ∃ b, Limited D l (raiseAt p u) v b := by
    apply low_sub r
    intro h
    apply no
    exact ⟨R,_,_,s.trans sub,r,h,by cases u <;> simp [raiseAt] <;> omega⟩
  have both (R : Family T a) (s : R ≤ Q) (r : Large R) (u : Bool) :
      ∃ D : Family T a, D ≤ R ∧ Large D ∧ ∃ b, ∀ v, Limited D l (raiseAt p u) v b := by
    obtain ⟨A,sa,la,b,fb⟩ := lower R s r u true
    obtain ⟨D,sd,ld,t,ft⟩ := lower A (sa.trans s) la u false
    refine ⟨D,sd.trans sa,ld,max b t,?_⟩
    intro v f Y hy B hb tall
    cases v
    · exact le_max_of_le_right (ft _ _ hy _ hb tall)
    · exact le_max_of_le_left (fb _ _ (sd _ _ hy) _ hb tall)
  obtain ⟨A,sa,la,b,fb⟩ := both Q le_rfl big true
  obtain ⟨D,sd,ld,t,ft⟩ := both A sa la false
  refine ⟨D,p,e,max b t,sd.trans (sa.trans sub),ld,?_,?_⟩
  · intro m
    obtain ⟨n,hn⟩ := c m
    exact ⟨n,fun f Y hy => hn f Y (sa _ _ (sd _ _ hy))⟩
  · intro u v f Y hy B hb tall
    cases u
    · exact le_max_of_le_right (ft v _ _ hy _ hb tall)
    · exact le_max_of_le_left (fb v _ _ (sd _ _ hy) _ hb tall)

variable {P : Family T a} {l b : ℕ} {p : Bool → ℕ} {e : Bool} {f : Frame T a}
    {Y : Set f.g.V}

theorem raised {C E R : Set f.g.V} (hc : Tall f l p C) (he : Tall f l p E)
    (hr : R ⊆ C) (lift : Lift (f.dir e) l R E) : Tall f l (raiseAt p e) R := by
  intro u
  by_cases eu : u = e
  · subst u
    rw [raiseAt, ite_eq_left rfl]
    exact ⟨E,lift,he _⟩
  · rw [raiseAt, ite_eq_right eu]
    exact height_sub hr (hc _)

theorem select (lim : ∀ u v, Limited P l (raiseAt p u) v b) (py : P f Y) (e : Bool)
    {C E : Set f.g.V} (sc : C ⊆ Y) (hc : Tall f l p C) (he : Tall f l p E) :
    ∃ R ⊆ C, χ f.H (Y ∩ Out f.H.Adj R) ≤ b+b ∧
      ∀ x ∈ C, {y | y ∈ E \ Out (f.dir e) R ∧ f.dir e x y}.ncard ≤ l := by
  obtain ⟨R,sr,priv,deg⟩ := improve (f.dir e) l C E
  refine ⟨R,sr,?_,deg⟩
  have h (v) := lim e v f Y py R (sr.trans sc) (raised hc he sr priv)
  refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add (h e) (h (!e))))
  rintro y ⟨hy,x,hx,adj⟩
  rcases (f.adj_iff_dir e _ _).mp adj with r|r
  · exact Or.inl ⟨hy,x,hx,r⟩
  · exact Or.inr ⟨hy,x,hx,(f.dir_symm e _ _).mpr r⟩

theorem small (lim : ∀ u v, Limited P l (raiseAt p u) v b) (py : P f Y)
    {C : Set f.g.V} (sc : C ⊆ Y) (hc : Tall f l p C) :
    χ f.H C ≤ b+b+(l+1) := by
  obtain ⟨R,sr,cost,deg⟩ := select lim py true sc hc hc
  let A := C \ Out (f.dir true) R
  have sm : χ f.H A ≤ l+1 := by
    refine Degree.paint f.H (f.dir true) (fun x y => (f.adj_iff_dir true x y).mp) f.γ ?_ l A (fun x hx => deg _ hx.1)
    intro x y r
    exact (f.rule.mp (by simpa [Frame.dir] using r : f.D x y)).2.1
  refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add cost sm))
  intro y hy
  apply or_iff_not_imp_left.mpr
  rintro hn
  refine ⟨hy,?_⟩
  rintro ⟨x,hx,r⟩
  exact hn ⟨sc hy,x,hx,(f.adj_iff_dir true _ _).mpr (Or.inl r)⟩

/-- The original sparse bounds pass to subsets, with D unchanged. -/
theorem sparse_sub {β} (hy : ∀ u, f.sparse u Y β) {Z : Set f.g.V} (sz : Z ⊆ Y) :
    ∀ u, f.sparse u Z β := by
  intro u C sc t
  refine le_trans (chi_mono _ ?_) (hy u C (sc.trans sz) t)
  exact fun _ h => ⟨sz h.1,h.2⟩

theorem bound_family {β : ℕ → ℕ}
    (fail : ¬ ∃ n, ∀ f : Frame T a, ∀ Y, (∀ e, f.sparse e Y β) → χ f.H Y ≤ n) :
    Large (T := T) (a := a) (fun f Y => ∀ e, f.sparse e Y β) := by
  push Not at fail
  exact ⟨fail, fun _ _ hy _ h => sparse_sub hy h⟩

def Test (f : Frame T a) (e : Bool) (g : ℕ → ℕ → f.g.V → f.g.V)
    (i j k r : ℕ) (x : f.g.V) := f.dir e (g j k (g k r x)) (g i r x)

/-- Field 'stable' fixes the answer to (23). Values of a map outside its
assigned domain are arbitrary, so asking for stability there too is harmless. -/
structure Layers (f : Frame T a) (e : Bool) (l m n : ℕ) where
  A : ℕ → Set f.g.V
  g : ℕ → ℕ → f.g.V → f.g.V
  R : ℕ → ℕ → Set f.g.V
  hit : ℕ → ℕ → Bool
  exists_pt : ∀ i, i < n → (A i).Nonempty
  apart : ∀ i j, i < j → j < n → Disjoint (A i) (A j)
  enough : ∀ i j, i < j → j < n → ∀ y ∈ A j, m ≤ {x | x ∈ A i ∧ f.dir e x y}.ncard
  sub : ∀ i j, i < j → j < n → R i j ⊆ A i
  avoid : ∀ i j k, i < j → j < k → k < n → ∀ x ∈ R i j, ∀ y ∈ A k, ¬ f.H.Adj x y
  covered : ∀ i j, i < j → j < n → hit i j = true → ∀ x ∈ A j,
    g i j x ∈ R i j ∧ f.dir e (g i j x) x
  uncovered : ∀ i j, i < j → j < n → hit i j = false →
    ∀ x ∈ A i, {y | y ∈ A j ∧ f.dir e x y}.ncard ≤ l
  stable : ∀ i j k r, i < j → j < k → k < r → r < n → ∀ x ∈ A r, ∀ y ∈ A r,
    Test f e g i j k r x ↔ Test f e g i j k r y

structure Future {m n} (z : Layers f e l m n) (Y Z : Set f.g.V) (p : Bool → ℕ) : Prop where
  sub : Z ⊆ Y
  old : ∀ i, i < n → z.A i ⊆ Y
  tall : ∀ i, i < n → Tall f l p (z.A i)
  apart : ∀ i, i < n → Disjoint (z.A i) Z
  enough : ∀ i, i < n → ∀ y ∈ Z, m ≤ {x | x ∈ z.A i ∧ f.dir e x y}.ncard
  avoid : ∀ i j, i < j → j < n → ∀ x ∈ z.R i j, ∀ y ∈ Z, ¬ f.H.Adj x y

variable {m n : ℕ}
structure Next (z : Layers f e l m n) (Z : Set f.g.V) (p : Bool → ℕ) (t : ℕ) where
  C : Set f.g.V
  U : Set f.g.V
  R : ℕ → Set f.g.V
  g : ℕ → f.g.V → f.g.V
  hit : ℕ → Bool
  inZ : C ⊆ Z
  ne : C.Nonempty
  tall : Tall f l p C
  subZ : U ⊆ Z
  big : t < χ f.H U
  apart : Disjoint C U
  enough : ∀ y ∈ U, m ≤ {x | x ∈ C ∧ f.dir e x y}.ncard
  sub : ∀ i, i < n → R i ⊆ z.A i
  avoid : ∀ i, i < n → ∀ x ∈ R i, ∀ y ∈ U, ¬ f.H.Adj x y
  covered : ∀ i, i < n → hit i = true → ∀ x ∈ C, g i x ∈ R i ∧ f.dir e (g i x) x
  uncovered : ∀ i, i < n → hit i = false → ∀ x ∈ z.A i, {y | y ∈ C ∧ f.dir e x y}.ncard ≤ l
  stable : ∀ i j k, i < j → j < k → k < n → ∀ x ∈ C, ∀ y ∈ C,
    f.dir e (z.g j k (g k x)) (g i x) ↔ f.dir e (z.g j k (g k y)) (g i y)

abbrev Palette (n : ℕ) := (Fin n → Bool) × (Fin n → Fin n → Fin n → Bool)

theorem cell {K : Type} [Fintype K] (D : f.g.V → f.g.V → Prop)
    (c : f.g.V → K) (Z A : Set f.g.V) (u : ℕ)
    (big : Fintype.card K * u < χ f.H (Z ∩ Out D A)) :
    ∃ k, u < χ f.H (Z ∩ Out D {x | x ∈ A ∧ c x = k}) := by
  classical
  by_contra! h
  apply big.not_ge
  have le := chi_cover f.H Finset.univ (fun k => Z ∩ Out D {x | x ∈ A ∧ c x = k})
    u (fun k _ => h k)
  rw [Finset.card_univ] at le
  refine (chi_mono _ ?_).trans le
  rintro y ⟨hy,x,hx,r⟩
  exact ⟨c x,Finset.mem_univ _,hy,x,⟨hx,rfl⟩,r⟩

theorem grow {β : ℕ → ℕ}
    (inc : P ≤ fun f Y => ∀ u, f.sparse u Y β)
    (large : Large P) (lim : ∀ u v, Limited P l (raiseAt p u) v b)
    (ctrl : Control P l p e) (m n t : ℕ) :
    ∃ q, ∀ (f : Frame T a) (Y Z : Set f.g.V), P f Y → q < χ f.H Z →
      ∀ z : Layers f e l m n, Future z Y Z p → Nonempty (Next z Z p t) := by
  classical
  let u := b+b+(l+1)+n*(b+b)+β m+t
  obtain ⟨q,hq⟩ := ctrl (Fintype.card (Palette n)*u)
  refine ⟨q,?_⟩
  intro f Y Z py big z hz
  obtain ⟨A,az,ta,ma⟩ := hq f Z (large.her f Y py Z hz.sub) big
  have ex (i : ℕ) : ∃ R ⊆ z.A i, χ f.H (Y ∩ Out f.H.Adj R) ≤ b+b ∧
      (i < n → ∀ x ∈ z.A i, {y | y ∈ A \ Out (f.dir e) R ∧ f.dir e x y}.ncard ≤ l) := by
    by_cases h : i < n
    · obtain ⟨R,sub,cost,deg⟩ := select lim py e (hz.old i h) (hz.tall i h) ta
      exact ⟨R,sub,cost,fun _ => deg⟩
    · exact ⟨∅,Set.empty_subset _,by simp [Out,chi_zero],fun hh => (h hh).elim⟩
  choose R sub cost deg using ex
  let G := fun i x => if h : x ∈ Out (f.dir e) (R i) then Classical.choose h else x
  let c : f.g.V → Palette n := fun x =>
    (fun i => decide (x ∈ Out (f.dir e) (R i.val)),
      fun i j k => decide (f.dir e (z.g j.val k.val (G k.val x)) (G i.val x)))
  obtain ⟨v,hv⟩ := cell (f.dir e) c Z A u ma
  let C := {x | x ∈ A ∧ c x = v}
  let B := {y | ∃ i ∈ Finset.range n, y ∈ Y ∩ Out f.H.Adj (R i)}
  let D := Z ∩ Out (f.dir e) C
  let E := {y | y ∈ Y ∧ y ∉ C ∧ 1 ≤ {x | x ∈ C ∧ f.dir (!e) y x}.ncard ∧
    {x | x ∈ C ∧ f.dir (!e) y x}.ncard ≤ m}
  let U := D \ ((A ∪ B) ∪ E)
  have sc : C ⊆ A := fun _ h => h.1
  have cc := small lim py (az.trans hz.sub) ta
  have cb : χ f.H B ≤ n*(b+b) := by
    simpa only [Finset.card_range] using chi_cover f.H (Finset.range n)
      (fun i => Y ∩ Out f.H.Adj (R i)) (b+b) (fun i _ => cost i)
  have ce : χ f.H E ≤ β m := inc f Y py (!e) C (sc.trans (az.trans hz.sub)) m
  have mode (i : Fin n) (x) (hx : x ∈ C) : decide (x ∈ Out (f.dir e) (R i.val)) = v.1 i :=
    congrArg (fun w : Palette n => w.1 i) hx.2
  let hit := fun i => if h : i < n then v.1 ⟨i,h⟩ else false
  refine ⟨⟨C,U,R,G,hit,sc.trans az,?_,tall_sub ta sc,fun _ hy => hy.1.1,?_,?_,?_,
    fun i _ => sub i,?_,?_,?_,?_⟩⟩
  · by_contra! h
    change u < χ f.H (Z ∩ Out (f.dir e) C) at hv
    simp [h,Out,chi_zero] at hv
  · by_contra! h
    have cov : D ⊆ ((A ∪ B) ∪ E) ∪ U := fun _ hd => or_iff_not_imp_left.mpr fun hn => ⟨hd,hn⟩
    have cut := fun S T s t (i : χ f.H S ≤ s) (j : χ f.H T ≤ t) =>
      (chi_union _ _ _).trans (Nat.add_le_add i j)
    exact hv.not_ge ((chi_mono _ cov).trans
      (cut _ _ _ _ (cut _ _ _ _ (cut _ _ _ _ cc cb) ce) h))
  · exact Set.disjoint_left.mpr fun x hx hu => hu.2 (Or.inl (Or.inl (sc hx)))
  · rintro y ⟨⟨hy,x,hx,r⟩,hn⟩
    rw [show {x | x ∈ C ∧ f.dir e x y} = {x | x ∈ C ∧ f.dir (!e) y x}
      by ext; simp [Frame.dir_symm]]
    by_contra! low
    refine hn (Or.inr ⟨hz.sub hy,fun h => hn (Or.inl (Or.inl (sc h))),?_,low.le⟩)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,hx,(f.dir_symm e _ _).mpr r⟩
  · intro i hi x hx y hy h
    exact hy.2 (Or.inl (Or.inr ⟨i,Finset.mem_range.mpr hi,hz.sub hy.1.1,x,hx,h⟩))
  · intro i hi h x hx
    have mem := of_decide_eq_true ((mode ⟨i,hi⟩ x hx).trans (by simpa [hit,hi] using h))
    dsimp [G]
    rw [dite_eq_left mem]
    exact Classical.choose_spec mem
  · intro i hi h x hx
    refine le_trans (Set.ncard_le_ncard ?_) (deg i hi x hx)
    rintro y ⟨hy,r⟩
    refine ⟨⟨sc hy,?_⟩,r⟩
    exact of_decide_eq_false ((mode ⟨i,hi⟩ y hy).trans (by simpa [hit,hi] using h))
  · intro i j k ij jk kn x hx y hy
    have eq := congrArg (fun w : Palette n =>
      w.2 ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,kn⟩) (hx.2.trans hy.2.symm)
    exact decide_eq_decide.mp eq

theorem advance {t : ℕ} {Z : Set f.g.V} {z : Layers f e l m n} (hz : Future z Y Z p)
    (d : Next z Z p t) : ∃ w : Layers f e l m (n+1), Future w Y d.U p := by
  classical
  let A := fun i => if i = n then d.C else z.A i
  let R := fun i j => if j = n then d.R i else z.R i j
  let g := fun i j => if j = n then d.g i else z.g i j
  let hit := fun i j => if j = n then d.hit i else z.hit i j
  suffices ∃ w : Layers f e l m (n+1), w.A = A ∧ w.R = R by
    obtain ⟨w,ha,hr⟩ := this
    refine ⟨w,d.subZ.trans hz.sub,?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.inZ.trans hz.sub
      · simpa [A,h] using hz.old i (by omega)
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.tall
      · simpa [A,h] using hz.tall i (by omega)
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.apart
      · simpa [A,h] using (hz.apart i (by omega)).mono_right d.subZ
    · intro i hi y hy
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.enough y hy
      · simpa [A,h] using hz.enough i (by omega) y (d.subZ hy)
    · intro i j ij jn x hx y hy
      rw [hr] at hx
      by_cases h : j = n
      · exact d.avoid i (by omega) x (by simpa [R,h] using hx) y hy
      · exact hz.avoid i j ij (by omega) x (by simpa [R,h] using hx) y (d.subZ hy)
  refine ⟨⟨A,g,R,hit,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i hi
    by_cases h : i = n
    · simpa [A,h] using d.ne
    · simpa [A,h] using z.exists_pt i (by omega)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,h,hi] using (hz.apart i (by omega)).mono_right d.inZ
    · simpa [A,h,hi] using z.apart i j ij (by omega)
  · intro i j ij jn y hy
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,hi] using hz.enough i (by omega) y (d.inZ (by simpa [A,h] using hy))
    · simpa [A,hi] using z.enough i j ij (by omega) y (by simpa [A,h] using hy)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,R,h,hi] using d.sub i (by omega)
    · simpa [A,R,h,hi] using z.sub i j ij (by omega)
  · intro i j k ij jk kn x hx y hy
    have hj : j ≠ n := by omega
    have hr : x ∈ z.R i j := by simpa [R,hj] using hx
    by_cases h : k = n
    · exact hz.avoid i j ij (by omega) x hr y (d.inZ (by simpa [A,h] using hy))
    · exact z.avoid i j k ij jk (by omega) x hr y (by simpa [A,h] using hy)
  · intro i j ij jn
    by_cases h : j = n
    · simpa [A,g,R,hit,h] using d.covered i (by omega)
    · simpa [A,g,R,hit,h] using z.covered i j ij (by omega)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,hit,h,hi] using d.uncovered i (by omega)
    · simpa [A,hit,h,hi] using z.uncovered i j ij (by omega)
  · intro i j k r ij jk kr rn
    have hk : k ≠ n := by omega
    by_cases h : r = n
    · simpa [Test,A,g,h,hk] using d.stable i j k ij jk (by omega)
    · simpa [Test,A,g,h,hk] using z.stable i j k r ij jk kr (by omega)

theorem build {β : ℕ → ℕ}
    (inc : P ≤ fun f Y => ∀ u, f.sparse u Y β)
    (large : Large P) (lim : ∀ u v, Limited P l (raiseAt p u) v b)
    (ctrl : Control P l p e) (m n t : ℕ) :
    ∃ (f : Frame T a) (Y Z : Set f.g.V) (z : Layers f e l m n),
      P f Y ∧ t < χ f.H Z ∧ Future z Y Z p := by
  induction n generalizing t with
  | zero =>
    obtain ⟨f,Y,py,big⟩ := large.many t
    let z : Layers f e l m 0 := ⟨fun _ => ∅,fun _ _ => id,fun _ _ => ∅,fun _ _ => false,
      by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
    exact ⟨f,Y,Y,z,py,big,Set.Subset.refl _,by simp,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := grow inc large lim ctrl m n t
    obtain ⟨f,Y,Z,z,py,big,hz⟩ := ih q
    obtain ⟨d⟩ := hq f Y Z py big z hz
    obtain ⟨w,hw⟩ := advance hz d
    exact ⟨f,Y,d.U,w,py,d.big,hw⟩

end Profiles
end GS

/-! ### Upstream module `GSProof/Thinning.lean` -/

/-! Finite Ramsey theorem and uniform ordered pair pruning from pages 2–3.
    Addresses are root-first in this module. The final embedding converts
    to and from the reversed list convention of GS.Full. -/

namespace GS
open _root_.SimpleGraph
namespace Thinning

section Ramsey
variable {X C : Type} [LinearOrder X]

def inside (S : Finset X) (L : List X) : Prop :=
  L.Pairwise (· < ·) ∧ ∀ x ∈ L, x ∈ S

theorem inside_subset {S T : Finset X} {L : List X} (h : inside S L)
    (sub : S ⊆ T) : inside T L := ⟨h.1,fun x hx => sub (h.2 x hx)⟩

def hom (k : ℕ) (S : Finset X) (c : List X → C) : Prop :=
  ∃ a, ∀ L : List X, L.length = k → inside S L → c L = a

def Arrow (C : Type) (k n m : ℕ) : Prop :=
  ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
    ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧ hom k T c

/-- Fix the least element, stabilise the colour for its possible tails
and continue in the stabilised reservoir. -/
theorem leastStep (k : ℕ) (ih : ∀ n, ∃ m, Arrow C k n m) (n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
      ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧
        ∀ x : X, ∃ a : C, x ∈ T → ∀ L : List X, L.length = k → inside T L →
          (∀ y ∈ L, x < y) → c (x::L) = a := by
  classical
  induction n with
  | zero => exact ⟨0,fun S _ c => ⟨∅,Finset.empty_subset _,le_rfl,fun x => ⟨c [],by simp⟩⟩⟩
  | succ n prev =>
    obtain ⟨m,hm⟩ := prev
    obtain ⟨M,hM⟩ := ih m
    refine ⟨M+1,?_⟩
    intro X _ S hs c
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    let x := S.min' ne
    have hx : x ∈ S := S.min'_mem ne
    obtain ⟨U,us,hu,a,ha⟩ := hM (S.erase x)
      (by rw [Finset.card_erase_of_mem hx]; omega) (fun L => c (x::L))
    obtain ⟨T,tu,ht,hh⟩ := hm U hu c
    have lt : ∀ y ∈ T, x < y := fun y hy => S.min'_lt_of_mem_erase_min' ne (us (tu hy))
    have nx : x ∉ T := fun he => (lt x he).false
    refine ⟨insert x T,Finset.insert_subset hx (tu.trans (us.trans (Finset.erase_subset _ _))),
      by rw [Finset.card_insert_of_notMem nx]; omega,?_⟩
    intro y
    by_cases e : y = x
    · subst y
      refine ⟨a,fun _ L hL hl big => ha _ hL ⟨hl.1,?_⟩⟩
      exact fun z hz => tu ((Finset.mem_insert.mp (hl.2 z hz)).resolve_left (big z hz).ne')
    obtain ⟨b,hb⟩ := hh y
    refine ⟨b,?_⟩
    intro hy L hL hl big
    have yt := (Finset.mem_insert.mp hy).resolve_left e
    apply hb yt L hL _ big
    exact ⟨hl.1,fun z hz => (Finset.mem_insert.mp (hl.2 z hz)).resolve_left
      ((lt y yt).trans (big z hz)).ne'⟩

theorem finiteRamsey [Fintype C] (k n : ℕ) : ∃ m, Arrow C k n m := by
  classical
  induction k generalizing n with
  | zero =>
    refine ⟨n,fun S h c => ⟨S,Finset.Subset.refl _,h,c [],?_⟩⟩
    intro L len _
    rw [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    obtain ⟨m,hm⟩ := leastStep k ih (Fintype.card C*n + 1)
    refine ⟨m,?_⟩
    intro X _ S large c
    obtain ⟨T,sub,card,h⟩ := hm S large c
    choose g hg using h
    let B := fun a => T.filter fun x => g x = a
    have pigeon : ∃ a, n ≤ (B a).card := by
      by_contra! small
      have cov : T ⊆ Finset.univ.biUnion B :=
        fun x hx => Finset.mem_biUnion.mpr ⟨g x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      have le : T.card ≤ Fintype.card C*n :=
        (Finset.card_le_card cov).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ _ (fun a _ => (small a).le)).trans (by simp)))
      omega
    obtain ⟨a,ha⟩ := pigeon
    refine ⟨B a,(Finset.filter_subset _ T).trans sub,ha,a,?_⟩
    rintro (_|⟨x,L⟩) len hin
    · simp at len
    obtain ⟨xt,hx⟩ := Finset.mem_filter.mp (hin.2 x (List.mem_cons_self))
    obtain ⟨big,hL⟩ := List.pairwise_cons.mp hin.1
    exact (hg x xt L (by simpa using len) ⟨hL,fun y hy =>
      (Finset.mem_filter.mp (hin.2 y (List.mem_cons_of_mem _ hy))).1⟩ big).trans hx

theorem allLengths [Fintype C] (k n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
      ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧ ∀ j ≤ k, hom j T c := by
  induction k with
  | zero =>
    obtain ⟨m,hm⟩ := finiteRamsey (C := C) 0 n
    refine ⟨m,?_⟩
    intro X _ S hs c
    obtain ⟨T,sub,card,h⟩ := hm S hs c
    exact ⟨T,sub,card,fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ h⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨M,hM⟩ := finiteRamsey (C := C) (k+1) m
    refine ⟨M,?_⟩
    intro X _ S hs c
    obtain ⟨U,us,hu,a,ha⟩ := hM S hs c
    obtain ⟨T,tu,ht,hh⟩ := hm U hu c
    refine ⟨T,tu.trans us,ht,?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact ⟨a,fun L len hL => ha L len (inside_subset hL tu)⟩
    · exact hh j (by omega)
end Ramsey

/-- A labelling of the nodes in depth-first order by child numbers. -/
structure Lab (d h N : ℕ) (S : Finset (Fin N)) where
  f : List (Fin d) → Fin N
  mem : ∀ a : List (Fin d), a.length ≤ h → f a ∈ S
  lt : ∀ a b : List (Fin d), a.length ≤ h → b.length ≤ h → a < b → f a < f b

variable {d h N : ℕ} {S : Finset (Fin N)}

theorem labelling (d h : ℕ) (size : Nat.card (Addr d h) ≤ S.card) :
    Nonempty (Lab d h N S) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let A := (Finset.univ : Finset (Addr d h)).image Subtype.val
  have card : A.card = Nat.card (Addr d h) := by
    unfold A
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨T,sub,eq⟩ := Finset.exists_subset_card_eq (card.le.trans size)
  let g := ((A.orderIsoOfFin rfl).symm.trans (T.orderIsoOfFin eq))
  have mem (a : List (Fin d)) (ha : a.length ≤ h) : a ∈ A :=
    Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩
  let f := fun a : List (Fin d) =>
    (g (if ha : a.length ≤ h then ⟨a,mem _ ha⟩ else ⟨[],mem [] (Nat.zero_le _)⟩)).val
  refine ⟨⟨f,fun a _ => sub (g _).property,?_⟩⟩
  intro a b ha hb ab
  unfold f
  rw [dite_eq_left ha,dite_eq_left hb]
  exact g.strictMono (show (⟨a,mem _ ha⟩ : A) < ⟨b,mem _ hb⟩ from ab)

namespace Lab
variable (L : Lab d h N S)

def down (s : List (Fin d)) : List (Fin d) → List (Fin N)
  | [] => []
  | x :: t => L.f (s ++ [x]) :: down (s ++ [x]) t

theorem len (s t : List (Fin d)) : (L.down s t).length = t.length := by
  induction t generalizing s with
  | nil => rfl
  | cons x t ih => simp [down,ih]

theorem join (s a b : List (Fin d)) :
    L.down s (a ++ b) = L.down s a ++ L.down (s ++ a) b := by
  induction a generalizing s with
  | nil => simp [down]
  | cons x a ih => simp [down,ih]

theorem member {s t : List (Fin d)} {x : Fin N}
    (hx : x ∈ L.down s t) :
    ∃ y u, t = y :: u ∧ ∃ v, x = L.f (s ++ y :: v) ∧ v.length ≤ u.length := by
  induction t generalizing s with
  | nil => simp [down] at hx
  | cons y u ih =>
    refine ⟨y,u,rfl,?_⟩
    rw [down] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[],rfl,Nat.zero_le _⟩
    obtain ⟨a,b,rfl,v,rfl,hv⟩ := ih hx
    exact ⟨a::v,by simp,by simpa using hv⟩

theorem inside_down (s t : List (Fin d)) (ht : s.length + t.length ≤ h) :
    inside S (L.down s t) := by
  induction t generalizing s with
  | nil => simp [inside,down]
  | cons a t ih =>
    rw [List.length_cons] at ht
    have ha : (s ++ [a]).length ≤ h := by simp; omega
    have it := ih (s ++ [a]) (by simp;omega)
    rw [down]
    refine ⟨List.pairwise_cons.mpr ⟨?_,it.1⟩,List.forall_mem_cons.mpr ⟨L.mem _ ha,it.2⟩⟩
    intro x hx
    obtain ⟨y,u,rfl,v,rfl,hv⟩ := L.member hx
    rw [List.length_cons] at ht
    apply L.lt _ _ ha (by simp;omega)
    exact (List.lt_iff_lex_lt _ _).mpr (by simp)

theorem fork (s t u : List (Fin d)) (a b : Fin d) (ab : a < b)
    (ht : (s ++ a::t).length ≤ h) (hu : (s ++ b::u).length ≤ h) :
    ∀ x ∈ L.down s (a::t), ∀ y ∈ L.down s (b::u), x < y := by
  intro x hx y hy
  obtain ⟨a',t',e,v,rfl,hv⟩ := L.member hx
  obtain ⟨b',u',e',w,rfl,hw⟩ := L.member hy
  cases e
  cases e'
  apply L.lt _ _ (by simp at ht ⊢;omega) (by simp at hu ⊢;omega)
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)

theorem monoDown (s a b : List (Fin d))
    (ha : s.length + a.length ≤ h) (hb : s.length + b.length ≤ h)
    (lt : a < b) : L.down s a < L.down s b := by
  have lex := (List.lt_iff_lex_lt a b).mp lt
  clear lt
  apply (List.lt_iff_lex_lt _ _).mpr
  induction lex generalizing s with
  | nil => simp only [down]; exact List.Lex.nil
  | rel ab =>
    simp only [List.length_cons] at ha hb
    apply List.Lex.rel
    apply L.lt _ _ (by simp;omega) (by simp;omega)
    exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)
  | cons _ ih =>
    simp only [List.length_cons] at ha hb
    simp only [down]
    apply List.Lex.cons
    exact ih _ (by simp;omega) (by simp;omega)

theorem down_inj (s a b : List (Fin d))
    (ha : s.length + a.length ≤ h) (hb : s.length + b.length ≤ h)
    (e : L.down s a = L.down s b) : a = b := by
  induction a generalizing s b with
  | nil => cases b <;> simp_all [down]
  | cons x a ih =>
    cases b with
    | nil => simp [down] at e
    | cons y b =>
      simp only [List.length_cons] at ha hb
      rw [down,down] at e
      have head := (List.cons.inj e).1
      have eq : s ++ [x] = s ++ [y] := by
        rcases lt_trichotomy (s++[x]) (s++[y]) with lt|eq|gt
        · exact ((L.lt _ _ (by simp;omega) (by simp;omega) lt).ne head).elim
        · exact eq
        · exact ((L.lt _ _ (by simp;omega) (by simp;omega) gt).ne head.symm).elim
      have he : x = y := by simpa using eq
      subst y
      exact congrArg (x::·) (ih (s++[x]) b (by simp;omega) (by simp;omega) (List.cons.inj e).2)

def image (x : Addr d h) : Addr N h :=
  ⟨(L.down [] x.val.reverse).reverse,by simpa [len] using x.property⟩

theorem depth (x : Addr d h) : (L.image x).val.length = x.val.length := by simp [image,len]

theorem image_inj : Function.Injective L.image := by
  intro x y eq
  apply Subtype.ext
  apply List.reverse_injective
  apply L.down_inj [] _ _ (by simpa using x.property) (by simpa using y.property)
  exact List.reverse_injective (congrArg Subtype.val eq)

theorem child (x y : Addr d h) : (∃ i, (L.image x).val = i :: (L.image y).val) ↔
    (∃ j, x.val = j :: y.val) := by
  constructor
  · rintro ⟨i,e⟩
    rcases x with ⟨_ | ⟨a,t⟩,h⟩
    · simp [image,down] at e
    · change (L.down [] (a::t).reverse).reverse = i :: (L.image y).val at e
      rw [List.reverse_cons,L.join] at e
      simp only [down,List.reverse_append,List.reverse_singleton,List.singleton_append] at e
      have ht : t.length ≤ _ := Nat.le_of_succ_le h
      have he : L.image ⟨t,ht⟩ = L.image y := Subtype.ext (List.cons.inj e).2
      exact ⟨a,congrArg (fun z : Addr d _ => a :: z.val) (L.image_inj he)⟩
  · rintro ⟨a,he⟩
    refine ⟨L.f (y.val.reverse ++ [a]),?_⟩
    simp [image,he,L.join,down]

def embedding : Full d h ↪g Full N h :=
  ⟨⟨L.image,L.image_inj⟩,fun {x y} => or_congr (L.child x y) (L.child y x)⟩
end Lab

/-- Normal-order pattern. The common prefix is s, the left remainder
is a, and the right remainder is b. If one remainder is empty, either
orientation of the comparable pair is allowed. -/
def Before (a b : List (Fin d)) : Prop :=
  a = [] ∨ b = [] ∨ ∃ i j A B, a = i::A ∧ b = j::B ∧ i < j

def Pattern (s a b : List (Fin d)) (x y : Addr d h) : Prop :=
  x.val.reverse = s ++ a ∧ y.val.reverse = s ++ b ∧ Before a b

namespace Lab
variable (L : Lab d h N S)

def triple (s a b : List (Fin d)) := (L.down [] s ++ L.down s a) ++ L.down s b

theorem sorted {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    inside S (L.triple s a b) := by
  obtain ⟨ex,ey,ord⟩ := p
  have ha : (s ++ a).length ≤ h := by rw [← ex,List.length_reverse]; exact x.property
  have hb : (s ++ b).length ≤ h := by rw [← ey,List.length_reverse]; exact y.property
  have i1 := L.inside_down [] (s++a) (by simpa using ha)
  have i2 := L.inside_down [] (s++b) (by simpa using hb)
  rw [L.join,List.nil_append] at i1 i2
  have i := List.pairwise_append.mp i2.1
  unfold triple
  refine ⟨List.pairwise_append.mpr ⟨i1.1,i.2.1,?_⟩,
    List.forall_mem_append.mpr ⟨i1.2,fun u hu => i2.2 u (List.mem_append_right _ hu)⟩⟩
  intro u hu v hv
  rcases List.mem_append.mp hu with hs|hs
  · exact i.2.2 u hs v hv
  rcases ord with rfl|rfl|⟨a,b,t,w,rfl,rfl,ab⟩
  · simp [down] at hs
  · simp [down] at hv
  · exact L.fork s t w a b ab ha hb u hs v hv
end Lab

def address (h : ℕ) (L : List (Fin N)) : Addr N h :=
  if hl : L.length ≤ h then ⟨L.reverse,by simpa using hl⟩ else ⟨[],Nat.zero_le _⟩

variable {C : Type}

def read (c : Addr N h → Addr N h → C) (L : List (Fin N)) (r t : ℕ) : C × C :=
  let x := address h (L.take (r+t))
  let y := address h (L.take r ++ L.drop (r+t))
  (c x y,c y x)

theorem read_block (c : Addr N h → Addr N h → C) (S A B : List (Fin N)) :
    read c ((S ++ A) ++ B) S.length A.length =
      (c (address h (S ++ A)) (address h (S ++ B)),
       c (address h (S ++ B)) (address h (S ++ A))) := by
  have eq : ((S ++ A) ++ B).take S.length = S := by
    rw [List.append_assoc,List.take_left]
  unfold read
  rw [eq,← List.length_append,List.take_left,List.drop_left]

theorem Lab.decode (L : Lab d h N S) (c : Addr N h → Addr N h → C)
    {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    read c (L.triple s a b) s.length a.length =
      (c (L.embedding x) (L.embedding y),c (L.embedding y) (L.embedding x)) := by
  have one (z : Addr d h) (t : List (Fin d)) (e : z.val.reverse = s ++ t) :
      address h (L.down [] s ++ L.down s t) = L.embedding z := by
    have he : L.down [] z.val.reverse = L.down [] s ++ L.down s t := by
      rw [e,L.join,List.nil_append]
    rw [← he,address,dite_eq_left (by simpa [len] using z.property)]
    rfl
  have block := read_block c (L.down [] s) (L.down s a) (L.down s b)
  rw [L.len,L.len,one x a p.1,one y b p.2.1] at block
  exact block

/-- Equality of the colours of two pairs in the same ordered pattern.
When one word is a prefix of the other, the corresponding suffix can
be empty. Both orientations of the colour are included. -/
def Regular (c : Addr N h → Addr N h → C) (f : Full d h ↪g Full N h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (c (f x) (f y),c (f y) (f x)) = (c (f u) (f v),c (f v) (f u))

/-- Pair thinning, pages 2–3. The full subtree has the prescribed
branching number at every retained internal vertex. The embedding
preserves depth, the parent relation and the original child order. -/
theorem pairs (C : Type) [Finite C] (d h : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ c : Addr N h → Addr N h → C,
      ∃ f : Full d h ↪g Full N h, (∀ x, (f x).val.length = x.val.length) ∧
        (∀ x y : Addr d h, x.val.reverse < y.val.reverse →
          (f x).val.reverse < (f y).val.reverse) ∧ Regular c f := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨M,hM⟩ := allLengths (C := Fin (h+1) → Fin (h+1) → C × C)
    (2*h) (Nat.card (Addr d h))
  refine ⟨M,?_⟩
  intro N hn c
  let palette := fun L (r t : Fin (h+1)) => read c L r t
  obtain ⟨T,_,card,stable⟩ := hM (Finset.univ : Finset (Fin N)) (by simpa using hn) palette
  obtain ⟨L⟩ := labelling d h card
  refine ⟨L.embedding,L.depth,?_,?_⟩
  · intro x y lt
    change (L.down [] x.val.reverse).reverse.reverse < (L.down [] y.val.reverse).reverse.reverse
    simp only [List.reverse_reverse]
    exact L.monoDown [] _ _ (by simpa using x.property) (by simpa using y.property) lt
  · intro x y u v s a b t A B p q hs ha hb
    have hx : s.length + a.length ≤ h := by
      rw [← List.length_append,← p.1,List.length_reverse]
      exact x.property
    have hy : s.length + b.length ≤ h := by
      rw [← List.length_append,← p.2.1,List.length_reverse]
      exact y.property
    obtain ⟨z,hz⟩ := stable (s.length+a.length+b.length) (by omega)
    have eq := (hz _ (by simp [Lab.triple,Lab.len,Nat.add_assoc]) (L.sorted p)).trans
      (hz _ (by simp [Lab.triple,Lab.len,hs,ha,hb,Nat.add_assoc]) (L.sorted q)).symm
    have e := congrFun (congrFun eq ⟨s.length,by omega⟩) ⟨a.length,by omega⟩
    rw [← L.decode c p,← L.decode c q,← hs,← ha]
    exact e
end Thinning
end GS

/-! ### Upstream module `GSProof/Canonical.lean` -/

/-!
Appendix A, ordered classification after pair thinning. The colours
recorded by the Ramsey theorem include the original minimum-colour
arrows. The colour of a vertex can be unbounded, so only its comparison
with the colour at the other end of the pair is recorded.
-/

namespace GS
open _root_.SimpleGraph Thinning
variable {W : Type} {T : SimpleGraph W} {a d h : ℕ}

def tag (f : Frame T a) (x y : f.g.V) : Prop × Prop × Prop × Prop × Prop :=
  (x = y, f.g.G.Adj x y, f.γ x < f.γ y, f.γ x = f.γ y, f.D x y)

abbrev TreeHomogeneous (f : Frame T a) (p : Addr d h → f.g.V) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (tag f (p x) (p y),tag f (p y) (p x)) = (tag f (p u) (p v),tag f (p v) (p u))

namespace Canonical
variable {f : Frame T a} {p : Addr d h → f.g.V} {e : Bool}

theorem tests {x y u v : f.g.V} (eq : tag f x y = tag f u v) :
    (x = y ↔ u = v) ∧ (f.g.G.Adj x y ↔ f.g.G.Adj u v) ∧
    (f.γ x < f.γ y ↔ f.γ u < f.γ v) ∧ (f.γ x = f.γ y ↔ f.γ u = f.γ v) ∧
    (f.D x y ↔ f.D u v) := by
  simpa only [tag,Prod.mk.injEq,eq_iff_iff] using eq

/-- Split two root-first words at the end of their longest common prefix. -/
theorem split (l m : List (Fin d)) :
    ∃ s u v, l = s ++ u ∧ m = s ++ v ∧ (u = [] ∨ v = [] ∨
      ∃ i j L M, u = i::L ∧ v = j::M ∧ i ≠ j) := by
  induction l generalizing m with
  | nil => exact ⟨[],[],m,rfl,rfl,Or.inl rfl⟩
  | cons i l ih =>
    cases m with
    | nil => exact ⟨[],i::l,[],rfl,rfl,Or.inr (Or.inl rfl)⟩
    | cons j m =>
      by_cases h : i = j
      · subst j
        obtain ⟨s,u,v,rfl,rfl,hs⟩ := ih m
        exact ⟨i::s,u,v,rfl,rfl,hs⟩
      · exact ⟨[],i::l,j::m,rfl,rfl,Or.inr (Or.inr ⟨i,j,l,m,rfl,rfl,h⟩)⟩

/-- A ray traversing branch i above the shared prefix s, truncated at
the ambient height. Only the part before truncation is used. -/
def ray (h : ℕ) (s : List (Fin d)) (i : Fin d) (n : ℕ) : Addr d h :=
  address h (s ++ List.replicate n i)

theorem word {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + n ≤ h) :
    (ray h s i n).val.reverse = s ++ List.replicate n i := by
  rw [ray,address,dite_eq_left (by simpa using hn)]
  exact List.reverse_reverse _

theorem level {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + n ≤ h) :
    (ray h s i n).val.length = s.length + n := by
  rw [← List.length_reverse,word i hn,List.length_append,List.length_replicate]

theorem child {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + (n+1) ≤ h) :
    (ray h s i (n+1)).val = i :: (ray h s i n).val := by
  apply List.reverse_inj.mp
  rw [word i hn,List.reverse_cons,word i (show s.length + n ≤ h by omega),
    List.replicate_succ',List.append_assoc]

theorem separate {s : List (Fin d)} {n : ℕ} (hn : s.length + (n+1) ≤ h) :
    Function.Injective (fun i => ray h s i (n+1)) := by
  intro i j he
  have a := congrArg Subtype.val he
  change (ray h s i (n+1)).val = (ray h s j (n+1)).val at a
  rw [child i hn,child j hn] at a
  exact (List.cons.inj a).1

theorem pat {s : List (Fin d)} {m n : ℕ} {i j : Fin d} (lt : i < j)
    (hm : s.length + (m+1) ≤ h) (hn : s.length + (n+1) ≤ h) :
    Pattern s (List.replicate (m+1) i) (List.replicate (n+1) j)
      (ray h s i (m+1)) (ray h s j (n+1)) :=
  ⟨word _ hm,word _ hn,Or.inr (Or.inr ⟨i,j,_,_,List.replicate_succ,
    List.replicate_succ,lt⟩)⟩

/-- Fix the second end in the extreme branch. Every other branch
supports a first end with precisely the same tests as the original. -/
theorem cloneBoth (reg : TreeHomogeneous f p) {s L M : List (Fin d)} {i j : Fin d}
    {x y : Addr d h} (hx : x.val.reverse = s ++ i::L)
    (hy : y.val.reverse = s ++ j::M) (ne : i ≠ j) :
    ∃ t : Fin d, ∀ u : Fin d, u ≠ t →
      tag f (p x) (p y) =
        tag f (p (ray h s u (L.length+1))) (p (ray h s t (M.length+1))) ∧
      tag f (p y) (p x) =
        tag f (p (ray h s t (M.length+1))) (p (ray h s u (L.length+1))) := by
  have hm : s.length + (L.length+1) ≤ h := by
    simpa [hx] using (show x.val.reverse.length ≤ h by simpa using x.property)
  have hn : s.length + (M.length+1) ≤ h := by
    simpa [hy] using (show y.val.reverse.length ≤ h by simpa using y.property)
  rcases lt_or_gt_of_ne ne with ij|ij
  · let t : Fin d := ⟨d-1,by omega⟩
    refine ⟨t,fun u ut => ?_⟩
    have lt : u < t := by have ht : t.val = d-1 := rfl; omega
    have orig : Pattern s (i::L) (j::M) x y := ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,ij⟩)⟩
    have hh := reg orig (pat lt hm hn) rfl (by simp) (by simp)
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · let t : Fin d := ⟨0,by omega⟩
    refine ⟨t,fun u ut => ?_⟩
    have lt : t < u := by have ht : t.val = 0 := rfl; omega
    have orig : Pattern s (j::M) (i::L) y x := ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,ij⟩)⟩
    have hh := reg orig (pat lt hn hm) rfl (by simp) (by simp)
    exact ⟨congrArg Prod.snd hh,congrArg Prod.fst hh⟩

theorem clone (reg : TreeHomogeneous f p) {s L M : List (Fin d)} {i j : Fin d}
    {x y : Addr d h} (hx : x.val.reverse = s ++ i::L)
    (hy : y.val.reverse = s ++ j::M) (ne : i ≠ j) :
    ∃ t : Fin d, ∀ u : Fin d, u ≠ t →
      tag f (p x) (p y) =
        tag f (p (ray h s u (L.length+1))) (p (ray h s t (M.length+1))) := by
  obtain ⟨t,ht⟩ := cloneBoth reg hx hy ne
  exact ⟨t,fun u hu => (ht u hu).1⟩

theorem colors (reg : TreeHomogeneous f p) {s : List (Fin d)} {n : ℕ}
    (hn : s.length + (n+1) ≤ h) (i j : Fin d) (ne : i ≠ j)
    (eq : f.γ (p (ray h s i (n+1))) = f.γ (p (ray h s j (n+1)))) (u v : Fin d) :
    f.γ (p (ray h s u (n+1))) = f.γ (p (ray h s v (n+1))) := by
  let F := fun i => f.γ (p (ray h s i (n+1)))
  have ordered : ∃ i j, i < j ∧ F i = F j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨a,b,ab,hab⟩ := ordered
  have use (u v) (uv : u < v) : F u = F v :=
    (tests (congrArg Prod.fst
      (reg (pat ab hn hn) (pat uv hn hn) rfl (by simp) (by simp)))).2.2.2.1.mp hab
  rcases lt_trichotomy u v with uv|rfl|vu
  · exact use u v uv
  · rfl
  · exact (use v u vu).symm

/-- The colour of a lower neighbour of a chain vertex, if realized
anywhere on the chain, must occur one step away. -/
theorem chainEdge (Z : ℕ → f.g.V) {H : ℕ}
    (step : ∀ i, i < H → f.dir e (Z i) (Z (i+1))) {m n : ℕ}
    (hm : m ≤ H) (hn : n ≤ H) (z : f.g.V) (col : f.γ z = f.γ (Z m)) :
    (z = Z n → m = n) ∧
    (f.g.G.Adj z (Z n) → f.γ z < f.γ (Z n) →
      f.D z (Z n) ∧ ((e = true ∧ m+1 = n) ∨ (e = false ∧ n+1 = m))) := by
  cases e with
  | true =>
    have st (i : ℕ) (hi : i < H) : f.D (Z i) (Z (i+1)) := step i hi
    have mono : ∀ i j, i < j → j ≤ H → f.γ (Z i) < f.γ (Z j) := by
      intro i j ij
      induction j, ij using Nat.le_induction with
      | base => exact fun hi => (f.rule.mp (st i hi)).2.1
      | succ j _ ih => exact fun hj => (ih (by omega)).trans (f.rule.mp (st j hj)).2.1
    refine ⟨fun eq => ?_, fun adj lt => ?_⟩
    · rw [eq] at col
      rcases lt_trichotomy m n with lt|eq|gt
      · exact ((mono m n lt hn).ne col.symm).elim
      · exact eq
      · exact ((mono n m gt hm).ne col).elim
    · have mn : m < n := by
        rw [col] at lt
        rcases lt_trichotomy m n with l|rfl|g
        · exact l
        · exact (lt.ne rfl).elim
        · exact (lt.asymm (mono n m g hm)).elim
      have eq : m+1 = n := by
        by_contra he
        have hb := f.rule.mp (st (n-1) (by omega))
        rw [show n-1+1 = n by omega] at hb
        have lower := hb.2.2 z adj lt
        rw [col] at lower
        exact lower.not_gt (mono _ _ (by omega) (by omega))
      have hb := f.rule.mp (st m (by omega))
      rw [eq] at hb
      exact ⟨f.rule.mpr ⟨adj,lt,by rw [col]; exact hb.2.2⟩,Or.inl ⟨rfl,eq⟩⟩
  | false =>
    have st (i : ℕ) (hi : i < H) : f.D (Z (i+1)) (Z i) := step i hi
    have mono : ∀ i j, i < j → j ≤ H → f.γ (Z j) < f.γ (Z i) := by
      intro i j ij
      induction j, ij using Nat.le_induction with
      | base => exact fun hi => (f.rule.mp (st i hi)).2.1
      | succ j _ ih => exact fun hj => (f.rule.mp (st j hj)).2.1.trans (ih (by omega))
    refine ⟨fun eq => ?_, fun adj lt => ?_⟩
    · rw [eq] at col
      rcases lt_trichotomy m n with lt|eq|gt
      · exact ((mono m n lt hn).ne col).elim
      · exact eq
      · exact ((mono n m gt hm).ne col.symm).elim
    · have nm : n < m := by
        rw [col] at lt
        rcases lt_trichotomy n m with l|rfl|g
        · exact l
        · exact (lt.ne rfl).elim
        · exact (lt.asymm (mono m n g hn)).elim
      have hb := f.rule.mp (st n (by omega))
      have eq : n+1 = m := by
        by_contra he
        have lower := hb.2.2 z adj lt
        rw [col] at lower
        exact lower.not_gt (mono _ _ (by omega) (by omega))
      rw [eq] at hb
      exact ⟨f.rule.mpr ⟨adj,lt,by rw [col]; exact hb.2.2⟩,Or.inr ⟨rfl,eq⟩⟩

/-- The lower-coloured end of an edge can be moved to a ray through
the higher-coloured end, preserving the colour comparison needed to
test the minimum-colour condition. -/
theorem modelPair (ha : a+1 < d) (hd : 2 < d)
    (same : ∀ x y, x.val.length = y.val.length → p x = p y → x = y)
    (reg : TreeHomogeneous f p) (x y : Addr d h)
    (rel : p x = p y ∨ (f.g.G.Adj (p x) (p y) ∧ f.γ (p x) < f.γ (p y))) :
    ∃ (s : List (Fin d)) (i : Fin d) (m n : ℕ) (z : f.g.V),
      x.val.length = s.length + m ∧ y.val.length = s.length + n ∧
      tag f (p x) (p y) = tag f z (p (ray h s i n)) ∧
      f.γ z = f.γ (p (ray h s i m)) := by
  classical
  obtain ⟨s,L,M,hx,hy,hs⟩ := split x.val.reverse y.val.reverse
  have lx : x.val.length = s.length + L.length := by
    rw [← List.length_reverse,hx,List.length_append]
  have ly : y.val.length = s.length + M.length := by
    rw [← List.length_reverse,hy,List.length_append]
  have hm : s.length + L.length ≤ h := lx ▸ x.property
  have hn : s.length + M.length ≤ h := ly ▸ y.property
  rcases hs with hnil|hs
  · let t : Fin d := ⟨0,by omega⟩
    have bt : Before (List.replicate L.length t) (List.replicate M.length t) :=
      Or.inl (by simp [hnil])
    have orig : Pattern s L M x y := ⟨hx,hy,Or.inl hnil⟩
    exact ⟨s,t,L.length,M.length,p (ray h s t L.length),lx,ly,
      congrArg Prod.fst (reg orig ⟨word _ hm,word _ hn,bt⟩ rfl (by simp) (by simp)),rfl⟩
  rcases hs with hnil|⟨i,j,U,V,rfl,rfl,ij⟩
  · let t : Fin d := ⟨0,by omega⟩
    have bt : Before (List.replicate L.length t) (List.replicate M.length t) :=
      Or.inr (Or.inl (by simp [hnil]))
    have orig : Pattern s L M x y := ⟨hx,hy,Or.inr (Or.inl hnil)⟩
    exact ⟨s,t,L.length,M.length,p (ray h s t L.length),lx,ly,
      congrArg Prod.fst (reg orig ⟨word _ hm,word _ hn,bt⟩ rfl (by simp) (by simp)),rfl⟩
  · obtain ⟨t,ht⟩ := clone reg hx hy ij
    let S := Finset.univ.erase t
    have card : S.card = d-1 := by simp [S]
    let X := fun u => ray h s u (U.length+1)
    let Y := p (ray h s t (V.length+1))
    simp only [List.length_cons] at hm hn lx ly
    have use (u) (hu : u ∈ S) := ht u (Finset.mem_erase.mp hu).1
    rcases rel with eq|⟨adj,lt⟩
    · obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      have coll : p (X u) = p (X v) :=
        ((tests (use u hu)).1.mp eq).trans ((tests (use v hv)).1.mp eq).symm
      exact (uv (separate hm (same (X u) (X v) ((level u hm).trans
        (level v hm).symm) coll))).elim
    · have low (u) (hu : u ∈ S) : f.γ (p (X u)) ∈ f.smaller Y :=
        ⟨p (X u),((tests (use u hu)).2.1.mp adj).symm,rfl,
          (tests (use u hu)).2.2.1.mp lt⟩
      have small : (f.smaller Y).ncard < (S : Set (Fin d)).ncard := by
        rw [Set.ncard_coe_finset,card]
        exact lt_of_le_of_lt (f.lower Y) (by omega)
      obtain ⟨u,hu,v,_,ne,eq⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to small
        (f := fun u => f.γ (p (X u))) low (f.finite_smaller Y)
      exact ⟨s,t,U.length+1,V.length+1,p (X u),lx,ly,use u hu,
        colors reg hm u v ne eq u t⟩

theorem onRay (step : ∀ x y, (∃ i, y.val = i :: x.val) → f.dir e (p x) (p y))
    (s : List (Fin d)) (i : Fin d) (m n : ℕ) (z : f.g.V)
    (hm : s.length + m ≤ h) (hn : s.length + n ≤ h)
    (col : f.γ z = f.γ (p (ray h s i m))) :
    (z = p (ray h s i n) → m = n) ∧
    (f.g.G.Adj z (p (ray h s i n)) → f.γ z < f.γ (p (ray h s i n)) →
      f.D z (p (ray h s i n)) ∧
      ((e = true ∧ m+1 = n) ∨ (e = false ∧ n+1 = m))) :=
  chainEdge (fun k => p (ray h s i k)) (H := h-s.length)
    (fun k hk => step _ _ ⟨i,child _ (by omega)⟩) (by omega) (by omega) z col

end Canonical
open Canonical

/-- Ordered case of the classification in Appendix A. Under the
monotone step condition all edges run between consecutive levels and
point in the prescribed direction. -/
theorem classify (f : Frame T a) (e : Bool) (p : Addr d h → f.g.V)
    (ha : a+1 < d) (hd : 2 < d)
    (step : ∀ x y, (∃ i, y.val = i :: x.val) → f.dir e (p x) (p y))
    (same : ∀ x y, x.val.length = y.val.length → p x = p y → x = y)
    (reg : TreeHomogeneous f p) :
    Function.Injective p ∧ ∀ x y, f.g.G.Adj (p x) (p y) →
      (x.val.length+1 = y.val.length ∧ f.dir e (p x) (p y)) ∨
      (y.val.length+1 = x.val.length ∧ f.dir e (p y) (p x)) := by
  have bx (x : Addr d h) : x.val.length ≤ h := x.property
  constructor
  · intro x y he
    obtain ⟨s,i,m,n,z,lx,ly,t,c⟩ := modelPair ha hd same reg x y (Or.inl he)
    have mn := (onRay step s i m n z (lx ▸ bx x) (ly ▸ bx y) c).1 ((tests t).1.mp he)
    exact same x y (by omega) he
  · have forward (x y : Addr d h) (adj : f.g.G.Adj (p x) (p y))
        (lt : f.γ (p x) < f.γ (p y)) :
        (x.val.length+1 = y.val.length ∧ f.dir e (p x) (p y)) ∨
        (y.val.length+1 = x.val.length ∧ f.dir e (p y) (p x)) := by
      obtain ⟨s,i,m,n,z,lx,ly,t,c⟩ := modelPair ha hd same reg x y (Or.inr ⟨adj,lt⟩)
      have tr := tests t
      obtain ⟨arrow,he⟩ := (onRay step s i m n z (lx ▸ bx x) (ly ▸ bx y) c).2
        (tr.2.1.mp adj) (tr.2.2.1.mp lt)
      have D := tr.2.2.2.2.mpr arrow
      rcases he with ⟨rfl,eq⟩|⟨rfl,eq⟩
      · exact Or.inl ⟨by omega,D⟩
      · exact Or.inr ⟨by omega,D⟩
    intro x y adj
    rcases lt_or_gt_of_ne (f.proper _ _ adj) with lt|lt
    · exact forward x y adj lt
    · exact (forward y x adj.symm lt).symm
end GS

/-! ### Upstream module `GSProof/Short.lean` -/

namespace GS
open _root_.SimpleGraph Profiles

namespace HeightProof

variable {V : Type} [Finite V] {R : V → V → Prop} {l n h : ℕ} {A : Set V}

omit [Finite V] in
theorem layers (H : Height R l A n) :
    ∃ S : ℕ → Set V, S 0 = A ∧ ∀ k < n, Lift R l (S k) (S (k+1)) := by
  induction n generalizing A with
  | zero => exact ⟨fun _ => A,rfl,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    obtain ⟨B,step,ht⟩ := H
    obtain ⟨S,rfl,hS⟩ := ih ht
    refine ⟨fun k => Nat.casesOn k A S, rfl, ?_⟩
    rintro (_|k) hk
    · exact step
    · exact hS k (Nat.lt_of_succ_lt_succ hk)

/-- Choose all private children once, with an arbitrary value at unused inputs. -/
theorem children (S : ℕ → Set V) (hs : ∀ k < h, Lift R l (S k) (S (k+1))) :
    ∃ c : ℕ → V → Fin l → V, ∀ k < h, ∀ x ∈ S k,
      Function.Injective (c k x) ∧ ∀ i, c k x i ∈ S (k+1) ∧ R x (c k x i) ∧
        ∀ z ∈ S k, R z (c k x i) → z = x := by
  classical
  have one (k : ℕ) (x : V) : ∃ f : Fin l → V, k < h → x ∈ S k →
      Function.Injective f ∧ ∀ i, f i ∈ S (k+1) ∧ R x (f i) ∧
        ∀ z ∈ S k, R z (f i) → z = x := by
    by_cases he : k < h ∧ x ∈ S k
    · let B := {y | y ∈ S (k+1) ∧ R x y ∧ ∀ z ∈ S k, R z y → z = x}
      let := Fintype.ofFinite B
      have b : l ≤ Fintype.card B := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact hs k he.1 x he.2
      let g := (Fin.castLEEmb b).trans (Fintype.equivFin B).symm.toEmbedding
      exact ⟨fun i => (g i).val,fun _ _ =>
        ⟨Subtype.val_injective.comp g.injective,fun i => (g i).property⟩⟩
    · exact ⟨fun _ => x,fun hk hx => (he ⟨hk,hx⟩).elim⟩
  choose c hc using one
  exact ⟨c,fun k hk x hx => hc k x hk hx⟩

def loc (c : ℕ → V → Fin l → V) (r : V) : List (Fin l) → V
  | [] => r
  | i::u => c u.length (loc c r u) i

theorem rooted (hh : h ≤ n) (ha : A.Nonempty) (H : Height R l A n) :
    ∃ p : Addr l h → V,
      (∀ x y, x.val.length = y.val.length → p x = p y → x = y) ∧
      ∀ x y, x.val.length + 1 = y.val.length →
        (R (p x) (p y) ↔ ∃ i, y.val = i :: x.val) := by
  obtain ⟨S,rfl,hS⟩ := layers H
  obtain ⟨r,hr⟩ := ha
  obtain ⟨c,hc⟩ := children S hS
  let p := loc c r
  have mem (u : List (Fin l)) (hu : u.length ≤ n) : p u ∈ S u.length := by
    induction u with
    | nil => exact hr
    | cons i u ih =>
      have lt : u.length < n := hu
      exact ((hc _ lt _ (ih lt.le)).2 i).1
  have inj (u v : List (Fin l)) (hu : u.length ≤ n) (eq : u.length = v.length)
      (pe : p u = p v) : u = v := by
    induction u generalizing v with
    | nil => cases v <;> simp_all only [List.length_nil,List.length_cons,Nat.zero_ne_add_one]
    | cons i u ih =>
      cases v with
      | nil => simp at eq
      | cons j v =>
        simp only [List.length_cons,Nat.succ.injEq] at eq
        have lt : u.length < n := hu
        have lt' : v.length < n := eq ▸ lt
        have h1 := hc _ lt _ (mem u lt.le)
        have h2 := hc _ lt' _ (mem v lt'.le)
        have r1 : R (p u) (p (i::u)) := (h1.2 i).2.1
        rw [pe] at r1
        have ev := (h2.2 j).2.2 _ (eq ▸ mem u lt.le) r1
        obtain rfl := ih v lt.le eq ev
        exact congrArg (· :: u) (h1.1 pe)
  refine ⟨fun x => p x.val,fun x y eq pe => Subtype.ext (inj _ _ (x.property.trans hh) eq pe),?_⟩
  rintro ⟨u,hu⟩ ⟨_|⟨i,v⟩,hv⟩ eq
  · simp at eq
  · simp only [List.length_cons,Nat.succ.injEq] at eq
    have lt : v.length < n := hv.trans hh
    have hi := (hc _ lt _ (mem v lt.le)).2 i
    constructor
    · intro a
      have ev := hi.2.2 (p u) (eq ▸ mem u (hu.trans hh)) a
      obtain rfl := inj u v (hu.trans hh) eq ev
      exact ⟨i,rfl⟩
    · rintro ⟨j,ej⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj ej
      exact hi.2.1

theorem extend {d b h : ℕ} (le : d ≤ b) : Full d h ⊴ Full b h := by
  let g := Fin.castLEEmb le
  let p : Addr d h → Addr b h := fun x => ⟨x.val.map g,by simpa using x.property⟩
  have inj := List.map_injective_iff.mpr g.injective
  have iff (x y : Addr d h) : (∃ j, (p x).val = j :: (p y).val) ↔ ∃ i, x.val = i :: y.val := by
    constructor
    · rintro ⟨j,e⟩
      obtain ⟨i,u,hx,_,hu⟩ := List.map_eq_cons_iff.mp (show x.val.map g = j :: y.val.map g from e)
      exact ⟨i,by rw [hx,inj hu]⟩
    · rintro ⟨i,e⟩
      exact ⟨g i,by simp [p,e]⟩
  refine ⟨⟨⟨p,fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))⟩,?_⟩⟩
  intro x y
  exact or_congr (iff x y) (iff y x)

omit [Finite V] in
theorem inherited {d : ℕ} (q : Full d h ↪g Full l h)
    (level : ∀ x, (q x).val.length = x.val.length)
    (p : Addr l h → V)
    (priv : ∀ x y, x.val.length+1 = y.val.length → (R (p x) (p y) ↔ ∃ i, y.val = i :: x.val)) :
    ∀ x y, x.val.length+1 = y.val.length → (R (p (q x)) (p (q y)) ↔ ∃ i, y.val = i :: x.val) := by
  intro x y depth
  have direction {b : ℕ} (u v : Addr b h) (eq : u.val.length + 1 = v.val.length) :
      (Full b h).Adj u v ↔ ∃ i, v.val = i :: u.val := by
    refine ⟨fun e => e.resolve_left ?_,Or.inr⟩
    rintro ⟨i,he⟩
    rw [he,List.length_cons] at eq
    omega
  have dep : (q x).val.length + 1 = (q y).val.length := by rw [level,level,depth]
  rw [priv _ _ dep,← direction _ _ dep,← direction _ _ depth]
  exact q.map_rel_iff
end HeightProof

variable {W : Type} {T : SimpleGraph W} {d h : ℕ}

/-- Page 19. Starting from an arbitrary root in A, lift to private neighbours,
then use pair thinning and ordered classification. Privacy turns every
edge between the surviving images into a parent-child edge. -/
theorem short_of_full (sub : T ⊴ Full d h) (a : ℕ) :
    ∃ l, Profiles.Short T a l h := by
  let b := d+a+3
  obtain ⟨l,hl⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) b h
  refine ⟨l,?_⟩
  intro f e A n ne ht
  by_contra! le
  obtain ⟨p,inj,priv⟩ := HeightProof.rooted le ne ht
  obtain ⟨q,level,_,reg⟩ := hl l le_rfl (fun x y => tag f (p x) (p y))
  let t : Addr b h → f.g.V := p ∘ q
  have edge : ∀ x y, x.val.length+1=y.val.length →
      (f.dir e (t x) (t y) ↔ ∃ i, y.val = i :: x.val) :=
    HeightProof.inherited q level p priv
  have step (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.dir e (t x) (t y) := by
    obtain ⟨i,eq⟩ := ch
    exact (edge _ _ (by rw [eq,List.length_cons])).2 ⟨i,eq⟩
  have same (x y : Addr b h) (lev : x.val.length=y.val.length) (eq : t x = t y) : x = y :=
    q.injective (inj _ _ (by rw [level,level,lev]) eq)
  obtain ⟨it,cl⟩ := classify f e t (by unfold b; omega) (by unfold b; omega) step same reg
  have forward (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.g.G.Adj (t x) (t y) := by
    have r := step x y ch
    cases e
    · exact (f.rule.mp r).1.symm
    · exact (f.rule.mp r).1
  apply f.free
  apply sub.trans
  apply (HeightProof.extend (h := h) (show d ≤ b by unfold b; omega)).trans
  refine ⟨⟨⟨t,it⟩,?_⟩⟩
  intro x y
  constructor
  · intro r
    rcases cl x y r with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr ((edge _ _ dep).mp u)
    · exact Or.inl ((edge _ _ dep).mp u)
  · rintro (r|r)
    · exact (forward _ _ r).symm
    · exact forward _ _ r

theorem short [Finite W] (ht : T.IsTree) (a : ℕ) :
    ∃ l h, Profiles.Short T a l h := by
  let := Fintype.ofFinite W
  obtain ⟨l,h⟩ := short_of_full (universal ht (Fintype.equivFin W).toEmbedding) a
  exact ⟨l,Fintype.card W,h⟩

end GS

/-! ### Upstream module `GSProof/AlphabetTree.lean` -/

/-! Appendix A, p. 17. The decreasing breadth-first labelling, stripping
a common suffix, and obtaining an unwanted edge in both settings. -/
namespace GS
open _root_.SimpleGraph
namespace AlphabetTree

variable {d h k : ℕ}

/-- The indices decrease strictly as the depth increases, and are
globally distinct even for vertices at equal depth. -/
theorem breadth (d h : ℕ) :
    ∃ t : Addr d h → ℕ, Function.Injective t ∧
      ∀ x y, x.val.length < y.val.length → t y < t x := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let N := Fintype.card (Addr d h)
  let idx := Fintype.equivFin (Addr d h)
  let t := fun x : Addr d h => (h - x.val.length) * N + (idx x).val
  have ord (x y : Addr d h) (dep : x.val.length < y.val.length) : t y < t x := by
    have inx := x.property
    have iny := y.property
    have high := Nat.mul_le_mul_right N (show h-y.val.length+1 ≤ h-x.val.length by omega)
    have low : (idx y).val < N := (idx y).isLt
    rw [Nat.succ_mul] at high
    unfold t
    omega
  refine ⟨t,?_,ord⟩
  intro x y eq
  rcases lt_trichotomy x.val.length y.val.length with lt|len|gt
  · exact ((ord x y lt).ne eq.symm).elim
  · unfold t at eq
    rw [len] at eq
    exact idx.injective (Fin.ext (Nat.add_left_cancel eq))
  · exact ((ord y x gt).ne eq).elim

/-- Read each root path from its deepest vertex to its root, omitting
the index of the root itself. -/
structure Lab (d h : ℕ) where
  t : Addr d h → ℕ
  inj : Function.Injective t
  ord : ∀ x y, x.val.length < y.val.length → t y < t x
  P : Addr d h → List ℕ
  nil : ∀ x, x.val = [] → P x = []
  cons : ∀ x y, (∃ i, x.val = i :: y.val) → P x = t x :: P y

theorem existsLab (d h : ℕ) : Nonempty (Lab d h) := by
  obtain ⟨t,inj,ord⟩ := breadth d h
  let path : (L : List (Fin d)) → L.length ≤ h → List ℕ :=
    List.rec (motive := fun L : List (Fin d) => L.length ≤ h → List ℕ)
      (fun _ => []) (fun i _ p hL => t ⟨i::_,hL⟩ :: p (by simp at hL;omega))
  refine ⟨t,inj,ord,fun x => path x.val x.property,?_,?_⟩
  · rintro ⟨L,hL⟩ h
    change L = [] at h
    subst L
    rfl
  · rintro ⟨L,hL⟩ ⟨K,hK⟩ ⟨i,hi⟩
    change L = i::K at hi
    subst L
    rfl

/-- A shared index identifies a single vertex, hence an entire
suffix. Remove the common suffix to leave disjoint words. -/
theorem cut (P Q : List ℕ)
    (coh : ∀ i L U M V, P = L ++ i::U → Q = M ++ i::V → U = V) :
    ∃ U V S, P = U ++ S ∧ Q = V ++ S ∧ U.Disjoint V := by
  induction P with
  | nil => exact ⟨[],Q,[],rfl,by simp,by simp⟩
  | cons i P ih =>
    by_cases mem : i ∈ Q
    · obtain ⟨V,S,eq⟩ := List.append_of_mem mem
      have ps := coh i [] P V S rfl eq
      exact ⟨[],V,i::S,by simp [ps],eq,by simp⟩
    obtain ⟨U,V,S,pu,qv,dis⟩ := ih (fun j L A M B h1 h2 =>
      coh j (i::L) A M B (by simp [h1]) h2)
    exact ⟨i::U,V,S,by simp [pu],qv,List.disjoint_cons_left.mpr
      ⟨fun hi => mem (qv.symm ▸ List.mem_append_left S hi),dis⟩⟩

/-- Undo the substitution of a common final word one letter at a time. -/
theorem undo (a : O18Alphabet k h) (P Q S : List ℕ)
    (ip : O18Inc (P ++ S)) (iq : O18Inc (Q ++ S)) :
    a.G.Adj (a.v (Q ++ S)) (a.v (P ++ S)) ↔ a.G.Adj (a.v Q) (a.v P) := by
  induction S using List.reverseRecOn with
  | nil => simp
  | append_singleton S e ih =>
    rw [← List.append_assoc] at ip iq
    rw [← List.append_assoc,← List.append_assoc,← a.append _ _ iq,← a.append _ _ ip,
      ← a.shiftAdj _ _ _ iq ip]
    exact ih (List.pairwise_append.mp ip).1 (List.pairwise_append.mp iq).1

namespace Lab
variable (L : Lab d h)

theorem length (x : Addr d h) : (L.P x).length = x.val.length := by
  rcases x with ⟨u,hu⟩
  induction u with
  | nil => rw [L.nil _ rfl]; rfl
  | cons i u ih =>
    let y : Addr d h := ⟨u, by simp at hu;omega⟩
    rw [L.cons _ y ⟨i,rfl⟩,List.length_cons,ih y.property]
    rfl

theorem head (x : Addr d h) : L.P x = [] ∨ ∃ y : Addr d h,
    (∃ i, x.val = i :: y.val) ∧ L.P x = L.t x :: L.P y := by
  rcases x with ⟨_|⟨i,u⟩,hu⟩
  · exact Or.inl (L.nil _ rfl)
  let y : Addr d h := ⟨u, by simp at hu;omega⟩
  exact Or.inr ⟨y,⟨i,rfl⟩,L.cons _ y ⟨i,rfl⟩⟩

theorem prop (x : Addr d h) :
    O18Inc (L.P x) ∧ ∀ i ∈ L.P x, L.t x ≤ i := by
  rcases x with ⟨u,hu⟩
  induction u with
  | nil => rw [L.nil _ rfl]; simp [O18Inc]
  | cons i u ih =>
    let x : Addr d h := ⟨i::u,hu⟩
    let y : Addr d h := ⟨u, by simp at hu;omega⟩
    have lt := L.ord y x (Nat.lt_succ_self _)
    have lower (j) (hj : j ∈ L.P y) : L.t x < j := lt.trans_le ((ih y.property).2 j hj)
    rw [L.cons _ y ⟨i,rfl⟩]
    refine ⟨List.pairwise_cons.mpr ⟨lower,(ih y.property).1⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact le_rfl
    · exact (lower j mem).le

theorem hit (x : Addr d h) (i : ℕ) (U V : List ℕ) (he : L.P x = U ++ i :: V) :
    ∃ y : Addr d h, L.t y = i ∧ L.P y = i :: V := by
  induction U generalizing x with
  | nil =>
    rcases L.head x with nil|⟨y,_,hy⟩
    · simp [nil] at he
    exact ⟨x,(List.cons.inj (hy.symm.trans he)).1,he⟩
  | cons j U ih =>
    rcases L.head x with nil|⟨y,_,hy⟩
    · simp [nil] at he
    exact ih y (List.cons.inj (hy.symm.trans he)).2

theorem strip (x y : Addr d h) :
    ∃ U V S, L.P x = U ++ S ∧ L.P y = V ++ S ∧ U.Disjoint V := by
  apply cut
  intro i A U B V px py
  obtain ⟨u,hu,eu⟩ := L.hit _ _ _ _ px
  obtain ⟨v,hv,ev⟩ := L.hit _ _ _ _ py
  obtain rfl := L.inj (hu.trans hv.symm)
  exact (List.cons.inj (eu.symm.trans ev)).2

theorem limit : ∃ N : ℕ, ∀ x, ∀ i ∈ L.P x, i < N := by
  classical
  let := Fintype.ofFinite (Addr d h)
  refine ⟨Finset.univ.sup L.t + 1,?_⟩
  intro x i hi
  obtain ⟨U,V,eq⟩ := List.append_of_mem hi
  obtain ⟨y,rfl,_⟩ := L.hit _ _ _ _ eq
  exact Nat.lt_succ_of_le (Finset.le_sup (f := L.t) (Finset.mem_univ y))

theorem distinct (a : O18Alphabet k h) :
    Function.Injective (fun x => a.v (L.P x)) := by
  intro x y eq
  change a.v (L.P x) = a.v (L.P y) at eq
  have ip := (L.prop x).1
  have iq := (L.prop y).1
  have border (i : ℕ) (P : List ℕ) (inc : O18Inc (i::P)) :
      a.v [] ≠ a.v (i::P) := by
    intro eq
    obtain ⟨e,he,hp,hq⟩ := o18Extension [] (i::P) (List.Pairwise.nil) inc (i+1)
    have same : a.v [e] = a.v (i::(P ++ [e])) := by
      change a.v ([] ++ [e]) = a.v ((i::P) ++ [e])
      rw [← a.append _ _ hp,← a.append _ _ hq,eq]
    have ie := a.distinct e i [] _ hp hq same
    omega
  rcases L.head x with ex|⟨u,_,ex⟩ <;> rcases L.head y with ey|⟨v,_,ey⟩ <;>
    rw [ex,ey] at eq
  · have nx := L.length x
    have ny := L.length y
    rw [ex] at nx
    rw [ey] at ny
    exact Subtype.ext ((List.length_eq_zero_iff.mp nx.symm).trans
      (List.length_eq_zero_iff.mp ny.symm).symm)
  · rw [ey] at iq
    exact (border _ _ iq eq).elim
  · rw [ex] at ip
    exact (border _ _ ip eq.symm).elim
  · rw [ex] at ip
    rw [ey] at iq
    exact L.inj (a.distinct _ _ _ _ ip iq eq)

theorem sorted {x y : Addr d h} (xy : L.t x < L.t y) :
    ∃ U, L.P x = L.t x :: U ∧ O18Inc (L.t x :: L.P y) := by
  have len : y.val.length ≤ x.val.length := le_of_not_gt fun lt => xy.asymm (L.ord x y lt)
  rcases L.head x with nil|⟨u,_,head⟩
  · have eq := L.length x
    rw [nil,List.length_nil] at eq
    have he : x = y := Subtype.ext ((List.length_eq_zero_iff.mp eq.symm).trans
      (List.length_eq_zero_iff.mp (by omega : y.val.length = 0)).symm)
    exact (xy.ne (congrArg L.t he)).elim
  exact ⟨_,head,List.pairwise_cons.mpr
    ⟨fun i hi => xy.trans_le ((L.prop y).2 i hi),(L.prop y).1⟩⟩

theorem adjacent (a : O18Alphabet k h) {x y : Addr d h} (ch : ∃ i, x.val = i :: y.val) :
    a.G.Adj (a.v (L.P y)) (a.v (L.P x)) := by
  have inc := (L.prop x).1
  rw [L.cons x y ch] at inc ⊢
  rw [← a.cons _ _ inc]
  exact a.arrow _ _ inc

end Lab

/-- The edge after removal of the path to the last common ancestor.
The smaller layer i is at least as deep as the other endpoint. -/
abbrev Unwanted (a : O18Alphabet k h) : Prop :=
  ∃ i U Q, O18Inc (i::U) ∧ O18Inc (i::Q) ∧ U.Disjoint Q ∧
    (U=[] → ∃ q, Q=[q]) ∧ U.length ≤ h ∧ Q.length ≤ h ∧ a.G.Adj (a.v Q) (a.v (i::U))

namespace Lab
variable (L : Lab d h)

/-- The only possible edge, barring an unwanted pair, joins a child
to its parent. The length comparison is essential in the sibling case. -/
theorem parent (a : O18Alphabet k h) (none : ¬ Unwanted a) {x y : Addr d h}
    (xy : L.t x < L.t y) (adj : a.G.Adj (a.v (L.P y)) (a.v (L.P x))) :
    ∃ i, x.val = i :: y.val := by
  by_contra fail
  apply none
  have len : y.val.length ≤ x.val.length := le_of_not_gt fun lt => xy.asymm (L.ord x y lt)
  have strict : ∀ i, L.P x ≠ i :: L.P y := by
    intro i eq
    rcases L.head x with nil|⟨z,ch,head⟩
    · simp [nil] at eq
    have yz : z = y := L.distinct a (congrArg a.v (List.cons.inj (head.symm.trans eq)).2)
    exact fail (yz ▸ ch)
  obtain ⟨P,Q,S,px,py,dis⟩ := L.strip x y
  have lp := L.length x
  have lq := L.length y
  rw [px,List.length_append] at lp
  rw [py,List.length_append] at lq
  have ip := (L.prop x).1
  have iq := (L.prop y).1
  rw [px] at ip adj
  rw [py] at iq adj
  have ed := (undo a P Q S ip iq).mp adj
  cases P with
  | nil =>
    rw [List.length_nil] at lp
    have eq := List.length_eq_zero_iff.mp (by omega : Q.length = 0)
    exact (ed.ne (congrArg a.v eq)).elim
  | cons i U =>
    rw [List.length_cons] at lp
    have ix : i = L.t x := by
      obtain ⟨_,head,_⟩ := L.sorted xy
      exact (List.cons.inj (px.symm.trans head)).1
    have less (j : ℕ) (hj : j ∈ Q) : i < j := by
      rw [ix]
      exact xy.trans_le ((L.prop y).2 j (py.symm ▸ List.mem_append_left S hj))
    have bx := x.property
    have by' := y.property
    refine ⟨i,U,Q,(List.pairwise_append.mp ip).1,List.pairwise_cons.mpr
      ⟨less,(List.pairwise_append.mp iq).1⟩,(List.disjoint_cons_left.mp dis).2,
      ?_,by omega,by omega,ed⟩
    intro en
    rw [en,List.length_nil] at lp
    apply List.length_eq_one_iff.mp
    have pos : Q ≠ [] := by
      intro eq
      apply strict i
      simp [px,py,en,eq]
    have := List.length_pos_of_ne_nil pos
    omega

theorem full (a : O18Alphabet k h) (none : ¬ Unwanted a) :
    ∀ x y, a.G.Adj (a.v (L.P x)) (a.v (L.P y)) ↔ (Full d h).Adj x y := by
  intro x y
  constructor
  · intro adj
    rcases lt_trichotomy (L.t x) (L.t y) with lt|eq|gt
    · exact Or.inl (L.parent a none lt adj.symm)
    · exact (adj.ne (congrArg (fun v => a.v (L.P v)) (L.inj eq))).elim
    · exact Or.inr (L.parent a none gt adj)
  · rintro (ch|ch)
    · exact (L.adjacent a ch).symm
    · exact L.adjacent a ch

end Lab
end AlphabetTree
open AlphabetTree

namespace AlphabetTree
variable {d h k N : ℕ} {V : Type}

/-- A finite realization of comparisons involving the labels of a
particular tree suffices. Only later-to-earlier relations are tested. -/
theorem Lab.real (L : Lab d h) (a : O18Alphabet k h) (none : ¬ Unwanted a)
    (limit : ∀ x, ∀ i ∈ L.P x, i < N) (v : List ℕ → V) (R : V → V → Prop)
    (eq : ∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (v P = v Q ↔ a.v P = a.v Q))
    (adj : ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (R (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Function.Injective (fun x => v (L.P x)) ∧
    ∀ x y, L.t x < L.t y → (R (v (L.P y)) (v (L.P x)) ↔ (Full d h).Adj y x) := by
  refine ⟨fun x y he => L.distinct a ((eq _ _ (L.prop x).1 (L.prop y).1
    (limit x) (limit y)).mp he),?_⟩
  intro x y lt
  obtain ⟨U,hx,inc⟩ := L.sorted lt
  rw [← L.full a none,hx]
  exact adj _ _ _ (hx ▸ (L.prop x).1) inc (hx ▸ limit x) (limit y)

end AlphabetTree

/-- In the ordinary case the finite realization would contain an induced
copy of the forbidden tree if no unwanted pair existed. -/
theorem o18RealTree {W : Type} {T : SimpleGraph W} {d h k : ℕ}
    (embed : T ⊴ Full d h) (a : O18Alphabet k h)
    (realize : ∀ N, ∃ (g : Graph) (v : List ℕ → g.V), (¬ T ⊴ g.G) ∧
      (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
        (v P = v Q ↔ a.v P = a.v Q)) ∧
      ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
        (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
        (g.G.Adj (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Unwanted a := by
  by_contra none
  obtain ⟨L⟩ := existsLab d h
  obtain ⟨N,limit⟩ := L.limit
  obtain ⟨g,v,free,eq,adj⟩ := realize N
  obtain ⟨inj,rel⟩ := L.real a none limit v g.G.Adj eq adj
  apply free
  apply embed.trans
  refine ⟨⟨⟨fun x => v (L.P x),inj⟩,?_⟩⟩
  intro x y
  change g.G.Adj (v (L.P x)) (v (L.P y)) ↔ _
  rcases lt_trichotomy (L.t x) (L.t y) with lt|same|gt
  · rw [adj_comm,rel x y lt,adj_comm]
  · obtain rfl := L.inj same
    simp
  · exact rel y x gt

/-- For minimum-colour arrows, apply pair thinning to the finite
realization. Classification restricts all ambient edges to consecutive
levels, where the downward relation is known precisely. -/
theorem a18Tree {W : Type} {T : SimpleGraph W} {d h k : ℕ}
    (embed : T ⊴ Full d h) (a : O18Alphabet (k+1) h)
    (realize : ∀ N, ∃ (f : Frame T k) (e : Bool) (g : List ℕ → f.g.V),
      (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
        (g P = g Q ↔ a.v P = a.v Q)) ∧
      ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
        (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
        (f.dir e (g Q) (g (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Unwanted a := by
  by_contra none
  let b := d+k+3
  obtain ⟨m,thin⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) b h
  obtain ⟨L⟩ := existsLab m h
  obtain ⟨N,limit⟩ := L.limit
  obtain ⟨f,e,g,eq,adj⟩ := realize N
  obtain ⟨inj,rel⟩ := L.real a none limit g (f.dir e) eq adj
  let p := fun x => g (L.P x)
  have priv (x y : Addr m h) (dep : x.val.length+1 = y.val.length) :
      f.dir e (p x) (p y) ↔ ∃ i, y.val = i :: x.val := by
    change f.dir e (g (L.P x)) (g (L.P y)) ↔ _
    rw [rel y x (L.ord x y (by omega))]
    refine ⟨fun xy => xy.resolve_left ?_,Or.inr⟩
    rintro ⟨i,hi⟩
    rw [hi,List.length_cons] at dep
    omega
  obtain ⟨q,depth,_,reg⟩ := thin m le_rfl (fun x y => tag f (p x) (p y))
  let t := p ∘ q
  have edge : ∀ x y, x.val.length+1 = y.val.length →
      (f.dir e (t x) (t y) ↔ ∃ i, y.val = i :: x.val) :=
    HeightProof.inherited q depth p priv
  have step (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.dir e (t x) (t y) := by
    obtain ⟨i,hi⟩ := ch
    exact (edge _ _ (by rw [hi,List.length_cons])).mpr ⟨i,hi⟩
  have ti : Function.Injective t := inj.comp q.injective
  obtain ⟨_,classification⟩ := classify f e t (by unfold b;omega) (by unfold b;omega)
    step (fun _ _ _ he => ti he) reg
  have forward (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.g.G.Adj (t x) (t y) :=
    f.arrowSub ((f.adj_iff_dir e _ _).mpr (Or.inl (step x y ch)))
  apply f.free
  apply embed.trans
  apply (HeightProof.extend (h := h) (show d ≤ b by unfold b;omega)).trans
  refine ⟨⟨⟨t,ti⟩,?_⟩⟩
  intro x y
  constructor
  · intro xy
    rcases classification x y xy with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr ((edge _ _ dep).mp u)
    · exact Or.inl ((edge _ _ dep).mp u)
  · rintro (ch|ch)
    · exact (forward _ _ ch).symm
    · exact forward _ _ ch

end GS

/-! ### Upstream module `GSProof/Realized.lean` -/

namespace GS
open _root_.SimpleGraph

variable {W : Type} {T : SimpleGraph W} {k d h : ℕ}

/-- Ordered word tests on a finite set of indices can be read at one
argument in a single frame, including all tests for descending arrows. -/
def A18Realization (T : SimpleGraph W) (a : O18Alphabet (k+1) h) : Prop :=
  ∀ N : ℕ, ∃ (f : Frame T k) (e : Bool) (g : List ℕ → f.g.V),
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (g P = g Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (f.dir e (g Q) (g (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))

theorem A18Realization.restrict {a : O18Alphabet (k+1) h} (real : A18Realization T a)
    {σ : ℕ → ℕ} (mono : StrictMono σ) : A18Realization T (Unwanted.restrict a mono) := by
  intro N
  obtain ⟨f,e,g,eq,dir⟩ := real (σ N)
  have lower (P : List ℕ) (lo : ∀ i ∈ P, i < N) : ∀ i ∈ P.map σ, i < σ N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact mono (lo _ hj)
  refine ⟨f,e,fun P => g (P.map σ),?_,?_⟩
  · exact fun P Q ip iq lp lq =>
      eq _ _ (o18IncMap ip mono) (o18IncMap iq mono) (lower P lp) (lower Q lq)
  · exact fun i U Q iu iq lu lq =>
      dir (σ i) (U.map σ) (Q.map σ) (o18IncMap iu mono) (o18IncMap iq mono)
        (lower _ lu) (lower _ lq)

def O18Realization (T : SimpleGraph W) (a : O18Alphabet k h) : Prop :=
  ∀ N : ℕ, ∃ (g : Graph) (v : List ℕ → g.V), (¬ T ⊴ g.G) ∧
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (v P = v Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (g.G.Adj (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))

theorem O18Realization.restrict {a : O18Alphabet k h} (real : O18Realization T a)
    {σ : ℕ → ℕ} (mono : StrictMono σ) : O18Realization T (Unwanted.restrict a mono) := by
  intro N
  obtain ⟨g,v,free,eq,dir⟩ := real (σ N)
  have lower (P : List ℕ) (lo : ∀ i ∈ P, i < N) : ∀ i ∈ P.map σ, i < σ N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact mono (lo _ hj)
  refine ⟨g,fun P => v (P.map σ),free,?_,?_⟩
  · exact fun P Q ip iq lp lq =>
      eq _ _ (o18IncMap ip mono) (o18IncMap iq mono) (lower P lp) (lower Q lq)
  · exact fun i U Q iu iq lu lq =>
      dir (σ i) (U.map σ) (Q.map σ) (o18IncMap iu mono) (o18IncMap iq mono)
        (lower _ lu) (lower _ lq)

def O18Realized (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ (d h : ℕ) (a : O18Alphabet k h), T ⊴ Full d h ∧ O18Realization T a

def A18Realized (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ (e : Bool) (f : ℕ → Frame T k) (X : A18Rows f),
    (∀ i, i < χ (f i).H (X i)) → A18Play (f := f) e X →
      ∃ (d h : ℕ) (a : O18Alphabet (k+1) h), T ⊴ Full d h ∧ A18Realization T a

theorem o18StageRealized (stage : O18Realized T k) : O18RamseyStage T k := by
  intro g free clique play
  obtain ⟨d,h,a,sub,r⟩ := stage g free clique play
  exact ⟨h,Unwanted.ramsey a (fun _ mono => o18RealTree sub _ (r.restrict mono))⟩

theorem ordinaryRealized (stage : O18Realized T k) : Ordinary18 T k :=
  ordinary18FromRamsey (o18StageRealized stage)

theorem arrowRealized (stage : A18Realized T k) : Arrow18 T k := by
  intro e f X large
  change A18Goal (f := f) e X
  by_contra bad
  obtain ⟨d,h,a,sub,r⟩ := stage e f X large (a18Tower large bad)
  obtain ⟨_,⟨edge⟩⟩ := Unwanted.ramsey a (fun _ mono => a18Tree sub _ (r.restrict mono))
  obtain ⟨words⟩ := o18Reduce edge
  exact o18Impossible words

end GS

/-! ### Upstream module `GSProof/Convert.lean` -/

/-!
From finite word stages to the simultaneous limits used in Lemma 18.
Each auxiliary graph keeps precisely the arrows going to earlier
layers, and then treats these retained edges as undirected edges.
This lets the ordinary word argument apply in both settings.
-/

namespace GS.Batch
open _root_.SimpleGraph Limit
noncomputable section
open scoped Classical

variable {c : Ctx} {k h m n i j : ℕ} {P Q : List ℕ}

namespace Tower
variable (t : Tower c h)

/-- Earlier layers are disjoint and the argument is always placed last. -/
def level (n : ℕ) (x : (c.g (t.r n)).V) :=
  if p : ∃ i, i < n ∧ x ∈ t.A i (t.r n) then p.choose else n

theorem level_of_mem {x : (c.g (t.r n)).V} (lo : i < n) (hx : x ∈ t.A i (t.r n)) :
    t.level n x = i := by
  have ne : ∃ i, i < n ∧ x ∈ t.A i (t.r n) := ⟨_,lo,hx⟩
  rw [level,dite_eq_left ne]
  obtain ⟨le,mem⟩ := ne.choose_spec
  rcases lt_trichotomy ne.choose i with a|e|b
  · exact ((t.valid n _ le _ x (Or.inr ⟨_,a,lo,hx⟩)).1 mem).elim
  · exact e
  · exact ((t.valid n _ lo _ x (Or.inr ⟨_,b,le,mem⟩)).1 hx).elim

theorem root (n : ℕ) : t.level n (t.x n) = n := by
  unfold level
  split
  next p =>
    obtain ⟨i,lo,mem⟩ := p
    exact ((t.valid n _ lo _ _ (Or.inl (t.mem n))).1 mem).elim
  next => rfl

theorem head_level {x : (c.g (t.r n)).V} (hx : x ∈ t.X m (t.r n)) (le : m ≤ n)
    (p : Fits P m) :
    t.level n (eval c t.A (t.r n) P x) = P.headD (t.level n x) := by
  cases P with
  | nil => rfl
  | cons i P =>
    exact t.level_of_mem ((p.2 _ List.mem_cons_self).trans_le le)
      (lands (t.valid m) p hx).1

theorem val_level (p : Fits P n) : t.level n (t.v n P) = P.headD n :=
  (t.head_level (t.mem n) le_rfl p).trans (congrArg P.headD (t.root n))

theorem before (p : Fits (i::P) n) : i < t.level n (t.v n P) := by
  rw [t.val_level p.tail]
  cases P with
  | nil => exact p.2 _ List.mem_cons_self
  | cons j P => exact (List.pairwise_cons.mp p.1).1 j List.mem_cons_self

def graph (n : ℕ) : SimpleGraph (c.g (t.r n)).V where
  Adj x y := (t.level n y < t.level n x ∧ c.R (t.r n) x y) ∨
    (t.level n x < t.level n y ∧ c.R (t.r n) y x)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => (h.elim id id).1.false⟩

theorem sub (n) : t.graph n ≤ (c.g (t.r n)).G := by
  intro x y adj
  rcases adj with ⟨_,h⟩|⟨_,h⟩
  · exact c.sub _ _ _ h
  · exact (c.sub _ _ _ h).symm

theorem clique (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) (n) :
    (t.graph n).CliqueFree (k+1) := by
  intro s hs
  apply (clique_iff _ _).mp (cl (t.r n)) s
  exact ⟨fun _ ha _ hb ne => t.sub n (hs.isClique ha hb ne),hs.card_eq⟩

theorem down (a : Fits (i::P) n) (b : Fits (i::Q) n) :
    (t.graph n).Adj (t.v n Q) (t.v n (i::P)) ↔ c.R (t.r n) (t.v n Q) (t.v n (i::P)) := by
  have lt : t.level n (t.v n (i::P)) < t.level n (t.v n Q) := by
    rw [t.val_level a,List.headD_cons]
    exact t.before b
  exact ⟨fun x => (x.resolve_right (fun r => lt.asymm r.1)).2,fun x => Or.inl ⟨lt,x⟩⟩

theorem cap (fit : Fits (i::Q) n)
    (S : Finset (c.g (t.r n)).V) (layer : ∀ x ∈ S, ∃ U, Fits (i::U) n ∧ t.v n (i::U) = x)
    (adj : ∀ x ∈ S, (t.graph n).Adj (t.v n Q) x) : S.card ≤ t.b i := by
  have small : {y | y ∈ t.A i (t.r n) ∧ c.R (t.r n) (t.v n Q) y}.ncard ≤ t.b i := by
    apply (t.valid n i (fit.2 i List.mem_cons_self) _ (t.v n Q) ?_).2.2
    cases Q with
    | nil => exact Or.inl (t.mem n)
    | cons j Q =>
      exact Or.inr ⟨j,(List.pairwise_cons.mp fit.1).1 j List.mem_cons_self,
        fit.tail.2 j List.mem_cons_self,(lands (t.valid n) fit.tail (t.mem n)).1⟩
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard ?_).trans small
  intro x hx
  obtain ⟨U,hu,rfl⟩ := layer x hx
  exact ⟨(lands (t.valid n) hu (t.mem n)).1,(t.down hu fit).mp (adj _ hx)⟩

theorem heads {u : ℕ} (p : Fits P m) (q : Fits Q m) (le : m ≤ u) :
    P.headD m < Q.headD m ↔ P.headD u < Q.headD u := by
  cases P <;> cases Q
  · simp
  · rename_i j _
    have lo := q.2 j List.mem_cons_self
    simp [not_lt_of_ge lo.le,not_lt_of_ge (lo.le.trans le)]
  · rename_i i _
    have lo := p.2 i List.mem_cons_self
    simp [lo,lo.trans_le le]
  · rfl

theorem read (s : t.Sorted) {x : (c.g (t.r n)).V} (hx : x ∈ t.X m (t.r n))
    (late : m ≤ t.level n x) (le : m ≤ n) (p : Fits P m) (q : Fits Q m) :
    (rank c (t.r m) (t.v m P) < rank c (t.r m) (t.v m Q) ↔
      rank c (t.r n) (eval c t.A (t.r n) P x) < rank c (t.r n) (eval c t.A (t.r n) Q x)) ∧
    ((t.graph m).Adj (t.v m P) (t.v m Q) ↔
      (t.graph n).Adj (eval c t.A (t.r n) P x) (eval c t.A (t.r n) Q x)) := by
  refine ⟨s m _ _ p q _ _ (t.mem m) _ _ hx,?_⟩
  simp only [graph,t.val_level p,t.val_level q,t.head_level hx le p,t.head_level hx le q]
  exact or_congr (and_congr (heads q p late) (t.stable m _ _ p q _ _ (t.mem m) _ _ hx))
    (and_congr (heads p q late) (t.stable m _ _ q p _ _ (t.mem m) _ _ hx))

theorem agree (s : t.Sorted) (p : Fits P m) (q : Fits Q m) (le : m ≤ n) :
    (rank c (t.r m) (t.v m P) < rank c (t.r m) (t.v m Q) ↔
      rank c (t.r n) (t.v n P) < rank c (t.r n) (t.v n Q)) ∧
    ((t.graph m).Adj (t.v m P) (t.v m Q) ↔ (t.graph n).Adj (t.v n P) (t.v n Q)) :=
  t.read s (t.nesting le _ (t.mem n)) (by rwa [t.root]) le p q

theorem shift (s : t.Sorted) (p : Fits P m) (q : Fits Q m) (lt : m < n) :
    (rank c (t.r n) (t.v n P) < rank c (t.r n) (t.v n Q) ↔
      rank c (t.r n) (t.v n (P ++ [m])) < rank c (t.r n) (t.v n (Q ++ [m]))) ∧
    ((t.graph n).Adj (t.v n P) (t.v n Q) ↔
      (t.graph n).Adj (t.v n (P ++ [m])) (t.v n (Q ++ [m]))) := by
  have a := t.agree s p q lt.le
  have fit : Fits [m] n := ⟨List.pairwise_singleton _ _,by simpa⟩
  have mem := (lands (t.valid n) fit (t.mem n)).1
  have b := t.read s (t.inside m _ mem) (t.level_of_mem lt mem).ge lt.le p q
  unfold v
  rw [eval_append,eval_append]
  exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩

theorem pathDown (a : Fits (j::P) n) (b : Fits (i::Q) n) (ij : i < j) :
    (t.graph n).Adj (t.v n (j::P)) (t.v n (i::Q)) ↔
    c.R (t.r n) (t.v n (j::P)) (t.v n (i::Q)) :=
  t.down b ⟨o18Prepend ij a.1,fun k hk => by
    rcases List.mem_cons.mp hk with rfl|tail
    · exact b.2 k List.mem_cons_self
    · exact a.2 k tail⟩

/-- Reading (21) in the auxiliary graphs. Only finitely many words
are needed to orient the edges of the path, and each intermediate
word is then tested separately. -/
theorem forceGraph (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (inc : ∀ l, l < h → i l < i (l+1))
    (p : ∀ l, O18Inc (i l :: P l)) (w : ∀ l j, O18Inc (j :: W l j))
    (edge : ∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      ((t.graph n).Adj (t.v n (i m :: P m)) (t.v n (i l :: P l)) ↔ m = l+1)) :
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, (t.graph n).Adj (t.v n (j :: W l j)) (t.v n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        t.v n (j :: i (l+1) :: P (l+1)) = t.v n ((j :: W l j) ++ [e]) →
        t.v n (j :: W l j) = t.v n ((j :: W l j) ++ [e]) := by
  have lt (l m : ℕ) (lm : l < m) : m ≤ h → i l < i m := by
    induction m, lm using Nat.le_induction with
    | base => exact inc l
    | succ m _ ih => exact fun mh => (ih (by omega)).trans (inc _ mh)
  obtain ⟨N,path⟩ := edge
  let u := fun l => size (i l :: P l)
  let L := (Finset.range (h+1)).sup u
  have fit (l) (hl : l ≤ h) (n) (hn : L ≤ n) : Fits (i l :: P l) n :=
    fits (p _) ((Finset.le_sup (f := u) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans hn)
  obtain ⟨l,hl,result⟩ := finalForce t i P W inc p w ⟨L+N,fun n hn l m lm mh =>
    (t.pathDown (fit m mh n (by omega)) (fit l (by omega) n (by omega))
      (lt _ _ lm mh)).symm.trans (path n (by omega) l m lm mh)⟩
  refine ⟨l,hl,?_⟩
  rintro j ij ji ⟨r,edge⟩
  exact result j ij ji ⟨r+L+size (j :: W l j),fun n hn =>
    (t.pathDown (fits (w l j) (by omega)) (fit l hl.le n (by omega)) ij).mp
      (edge n (by omega))⟩

def table (s : t.Sorted) (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) : Table k h where
  g n := ⟨(c.g (t.r n)).V,(c.g (t.r n)).fin,t.graph n⟩
  val := t.v
  rank n := Batch.rank c (t.r n)
  mono n := rank_injective _ _
  clique := t.clique cl
  b := t.b
  cap := fun _ _ _ fit S => t.cap fit S
  sep := by
    intro n i j P Q p q eq
    have e := congrArg (t.level n) eq
    simpa only [t.val_level p,t.val_level q,List.headD_cons] using e
  arrow := fun n i P ip =>
    (t.down ip ip).mpr (lands (t.valid n) ip (t.mem n)).2
  pre := by
    intro n i P Q _ _ eq
    exact congrArg (pick c (t.A i) (t.r n)) eq
  agree := fun _ _ _ _ p q le => t.agree s p q le
  shift := fun _ _ _ _ p q lt => t.shift s p q lt
  force := t.forceGraph

theorem realize (s : t.Sorted) (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) (n : ℕ) :
    let a := alphabet (t.table s cl)
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < n) → (∀ i ∈ Q, i < n) →
      (t.v n P = t.v n Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < n) → (∀ j ∈ Q, j < n) →
      (c.R (t.r n) (t.v n Q) (t.v n (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U))) := by
  let D := t.table s cl
  refine ⟨fun P Q ip iq lp lq => (eq_at D (P := P) (Q := Q) (n := n) ⟨ip,lp⟩ ⟨iq,lq⟩).symm,?_⟩
  intro i U Q iu iq lu lq
  have u : Fits (i::U) n := ⟨iu,lu⟩
  have q : Fits (i::Q) n := by
    refine ⟨iq,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact lu _ List.mem_cons_self
    · exact lq _ hj
  exact ((adj_at D q.tail u).trans (t.down u q)).symm
end Tower

variable {W : Type} {T : SimpleGraph W}

/-- Each finite fragment of the limit alphabet occurs in one of the
original finite graphs. -/
theorem ordLimit (g : ℕ → Graph) (free : ∀ n, ¬ T ⊴ (g n).G)
    (clique : ∀ n, (g n).G.cliqueNum ≤ k) (t : Tower (ordinary g) h) (s : t.Sorted) :
    ∃ a : O18Alphabet k h, O18Realization T a :=
  ⟨alphabet (t.table s clique),fun n =>
    ⟨g (t.r n),t.v n,free _,t.realize s clique n⟩⟩

/-- In the ordered case the realization witnesses the original arrows,
even though the limit alphabet uses undirected edges. -/
theorem arrLimit (e : Bool) (f : ℕ → Frame T k) (t : Tower (arrow e f) h) (s : t.Sorted) :
    ∃ a : O18Alphabet (k+1) h, A18Realization T a := by
  have cl : ∀ n, ((arrow e f).g n).G.cliqueNum ≤ k+1 := fun n => (f n).hClique
  exact ⟨alphabet (t.table s cl),fun n =>
    ⟨f (t.r n),e,t.v n,t.realize s cl n⟩⟩
end
end GS.Batch

/-! ### Upstream module `GSProof/Play.lean` -/

/-! The finite tests at each stage of Appendix A. -/
namespace GS.Batch
open _root_.SimpleGraph Limit
variable {c : Ctx} {m n h : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}

theorem code {V : Type} [Finite V] (S : Set V) (b : ℕ) :
    ∃ f : V → Fin (b+1), S.ncard ≤ b → Set.InjOn f S := by
  classical
  by_cases sz : S.ncard ≤ b
  · let := Fintype.ofFinite S
    have card : Fintype.card S ≤ Fintype.card (Fin (b+1)) := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Fintype.card_fin]
      omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le card
    refine ⟨fun x => if hx : x ∈ S then g ⟨x,hx⟩ else 0,?_⟩
    intro _ x hx y hy e
    simp only [dite_eq_left hx,dite_eq_left hy] at e
    exact congrArg Subtype.val (g.injective e)
  · exact ⟨fun _ => 0,fun h => (sz h).elim⟩

abbrev Colors (m : ℕ) (b : ℕ → ℕ) :=
  Word m → Word m → Prop × Prop × ((i : Fin m) → Fin (b i+1))

theorem thin (valid : Valid c m A b Y) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ Unique c m A Z ∧ Stable c m A Z ∧ Ordered c m A Z := by
  classical
  let := Fintype.ofFinite (Colors m b)
  choose γ inj using fun (i : Fin m) (n : ℕ) (x : (c.g n).V) =>
    code {y | y ∈ A i n ∧ c.R n x y} (b i)
  let color (n : ℕ) (x : (c.g n).V) : Colors m b := fun P Q =>
    let u := eval c A n P.val x
    let v := eval c A n Q.val x
    (c.R n u v,rank c n u < rank c n v,fun i => γ i n u v)
  obtain ⟨α,large⟩ := o18Thin (g := c.g) rich color
  let Z := fun n => {x | x ∈ Y n ∧ color n x = α}
  have eq (n) (x) (hx : x ∈ Z n) (r) (y) (hy : y ∈ Z r) (P Q : Word m) :
      color n x P Q = color r y P Q := by rw [hx.2,hy.2]
  refine ⟨Z,fun _ _ hx => hx.1,large,?_,?_,?_⟩
  · intro i j P Q ij ip jq n x hx y hy rx ry e
    let I : Fin m := ⟨i,ip.2 i List.mem_cons_self⟩
    have cap := (valid i I.isLt n _ (Or.inr
      ⟨j,ij,jq.2 _ List.mem_cons_self,(lands valid jq hx.1).1⟩)).2.2
    have hue := congrFun (congrArg (fun x => x.2.2) (eq n x hx n y hy
      ⟨j::Q,jq⟩ ⟨i::P,ip⟩)) I
    dsimp only [color] at hue
    rw [← e] at hue ry
    exact inj I n _ cap ⟨(lands valid ip hx.1).1,rx⟩ ⟨(lands valid ip hy.1).1,ry⟩ hue
  · intro P Q hp hq n x hx r y hy
    exact iff_of_eq (congrArg Prod.fst (eq n x hx r y hy ⟨P,hp⟩ ⟨Q,hq⟩))
  · intro P Q hp hq n x hx r y hy
    exact iff_of_eq (congrArg (fun x => x.2.1) (eq n x hx r y hy ⟨P,hp⟩ ⟨Q,hq⟩))

def Good (c : Ctx) (h m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  Stable c m A Y ∧ Ordered c m A Y ∧ Force c h m A Y

theorem stage (hp : Partition c h) (m : ℕ) (A : ℕ → Rows c) (b : ℕ → ℕ)
    (Y : Rows c) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ (Valid c m A b Z → Good c h m A Z) := by
  by_cases yes : Valid c m A b Y
  · obtain ⟨U,su,ru,uniq,st,ord⟩ := thin yes rich
    have vu : Valid c m A b U :=
      fun i hi n x hx => yes i hi n x (hx.imp_left (fun h => su n h))
    obtain ⟨Z,sz,rz,force⟩ := hp m A b U vu ru uniq st
    exact ⟨Z,sz.trans su,rz,fun _ =>
      ⟨fun _ _ a b n x hx r y hy => st _ _ a b n x (sz n hx) r y (sz r hy),
        fun _ _ a b n x hx r y hy => ord _ _ a b n x (sz n hx) r y (sz r hy),force⟩⟩
  · exact ⟨Y,le_rfl,rich,fun h => (yes h).elim⟩

theorem eval_congr {B : ℕ → Rows c} (eq : ∀ i, i < m → A i = B i)
    {P : List ℕ} (hp : Fits P m) (n) (x : (c.g n).V) :
    eval c A n P x = eval c B n P x := by
  induction P with
  | nil => rfl
  | cons i P ih => rw [eval,eval,eq i (hp.2 i List.mem_cons_self),ih hp.tail]

theorem Good.replace {B : ℕ → Rows c} (g : Good c h m A Y)
    (eq : ∀ i, i < m → B i = A i) : Good c h m B Y := by
  refine ⟨?_,?_,?_⟩
  · intro P Q hp hq n x hx r y hy
    simp only [eval_congr eq hp,eval_congr eq hq]
    exact g.1 _ _ hp hq _ _ hx _ _ hy
  · intro P Q hp hq n x hx r y hy
    simp only [eval_congr eq hp,eval_congr eq hq]
    exact g.2.1 _ _ hp hq _ _ hx _ _ hy
  · intro i P inc fit path
    obtain ⟨l,hl,force⟩ := g.2.2 i P inc fit (by
      intro n x hx j r jr rh
      simpa only [eval_congr eq (fit r rh),eval_congr eq (fit j (jr.le.trans rh))] using
        path n x hx j r jr rh)
    refine ⟨l,hl,?_⟩
    intro j lo hi W hw n x hx y hy
    have pj : Fits (j :: i (l+1) :: P (l+1)) m :=
      ⟨o18Prepend hi (fit (l+1) hl).1,fun t ht => (List.mem_cons.mp ht).elim
        (fun e => e ▸ hw.2 _ List.mem_cons_self) ((fit (l+1) hl).2 _)⟩
    simp only [eval_congr eq hw,eval_congr eq (fit l hl.le),eval_congr eq pj]
    exact force j lo hi W hw n x hx y hy

abbrev History (c : Ctx) := List (Rows c × ℕ)

def Rule (c : Ctx) (h : ℕ) (L : History c) (Y : Rows c) : Prop :=
  ∀ A b, (∀ i, i < L.length → L.reverse[i]? = some (A i,b i)) →
    Valid c L.length A b Y → Good c h L.length A Y

theorem ruleThin (hp : Partition c h) (L : History c) (Y : Rows c) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ Rule c h L Z := by
  let data := fun i : ℕ => L.reverse[i]?.getD (Y,0)
  let A := fun i => (data i).1
  let b := fun i => (data i).2
  obtain ⟨Z,sz,rz,g⟩ := stage hp L.length A b Y rich
  refine ⟨Z,sz,rz,?_⟩
  intro B d record valid
  have e1 (i) (hi : i < L.length) : B i = A i := by simp [A,data,record i hi]
  have e2 (i) (hi : i < L.length) : d i = b i := by simp [b,data,record i hi]
  have v : Valid c L.length A b Z := by
    intro i hi n x hx
    rw [← e1 i hi,← e2 i hi]
    apply valid i hi n x
    rcases hx with z|⟨j,ij,hj,a⟩
    · exact Or.inl z
    · exact Or.inr ⟨j,ij,hj,by rw [e1 j hj]; exact a⟩
  exact (g v).replace e1

def Play (c : Ctx) (h : ℕ) :=
  ∃ (X A : ℕ → Rows c) (b : ℕ → ℕ) (L : ℕ → History c),
    (∀ i, Rich c (X i)) ∧ Antitone X ∧ (∀ i, A i ≤ X i) ∧
    (∀ i n, ∀ x ∈ X (i+1) n, x ∉ A i n ∧ 1 ≤ {y | y ∈ A i n ∧ c.R n x y}.ncard ∧
      {y | y ∈ A i n ∧ c.R n x y}.ncard ≤ b i) ∧
    L 0 = [] ∧ ∀ i, L (i+1) = (A i,b i) :: L i ∧ Rule c h (L (i+1)) (X (i+1))

theorem play (p : Play c h) : ∃ t : Tower c h, t.Sorted := by
  obtain ⟨X,A,b,L,rich,nest,sub,layer,start,step⟩ := p
  have valid (m) : Valid c m A b (X m) := by
    intro i hi n x hx
    apply layer
    rcases hx with hx|⟨j,ij,_,hx⟩
    · exact nest hi n hx
    · exact nest ij n (sub j n hx)
  have recd (m) : (L m).length = m ∧ ∀ i, i < m → (L m).reverse[i]? = some (A i,b i) := by
    induction m with
    | zero => simp [start]
    | succ m ih =>
      rw [(step m).1,List.length_cons,ih.1,List.reverse_cons]
      refine ⟨rfl,?_⟩
      intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|lt
      · subst i
        rw [List.getElem?_append_right (by simp [ih.1])]
        simp [ih.1]
      · rw [List.getElem?_append_left (by simp [ih.1,lt])]
        exact ih.2 i lt
  have good (m) : Good c h m A (X m) := by
    cases m with
    | zero =>
      have empty (P : List ℕ) (hp : Fits P 0) : P = [] := by
        cases P with
        | nil => rfl
        | cons i P => exact (Nat.not_lt_zero _ (hp.2 i List.mem_cons_self)).elim
      refine ⟨?_,?_,?_⟩
      · intro P Q hp hq n x _ r y _
        rw [empty P hp,empty Q hq]
        exact iff_of_false (fun e => (c.sub _ _ _ e).ne rfl) (fun e => (c.sub _ _ _ e).ne rfl)
      · intro P Q hp hq n x _ r y _
        rw [empty P hp,empty Q hq]
        simp
      · intro i P _ fit
        exact (List.cons_ne_nil _ _ (empty _ (fit 0 (Nat.zero_le h)))).elim
    | succ m =>
      have hh := (step m).2 A b
      rw [(recd (m+1)).1] at hh
      exact hh (recd _).2 (valid _)
  have one (m : ℕ) : ∃ n, (X m n).Nonempty := by
    obtain ⟨n,hn⟩ := rich m 0
    exact ⟨n,Set.nonempty_iff_ne_empty.mpr fun eq => by simp [eq,chi_zero] at hn⟩
  choose r x hx using one
  exact ⟨⟨X,A,b,nest,sub,valid,fun m => (good m).1,fun m => (good m).2.2,r,x,hx⟩,
    fun m => (good m).2.1⟩

theorem ordPlay (g : ℕ → Graph) (p : O18Play g) (hp : Partition (ordinary g) h) :
    ∃ t : Tower (ordinary g) h, t.Sorted := by
  obtain ⟨t,L,s,step⟩ := p _ (ruleThin hp)
  exact play ⟨t.X,t.A,t.b,L,t.rich,t.nesting,t.inside,t.layer,s,step⟩

theorem arrPlay {W : Type} {T : SimpleGraph W} {k : ℕ} (e : Bool) (f : ℕ → Frame T k)
    (X : A18Rows f) (p : A18Play (f := f) e X) (hp : Partition (arrow e f) h) :
    ∃ t : Tower (arrow e f) h, t.Sorted := by
  obtain ⟨t,L,s,step⟩ := p _ (ruleThin hp)
  exact play ⟨t.Y,t.A,t.b,L,t.rich,t.nesting,t.inside,t.layer,s,step⟩

end GS.Batch

/-! ### Upstream module `GSProof/Forest.lean` -/

/-!
Appendix A, the forest obstruction used in the proof of (21). The
directed forest relation R runs from parent to child. D is adjacency
in the ordinary case and the prescribed arrow from child to parent
in the ordered one. The latter uses the original ambient graph for
all induced-subgraph tests.
-/

namespace GS
open _root_.SimpleGraph Thinning

structure Forest {V : Type} (R D : V → V → Prop)
    (S : ℕ → Set V) (b h : ℕ) : Prop where
  apart : ∀ i j, i < j → j ≤ h → Disjoint (S i) (S j)
  next : ∀ i, i < h → ∀ x ∈ S i, ∀ y, R x y → y ∈ S (i+1)
  parent : ∀ x y z, R x z → R y z → x = y
  step : ∀ x y, R x y → D y x
  cap : ∀ i j, i < j → j ≤ h → ∀ y ∈ S j, {x | x ∈ S i ∧ D y x}.ncard ≤ b
  induced : ∀ p : ℕ → V, p 0 ∈ S 0 → (∀ i, i < h → R (p i) (p (i+1))) →
    ∀ i j, i < j → j ≤ h → D (p j) (p i) → i+1 = j

namespace Forest

variable {V : Type} {G : SimpleGraph V} {R D : V → V → Prop} {S : ℕ → Set V}
    {b h m n k : ℕ}

abbrev Child (x y : Addr n h) := ∃ i, y.val = i :: x.val

/-- A full tree with distinct images and all its edges in the forest. -/
structure Tree (R : V → V → Prop) (S : ℕ → Set V) (n h : ℕ) where
  p : Addr n h → V
  inj : Function.Injective p
  mem : ∀ x, p x ∈ S x.val.length
  step : ∀ x y, Child x y → R (p x) (p y)

/-- Unfold the mark recursion. Distinct children have a unique parent,
so paths with a common endpoint must agree all the way to the root. -/
theorem unfoldMarks [Finite V] (F : Forest R D S b h)
    {x : V} (hx : x ∈ S 0) (mark : O18Marked R m h x) :
    Nonempty (Tree R S m h) := by
  let A := fun i => {y | y ∈ S i ∧ O18Marked R m (h-i) y}
  have lifts : ∀ i < h, Profiles.Lift R m (A i) (A (i+1)) := by
    intro i hi y hy
    have hy' : O18Marked R m (h-i) y := hy.2
    rw [show h-i = (h-(i+1))+1 by omega,O18Marked] at hy'
    apply hy'.trans
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro z ⟨edge,hd⟩
    exact ⟨⟨F.next _ hi _ hy.1 _ edge,hd⟩,edge,fun u _ hu => F.parent _ _ _ hu edge⟩
  obtain ⟨c,hc⟩ := HeightProof.children A lifts
  let p := HeightProof.loc c x
  have mem (u : List (Fin m)) (hu : u.length ≤ h) : p u ∈ A u.length := by
    induction u with
    | nil => exact ⟨hx,mark⟩
    | cons i u ih =>
      have lt : u.length < h := hu
      exact ((hc _ lt _ (ih lt.le)).2 i).1
  have edge (i : Fin m) (u : List (Fin m)) (hu : u.length < h) : R (p u) (p (i::u)) :=
    ((hc _ hu _ (mem u hu.le)).2 i).2.1
  have same (u v : List (Fin m)) (hu : u.length ≤ h) (eq : u.length = v.length)
      (pe : p u = p v) : u = v := by
    induction u generalizing v with
    | nil => exact (List.length_eq_zero_iff.mp eq.symm).symm
    | cons i u ih =>
      cases v with
      | nil => simp at eq
      | cons j v =>
        simp only [List.length_cons,Nat.succ.injEq] at eq
        have lt : u.length < h := hu
        have r := edge i u lt
        rw [pe] at r
        obtain rfl := ih v lt.le eq (F.parent _ _ _ r (edge j v (eq ▸ lt)))
        exact congrArg (· :: u) ((hc _ lt _ (mem u lt.le)).1 pe)
  refine ⟨⟨fun x => p x.val,?_,fun x => (mem _ x.property).1,?_⟩⟩
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ (pe : p u = p v)
    apply Subtype.ext
    apply same u v hu _ pe
    have hv' : p u ∈ S v.length := pe.symm ▸ (mem v hv).1
    rcases lt_trichotomy u.length v.length with l|e|g
    · exact False.elim (Set.disjoint_left.mp (F.apart _ _ l hv) (mem u hu).1 hv')
    · exact e
    · exact False.elim (Set.disjoint_left.mp (F.apart _ _ g hu) hv' (mem u hu).1)
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ ⟨i,e⟩
    change v = i :: u at e
    subst v
    exact edge i u hv

def Tree.thin (t : Tree R S m h) (q : Full n h ↪g Full m h)
    (level : ∀ x, (q x).val.length = x.val.length) : Tree R S n h where
  p := t.p ∘ q
  inj := t.inj.comp q.injective
  mem x := (level x) ▸ t.mem (q x)
  step x y ch := by
    have adj : (Full m h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inr ch)
    apply t.step
    refine adj.resolve_left ?_
    rintro ⟨i,eq⟩
    obtain ⟨j,hj⟩ := ch
    have dep := congrArg List.length eq
    rw [List.length_cons,level,level,hj,List.length_cons] at dep
    omega

/-- A comparable pair belongs to a path of length h. -/
theorem comparable (F : Forest R D S b h) (t : Tree R S n h)
    (pos : 0 < n) {x y : Addr n h} {B : List (Fin n)}
    (pref : y.val.reverse = x.val.reverse ++ B) (lt : x.val.length < y.val.length)
    (adj : D (t.p y) (t.p x)) : Child x y := by
  let L := y.val.reverse ++ List.replicate h (⟨0,pos⟩ : Fin n)
  have size : h ≤ L.length := by simp [L]
  let a : ℕ → Addr n h := fun i => address h (L.take i)
  have word (i : ℕ) (hi : i ≤ h) : (a i).val = (L.take i).reverse := by
    change (address h (L.take i)).val = _
    rw [address,dite_eq_left (List.length_take_le _ _ |>.trans hi)]
  have inc (i) (hi : i < h) : Child (a i) (a (i+1)) := by
    have hi' : i < L.length := hi.trans_le size
    refine ⟨L[i],?_⟩
    rw [word _ hi,word _ hi.le,List.take_add_one,List.getElem?_eq_getElem hi']
    simp
  have root : t.p (a 0) ∈ S 0 := by
    have r := t.mem (a 0)
    rwa [word _ (Nat.zero_le _),List.take_zero,List.reverse_nil,List.length_nil] at r
  have px : a x.val.length = x := by
    apply Subtype.ext
    rw [word _ x.property]
    unfold L
    rw [pref,List.append_assoc,← List.length_reverse (as := x.val),
      List.take_left,List.reverse_reverse]
  have py : a y.val.length = y := by
    apply Subtype.ext
    rw [word _ y.property]
    unfold L
    rw [← List.length_reverse (as := y.val),List.take_left,List.reverse_reverse]
  have len := F.induced (fun i => t.p (a i)) root (fun i hi => t.step _ _ (inc i hi))
    _ _ lt y.property (by simpa only [px,py] using adj)
  have e := inc x.val.length (lt.trans_le y.property)
  rwa [px,len,py] at e

/-- Constancy of the directed relation in both pair orientations. -/
abbrev Stable (t : Tree R S n h) (D : V → V → Prop) : Prop :=
  ∀ {x y u v : Addr n h} {s a b w A B : List (Fin n)},
    Pattern s a b x y → Pattern w A B u v →
    s.length = w.length → a.length = A.length → b.length = B.length →
    (D (t.p x) (t.p y) ↔ D (t.p u) (t.p v)) ∧
    (D (t.p y) (t.p x) ↔ D (t.p v) (t.p u))

open Canonical

/-- Hold the deeper vertex in an extreme branch while varying
the shallower vertex through the remaining branches. -/
theorem forbidFork [Finite V] (F : Forest R D S b h) (t : Tree R S n h)
    (big : b+1 < n) (stable : Stable t D)
    {x y : Addr n h} {s L M : List (Fin n)} {i j : Fin n}
    (hx : x.val.reverse = s ++ i::L) (hy : y.val.reverse = s ++ j::M)
    (ij : i ≠ j) (lt : x.val.length < y.val.length) (ed : D (t.p y) (t.p x)) : False := by
  let X := fun u => t.p (ray h s u (L.length+1))
  let Y := fun v => t.p (ray h s v (M.length+1))
  have lx : x.val.length = s.length + (L.length+1) := by
    rw [← List.length_reverse,hx,List.length_append,List.length_cons]
  have ly : y.val.length = s.length + (M.length+1) := by
    rw [← List.length_reverse,hy,List.length_append,List.length_cons]
  have hm : s.length + (L.length+1) ≤ h := lx ▸ x.property
  have hn : s.length + (M.length+1) ≤ h := ly ▸ y.property
  have ex : ∃ v, ∀ u, u ≠ v → D (Y v) (X u) := by
    rcases lt_or_gt_of_ne ij with l|g
    · let v : Fin n := ⟨n-1,by omega⟩
      have last : v.val = n-1 := rfl
      have hxy : Pattern s (i::L) (j::M) x y :=
        ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,l⟩)⟩
      refine ⟨v,fun u uv => ?_⟩
      exact (stable hxy (pat (show u < v by omega) hm hn) rfl (by simp) (by simp)).2.mp ed
    · let v : Fin n := ⟨0,by omega⟩
      have first : v.val = 0 := rfl
      have hxy : Pattern s (j::M) (i::L) y x :=
        ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,g⟩)⟩
      refine ⟨v,fun u uv => ?_⟩
      exact (stable hxy (pat (show v < u by omega) hn hm) rfl (by simp) (by simp)).1.mp ed
  obtain ⟨v,hv⟩ := ex
  have inY : Y v ∈ S y.val.length := by
    simpa only [level v hn,ly,Y] using t.mem (ray h s v (M.length+1))
  have inX (u) : X u ∈ S x.val.length := by
    simpa only [level u hm,lx,X] using t.mem (ray h s u (L.length+1))
  let A := Finset.univ.erase v
  have sub : X '' (A : Set (Fin n)) ⊆ {z | z ∈ S x.val.length ∧ D (Y v) z} := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨inX _,hv _ (Finset.mem_erase.mp hu).1⟩
  have cap := (Set.ncard_le_ncard sub).trans (F.cap _ _ lt y.property _ inY)
  have inj : Function.Injective X := t.inj.comp (separate hm)
  rw [Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset,
    show A.card = n-1 by simp [A]] at cap
  omega

/-- In the ordinary setting, an edge within one level would force
one vertex from each branch at the split to form a clique. -/
theorem levelFree (t : Tree R S n h) (stable : Stable t G.Adj)
    (clique : G.CliqueFree n) {x y : Addr n h}
    (same : x.val.length = y.val.length) (ed : G.Adj (t.p x) (t.p y)) : False := by
  obtain ⟨s,L,M,hx,hy,hs⟩ := Canonical.split x.val.reverse y.val.reverse
  have len : L.length = M.length := by
    have dep : x.val.reverse.length = y.val.reverse.length := by simpa using same
    rw [hx,hy,List.length_append,List.length_append] at dep
    omega
  have neq : x.val.reverse ≠ y.val.reverse :=
    fun e => ed.ne (congrArg t.p (Subtype.ext (List.reverse_inj.mp e)))
  rcases hs with rfl|rfl|⟨i,j,A,B,rfl,rfl,ne⟩
  · exact neq (by rw [hx,hy,List.length_eq_zero_iff.mp len.symm])
  · exact neq (by rw [hx,hy,List.length_eq_zero_iff.mp len])
  have hm : s.length + (A.length+1) ≤ h := by
    simpa [hx] using (show x.val.reverse.length ≤ h by simpa using x.property)
  let X := fun i => t.p (ray h s i (A.length+1))
  have inj : Function.Injective X := t.inj.comp (separate hm)
  have pair (u v : Fin n) (uv : u < v) : G.Adj (X u) (X v) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have pq : Pattern s (i::A) (j::B) x y :=
        ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,lt⟩)⟩
      exact (stable pq (pat uv hm hm) rfl (by simp) (by simpa using len.symm)).1.mp ed
    · have pq : Pattern s (j::B) (i::A) y x :=
        ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,gt⟩)⟩
      exact (stable pq (pat uv hm hm) rfl (by simpa using len.symm) (by simp)).1.mp ed.symm
  classical
  apply clique (Finset.univ.image X)
  refine ⟨?_,by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]⟩
  intro u hu v hv ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  rcases lt_or_gt_of_ne (show i ≠ j from fun eq => ne (congrArg X eq)) with lt|gt
  · exact pair i j lt
  · exact (pair j i gt).symm

/-- Once all edges run from deeper vertices to shallower ones in D,
a homogeneous full subtree is induced. -/
theorem inducedTree [Finite V] (F : Forest R D S b h) (t : Tree R S n h)
    (big : b+1 < n) (stable : Stable t D) (under : ∀ x y, D x y → G.Adj x y)
    (orient : ∀ x y, G.Adj (t.p x) (t.p y) →
      (x.val.length < y.val.length ∧ D (t.p y) (t.p x)) ∨
      (y.val.length < x.val.length ∧ D (t.p x) (t.p y))) : Full n h ⊴ G := by
  have directed (x y : Addr n h) (lt : x.val.length < y.val.length)
      (ed : D (t.p y) (t.p x)) : Child x y := by
    obtain ⟨s,L,M,hx,hy,hs⟩ := Canonical.split x.val.reverse y.val.reverse
    rcases hs with rfl|rfl|⟨i,j,A,B,rfl,rfl,ne⟩
    · rw [List.append_nil] at hx
      exact comparable F t (by omega) (hy.trans (by rw [hx])) lt ed
    · have dep : x.val.reverse.length < y.val.reverse.length := by simpa using lt
      rw [hx,hy,List.length_append,List.append_nil] at dep
      omega
    · exact False.elim (forbidFork F t big stable hx hy ne lt ed)
  refine ⟨⟨⟨t.p,t.inj⟩,?_⟩⟩
  intro x y
  constructor
  · intro adj
    rcases orient x y adj with ⟨lt,e⟩|⟨lt,e⟩
    · exact Or.inr (directed _ _ lt e)
    · exact Or.inl (directed _ _ lt e)
  · rintro (ch|ch)
    · exact under _ _ (F.step _ _ (t.step _ _ ch))
    · exact (under _ _ (F.step _ _ (t.step _ _ ch))).symm

end Forest

open Forest
variable {W : Type} {T : SimpleGraph W} {d h : ℕ}

/-- Uniform forest obstruction in the ordinary setting. -/
theorem o18Forest (sub : T ⊴ Full d h) (k b : ℕ) :
    ∃ M, ∀ {V : Type} [Finite V] (G : SimpleGraph V) (R : V → V → Prop) (S : ℕ → Set V),
      G.CliqueFree (k+1) → ¬ T ⊴ G → Forest R G.Adj S b h →
      ∀ x ∈ S 0, ¬ O18Marked R M h x := by
  let n := d + k + b + 2
  obtain ⟨m,hm⟩ := Thinning.pairs Prop n h
  refine ⟨m,?_⟩
  intro V _ G R S clique free F x hx mark
  obtain ⟨u⟩ := unfoldMarks F hx mark
  obtain ⟨q,level,_,hom⟩ := hm m le_rfl (fun x y => G.Adj (u.p x) (u.p y))
  let t := u.thin q level
  have stable : Stable t G.Adj := by
    intro x y v w a b c d e f P Q eq1 eq2 eq3
    have z := Prod.mk.inj (hom P Q eq1 eq2 eq3)
    exact ⟨Iff.of_eq z.1,Iff.of_eq z.2⟩
  apply free
  apply (sub.trans (HeightProof.extend (show d ≤ n by unfold n; omega))).trans
  refine inducedTree F t (by unfold n; omega) stable (fun _ _ e => e) ?_
  intro x y ed
  rcases lt_trichotomy x.val.length y.val.length with lt|eq|gt
  · exact Or.inl ⟨lt,ed.symm⟩
  · have large : k+1 ≤ n := by unfold n; omega
    exact (levelFree t stable (CliqueFree.mono large clique) eq ed).elim
  · exact Or.inr ⟨gt,ed⟩

/-- Uniform forest obstruction in either direction of the ordered
setting. No thinning of the underlying arrow relation is required. -/
theorem a18Forest (sub : T ⊴ Full d h) (a b : ℕ) :
    ∃ M, ∀ (f : Frame T a) (e : Bool) (R : f.g.V → f.g.V → Prop) (S : ℕ → Set f.g.V),
      Forest R (f.dir e) S b h → ∀ x ∈ S 0, ¬ O18Marked R M h x := by
  let n := d + a + b + 3
  obtain ⟨m,hm⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) n h
  refine ⟨m,?_⟩
  intro f e R S F x hx mark
  obtain ⟨u⟩ := unfoldMarks F hx mark
  obtain ⟨q,level,_,hom⟩ := hm m le_rfl (fun x y => tag f (u.p x) (u.p y))
  let t := u.thin q level
  have reg : TreeHomogeneous f t.p := hom
  have stable : Stable t (f.dir e) := by
    intro x y v w a b c d i j P Q eq1 eq2 eq3
    have z := Prod.mk.inj (reg P Q eq1 eq2 eq3)
    have l := (Canonical.tests z.1).2.2.2.2
    have r := (Canonical.tests z.2).2.2.2.2
    cases e
    · exact ⟨r,l⟩
    · exact ⟨l,r⟩
  have st (x y : Addr n h) (ch : Child x y) : f.dir (!e) (t.p x) (t.p y) :=
    (f.dir_symm _ _ _).mpr (F.step _ _ (t.step x y ch))
  obtain ⟨_,cl⟩ := classify f (!e) t.p (by unfold n; omega) (by unfold n; omega) st
    (fun _ _ _ eq => t.inj eq) reg
  apply f.free
  apply (sub.trans (HeightProof.extend (show d ≤ n by unfold n; omega))).trans
  refine inducedTree F t (by unfold n; omega) stable
    (fun x y r => f.arrowSub ((f.adj_iff_dir e x y).mpr (Or.inl r))) ?_
  intro x y ed
  rcases cl x y ed with ⟨dep,dir⟩|⟨dep,dir⟩
  · exact Or.inl ⟨by omega,(f.dir_symm _ _ _).mp dir⟩
  · exact Or.inr ⟨by omega,(f.dir_symm _ _ _).mp dir⟩

end GS

/-! ### Upstream module `GSProof/Reject.lean` -/

namespace GS.Batch
open _root_.SimpleGraph

/-- The uniform forest obstruction required to obtain (21). -/
def Reject (c : Ctx) (h : ℕ) :=
  ∀ b, ∃ M, ∀ n (R : (c.g n).V → (c.g n).V → Prop) (S : ℕ → Set (c.g n).V),
    Forest R (c.R n) S b h → ∀ x ∈ S 0, ¬ O18Marked R M h x

variable {W : Type} {T : SimpleGraph W} {k d h : ℕ}

theorem o18Reject (sub : T ⊴ Full d h) (g : ℕ → Graph)
    (free : ∀ n, ¬ T ⊴ (g n).G) (clique : ∀ n, (g n).G.cliqueNum ≤ k) :
    Reject (ordinary g) h := by
  intro b
  obtain ⟨m,hm⟩ := o18Forest sub k b
  exact ⟨m,fun n R S => hm (g n).G R S ((clique_iff _ _).mp (clique n)) (free n)⟩

theorem a18Reject (sub : T ⊴ Full d h) (e : Bool) (f : ℕ → Frame T k) :
    Reject (arrow e f) h := by
  intro b
  obtain ⟨m,hm⟩ := a18Forest sub k b
  exact ⟨m,fun n R S => hm (f n) e R S⟩

end GS.Batch

/-! ### Upstream module `GSProof/Tricolor.lean` -/

namespace GS

/-- Every partial map on a finite set may be extended by the identity.
This separates all arguments from their distinct images. -/
theorem tricolor {V : Type} [Finite V] (f : V → V) :
    ∃ c : V → Fin 3, ∀ x, x ≠ f x → c x ≠ c (f x) := by
  classical
  let := Fintype.ofFinite V
  suffices ∀ S : Finset V, ∃ c : V → Fin 3,
      ∀ x ∈ S, f x ∈ S → x ≠ f x → c x ≠ c (f x) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hn : S.Nonempty
  case neg => exact ⟨fun _ => 0,by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩
  have small : ∃ x ∈ S, (S.filter (fun y => f y = x)).card ≤ 1 := by
    by_contra! big
    have sub : S ⊆ S.image f := by
      intro x hx
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (big _ hx))
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mp hy⟩
    have inj := Finset.card_image_iff.mp (le_antisymm Finset.card_image_le (Finset.card_le_card sub))
    obtain ⟨x,hx⟩ := hn
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (big x hx)
    obtain ⟨hu,eu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,ev⟩ := Finset.mem_filter.mp hv
    exact ne (inj hu hv (eu.trans ev.symm))
  obtain ⟨x,hx,h⟩ := small
  obtain ⟨c,hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
  let bad := insert (c (f x)) ((S.filter (fun y => f y = x)).image c)
  have bd : bad.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans h))
  obtain ⟨b,hb⟩ : ∃ b, b ∉ bad := by
    by_contra! all
    have := Finset.card_le_card (show Finset.univ ⊆ bad from fun i _ => all i)
    simp at this
    omega
  refine ⟨fun i => if i = x then b else c i,?_⟩
  intro i hi hfi ne
  dsimp only
  split <;> split
  · exact (ne (by subst_vars; simp_all)).elim
  · subst i
    exact fun eq => hb (Finset.mem_insert.mpr (Or.inl eq))
  · rename_i hix he
    exact fun eq => hb (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩,eq⟩)))
  · exact hc i (Finset.mem_erase.mpr ⟨‹_›,hi⟩) (Finset.mem_erase.mpr ⟨‹_›,hfi⟩) ne
end GS

/-! ### Upstream module `GSProof/Forced.lean` -/

/-! Finite superposition of path evaluations, a fixed decoding step,
and the last partition giving property (21) in Appendix A. -/
namespace GS.Batch
open _root_.SimpleGraph Limit

variable {c : Ctx} {m h : ℕ} {A : ℕ → Rows c} {b : ℕ → ℕ} {X Y Z : Rows c}

/-- A qualifying tuple of words, with the unused tail reset so that
the family of all tuples is finite. -/
structure Chain (c : Ctx) (m h : ℕ) (A : ℕ → Rows c) (Y : Rows c) where
  i : ℕ → ℕ
  P : ℕ → List ℕ
  out : ∀ l, h < l → i l = 0 ∧ P l = []
  mono : ∀ l, l < h → i l < i (l+1)
  fit : ∀ l, l ≤ h → Fits (i l :: P l) m
  path : ∀ n, ∀ x ∈ Y n, ∀ l r, l < r → r ≤ h →
    (c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1)

namespace Chain
variable (p : Chain c m h A Y)

instance finite : Finite (Chain c m h A Y) := by
  let q := fun (p : Chain c m h A Y) (l : Fin (h+1)) =>
    (⟨p.i l :: p.P l,p.fit l (Nat.le_of_lt_succ l.isLt)⟩ : Word m)
  apply Finite.of_injective q
  intro p r e
  have same (l : ℕ) : p.i l = r.i l ∧ p.P l = r.P l := by
    by_cases le : l ≤ h
    · exact List.cons.inj (congrArg Subtype.val (congrFun e ⟨l,Nat.lt_succ_of_le le⟩))
    · rw [(p.out l (by omega)).1,(r.out l (by omega)).1,(p.out l (by omega)).2,
        (r.out l (by omega)).2]
      exact ⟨rfl,rfl⟩
  have ii : p.i = r.i := funext fun l => (same l).1
  have pp : p.P = r.P := funext fun l => (same l).2
  cases p
  cases r
  congr

theorem lt {i j} (ij : i < j) (jh : j ≤ h) : p.i i < p.i j := by
  induction j,ij using Nat.le_induction with
  | base => exact p.mono _ jh
  | succ j _ ih => exact (ih (by omega)).trans (p.mono j jh)

theorem small {i} (ih : i ≤ h) : p.i i < m := (p.fit i ih).2 _ List.mem_cons_self

noncomputable abbrev val (n l : ℕ) (x : (c.g n).V) := eval c A n (p.i l :: p.P l) x
def S (n l : ℕ) := A (p.i l) n
def R (n : ℕ) (u v : (c.g n).V) :=
  ∃ l, l < h ∧ ∃ x ∈ Y n, u = p.val n l x ∧ v = p.val n (l+1) x

variable (valid : Valid c m A b Y) (uniq : Unique c m A Y)
include valid

theorem mem (n : ℕ) (x : (c.g n).V) (hx : x ∈ Y n) (l : ℕ) (hl : l ≤ h) :
    p.val n l x ∈ p.S n l := (lands valid (p.fit _ hl) hx).1

theorem apart (n i j : ℕ) (ij : i < j) (jh : j ≤ h) :
    Disjoint (p.S n i) (p.S n j) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact (valid _ (p.small (ij.le.trans jh)) n x
    (Or.inr ⟨p.i j,p.lt ij jh,p.small jh,hy⟩)).1 hx

theorem same (n i j : ℕ) (ih : i ≤ h) (jh : j ≤ h) (x : (c.g n).V)
    (hx : x ∈ p.S n i) (hy : x ∈ p.S n j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (Set.disjoint_left.mp (p.apart valid n _ _ lt jh) hx hy).elim
  · exact eq
  · exact (Set.disjoint_left.mp (p.apart valid n _ _ gt ih) hy hx).elim

include uniq

theorem parent (n : ℕ) (u v z : (c.g n).V) (uz : p.R n u z) (vz : p.R n v z) : u = v := by
  obtain ⟨l,hl,x,hx,rfl,rfl⟩ := uz
  obtain ⟨r,hr,y,hy,rfl,eq⟩ := vz
  have le := p.mem valid n x hx (l+1) hl
  have re := p.mem valid n y hy (r+1) hr
  have el := p.same valid n _ _ hl hr _ le (eq.symm ▸ re)
  obtain rfl := Nat.succ.inj el
  exact uniq _ _ _ _ (p.mono _ hl) (p.fit _ hl.le) (p.fit _ hl) n x hx y hy
    ((p.path n x hx _ _ (Nat.lt_succ_self _) hl).mpr rfl)
    ((p.path n y hy _ _ (Nat.lt_succ_self _) hl).mpr rfl) eq

/-- Every maximal path comes from a single argument: the bottom
edge supplies the argument and all earlier edges have unique parents. -/
theorem forest (n : ℕ) :
    Forest (p.R n) (c.R n) (p.S n) ((Finset.range m).sup b) h := by
  have next (l : ℕ) (hl : l < h) (u : (c.g n).V) (hu : u ∈ p.S n l) (v : (c.g n).V)
      (e : p.R n u v) : v ∈ p.S n (l+1) := by
    obtain ⟨j,hj,x,hx,rfl,rfl⟩ := e
    obtain rfl := p.same valid n _ _ hl.le hj.le _ hu (p.mem valid n x hx _ hj.le)
    exact p.mem valid n x hx _ hj
  refine ⟨p.apart valid n,next,p.parent valid uniq n,?_,?_,?_⟩
  · rintro _ _ ⟨l,hl,x,hx,rfl,rfl⟩
    exact (p.path n x hx l _ (Nat.lt_succ_self l) hl).mpr rfl
  · intro i j lt jh y hy
    exact (valid _ (p.small (lt.le.trans jh)) n _ (Or.inr ⟨p.i j,p.lt lt jh,
      p.small jh,hy⟩)).2.2.trans (Finset.le_sup (f := b)
        (Finset.mem_range.mpr (p.small (lt.le.trans jh))))
  · intro f start step i j ij jh adj
    have memf (k : ℕ) (hk : k ≤ h) : f k ∈ p.S n k := by
      induction k with
      | zero => exact start
      | succ k ih => exact next k hk _ (ih (by omega)) _ (step k hk)
    have jj : j-1+1 = j := by omega
    obtain ⟨r,hr,x,hx,_,eq⟩ := step (j-1) (by omega)
    rw [jj] at eq
    have rg : j = r+1 := p.same valid n j _ jh hr _ (memf j jh)
      (eq.symm ▸ p.mem valid n x hx _ hr)
    rw [← rg] at eq
    have back (k : ℕ) (hk : k ≤ j) : f k = p.val n k x := by
      induction hk using Nat.decreasingInduction with
      | self => exact eq
      | of_succ k hk ih =>
        apply p.parent valid uniq n _ _ _ (step k (by omega))
        exact ⟨k,by omega,x,hx,rfl,ih⟩
    rw [back i ij.le,eq] at adj
    exact ((p.path _ _ hx i j ij jh).mp adj).symm

end Chain

theorem richPoint (rich : Rich c X) : ∃ n, ∃ x, x ∈ X n := by
  obtain ⟨n,h⟩ := rich 0
  refine ⟨n,Set.nonempty_iff_ne_empty.mpr ?_⟩
  intro eq
  rw [eq,chi_zero] at h
  exact (Nat.lt_irrefl _) h

namespace Chain
variable (p : Chain c m h A Y)

/-- Thin by the depth and child label at the first marked vertex.
Decoding a child is now a function of its parent alone. -/
theorem decode (valid : Valid c m A b Y) (uniq : Unique c m A Y) (reject : Reject c h)
    (sub : X ≤ Y) (rich : Rich c X) :
    ∃ Z ≤ X, Rich c Z ∧ ∃ l, l < h ∧ ∃ F : ∀ n, (c.g n).V → (c.g n).V,
      ∀ n, ∀ x ∈ Z n, p.val n (l+1) x = F n (p.val n l x) := by
  classical
  obtain ⟨M,bad⟩ := reject ((Finset.range m).sup b)
  choose f hf using fun n => o18Mark (p.R n) M h
  have code (n : ℕ) (x : (c.g n).V) (hx : x ∈ X n) :
      ∃ q : Fin h × Fin M, p.val n (q.1.val+1) x = f n q.1 q.2 (p.val n q.1.val x) := by
    have hy := sub n hx
    obtain ⟨l,j,eq⟩ := hf n (fun i => p.val n i x) (fun i hi => ⟨i,hi,x,hy,rfl,rfl⟩)
      (bad n _ _ (p.forest valid uniq n) _ (p.mem valid _ _ hy _ (Nat.zero_le _)))
    exact ⟨(l,j),eq⟩
  let col := fun n (x : (c.g n).V) =>
    if hx : x ∈ X n then some (code n x hx).choose else none
  obtain ⟨q,r⟩ := o18Thin rich col
  let Z : Rows c := fun n => {x | x ∈ X n ∧ col n x = q}
  have same (n : ℕ) (x : (c.g n).V) (hx : x ∈ Z n) :
      some (code n x hx.1).choose = q := by simpa only [col,dite_eq_left hx.1] using hx.2
  obtain ⟨n,x,hx⟩ := richPoint (c := c) (X := Z) r
  let t := (code n x hx.1).choose
  refine ⟨Z,fun _ _ h => h.1,r,t.1.val,t.1.isLt,fun n => f n t.1 t.2,?_⟩
  intro k y hy
  have eq : (code k y hy.1).choose = t := Option.some.inj ((same _ _ hy).trans (same _ _ hx).symm)
  have spec := (code k y hy.1).choose_spec
  rw [eq] at spec
  exact spec

def Resolved (Z : Rows c) : Prop :=
  ∃ l, l < h ∧ ∀ j, p.i l < j → j < p.i (l+1) → ∀ W, Fits (j::W) m →
    ∀ n, ∀ x ∈ Z n, ∀ y ∈ Z n,
      c.R n (eval c A n (j::W) x) (p.val n l x) →
      eval c A n (j :: p.i (l+1) :: p.P (l+1)) x = eval c A n (j::W) y →
      eval c A n (j::W) x = eval c A n (j::W) y

theorem restrict (sol : p.Resolved X) (sub : Z ≤ X) : p.Resolved Z := by
  obtain ⟨l,hl,good⟩ := sol
  exact ⟨l,hl,fun j ij jk W fit n x hx y hy =>
    good j ij jk W fit n x (sub n hx) y (sub n hy)⟩

/-- Each intermediate value determines its path parent by uniqueness
of the chosen rank. Decode the next path vertex, then apply the
intermediate letter. The partial map so obtained acts on a finite
summand. -/
theorem partialMap (uniq : Unique c m A Y) (sub : X ≤ Y) {l : ℕ} (hl : l < h)
    (F : ∀ n, (c.g n).V → (c.g n).V)
    (dec : ∀ n, ∀ x ∈ X n, p.val n (l+1) x = F n (p.val n l x))
    (n : ℕ) (w : Word m) :
    ∃ f : (c.g n).V → (c.g n).V,
      ∀ j W, w.val = j::W → p.i l < j → ∀ x ∈ X n,
        c.R n (eval c A n (j::W) x) (p.val n l x) →
        f (eval c A n (j::W) x) = eval c A n (j :: p.i (l+1) :: p.P (l+1)) x := by
  classical
  let U := fun z => ∃ y ∈ X n, c.R n (eval c A n w.val y) (p.val n l y) ∧
    eval c A n w.val y = z
  let f := fun z => if hy : U z then pick c (A (w.val.headD 0)) n
      (F n (p.val n l hy.choose)) else z
  refine ⟨f,?_⟩
  intro j W ew lt x hx r
  have present : U (eval c A n (j::W) x) := ⟨x,hx,by rwa [ew],by rw [ew]⟩
  let y := present.choose
  obtain ⟨hy,ry,ey⟩ : y ∈ X n ∧ c.R n (eval c A n w.val y) (p.val n l y) ∧
      eval c A n w.val y = eval c A n (j::W) x := present.choose_spec
  rw [ew] at ry ey
  have fit : Fits (j::W) m := ew ▸ w.property
  have parent : p.val n l y = p.val n l x := uniq _ _ _ _ lt (p.fit l hl.le) fit n _ (sub n hy) _ (sub n hx) ry r ey
  unfold f
  rw [dite_eq_left present,parent,← dec n x hx,ew]
  rfl

/-- A simultaneous finite partition makes every intermediate value
distinct from its image under the partial map, unless that image is
already the value itself. -/
theorem resolve (valid : Valid c m A b Y) (uniq : Unique c m A Y) (reject : Reject c h)
    (sub : X ≤ Y) (rich : Rich c X) :
    ∃ Z ≤ X, Rich c Z ∧ p.Resolved Z := by
  classical
  obtain ⟨U,ux,ru,l,hl,F,dec⟩ := p.decode valid uniq reject sub rich
  choose f hf using p.partialMap uniq (ux.trans sub) hl F dec
  choose col separate using fun n w => tricolor (f n w)
  let := Fintype.ofFinite (Word m)
  let colors := fun n (x : (c.g n).V) (w : Word m) => col n w (eval c A n w.val x)
  obtain ⟨tag,rz⟩ := o18Thin ru colors
  let Z : Rows c := fun n => {x | x ∈ U n ∧ colors n x = tag}
  refine ⟨Z,fun n _ hz => ux n hz.1,rz,l,hl,?_⟩
  intro j lt _ W fit n x hx y hy r eq
  let w : Word m := ⟨j::W,fit⟩
  have move := (hf n w j W rfl lt x hx.1 r).trans eq
  have same : col n w (eval c A n (j::W) x) = col n w (eval c A n (j::W) y) :=
    congrFun (hx.2.trans hy.2.symm) w
  rw [← move] at same ⊢
  exact by_contra fun ne => separate n w _ ne same
end Chain

/-- The finite set of qualifying tuples can be processed successively,
since (21) is hereditary under further restriction. -/
theorem partition (reject : Reject c h) : Partition c h := by
  classical
  intro m A b Y valid rich uniq stable
  let := Fintype.ofFinite (Chain c m h A Y)
  have solve (S : Finset (Chain c m h A Y)) :
      ∃ Z ≤ Y, Rich c Z ∧ ∀ p ∈ S, p.Resolved Z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Y,le_rfl,rich,by simp⟩
    | @insert p S _ ih =>
      obtain ⟨U,uy,ru,all⟩ := ih
      obtain ⟨Z,zu,rz,good⟩ := p.resolve valid uniq reject uy ru
      refine ⟨Z,zu.trans uy,rz,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|mem
      · exact good
      · exact q.restrict (all q mem) zu
  obtain ⟨Z,zy,rz,done⟩ := solve Finset.univ
  refine ⟨Z,zy,rz,?_⟩
  intro i P mono fit path
  obtain ⟨k,z,hz⟩ := richPoint (c := c) (X := Z) rz
  have orig (n : ℕ) (x : (c.g n).V) (hx : x ∈ Y n) (l r : ℕ) (lt : l < r) (rh : r ≤ h) :
      c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1 :=
    (stable _ _ (fit _ rh) (fit _ (lt.le.trans rh)) n x hx k z (zy _ hz)).trans
      (path k z hz _ _ lt rh)
  let p : Chain c m h A Y :=
    ⟨fun l => if l ≤ h then i l else 0,fun l => if l ≤ h then P l else [],
      fun l hl => by simp [not_le.mpr hl],
      fun l hl => by simpa only [ite_eq_left hl.le,ite_eq_left (show l+1 ≤ h from hl)] using mono l hl,
      fun l hl => by simpa only [ite_eq_left hl] using fit l hl,
      fun n x hx l r lt rh => by
        simpa only [ite_eq_left rh,ite_eq_left (lt.le.trans rh)] using orig n x hx l r lt rh⟩
  obtain ⟨l,hl,good⟩ := done p (Finset.mem_univ p)
  refine ⟨l,hl,?_⟩
  simpa only [p,Chain.val,ite_eq_left hl.le,ite_eq_left (show l+1 ≤ h from hl)] using good

end GS.Batch

/-! ### Upstream module `GSProof/Branch.lean` -/

namespace GS
open _root_.SimpleGraph

/-- Final selection in the covered case of Appendix A. With the extra
edges present, the root is a first child and each step takes a first
child of a later sibling. Otherwise the ordinary subtree suffices. -/
theorem branch {V : Type} {G : SimpleGraph V} {b d h : ℕ} (size : d < b)
    (p : Addr b (h+1) → V) (inj : Function.Injective p) (t : Bool)
    (adj : ∀ x y, G.Adj (p x) (p y) ↔
      (∃ i, y.val = i :: x.val) ∨ (∃ i, x.val = i :: y.val) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ x.val = i :: s ∧ y.val = k :: j :: s) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ y.val = i :: s ∧ x.val = k :: j :: s)) :
    Full d h ⊴ G := by
  let z : Fin b := ⟨0,by omega⟩
  let g : Fin d → Fin b := fun i => ⟨i.val+1,by omega⟩
  have gpos (i) : z < g i := Nat.succ_pos _
  have gi : Function.Injective g := fun _ _ e =>
    Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  have mi := List.map_injective_iff.mpr gi
  let q := fun (t : Bool) (u : List (Fin d)) => if t then z :: u.map g else u.map g
  have qi : Function.Injective (q t) := by
    intro x y eq
    apply mi
    cases t <;> simpa [q] using eq
  have qc (u : List (Fin d)) (hu : u.length ≤ h) : (q t u).length ≤ h+1 := by
    cases t <;> simp [q] <;> omega
  have recover (x y : List (Fin d)) (j : Fin b) (he : y.map g = j :: x.map g) :
      ∃ i, y = i :: x := by
    obtain ⟨i,u,hy,_,hu⟩ := List.map_eq_cons_iff.mp he
    exact ⟨i,by rw [hy,mi hu]⟩
  have step (x y : List (Fin d)) :
      (∃ j, q t y = j :: q t x) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ q t x = i :: s ∧ q t y = k :: j :: s) ↔
      ∃ i, y = i :: x := by
    cases t with
    | false =>
      refine ⟨?_,?_⟩
      · rintro (⟨j,e⟩|⟨e,_⟩)
        · exact recover x y j e
        · contradiction
      · rintro ⟨i,rfl⟩
        exact Or.inl ⟨g i,rfl⟩
    | true =>
      refine ⟨?_,?_⟩
      · rintro (⟨j,e⟩|⟨_,i,j,k,s,_,ex,ey⟩)
        · have bad : y.map g = z :: x.map g := (List.cons.inj e).2
          obtain ⟨i,_,_,hz,_⟩ := List.map_eq_cons_iff.mp bad
          exact False.elim ((gpos i).ne' hz)
        · have hx : x.map g = s := (List.cons.inj ex).2
          have hy : y.map g = j :: s := (List.cons.inj ey).2
          exact recover x y j (hx.symm ▸ hy)
      · rintro ⟨i,rfl⟩
        exact Or.inr ⟨rfl,z,g i,z,x.map g,gpos i,rfl,rfl⟩
  let r : Addr d h → Addr b (h+1) := fun x => ⟨q t x.val,qc _ x.property⟩
  refine ⟨⟨⟨p ∘ r,fun _ _ e => Subtype.ext (qi (congrArg Subtype.val (inj e)))⟩,?_⟩⟩
  intro x y
  change G.Adj (p (r x)) (p (r y)) ↔ _
  rw [adj]
  refine Iff.trans ?_ (or_congr (step y.val x.val) (step x.val y.val))
  constructor
  · rintro (a | b | c | d)
    · exact Or.inr (Or.inl a)
    · exact Or.inl (Or.inl b)
    · exact Or.inr (Or.inr c)
    · exact Or.inl (Or.inr d)
  · rintro ((b|d)|(a|c))
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inr d))
    · exact Or.inl a
    · exact Or.inr (Or.inr (Or.inl c))
end GS

/-! ### Upstream module `GSProof/Post.lean` -/

namespace GS

/-- Lexicographic comparison between equal-depth addresses is
unchanged when arbitrary suffixes are appended. -/
theorem postLex {d : ℕ} {A B : List (Fin d)} (len : A.length = B.length)
    (lt : A < B) (U V : List ℕ) :
    A.map Fin.val ++ U < B.map Fin.val ++ V := by
  have lex := (List.lt_iff_lex_lt _ _).mp lt
  clear lt
  apply (List.lt_iff_lex_lt _ _).mpr
  induction lex with
  | nil => simp at len
  | rel ab =>
    simp only [List.map_cons,List.cons_append]
    exact List.Lex.rel ab
  | cons _ ih =>
    simp only [List.map_cons,List.cons_append]
    exact List.Lex.cons (ih (by simpa using len))

/-- A postorder with increasing lexicographic order at every level.
The sentinel d follows every child symbol. -/
theorem postorder (d h : ℕ) :
    ∃ n, ∃ t : Addr d h → ℕ, (∀ x, t x < n) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → t x < t y) ∧
    (∀ x y, x.val.length = y.val.length → x.val.reverse < y.val.reverse → t x < t y) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, y.val = j :: v.val) →
      u.val.length = v.val.length → t x < t y → t y < t u → u = v) ∧
    (∀ x y u, (∃ i, x.val = i :: u.val) → y.val.length = u.val.length → t y < t u → t y < t x) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, u.val = j :: v.val) →
      y.val.length = v.val.length → t y < t v → t y < t x) ∧
    (∀ x y, t x = t y → x = y) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let code := fun x : Addr d h => x.val.reverse.map Fin.val ++ [d]
  let earlier := fun x => Finset.univ.filter (fun y => code y < code x)
  let t := fun x => (earlier x).card
  have mem (x y : Addr d h) : x ∈ earlier y ↔ code x < code y := by simp [earlier]
  have lt (x y : Addr d h) (hxy : code x < code y) : t x < t y := by
    apply Finset.card_lt_card
    exact ⟨fun z hz => (mem _ _).mpr (((mem _ _).mp hz).trans hxy),
      fun sub => (lt_irrefl (code x)) ((mem x x).mp (sub ((mem _ _).mpr hxy)))⟩
  have early (x y : Addr d h) (len : x.val.length = y.val.length) (xy : t x < t y)
      (V : List ℕ) : code x < y.val.reverse.map Fin.val ++ V := by
    have eqLen : x.val.reverse.length = y.val.reverse.length := by simpa using len
    rcases lt_trichotomy x.val.reverse y.val.reverse with cmp|cmp|cmp
    · exact postLex eqLen cmp _ _
    · have eq : x = y := Subtype.ext (List.reverse_injective cmp)
      subst y
      exact False.elim (xy.ne rfl)
    · exact False.elim (xy.not_gt (lt y x (postLex eqLen.symm cmp _ _)))
  refine ⟨Fintype.card (Addr d h) + 1,t,fun x =>
    Nat.lt_succ_of_le (Finset.card_le_univ (earlier x)),?_,?_,?_,?_,?_,?_⟩
  · rintro x y ⟨i,hi⟩
    apply lt
    simp only [code,hi,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel i.isLt) _)
  · intro x y len cmp
    exact lt x y (postLex (by simpa using len) cmp _ _)
  · rintro x y u v ⟨i,hi⟩ ⟨j,hj⟩ len xy yu
    have eqLen : u.val.reverse.length = v.val.reverse.length := by simpa using len
    rcases lt_trichotomy u.val.reverse v.val.reverse with uv|uv|uv
    · exfalso
      apply yu.not_gt
      apply lt
      simp only [code,hj,List.reverse_cons,List.map_append,List.append_assoc]
      exact postLex eqLen uv _ _
    · exact Subtype.ext (List.reverse_injective uv)
    · exfalso
      apply xy.not_gt
      apply lt
      simp only [code,hi,hj,List.reverse_cons,List.map_append,List.append_assoc]
      exact postLex eqLen.symm uv _ _

  · rintro x y u ⟨i,hi⟩ len yu
    apply lt
    simp only [code,hi,List.reverse_cons,List.map_append,List.append_assoc]
    exact early y u len yu _
  · rintro x y u v ⟨i,hi⟩ ⟨j,hj⟩ len yv
    apply lt
    simp only [code,hi,hj,List.reverse_cons,List.map_append,List.append_assoc]
    exact early y v len yv _
  · intro x y e
    rcases lt_trichotomy (code x) (code y) with cmp|cmp|cmp
    · exact False.elim ((lt _ _ cmp).ne e)
    · apply Subtype.ext
      apply List.reverse_injective
      exact (List.map_injective_iff.mpr Fin.val_injective) (List.append_cancel_right cmp)
    · exact False.elim ((lt _ _ cmp).ne e.symm)

end GS

/-! ### Upstream module `GSProof/Uniform.lean` -/

namespace GS.Profiles
open _root_.SimpleGraph Thinning

variable {W : Type} {T : SimpleGraph W} {a : ℕ} {f : Frame T a}
    {e : Bool} {l m n : ℕ}

def Uniform (z : Layers f e l m n) (cov test : Bool) : Prop :=
  (∀ i j, i < j → j < n → z.hit i j = cov) ∧
  ∀ i j k r, i < j → j < k → k < r → r < n → ∀ x ∈ z.A r, (Test f e z.g i j k r x ↔ test = true)

theorem restrict {N : ℕ} (z : Layers f e l m N) (q : ℕ → ℕ) (ord : StrictMono q)
    (sub : ∀ i, i < n → q i < N) :
    ∃ w : Layers f e l m n, w.A = z.A ∘ q ∧ w.g = (fun i j => z.g (q i) (q j)) ∧
      w.hit = (fun i j => z.hit (q i) (q j)) :=
  ⟨⟨z.A ∘ q,fun i j => z.g (q i) (q j),fun i j => z.R (q i) (q j),fun i j => z.hit (q i) (q j),
    fun i h => z.exists_pt _ (sub i h),
    fun _ j ij jn => z.apart _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.enough _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.sub _ _ (ord ij) (sub j jn),
    fun _ _ k ij jk kn => z.avoid _ _ _ (ord ij) (ord jk) (sub k kn),
    fun _ j ij jn => z.covered _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.uncovered _ _ (ord ij) (sub j jn),
    fun _ _ _ r ij jk kr rn => z.stable _ _ _ _ (ord ij) (ord jk) (ord kr) (sub r rn)⟩,
    rfl,rfl,rfl⟩

theorem enumerate (S : Finset ℕ) (hn : n ≤ S.card) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ i, i < n → q i ∈ S := by
  let f := S.orderEmbOfFin (rfl : S.card = S.card)
  let q := fun i => if h : i < S.card then f ⟨i,h⟩ else S.sup id + i + 1
  have mem (i : ℕ) (h : i < S.card) : q i ∈ S := by
    simp [q,h,f]
  refine ⟨q,strictMono_nat_of_lt_succ ?_,fun i hi => mem i (hi.trans_le hn)⟩
  intro i
  by_cases h : i+1 < S.card
  · have hi : i < S.card := by omega
    simp only [q,dite_eq_left h,dite_eq_left hi]
    exact f.strictMono (by simp)
  by_cases hi : i < S.card
  · have b : q i ≤ S.sup id := Finset.le_sup (f := id) (mem i hi)
    rw [show q (i+1) = S.sup id + (i+1) + 1 from dite_eq_right h]
    omega
  simp [q,h,hi]

theorem homogeneous (n : ℕ) : ∃ N, ∀ {f : Frame T a} {e l m},
    Layers f e l m N → ∃ w : Layers f e l m n, ∃ c t, Uniform w c t := by
  classical
  obtain ⟨N,hN⟩ := allLengths (C := Bool) 4 n
  refine ⟨N,?_⟩
  intro f e l m z
  let color : List ℕ → Bool
    | [i,j] => z.hit i j
    | [i,j,k,r] => decide (∀ x ∈ z.A r, Test f e z.g i j k r x)
    | _ => false
  obtain ⟨S,sub,num,h⟩ := hN (Finset.range N) (by simp) color
  obtain ⟨q,ord,mem⟩ := enumerate S num
  have small (i) (hi : i < n) := Finset.mem_range.mp (sub (mem i hi))
  obtain ⟨w,ha,hg,hh⟩ := restrict z q ord small
  obtain ⟨c,hc⟩ := h 2 (by decide)
  obtain ⟨t,ht⟩ := h 4 (by decide)
  refine ⟨w,c,t,?_,?_⟩
  · intro i j ij jn
    rw [hh]
    exact hc [q i,q j] rfl ⟨by simp [ord ij],by simp [mem i (ij.trans jn),mem j jn]⟩
  · intro i j k r ij jk kr rn x hx
    have h4 := ht [q i,q j,q k,q r] rfl ⟨by
      simp [ord ij,ord jk,ord kr,ord (ij.trans jk),ord (jk.trans kr),ord (ij.trans (jk.trans kr))],
      by simp [mem i (by omega),mem j (by omega),mem k (by omega),mem r rn]⟩
    rw [ha] at hx
    rw [← h4,hg]
    simp only [color, decide_eq_true_eq]
    exact ⟨fun a y hy => (z.stable _ _ _ _ (ord ij) (ord jk) (ord kr) (small r rn) x hx y hy).mp a,
      fun a => a x hx⟩

/-- The two cases at the end of pp. 19–20, separated from all issues of
chromatic size, profile choice, direction and homogeneity. -/
def NoLayers (T : SimpleGraph W) (a : ℕ) (cov : Bool) : Prop :=
  ∀ l, ∃ m n, ∀ (f : Frame T a) e (w : Layers f e l m n) t, ¬ Uniform w cov t

theorem profile (short : ∃ l h, Short T a l h) (no : ∀ c, NoLayers T a c) :
    ProfileBound T a := by
  intro β
  by_contra fail
  obtain ⟨l,h,sh⟩ := short
  obtain ⟨P,p,e,b,inc,large,ctrl,lim⟩ := maximal (bound_family fail) sh
  obtain ⟨m₁,n₁,h₁⟩ := no true l
  obtain ⟨m₂,n₂,h₂⟩ := no false l
  obtain ⟨N,hN⟩ := homogeneous (T := T) (a := a) (max n₁ n₂)
  obtain ⟨f,Y,Z,z,_,_,_⟩ := build inc large lim ctrl (max m₁ m₂) N 0
  obtain ⟨w,c,t,hu⟩ := hN z
  have down {m n} (hm : m ≤ max m₁ m₂) (hn : n ≤ max n₁ n₂) :
      ∃ v : Layers f e l m n, Uniform v c t := by
    refine ⟨⟨w.A,w.g,w.R,w.hit,fun i hi => w.exists_pt i (hi.trans_le hn),
      fun i j ij jn => w.apart i j ij (jn.trans_le hn),
      fun i j ij jn x hx => hm.trans (w.enough i j ij (jn.trans_le hn) x hx),
      fun i j ij jn => w.sub i j ij (jn.trans_le hn),
      fun i j k ij jk kn => w.avoid i j k ij jk (kn.trans_le hn),
      fun i j ij jn => w.covered i j ij (jn.trans_le hn),
      fun i j ij jn => w.uncovered i j ij (jn.trans_le hn),
      fun i j k r ij jk kr rn => w.stable i j k r ij jk kr (rn.trans_le hn)⟩,
      fun i j ij jn => hu.1 i j ij (jn.trans_le hn),
      fun i j k r ij jk kr rn => hu.2 i j k r ij jk kr (rn.trans_le hn)⟩
  cases c
  · obtain ⟨v,hv⟩ := down (le_max_right _ _) (le_max_right _ _)
    exact h₂ f e v t hv
  · obtain ⟨v,hv⟩ := down (le_max_left _ _) (le_max_left _ _)
    exact h₁ f e v t hv

end GS.Profiles

/-! ### Upstream module `GSProof/Place.lean` -/

namespace GS

theorem place {W : Type} {T : SimpleGraph W} (a l d h : ℕ) :
    ∃ n, ∀ (f : Frame T a) e (w : Profiles.Layers f e l 0 n) c, Profiles.Uniform w true c →
    ∃ (t : Addr d h → ℕ) (p : Addr d h → f.g.V), (∀ x, t x < n) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → t x < t y) ∧
    (∀ x y, x.val.length = y.val.length → x.val.reverse < y.val.reverse → t x < t y) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, y.val = j :: v.val) →
      u.val.length = v.val.length → t x < t y → t y < t u → u = v) ∧
    (∀ x y u, (∃ i, x.val = i :: u.val) → y.val.length = u.val.length → t y < t u → t y < t x) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, u.val = j :: v.val) →
      y.val.length = v.val.length → t y < t v → t y < t x) ∧
    (∀ x y, t x = t y → x = y) ∧
    (∀ x, p x ∈ w.A (t x)) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → p x = w.g (t x) (t y) (p y)) ∧
    TreeHomogeneous f p := by
  classical
  obtain ⟨M,thin⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) d h
  obtain ⟨n,t,bounded,child,lex,interval,early1,early2,inj⟩ := postorder M h
  refine ⟨n,?_⟩
  intro f e w c hc
  let root : Addr M h := ⟨[],by simp⟩
  obtain ⟨z,hz⟩ := w.exists_pt _ (bounded root)
  let assign : (L : List (Fin M)) → L.length ≤ h → f.g.V :=
    List.rec (motive := fun L : List (Fin M) => L.length ≤ h → f.g.V)
      (fun _ => z) (fun i L p hL =>
        w.g (t ⟨i::L,hL⟩) (t ⟨L,by simp at hL;omega⟩) (p (by simp at hL;omega)))
  let p : Addr M h → f.g.V := fun x => assign x.val x.property
  have cons : ∀ x y : Addr M h, (∃ i, x.val = i :: y.val) → p x = w.g (t x) (t y) (p y) := by
    rintro ⟨L,hL⟩ ⟨K,hK⟩ ⟨i,hi⟩
    change L = i::K at hi
    subst L
    rfl
  have mem (x : Addr M h) : p x ∈ w.A (t x) := by
    rcases x with ⟨L,hL⟩
    induction L with
    | nil => exact hz
    | cons i L ih =>
      let x : Addr M h := ⟨i::L,hL⟩
      let y : Addr M h := ⟨L,by simp at hL;omega⟩
      have xy := child x y ⟨i,rfl⟩
      change p x ∈ w.A (t x)
      rw [cons x y ⟨i,rfl⟩]
      exact w.sub _ _ xy (bounded y) (w.covered _ _ xy (bounded y)
        (hc.1 _ _ xy (bounded y)) (p y) (ih y.property)).1
  obtain ⟨q,depth,ord,reg⟩ := thin M le_rfl (fun x y => tag f (p x) (p y))
  have pull (x y : Addr d h) (xy : ∃ i, x.val = i :: y.val) :
      ∃ i, (q x).val = i :: (q y).val := by
    have adj : (Full M h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inl xy)
    rcases adj with ok | ⟨j,bad⟩
    · exact ok
    obtain ⟨i,hi⟩ := xy
    have len := congrArg List.length bad
    rw [List.length_cons,depth,depth,hi,List.length_cons] at len
    omega
  have same (x y : Addr d h) (eq : x.val.length = y.val.length) :
      (q x).val.length = (q y).val.length := by rw [depth,depth,eq]
  exact ⟨fun x => t (q x), fun x => p (q x),
    fun x => bounded (q x),
    fun x y xy => child _ _ (pull x y xy),
    fun x y len xy => lex _ _ (same x y len) (ord x y xy),
    fun x y u v xu yv len xy yu => q.injective
      (interval _ _ _ _ (pull x u xu) (pull y v yv) (same u v len) xy yu),
    fun x y u xu len yu => early1 _ _ _ (pull x u xu) (same y u len) yu,
    fun x y u v xu uv len yv => early2 _ _ _ _ (pull x u xu) (pull u v uv) (same y v len) yv,
    fun _ _ eq => q.injective (inj _ _ eq),
    fun x => mem (q x),
    fun x y xy => cons _ _ (pull x y xy),
    reg⟩

end GS

/-! ### Upstream module `GSProof/Uncovered.lean` -/

namespace GS
open _root_.SimpleGraph Profiles

namespace Uncovered

variable {W : Type} {T : SimpleGraph W} {a l m d h : ℕ} {f : Frame T a}
    {e : Bool} {p : Addr d h → f.g.V}

abbrev Child {b : ℕ} (x y : Addr b h) := ∃ i, y.val = i :: x.val

/-- First build a monotone map with one layer per depth, in reverse
order. Distinct siblings are sent to distinct predecessors. -/
theorem chooseTree (z : Layers f e l m (h+1)) :
    ∃ p : Addr m h → f.g.V, (∀ x, p x ∈ z.A (h-x.val.length)) ∧
      (∀ x y, Child x y → f.dir e (p y) (p x)) ∧
      ∀ x y u, Child x y → Child x u → p y = p u → y = u := by
  classical
  have one (k : ℕ) (x : f.g.V) : ∃ c : Fin m → f.g.V, k < h → x ∈ z.A (h-k) →
      Function.Injective c ∧ ∀ i, c i ∈ z.A (h-(k+1)) ∧ f.dir e (c i) x := by
    by_cases he : k < h ∧ x ∈ z.A (h-k)
    · let B := {y | y ∈ z.A (h-(k+1)) ∧ f.dir e y x}
      let := Fintype.ofFinite B
      have b : m ≤ Fintype.card B := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact z.enough (h-(k+1)) (h-k) (by omega) (by omega) x he.2
      let g := (Fin.castLEEmb b).trans (Fintype.equivFin B).symm.toEmbedding
      exact ⟨fun i => (g i).val,fun _ _ =>
        ⟨Subtype.val_injective.comp g.injective,fun i => (g i).property⟩⟩
    · exact ⟨fun _ => x,fun hk hx => (he ⟨hk,hx⟩).elim⟩
  choose c hc using one
  obtain ⟨r,hr⟩ := z.exists_pt h (Nat.lt_succ_self _)
  let p := HeightProof.loc c r
  have mem (u : List (Fin m)) (hu : u.length ≤ h) : p u ∈ z.A (h-u.length) := by
    induction u with
    | nil => exact hr
    | cons i u ih =>
      have lt : u.length < h := hu
      exact ((hc _ _ lt (ih lt.le)).2 i).1
  refine ⟨fun x => p x.val,fun x => mem _ x.property,?_,?_⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨i,hi⟩
    change y = i :: x at hi
    subst y
    exact ((hc _ _ hy (mem _ hx)).2 i).2
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hu⟩ ⟨i,hi⟩ ⟨j,hj⟩ pe
    change y = i :: x at hi
    change u = j :: x at hj
    subst y u
    exact Subtype.ext (congrArg (· :: x) ((hc _ _ hy (mem _ hx)).1 pe))

theorem mapsChild (q : Full d h ↪g Full m h)
    (level : ∀ x, (q x).val.length = x.val.length)
    {x y : Addr d h} (ch : Child x y) : Child (q x) (q y) := by
  have adj : (Full m h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inr ch)
  refine adj.resolve_left ?_
  rintro ⟨i,eq⟩
  obtain ⟨j,hj⟩ := ch
  have dep := congrArg List.length eq
  rw [List.length_cons,level,level,hj,List.length_cons] at dep
  omega

abbrev Same (p : Addr d h → f.g.V) (k : ℕ) := ∀ x y : Addr d h,
  x.val.length = k → y.val.length = k → p x = p y → x = y

open Canonical

/-- If a deeper vertex sends an arrow to a shallower vertex which
is not its parent, then homogeneity forces a fixed deeper image to
send arrows to d−1 distinct vertices in the same shallower layer. -/
theorem uniqueParent (z : Layers f e l m (h+1)) {t} (hu : Uniform z false t)
    (big : l+1 < d)
    (mem : ∀ x, p x ∈ z.A (h-x.val.length))
    (reg : TreeHomogeneous f p) {x y : Addr d h}
    (dep : x.val.length+1 = y.val.length) (same : Same p x.val.length)
    (arr : f.dir e (p y) (p x)) : Child x y := by
  obtain ⟨s,U,V,hx,hy,r⟩ := Canonical.split x.val.reverse y.val.reverse
  have lx : x.val.length = s.length + U.length := by
    rw [← List.length_reverse,hx,List.length_append]
  have ly : y.val.length = s.length + V.length := by
    rw [← List.length_reverse,hy,List.length_append]
  rcases r with rfl|rfl|⟨i,j,L,M,rfl,rfl,ne⟩
  · rw [List.append_nil] at hx
    have : V.length = 1 := by rw [List.length_nil] at lx; omega
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp this
    exact ⟨i,List.reverse_inj.mp (by rw [List.reverse_cons,hx,hy])⟩
  · rw [List.length_nil] at ly
    omega
  rw [List.length_cons] at lx ly
  obtain ⟨t,ht⟩ := cloneBoth reg hx hy ne
  let A := fun i => ray h s i (L.length+1)
  let B := ray h s t (M.length+1)
  have dl : s.length + (L.length+1) ≤ h := lx ▸ x.property
  have dm : s.length + (M.length+1) ≤ h := ly ▸ y.property
  have ha (i : Fin d) : (A i).val.length = x.val.length := (level _ dl).trans lx.symm
  have hb : B.val.length = y.val.length := (level _ dm).trans ly.symm
  have inj : Function.Injective (p ∘ A) := by
    intro i j eq
    exact separate dl (same _ _ (ha i) (ha j) eq)
  let I := h - y.val.length
  let J := h - x.val.length
  have ij : I < J := by have := y.property; unfold I J; omega
  have jn : J < h+1 := by unfold J; omega
  have eB : p B ∈ z.A I := by rw [show I = h - B.val.length by rw [hb]]; exact mem _
  have ub := z.uncovered I J ij jn (hu.1 I J ij jn) _ eB
  let S := (Set.univ : Set (Fin d)) \ {t}
  have inc : (p ∘ A) '' S ⊆ {y | y ∈ z.A J ∧ f.dir e (p B) y} := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,?_⟩
    · simpa only [ha,J,Function.comp_apply] using mem (A u)
    · have hp := ht u hu.2
      cases e
      · exact (tests hp.1).2.2.2.2.mp arr
      · exact (tests hp.2).2.2.2.2.mp arr
  have bound := (Set.ncard_le_ncard inc).trans ub
  rw [Set.ncard_image_of_injective _ inj] at bound
  have cs := Set.ncard_insert_le t S
  rw [show insert t S = Set.univ from Set.insert_sdiff_singleton.trans
    (Set.insert_eq_of_mem (Set.mem_univ t)),Set.ncard_univ,Nat.card_fin] at cs
  omega

theorem sameLevel (z : Layers f e l m (h+1)) {t} (hu : Uniform z false t)
    (big : l+1 < d) (mem : ∀ x, p x ∈ z.A (h-x.val.length)) (reg : TreeHomogeneous f p)
    (step : ∀ x y, Child x y → f.dir e (p y) (p x))
    (sib : ∀ x y u, Child x y → Child x u → p y = p u → y = u) (k : ℕ) : Same p k := by
  induction k with
  | zero =>
    intro x y hx hy _
    exact Subtype.ext ((List.length_eq_zero_iff.mp hx).trans (List.length_eq_zero_iff.mp hy).symm)
  | succ k ih =>
    rintro ⟨_|⟨i,x⟩,hx⟩ ⟨_|⟨j,y⟩,hy⟩ dx dy eq <;>
      simp only [List.length_nil,List.length_cons,Nat.zero_ne_add_one,Nat.succ.injEq] at dx dy
    let a : Addr d h := ⟨x,(Nat.le_succ _).trans hx⟩
    let u : Addr d h := ⟨i::x,hx⟩
    let v : Addr d h := ⟨j::y,hy⟩
    have e1 : f.dir e (p u) (p a) := step _ _ ⟨i,rfl⟩
    change p u = p v at eq
    rw [eq] at e1
    have dep : a.val.length+1 = v.val.length := by simp [a,v,dx,dy]
    have sa : Same p a.val.length := by simpa [a,dx] using ih
    have e2 := uniqueParent z hu big mem reg dep sa e1
    exact sib a u v ⟨i,rfl⟩ e2 eq

end Uncovered

open Uncovered

/-- The uncovered case at the end of page 19. -/
theorem uncovered {W : Type} [Finite W] {T : SimpleGraph W}
    (ht : T.IsTree) (a : ℕ) : Profiles.NoLayers T a false := by
  intro l
  let := Fintype.ofFinite W
  let h := Fintype.card W
  let d := h + l + a + 3
  have sub : T ⊴ Full d h :=
    universal ht ((Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (by unfold d h; omega)))
  obtain ⟨m,hm⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) d h
  refine ⟨m,h+1,?_⟩
  intro f e z t hu
  obtain ⟨r,mem,step,sib⟩ := chooseTree z
  obtain ⟨q,level,_,reg⟩ := hm m le_rfl (fun x y => tag f (r x) (r y))
  let p := r ∘ q
  have mp (x : Addr d h) : p x ∈ z.A (h - x.val.length) := by
    simpa only [level,p,Function.comp_apply] using mem (q x)
  have sp (x y) (ch : Child x y) : f.dir e (p y) (p x) := step _ _ (mapsChild q level ch)
  have si (x y u) (cy : Child x y) (cu : Child x u) (eq : p y = p u) : y = u :=
    q.injective (sib _ _ _ (mapsChild q level cy) (mapsChild q level cu) eq)
  have big : l+1 < d := by unfold d; omega
  have same := sameLevel z hu big mp reg sp si
  obtain ⟨inj,cl⟩ := classify f (!e) p (by unfold d; omega) (by unfold d; omega)
    (fun _ _ ch => (f.dir_symm _ _ _).mpr (sp _ _ ch))
    (fun x y dep => same _ x y dep rfl) reg
  have par (x y : Addr d h) (dep : x.val.length+1 = y.val.length)
      (arr : f.dir (!e) (p x) (p y)) : Child x y :=
    uniqueParent z hu big mp reg dep (same _) ((f.dir_symm _ _ _).mp arr)
  have adj (x y) (ch : Child x y) : f.g.G.Adj (p y) (p x) :=
    f.arrowSub ((f.adj_iff_dir e _ _).mpr (Or.inl (sp _ _ ch)))
  apply f.free
  apply sub.trans
  refine ⟨⟨⟨p,inj⟩,?_⟩⟩
  intro x y
  constructor
  · intro r
    rcases cl x y r with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr (par _ _ dep u)
    · exact Or.inl (par _ _ dep u)
  · rintro (r|r)
    · exact adj _ _ r
    · exact (adj _ _ r).symm

end GS

/-! ### Upstream module `GSProof/Covered.lean` -/

namespace GS
open _root_.SimpleGraph Profiles

namespace Post
variable {b h : ℕ}

theorem parent (x : Addr b h) (hx : 0 < x.val.length) :
    ∃ (u : Addr b h) (i : Fin b), x.val = i :: u.val := by
  rcases x with ⟨_ | ⟨i,s⟩,hs⟩
  · simp at hx
  · exact ⟨⟨s,Nat.le_of_succ_le hs⟩,i,rfl⟩

theorem sibling {x y u : Addr b h} {i j : Fin b}
    (a : x.val = i :: u.val) (c : y.val = j :: u.val) (lt : i < j) :
    x.val.reverse < y.val.reverse := by
  rw [a,c,List.reverse_cons,List.reverse_cons]
  generalize u.val.reverse = v
  induction v with
  | nil => exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel lt)
  | cons z v ih => simpa using ih

def extra (c : Bool) (x y : Addr b h) : Prop :=
  c = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
    i < j ∧ x.val = i :: s ∧ y.val = k :: j :: s
end Post

theorem covered [Finite W] {T : SimpleGraph W} (ht : T.IsTree) (a : ℕ) :
    NoLayers T a true := by
  classical
  let := Fintype.ofFinite W
  intro l
  let h := Fintype.card W
  let b := h+a+3
  obtain ⟨n,hn⟩ := place (T := T) a l b (h+1)
  refine ⟨0,n,?_⟩
  intro f e w c uni
  obtain ⟨t,p,bound,lt,lex,interval,earlier,earlier2,it,mem,eq,hom⟩ := hn f e w c uni
  have pick (x y) (ch : ∃ i, x.val = i :: y.val) :
      p x ∈ w.R (t x) (t y) ∧ f.dir e (p x) (p y) := by
    rw [eq x y ch]
    exact w.covered _ _ (lt x y ch) (bound y) (uni.1 _ _ (lt x y ch) (bound y)) _ (mem y)
  have hide (x y z) (ch : ∃ i, x.val = i :: y.val) (gt : t y < t z) :
      ¬ f.H.Adj (p x) (p z) :=
    w.avoid _ _ _ (lt x y ch) gt (bound z) _ (pick x y ch).1 _ (mem z)
  have inj : Function.Injective p := by
    intro x y hxy
    rcases lt_trichotomy (t x) (t y) with d|d|d
    · exact (Set.disjoint_left.mp (w.apart _ _ d (bound y)) (mem x) (hxy.symm ▸ mem y)).elim
    · exact it x y d
    · exact (Set.disjoint_left.mp (w.apart _ _ d (bound x)) (mem y) (hxy ▸ mem x)).elim
  have step (x y) (ch : ∃ i, y.val = i :: x.val) : f.dir (!e) (p x) (p y) :=
    (f.dir_symm e _ _).mpr (pick y x ch).2
  obtain ⟨_,cl⟩ := classify f (!e) p (by dsimp [b]; omega) (by dsimp [b]; omega)
    step (fun _ _ _ h => inj h) hom
  have check (x y v u : Addr b (h+1)) (cx : ∃ i, x.val = i :: u.val) (cy : ∃ i, y.val = i :: v.val)
      (cv : ∃ i, v.val = i :: u.val) (xv : t x < t v) :
      f.dir e (p y) (p x) ↔ c = true := by
    have len : x.val.length = v.val.length := by
      obtain ⟨i,hi⟩ := cx
      obtain ⟨j,hj⟩ := cv
      rw [hi,hj,List.length_cons,List.length_cons]
    have cmp := uni.2 _ _ _ _ (earlier y x v cy len xv) (lt y v cy)
      (lt v u cv) (bound u) _ (mem u)
    unfold Test at cmp
    rwa [← eq v u cv,← eq y v cy,← eq x u cx] at cmp
  have forward (x y : Addr b (h+1)) (dep : x.val.length + 1 = y.val.length)
      (edge : f.dir (!e) (p x) (p y)) :
      (∃ i, y.val = i :: x.val) ∨ Post.extra c x y := by
    obtain ⟨v,k,yk⟩ := Post.parent y (by omega)
    rw [yk,List.length_cons,Nat.succ.injEq] at dep
    have cy : ∃ i, y.val = i :: v.val := ⟨k,yk⟩
    have adj := (f.adj_iff_dir (!e) _ _).mpr (Or.inl edge)
    rcases lt_trichotomy (t x) (t v) with xv|xv|xv
    · have pos : 0 < x.val.length := by
        by_contra! zero
        have ex := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
        have ev := List.length_eq_zero_iff.mp (show v.val.length = 0 by omega)
        have : x = v := Subtype.ext (ex.trans ev.symm)
        exact xv.ne (congrArg t this)
      obtain ⟨u,i,xi⟩ := Post.parent x pos
      obtain ⟨z,j,vj⟩ := Post.parent v (by omega)
      have cx : ∃ i, x.val = i :: u.val := ⟨i,xi⟩
      have cv : ∃ j, v.val = j :: z.val := ⟨j,vj⟩
      have len : u.val.length = z.val.length := by
        simpa [xi,vj] using dep
      have eqp : u = z := by
        rcases lt_trichotomy (t v) (t u) with vu|vu|vu
        · exact interval _ _ _ _ cx cv len xv vu
        · have : v = u := it _ _ vu
          rw [← this,vj,List.length_cons] at len
          omega
        · exact (hide x u y cx (earlier2 y u v z cy cv len (vu.trans (lt v z cv))) adj).elim
      subst z
      have ij : i < j := by
        rcases lt_trichotomy i j with h|h|h
        · exact h
        · subst i
          exact (xv.ne (congrArg t (Subtype.ext (xi.trans vj.symm)))).elim
        · exact (xv.not_ge (lex v x dep.symm (Post.sibling vj xi h)).le).elim
      exact Or.inr ⟨(check x y v u cx cy cv xv).mp ((f.dir_symm e _ _).mp edge),
        i,j,k,u.val,ij,xi,by rw [yk,vj]⟩
    · exact Or.inl (by rw [it x v xv]; exact cy)
    · exact (hide _ _ _ cy xv adj.symm).elim
  have back (x y : Addr b (h+1)) (edge : (∃ i, y.val = i :: x.val) ∨ Post.extra c x y) :
      f.g.G.Adj (p x) (p y) := by
    apply f.arrowSub
    apply (f.adj_iff_dir e _ _).mpr
    apply Or.inr
    rcases edge with ch | ⟨hc,i,j,k,s,ij,xi,yk⟩
    · exact (pick y x ch).2
    have sv : (j::s).length ≤ h+1 := by
      have hy := y.property
      rw [yk] at hy
      exact Nat.le_of_succ_le hy
    let u : Addr b (h+1) := ⟨s,Nat.le_of_succ_le sv⟩
    let v : Addr b (h+1) := ⟨j::s,sv⟩
    have xv := lex x v (by simp [v,xi]) (Post.sibling (u := u) xi rfl ij)
    exact (check x y v u ⟨i,xi⟩ ⟨k,yk⟩ ⟨j,rfl⟩ xv).mpr hc
  apply f.free
  apply (universal ht (Fintype.equivFin W).toEmbedding).trans
  apply branch (show h < b by dsimp [b]; omega) p inj c
  intro x y
  constructor
  · intro adj
    rcases cl x y adj with ⟨d,r⟩|⟨d,r⟩
    · exact (forward x y d r).imp_right fun e => Or.inr (Or.inl e)
    · exact Or.inr ((forward y x d r).imp_right Or.inr)
  · rintro (ch|ch|ex|ex)
    · exact back x y (Or.inl ch)
    · exact (back y x (Or.inl ch)).symm
    · exact back x y (Or.inr ex)
    · exact (back y x (Or.inr ex)).symm

theorem profiles [Finite W] {T : SimpleGraph W} (ht : T.IsTree) (a : ℕ) : ProfileBound T a :=
  profile (short ht a) (fun c => by cases c; exact uncovered ht a; exact covered ht a)
end GS

/-! ### Upstream module `GSProof/VertexEnd.lean` -/

namespace GS
open _root_.SimpleGraph
namespace Layer
variable {d h : ℕ} {V A : Type} {G : SimpleGraph V}

theorem splitShade (P : Fin (2*d) → Prop) :
    ∃ b : Prop, ∃ e : Fin d ↪ Fin (2*d), ∀ i, P (e i) ↔ b := by
  classical
  have hl : d ≤ (Finset.univ.filter P).card ∨
      d ≤ (Finset.univ.filter (fun i => ¬ P i)).card := by
    have ht := Finset.univ.card_filter_add_card_filter_not P
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  rcases hl with hl|hl
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (Finset.univ.filter P) by simpa only [Fintype.card_fin,Fintype.card_coe] using hl)
    exact ⟨True,f.trans (Function.Embedding.subtype _),
      fun i => iff_true_intro (Finset.mem_filter.mp (f i).property).2⟩
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (Finset.univ.filter fun i => ¬ P i) by simpa only [Fintype.card_fin,Fintype.card_coe] using hl)
    exact ⟨False,f.trans (Function.Embedding.subtype _),
      fun i => iff_false_intro (Finset.mem_filter.mp (f i).property).2⟩

theorem thin (P : EndPt (2*d) h → Prop) :
    ∃ (f : Full d h ↪g Full (2*d) h) (b : Prop), ∀ z : EndPt d h,
      ∃ hz : (f z.val).val.length = h, P ⟨f z.val,hz⟩ ↔ b := by
  classical
  induction h with
  | zero =>
    let x : Addr (2*d) 0 := ⟨[],by simp⟩
    obtain ⟨f,hf⟩ := point (Full (2*d) 0) x d
    refine ⟨f,P ⟨x,rfl⟩,?_⟩
    intro z
    rw [hf]
    exact ⟨rfl,Iff.rfl⟩
  | succ h ih =>
    choose shade e he using fun x : EndPt (2*d) h =>
      splitShade (d := d) fun i => P ⟨child (x,i),child_depth _⟩
    obtain ⟨f,b,hf⟩ := ih shade
    choose depth agree using hf
    let f' : Full d h ↪g Full (2*d) (h+1) :=
      ⟨⟨fun x => up (f x),fun {x y} a => f.injective (Subtype.ext (congrArg (fun w : Addr (2*d) (h+1) => w.val) a))⟩,f.map_rel_iff⟩
    let t := fun z : EndPt d h => (⟨f z.val,depth z⟩ : EndPt (2*d) h)
    let a := fun z : EndPt d h × Fin d => (t z.1,e (t z.1) z.2)
    have inj : Function.Injective a := by
      rintro ⟨x,i⟩ ⟨y,j⟩ eq
      have hxy : x = y := Subtype.ext (f.injective (congrArg Subtype.val (congrArg Prod.fst eq)))
      subst y
      exact Prod.ext rfl ((e (t x)).injective (congrArg Prod.snd eq))
    have diff (x : Addr d h) (z : EndPt d h × Fin d) : f' x ≠ child (a z) := by
      intro hx
      have he := congrArg (fun v : Addr (2*d) (h+1) => v.val.length) hx
      change (f x).val.length = (child _).val.length at he
      rw [child_depth] at he
      have := (f x).property
      omega
    have att (x : Addr d h) (z : EndPt d h × Fin d) :
        (Full (2*d) (h+1)).Adj (f' x) (child (a z)) ↔ x = z.1.val :=
      (adj_up_child (f x) (a z)).trans f.injective.eq_iff
    obtain ⟨g,_,hg⟩ := graft f' (fun z => child (a z)) (child_inj.comp inj)
      diff att (fun _ _ => child_indep _ _)
    refine ⟨g,b,?_⟩
    intro x
    obtain ⟨z,hz⟩ := exact_depth x
    rw [hz,hg]
    exact ⟨child_depth _,(he (t z.1) z.2).trans (agree z.1)⟩

/-- Discard the root after adding two levels. -/
theorem dropRoot {L : V → Finset A} (x : Fin d) (p : Private G L d (h+1)) :
    Private G L d h := by
  obtain ⟨f,hf⟩ := p
  let a : Addr d h → Addr d (h+1) := fun z => ⟨z.val ++ [x],by simp [z.property]⟩
  have inj : Function.Injective a := fun _ _ e =>
    Subtype.ext (List.append_cancel_right (congrArg Subtype.val e))
  have rel : ∀ z w, (Full d (h+1)).Adj (a z) (a w) ↔ (Full d h).Adj z w := by
    intro z w
    change ((∃ i,z.val ++ [x] = (i :: w.val) ++ [x]) ∨
      (∃ i,w.val ++ [x] = (i :: z.val) ++ [x])) ↔ _
    simp only [List.append_cancel_right_eq]
    exact Iff.rfl
  let j : Full d h ↪g Full d (h+1) := ⟨⟨a,inj⟩,rel _ _⟩
  exact ⟨f.comp j,fun z hz w ne => hf (a z) (by simp [a,hz]) (a w) (inj.ne ne)⟩

/-- Choose one option at every site, in any order. Here each option carries
a list and the lists within a site are pairwise disjoint. -/
theorem chooseAll {I : Type} [Finite I] (L : V → Finset A)
    (pool : I → Finset V) (D : Finset A) (r : ℕ) (width : ∀ x, (L x).card ≤ r)
    (dis : ∀ i, ∀ x ∈ pool i, ∀ y ∈ pool i, x ≠ y → Disjoint (L x) (L y))
    (many : ∀ i, D.card + Nat.card I * r < (pool i).card) :
    ∃ f : I → V, (∀ i, f i ∈ pool i ∧ Disjoint (L (f i)) D) ∧
      ∀ i j, i ≠ j → Disjoint (L (f i)) (L (f j)) := by
  classical
  let := Fintype.ofFinite I
  by_cases h : Nonempty I
  · obtain ⟨i₀⟩ := h
    have aux (S : Finset I) :
        ∃ f : I → V, (∀ i ∈ S, f i ∈ pool i ∧ Disjoint (L (f i)) D) ∧
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L (f i)) (L (f j)) := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨a,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (many i₀))
        exact ⟨fun _ => a,by simp,by simp⟩
      | @insert i S hi ih =>
        obtain ⟨f,hf,pf⟩ := ih
        let E := S.biUnion (fun j => L (f j))
        have small : E.card ≤ Nat.card I * r := by
          apply Finset.card_biUnion_le.trans
          apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (f j))).trans
          simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right r (Finset.card_le_univ S)
        have room : (D ∪ E).card + 1 ≤ (pool i).card :=
          lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add_left small _)) (many i)
        obtain ⟨B,hB,hb,hD⟩ := avoidUsed L (pool i) (D ∪ E) (dis i) 1 room
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        obtain ⟨vd,ve⟩ := Finset.disjoint_union_right.mp (hD v hv)
        have vf (j : I) (hj : j ∈ S) : Disjoint (L v) (L (f j)) :=
          ve.mono_right (Finset.subset_biUnion_of_mem (fun j => L (f j)) hj)
        refine ⟨Function.update f i v,?_,?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl|h
          · rw [Function.update_self]; exact ⟨hB hv,vd⟩
          · rw [Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ h))]; exact hf _ h
        · intro j hj k hk ne
          rcases Finset.mem_insert.mp hj with rfl|hjs
          · rw [Function.update_self,Function.update_of_ne ne.symm]
            exact vf k ((Finset.mem_insert.mp hk).resolve_left ne.symm)
          have jn : j ≠ i := fun e => hi (e ▸ hjs)
          rw [Function.update_of_ne jn]
          rcases Finset.mem_insert.mp hk with rfl|hk
          · rw [Function.update_self]; exact (vf j hjs).symm
          · rw [Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]
            exact pf j hjs k hk ne
    obtain ⟨f,hf,pf⟩ := aux Finset.univ
    exact ⟨f,fun i => hf i (Finset.mem_univ _),fun i j => pf i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  · exact ⟨fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim⟩

noncomputable def Room (d h r : ℕ) := Nat.card (Addr d h) * r + Nat.card (EndPt d h × Fin d) * r

structure Frame (f : Full d h ↪g G) (S : EndPt d h → Set V) : Prop where
  outside : ∀ i, ∀ y ∈ S i, ∀ x, f x ≠ y
  contact : ∀ i, ∀ y ∈ S i, ∀ x, G.Adj (f x) y → x = i.val
  apart : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, x ≠ y ∧ ¬ G.Adj x y

def Green (G : SimpleGraph V) (L : V → Finset A) (m : ℕ) (x : V) (S : Set V) :=
  ∃ B : Finset V, m ≤ B.card ∧ (∀ y ∈ B, y ∈ S ∧ G.Adj x y) ∧
    ∀ y ∈ B, ∀ z ∈ B, y ≠ z → ¬ G.Adj y z ∧ Disjoint (L y) (L z)

theorem frameGraft (f : Full d h ↪g G) {S : EndPt d h → Set V} (frame : Frame f S)
    (y : EndPt d h → Fin d → V)
    (hits : ∀ i j, y i j ∈ S i ∧ G.Adj (f i.val) (y i j))
    (pair : ∀ i j k, j ≠ k → y i j ≠ y i k ∧ ¬ G.Adj (y i j) (y i k)) :
    ∃ f' : Full d (h+1) ↪g G, (∀ x, f' (up x) = f x) ∧ ∀ z, f' (child z) = y z.1 z.2 := by
  have diff (z w : EndPt d h × Fin d) (hne : z ≠ w) :
      y z.1 z.2 ≠ y w.1 w.2 ∧ ¬ G.Adj (y z.1 z.2) (y w.1 w.2) := by
    rcases z with ⟨i,j⟩
    rcases w with ⟨u,v⟩
    by_cases e : i = u
    · subst u; exact pair i j v (fun he => hne (Prod.ext rfl he))
    exact frame.apart i u e _ (hits i j).1 _ (hits u v).1
  apply graft f (fun z => y z.1 z.2)
  · exact fun z w e => by_contra fun hn => (diff z w hn).1 e
  · exact fun x z => frame.outside z.1 _ (hits _ _).1 x
  · exact fun x z => ⟨frame.contact _ _ (hits z.1 z.2).1 x,fun e => e.symm ▸ (hits z.1 z.2).2⟩
  · intro z w
    by_cases he : z = w
    · subst w; exact G.loopless.irrefl _
    exact (diff z w he).2

theorem completeGreen {S : EndPt d h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full d h ↪g G) (frame : Frame f S)
    (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : Room d h r < m) (green : ∀ i, Green G L m (f i.val) (S i)) :
    Private G L d (h+1) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  choose B many hits pair using green
  let D := Finset.univ.biUnion fun x => L (f x)
  have small : D.card ≤ Nat.card (Addr d h) * r := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (f j))).trans
    simp [Nat.card_eq_fintype_card]
  obtain ⟨g,hg,pg⟩ := chooseAll (I := EndPt d h × Fin d) L (fun z => B z.1) D r width
    (fun z x hx y hy he => (pair z.1 x hx y hy he).2)
    (fun z => lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right small _) room) (many z.1))
  have sep (i : EndPt d h) (j k : Fin d) (e : j ≠ k) : g (i,j) ≠ g (i,k) := by
    intro he
    obtain ⟨a,ha⟩ := ne (g (i,j))
    exact Finset.disjoint_left.mp (pg (i,j) (i,k) (fun h => e (congrArg Prod.snd h))) ha (he ▸ ha)
  obtain ⟨f',old,new⟩ := frameGraft f frame (fun i j => g (i,j))
    (fun i j => hits i _ (hg (i,j)).1)
    (fun i j k e => ⟨sep i j k e,(pair i _ (hg (i,j)).1 _ (hg (i,k)).1 (sep i j k e)).1⟩)
  refine ⟨f',?_⟩
  intro x hx y hne
  obtain ⟨z,hz⟩ := exact_depth (d := d) (h := h) ⟨x,hx⟩
  change x = child z at hz
  subst x
  rw [new]
  rcases split y with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [old]
    exact (hg z).2.mono_right (Finset.subset_biUnion_of_mem (fun j => L (f j)) (Finset.mem_univ w))
  · rw [new]; exact pg z w (fun e => hne (congrArg child e))

def Orange (G : SimpleGraph V) (L : V → Finset A) (m d : ℕ) (x : V) (S : Set V) :=
  ∃ (y : Fin d → V) (T : Fin d → Set V), (∀ j, y j ∈ S ∧ G.Adj x (y j)) ∧
    (∀ i j, i ≠ j → y i ≠ y j ∧ ¬ G.Adj (y i) (y j)) ∧
    (∀ i, Green G L m (y i) (T i)) ∧
    (∀ i, ∀ z ∈ T i, z ∈ S ∧ ¬ G.Adj x z ∧
      (∀ j, y j ≠ z ∧ (G.Adj (y j) z → j = i))) ∧
    (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a ≠ b ∧ ¬ G.Adj a b)

theorem completeOrange {S : EndPt d h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full d h ↪g G) (frame : Frame f S)
    (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : Room d (h+1) r < m) (orange : ∀ i, Orange G L m d (f i.val) (S i)) :
    Private G L d (h+2) := by
  classical
  choose y T hits pair green newInfo apart using orange
  obtain ⟨f',old,new⟩ := frameGraft f frame y hits pair
  choose a ha using (@exact_depth d h)
  have ai : Function.Injective a := fun u v e =>
    Subtype.ext ((ha u).trans ((congrArg child e).trans (ha v).symm))
  let S' := fun i : EndPt d (h+1) => T (a i).1 (a i).2
  have relation (i : EndPt d (h+1)) (w : EndPt d h × Fin d) (z : V) (hz : z ∈ S' i) :
      f' (child w) ≠ z ∧ (G.Adj (f' (child w)) z → child w = i.val) := by
    rw [new,ha i]
    have hz' := newInfo (a i).1 (a i).2 z hz
    by_cases e : w.1 = (a i).1
    · rw [e]
      exact ⟨(hz'.2.2 w.2).1,fun h => congrArg child (Prod.ext e ((hz'.2.2 w.2).2 h))⟩
    · have hp := frame.apart _ _ e _ (hits w.1 w.2).1 z hz'.1
      exact ⟨hp.1, fun h => (hp.2 h).elim⟩
  have frame' : Frame f' S' := by
    constructor
    · intro i z hz x
      rcases split x with ⟨u,rfl⟩|⟨w,rfl⟩
      · rw [old]
        exact frame.outside _ _ (newInfo _ _ z hz).1 u
      exact (relation i w z hz).1
    · intro i z hz x
      rcases split x with ⟨u,rfl⟩|⟨w,rfl⟩
      · rw [old]
        intro e
        have hz' := newInfo (a i).1 (a i).2 z hz
        exact (hz'.2.1 ((frame.contact _ _ hz'.1 _ e) ▸ e)).elim
      exact (relation i w z hz).2
    · intro i j hne x hx z hz
      by_cases he : (a i).1 = (a j).1
      · change x ∈ T (a i).1 (a i).2 at hx
        rw [he] at hx
        exact apart _ _ _ (fun e => hne (ai (Prod.ext he e))) _ hx _ hz
      · exact frame.apart _ _ he _ (newInfo _ _ x hx).1 _ (newInfo _ _ z hz).1
  refine completeGreen f' frame' width ne room ?_
  intro i
  rw [ha i,new]
  exact green _ _

theorem complete {S : EndPt (2*d) h → Set V} {L : V → Finset A} {r m : ℕ}
    (f : Full (2*d) h ↪g G) (frame : Frame f S)
    (hd : 2 ≤ d) (width : ∀ x, (L x).card ≤ r) (ne : ∀ x, (L x).Nonempty)
    (room : max (Room d h r) (Room d (h+1) r) < m)
    (eitherSide : ∀ i, Green G L m (f i.val) (S i) ∨ Orange G L m d (f i.val) (S i)) :
    Private G L d (h+1) := by
  classical
  obtain ⟨e,b,he⟩ := thin (fun i => Green G L m (f i.val) (S i))
  choose dep color using he
  let t := fun i : EndPt d h => (⟨e i.val,dep i⟩ : EndPt (2*d) h)
  have ti : Function.Injective t := fun _ _ eq =>
    Subtype.ext (e.injective (congrArg Subtype.val eq))
  have frame' : Frame (f.comp e) (S ∘ t) :=
    ⟨fun i y hy x => frame.outside _ y hy (e x),
     fun i y hy x had => e.injective (frame.contact (t i) y hy (e x) had),
     fun i j he => frame.apart (t i) (t j) (ti.ne he)⟩
  by_cases hb : b
  · exact completeGreen _ frame' width ne (lt_of_le_of_lt (le_max_left _ _) room)
      (fun i => (color i).mpr hb)
  · exact dropRoot ⟨0,by omega⟩ (completeOrange _ frame' width ne
      (lt_of_le_of_lt (le_max_right _ _) room)
      (fun i => (eitherSide (t i)).resolve_left (fun g => hb ((color i).mp g))))

/-- Individually disjoint bicliques, with the preassigned positions in the
blocks accounting for every contact with the row set. -/
structure Bricks {g : Graph} {r : ℕ} (p : Blocks g r) (L : g.V → Finset A)
    (m : ℕ) (S : p.B → Set g.V) : Prop where
  position : ∀ b i, p.pos (b,i) ∈ S b
  outside : ∀ b, ∀ x ∈ p.X, x ∉ S b
  marked : ∀ x ∈ p.X, ∀ b, ∀ y ∈ S b, g.G.Adj x y → b ∈ p.support x
  apart : ∀ b c, b ≠ c → ∀ x ∈ S b, ∀ y ∈ S c, x ≠ y ∧ ¬ g.G.Adj x y
  opposite : ∀ b, ∀ y ∈ S b, ∃ B : Finset g.V, 2*m ≤ B.card ∧
    (∀ z ∈ B, z ∈ S b ∧ g.G.Adj y z) ∧
    ∀ z ∈ B, ∀ w ∈ B, z ≠ w → ¬ g.G.Adj z w ∧ Disjoint (L z) (L w)

theorem brickColor {g : Graph} {r m : ℕ} {p : Blocks g r} {L : g.V → Finset A}
    {S : p.B → Set g.V} (br : Bricks p L m S) (x : g.V) (b : Fin d ↪ p.B)
    (touch : ∀ i, b i ∈ p.support x) :
    Green g.G L m x (⋃ i, S (b i)) ∨ Orange g.G L m d x (⋃ i, S (b i)) := by
  classical
  choose k hk using touch
  let y := fun i => p.pos (b i,k i)
  have ys (i) : y i ∈ S (b i) := br.position _ _
  choose B size side pair using fun i => br.opposite (b i) (y i) (ys i)
  let C := fun i => (B i).filter (g.G.Adj x)
  let D := fun i => (B i).filter (fun v => ¬ g.G.Adj x v)
  by_cases green : ∃ i, m ≤ (C i).card
  · obtain ⟨i,hi⟩ := green
    refine Or.inl ⟨C i,hi,?_,?_⟩
    · intro z hz
      obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hz
      exact ⟨Set.mem_iUnion.mpr ⟨i,(side i z hb).1⟩,ha⟩
    · exact fun z hz w hw => pair i z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1
  · push Not at green
    have count (i) : m ≤ (D i).card := by
      have add : (C i).card + (D i).card = (B i).card :=
        (B i).card_filter_add_card_filter_not (g.G.Adj x)
      have := size i
      have := green i
      omega
    have inside (i) (v) (hv : v ∈ D i) : v ∈ S (b i) :=
      (side i v (Finset.mem_filter.mp hv).1).1
    right
    refine ⟨y,fun i => ↑(D i),fun i => ⟨Set.mem_iUnion.mpr ⟨i,ys i⟩,hk i⟩,
      fun i j he => br.apart _ _ (b.injective.ne he) _ (ys i) _ (ys j),?_,?_,?_⟩
    · intro i
      exact ⟨D i,count i,fun v hv => ⟨hv,(side i v (Finset.mem_filter.mp hv).1).2⟩,
        fun z hz w hw => pair i z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1⟩
    · intro i v hv
      refine ⟨Set.mem_iUnion.mpr ⟨i,inside i v hv⟩,(Finset.mem_filter.mp hv).2,?_⟩
      intro j
      by_cases e : j = i
      · subst j; exact ⟨(side i v (Finset.mem_filter.mp hv).1).2.ne,fun _ => rfl⟩
      have hsep := br.apart _ _ (b.injective.ne e) _ (ys j) _ (inside i v hv)
      exact ⟨hsep.1,fun h => (hsep.2 h).elim⟩
    · exact fun i j he v hv w hw => br.apart _ _ (b.injective.ne he)
        v (inside i v hv) w (inside j w hw)

theorem fromBlocks {g : Graph} {r m t : ℕ} {p : Blocks g r} {L : g.V → Finset A}
    {S : p.B → Set g.V} (br : Bricks p L m S)
    (hd : 2 ≤ d) (width : ∀ x, (L x).card ≤ t) (ne : ∀ x, (L x).Nonempty)
    (room : max (Room d h t) (Room d (h+1) t) < m)
    (result : p.Result (2*d) h (Nat.card (Addr (2*d) h) + d)) :
    Private g.G L d (h+1) := by
  classical
  let := p.fin
  obtain ⟨k,f,verts,ends⟩ := result
  let used := {b | p.pos (b,k) ∈ Set.range f}
  have bound : used.ncard ≤ Nat.card (Addr (2*d) h) := by
    let v := fun b => p.pos (b,k)
    have vi : Function.Injective v := fun _ _ e => congrArg Prod.fst (p.pos.injective e)
    rw [← Set.ncard_image_of_injective used vi]
    exact (Set.ncard_le_ncard (show v '' used ⊆ Set.range f from by
      rintro _ ⟨b,hb,rfl⟩; exact hb)).trans (by
        rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp))
  let avail := fun i : EndPt (2*d) h =>
    p.kept (Set.range f ∩ p.X) (f i.val) \ used
  have enough (i : EndPt (2*d) h) : d ≤ (avail i).ncard := by
    let K := p.kept (Set.range f ∩ p.X) (f i.val)
    have big : Nat.card (Addr (2*d) h) + d < K.ncard :=
      lt_of_lt_of_le (ends _ i.property).2 (p.card _)
    have cover : K ⊆ avail i ∪ used := fun b hb => or_iff_not_imp_right.mpr fun hn => ⟨hb,hn⟩
    have small := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    omega
  have pick (i : EndPt (2*d) h) : ∃ v : Fin d ↪ p.B, ∀ j, v j ∈ avail i := by
    let := Fintype.ofFinite (avail i)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card (avail i) by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact enough i)
    exact ⟨e.trans (Function.Embedding.subtype _),fun j => (e j).property⟩
  choose b hb using pick
  let T := fun i => ⋃ j, S (b i j)
  have unused (i j c) (u) (e : f u = p.pos (c,k)) : c ≠ b i j := by
    rintro rfl
    exact (hb i j).2 ⟨u,e⟩
  have frame : Frame f T := by
    constructor
    · intro i y hy u e
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases verts u with hu|⟨c,hc⟩
      · exact br.outside _ _ hu (e.symm ▸ hj)
      · exact (br.apart _ _ (unused i j c u hc) _ (br.position c k) y hj).1 (hc.symm.trans e)
    · intro i y hy u e
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases verts u with hu|⟨c,hc⟩
      · exact by_contra fun ne => (hb i j).1.2 (f u) ⟨⟨u,rfl⟩,hu⟩ (f.injective.ne ne)
          (br.marked _ hu _ y hj e)
      · rw [hc] at e
        exact ((br.apart _ _ (unused i j c u hc) _ (br.position c k) y hj).2 e).elim
    · intro i j ne x hx y hy
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hy
      refine br.apart _ _ ?_ _ ha _ hc
      intro e
      apply (hb i a).1.2 (f j.val) ⟨⟨j.val,rfl⟩,(ends _ j.property).1⟩
        (f.injective.ne (fun hj => ne (Subtype.ext hj.symm)))
      exact e.symm ▸ (hb j c).1.1
  exact complete f frame hd width ne room
    (fun i => brickColor br _ (b i) (fun j => (hb i j).1.1))

theorem discardFew {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    {g : Graph} (hg : F g) {r : ℕ} (p : Blocks g r)
    (touch : ∀ x ∈ p.X, (p.support x).Nonempty) (n : ℕ) :
    χ g.G {x | x ∈ p.X ∧ (p.support x).ncard ≤ n} ≤ β (n*r) := by
  classical
  let := p.fin
  let U := Set.range p.pos
  refine le_trans (chi_mono _ ?_) (a.sparse g hg U (n*r))
  rintro x ⟨hx,hs⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,rfl⟩; exact p.outside v hx
  · obtain ⟨b,i,hi⟩ := touch _ hx
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨p.pos (b,i),⟨(b,i),rfl⟩,hi⟩
  · have inc : U ∩ g.G.neighborSet x ⊆ p.pos '' (p.support x ×ˢ Set.univ) := by
      rintro _ ⟨⟨⟨b,i⟩,rfl⟩,ha⟩
      exact ⟨(b,i),⟨⟨i,ha⟩,trivial⟩,rfl⟩
    apply (Set.ncard_le_ncard inc).trans
    apply (Set.ncard_image_le (Set.toFinite _)).trans
    simpa [Set.ncard_prod] using Nat.mul_le_mul_right r hs

theorem regularExtension {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    {r σ t m : ℕ} (hd : 2 ≤ d) (hr : 0 < r)
    (room : max (Room d h t) (Room d (h+1) t) < m) (cov : Cover F h) :
    ∃ N : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ x, (L x).Nonempty) → ∀ p : Blocks g r, p.Regular σ (fun n => n+1) →
    (∀ U, p.ρ U = U.ncard) → (∀ x ∈ p.X, (p.support x).Nonempty) →
    N < χ g.G p.X → ∀ S, Bricks p L m S → Private g.G L d (h+1) := by
  classical
  obtain ⟨n,hn⟩ := cov (2*d) (by omega) r hr σ (Nat.card (Addr (2*d) h)+d) (fun n => n+1)
  refine ⟨n + β (n*r),?_⟩
  intro g hg A L width ne p reg cnt touch many S br
  let Y := {x | x ∈ p.X ∧ n < (p.support x).ncard}
  let Z := {x | x ∈ p.X ∧ (p.support x).ncard ≤ n}
  have large : n < χ g.G Y := by
    have inc : p.X ⊆ Y ∪ Z := fun x hx => (lt_or_ge n (p.support x).ncard).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have small : χ g.G Z ≤ β (n*r) := discardFew a hg p touch n
    have := (chi_mono g.G inc).trans (chi_union g.G Y Z)
    omega
  let q : Blocks g r := {p with X := Y, outside := fun v h => p.outside v h.1}
  have qr : q.Regular σ (fun n => n+1) := by
    refine ⟨?_,?_,reg.2.2⟩
    · intro x hx
      apply le_trans _ (reg.1 x hx.1)
      exact chi_mono g.G fun y hy => ⟨hy.1.1,hy.2⟩
    · intro D i
      apply le_trans _ (reg.2.1 D i)
      exact chi_mono g.G fun y hy =>
        ⟨⟨hy.1.1.1,hy.1.2⟩,fun h => hy.2 ⟨hy.1.1,h.2⟩⟩
  have qb : Bricks q L m S :=
    ⟨br.position,fun b _ hx => br.outside b _ hx.1, fun x hx => br.marked x hx.1,
      br.apart,br.opposite⟩
  exact fromBlocks qb hd width ne room (hn g hg q qr large fun x hx => by
    change n < p.ρ (p.support x); rw [cnt]; exact hx.2)

/-- Remaining configuration selection task on pages 4–5. For an unbounded
family of bad instances, find anticomplete blocks and rows satisfying (1).
Their parameters are uniform across instances. -/
def BlockSelection (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∀ (g : ℕ → Graph) (A : ℕ → Type)
    (L : ∀ n, (g n).V → Finset (A n)), (∀ n, F (g n)) →
    (∀ n, n < χ (g n).G Set.univ) → (∀ n x, (L n x).card ≤ t) →
    (∀ n x, (L n x).Nonempty) → (∀ n a, χ (g n).G {x | a ∈ L n x} ≤ b) →
    (∀ n, ¬ Private (g n).G (L n) d (h+1)) →
    ∃ r σ : ℕ, 0 < r ∧ ∀ N : ℕ, ∃ n, ∃ p : Blocks (g n) r,
      p.Regular σ (fun k => k+1) ∧ (∀ U, p.ρ U = U.ncard) ∧
      (∀ x ∈ p.X, (p.support x).Nonempty) ∧ N < χ (g n).G p.X ∧
      ∃ S, Bricks p (L n) m S

theorem vertexStep {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    (sel : BlockSelection F h) (cov : Cover F h) : Vertex F (h+1) := by
  classical
  intro d hd t b
  by_contra! fail
  choose g hg large A L w tr no using fail
  let m := max (Room d h (t+1)) (Room d (h+1) (t+1)) + 1
  let J := fun n => named (L n)
  have width (n) := namedWidth (L n) (w n)
  have ne (n x) : (J n x).Nonempty := ⟨Sum.inr x,by simp [J,named]⟩
  have no' (n) : ¬ Private (g n).G (J n) d (h+1) := fun p => no n (forgetNames _ _ p)
  obtain ⟨r,σ,hr,big⟩ := sel d hd (t+1) (b+1) m g _ J hg large width ne
    (fun n => namedTrace _ _ (tr n)) no'
  obtain ⟨N,hN⟩ := regularExtension (m:=m) (t:=t+1) (σ:=σ) a hd hr (Nat.lt_succ_self _) cov
  obtain ⟨n,p,reg,cnt,touch,many,S,br⟩ := big N
  exact no' n (hN _ (hg n) _ (width n) (ne n) p reg cnt touch many S br)

end Layer
end GS

/-! ### Upstream module `GSProof/Sampling.lean` -/

namespace GS
open _root_.SimpleGraph
namespace Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}

/-- Closed-neighbourhood incidence. -/
def Near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

theorem near_indep {C : Finset V} (hc : G.IsIndepSet C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (h : Near G x y) : x = y := by
  rcases h with h | h
  · exact h
  · exact ((G.isIndepSet_iff.mp hc) hx hy h.ne h).elim

def Realizes (G : SimpleGraph V) (A C : Finset V) : Prop :=
  ∀ D : Finset V, D ⊆ C → ∃ x ∈ A, ∀ y ∈ C, Near G x y ↔ y ∈ D

/-- A fully shattered independent set with independent representatives
contains every target tree of the indicated size. Two tags (one shared
and one private) also handle a one-vertex tree. -/
theorem embed_of_realizes [Fintype W] (ht : T.IsTree) {A C : Finset V}
    (ha : G.IsIndepSet A) (hc : G.IsIndepSet C) (real : Realizes G A C)
    (card : C.card = Fintype.card W + (Fintype.card W + 1)) : T ⊴ G := by
  classical
  let lab : (W ⊕ (W ⊕ Unit)) ≃ C := Fintype.equivOfCardEq (by simp [card])
  let f := fun i => (lab i).val
  have inj : Function.Injective f := fun i j he => lab.injective (Subtype.ext he)
  let p := fun w : W => f (.inl w)
  let q := fun w : W => f (.inr (.inl w))
  let z := f (.inr (.inr ()))
  have pm (w) : p w ∈ C := (lab _).property
  have qm (w) : q w ∈ C := (lab _).property
  have zm : z ∈ C := (lab _).property
  have pi : Function.Injective p := fun _ _ he => Sum.inl.inj (inj he)
  have qi : Function.Injective q := fun _ _ he => Sum.inl.inj (Sum.inr.inj (inj he))
  have pq (u v) : p u ≠ q v := fun e => by cases inj e
  have pz (u) : p u ≠ z := fun e => by cases inj e
  have qz (u) : q u ≠ z := fun e => by cases Sum.inr.inj (inj e)
  let D := fun w => C.filter fun y => y = z ∨ y = q w ∨ ∃ u, y = p u ∧ T.Adj w u
  choose r rm rh using fun w => real (D w) (Finset.filter_subset _ _)
  have rz (w) : Near G (r w) z := (rh w _ zm).mpr (Finset.mem_filter.mpr ⟨zm,Or.inl rfl⟩)
  have rq (w) : Near G (r w) (q w) :=
    (rh w _ (qm _)).mpr (Finset.mem_filter.mpr ⟨qm _,Or.inr (Or.inl rfl)⟩)
  have out (w) : r w ∉ C := fun hr => qz w ((near_indep hc hr (qm _) (rq w)).symm.trans
    (near_indep hc hr zm (rz w)))
  have ri : Function.Injective r := by
    intro u v h
    have e := rq u
    rw [h] at e
    rcases (Finset.mem_filter.mp ((rh v _ (qm _)).mp e)).2 with e|e|⟨j,e,_⟩
    · exact (qz u e).elim
    · exact qi e
    · exact (pq j u e.symm).elim
  have cross (u v) : r u ≠ p v := fun e => out u (e.symm ▸ pm v)
  have adj (u v) : G.Adj (r u) (p v) ↔ T.Adj u v := by
    constructor
    · intro h
      rcases (Finset.mem_filter.mp ((rh u _ (pm v)).mp (Or.inr h))).2 with e|e|⟨j,e,hj⟩
      · exact (pz _ e).elim
      · exact (pq _ _ e).elim
      · exact (pi e).symm ▸ hj
    · intro h
      exact ((rh u _ (pm v)).mpr (Finset.mem_filter.mpr
        ⟨pm v,Or.inr (Or.inr ⟨v,rfl,h⟩)⟩)).resolve_left (cross _ _)
  let c := ht.coloringTwo
  let g := fun w => if c w = 0 then p w else r w
  have gi : Function.Injective g := by
    intro u v eq
    unfold g at eq
    split at eq <;> split at eq
    · exact pi eq
    · exact (cross _ _ eq.symm).elim
    · exact (cross _ _ eq).elim
    · exact ri eq
  refine ⟨⟨⟨g,gi⟩,?_⟩⟩
  intro u v
  change G.Adj (g u) (g v) ↔ T.Adj u v
  unfold g
  split <;> split
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp hc) (pm _) (pm _) h.ne h)
      (fun h => c.valid h (by omega))
  · rw [G.adj_comm, adj, T.adj_comm]
  · exact adj _ _
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp ha) (rm _) (rm _) h.ne h)
      (fun h => c.valid h (by omega))

noncomputable def mass (C : Finset V) (π : V → ℕ) (S : Set V) : ℕ := by
  classical
  exact ∑ x ∈ C.filter (· ∈ S), π x

def region (G : SimpleGraph V) (P Q : Finset V) : Set V :=
  {x | (∀ v ∈ P, Near G v x) ∧ (∀ v ∈ Q, ¬ Near G v x)}

def Sampler (G : SimpleGraph V) (C : Finset V) (w : Set V → ℕ) (N n l : ℕ) : Prop :=
  ∃ π : V → ℕ, 0 < mass C π Set.univ ∧
    (∀ (P Q : Finset V), P.card + Q.card ≤ N+1 →
      mass C π Set.univ ≤ n * mass C π (region G P Q) →
      w C < (2*l)*w ((C : Set V) ∩ region G P Q)) ∧
    ∃ D : Finset V, D.card ≤ l ∧ ∀ v : V,
      mass C π Set.univ ≤ n * mass C π {x | Near G v x} → ∃ x ∈ D, Near G v x

/- The two Ramsey applications can be put either side of the Sauer bound.
First restrict the *centres* to an independent set. Every shattered set of
points now has bounded independence number. This yields an explicit estimate
without needing an asymptotic comparison of exponentials and polynomials. -/
noncomputable def trace (G : SimpleGraph V) (X : Finset V) (v : V) : Finset V := by
  classical
  exact X.filter (Near G v)

def sauer (m D : ℕ) := ∑ i ∈ Finset.range D, m.choose i
def dimBound (k N : ℕ) := (k+(N+N)).choose k
def growth (k N m : ℕ) := (k+sauer m (dimBound k N)).choose k

theorem independentTraces [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (X A : Finset V) (ha : G.IsIndepSet A) :
    (A.image (trace G X)).card ≤ sauer X.card (dimBound k (Fintype.card W)) := by
  classical
  let B := A.image (trace G X)
  let D := dimBound k (Fintype.card W)
  have small (S : Finset V) (hs : B.Shatters S) : S.card < D := by
    by_contra! h
    rcases ramsey G S k (Fintype.card W + Fintype.card W) h with ⟨K,_,hK⟩ | ⟨C,sub,card,hc⟩
    · exact (clique_iff G k).mp hk K hK
    have hc' := Finset.Shatters.mono_right sub hs
    apply free
    refine embed_of_realizes ht ha hc ?_ (by omega)
    intro Z hz
    obtain ⟨U,hu,he⟩ := hc' hz
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨U,hu,hsub⟩ := hc'.exists_superset
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨a,ha',?_⟩
    intro y hy
    have hx : y ∈ X := (Finset.filter_subset _ X) (hsub hy)
    rw [← he, Finset.mem_inter, trace, Finset.mem_filter]
    simp [hx,hy]
  have occ : B.shatterer ⊆ (Finset.range D).biUnion (fun i => X.powersetCard i) := by
    intro S hs
    have sh := Finset.mem_shatterer.mp hs
    obtain ⟨U,hu,hsub⟩ := sh.exists_superset
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (small S sh),
      Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.filter_subset _ _),rfl⟩⟩
  exact B.card_le_card_shatterer.trans ((Finset.card_le_card occ).trans
    (Finset.card_biUnion_le.trans (by simp [sauer,D])))

theorem reps {α β : Type} [DecidableEq β] (X : Finset α) (f : α → β) :
    ∃ S ⊆ X, S.card = (X.image f).card ∧ Set.InjOn f S := by
  classical
  let R := X.image f
  have pr (b : R) : ∃ a ∈ X, f a = b := Finset.mem_image.mp b.property
  choose g hg pe using pr
  have inj : Function.Injective g := fun i j e =>
    Subtype.ext ((pe i).symm.trans ((congrArg f e).trans (pe j)))
  refine ⟨Finset.univ.image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg b
  · rw [Finset.card_image_of_injective _ inj]
    simp [R]
  · intro x hx y hy eq
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
    rw [pe,pe] at eq
    exact congrArg g (Subtype.ext eq)

theorem traceBound [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k) (X A : Finset V) :
    (A.image (trace G X)).card < growth k (Fintype.card W) X.card := by
  classical
  obtain ⟨S,_,card,inj⟩ := reps A (trace G X)
  by_contra! ge
  rw [← card] at ge
  rcases ramsey G S k (sauer X.card (dimBound k (Fintype.card W))) ge with
    ⟨K,_,hK⟩ | ⟨Y,sub,cy,hy⟩
  · exact (clique_iff G k).mp hk K hK
  · have le := independentTraces ht free hk X Y hy
    rw [Finset.card_image_iff.mpr (inj.mono (Finset.coe_subset.mpr sub))] at le
    omega

section Weights
variable {A : Type}

/-- Unnormalised integer weights for a finite incidence matrix. -/
theorem mass_expand (C : Finset V) (f : V → ℕ) (S : Set V) [DecidablePred (· ∈ S)] :
    mass C f S = ∑ x ∈ C, if x ∈ S then f x else 0 := by
  classical
  unfold mass
  convert Finset.sum_filter (s:=C) (fun x => x ∈ S) f using 1
  congr 2

theorem total (C : Finset V) (f : V → ℕ) :
    mass C f Set.univ = ∑ x ∈ C, f x := by
  classical
  simp [mass]

theorem lowerPow (a t : ℕ) : (a+t) * a^t ≤ a * (a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ,← Nat.mul_assoc a]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    rw [← Nat.mul_assoc, mul_right_comm _ (a^t) a, mul_right_comm _ (a^t) (a+1)]
    apply Nat.mul_le_mul_right
    rw [← Nat.add_assoc,Nat.add_mul,one_mul,Nat.mul_add,mul_one]
    omega

theorem contraction {n : ℕ} (hn : 0 < n) (j : ℕ) :
    2^j * (2*n-1)^(2*n*j) ≤ (2*n)^(2*n*j) := by
  have h := lowerPow (2*n-1) (2*n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n)] at h
  have b : 2 * (2*n-1)^(2*n) ≤ (2*n)^(2*n) := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < 2*n - 1)
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) h
  rw [pow_mul _ (2*n) j,pow_mul _ (2*n) j,← mul_pow]
  exact Nat.pow_le_pow_left b j

/-- Integer version of the minimax step on page 22. Reweight every missed
point by a factor of two and leave hit points unchanged. -/
theorem game (C : Finset V) (hc : C.Nonempty) (F : Finset A) (R : A → Set V)
    {n : ℕ} (hn : 0 < n)
    (hit : ∀ π : V → ℕ, 0 < mass C π Set.univ →
      ∃ a ∈ F, mass C π Set.univ ≤ n * mass C π (R a)) :
    ∃ f : A → ℕ, 0 < mass F f Set.univ ∧
      ∀ x ∈ C, mass F f Set.univ ≤ (4*n)*mass F f {a | x ∈ R a} := by
  classical
  let H := fun (f : A → ℕ) x => mass F f {a | x ∈ R a}
  let W := fun t (f : A → ℕ) x => 2^(t-H f x)
  have rounds (t : ℕ) : ∃ f : A → ℕ, mass F f Set.univ = t ∧
      n^t * mass C (W t f) Set.univ ≤ (2*n-1)^t * C.card := by
    induction t with
    | zero =>
      refine ⟨fun _ => 0, by simp [mass],?_⟩
      simp [W,total]
    | succ t ih =>
      obtain ⟨f,hs,hw⟩ := ih
      have hp : 0 < mass C (W t f) Set.univ := by
        rw [total]
        exact Finset.sum_pos (fun x _ => Nat.pow_pos (by decide)) hc
      obtain ⟨a,ha,hh⟩ := hit _ hp
      let g := fun i => f i + (if i = a then 1 else 0)
      have update (S : Set A) : mass F g S = mass F f S + if a ∈ S then 1 else 0 := by
        simp [mass,g,Finset.sum_add_distrib,ha]
      refine ⟨g,by rw [update,hs]; simp,?_⟩
      have eq : mass C (W (t+1) g) Set.univ + mass C (W t f) (R a) =
          2 * mass C (W t f) Set.univ := by
        rw [total,total,mass_expand,← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hle : H f x ≤ t := by
          rw [← hs,total]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h' : H g x = H f x + if x ∈ R a then 1 else 0 := update _
        unfold W
        rw [h']
        by_cases ha' : x ∈ R a
        · simp [ha',two_mul]
        · simp [ha',show t+1-H f x = (t-H f x)+1 by omega,pow_succ,mul_comm]
      have le : n * mass C (W (t+1) g) Set.univ ≤ (2*n-1) * mass C (W t f) Set.univ := by
        have e := congrArg (n * ·) eq
        rw [Nat.mul_add, ← Nat.mul_assoc,n.mul_comm 2] at e
        rw [Nat.sub_mul,one_mul]
        omega
      rw [pow_succ,pow_succ,Nat.mul_assoc,mul_right_comm (_^_) _ _]
      exact le_trans (Nat.mul_le_mul_left _ le) (by
        rw [mul_left_comm, mul_comm (2*n-1)]
        exact Nat.mul_le_mul_right _ hw)
  let j := 2*C.card
  let t := 2*n*j
  obtain ⟨f,hs,hw⟩ := rounds t
  have pc := Finset.card_pos.mpr hc
  refine ⟨f,by rw [hs]; unfold t j; exact Nat.mul_pos (by omega) (by omega),?_⟩
  intro x hx
  rw [hs]
  change t ≤ 4*n * H f x
  suffices C.card ≤ H f x by
    rw [show t = 4*n*C.card by unfold t j; ac_rfl]
    exact Nat.mul_le_mul_left _ this
  by_contra! lt
  have ws : W t f x ≤ mass C (W t f) Set.univ := by
    rw [total]
    exact Finset.single_le_sum (f := W t f) (fun y _ => Nat.zero_le _) hx
  have le : 2^j * W t f x ≤ 2^t * C.card := by
    apply le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^t)
    rw [mul_left_comm,← Nat.mul_assoc (n^t),← mul_pow,n.mul_comm 2]
    refine le_trans (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ ws).trans hw)) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (contraction hn j)
  have pl : C.card < 2^C.card := Nat.lt_two_pow_self
  have bad := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left pl (by exact Nat.pow_pos (by decide) : 0 < 2^t))
    (show 2^t * 2^C.card ≤ 2^j * W t f x by
      unfold W
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  exact bad.not_ge le
end Weights

/-- The finite ε-net theorem specialized to integer weights and to the
explicit growth bound needed on the two incidence systems. -/
def NetBound (k N m l : ℕ) : Prop :=
  ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (r : Y → X → Prop) [∀ y, DecidablePred (r y)],
    (∀ S ⊆ A, (B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card)) →
    ∀ f : X → ℕ, 0 < mass A f Set.univ →
    ∃ D ⊆ A, D.card ≤ l ∧ ∀ y ∈ B, mass A f Set.univ ≤ m * mass A f {x | r y x} →
      ∃ x ∈ D, r y x

def EpsilonNet : Prop := ∀ k N m : ℕ, 0 < m → ∃ l : ℕ, 0 < l ∧ NetBound k N m l

theorem growth_mono (k N : ℕ) : Monotone (growth k N) := by
  intro a b h
  exact Nat.choose_le_choose k (Nat.add_le_add_left (Finset.sum_le_sum
    fun i _ => Nat.choose_le_choose i h) k)

abbrev Tests (V : Type) := Finset V × Finset V

def dual (G : SimpleGraph V) (x : V) (i : Tests V) := x ∈ region G i.1 i.2

theorem dualTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (C : Finset V) (S : Finset (Tests V))
    (size : ∀ i ∈ S, i.1.card + i.2.card ≤ Fintype.card W+1)
    [∀ x, DecidablePred (dual G x)] :
    (C.image (fun y => S.filter (dual G y))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*S.card) := by
  classical
  let X := S.biUnion fun i => i.1 ∪ i.2
  have small : X.card ≤ (Fintype.card W + 1) * S.card := by
    apply Finset.card_biUnion_le.trans
    rw [mul_comm]
    simpa using Finset.sum_le_card_nsmul S (fun i => (i.1 ∪ i.2).card)
      (Fintype.card W+1) (fun i hi => (Finset.card_union_le _ _).trans (size i hi))
  obtain ⟨A,sub,hc,inj⟩ := reps C fun y => S.filter (dual G y)
  have hi : Set.InjOn (trace G X) A := by
    intro x hx y hy eq
    apply inj hx hy
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun h => ?_
    have test (v) (hv : v ∈ i.1 ∨ v ∈ i.2) : Near G v x ↔ Near G v y := by
      have vin : v ∈ X := Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_union.mpr hv⟩
      have iff : v ∈ trace G X x ↔ v ∈ trace G X y := by rw [eq]
      simp only [trace,Finset.mem_filter,vin,true_and] at iff
      simpa only [Near,eq_comm,G.adj_comm] using iff
    unfold dual region
    simp only [Set.mem_ofPred_eq]
    exact and_congr (forall_congr' fun v => forall_congr' fun hv => test v (Or.inl hv))
      (forall_congr' fun v => forall_congr' fun hv => not_congr (test v (Or.inr hv)))
  rw [← hc,← Finset.card_image_iff.mpr hi]
  exact lt_of_lt_of_le (traceBound ht free hk X A) (growth_mono _ _ small)

theorem primalTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (A X : Finset V) [∀ v, DecidablePred (Near G v)] :
    (A.image (fun v => X.filter (Near G v))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*X.card) := by
  have eq : (fun v => X.filter (Near G v)) = trace G X := by
    funext v
    unfold trace
    congr
  rw [eq]
  exact lt_of_lt_of_le (traceBound ht free hk X A)
    (growth_mono _ _ (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _))

theorem cover_cost {I : Type} (C : Finset V) (D : Finset I) (R : I → Set V)
    (w : Set V → ℕ) (zero : w ∅ = 0) (mono : Monotone w)
    (sub : ∀ S T, w (S ∪ T) ≤ w S + w T)
    (cover : ∀ x ∈ C, ∃ i ∈ D, x ∈ R i) :
    w C ≤ ∑ i ∈ D, w ((C : Set V) ∩ R i) := by
  classical
  let U := fun (S : Finset I) => {x | x ∈ C ∧ ∃ i ∈ S, x ∈ R i}
  have le (S : Finset I) : w (U S) ≤ ∑ i ∈ S, w ((C : Set V) ∩ R i) := by
    induction S using Finset.induction_on with
    | empty => simp [U,zero]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      refine (mono (show U (insert i S) ⊆ ((C : Set V) ∩ R i) ∪ U S from ?_)).trans
        ((sub _ _).trans (Nat.add_le_add_left ih _))
      rintro x ⟨hx,j,hj,h⟩
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,j,h',h⟩
  exact (mono (show (C : Set V) ⊆ U D from fun x h => ⟨h,cover x h⟩)).trans (le D)

/-- Lemma 19 conditional only on the ε-net theorem. Integer data suffice
for thresholds 1/n. The proof loses a factor 4 in dual net density. -/
theorem lemma19 [Fintype W] (ht : T.IsTree) (k n : ℕ) (hn : 0 < n)
    (net : EpsilonNet) :
    ∃ l : ℕ, 0 < l ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬ T ⊴ G →
      G.cliqueNum ≤ k → ∀ (C : Finset V) (w : Set V → ℕ),
      w ∅ = 0 → Monotone w → (∀ S U, w (S ∪ U) ≤ w S + w U) →
      0 < w C → Sampler G C w (Fintype.card W) n l := by
  classical
  obtain ⟨l,hl,hit⟩ := net k (Fintype.card W) (4*n) (by omega)
  refine ⟨l,hl,?_⟩
  intro V _ G free hk C w zero mono sub pos
  let := Fintype.ofFinite V
  let small := fun i : Tests V =>
    i.1.card + i.2.card ≤ Fintype.card W + 1 ∧
      2*l*w ((C : Set V) ∩ region G i.1 i.2) ≤ w C
  let F := Finset.univ.filter small
  let R := fun i : Tests V => region G i.1 i.2
  have witness : ∃ π : V → ℕ, 0 < mass C π Set.univ ∧
      ∀ i ∈ F, n * mass C π (R i) < mass C π Set.univ := by
    by_contra! fail
    have nonempty : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      simp [zero] at pos)
    obtain ⟨f,hf,hfreq⟩ := game C nonempty F R hn fail
    obtain ⟨D,hD,hd,hmeet⟩ := hit F C (dual G)
      (fun S hS => dualTrace ht free hk C S
        (fun i hi => (Finset.mem_filter.mp (hS hi)).2.1)) f hf
    have cost := cover_cost C D R w zero mono sub (fun x hx => hmeet x hx (hfreq x hx))
    have upper : 2*l*w C ≤ l*w C := by
      apply (Nat.mul_le_mul_left (2*l) cost).trans
      rw [Finset.mul_sum]
      have le : ∀ i ∈ D, 2*l*w ((C : Set V) ∩ R i) ≤ w C :=
        fun i hi => (Finset.mem_filter.mp (hD hi)).2.2
      apply (Finset.sum_le_card_nsmul _ _ _ le).trans
      simpa using Nat.mul_le_mul_right (w C) hd
    rw [Nat.mul_assoc] at upper
    have := Nat.mul_pos hl pos
    omega
  obtain ⟨π,hπ,hs⟩ := witness
  refine ⟨π,hπ,?_,?_⟩
  · intro P Q hsize hm
    by_contra! le
    exact hm.not_gt (hs (P,Q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsize,le⟩))
  · obtain ⟨D,_,hd,hmeet⟩ := hit C Finset.univ (Near G)
      (fun X _ => primalTrace ht free hk _ X) π hπ
    exact ⟨D,hd,fun v hv => hmeet v (Finset.mem_univ _) (hv.trans
      (Nat.mul_le_mul_right _ (by omega : n ≤ 4*n)))⟩

/- A finite ε-net theorem. Double sample using integer weights and pairs.
For a test missed by the first sample we score 2^h with h hits in the
second. Its expected score grows exponentially. Summing the score over
the swaps in each pair costs at most 2^l for each distinct trace. -/
namespace Net
variable {X Y : Type}

def wt (A : Finset X) (f : X → ℕ) (p : X → ℕ) := ∑ x ∈ A, f x * p x

def avg (A : Finset X) (f : X → ℕ) : ℕ → (List X → List X → ℕ) → ℕ
  | 0, p => p [] []
  | l+1, p => wt A f fun x => wt A f fun y => avg A f l fun u v => p (x::u) (y::v)

def flip : List X → List X → (List X → List X → ℕ) → ℕ
  | x::u, y::v, p =>
    flip u v (fun i j => p (x::i) (y::j)) + flip u v (fun i j => p (y::i) (x::j))
  | _, _, p => p [] []

variable (A : Finset X) (f : X → ℕ)

theorem wt_add (p q : X → ℕ) :
    wt A f (fun x => p x + q x) = wt A f p + wt A f q := by
  simp [wt,mul_add,Finset.sum_add_distrib]

theorem wt_mul (p : X → ℕ) (b : ℕ) :
    wt A f (fun x => b * p x) = b * wt A f p := by
  unfold wt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by dsimp; ac_rfl

theorem wt_const (b : ℕ) : wt A f (fun _ => b) = mass A f Set.univ * b := by
  rw [total,Finset.sum_mul]; rfl

theorem wt_mono (p q : X → ℕ) (hp : ∀ x ∈ A, p x ≤ q x) :
    wt A f p ≤ wt A f q :=
  Finset.sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hp x hx)

theorem wt_comm (p : X → X → ℕ) :
    wt A f (fun x => wt A f (p x)) = wt A f (fun y => wt A f fun x => p x y) := by
  unfold wt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem avg_wt (l : ℕ) (p : X → List X → List X → ℕ) :
    avg A f l (fun u v => wt A f fun x => p x u v) =
      wt A f (fun x => avg A f l (p x)) := by
  induction l generalizing p with
  | zero => rfl
  | succ l ih =>
    simp only [avg,ih]
    rw [wt_comm A f (fun x y => wt A f fun z => avg A f l fun u v => p x (y::u) (z::v))]
    apply congrArg (wt A f)
    funext y
    exact wt_comm _ _ _

theorem avg_add (l : ℕ) (p q : List X → List X → ℕ) :
    avg A f l (fun u v => p u v + q u v) = avg A f l p + avg A f l q := by
  induction l generalizing p q with
  | zero => rfl
  | succ l ih => simp only [avg,ih,wt_add]

theorem exchange (l : ℕ) (p : List X → List X → ℕ) :
    avg A f l (fun u v => flip u v p) = 2^l * avg A f l p := by
  induction l generalizing p with
  | zero => simp [avg,flip]
  | succ l ih =>
    simp only [avg,flip,avg_add,ih,wt_add,wt_mul]
    let q := fun x y => avg A f l fun u v => p (x::u) (y::v)
    rw [← wt_comm A f q,pow_succ,mul_assoc, two_mul,Nat.mul_add]

theorem avg_le (l b : ℕ) (p : List X → List X → ℕ)
    (h : ∀ u v, List.length u = l → List.length v = l →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → p u v ≤ b) :
    avg A f l p ≤ (mass A f Set.univ)^(2*l) * b := by
  induction l generalizing p with
  | zero => simpa [avg] using h [] [] rfl rfl (by simp) (by simp)
  | succ l ih =>
    rw [avg, Nat.mul_succ, pow_add,pow_two, mul_comm (_^_),mul_assoc,mul_assoc,
      ← wt_const, ← wt_const]
    apply wt_mono
    intro x hx
    apply wt_mono
    intro y hy
    apply ih
    exact fun u v hu hv au av => h _ _ (by simp [hu]) (by simp [hv]) (by simp [hx]; exact au)
      (by simp [hy]; exact av)

def reward (r : X → Prop) [DecidablePred r] : List X → ℕ
  | [] => 1
  | x::u => (if r x then 2 else 1) * reward r u

theorem wt_reward (r : X → Prop) [DecidablePred r] (v : List X) :
    wt A f (fun y => reward r (y::v)) =
    (mass A f Set.univ + mass A f {y | r y}) * reward r v := by
  rw [total,mass_expand,← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r y <;> simp [reward,h,mul_add,add_mul,two_mul]

theorem avg_low {m l : ℕ} (p : List X → List X → ℕ) (a b : ℕ)
    (rules : Y → X → Prop) [∀ y, DecidablePred (rules y)]
    (h : ∀ u : List X, u.length = l → (∀ x ∈ u, x ∈ A) →
      ∃ y, mass A f Set.univ ≤ m * mass A f {x | rules y x} ∧
      ∀ v, a * reward (rules y) v ≤ b * p u v) :
    (m+1)^l * (mass A f Set.univ)^(2*l) * a ≤ m^l * b * avg A f l p := by
  induction l generalizing p a b with
  | zero =>
    obtain ⟨y,_,le⟩ := h [] rfl (by simp)
    simpa [avg,reward] using le []
  | succ l ih =>
    let W := mass A f Set.univ
    let p' := fun x u v => wt A f fun y => p (x::u) (y::v)
    have bound (x : X) (hx : x ∈ A) :
        (m+1)^l * W^(2*l) * ((m+1)*W*a) ≤ m^l*(m*b)*avg A f l (p' x) := by
      apply ih
      intro u hu au
      obtain ⟨y,hy,le⟩ := h (x::u) (by simp [hu]) (by simp [hx]; exact au)
      refine ⟨y,hy,?_⟩
      intro v
      have ineq := wt_mono A f _ _ (fun z _ => le (z::v))
      rw [wt_mul, wt_mul, wt_reward] at ineq
      have small : (m+1)*W ≤ m*(W+mass A f {x | rules y x}) := by
        rw [Nat.add_mul,Nat.mul_add,one_mul]
        exact Nat.add_le_add_left hy _
      rw [Nat.mul_assoc m b]
      apply le_trans _ (Nat.mul_le_mul_left m ineq)
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right a small))
      exact le_of_eq (by unfold W; ac_rfl)
    have all := wt_mono A f _ _ bound
    rw [wt_const,wt_mul] at all
    have en : avg A f (l+1) p = wt A f (fun x => avg A f l (p' x)) := by
      simp only [p',avg,avg_wt]
    rw [en,pow_succ,Nat.mul_succ 2 l,pow_add _ (2*l) 2,pow_two,pow_succ m]
    unfold W at all
    apply le_trans _ (all.trans (le_of_eq (by ac_rfl)))
    exact le_of_eq (by ac_rfl)

theorem flip_sum (u v : List X) (D : Finset Y) (p : Y → List X → List X → ℕ) :
    flip u v (fun i j => ∑ y ∈ D, p y i j) = ∑ y ∈ D, flip u v (p y) := by
  induction u generalizing v p with
  | nil => simp [flip]
  | cons x u ih =>
    cases v <;> simp only [flip,ih,Finset.sum_add_distrib]

theorem flip_mul (u v : List X) (a : ℕ) (p : List X → List X → ℕ) :
    flip u v (fun i j => a * p i j) = a * flip u v p := by
  induction u generalizing v p with
  | nil => simp [flip]
  | cons x u ih =>
    cases v <;> simp only [flip,ih,mul_add]

variable [DecidableEq X]

def score (S : Finset X) (i j : List X) : ℕ :=
  if ∀ x ∈ i, x ∉ S then reward (· ∈ S) j else 0

theorem score_step (S : Finset X) (x y : X) (i j : List X) :
    score S (x::i) (y::j) =
      (if x ∈ S then 0 else if y ∈ S then 2 else 1) * score S i j := by
  unfold score
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    by_cases h : ∀ a ∈ i, a ∉ S <;> simp [reward,hx,hy,h]

theorem flip_score (S : Finset X) (u v : List X) (len : v.length = u.length) :
    flip u v (score S) ≤ 2^u.length := by
  induction u generalizing v with
  | nil => simp [flip,score,reward]
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      simp only [flip,score_step,flip_mul,List.length_cons,pow_succ]
      have := ih v (by simpa using len)
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy] <;> omega

omit [DecidableEq X] in
theorem flip_mono (S : Finset X) (u v : List X) (same : u.length = v.length)
    (hu : ∀ x ∈ u, x ∈ S) (hv : ∀ x ∈ v, x ∈ S)
    (p q : List X → List X → ℕ)
    (h : ∀ i j : List X, i.length = u.length → (∀ x ∈ i, x ∈ S) →
      (∀ x ∈ j, x ∈ S) → p i j ≤ q i j) : flip u v p ≤ flip u v q := by
  induction u generalizing v p q with
  | nil => exact h [] [] rfl (by simp) (by simp)
  | cons x u ih =>
    cases v with
    | nil => simp at same
    | cons y v =>
      simp only [List.forall_mem_cons] at hu hv
      rw [flip,flip]
      apply Nat.add_le_add
      · exact ih v (by simpa using same) hu.2 hv.2 _ _ fun i j hi si sj => h _ _ (by simp [hi])
          (List.forall_mem_cons.mpr ⟨hu.1,si⟩) (List.forall_mem_cons.mpr ⟨hv.1,sj⟩)
      · exact ih v (by simpa using same) hu.2 hv.2 _ _ fun i j hi si sj => h _ _ (by simp [hi])
          (List.forall_mem_cons.mpr ⟨hv.1,si⟩) (List.forall_mem_cons.mpr ⟨hu.1,sj⟩)

theorem reward_restrict (S : Finset X) (r : X → Prop) [DecidablePred r]
    (j : List X) (hj : ∀ x ∈ j, x ∈ S) :
    reward r j = reward (· ∈ S.filter r) j := by
  induction j with
  | nil => rfl
  | cons x j ih =>
    rw [reward,reward,ih (List.forall_mem_cons.mp hj).2]
    simp [Finset.mem_filter,(List.forall_mem_cons.mp hj).1]

theorem flip_bound [DecidableEq Y] (B : Finset Y) (r : Y → X → Prop)
    [∀ y, DecidablePred (r y)] (k N l : ℕ)
    (tr : ∀ S ⊆ A, (B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card))
    (p : List X → List X → ℕ)
    (miss : ∀ i : List X, i.length = l → (∀ x ∈ i, x ∈ A) →
      ∃ y ∈ B, (∀ x ∈ i, ¬ r y x) ∧ ∀ j, p i j = reward (r y) j)
    (u v : List X) (hu : u.length = l) (hv : v.length = l)
    (au : ∀ x ∈ u, x ∈ A) (av : ∀ x ∈ v, x ∈ A) :
    flip u v p ≤ growth k N ((N+1)*(2*l)) * 2^l := by
  let S := u.toFinset ∪ v.toFinset
  let D := B.image (fun y => S.filter (r y))
  have sub : S ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact au x (List.mem_toFinset.mp h)
    · exact av x (List.mem_toFinset.mp h)
  have card : S.card ≤ 2*l := by
    have h := (Finset.card_union_le u.toFinset v.toFinset).trans
      (Nat.add_le_add u.toFinset_card_le v.toFinset_card_le)
    exact h.trans (by omega)
  have d : D.card ≤ growth k N ((N+1)*(2*l)) := (tr _ sub).le.trans
    (growth_mono _ _ (Nat.mul_le_mul_left _ card))
  apply le_trans (flip_mono S u v (hu.trans hv.symm) (fun _ hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
    (fun _ hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
    p (fun i j => ∑ a ∈ D, score a i j) ?_)
  · rw [flip_sum]
    have h := Finset.sum_le_card_nsmul D (fun a => flip u v (score a)) (2^l)
      (fun a _ => hu ▸ flip_score a u v (hv.trans hu.symm))
    exact h.trans (by simpa using Nat.mul_le_mul_right (2^l) d)
  · intro i j hi si sj
    obtain ⟨y,hy,hm,he⟩ := miss i (hi.trans hu) (fun x hx => sub (si x hx))
    have hn : ∀ x ∈ i, x ∉ S.filter (r y) := fun x hx h => hm x hx (Finset.mem_filter.mp h).2
    apply le_trans _ (Finset.single_le_sum (f:= fun a => score a i j) (fun _ _ => Nat.zero_le _)
      (show S.filter (r y) ∈ D from Finset.mem_image_of_mem _ hy))
    rw [he,score,ite_eq_left hn,reward_restrict S _ j sj]

theorem enough (k N m l : ℕ)
    (room : m^l * growth k N ((N+1)*(2*l)) < (m+1)^l) :
    NetBound k N m l := by
  classical
  intro X Y _ _ A B r _ tr f pos
  by_contra! hn
  have bad (i : List X) : ∃ y ∈ B, mass A f Set.univ ≤ m * mass A f {x | r y x} ∧
      ∀ x ∈ i, ¬ r y x ∨ x ∉ A ∨ i.length ≠ l := by
    let S := if i.length = l then i.toFinset ∩ A else ∅
    have sub : S ⊆ A := by unfold S; split; exact Finset.inter_subset_right; exact Finset.empty_subset _
    have len : S.card ≤ l := by
      unfold S; split
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (i.toFinset_card_le.trans
          (by omega))
      · simp
    obtain ⟨y,hy,hm,h⟩ := hn S sub len
    refine ⟨y,hy,hm,fun x hx => ?_⟩
    by_cases ax : x ∈ A
    · by_cases hi : i.length = l
      · exact Or.inl (h x (by simp [S,hi,hx,ax]))
      exact Or.inr (Or.inr hi)
    exact Or.inr (Or.inl ax)
  choose y hb hm miss using bad
  let p := fun i => reward (r (y i))
  have upper := avg_le A f l (growth k N ((N+1)*(2*l)) * 2^l) (fun u v => flip u v p)
    (flip_bound A B r k N l tr p (fun i hi si =>
      ⟨y i,hb i,fun x hx => (miss i x hx).resolve_right
        (not_or.mpr ⟨not_not.mpr (si x hx),not_not.mpr hi⟩),fun _ => rfl⟩))
  have lower := avg_low A f (m := m) (l := l) p 1 1 r (fun i _ _ => ⟨y i,hm i,fun _ => le_rfl⟩)
  rw [exchange,mul_comm _ (2^l),← mul_assoc,mul_comm _ (2^l),mul_assoc] at upper
  have cap := le_of_mul_le_mul_left upper (Nat.pow_pos (by decide : 0 < 2))
  rw [mul_one,mul_one] at lower
  have end' := lower.trans (Nat.mul_le_mul_left _ cap)
  rw [mul_comm (mass A f Set.univ ^ _),← mul_assoc] at end'
  exact (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos pos : 0 < mass A f Set.univ ^ (2*l))).not_ge end'

/-- A quantitative growth estimate sufficient for this application. -/
theorem chooseBound (a r : ℕ) : a.choose r ≤ (a+1)^r := by
  induction a generalizing r with
  | zero => cases r <;> simp
  | succ a ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ,pow_succ (a+1+1), Nat.mul_succ, add_comm]
      apply Nat.add_le_add
      · exact (ih (r+1)).trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r))
      · exact (ih r).trans (Nat.pow_le_pow_left (by omega) r)

theorem exp_big (c b z : ℕ) : ∃ j ≥ z, c*j^b < 2^j := by
  induction b generalizing z with
  | zero =>
    refine ⟨c+z,by omega,?_⟩
    rw [pow_zero,mul_one]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
  | succ b ih =>
    obtain ⟨j,hj,h⟩ := ih (z + b + 1)
    refine ⟨4*j,by omega,?_⟩
    rw [mul_pow,pow_succ j,show 4 = 2^2 by decide,← pow_mul]
    calc
      _ = (c*j^b)*j * 2^(2*(b+1)) := by ac_rfl
      _ < 2^j*2^j * 2^(2*(b+1)) := by
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_lt_of_le h Nat.lt_two_pow_self.le (by omega)) (Nat.pow_pos (by decide))
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)

theorem majorant (k N m : ℕ) :
    ∃ c b : ℕ, ∀ j : ℕ, 0 < j → growth k N ((N+1)*(2*(m*j))) ≤ c * j^b := by
  let D := dimBound k N
  let u := (N+1)*(2*m)
  let d := (u+1)^D
  refine ⟨(k+D*d+1)^k,D*k,?_⟩
  intro j hj
  have sum : sauer ((N+1)*(2*(m*j))) D ≤ D * (d * j^D) := by
    rw [show (N+1)*(2*(m*j))=u*j by unfold u; ac_rfl]
    have ub (i : ℕ) (hi : i ∈ Finset.range D) : (u*j).choose i ≤ d*j^D := by
      have h := Finset.mem_range.mp hi
      apply (chooseBound (u*j) i).trans
      unfold d
      rw [← mul_pow]
      apply (Nat.pow_le_pow_left (show u*j+1 ≤ (u+1)*j by rw [Nat.succ_mul]; omega) i).trans
      exact Nat.pow_le_pow_right (by exact Nat.mul_pos (Nat.succ_pos _) hj) h.le
    simpa [sauer] using Finset.sum_le_card_nsmul _ _ _ ub
  unfold growth
  apply (chooseBound _ _).trans
  rw [pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  have h1 : 1 ≤ j^D := Nat.pow_pos hj
  have h2 := Nat.mul_le_mul_left k h1
  rw [Nat.add_mul (k+D*d) 1, Nat.add_mul k (D*d),Nat.mul_assoc D,one_mul]
  unfold D at *
  omega

end Net

theorem epsilonNet : EpsilonNet := by
  intro k N m hm
  obtain ⟨c,b,h⟩ := Net.majorant k N m
  obtain ⟨j,hj,hj'⟩ := Net.exp_big c b 1
  have pw : 2*m^m ≤ (m+1)^m := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,mul_comm m 2,two_mul]
    exact lowerPow m m
  refine ⟨m*j,Nat.mul_pos hm hj,Net.enough _ _ _ _ ?_⟩
  have le := Nat.pow_le_pow_left pw j
  rw [mul_pow,← pow_mul,← pow_mul] at le
  rw [mul_comm]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (h j hj) hj')
    (Nat.pow_pos hm)) le

end Sampling
end GS

/-! ### Upstream module `GSProof/Shadow.lean` -/

/-! Appendix B. Finite threshold formulation of the shadow argument. -/
namespace GS
namespace Shadow
open _root_.SimpleGraph Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}

inductive Plan (T : SimpleGraph W) : W → Set W → Prop
| point (x : W) : Plan T x {x}
| join {x y : W} {S U : Set W} (left : Plan T x S) (right : Plan T y U)
    (dis : Disjoint S U)
    (cross : ∀ u ∈ S, ∀ v ∈ U, T.Adj u v ↔ u = x ∧ v = y) :
    Plan T x (S ∪ U)

theorem root_mem {x : W} {S : Set W} (t : Plan T x S) : x ∈ S := by
  induction t with
  | point => exact rfl
  | join _ _ _ _ a _ => exact Or.inl a

theorem cut {x y : W} (ht : T.IsAcyclic) (h : T.Adj x y) :
    ∃ A : Set W, x ∈ A ∧ y ∉ A ∧ ∀ u ∈ A, ∀ v ∉ A, T.Adj u v ↔ u = x ∧ v = y := by
  let H := T.deleteEdges {s(x,y)}
  let A := {z | H.Reachable x z}
  have ax : x ∈ A := Reachable.rfl
  have ay : y ∉ A := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht h)
  refine ⟨A,ax,ay,?_⟩
  intro u hu v hv
  constructor
  · intro e
    have eq : s(u,v) = s(x,y) := by
      by_contra ne
      exact hv ((show H.Reachable x u from hu).trans
        (show H.Adj u v from deleteEdges_adj.mpr ⟨e,ne⟩).reachable)
    rcases Sym2.eq_iff.mp eq with a | a
    · exact a
    · exact (ay (a.1 ▸ hu)).elim
  · rintro ⟨rfl,rfl⟩
    exact h

theorem component [Finite W] (ht : T.IsAcyclic) (S : Set W) (x : W) (hx : x ∈ S) :
    ∃ A ⊆ S, Plan T x A ∧ ∀ u ∈ A, ∀ v ∈ S, T.Adj u v → v ∈ A := by
  classical
  by_cases a : ∃ y ∈ S, T.Adj x y
  · obtain ⟨y,hy,h⟩ := a
    obtain ⟨C,cx,cy,cc⟩ := cut ht h
    have sa : (S ∩ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.inter_subset_left, fun e => cy (e hy).2⟩
    have sb : (S \ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.sdiff_subset, fun e => (e hx).2 cx⟩
    obtain ⟨A,ha,pa,ea⟩ := component ht (S ∩ C) x ⟨hx,cx⟩
    obtain ⟨B,hb,pb,eb⟩ := component ht (S \ C) y ⟨hy,cy⟩
    refine ⟨A ∪ B,Set.union_subset (ha.trans Set.inter_subset_left)
      (hb.trans Set.sdiff_subset),Plan.join pa pb
      (Set.disjoint_left.mpr fun u ua ub => (hb ub).2 (ha ua).2)
      (fun u hu v hv => cc u (ha hu).2 v (hb hv).2),?_⟩
    rintro u (hu|hu) v hv e
    · by_cases cv : v ∈ C
      · exact Or.inl (ea u hu v ⟨hv,cv⟩ e)
      · exact Or.inr (((cc u (ha hu).2 v cv).mp e).2.symm ▸ root_mem pb)
    · by_cases cv : v ∈ C
      · exact Or.inl (((cc v cv u (hb hu).2).mp e.symm).1.symm ▸ root_mem pa)
      · exact Or.inr (eb u hu v ⟨hv,cv⟩ e)
  · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, .point x, ?_⟩
    rintro u (rfl : u = x) v hv e
    exact (a ⟨v,hv,e⟩).elim
termination_by S.ncard

theorem plan_all [Finite W] (ht : T.IsTree) (x : W) : Plan T x Set.univ := by
  obtain ⟨A,_,p,cl⟩ := component ht.isAcyclic Set.univ x trivial
  have aux {u v : W} (w : T.Walk u v) (hu : u ∈ A) : v ∈ A := by
    induction w with
    | nil => exact hu
    | cons h _ ih => exact ih (cl _ hu _ trivial h)
  have eq : A = Set.univ := Set.eq_univ_of_forall fun y =>
    (ht.connected x y).elim fun w => aux w (root_mem p)
  exact eq ▸ p

structure CopyOn (T : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (f : W → V) : Prop where
  inj : Set.InjOn f S
  adj : ∀ u ∈ S, ∀ v ∈ S, G.Adj (f u) (f v) ↔ T.Adj u v

def Far (G : SimpleGraph V) (E : Set V) (x : V) := ∀ y ∈ E, ¬ Near G y x

theorem glue {S U : Set W} {x y : W} {f g : W → V}
    (ha : CopyOn T G S f) (hb : CopyOn T G U g)
    (dis : Disjoint S U) (cross : ∀ u ∈ S, ∀ v ∈ U, T.Adj u v ↔ u = x ∧ v = y)
    (edge : G.Adj (f x) (g y))
    (miss : ∀ u ∈ S, ∀ v ∈ U, u ≠ x ∨ v ≠ y → ¬ Near G (f u) (g v)) :
    ∃ j, CopyOn T G (S ∪ U) j ∧ Set.EqOn j f S ∧ Set.EqOn j g U := by
  classical
  let j := fun u => if u ∈ S then f u else g u
  have a : Set.EqOn j f S := fun _ hu => ite_eq_left hu
  have b : Set.EqOn j g U := fun _ hu => ite_eq_right (Set.disjoint_right.mp dis hu)
  have c (u) (hu : u ∈ S) (v) (hv : v ∈ U) :
      j u ≠ j v ∧ (G.Adj (j u) (j v) ↔ T.Adj u v) := by
    rw [a hu,b hv,cross u hu v hv]
    by_cases h : u = x ∧ v = y
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨edge.ne,iff_of_true edge ⟨rfl,rfl⟩⟩
    have m := miss u hu v hv (by tauto)
    exact ⟨fun e => m (Or.inl e),iff_of_false (fun e => m (Or.inr e)) h⟩
  refine ⟨j,⟨?_,?_⟩,a,b⟩
  · rintro u (hu|hu) v (hv|hv) e
    · rw [a hu,a hv] at e; exact ha.inj hu hv e
    · exact ((c u hu v hv).1 e).elim
    · exact ((c v hv u hu).1 e.symm).elim
    · rw [b hu,b hv] at e; exact hb.inj hu hv e
  · rintro u (hu|hu) v (hv|hv)
    · rw [a hu,a hv]; exact ha.adj u hu v hv
    · exact (c u hu v hv).2
    · rw [G.adj_comm,T.adj_comm]; exact (c v hv u hu).2
    · rw [b hu,b hv]; exact hb.adj u hu v hv

theorem singletonCopy (T : SimpleGraph W) (G : SimpleGraph V) (x : W) (p : V) :
    CopyOn T G {x} (fun _ => p) := by
  constructor
  · exact fun _ h _ h' _ => (show _ = x from h).trans (show _ = x from h').symm
  · rintro _ (rfl : _ = x) _ (rfl : _ = _); simp

/-- Assemble the branches below a fixed root. The hypothesis on put is
only used on proper branches. Its budget counts earlier nonroot images. -/
theorem assemble [Finite W] [Finite V] {y : W} {U : Set W} (t : Plan T y U)
    (q : V) (good : V → Prop) (E : Set V) (N : ℕ) (room : E.ncard + U.ncard ≤ N)
    (put : ∀ z B, Plan T z B → B.ncard < U.ncard →
      ∀ D : Set V, D.ncard ≤ N → (∀ v ∈ D, good v) →
      ∃ g, CopyOn T G B g ∧ G.Adj q (g z) ∧
        (∀ v ∈ B, good (g v) ∧ Far G D (g v)) ∧
        ∀ v ∈ B, v ≠ z → ¬ Near G q (g v))
    (ge : ∀ v ∈ E, good v) :
    ∃ f, CopyOn T G U f ∧ f y = q ∧ ∀ v ∈ U, v ≠ y → good (f v) ∧ Far G E (f v) := by
  classical
  induction t with
  | point y => exact ⟨_,singletonCopy T G y q,rfl,fun _ h ne => (ne h).elim⟩
  | @join y z A B ta tb dis cross ih _ =>
    have ca := Set.ncard_lt_ncard (show A ⊂ A ∪ B from
      ⟨Set.subset_union_left,fun he => Set.disjoint_left.mp dis
        (he (Or.inr (root_mem tb))) (root_mem tb)⟩)
    have cb := Set.ncard_lt_ncard (show B ⊂ A ∪ B from
      ⟨Set.subset_union_right,fun he => Set.disjoint_left.mp dis
        (root_mem ta) (he (Or.inl (root_mem ta)))⟩)
    obtain ⟨f,hf,eq,hg⟩ := ih (by omega) (fun z B t h => put z B t (h.trans ca))
    let D := E ∪ f '' (A \ {y})
    have dn : D.ncard ≤ N := by
      have hd : (f '' (A \ {y})).ncard ≤ A.ncard :=
        (Set.ncard_image_le (s := A \ {y}) (f := f)).trans (Set.ncard_le_ncard Set.sdiff_subset)
      exact (Set.ncard_union_le _ _).trans (by omega)
    have gd : ∀ v ∈ D, good v := by
      rintro v (h|⟨u,hu,rfl⟩)
      · exact ge v h
      · exact (hg u hu.1 hu.2).1
    obtain ⟨g,hg',edge,safe,away⟩ := put z B tb cb D dn gd
    have miss : ∀ u ∈ A, ∀ v ∈ B, u ≠ y ∨ v ≠ z → ¬ Near G (f u) (g v) := by
      intro u hu v hv h
      by_cases he : u = y
      · rw [he,eq]; exact away v hv (h.resolve_left (not_not.mpr he))
      exact (safe v hv).2 _ (Or.inr ⟨u,⟨hu,he⟩,rfl⟩)
    obtain ⟨j,hj,ja,jb⟩ := glue hf hg' dis cross (by rw [eq]; exact edge) miss
    refine ⟨j,hj,(ja (root_mem ta)).trans eq,?_⟩
    rintro v (hv|hv) ne
    · rw [ja hv]; exact hg v hv ne
    · rw [jb hv]; exact ⟨(safe v hv).1,fun a ha => (safe v hv).2 a (Or.inl ha)⟩

/-- Underlying data for a family of specified pairs in a single host. -/
structure Pair (G : SimpleGraph V) where
  C : Set V
  D : Set V
  mu : Set V → Set V → ℕ
  empty : ∀ Z, mu ∅ Z = 0
  empty' : ∀ Q, mu Q ∅ = 0
  mono : ∀ {Q Q' Z Z'}, Q ⊆ Q' → Z ⊆ Z' → mu Q Z ≤ mu Q' Z'
  sub : ∀ Q A B, mu Q (A ∪ B) ≤ mu Q A + mu Q B
  sub' : ∀ A B Z, mu (A ∪ B) Z ≤ mu A Z + mu B Z
  sep : Disjoint C D
  indep : G.IsIndepSet C

def Pair.trim (p : Pair G) (Q Z : Set V) (hq : Q ⊆ p.C) (hz : Z ⊆ p.D) : Pair G :=
  { p with
    C := Q
    D := Z
    sep := p.sep.mono hq hz
    indep := G.isIndepSet_iff.mpr ((G.isIndepSet_iff.mp p.indep).mono hq) }

def Pair.total (p : Pair G) := p.mu p.C p.D
def Pair.atRow (p : Pair G) (x : V) := p.C ∩ G.neighborSet x
def Pair.value (p : Pair G) (x : V) := p.mu (p.atRow x) p.D

/-- The forbidden set consists of the closed neighbourhoods of the centres
in F. They have bounded ζ in the paper. -/
structure World (G : SimpleGraph V) (a : ℕ) where
  ok : Pair G → Prop
  trim : ∀ p, ok p → ∀ Q Z hq hz, ok (p.trim Q Z hq hz)
  point : ∀ p, ok p → ∀ x ∈ p.C, p.mu {x} p.D ≤ a
  cost : ∀ p, ok p → ∀ F : Set V, p.mu p.C {y | y ∈ p.D ∧ ¬ Far G F y} ≤ F.ncard * a

structure System (T : SimpleGraph W) (a : ℕ) where
  I : Type
  g : I → Graph
  free : ∀ i, ¬ T ⊴ (g i).G
  w : ∀ i, World (g i).G a
  large : ∀ m, ∃ i p, (w i).ok p ∧ m < p.total
  second : ∀ b m : ℕ, ∃ n : ℕ, ∀ i p, (w i).ok p → n < p.total →
    ∀ F : Set (g i).V, F.ncard ≤ b →
      ∃ q, (w i).ok q ∧ m < q.total ∧ q.D ⊆ p.D ∧
        (∀ y ∈ q.C, y ∉ p.C ∧ Far (g i).G F y) ∧
        (∀ Z ⊆ q.D, q.mu q.C Z ≤ p.mu p.C Z)

variable {a : ℕ}
def Conclusion (L : System T a) : Prop :=
  ∃ b, ∀ m, ∃ i p, (L.w i).ok p ∧ m < p.total ∧ ∀ x ∈ p.D, p.value x ≤ b

theorem light (L : System T a) (bad : ¬ Conclusion L) (b : ℕ) :
    ∃ m, ∀ i p, (L.w i).ok p →
      p.mu p.C {x | x ∈ p.D ∧ p.value x ≤ b} ≤ m := by
  classical
  unfold Conclusion at bad
  push Not at bad
  obtain ⟨m,hm⟩ := bad b
  refine ⟨m,?_⟩
  intro i p hp
  let Z := {x | x ∈ p.D ∧ p.value x ≤ b}
  have hz : Z ⊆ p.D := fun _ h => h.1
  by_contra! h
  obtain ⟨x,hx,e⟩ := hm i _ ((L.w i).trim p hp p.C Z (Set.Subset.refl _) hz) h
  exact e.not_ge ((p.mono (Set.Subset.refl _) hz).trans hx.2)

/-- Two neighbours of a common row, now with both first sides
restricted to neighbours of this row. -/
theorem doubleRows (L : System T a) (bad : ¬ Conclusion L) (b m : ℕ) :
    ∃ n, ∀ i p, (L.w i).ok p → n < p.total → ∀ F : Set (L.g i).V, F.ncard ≤ b →
      ∃ x P Q, (L.w i).ok P ∧ (L.w i).ok Q ∧ m < P.total ∧ m < Q.total ∧
        Far (L.g i).G F x ∧ P.C ⊆ p.C ∧
        (∀ u ∈ P.C, (L.g i).G.Adj x u) ∧
        (∀ v ∈ Q.C, (L.g i).G.Adj x v ∧ v ∉ p.C ∧ Far (L.g i).G F v) := by
  classical
  obtain ⟨t,ht⟩ := light L bad m
  obtain ⟨n,hn⟩ := L.second b (t+t+b*a)
  refine ⟨n,?_⟩
  intro i p hp size F hf
  obtain ⟨q,hq,large,sub,sep,dom⟩ := hn i p hp size F hf
  have ex : ∃ x ∈ q.D, Far (L.g i).G F x ∧ m < p.value x ∧ m < q.value x := by
    let A := {x | x ∈ q.D ∧ p.value x ≤ m}
    let B := {x | x ∈ q.D ∧ q.value x ≤ m}
    let R := {x | x ∈ q.D ∧ ¬ Far (L.g i).G F x}
    have ca : q.mu q.C A ≤ t := (dom A fun _ h => h.1).trans
      ((p.mono (Set.Subset.refl _) (show A ⊆ {x | x ∈ p.D ∧ p.value x ≤ m} from
        fun _ h => ⟨sub h.1,h.2⟩)).trans (ht i p hp))
    have cb : q.mu q.C B ≤ t := ht i q hq
    have cr : q.mu q.C R ≤ b*a := ((L.w i).cost q hq F).trans (Nat.mul_le_mul_right _ hf)
    by_contra! no
    have cover : q.D ⊆ (A ∪ B) ∪ R := by
      intro x hx
      by_cases h : Far (L.g i).G F x
      · by_cases h' : m < p.value x
        · exact Or.inl (Or.inr ⟨hx,no x hx h h'⟩)
        · exact Or.inl (Or.inl ⟨hx,le_of_not_gt h'⟩)
      · exact Or.inr ⟨hx,h⟩
    exact large.not_ge ((q.mono (Set.Subset.refl _) cover).trans ((q.sub _ _ _).trans
      (Nat.add_le_add ((q.sub _ _ _).trans (Nat.add_le_add ca cb)) cr)))
  obtain ⟨x,_,xf,xp,xq⟩ := ex
  exact ⟨x,_,_,(L.w i).trim p hp (p.atRow x) p.D Set.inter_subset_left (Set.Subset.refl _),
    (L.w i).trim q hq (q.atRow x) q.D Set.inter_subset_left (Set.Subset.refl _),
    xp,xq,xf,Set.inter_subset_left,fun _ h => h.2,fun v h => ⟨h.2,sep v h.1⟩⟩

/-- The sampling property needed from Lemma 19. -/
def Samples [Finite W] (L : System T a) (l : ℕ) : Prop :=
  ∀ i p, (L.w i).ok p → 0 < p.total →
    ∀ C : Finset (L.g i).V, ↑C = p.C →
    Sampler (L.g i).G C (fun S => p.mu S p.D) (Nat.card W) (4*(Nat.card W+1)) l

theorem near_symm {x y : V} (h : Near G x y) : Near G y x := h.imp Eq.symm Adj.symm

theorem mass_sub (C : Finset V) (π : V → ℕ) {S U : Set V} (sub : S ⊆ U) :
    mass C π S ≤ mass C π U := by
  classical
  apply Finset.sum_le_sum_of_subset
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,sub (Finset.mem_filter.mp hx).2⟩

theorem mass_union (C : Finset V) (π : V → ℕ) (S U : Set V) :
    mass C π (S ∪ U) ≤ mass C π S + mass C π U := by
  classical
  unfold mass
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> simp_all

theorem mass_avoid [Finite V] (G : SimpleGraph V) (C : Finset V) (π : V → ℕ)
    (n : ℕ) (E : Set V)
    (thin : ∀ x ∈ E, n * mass C π {v | Near G x v} < mass C π Set.univ) :
    n * mass C π {v | ¬ Far G E v} ≤ E.ncard * mass C π Set.univ := by
  classical
  have hfin := Set.toFinite E
  induction E, hfin using Set.Finite.induction_on with
  | empty => simp [Far,mass]
  | @insert x E hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx, Nat.succ_mul]
    have su : {v | ¬ Far G (insert x E) v} ⊆ {v | ¬ Far G E v} ∪ {v | Near G x v} := by
      intro v h
      exact or_iff_not_imp_right.mpr fun hn he => h (by
        rintro y (rfl | hy)
        · exact hn
        · exact he y hy)
    refine (Nat.mul_le_mul_left _ ((mass_sub _ _ su).trans (mass_union _ _ _ _))).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (ih fun y hy => thin y (Or.inr hy)) (thin x (Or.inl rfl)).le

/-- The heavy vertices are covered by l centres, and do not include
any point in the independent side. Against *any* tested vertex one of
the two adjacency types remains large after all permitted deletions. -/
theorem robust [Finite W] (L : System T a) {l : ℕ} (sam : Samples L l)
    (i : L.I) (p : Pair (L.g i).G) (hp : (L.w i).ok p)
    (m : ℕ) (big : (2*l)*(m+a) < p.total) :
    ∃ D : Set (L.g i).V, D.ncard ≤ l ∧
      ∃ good : (L.g i).V → Prop, (∀ v ∈ p.C, good v) ∧
        (∀ v, Far (L.g i).G D v → good v) ∧
        ∀ u, ∃ side : Prop, ∀ E : Set (L.g i).V, E.ncard ≤ Nat.card W →
          (∀ v ∈ E, good v) → ∃ A ⊆ p.C, m < p.mu A p.D ∧
            ∀ v ∈ A, Far (L.g i).G E v ∧ (Near (L.g i).G u v ↔ side) := by
  classical
  let G := (L.g i).G
  let C := (Set.toFinite p.C).toFinset
  have ec : (C : Set (L.g i).V) = p.C := Set.Finite.coe_toFinset _
  obtain ⟨π,pos,high,D,hd,cover⟩ := sam i p hp (Nat.zero_lt_of_lt big) C ec
  rw [ec] at high
  let N := Nat.card W
  let n := 4*(N+1)
  let M := mass C π Set.univ
  let good := fun v => n * mass C π {x | Near G v x} < M
  refine ⟨D,by simpa using hd,good,?_,?_,?_⟩
  · intro v hv
    by_contra hn
    have hh := high {v} ∅ (by simp)
    have eq : region G {v} ∅ = {x | Near G v x} := by ext; simp [region]
    rw [eq] at hh
    have sub : p.C ∩ {x | Near G v x} ⊆ {v} := by
      rintro y ⟨hy,h⟩
      exact (near_indep (G := G) (C := C) (by rw [ec];exact p.indep)
        (by exact_mod_cast (show v ∈ (C : Set _) by rw [ec]; exact hv))
        (by exact_mod_cast (show y ∈ (C : Set _) by rw [ec]; exact hy)) h).symm
    have le := (p.mono sub (Set.Subset.refl p.D)).trans ((L.w i).point p hp v hv)
    exact big.not_ge ((hh (le_of_not_gt hn)).le.trans
      (Nat.mul_le_mul_left _ (le.trans (Nat.le_add_left _ _))))
  · intro v hv
    by_contra hn
    obtain ⟨x,hx,h⟩ := cover v (le_of_not_gt hn)
    exact hv x hx (near_symm h)
  · intro u
    have part : ∃ s : Prop, M ≤ 2 * mass C π {v | Near G u v ↔ s} := by
      have sub : (Set.univ : Set (L.g i).V) ⊆
          {v | Near G u v ↔ True} ∪ {v | Near G u v ↔ False} := by
        intro v _; simp; tauto
      have le : M ≤ _ := (mass_sub C π sub).trans (mass_union _ _ _ _)
      by_cases h : M ≤ 2 * mass C π {v | Near G u v ↔ True}
      · exact ⟨True,h⟩
      exact ⟨False,by omega⟩
    obtain ⟨s,hs⟩ := part
    refine ⟨s,?_⟩
    intro E he hg
    let R := {v | Far G E v ∧ (Near G u v ↔ s)}
    have heavy : M ≤ n * mass C π R := by
      have sub : {v | Near G u v ↔ s} ⊆ R ∪ {v | ¬ Far G E v} :=
        fun v hv => or_iff_not_imp_right.mpr fun h => ⟨not_not.mp h,hv⟩
      have le := Nat.mul_le_mul_left n ((mass_sub C π sub).trans (mass_union _ _ _ _))
      rw [Nat.mul_add] at le
      have err : n * mass C π {v | ¬ Far G E v} ≤ N*M :=
        (mass_avoid G C π n E hg).trans (Nat.mul_le_mul_right _ he)
      have mul := Nat.mul_le_mul_left n hs
      rw [← Nat.mul_assoc n 2, Nat.mul_comm n 2, Nat.mul_assoc 2 n] at mul
      have eq : n*M = 4*(N*M+M) := by unfold n; rw [Nat.mul_assoc 4, Nat.succ_mul N]
      omega
    have rep : ∃ P Q : Finset (L.g i).V, P.card + Q.card ≤ N+1 ∧ region G P Q = R := by
      let A := (Set.toFinite E).toFinset
      have ca : A.card ≤ N := by simpa [A,Set.ncard_eq_toFinset_card E (Set.toFinite E)] using he
      by_cases h : s
      · exact ⟨{u},A,by simp; omega,by ext; simp [region,R,Far,A,h,and_comm]⟩
      refine ⟨∅,insert u A,by simp; exact (Finset.card_insert_le _ _).trans (by omega),?_⟩
      ext; simp [region,R,Far,A,h,and_comm]
    obtain ⟨P,Q,hcard,eq⟩ := rep
    have bound := high P Q hcard
    rw [eq] at bound
    refine ⟨p.C ∩ R,Set.inter_subset_left,?_,fun _ h => h.2⟩
    exact lt_of_not_ge fun h => big.not_ge ((bound heavy).le.trans
      (Nat.mul_le_mul_left _ (h.trans (Nat.le_add_right _ _))))

/-- Uniform induction over all rooted subtrees of order at most n. -/
def Force (L : System T a) (n b m : ℕ) : Prop :=
  ∀ x S, Plan T x S → S.ncard ≤ n → ∀ i p, (L.w i).ok p → m < p.total →
    ∀ F : Set (L.g i).V, F.ncard ≤ b → ∃ f, CopyOn T (L.g i).G S f ∧ f x ∈ p.C ∧
      ∀ v ∈ S, v ≠ x → Far (L.g i).G F (f v)

theorem force [Finite W] (L : System T a) (bad : ¬ Conclusion L)
    {l : ℕ} (sam : Samples L l) (n b : ℕ) : ∃ m, Force L n b m := by
  classical
  induction n generalizing b with
  | zero =>
    refine ⟨0,?_⟩
    intro x S tree size
    exact (((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,root_mem tree⟩).not_ge size).elim
  | succ n ih =>
    let N := Nat.card W
    obtain ⟨m,hm⟩ := ih (b+l+1+N+1)
    obtain ⟨t,ht⟩ := doubleRows L bad b (max m (2*l*(m+a)))
    refine ⟨t,?_⟩
    intro x S tree size i p hp total F hf
    cases tree with
    | point x =>
      have ne : p.C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
        intro he
        unfold Pair.total at total
        rw [he,p.empty] at total
        omega)
      obtain ⟨u,hu⟩ := ne
      exact ⟨_,singletonCopy T _ x u,hu,fun v hv h => (h hv).elim⟩
    | @join x y A B ta tb dis cross =>
      have sz := Set.ncard_union_eq dis
      have na : 0 < A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,root_mem ta⟩
      have nb : 0 < B.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,root_mem tb⟩
      have bound : (A ∪ B).ncard ≤ N := Set.ncard_le_card _
      obtain ⟨q,P,Q,okP,okQ,sp,sq,qf,sub,ap,aq⟩ := ht i p hp total F hf
      obtain ⟨D,hd,good,gq,gd,split⟩ := robust L sam i Q okQ m
        (lt_of_le_of_lt (le_max_right _ _) sq)
      let G := (L.g i).G
      let U := insert q (F ∪ D)
      have cu : U.ncard ≤ b+l+1 := (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add hf hd)) _)
      obtain ⟨f,cf,fx,away⟩ := hm x A ta (by omega) i P okP
        (lt_of_le_of_lt (le_max_left _ _) sp) U (by omega)
      let E := f '' (A \ {x})
      have ce : E.ncard ≤ A.ncard := (Set.ncard_image_le (s := A \ {x}) (f := f)).trans
        (Set.ncard_le_ncard Set.sdiff_subset)
      have farE : ∀ v ∈ E, Far G U v := by
        rintro v ⟨u,hu,rfl⟩
        exact away u hu.1 hu.2
      have safeE : ∀ v ∈ E, good v :=
        fun v hv => gd v fun w hw => farE v hv w (Or.inr (Or.inr hw))
      obtain ⟨side,rich⟩ := split (f x)
      have pick (z : W) (R : Set W) (tr : Plan T z R) (cr : R.ncard ≤ n)
          (J : Set (L.g i).V) (cj : J.ncard ≤ N) (gj : ∀ v ∈ J, good v) :
          ∃ g, CopyOn T G R g ∧ G.Adj q (g z) ∧ (G.Adj (f x) (g z) ↔ side) ∧
            f x ≠ g z ∧
            (∀ v ∈ R, good (g v) ∧ Far G F (g v) ∧ Far G J (g v)) ∧
            ∀ v ∈ R, v ≠ z → ¬ Near G q (g v) ∧ ¬ Near G (f x) (g v) := by
        obtain ⟨H,hs,hbig,hr⟩ := rich J cj gj
        let Z := insert (f x) (U ∪ J)
        have cz : Z.ncard ≤ b+l+1+N+1 := (Set.ncard_insert_le _ _).trans
          (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add cu cj)) _)
        obtain ⟨g,cg,hz,hg⟩ := hm z R tr cr i _
          ((L.w i).trim Q okQ H Q.D hs (Set.Subset.refl _)) hbig Z cz
        have mz := aq _ (hs hz)
        have ne : f x ≠ g z := fun e => mz.2.1 (e ▸ sub fx)
        have test := (hr _ hz).2
        refine ⟨g,cg,mz.1,⟨fun e => test.mp (Or.inr e),
          fun h => (test.mpr h).resolve_left ne⟩,ne,?_,?_⟩
        · intro v hv
          by_cases e : v = z
          · subst v; exact ⟨gq _ (hs hz),mz.2.2,(hr _ hz).1⟩
          have saf := hg v hv e
          exact ⟨gd _ (fun u hu => saf u (Or.inr (Or.inl (Or.inr (Or.inr hu))))),
            fun u hu => saf u (Or.inr (Or.inl (Or.inr (Or.inl hu)))),
            fun u hu => saf u (Or.inr (Or.inr hu))⟩
        · intro v hv ne'
          exact ⟨hg v hv ne' q (Or.inr (Or.inl (Or.inl rfl))),
            hg v hv ne' (f x) (Or.inl rfl)⟩
      have graft : ∃ g, CopyOn T G B g ∧ G.Adj (f x) (g y) ∧
          (∀ v ∈ B, Far G F (g v) ∧ Far G E (g v)) ∧
          ∀ v ∈ B, v ≠ y → ¬ Near G (f x) (g v) := by
        by_cases hs : side
        · obtain ⟨g,cg,_,test,_,hg,extra⟩ := pick y B tb (by omega) E (by omega) safeE
          exact ⟨g,cg,test.mpr hs,fun v hv => (hg v hv).2,fun v hv ne => (extra v hv ne).2⟩
        · let ok := fun v => good v ∧ Far G F v ∧ ¬ Near G (f x) v
          have make : ∀ z R, Plan T z R → R.ncard < B.ncard →
              ∀ J : Set (L.g i).V, J.ncard ≤ N → (∀ v ∈ J, ok v ∨ v ∈ E) →
              ∃ g, CopyOn T G R g ∧ G.Adj q (g z) ∧
              (∀ v ∈ R, (ok (g v) ∨ g v ∈ E) ∧ Far G J (g v)) ∧
              ∀ v ∈ R, v ≠ z → ¬ Near G q (g v) := by
            intro z R tr cr J cj gj
            obtain ⟨g,cg,e,test,ne,hg,extra⟩ := pick z R tr (by omega) J cj
              (fun v hv => (gj v hv).elim And.left (safeE v))
            refine ⟨g,cg,e,?_,fun v hv nv => (extra v hv nv).1⟩
            intro v hv
            obtain ⟨gv,fv,jv⟩ := hg v hv
            refine ⟨Or.inl ⟨gv,fv,?_⟩,jv⟩
            by_cases eq : v = z
            · subst v; exact fun e => hs (test.mp (e.resolve_left ne))
            exact (extra v hv eq).2
          obtain ⟨g,cg,gy,hg⟩ := assemble tb q (fun v => ok v ∨ v ∈ E) E N
            (by omega) make (fun _ h => Or.inr h)
          have clean (v) (hv : v ∈ B) (nv : v ≠ y) : ok (g v) :=
            (hg v hv nv).1.resolve_right fun he => (hg v hv nv).2 _ he (Or.inl rfl)
          refine ⟨g,cg,by rw [gy]; exact (ap _ fx).symm,?_,fun v hv nv => (clean v hv nv).2.2⟩
          intro v hv
          by_cases eq : v = y
          · rw [eq,gy]
            exact ⟨qf,fun u hu h => farE u hu q (Or.inl rfl) (near_symm h)⟩
          exact ⟨(clean v hv eq).2.1,(hg v hv eq).2⟩
      obtain ⟨g,cg,edge,safe,extra⟩ := graft
      have miss : ∀ u ∈ A, ∀ v ∈ B, u ≠ x ∨ v ≠ y → ¬ Near G (f u) (g v) := by
        intro u hu v hv h
        by_cases e : u = x
        · rw [e]; exact extra v hv (h.resolve_left (not_not.mpr e))
        exact (safe v hv).2 _ ⟨u,⟨hu,e⟩,rfl⟩
      obtain ⟨j,cj,ja,jb⟩ := glue cf cg dis cross edge miss
      refine ⟨j,cj,by rw [ja (root_mem ta)]; exact sub fx,?_⟩
      rintro v (hv|hv) ne
      · rw [ja hv]; exact fun w hw => away v hv ne w (Or.inr (Or.inl hw))
      · rw [jb hv]; exact (safe v hv).1

/-- Lemma 6. Its sampling input is the ε-net theorem used in Lemma 19. -/
theorem lemma6 [Finite W] (ht : T.IsTree) (L : System T a) (k : ℕ)
    (clique : ∀ i, (L.g i).G.cliqueNum ≤ k) (net : EpsilonNet) : Conclusion L := by
  classical
  let := Fintype.ofFinite W
  obtain ⟨l,_,hs⟩ := lemma19 ht k (4*(Nat.card W+1)) (by omega) net
  have sam : Samples L l := by
    intro i p hp pos C eq
    have result := hs (L.g i).G (L.free i) (clique i) C (fun S => p.mu S p.D)
      (p.empty _) (fun _ _ h => p.mono h (Set.Subset.refl _)) (fun _ _ => p.sub' _ _ _)
      (by rw [eq]; exact pos)
    rw [Nat.card_eq_fintype_card] at result ⊢
    exact result
  by_contra bad
  obtain ⟨m,hm⟩ := force L bad sam (Nat.card W) 0
  obtain ⟨i,p,hp,large⟩ := L.large m
  obtain ⟨x⟩ := ht.connected.nonempty
  obtain ⟨f,hf,_,_⟩ := hm x _ (plan_all ht x) (Set.ncard_le_card _) i p hp large ∅ (by simp)
  exact L.free i ⟨⟨⟨f,fun _ _ e => hf.inj trivial trivial e⟩,fun {u v} => hf.adj u trivial v trivial⟩⟩
end Shadow
end GS

/-! ### Upstream module `GSProof/Block.lean` -/

namespace GS
namespace Layer
open _root_.SimpleGraph Shadow Sampling

variable {W A : Type} {T : SimpleGraph W} {F : Graph → Prop} {k : ℕ} {β : ℕ → ℕ}
  {g : Graph} {r m : ℕ}

def hit (G : SimpleGraph A) (C D : Set A) := {x | x ∈ D ∧ ∃ y ∈ C, G.Adj x y}

def col (p : Blocks g r) (i : Fin r) := {y | ∃ b, y = p.pos (b,i)}
def shadow (G : SimpleGraph A) (C X : Set A) (x : A) := hit G (C ∩ G.neighborSet x) X

structure Ready (L : g.V → Finset A) (m : ℕ) (U : Set g.V)
    (J : Finset (Fin r)) (b : ℕ) (p : Blocks g r) : Prop where
  bricks : ∃ S, Bricks p L m S ∧ ∀ i, S i ⊆ U
  rows : p.X ⊆ U
  cnt : ∀ D, p.ρ D = D.ncard
  touch : ∀ x ∈ p.X, (p.support x).Nonempty
  low : ∀ i ∈ J, ∀ x ∈ p.X, χ g.G (shadow g.G (col p i) p.X x) ≤ b

theorem extendReady {L : g.V → Finset A} {U U' : Set g.V}
    {J : Finset (Fin r)} {b b' : ℕ} {p : Blocks g r}
    (hp : Ready L m U J b p) (hu : U ⊆ U') (hb : b ≤ b') :
    Ready L m U' J b' p := by
  obtain ⟨S,br,inc⟩ := hp.bricks
  exact ⟨⟨S,br,fun i => (inc i).trans hu⟩,hp.rows.trans hu,hp.cnt,hp.touch,
    fun i hi x hx => (hp.low i hi x hx).trans hb⟩

/-- Restrict the rows, blocks and positions, provided that every contact
with a retained block is witnessed at some retained position. -/
theorem restrictReady {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready L m U J b p)
    (D : Set p.B) (Y : Set g.V) (sub : Y ⊆ p.X)
    {s : ℕ} (f : Fin s ↪ Fin r)
    (preserve : ∀ x ∈ Y, ∀ j ∈ D ∩ p.support x, ∃ i, g.G.Adj x (p.pos (j,f i)))
    (touch : ∀ x ∈ Y, ∃ j ∈ D, j ∈ p.support x) :
    ∃ q : Blocks g s, q.X = Y ∧ Ready L m U ∅ 0 q ∧
      ∀ i, col q i = {y | ∃ j ∈ D, y = p.pos (j,f i)} := by
  classical
  let := p.fin
  obtain ⟨S,br,inc⟩ := hp.bricks
  let pos : D × Fin s ↪ g.V :=
    ⟨fun z => p.pos (z.1.val,f z.2),fun _ _ e =>
      Prod.ext (Subtype.ext (congrArg Prod.fst (p.pos.injective e)))
        (f.injective (congrArg Prod.snd (p.pos.injective e)))⟩
  let q : Blocks g s :=
    ⟨Y,D,inferInstance,pos,fun _ he => p.outside _ (sub he),
      fun i x y => p.independent (f i) x y, Set.ncard,
      fun _ _ h => Set.ncard_le_ncard h, Set.ncard_union_le, fun _ => le_rfl⟩
  have bq : Bricks q L m (fun j => S j.val) :=
    ⟨fun j i => br.position _ _, fun j x hx => br.outside _ _ (sub hx),
      fun x hx j y hy e => preserve x hx _ ⟨j.property,br.marked x (sub hx) _ y hy e⟩,
      fun j l ne => br.apart j.val l.val (fun e => ne (Subtype.ext e)),fun j => br.opposite _⟩
  refine ⟨q,rfl,⟨⟨_,bq,fun j => inc j.val⟩,sub.trans hp.rows,fun _ => rfl,?_,by simp⟩,?_⟩
  · intro x hx
    obtain ⟨j,hj,hxj⟩ := touch x hx
    exact ⟨(⟨j,hj⟩ : D),preserve x hx _ ⟨hj,hxj⟩⟩
  · intro i
    ext y
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨(⟨j,hj⟩ : D),rfl⟩

theorem smallPositions {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready L m U J b p)
    (i : Fin r) (D : Set p.B) :
    ∃ q : Blocks g (r-1), q.X = p.rows D \ p.rowsAt D i ∧ Ready L m U ∅ 0 q := by
  classical
  let H := Finset.univ.erase i
  let e := Fintype.equivFinOfCardEq (α := H) (n:=r-1) (by simp [H])
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let Y := p.rows D \ p.rowsAt D i
  have keep (x) (hx : x ∈ Y) (j) (hj : j ∈ D ∩ p.support x) :
      ∃ v, g.G.Adj x (p.pos (j,f v)) := by
    obtain ⟨v,hv⟩ := hj.2
    have hv' : v ∈ H := Finset.mem_erase.mpr ⟨fun he => hx.2 ⟨hx.1.1,j,hj.1,he ▸ hv⟩,
      Finset.mem_univ _⟩
    refine ⟨e ⟨v,hv'⟩,?_⟩
    change g.G.Adj x (p.pos (j,(e.symm (e ⟨v,hv'⟩)).val))
    rwa [e.symm_apply_apply]
  obtain ⟨q,eq,ok,_⟩ := restrictReady hp D Y (fun _ h => h.1.1) f keep (fun _ h => h.1.2)
  exact ⟨q,eq,ok⟩

structure Zone (g : ℕ → Graph) where
  i : ℕ
  U : Set (g i).V

namespace Zone
variable {g : ℕ → Graph}

instance : Preorder (Zone g) where
  le x y := ∃ e : x.i = y.i, ∀ v ∈ x.U, e ▸ v ∈ y.U
  le_refl x := ⟨rfl,fun _ h => h⟩
  le_trans := by
    rintro ⟨i,U⟩ ⟨j,Y⟩ ⟨k,Z⟩ ⟨e,h⟩ ⟨e',h'⟩
    dsimp at e e'
    subst j k
    exact ⟨rfl,fun v hv => h' _ (h _ hv)⟩

noncomputable def size (x : Zone g) := χ (g x.i).G x.U

theorem smaller (x : Zone g) (D : Set (g x.i).V) (hd : D ⊆ x.U) :
    (⟨x.i,D⟩ : Zone g) ≤ x := ⟨rfl,fun _ h => hd h⟩

variable {A : ℕ → Type} (L : ∀ i, (g i).V → Finset (A i)) (m : ℕ)

noncomputable def out (J : Finset (Fin r)) (x : Zone g) (b : ℕ) :=
  sSup {n : ℕ | ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧
    n = χ (g x.i).G p.X}

theorem exceeds {J : Finset (Fin r)} {x : Zone g} {n b : ℕ} :
    n < out L m J x b ↔ ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧
      n < χ (g x.i).G p.X := by
  unfold out
  constructor
  · intro h; by_contra! bad
    apply h.not_ge; apply csSup_le'; rintro _ ⟨p,hp,rfl⟩; exact bad p hp
  · rintro ⟨p,hp,h⟩
    apply lt_of_lt_of_le h
    refine le_csSup (s := {n : ℕ | ∃ p : Blocks (g x.i) r, Ready (L x.i) m x.U J b p ∧ n = χ (g x.i).G p.X}) ?_ ⟨p,hp,rfl⟩
    refine ⟨x.size,?_⟩
    rintro _ ⟨q,hq,rfl⟩; exact chi_mono _ hq.rows

theorem out_mono (J : Finset (Fin r)) {x y : Zone g} (h : x ≤ y) (b : ℕ) :
    out L m J x b ≤ out L m J y b := by
  rcases x with ⟨i,U⟩
  rcases y with ⟨j,Y⟩
  rcases h with ⟨e,he⟩
  change i = j at e
  subst j
  by_contra! bad
  obtain ⟨p,hp,gt⟩ := (exceeds L m).mp bad
  exact (lt_irrefl _ ((exceeds L m (x:=⟨i,Y⟩) (J:=J) (b:=b)).mpr ⟨p,extendReady hp (U' := Y) (fun _ h => he _ h) le_rfl,gt⟩))

def Attain (r : ℕ) : Prop :=
  ∃ S : Set (Zone g), LargeClosed size S ∧ Unavoidable size S (out L m (∅ : Finset (Fin r))) 0

theorem minimum {u : ℕ} (hu : Attain L m u) :
    ∃ r a : ℕ, 0 < r ∧ ∃ S : Set (Zone g), LargeClosed size S ∧
      Unavoidable size S (out L m (∅ : Finset (Fin r))) 0 ∧
      ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a := by
  classical
  have ex : ∃ r, Attain L m r := ⟨u,hu⟩
  let r := Nat.find ex
  obtain ⟨S,hs,un⟩ := (Nat.find_spec ex : Attain L m r)
  have hr : 0 < r := by
    obtain ⟨n,h⟩ := un 0
    obtain ⟨x,hx,hn⟩ := hs.1 n
    obtain ⟨p,hp,big⟩ := (exceeds L m).mp (h x hx hn)
    have hn : p.X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,chi_zero] at big; exact Nat.lt_irrefl _ big)
    obtain ⟨y,hy⟩ := hn
    obtain ⟨b,i,_⟩ := hp.touch y hy
    exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have bad : ¬Unavoidable size S (out L m (∅ : Finset (Fin (r-1)))) 0 :=
    fun h => (Nat.find_min ex (show r-1 < r by omega)) ⟨S,hs,h⟩
  unfold Unavoidable at bad
  push Not at bad
  obtain ⟨a,ha⟩ := bad
  let R := {x ∈ S | out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a}
  refine ⟨r,a,hr,R,⟨?_,?_⟩,?_,fun _ h => h.2⟩
  · intro n
    obtain ⟨x,hx,hg,hb⟩ := ha n
    exact ⟨x,⟨hx,hb⟩,hg⟩
  · intro x y hx he
    exact ⟨hs.2 hx.1 he,(out_mono L m _ he 0).trans hx.2⟩
  · intro m'
    obtain ⟨n,hn⟩ := un m'
    exact ⟨n,fun x hx => hn x hx.1⟩

theorem defect {S : Set (Zone g)} {a : ℕ}
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a)
    {x : Zone g} (hx : x ∈ S) {p : Blocks (g x.i) r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready (L x.i) m x.U J b p)
    (D : Set p.B) (i : Fin r) :
    χ (g x.i).G (p.rows D \ p.rowsAt D i) ≤ a := by
  obtain ⟨q,eq,ok⟩ := smallPositions hp i D
  rw [← eq]
  exact le_of_not_gt fun h => (less x hx).not_gt ((exceeds L m).mpr ⟨q,ok,h⟩)
end Zone

theorem costFar (a : Normal T k F β) (hg : F g) (E : Set g.V) :
    χ g.G {y | ¬ Far g.G E y} ≤ E.ncard * (β 1 + 1) := by
  classical
  let N := fun x => {y | g.G.Adj x y} ∪ {y | y = x}
  have ne (x) : χ g.G (N x) ≤ β 1 + 1 :=
    (chi_union _ _ _).trans (Nat.add_le_add ((chi_le _ _ _).mpr (localFromM a _ hg x))
      (nameTrace _ _))
  let := Fintype.ofFinite E
  have inc : {y | ¬ Far g.G E y} ⊆ {y | ∃ x ∈ E.toFinset, y ∈ N x} := by
    intro y hy
    by_contra hn
    apply hy
    intro x hx h
    exact hn ⟨x,Set.mem_toFinset.mpr hx,Or.symm (h.imp Eq.symm id)⟩
  exact (chi_mono _ inc).trans ((chi_cover _ _ N _ (fun x _ => ne x)).trans (by simp))

noncomputable def canon (p : Blocks g r) (i : Fin r) : Pair g.G where
  C := col p i
  D := p.X
  mu Q Z := χ g.G (hit g.G Q Z)
  empty Z := by simp [hit,chi_zero]
  empty' Q := by simp [hit,chi_zero]
  mono hq hz := by
    apply chi_mono
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hz hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (chi_mono _ (U := hit g.G Q A ∪ hit g.G Q B) ?_) (chi_union _ _ _)
    rintro x ⟨hx,h⟩
    exact hx.imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h⟩)
  sub' A B Z := by
    refine le_trans (chi_mono _ (U := hit g.G A Z ∪ hit g.G B Z) ?_) (chi_union _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨b,rfl⟩ h
    exact p.outside _ h
  indep := by
    apply g.G.isIndepSet_iff.mpr
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _
    exact p.independent _ _ _

def ambient (a : Normal T k F β) (hg : F g) (L : g.V → Finset A)
    (m : ℕ) (U : Set g.V) (J : Finset (Fin r)) (b : ℕ) (i : Fin r) : World g.G (β 1 + 1) where
  ok q := ∃ p, Ready L m U J b p ∧ q.C ⊆ col p i ∧ q.D ⊆ p.X ∧
    ∀ Q Z, q.mu Q Z = χ g.G (hit g.G Q Z)
  trim := by
    rintro q ⟨p,hp,hc,hd,hm⟩ Q Z hq hz
    exact ⟨p,hp,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨p,hp,hc,hd,hm⟩ x _
    rw [hm]
    apply le_trans _ (Nat.le_succ _)
    apply le_trans _ ((chi_le _ _ _).mpr (localFromM a _ hg x))
    apply chi_mono
    rintro _ ⟨_,_,(rfl : _ = x),e⟩
    exact e.symm
  cost := by
    rintro q ⟨p,hp,hc,hd,hm⟩ E
    rw [hm]
    refine le_trans (chi_mono _ ?_) (costFar a hg E)
    exact fun _ h => h.1.2

theorem improveReady {L : g.V → Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b b' : ℕ} (hp : Ready L m U J b p)
    (q : Pair g.G) (i : Fin r) (hc : q.C ⊆ col p i) (hd : q.D ⊆ p.X)
    (hm : ∀ Q Z, q.mu Q Z = χ g.G (hit g.G Q Z))
    (low : ∀ x ∈ q.D, q.value x ≤ b') :
    ∃ z : Blocks g r, Ready L m U (insert i J) (max b' b) z ∧ q.total = χ g.G z.X := by
  classical
  let D := {j | p.pos (j,i) ∈ q.C}
  let Y := hit g.G q.C q.D
  have sub : Y ⊆ p.X := fun _ h => hd h.1
  have touch : ∀ x ∈ Y, ∃ j ∈ D, j ∈ p.support x := by
    rintro x ⟨_,y,hy,e⟩
    obtain ⟨j,rfl⟩ := hc hy
    exact ⟨j,hy,i,e⟩
  obtain ⟨z,ex,hz,ec⟩ := restrictReady hp D Y sub (Function.Embedding.refl (Fin r))
    (fun _ _ _ h => h.2) touch
  have sub' : z.X ⊆ q.D := by rw [ex]; exact fun _ h => h.1
  refine ⟨z,⟨hz.bricks,hz.rows,hz.cnt,hz.touch,?_⟩,?_⟩
  · intro j hj x hx
    rw [ec]
    rcases Finset.mem_insert.mp hj with rfl | h
    · have hlow := low x (sub' hx)
      unfold Pair.value at hlow
      rw [hm] at hlow
      apply le_trans _ (le_max_of_le_left hlow)
      apply chi_mono
      rintro _ ⟨hy,_,⟨⟨k,hk,rfl⟩,he⟩,ha⟩
      exact ⟨sub' hy,_,⟨hk,he⟩,ha⟩
    · apply le_trans _ (le_max_of_le_right (hp.low j h x (hd (sub' hx))))
      apply chi_mono
      rintro _ ⟨hy,_,⟨⟨k,_,rfl⟩,he⟩,ha⟩
      exact ⟨hd (sub' hy),_,⟨⟨k,rfl⟩,he⟩,ha⟩
  · unfold Pair.total; rw [hm,ex]

namespace Zone
variable {g : ℕ → Graph} {A : ℕ → Type} (L : ∀ i, (g i).V → Finset (A i)) (m : ℕ)
variable (a : Normal T k F β) (hg : ∀ i, F (g i))
    (lemma6 : ∀ a (S : Shadow.System T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)

theorem total {x : Zone g} {p : Blocks (g x.i) r} {J : Finset (Fin r)} {b c : ℕ}
    (hp : Ready (L x.i) m x.U J b p) (i : Fin r)
    (hd : χ (g x.i).G (p.rows Set.univ \ p.rowsAt Set.univ i) ≤ c) :
    χ (g x.i).G p.X ≤ (canon p i).total + c := by
  refine le_trans (chi_mono _ (U := hit (g x.i).G (col p i) p.X ∪
    (p.rows Set.univ \ p.rowsAt Set.univ i)) ?_)
    ((chi_union _ _ _).trans (Nat.add_le_add le_rfl hd))
  intro y hy
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨j,hj⟩ := hp.touch _ hy
  refine ⟨⟨hy,j,trivial,hj⟩,?_⟩
  rintro ⟨_,l,_,e⟩
  exact hn ⟨hy,_,⟨l,rfl⟩,e⟩

include a hg lemma6 in
theorem supply {S : Set (Zone g)} (hs : LargeClosed size S)
    {J : Finset (Fin r)} {b c : ℕ} (un : Unavoidable size S (out L m J) b)
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ c)
    (i : Fin r) :
    ∃ w : ℕ, ∀ n, ∃ x ∈ S, n < out L m (insert i J) x w := by
  classical
  let w := fun x : S => ambient a (hg x.val.i) (L x.val.i) m x.val.U J b i
  have large : ∀ l, ∃ x : S, ∃ q, (w x).ok q ∧ l < q.total := by
    intro l
    obtain ⟨n,hn⟩ := un (l+c)
    obtain ⟨x,hx,gt⟩ := hs.1 n
    obtain ⟨p,hp,big⟩ := (exceeds L m).mp (hn x hx gt)
    have := total L m hp i (defect L m less hx hp Set.univ i)
    refine ⟨⟨x,hx⟩,canon p i,⟨p,hp,Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,?_⟩
    omega
  have ex : ∃ R : Shadow.System T (β 1+1), R.I = S ∧
      ((∀ i, (R.g i).G.cliqueNum ≤ k) ∧ (Shadow.Conclusion R →
        ∃ w : ℕ, ∀ n, ∃ x ∈ S, n < out L m (insert i J) x w)) := by
    refine ⟨⟨S,fun x => g x.val.i,fun _ => a.free _ (hg _),w,large,?_⟩,rfl,
      (fun x => a.clique _ (hg x.val.i)),?_⟩
    · intro t l
      obtain ⟨n,hn⟩ := un (l+c)
      refine ⟨n+t*(β 1+1),?_⟩
      rintro x q ⟨p,hp,hc,hd,hm⟩ big E he
      let G := (g x.val.i).G
      let Y := {y | y ∈ hit G q.C q.D ∧ Far G E y}
      have hY : Y ⊆ x.val.U := fun y hy => hp.rows (hd hy.1.1)
      have ylarge : n < χ G Y := by
        have inc : hit G q.C q.D ⊆ Y ∪ {y | ¬ Far G E y} :=
          fun y hy => (em (Far G E y)).imp_left (fun h => ⟨hy,h⟩)
        have cc := (costFar a (hg x.val.i) E).trans (Nat.mul_le_mul_right (β 1+1) he)
        have calc' : q.total ≤ χ G Y + t*(β 1+1) := by
          unfold Pair.total; rw [hm]
          exact (chi_mono _ inc).trans ((chi_union _ _ _).trans (Nat.add_le_add le_rfl cc))
        exact Nat.lt_of_add_lt_add_right (big.trans_le calc')
      let z : Zone g := ⟨x.val.i,Y⟩
      have hz : z ∈ S := hs.2 x.property (smaller _ _ hY)
      obtain ⟨q',hq,gt⟩ := (exceeds L m).mp (hn z hz ylarge)
      have hh := total L m hq i (defect L m less hz hq Set.univ i)
      refine ⟨canon q' i,⟨q',extendReady hq hY le_rfl,Set.Subset.refl _,Set.Subset.refl _,
        fun _ _ => rfl⟩,?_,(fun _ h => (hq.rows h).1.1),?_,?_⟩
      · exact Nat.lt_of_add_lt_add_right (gt.trans_le hh)
      · rintro y ⟨j,rfl⟩
        obtain ⟨B,br,inside⟩ := hq.bricks
        have mem : q'.pos (j,i) ∈ Y := inside j (br.position _ _)
        exact ⟨fun h => Set.disjoint_left.mp q.sep h mem.1.1,mem.2⟩
      · intro Z hz'
        rw [hm]
        apply chi_mono
        exact fun y hy => ⟨hy.1,(hq.rows (hz' hy.1)).1.2⟩
    · rintro ⟨v,hv⟩
      refine ⟨max v b,?_⟩
      intro l
      obtain ⟨x,q,⟨p,hp,hc,hd,hm⟩,gt,low⟩ := hv l
      obtain ⟨z,hz,eq⟩ := improveReady hp q i hc hd hm low
      exact ⟨x.val,x.property,(exceeds L m).mpr ⟨z,hz,gt.trans_eq eq⟩⟩
  obtain ⟨R,_,hr,final⟩ := ex
  exact final (lemma6 _ R hr)

include a hg lemma6 in
theorem impose (J : Finset (Fin r)) {S : Set (Zone g)} (hs : LargeClosed size S)
    {c : ℕ} (un : Unavoidable size S (out L m (∅ : Finset (Fin r))) 0)
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ c) :
    ∃ R ⊆ S, LargeClosed size R ∧ ∃ b, Unavoidable size R (out L m J) b := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨S,Set.Subset.refl _,hs,0,un⟩
  | @insert i J _ ih =>
    obtain ⟨R,sub,hr,b,hb⟩ := ih
    let sz := fun x : R => size x.val
    have lift (D : Set R) (hd : LargeClosed sz D) :
        LargeClosed size (Subtype.val '' D) := by
      constructor
      · intro n
        obtain ⟨x,hx,h⟩ := hd.1 n
        exact ⟨x.val,⟨x,hx,rfl⟩,h⟩
      · rintro _ y ⟨x,hx,rfl⟩ hy
        exact ⟨⟨y,hr.2 x.property hy⟩,hd.2 hx hy,rfl⟩
    let out' := fun x : R => out L m (insert i J) x.val
    have give (D : Set R) (hd : LargeClosed sz D) :
        ∃ w, ∀ n, ∃ x ∈ D, n < out' x w := by
      have sub' : Subtype.val '' D ⊆ R := Set.image_subset_iff.mpr fun x _ => x.property
      have hu : Unavoidable size (Subtype.val '' D) (out L m J) b := by
        intro l
        obtain ⟨n,hn⟩ := hb l
        exact ⟨n,fun x hx => hn x (sub' hx)⟩
      obtain ⟨w,hw⟩ := supply L m a hg lemma6 (lift D hd) hu
        (fun x hx => less x (sub (sub' hx))) i
      refine ⟨w,?_⟩
      intro n
      obtain ⟨_,⟨x,hx,rfl⟩,gt⟩ := hw n
      exact ⟨x,hx,gt⟩
    obtain ⟨D,hd,w,hw⟩ := selection sz out' (fun {x y} h => out_mono L m (insert i J) (x:=x.val) (y:=y.val) h)
      (fun n => by obtain ⟨x,hx,gt⟩ := hr.1 n; exact ⟨⟨x,hx⟩,gt⟩) give
    refine ⟨Subtype.val '' D,Set.image_subset_iff.mpr (fun x _ => sub x.property),
      lift _ hd,w,?_⟩
    intro l
    obtain ⟨n,hn⟩ := hw l
    refine ⟨n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx

theorem regular {S : Set (Zone g)} {a : ℕ}
    (less : ∀ x ∈ S, out L m (∅ : Finset (Fin (r-1))) x 0 ≤ a)
    {x : Zone g} (hx : x ∈ S) {p : Blocks (g x.i) r}
    {b : ℕ} (hp : Ready (L x.i) m x.U Finset.univ b p) :
    p.Regular (r*(a+b)+a) (fun t => t+1) := by
  classical
  let := p.fin
  refine ⟨?_,fun D i => (defect L m less hx hp D i).trans (Nat.le_add_left _ _),?_⟩
  · intro y hy
    let D := fun i => {j | (g x.i).G.Adj y (p.pos (j,i))}
    have cost (i) : χ (g x.i).G (p.rows (D i)) ≤ a+b := by
      have inc : p.rows (D i) ⊆ (p.rows (D i) \ p.rowsAt (D i) i) ∪
          shadow (g x.i).G (col p i) p.X y := by
        intro z hz
        apply or_iff_not_imp_left.mpr
        intro hn
        obtain ⟨_,j,hj,he⟩ : z ∈ p.rowsAt (D i) i :=
          by_contra fun h => hn ⟨hz,h⟩
        exact ⟨hz.1,_,⟨⟨j,rfl⟩,hj⟩,he⟩
      exact (chi_mono _ inc).trans ((chi_union _ _ _).trans
        (Nat.add_le_add (defect L m less hx hp _ i) (hp.low i (Finset.mem_univ _) y hy)))
    have inc : p.rows (p.support y) ⊆ {z | ∃ i ∈ Finset.univ, z ∈ p.rows (D i)} := by
      rintro z ⟨hz,j,⟨i,hi⟩,hj⟩
      exact ⟨i,Finset.mem_univ _,hz,j,hi,hj⟩
    apply (chi_mono _ inc).trans
    apply (chi_cover _ _ _ (a+b) (fun i _ => cost i)).trans
    simp
  · intro t U ht
    rw [hp.cnt] at ht
    obtain ⟨D,hd,eq⟩ := Set.exists_subset_card_eq (s:=U) (show t+1 ≤ U.ncard from ht)
    exact ⟨D,hd,eq.le,by rw [hp.cnt,eq]; omega⟩
end Zone

/-- Consequence needed from Claim 7 and a maximal packing. No shadow
bounds or fixed large degrees are required for these configurations. -/
def Packing (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∀ (g : ℕ → Graph) (A : ℕ → Type)
    (L : ∀ n, (g n).V → Finset (A n)), (∀ n, F (g n)) →
    (∀ n, n < χ (g n).G Set.univ) → (∀ n x, (L n x).card ≤ t) →
    (∀ n x, (L n x).Nonempty) → (∀ n a, χ (g n).G {x | a ∈ L n x} ≤ b) →
    (∀ n, ¬ Private (g n).G (L n) d (h+1)) →
    ∃ u : ℕ, Zone.Attain L m u

theorem fromPacking {h : ℕ} (a : Normal T k F β)
    (lemma6 : ∀ a (S : Shadow.System T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)
    (pack : Packing F h) : BlockSelection F h := by
  classical
  intro d hd t b m g A L hg big width ne tr bad
  obtain ⟨u,hu⟩ := pack d hd t b m g A L hg big width ne tr bad
  obtain ⟨r,c,hr,S,hs,un,less⟩ := Zone.minimum L m hu
  obtain ⟨R,sub,hl,w,hu⟩ := Zone.impose L m a hg lemma6 Finset.univ hs un less
  refine ⟨r,r*(c+w)+c,hr,?_⟩
  intro N
  obtain ⟨n,hn⟩ := hu N
  obtain ⟨x,hx,gt⟩ := hl.1 n
  obtain ⟨p,hp,large⟩ := (Zone.exceeds L m).mp (hn x hx gt)
  obtain ⟨D,br,_⟩ := hp.bricks
  exact ⟨x.i,p,Zone.regular L m less (sub hx) hp,hp.cnt,hp.touch,large,D,br⟩

def Single (g : Graph) (L : g.V → Finset A) (m : ℕ) (v : Fin r → g.V) : Prop :=
  Function.Injective v ∧
  ∀ y ∈ Set.range v, ∃ B : Finset g.V, 2*m ≤ B.card ∧
    (∀ z ∈ B, z ∈ Set.range v ∧ g.G.Adj y z) ∧
    ∀ z ∈ B, ∀ w ∈ B, z ≠ w → ¬ g.G.Adj z w ∧ Disjoint (L z) (L w)

theorem maximalPack {u n : ℕ} (hu : 0 < u) (L : g.V → Finset A) (m : ℕ)
    (U : Set g.V) (claim : ∀ Y ⊆ U, n < χ g.G Y →
      ∃ v : Fin u → g.V, Set.range v ⊆ Y ∧ Single g L m v) :
    ∃ p : Blocks g u, Ready L m U ∅ 0 p ∧ χ g.G U ≤ u + χ g.G p.X + n := by
  classical
  let apart := fun (v w : Fin u → g.V) =>
    ∀ i j, v i ≠ w j ∧ ¬ g.G.Adj (v i) (w j)
  let : Std.Symm apart := ⟨fun v w h i j => ⟨(h j i).1.symm,fun e => (h j i).2 e.symm⟩⟩
  let M := {H : Set (Fin u → g.V) | H.Pairwise apart ∧
    ∀ v ∈ H, Set.range v ⊆ U ∧ Single g L m v}
  obtain ⟨H,good,maximal⟩ := (Set.toFinite M).exists_maximal
    (show M.Nonempty from ⟨∅,by simp [M]⟩)
  let Z := {x | ∃ v ∈ H, ∃ i, v i = x}
  let X := {x | x ∈ U ∧ x ∉ Z ∧ ∃ y ∈ Z, g.G.Adj x y}
  let Y := {x | x ∈ U ∧ x ∉ Z ∧ ∀ y ∈ Z, ¬ g.G.Adj x y}
  have residual : χ g.G Y ≤ n := by
    by_contra! hc
    obtain ⟨v,inc,sv⟩ := claim Y (fun _ h => h.1) hc
    have ins : insert v H ∈ M := by
      refine ⟨Set.pairwise_insert_of_symm.mpr ⟨good.1,?_⟩,?_⟩
      · intro w hw _ i j
        have h := inc (Set.mem_range_self i)
        have z : w j ∈ Z := ⟨w,hw,j,rfl⟩
        exact ⟨fun e => h.2.1 (e.symm ▸ z),h.2.2 _ z⟩
      · rintro w (rfl|hw)
        · exact ⟨fun _ h => (inc h).1,sv⟩
        · exact good.2 _ hw
    have hv := maximal ins (show H ⊆ insert v H from Set.subset_insert _ _)
    exact (inc (Set.mem_range_self ⟨0,hu⟩)).2.1 ⟨v,hv (Set.mem_insert _ _),_,rfl⟩
  have cost : χ g.G Z ≤ u := by
    let P := fun i => {x | ∃ v ∈ H, v i = x}
    have one (i : Fin u) : χ g.G (P i) ≤ 1 := by
      refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
      rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
      exact ((good.1 hv hw (fun a => e.ne (congrFun a i)) i i).2 e).elim
    have inc : Z ⊆ {x | ∃ i ∈ Finset.univ, x ∈ P i} := by
      rintro _ ⟨v,hv,i,rfl⟩
      exact ⟨i,Finset.mem_univ _,v,hv,rfl⟩
    exact (chi_mono _ inc).trans ((chi_cover _ _ P 1 (fun i _ => one i)).trans (by simp))
  let pos : H × Fin u ↪ g.V := by
    refine ⟨fun z => z.1.val z.2,?_⟩
    rintro ⟨⟨v,hv⟩,i⟩ ⟨⟨w,hw⟩,j⟩ (e : v i = w j)
    have eq : v = w := by_contra fun ne => (good.1 hv hw ne i j).1 e
    subst w
    exact Prod.ext rfl ((good.2 v hv).2.1 e)
  let p : Blocks g u :=
    ⟨X,H,inferInstance,pos,fun z hx => hx.2.1 ⟨_,z.1.property,z.2,rfl⟩,
      fun i a b e => (good.1 a.property b.property
        (fun h => e.ne (congrFun h i)) i i).2 e, Set.ncard,
      fun _ _ h => Set.ncard_le_ncard h,Set.ncard_union_le,fun _ => le_rfl⟩
  have br : Bricks p L m (fun j => Set.range j.val) := by
    refine ⟨fun j i => ⟨i,rfl⟩,?_,?_,?_,fun j => (good.2 _ j.property).2.2⟩
    · rintro j _ hx ⟨i,rfl⟩
      exact hx.2.1 ⟨_,j.property,i,rfl⟩
    · rintro x hx j _ ⟨i,rfl⟩ e; exact ⟨i,e⟩
    · rintro j l ne _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
      exact good.1 j.property l.property (fun e => ne (Subtype.ext e)) i k
  refine ⟨p,⟨⟨_,br,fun j => (good.2 _ j.property).1⟩,fun _ h => h.1,
    fun _ => rfl,?_,by simp⟩,?_⟩
  · rintro x ⟨_,_,_,⟨v,hv,i,rfl⟩,he⟩
    exact ⟨(⟨v,hv⟩ : H),i,he⟩
  · have inc : U ⊆ (Z ∪ X) ∪ Y := by
      intro x hx
      by_cases hz : x ∈ Z
      · exact Or.inl (Or.inl hz)
      by_cases hn : ∃ y ∈ Z, g.G.Adj x y
      · exact Or.inl (Or.inr ⟨hx,hz,hn⟩)
      exact Or.inr ⟨hx,hz,fun y hy e => hn ⟨y,hy,e⟩⟩
    exact (chi_mono _ inc).trans ((chi_union _ _ _).trans (Nat.add_le_add
      ((chi_union _ _ _).trans (Nat.add_le_add cost le_rfl)) residual))

/-- Claim 7, stated for bad instances with a uniform choice of block size.
The proof only needs the disjoint-list stars on the opposite side of each
vertex of the block. An induced K_{2m,2m} with disjoint lists suffices. -/
def Claim7 (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ t b m : ℕ, ∃ u n : ℕ, 0 < u ∧
    ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ x, (L x).Nonempty) → (∀ a, χ g.G {x | a ∈ L x} ≤ b) →
    ¬ Private g.G L d (h+1) → ∀ Y : Set g.V, n < χ g.G Y →
      ∃ v : Fin u → g.V, Set.range v ⊆ Y ∧ Single g L m v

theorem packingOfClaim7 {h : ℕ} (cl : Claim7 F h) : Packing F h := by
  intro d hd t b m g A L hg big width ne tr bad
  obtain ⟨u,n,hu,claim⟩ := cl d hd t b m
  refine ⟨u,Set.univ,⟨fun i => ⟨⟨i,Set.univ⟩,trivial,big i⟩,fun _ _ _ _ => trivial⟩,?_⟩
  intro l
  refine ⟨u+l+n,?_⟩
  intro x _ hx
  obtain ⟨p,hp,cost⟩ := maximalPack (n:=n) hu (L x.i) m x.U
    (fun Y _ => claim _ (hg _) _ (width _) (ne _) (tr _) (bad x.i) Y)
  refine (Zone.exceeds L m).mpr ⟨p,hp,?_⟩
  unfold Zone.size at hx
  omega

theorem fromClaim7 {h : ℕ} (a : Normal T k F β)
    (lemma6 : ∀ a (S : Shadow.System T a), (∀ i, (S.g i).G.cliqueNum ≤ k) → Shadow.Conclusion S)
    (cl : Claim7 F h) : BlockSelection F h :=
  fromPacking a lemma6 (packingOfClaim7 cl)

end Layer
end GS

/-! ### Upstream module `GSProof/Depth.lean` -/

namespace GS

/-- There is a long increasing induced path if each index has only
a bounded number of adjacent earlier indices. Distances are measured
backwards from the last index. -/
theorem depthPath (a j H : ℕ) (big : (a+1)^j < H) (rel : ℕ → ℕ → Prop)
    (consec : ∀ i, i < H → rel i (i+1))
    (few : ∀ i, i ≤ H → ∀ X : Finset ℕ, (∀ x ∈ X, x < i ∧ rel x i) → X.card ≤ a) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ p j ≤ H ∧
      ∀ i k, i < k → k ≤ j → (rel (p i) (p k) ↔ k = i+1) := by
  classical
  let N := fun i => insert i ((Finset.range i).filter (fun x => rel x i))
  let B : ℕ → Finset ℕ := Nat.rec {H} (fun _ S => S.biUnion N)
  have step (x n : ℕ) : x ∈ B (n+1) ↔ ∃ y ∈ B n, x = y ∨ x < y ∧ rel x y := by
    change x ∈ (B n).biUnion N ↔ _
    simp [N]
  have mono : Monotone B := monotone_nat_of_le_succ fun n x hx =>
    (step x n).mpr ⟨x,hx,Or.inl rfl⟩
  have bound (n x : ℕ) (hx : x ∈ B n) : x ≤ H := by
    induction n generalizing x with
    | zero => exact le_of_eq (Finset.mem_singleton.mp hx)
    | succ n ih =>
      obtain ⟨y,hy,e⟩ := (step _ _).mp hx
      exact le_trans (e.elim le_of_eq (fun e => e.1.le)) (ih _ hy)
  have card (n : ℕ) : (B n).card ≤ (a+1)^n := by
    induction n with
    | zero => change ({H} : Finset ℕ).card ≤ _; simp
    | succ n ih =>
      rw [pow_succ]
      refine le_trans (Finset.card_biUnion_le_card_mul (B n) N (a+1) ?_)
        (Nat.mul_le_mul_right _ ih)
      intro i hi
      refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (few i (bound n i hi) _ ?_) _)
      intro x hx
      simpa using hx
  have far : ∃ x, x < H ∧ x ∉ B j := by
    apply Classical.byContradiction
    intro bad
    push Not at bad
    have sub : Finset.range H ⊆ B j := fun x hx => bad x (Finset.mem_range.mp hx)
    have sz := (Finset.card_le_card sub).trans (card j)
    rw [Finset.card_range] at sz
    exact big.not_ge sz
  have reach (x : ℕ) (hx : x ≤ H) : ∃ n, x ∈ B n := by
    induction hx using Nat.decreasingInduction with
    | self => exact ⟨0,Finset.mem_singleton.mpr rfl⟩
    | of_succ x hx ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,(step _ _).mpr ⟨x+1,hn,Or.inr ⟨by omega,consec x hx⟩⟩⟩
  have build (n x : ℕ) (hx : x ∈ B n) (minim : ∀ m, x ∈ B m → n ≤ m) :
      ∃ p : ℕ → ℕ, StrictMono p ∧ p 0 = x ∧
        (∀ i, i ≤ n → p i ∈ B (n-i)) ∧
        ∀ i k, i < k → k ≤ n → (rel (p i) (p k) ↔ k = i+1) := by
    induction n generalizing x with
    | zero =>
      refine ⟨fun i => x+i,fun i k lt => by dsimp; omega,rfl,?_,fun i k lt le => by omega⟩
      intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact hx
    | succ n ih =>
      obtain ⟨y,hy,hxy⟩ := (step _ _).mp hx
      rcases hxy with e | ⟨lt,ed⟩
      · subst y
        exact False.elim (Nat.not_succ_le_self _ (minim n hy))
      have ym (m : ℕ) (hm : y ∈ B m) : n ≤ m :=
        Nat.le_of_succ_le_succ (minim (m+1) ((step _ _).mpr ⟨y,hm,Or.inr ⟨lt,ed⟩⟩))
      obtain ⟨q,hq,qy,qB,qrel⟩ := ih y hy ym
      let p : ℕ → ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i x q
      have hp : StrictMono p := by
        apply strictMono_nat_of_lt_succ
        rintro (_|i)
        · change x < q 0
          rwa [qy]
        · exact hq (Nat.lt_succ_self i)
      refine ⟨p,hp,rfl,?_,?_⟩
      · rintro (_|i) hi
        · exact hx
        · simpa [p] using qB i (by omega)
      · rintro (_|i) (_|k) hik hk
        · omega
        · change rel x (q k) ↔ _
          constructor
          · intro e
            have lt' : x < q k := lt.trans_le (qy ▸ hq.monotone (Nat.zero_le k))
            have low := minim (n-k+1) ((step _ _).mpr
              ⟨q k,qB k (by omega),Or.inr ⟨lt',e⟩⟩)
            omega
          · intro e
            have : k = 0 := by omega
            rwa [this,qy]
        · omega
        · exact (qrel i k (by omega) (by omega)).trans (by omega)
  obtain ⟨x,hx,farx⟩ := far
  have least (P : ℕ → Prop) (ex : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  obtain ⟨n,hn,hm⟩ := least (fun i => x ∈ B i) (reach x hx.le)
  obtain ⟨p,hp,_,pB,pe⟩ := build n x hn hm
  have large : j ≤ n := by
    by_contra! lt
    exact farx (mono lt.le hn)
  exact ⟨p,hp,bound _ _ (pB j large),fun i k h h' => pe i k h (h'.trans large)⟩

end GS

/-! ### Upstream module `GSProof/Claim.lean` -/

namespace GS
open _root_.SimpleGraph
namespace Layer

variable {d h k b t q m : ℕ} {W : Type} {T : SimpleGraph W} {F β}
  {g : Graph} {A : Type} {L : g.V → Finset A} {Y : Set g.V}

theorem pruneBad (a : Normal T k F β) (lb : ListBound T) (q b t : ℕ) (hq : 2 ≤ q) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
    (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, χ g.G {x | x ∈ Y ∧ ¬ Green g.G L q x Y} ≤ n := by
  classical
  obtain ⟨n,v⟩ := vertexOne a lb q hq t b
  refine ⟨n,?_⟩
  intro g hg A L width tr Y
  let S := {x | x ∈ Y ∧ ¬ Green g.G L q x Y}
  by_contra! large
  obtain ⟨f,hf⟩ := v (g.sub S) (a.hereditary _ hg S)
    (by rw [chi_sub]; exact large) (fun x : S => L x.val) (fun x => width x.val)
    (fun c => (chi_trace_sub g S {x | c ∈ L x}).trans
      ((chi_mono _ Set.inter_subset_right).trans (tr c)))
  let z := fun u => (show S from f u).val
  let y := fun i : Fin q => z (tip i)
  have inj : Function.Injective y := by
    intro i j e
    have e' : tip i = tip j := f.injective (Subtype.ext e)
    exact (List.cons.inj (congrArg Subtype.val e')).1
  apply (show S from f (root q)).property.2
  refine ⟨Finset.univ.image y,by rw [Finset.card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(show S from f (tip i)).property.1,
      f.map_rel_iff.mpr (show (Full q 1).Adj (root q) (tip i) from Or.inr ⟨i,rfl⟩)⟩
  · intro u hu w hw e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨fun he => ?_,hf (tip i) rfl (tip j) (fun h => e (congrArg z h))⟩
    have edge : (Full q 1).Adj (tip i) (tip j) := f.map_rel_iff.mp he
    simp [Full,tip] at edge

structure Weak (g : Graph) (L : g.V → Finset A) (Y : Set g.V) (d h : ℕ) where
  f : Addr d h → g.V
  mem : ∀ x, f x ∈ Y
  edge : ∀ x y, (Full d h).Adj x y → g.G.Adj (f x) (f y)
  sep : ∀ x y, x ≠ y → Disjoint (L (f x)) (L (f y))

theorem growStep (width : ∀ x, (L x).card ≤ t) (room : Room d h t < q)
    (w : Weak g L {x | x ∈ Y ∧ Green g.G L q x Y} d h) :
    Nonempty (Weak g L Y d (h+1)) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  choose B many hits pair using fun x : EndPt d h => (w.mem x.val).2
  let D := Finset.univ.biUnion fun x => L (w.f x)
  have small : D.card ≤ Nat.card (Addr d h) * t := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (w.f j))).trans
    simp [Nat.card_eq_fintype_card]
  obtain ⟨s,hs,ps⟩ := chooseAll (I := EndPt d h × Fin d) L (fun z => B z.1) D t width
    (fun z x hx y hy he => (pair z.1 x hx y hy he).2)
    (fun z => lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right small _) room) (many z.1))
  let j := fun x : Addr d (h+1) =>
    if hx : x.val.length ≤ h then w.f ⟨x.val,hx⟩ else
      s (exact_depth (d := d) (h := h) ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge hx)⟩).choose
  have old (x : Addr d h) : j (up x) = w.f x := by simp [j,up,x.property]
  have new (z : EndPt d h × Fin d) : j (child z) = s z := by
    unfold j
    rw [dite_eq_right (by rw [child_depth]; omega)]
    apply congrArg s
    apply child_inj
    exact (exact_depth ⟨child z,child_depth z⟩).choose_spec.symm
  have sep (z : EndPt d h × Fin d) (x : Addr d h) : Disjoint (L (s z)) (L (w.f x)) :=
    (hs z).2.mono_right (Finset.subset_biUnion_of_mem (fun u => L (w.f u)) (Finset.mem_univ x))
  refine ⟨j,?_,?_,?_⟩
  · intro x
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩
    · rw [old]; exact (w.mem u).1
    · rw [new]; exact (hits z.1 _ (hs z).1).1
  · intro x y e
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩ <;>
      rcases split y with ⟨v,rfl⟩|⟨r,rfl⟩ <;> simp only [old,new]
    · exact w.edge u v e
    · rw [(adj_up_child _ _).mp e]; exact (hits r.1 _ (hs r).1).2
    · rw [(adj_up_child _ _).mp e.symm]; exact (hits z.1 _ (hs z).1).2.symm
    · exact (child_indep _ _ e).elim
  · intro x y ne
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩ <;>
      rcases split y with ⟨v,rfl⟩|⟨r,rfl⟩ <;> simp only [old,new]
    · exact w.sep u v (fun e => ne (congrArg up e))
    · exact (sep _ _).symm
    · exact sep _ _
    · exact ps z r (fun e => ne (congrArg child e))

theorem grow (a : Normal T k F β) (lb : ListBound T) (d h b t : ℕ) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
      (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, n < χ g.G Y → Nonempty (Weak g L Y d h) := by
  classical
  induction h with
  | zero =>
    refine ⟨0,?_⟩
    intro g hg A L _ _ Y big
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show Y ≠ ∅ by
      rintro rfl; rw [chi_zero] at big; omega)
    obtain ⟨f,hf⟩ := point g.G x d
    exact ⟨f,fun z => (hf z).symm ▸ hx,fun _ _ => f.map_rel_iff.mpr,
      fun u v h => (h (f.injective ((hf u).trans (hf v).symm))).elim⟩
  | succ h ih =>
    obtain ⟨n,build⟩ := ih
    let q := Room d h t + 2
    obtain ⟨l,prune⟩ := pruneBad a lb q b t (by unfold q; omega)
    refine ⟨n+l,?_⟩
    intro g hg A L width tr Y big
    let S := {x | x ∈ Y ∧ Green g.G L q x Y}
    let R := {x | x ∈ Y ∧ ¬ Green g.G L q x Y}
    have inc : Y ⊆ S ∪ R := fun x hx => (em (Green g.G L q x Y)).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have cost := (chi_mono g.G inc).trans
      ((chi_union _ _ _).trans (Nat.add_le_add_left (prune _ hg _ width tr Y) _))
    obtain ⟨w⟩ := build _ hg _ width tr S (by omega)
    exact growStep width (by unfold q; omega) w

open Thinning

def Weak.Uniform (w : Weak g L Y d h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (g.G.Adj (w.f x) (w.f y) ↔ g.G.Adj (w.f u) (w.f v))

theorem growUniform (a : Normal T k F β) (lb : ListBound T) (d h b t : ℕ) :
    ∃ n : ℕ, ∀ g, F g → ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ t) →
      (∀ c, χ g.G {x | c ∈ L x} ≤ b) → ∀ Y, n < χ g.G Y → ∃ w : Weak g L Y d h, w.Uniform := by
  classical
  obtain ⟨D,thin⟩ := pairs Prop d h
  obtain ⟨n,build⟩ := grow a lb D h b t
  refine ⟨n,?_⟩
  intro g hg A L width tr Y big
  obtain ⟨w⟩ := build _ hg _ width tr Y big
  obtain ⟨f,_,_,hf⟩ := thin D le_rfl (fun x y => g.G.Adj (w.f x) (w.f y))
  refine ⟨⟨w.f ∘ f,fun x => w.mem (f x),fun x y e => w.edge _ _ (f.map_rel_iff.mpr e),
    fun x y ne => w.sep _ _ (f.injective.ne ne)⟩,?_⟩
  intro x y u v s a b t A B p r hs ha hb
  exact Iff.of_eq (congrArg Prod.fst (hf p r hs ha hb))

def Obtained (g : Graph) (L : g.V → Finset A) (Y : Set g.V) (m : ℕ) : Prop :=
  ∃ v : Fin ((2*m+1)+(2*m+1)) → g.V, Set.range v ⊆ Y ∧ Single g L m v

theorem Weak.inj (w : Weak g L Y d h) (ne : ∀ x, (L x).Nonempty) :
    Function.Injective w.f := by
  intro x y e
  by_contra hn
  obtain ⟨c,hc⟩ := ne (w.f x)
  exact Finset.disjoint_left.mp (w.sep _ _ hn) hc (e ▸ hc)

def number (k m : ℕ) := (k+2*m).choose k

theorem Weak.cross (w : Weak g L Y d h) (ne : ∀ x, (L x).Nonempty)
    (hk : g.G.cliqueNum ≤ k) (X Z : Fin (number k m) → Addr d h)
    (hx : Function.Injective X) (hz : Function.Injective Z)
    (adj : ∀ i j, g.G.Adj (w.f (X i)) (w.f (Z j))) :
    Obtained g L Y m := by
  classical
  have one (U : Fin (number k m) → Addr d h) (hu : Function.Injective U) :
      ∃ B : Finset g.V, B.card = 2*m+1 ∧ g.G.IsIndepSet B ∧
        ∀ x ∈ B, ∃ i, w.f (U i) = x := by
    let S := Finset.univ.image (w.f ∘ U)
    have size : (k+2*m).choose k ≤ S.card := by
      unfold S
      rw [Finset.card_image_of_injective _ ((w.inj ne).comp hu)]
      rw [Finset.card_univ,Fintype.card_fin]; exact le_rfl
    rcases ramsey g.G S k (2*m) size with ⟨B,_,hc⟩|⟨B,sub,hc,hi⟩
    · exact (((clique_iff g.G k).mp hk) B hc).elim
    refine ⟨B,hc,hi,?_⟩
    intro x hx
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (sub hx)
    exact ⟨i,eq⟩
  obtain ⟨P,pc,pii,ph⟩ := one X hx
  obtain ⟨Q,qc,qi,qh⟩ := one Z hz
  have complete : ∀ x ∈ P, ∀ y ∈ Q, g.G.Adj x y := by
    intro x px y qy
    obtain ⟨i,rfl⟩ := ph _ px
    obtain ⟨j,rfl⟩ := qh _ qy
    exact adj i j
  have card : (P ∪ Q).card = (2*m+1)+(2*m+1) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ hp hq => (complete _ hp _ hq).ne rfl)),pc,qc]
  let e : ↥(P ∪ Q : Finset g.V) ≃ Fin ((2*m+1)+(2*m+1)) :=
    Fintype.equivFinOfCardEq (by simpa using card)
  let v := fun i => (e.symm i).val
  have vr (x : g.V) : x ∈ Set.range v ↔ x ∈ P ∪ Q := by
    constructor
    · rintro ⟨i,rfl⟩; exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp [v]⟩
  have src {x} (hx : x ∈ P ∪ Q) : ∃ u, w.f u = x := by
    rcases Finset.mem_union.mp hx with hp|hq
    · obtain ⟨i,hi⟩ := ph x hp
      exact ⟨X i,hi⟩
    obtain ⟨i,hi⟩ := qh x hq
    exact ⟨Z i,hi⟩
  have sep {x y} (hx : x ∈ P ∪ Q) (hy : y ∈ P ∪ Q) (hxy : x ≠ y) : Disjoint (L x) (L y) := by
    obtain ⟨i,rfl⟩ := src hx
    obtain ⟨j,rfl⟩ := src hy
    exact w.sep _ _ (fun e => hxy (congrArg w.f e))
  refine ⟨v,?_,fun i j he => e.symm.injective (Subtype.ext he),?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := src ((vr x).mp hx)
    exact w.mem _
  intro x hx
  rcases Finset.mem_union.mp ((vr x).mp hx) with px|qx
  · have inc : Q ⊆ P ∪ Q := Finset.subset_union_right
    exact ⟨Q,by omega,fun y hy => ⟨(vr y).mpr (inc hy),complete _ px y hy⟩,
      fun _ hy _ hz n => ⟨(g.G.isIndepSet_iff.mp qi) hy hz n,sep (inc hy) (inc hz) n⟩⟩
  have inc : P ⊆ P ∪ Q := Finset.subset_union_left
  exact ⟨P,by omega,fun y hy => ⟨(vr y).mpr (inc hy),(complete y hy _ qx).symm⟩,
    fun _ hy _ hz n => ⟨(g.G.isIndepSet_iff.mp pii) hy hz n,sep (inc hy) (inc hz) n⟩⟩

def forked (x y : List (Fin d)) : Prop :=
  ∃ s i j a b, x = s ++ i::a ∧ y = s ++ j::b ∧ i < j

theorem wordCases (x y : List (Fin d)) : x <+: y ∨ y <+: x ∨ forked x y ∨ forked y x := by
  induction x generalizing y with
  | nil => exact Or.inl List.nil_prefix
  | cons i x ih =>
    cases y with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons j y =>
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact Or.inr (Or.inr (Or.inl ⟨[],i,j,x,y,rfl,rfl,lt⟩))
      · rcases ih y with ⟨a,e⟩|⟨a,e⟩|⟨s,u,v,a,b,e,f,l⟩|⟨s,u,v,a,b,e,f,l⟩
        · exact Or.inl ⟨a,congrArg (i :: ·) e⟩
        · exact Or.inr (Or.inl ⟨a,congrArg (i :: ·) e⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i::s,u,v,a,b,congrArg (i :: ·) e,congrArg (i :: ·) f,l⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨i::s,u,v,a,b,congrArg (i :: ·) e,congrArg (i :: ·) f,l⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨[],j,i,y,x,rfl,rfl,gt⟩))

def word (h : ℕ) (l : List (Fin d)) (hl : l.length ≤ h) : Addr d h :=
  ⟨l.reverse,by simpa using hl⟩

@[simp] theorem word_rev {l : List (Fin d)} {hl : l.length ≤ h} :
    (word h l hl).val.reverse = l := List.reverse_reverse l

@[simp] theorem word_len {l : List (Fin d)} {hl : l.length ≤ h} :
    (word h l hl).val.length = l.length := List.length_reverse

theorem Weak.comparable (w : Weak g L Y d h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty) (hk : g.G.cliqueNum ≤ k)
    (hd : 2*number k m ≤ d) (no : ¬ Obtained g L Y m)
    (x y : Addr d h) (e : g.G.Adj (w.f x) (w.f y)) :
    x.val.reverse <+: y.val.reverse ∨ y.val.reverse <+: x.val.reverse := by
  have fork {u v : Addr d h} (f : forked u.val.reverse v.val.reverse)
      (edge : g.G.Adj (w.f u) (w.f v)) : False := by
    obtain ⟨s,i,j,a,b,eu,ev,lt⟩ := f
    have bound (l : List (Fin d)) (p : Fin d) (z : Addr d h)
        (eq : z.val.reverse = s ++ p::l) (r : Fin d) : (s ++ r::l).length ≤ h := by
      have hs : z.val.reverse.length ≤ h := by simpa using z.property
      rw [eq] at hs
      simpa using hs
    let early : Fin (number k m) → Fin d := fun n => ⟨n,by omega⟩
    let late : Fin (number k m) → Fin d := fun n => ⟨number k m + n,by omega⟩
    let X := fun n => word h _ (bound a i u eu (early n))
    let Z := fun n => word h _ (bound b j v ev (late n))
    apply no
    apply w.cross ne hk X Z
    · intro n r he
      have e' := congrArg (fun z : Addr d h => z.val.reverse) he
      simp only [X,word_rev] at e'
      exact Fin.ext (congrArg (@Fin.val d) (List.cons.inj (List.append_cancel_left e')).1)
    · intro n r he
      have e' := congrArg (fun z : Addr d h => z.val.reverse) he
      simp only [Z,word_rev] at e'
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val
        (List.cons.inj (List.append_cancel_left e')).1))
    · intro n r
      have src : Pattern s (i::a) (j::b) u v :=
        ⟨eu,ev,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,lt⟩)⟩
      have tgt : Pattern s (early n :: a) (late r :: b) (X n) (Z r) :=
        ⟨word_rev,word_rev,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,by
          change n.val < number k m + r.val
          omega⟩)⟩
      exact (uni src tgt rfl rfl rfl).mp edge
  rcases wordCases x.val.reverse y.val.reverse with p|p|p|p
  · exact Or.inl p
  · exact Or.inr p
  · exact (fork p e).elim
  · exact (fork p e.symm).elim

def Weak.links (w : Weak g L Y d h) (i j : ℕ) : Prop :=
  ∃ x y, x.val.length = i ∧ y.val.length = j ∧ x.val.reverse <+: y.val.reverse ∧
    g.G.Adj (w.f x) (w.f y)

theorem Weak.link_iff (w : Weak g L Y d h) (uni : w.Uniform)
    {x y : Addr d h} (p : x.val.reverse <+: y.val.reverse) :
    w.links x.val.length y.val.length ↔ g.G.Adj (w.f x) (w.f y) := by
  refine ⟨?_,fun e => ⟨x,y,rfl,rfl,p,e⟩⟩
  rintro ⟨u,v,hu,hv,⟨r,hr⟩,e⟩
  obtain ⟨t,ht⟩ := p
  have src : Pattern u.val.reverse [] r u v :=
    ⟨by simp,hr.symm,Or.inl rfl⟩
  have tgt : Pattern x.val.reverse [] t x y :=
    ⟨by simp,ht.symm,Or.inl rfl⟩
  have eq : r.length = t.length := by
    have a := congrArg List.length hr
    have b := congrArg List.length ht
    simp only [List.length_append,List.length_reverse] at a b
    omega
  exact (uni src tgt (by simpa using hu) rfl eq).mp e

theorem Weak.consec (w : Weak g L Y d h) (c : Fin d) (i : ℕ) (hi : i < h) :
    w.links i (i+1) := by
  let x : Addr d h := ⟨List.replicate i c,by simp; omega⟩
  let y : Addr d h := ⟨c :: x.val,by simp [x]; omega⟩
  exact ⟨x,y,by simp [x],by simp [x,y],by simp [y],
    w.edge _ _ (Or.inr ⟨c,rfl⟩)⟩

theorem Weak.few (w : Weak g L Y d h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty) (hk : g.G.cliqueNum ≤ k)
    (hd : number k m ≤ d) (no : ¬ Obtained g L Y m)
    (c : Fin d) (j : ℕ) (hj : j ≤ h) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < j ∧ w.links i j) : S.card ≤ number k m := by
  classical
  by_contra! thick
  have pos : 0 < j := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt thick)
    exact Nat.zero_lt_of_lt (hs i hi).1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (number k m)) ≤ Fintype.card S by
      rw [Fintype.card_fin,Fintype.card_coe]; exact thick.le)
  let X := fun i => word h (List.replicate (e i).val c)
    (by rw [List.length_replicate]; exact (hs _ (e i).property).1.le.trans hj)
  let Z := fun i : Fin (number k m) => word h (List.replicate (j-1) c ++ [i.castLE hd])
    (by simp; omega)
  have lenX (i) : (X i).val.length = (e i).val := by simp [X]
  have lenZ (i) : (Z i).val.length = j := by simp [Z]; omega
  apply no
  apply w.cross ne hk X Z
  · intro i l eq
    apply e.injective
    apply Subtype.ext
    rw [← lenX,← lenX,eq]
  · intro i l eq
    have eq' := congrArg (fun z : Addr d h => z.val.reverse) eq
    simp only [Z,word_rev] at eq'
    exact Fin.ext (congrArg (@Fin.val d) (List.cons.inj (List.append_cancel_left eq')).1)
  · intro i l
    obtain ⟨lt,link⟩ := hs _ (e i).property
    have pre : (X i).val.reverse <+: (Z l).val.reverse := by
      simp only [X,Z,word_rev]
      refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
      refine ⟨List.replicate (j-1-(e i).val) c,?_⟩
      rw [← List.replicate_add, Nat.add_sub_of_le (by omega)]
    apply (w.link_iff uni pre).mp
    rw [lenX,lenZ]
    exact link

section Skip
variable {D j : ℕ} (hd : d ≤ D) (c : Fin D) (p : ℕ → ℕ)

def expand : List (Fin d) → List (Fin D)
  | [] => List.replicate (p 0) c
  | i::x => expand x ++ i.castLE hd :: List.replicate (p (x.length+1) - (p x.length+1)) c

theorem expand_len (hp : StrictMono p) (x : List (Fin d)) :
    (expand hd c p x).length = p x.length := by
  induction x with
  | nil => simp [expand]
  | cons i x ih =>
    have lt : p x.length < p (x.length + 1) := hp (Nat.lt_succ_self x.length)
    simp only [expand,List.length_append,List.length_cons,List.length_replicate,ih]
    omega

theorem expand_inj (hp : StrictMono p) : Function.Injective (expand hd c p) := by
  intro x y eq
  have len := hp.injective (show p x.length = p y.length by rw [← expand_len hd c p hp,eq,
    expand_len hd c p hp])
  induction x generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons i x ih =>
    cases y with
    | nil => simp at len
    | cons r y =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [expand] at eq
      obtain ⟨hx,hi⟩ := List.append_inj eq (by rw [expand_len hd c p hp,expand_len hd c p hp,len])
      rw [Fin.castLE_injective _ (List.cons.inj hi).1,ih hx len]

theorem expand_parent (hp : StrictMono p) (x y : List (Fin d)) (len : y.length = x.length+1)
    (pre : expand hd c p x <+: expand hd c p y) : ∃ i, y = i::x := by
  cases y with
  | nil => simp at len
  | cons i y =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    have hp' : expand hd c p y <+: expand hd c p (i::y) := List.prefix_append _ _
    have eq := List.prefix_iff_eq_take.mp pre
    rw [show (expand hd c p x).length = (expand hd c p y).length by
      rw [expand_len hd c p hp,expand_len hd c p hp,len],
      ← List.prefix_iff_eq_take.mp hp'] at eq
    exact ⟨i,congrArg (i :: ·) (expand_inj hd c p hp eq).symm⟩

include hd c in
theorem Weak.extract (w : Weak g L Y D h) (uni : w.Uniform)
    (ne : ∀ x, (L x).Nonempty)
    (chain : ∀ x y, g.G.Adj (w.f x) (w.f y) →
      x.val.reverse <+: y.val.reverse ∨ y.val.reverse <+: x.val.reverse)
    (hp : StrictMono p) (bound : p j ≤ h)
    (path : ∀ i r, i < r → r ≤ j → (w.links (p i) (p r) ↔ r = i+1)) :
    Private g.G L d j := by
  let u := fun x : Addr d j => word h (expand hd c p x.val)
    (by rw [expand_len hd c p hp]; exact (hp.monotone x.property).trans bound)
  have rev (x) : (u x).val.reverse = expand hd c p x.val := word_rev
  have len (x) : (u x).val.length = p x.val.length := word_len.trans (expand_len hd c p hp _)
  have inj : Function.Injective u := by
    intro x y e
    apply Subtype.ext
    apply expand_inj hd c p hp
    rw [← rev,← rev,e]
  have down {x y : Addr d j} (e : g.G.Adj (w.f (u x)) (w.f (u y)))
      (pre : (u x).val.reverse <+: (u y).val.reverse) : ∃ i, y.val = i::x.val := by
    have le := pre.length_le
    rw [List.length_reverse,List.length_reverse,len,len] at le
    have lt : x.val.length < y.val.length := by
      apply hp.lt_iff_lt.mp
      apply lt_of_le_of_ne le
      intro eq
      have eq' := pre.eq_of_length (by rw [List.length_reverse,List.length_reverse,len,len,eq])
      exact e.ne (congrArg w.f (Subtype.ext (List.reverse_injective eq')))
    have link := (w.link_iff uni pre).mpr e
    rw [len,len] at link
    rw [rev,rev] at pre
    exact expand_parent hd c p hp _ _ ((path _ _ lt y.property).mp link) pre
  have edge {x y : Addr d j} (step : ∃ i, y.val = i::x.val) :
      g.G.Adj (w.f (u x)) (w.f (u y)) := by
    obtain ⟨i,hi⟩ := step
    have pre : (u x).val.reverse <+: (u y).val.reverse := by
      rw [rev,rev,hi]; exact List.prefix_append _ _
    apply (w.link_iff uni pre).mp
    rw [len,len]
    have eq : y.val.length = x.val.length+1 := by rw [hi]; rfl
    exact (path _ _ (by omega) y.property).mpr eq
  refine ⟨⟨⟨w.f ∘ u,(w.inj ne).comp inj⟩,?_⟩,fun x _ y n => w.sep _ _ (inj.ne n)⟩
  intro x y
  change g.G.Adj (w.f (u x)) (w.f (u y)) ↔ _
  constructor
  · intro e
    rcases chain _ _ e with pre|pre
    · exact Or.inr (down e pre)
    · exact Or.inl (down e.symm pre)
  · rintro (step|step)
    · exact (edge step).symm
    · exact edge step

end Skip

/-- Claim 7. A weak copy with disjoint lists is thinned for adjacency.
Incomparable edges and dense predecessor sets give a block directly.
In the residual case an induced increasing path gives a private tree. -/
theorem claim7 (a : Normal T k F β) (lb : ListBound T) : Claim7 F h := by
  classical
  intro d hd t b m
  let D := d + 2 * number k m
  let H := (number k m + 1)^(h+1) + 1
  let c : Fin D := ⟨0,by unfold D; omega⟩
  obtain ⟨n,grow'⟩ := growUniform a lb D H b t
  refine ⟨(2*m+1)+(2*m+1),n,by omega,?_⟩
  intro g hg A L width ne tr bad Y big
  obtain ⟨w,uni⟩ := grow' _ hg _ width tr Y big
  change Obtained g L Y m
  by_contra no
  have comp := w.comparable uni ne (a.clique g hg) (by unfold D; omega) no
  have few := w.few uni ne (a.clique g hg) (by unfold D; omega) no c
  obtain ⟨p,hp,bound,path⟩ := depthPath (number k m) (h+1) H (Nat.lt_succ_self _)
    w.links (w.consec c) few
  exact bad (w.extract (by unfold D; omega) c p uni ne comp hp bound path)

end Layer
end GS

/-! ### Upstream module `GSProof/Bipartite.lean` -/

/-! Appendix D. Natural-valued measures suffice after rounding up.
A prescribed edge is an ordered pair across the bipartition, in either orientation.
The graph used for all embedding tests is the *whole* host. -/
namespace GS
open _root_.SimpleGraph
open scoped Classical
noncomputable section

structure BipHost where
  g : Graph
  side : g.V → Bool
  split : ∀ {x y}, g.G.Adj x y → side x ≠ side y
  mass : Bool → Set g.V → ℕ
  empty : ∀ d, mass d ∅ = 0
  mono : ∀ d, Monotone (mass d)
  subadd : ∀ d X Y, mass d (X ∪ Y) ≤ mass d X + mass d Y

abbrev BipHost.V (p : BipHost) := p.g.V
abbrev BipHost.Edges (p : BipHost) := Set (p.V × p.V)
def BipHost.all (p : BipHost) : p.Edges := {z | p.g.G.Adj z.1 z.2}
def BipHost.limited (p : BipHost) (a : ℕ) :=
  ∀ d x, p.mass d {y | p.side y = d ∧ p.g.G.Adj x y} ≤ a

def BipHost.meets (p : BipHost) (F : p.Edges) (r : ℕ) :=
  ∃ (A : Type) (L : p.V → Finset A), (∀ x, (L x).card ≤ r) ∧
    (∀ a, ∃ d, p.mass d {x | p.side x = d ∧ a ∈ L x} ≤ r) ∧
    (∀ z ∈ F, ¬ Disjoint (L z.1) (L z.2))

variable {p : BipHost}
theorem meetsExists (p : BipHost) (F : p.Edges) : ∃ n, p.meets F n := by
  refine ⟨p.mass true Set.univ + 1,Unit,fun _ => {()},by simp,?_,?_⟩
  · exact fun _ => ⟨true,(p.mono true (Set.subset_univ _)).trans (Nat.le_succ _)⟩
  · exact fun z _ => Finset.not_disjoint_iff.mpr ⟨(),by simp,by simp⟩

noncomputable def BipHost.η (p : BipHost) (F : p.Edges) : ℕ := Nat.find (meetsExists p F)
theorem eta_le (p : BipHost) (F : p.Edges) (n : ℕ) :
    p.η F ≤ n ↔ p.meets F n := by
  constructor
  · intro h
    obtain ⟨A,L,hw,ht,he⟩ := Nat.find_spec (meetsExists p F)
    refine ⟨A,L,fun x => (hw x).trans h,?_,he⟩
    intro a
    obtain ⟨d,hd⟩ := ht a
    exact ⟨d,hd.trans h⟩
  · exact Nat.find_min' (meetsExists p F)

theorem eta_empty (p : BipHost) : p.η ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (eta_le _ _ _).mpr ⟨Empty,fun _ => ∅,by simp,by simp,by simp⟩

theorem eta_mono {F P : p.Edges} (sub : F ⊆ P) : p.η F ≤ p.η P := by
  obtain ⟨A,L,hw,ht,he⟩ := (eta_le p P _).mp le_rfl
  exact (eta_le p F _).mpr ⟨A,L,hw,ht,fun z hz => he z (sub hz)⟩

theorem eta_subadd (p : BipHost) (F P : p.Edges) : p.η (F ∪ P) ≤ p.η F + p.η P := by
  obtain ⟨A,L,hw,ht,he⟩ := (eta_le p F _).mp le_rfl
  obtain ⟨B,R,hw',ht',he'⟩ := (eta_le p P _).mp le_rfl
  let J := fun x => ((L x).map (Function.Embedding.inl (β := B))) ∪
    ((R x).map Function.Embedding.inr)
  refine (eta_le p _ _).mpr ⟨A ⊕ B,J,?_,?_,?_⟩
  · intro x
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (hw x) (hw' x))
  · rintro (a | b)
    · obtain ⟨d,hd⟩ := ht a
      exact ⟨d,by simpa [J,GS.inlValue,GS.inrValue] using (
        hd.trans (Nat.le_add_right _ (p.η P)))⟩
    · obtain ⟨d,hd⟩ := ht' b
      exact ⟨d,by simpa [J,GS.inlValue,GS.inrValue] using (
        hd.trans (Nat.le_add_left _ (p.η F)))⟩
  · rintro z (hz|hz)
    · obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (he z hz)
      exact Finset.not_disjoint_iff.mpr ⟨.inl a,by simp [J,hx],
        by simp [J,hy]⟩
    · obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (he' z hz)
      exact Finset.not_disjoint_iff.mpr ⟨.inr a,by simp [J,hx],
        by simp [J,hy]⟩

def BipHost.touch (p : BipHost) (F : p.Edges) (Z : Set p.V) :=
  {z | z ∈ F ∧ (z.1 ∈ Z ∨ z.2 ∈ Z)}

def BipHost.μ (p : BipHost) (F : p.Edges) (Z : Set p.V) := p.η (p.touch F Z)

theorem mu_mono {F P : p.Edges} {Z U : Set p.V} (sub : F ⊆ P) (h : Z ⊆ U) :
    p.μ F Z ≤ p.μ P U :=
  eta_mono fun _ hz => ⟨sub hz.1,hz.2.imp (@h _) (@h _)⟩

theorem mu_empty (p : BipHost) (F : p.Edges) : p.μ F ∅ = 0 := by
  simp [BipHost.μ,BipHost.touch,eta_empty]

theorem mu_subadd (p : BipHost) (F : p.Edges) (Z U : Set p.V) :
    p.μ F (Z ∪ U) ≤ p.μ F Z + p.μ F U := by
  refine le_trans (eta_mono ?_) (eta_subadd p (p.touch F Z) (p.touch F U))
  rintro z ⟨hz,(a|a)|(a|a)⟩
  · exact Or.inl ⟨hz,.inl a⟩
  · exact Or.inr ⟨hz,.inl a⟩
  · exact Or.inl ⟨hz,.inr a⟩
  · exact Or.inr ⟨hz,.inr a⟩

theorem mu_point (p : BipHost) {F : p.Edges} (sub : F ⊆ p.all) {a : ℕ}
    (h : p.limited a) (x : p.V) : p.μ F {x} ≤ a+1 := by
  let L := fun y : p.V => if y = x ∨ p.g.G.Adj x y then ({()} : Finset Unit) else ∅
  refine (eta_le _ _ _).mpr ⟨Unit,L,?_,?_,?_⟩
  · intro y; unfold L; split <;> simp
  · intro u
    refine ⟨!p.side x,le_trans (p.mono _ ?_) ((h (!p.side x) x).trans (Nat.le_succ a))⟩
    rintro y ⟨hy,hmem⟩
    refine ⟨hy,?_⟩
    by_contra hn
    have ne : y ≠ x := by rintro rfl; simp at hy
    simp [L,hn,ne] at hmem
  · rintro ⟨u,v⟩ ⟨hz,ht⟩
    have e : p.g.G.Adj u v := sub hz
    change u = x ∨ v = x at ht
    apply Finset.not_disjoint_iff.mpr
    rcases ht with rfl|rfl
    · exact ⟨(),by simp [L],by simp [L,e]⟩
    · exact ⟨(),by simp [L,e.symm],by simp [L]⟩

theorem boolMatch {a b c : Bool} (h : a ≠ b) (k : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Equation (27) by list substitution with a tagged, dependent alphabet. -/
theorem eta_composition {F P : p.Edges} (sub : P ⊆ F) (gr : F ⊆ p.all) {A : Type}
    (s : ℕ) (R : p.V → Finset A) (w : ∀ x, (R x).card ≤ s)
    (small : ∀ a, ∃ d, p.μ F {x | p.side x = d ∧ a ∈ R x} ≤ s)
    (hit : ∀ z ∈ P, ¬ Disjoint (R z.1) (R z.2)) : p.η P ≤ s*s := by
  choose d hd using small
  let Z := fun a => {x | p.side x = d a ∧ a ∈ R x}
  choose B J width trace cross using fun a => (eta_le p (p.touch F (Z a)) s).mp (hd a)
  let inc := fun a => (⟨Sigma.mk a,fun _ _ h => by simpa using h⟩ : B a ↪ Sigma B)
  let L := fun x => (R x).biUnion fun a => (J a x).map (inc a)
  refine (eta_le p _ _).mpr ⟨Sigma B,L,?_,?_,?_⟩
  · intro x
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ s (fun a _ => by simpa using width a x)).trans
    exact Nat.mul_le_mul_right s (w x)
  · rintro ⟨a,b⟩
    obtain ⟨c,hc⟩ := trace a b
    refine ⟨c,le_trans (p.mono _ ?_) (hc.trans (Nat.le_mul_self s))⟩
    rintro x ⟨hx,hmem⟩
    obtain ⟨a',ha,he⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨b',hb,eq⟩ := Finset.mem_map.mp he
    change Sigma.mk a' b' = Sigma.mk a b at eq
    cases eq
    exact ⟨hx,hb⟩
  · intro z hz
    obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (hit z hz)
    have ht : z ∈ p.touch F (Z a) := by
      refine ⟨sub hz,?_⟩
      by_cases h : p.side z.1 = d a
      · exact Or.inl ⟨h,hx⟩
      · have ne := p.split (show p.g.G.Adj z.1 z.2 from gr (sub hz))
        exact Or.inr ⟨boolMatch ne h,hy⟩
    obtain ⟨b,h1,h2⟩ := Finset.not_disjoint_iff.mp (cross a z ht)
    exact Finset.not_disjoint_iff.mpr ⟨inc a b,
      Finset.mem_biUnion.mpr ⟨a,hx,Finset.mem_map_of_mem _ h1⟩,
      Finset.mem_biUnion.mpr ⟨a,hy,Finset.mem_map_of_mem _ h2⟩⟩

/-- A stage retains prescribed edges F and old lists J. Traces can be
bounded across both sides by subadditivity. -/
structure Stage (p : BipHost) where
  F : p.Edges
  sub : F ⊆ p.all
  A : Type
  J : p.V → Finset A

def Stage.ends (j : Stage p) : Set p.V :=
  {x | ∃ z ∈ j.F, z.1 = x ∨ z.2 = x}

def Stage.ok (j : Stage p) (s : ℕ) :=
  (∀ x, (j.J x).card ≤ s) ∧ (∀ a, p.μ j.F {x | a ∈ j.J x} ≤ s) ∧
  ∀ x ∈ j.ends, (j.J x).Nonempty

def Stage.thin (j : Stage p) : Stage p :=
  {j with F := {z | z ∈ j.F ∧ Disjoint (j.J z.1) (j.J z.2)}, sub := fun _ h => j.sub h.1}

theorem thin_ok {j : Stage p} {s : ℕ} (h : j.ok s) : j.thin.ok s := by
  refine ⟨h.1,fun a => (mu_mono (F := j.thin.F) (fun _ hz => hz.1) (Set.Subset.refl _)).trans (h.2.1 a),?_⟩
  rintro x ⟨z,hz,he⟩
  exact h.2.2 x ⟨z,hz.1,he⟩

theorem thin_cost {j : Stage p} {s : ℕ} (h : j.ok s) :
    p.η j.F ≤ p.η j.thin.F + s*s := by
  let P := {z | z ∈ j.F ∧ ¬ Disjoint (j.J z.1) (j.J z.2)}
  have hP : p.η P ≤ s*s := eta_composition (P := P) (fun _ hz => hz.1) j.sub s j.J h.1
    (fun a => ⟨true,(mu_mono (Z := {x | p.side x = true ∧ a ∈ j.J x}) (Set.Subset.refl _) (fun _ hx => hx.2)).trans (h.2.1 a)⟩)
    (fun _ hz => hz.2)
  have sub : j.F ⊆ j.thin.F ∪ P := fun z hz =>
    (em (Disjoint (j.J z.1) (j.J z.2))).imp (fun e => ⟨hz,e⟩) (fun e => ⟨hz,e⟩)
  exact (eta_mono sub).trans ((eta_subadd p _ _).trans (Nat.add_le_add_left hP _))

def Stage.copy {W : Type} (j : Stage p) (T : SimpleGraph W) (c : W → Bool) :=
  ∃ f : T ↪g p.g.G, (∀ x, f x ∈ j.ends ∧ p.side (f x) = c x) ∧
    ∀ x y, x ≠ y → Disjoint (j.J (f x)) (j.J (f y))

/-- Backwards interface. All tests refer to the host and the old lists. -/
structure AddBack (d : Bool) (j k : Stage p) : Prop where
  subset : k.ends ⊆ j.ends
  old : ∀ x ∈ k.ends, ∀ y ∈ k.ends, Disjoint (k.J x) (k.J y) → Disjoint (j.J x) (j.J y)
  lift : ∀ x ∈ k.ends, p.side x = d →
    ∃ u ∈ j.ends, u ∉ k.ends ∧ p.g.G.Adj u x ∧ Disjoint (j.J u) (j.J x) ∧
      ∀ y ∈ k.ends, Disjoint (k.J x) (k.J y) →
        ¬ p.g.G.Adj u y ∧ Disjoint (j.J u) (j.J y)

theorem addLeaf {j k : Stage p} {W : Type} {T : SimpleGraph W} {c : W → Bool}
    (v w : W) (e : T.Adj v w) (uniq : ∀ y, T.Adj v y → y = w)
    (cw : c v ≠ c w) (step : AddBack (c w) j k)
    (copy : k.copy (T.induce {v}ᶜ) (fun x => c x.val)) :
    j.copy T c := by
  obtain ⟨f,hf,pf⟩ := copy
  let a : ({v}ᶜ : Set W) := ⟨w,e.ne.symm⟩
  obtain ⟨u,hu,hout,ea,da,miss⟩ := step.lift (f a) (hf a).1 (hf a).2
  have su : p.side u = c v := by
    have hne := p.split ea
    have he : p.side (f a) = c w := (hf a).2
    exact boolMatch (he ▸ hne : p.side u ≠ c w).symm cw.symm
  let g := fun x => if hx : x = v then u else f ⟨x,hx⟩
  have gv : g v = u := by simp [g]
  have gx (x : W) (hx : x ≠ v) : g x = f ⟨x,hx⟩ := by simp [g,hx]
  have main (y : W) (hy : y ≠ v) :
      (p.g.G.Adj u (g y) ↔ T.Adj v y) ∧ Disjoint (j.J u) (j.J (g y)) := by
    rw [gx y hy]
    by_cases h : y = w
    · subst y; exact ⟨iff_of_true ea e,da⟩
    · let b : ({v}ᶜ : Set W) := ⟨y,hy⟩
      have ne : a ≠ b := fun eq => h (congrArg Subtype.val eq.symm)
      obtain ⟨m,d⟩ := miss (f b) (hf b).1 (pf a b ne)
      exact ⟨iff_of_false m (fun h' => h (uniq _ h')),d⟩
  have inj : Function.Injective g := by
    intro x y eq
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · rw [hx,gv,gx y hy] at eq
      exact (hout (eq.symm ▸ (hf ⟨y,hy⟩).1)).elim
    · rw [hy,gv,gx x hx] at eq
      exact (hout (eq ▸ (hf ⟨x,hx⟩).1)).elim
    · rw [gx x hx,gx y hy] at eq
      exact congrArg Subtype.val (f.injective eq)
  have emb : ∀ {x y}, p.g.G.Adj (g x) (g y) ↔ T.Adj x y := by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [hx,hy]
    · rw [hx,gv]; exact (main y hy).1
    · rw [hy,gv,adj_comm, T.adj_comm]
      exact (main x hx).1
    · rw [gx x hx,gx y hy]
      exact f.map_rel_iff
  refine ⟨⟨⟨g,inj⟩,emb⟩,?_,?_⟩
  · intro x
    change g x ∈ j.ends ∧ p.side (g x) = c x
    by_cases h : x = v
    · rw [h,gv]; exact ⟨hu,su⟩
    · rw [gx x h]
      exact ⟨step.subset (hf _).1,(hf _).2⟩
  · intro x y ne
    change Disjoint (j.J (g x)) (j.J (g y))
    by_cases hx : x = v
    · subst x; rw [gv]; exact (main y ne.symm).2
    by_cases hy : y = v
    · subst y; rw [gv]; exact (main x ne).2.symm
    rw [gx x hx,gx y hy]
    exact step.old _ (hf _).1 _ (hf _).1 (pf _ _ fun eq => ne (congrArg Subtype.val eq))

def Backwards (allowed : BipHost → Prop) :=
  ∀ d s, ∀ (g : ℕ → BipHost) (f : ∀ i, Stage (g i)), (∀ i, allowed (g i)) →
    (∀ i, (f i).ok s) → (∀ i, i < (g i).η (f i).F) →
    ∃ r, ∀ n, ∃ i, ∃ k : Stage (g i), k.ok r ∧ n < (g i).η k.F ∧ AddBack d (f i) k

theorem stagePoint (j : Stage p) (h : 0 < p.η j.F) (d : Bool) :
    ∃ x ∈ j.ends, p.side x = d := by
  obtain ⟨z,hz⟩ : j.F.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,eta_empty] at h; omega)
  by_cases e : p.side z.1 = d
  · exact ⟨z.1,⟨z,hz,Or.inl rfl⟩,e⟩
  · exact ⟨z.2,⟨z,hz,Or.inr rfl⟩,boolMatch
      (p.split (show p.g.G.Adj z.1 z.2 from j.sub hz)) e⟩

theorem runBackwards {allowed : BipHost → Prop} (back : Backwards allowed)
    (n : ℕ) {W : Type} [Fintype W] (hn : Fintype.card W ≤ n) (T : SimpleGraph W)
    (ht : T.IsTree) (c : W → Bool) (proper : ∀ x y, T.Adj x y → c x ≠ c y)
    (s : ℕ) : ∃ m, ∀ p, allowed p → ∀ j : Stage p, j.ok s → m < p.η j.F → j.copy T c := by
  induction n generalizing W s with
  | zero =>
    have := ht.connected.nonempty
    have := Fintype.card_pos (α := W)
    omega
  | succ n ih =>
    cases subsingleton_or_nontrivial W with
    | inl h =>
      obtain ⟨w⟩ := ht.connected.nonempty
      refine ⟨0,?_⟩
      intro p _ j _ hη
      obtain ⟨u,hu,du⟩ := stagePoint j hη (c w)
      refine ⟨⟨⟨fun _ => u,fun {x y} _ => h.elim x y⟩,?_⟩,?_,?_⟩
      · intro x y
        rw [h.elim x y]
        exact iff_of_false (p.g.G.loopless.irrefl _) (T.loopless.irrefl _)
      · intro x; rw [h.elim x w]; exact ⟨hu,du⟩
      · exact fun x y ne => (ne (h.elim x y)).elim
    | inr h =>
      obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
      obtain ⟨w,e,hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      have ht' : (T.induce {v}ᶜ).IsTree :=
        ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,ht.isAcyclic.induce _⟩
      have small : Fintype.card ({v}ᶜ : Set W) ≤ n := by
        rw [Fintype.card_compl_set]
        have : 0 < Fintype.card ({v} : Set W) := Fintype.card_pos_iff.mpr ⟨⟨v,rfl⟩⟩
        omega
      by_contra! fail
      choose g hg f ok big no using fail
      obtain ⟨r,hr⟩ := back (c w) s g f hg ok big
      obtain ⟨t,hts⟩ := ih small _ ht' (fun x => c x.val) (fun x y => proper x y) r
      obtain ⟨i,k,hk,kg,step⟩ := hr t
      exact no i (addLeaf v w e hw (proper v w e) step (hts _ (hg i) k hk kg))

def BipFamily {W : Type} (T : SimpleGraph W) (a : ℕ) (p : BipHost) :=
  (¬ T ⊴ p.g.G) ∧ p.limited a

def BipartiteLists {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∃ b, ∀ p, BipFamily T a p → p.meets p.all b

theorem theorem9_of_backwards {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (a : ℕ) (back : Backwards (BipFamily T a)) : BipartiteLists T a := by
  let _ := Fintype.ofFinite W
  let c := fun x => decide (ht.coloringTwo x = 0)
  have proper : ∀ x y, T.Adj x y → c x ≠ c y := by
    intro x y e
    have hne := ht.coloringTwo.valid e
    unfold c
    simp only [ne_eq,decide_eq_decide]
    omega
  obtain ⟨m,hm⟩ := runBackwards back _ le_rfl T ht c proper (a+1)
  refine ⟨m,?_⟩
  intro p hp
  apply (eta_le _ _ _).mp
  by_contra! h
  let j : Stage p := ⟨p.all,Set.Subset.refl _,p.V,fun x => {x}⟩
  have hj : j.ok (a+1) := by
    refine ⟨by simp [j],?_,by simp [j]⟩
    intro x
    have eq : {y | x ∈ j.J y} = ({x} : Set p.V) := by ext; simp [j,eq_comm]
    rw [eq]
    exact mu_point _ j.sub hp.2 x
  obtain ⟨f,_⟩ := hm p hp j hj h
  exact hp.1 ⟨f⟩

/-- Data just after using Lemma 21 on page 26. I is extended by empty
lists off the retained target. Arrows u need only be correct on the target. -/
structure Capture {p : BipHost} (j : Stage p) (d : Bool) (t : ℕ) where
  P : p.Edges
  sub : P ⊆ j.F
  u : p.V → p.V
  B : Type
  I : p.V → Finset B
  width : ∀ x, (I x).card ≤ t
  trace : ∀ b, p.μ P {x | b ∈ I x} ≤ t
  lift : ∀ x, (∃ z ∈ P, z.1 = x ∨ z.2 = x) → p.side x = d →
    u x ∈ j.ends ∧ (¬∃ z ∈ P, z.1 = u x ∨ z.2 = u x) ∧ p.g.G.Adj (u x) x ∧
    Disjoint (j.J (u x)) (j.J x) ∧
    ∀ y, (∃ z ∈ P, z.1 = y ∨ z.2 = y) → p.side y = d →
      Disjoint (I x) (I y) → ¬ p.g.G.Adj (u x) y

variable {j : Stage p} {d : Bool} {t : ℕ} (c : Capture j d t)

def targets (p : BipHost) (d : Bool) (U : Set p.V) := {x | p.side x = d ∧ x ∈ U}

def Capture.cost (c : Capture j d t) (U : Set p.V) := p.μ c.P (targets p d U)
def Stage.bad (j : Stage p) (Q : Finset j.A) := {x | ∃ a ∈ Q, a ∈ j.J x}

theorem badCost {s : ℕ} (ok : j.ok s) (Q : Finset j.A) :
    p.μ j.F (j.bad Q) ≤ Q.card * s := by
  induction Q using Finset.induction_on with
  | empty => simp [Stage.bad,mu_empty]
  | @insert a Q ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    have sub : j.bad (insert a Q) ⊆ j.bad Q ∪ {x | a ∈ j.J x} := by
      rintro x ⟨b,hb,hx⟩
      rcases Finset.mem_insert.mp hb with rfl | hm
      · exact Or.inr hx
      · exact Or.inl ⟨b,hm,hx⟩
    exact (mu_mono (Set.Subset.refl _) sub).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add ih (ok.2.1 a)))

def Capture.kept (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) : p.Edges :=
  p.touch c.P (targets p d U) \ p.touch j.F (j.bad Q)

theorem keptCost {s : ℕ} (ok : j.ok s) (U : Set p.V) (Q : Finset j.A) :
    c.cost U ≤ p.η (c.kept U Q) + Q.card * s := by
  have sub : p.touch c.P (targets p d U) ⊆ c.kept U Q ∪ p.touch j.F (j.bad Q) :=
    fun _ h => or_iff_not_imp_right.mpr fun h' => ⟨h,h'⟩
  exact (eta_mono sub).trans ((eta_subadd p _ _).trans
    (Nat.add_le_add le_rfl (badCost ok Q)))

def Capture.pass (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) (x : p.V) :=
  if x ∈ targets p d U then j.J (c.u x) \ Q else ∅

def Capture.next (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) : Stage p where
  F := c.kept U Q
  sub := fun _ hz => j.sub (c.sub hz.1.1)
  A := j.A ⊕ c.B
  J x := ((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪
    (c.I x).map Function.Embedding.inr

theorem next_inl (U : Set p.V) (Q : Finset j.A) (x : p.V) (a : j.A) :
    Sum.inl a ∈ (c.next U Q).J x ↔ a ∈ j.J x ∨ a ∈ c.pass U Q x := by
  change Sum.inl a ∈ (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)) ↔ _
  simp

theorem next_inr (U : Set p.V) (Q : Finset j.A) (x : p.V) (b : c.B) :
    Sum.inr b ∈ (c.next U Q).J x ↔ b ∈ c.I x := by
  change Sum.inr b ∈ (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)) ↔ _
  simp

theorem nextEnd (U : Set p.V) (Q : Finset j.A) (x : p.V) (hx : x ∈ (c.next U Q).ends) :
    (∃ z ∈ c.P, z.1 = x ∨ z.2 = x) ∧ x ∈ j.ends ∧ x ∉ j.bad Q ∧ (p.side x = d → x ∈ U) := by
  obtain ⟨z,hz,eq⟩ := hx
  have hj := c.sub hz.1.1
  refine ⟨⟨z,hz.1.1,eq⟩,⟨z,hj,eq⟩,?_,?_⟩
  · intro hb
    apply hz.2
    refine ⟨hj,?_⟩
    rcases eq with rfl|rfl
    · exact Or.inl hb
    · exact Or.inr hb
  · have hh := p.split (show p.g.G.Adj z.1 z.2 from j.sub hj)
    rcases eq with rfl | rfl <;> intro h <;> rcases hz.1.2 with h1 | h2
    · exact h1.2
    · exact (hh (h.trans h2.1.symm)).elim
    · exact (hh (h1.1.trans h.symm)).elim
    · exact h2.2

theorem nextOk (U : Set p.V) (Q : Finset j.A) {s b : ℕ} (ok : j.ok s)
    (rem : ∀ a ∉ Q, c.cost {x | x ∈ U ∧ a ∈ j.J (c.u x)} ≤ b) :
    (c.next U Q).ok (s+s+t+b) := by
  have sub : (c.next U Q).F ⊆ c.P := fun _ h => h.1.1
  refine ⟨?_,?_,?_⟩
  · intro x
    have h : (c.pass U Q x).card ≤ s := by
      unfold Capture.pass
      split
      · exact (Finset.card_le_card Finset.sdiff_subset).trans (ok.1 _)
      · simp
    change (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)).card ≤ _
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_map,Finset.card_map]
    have := c.width x
    have := (Finset.card_union_le _ _).trans (Nat.add_le_add (ok.1 x) h)
    omega
  · rintro (a|i)
    · have hp : p.μ c.P {x | a ∈ c.pass U Q x} ≤ b := by
        by_cases ha : a ∈ Q
        · have emp : {x | a ∈ c.pass U Q x} = ∅ := by
            ext x; by_cases hh : x ∈ targets p d U <;> simp [Capture.pass,ha,hh]
          rw [emp,mu_empty]; omega
        apply le_trans _ (rem a ha)
        apply mu_mono (Set.Subset.refl _)
        intro x hx
        change a ∈ c.pass U Q x at hx
        unfold Capture.pass at hx
        split at hx
        · rename_i hy; exact ⟨hy.1,hy.2,(Finset.mem_sdiff.mp hx).1⟩
        · simp at hx
      have low := mu_subadd p c.P {x | a ∈ j.J x} {x | a ∈ c.pass U Q x}
      refine le_trans (mu_mono sub (fun x hx => (next_inl c U Q x a).mp hx)) (low.trans ?_)
      have old := (mu_mono c.sub (Set.Subset.refl _)).trans (ok.2.1 a)
      omega
    · exact (mu_mono sub (fun x hx => (next_inr c U Q x i).mp hx)).trans
        ((c.trace i).trans (by omega))
  · intro x hx
    obtain ⟨a,ha⟩ := ok.2.2 x (nextEnd c U Q x hx).2.1
    exact ⟨.inl a,(next_inl c U Q x a).mpr (.inl ha)⟩

theorem transferStep (U : Set p.V) (Q : Finset j.A) : AddBack d j (c.next U Q) := by
  refine ⟨fun x hx => (nextEnd c U Q x hx).2.1,?_,?_⟩
  · intro x _ y _ dis
    exact Finset.disjoint_left.mpr fun a ha hb => Finset.disjoint_left.mp dis
      ((next_inl c U Q x a).mpr (Or.inl ha)) ((next_inl c U Q y a).mpr (Or.inl hb))
  · intro x hx hxd
    obtain ⟨hux,hout,adj,old,miss⟩ := c.lift x (nextEnd c U Q x hx).1 hxd
    refine ⟨c.u x,hux,fun hn => hout (nextEnd c U Q _ hn).1,adj,old,?_⟩
    intro y hy dis
    constructor
    · intro e
      have ey := boolMatch (p.split adj) (p.split e)
      refine miss y (nextEnd c U Q y hy).1 (ey.symm.trans hxd) ?_ e
      exact Finset.disjoint_left.mpr fun b ha hb => Finset.disjoint_left.mp dis
        ((next_inr c U Q x b).mpr ha) ((next_inr c U Q y b).mpr hb)
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      have nq : a ∉ Q := fun h => (nextEnd c U Q y hy).2.2.1 ⟨a,h,hb⟩
      have tgt : x ∈ targets p d U := ⟨hxd,(nextEnd c U Q x hx).2.2.2 hxd⟩
      have mem : a ∈ c.pass U Q x := by
        rw [Capture.pass,ite_eq_left tgt]; exact Finset.mem_sdiff.mpr ⟨ha,nq⟩
      exact Finset.disjoint_left.mp dis ((next_inl c U Q x a).mpr (Or.inr mem))
        ((next_inl c U Q y a).mpr (Or.inl hb))

/-- The remaining extraction problem in Appendix D. The input edges are
already eligible. The output supplies neighbours with the exclusion lists
from Lemma 21. The erased symbols Q and the new lists J' are not assumed. -/
def CaptureSelection (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i)),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i z, z ∈ (f i).F → Disjoint ((f i).J z.1) ((f i).J z.2)) →
    (∀ i, i < (g i).η (f i).F) → ∃ t, ∀ n, ∃ i, ∃ c : Capture (f i) d t,
      n < (g i).η c.P

theorem costAll : c.cost Set.univ = p.η c.P := by
  have eq : p.touch c.P (targets p d Set.univ) = c.P := by
    ext z
    refine ⟨fun h => h.1,fun hz => ⟨hz,?_⟩⟩
    by_cases hd : p.side z.1 = d
    · exact Or.inl ⟨hd,trivial⟩
    exact Or.inr ⟨boolMatch (p.split (show p.g.G.Adj z.1 z.2 from j.sub (c.sub hz))) hd,trivial⟩
  rw [Capture.cost,BipHost.μ,eq]

theorem undoThin {k : Stage p} (a : AddBack d j.thin k) : AddBack d j k := by
  have sub : j.thin.ends ⊆ j.ends := by
    rintro x ⟨z,hz,e⟩
    exact ⟨z,hz.1,e⟩
  refine ⟨a.subset.trans sub,a.old,?_⟩
  intro x hx hxd
  obtain ⟨u,hu,h⟩ := a.lift x hx hxd
  exact ⟨u,sub hu,h⟩

theorem backwardsOfCapture {allowed : BipHost → Prop} (sel : CaptureSelection allowed) :
    Backwards allowed := by
  intro side s g f hg ok size
  have size' (i : ℕ) : i < (g (i+s*s)).η (f (i+s*s)).thin.F := by
    have h := thin_cost (ok (i+s*s))
    have := size (i+s*s)
    omega
  obtain ⟨t,ht⟩ := sel side s (fun i => g (i+s*s)) (fun i => (f (i+s*s)).thin)
    (fun i => hg _) (fun i => thin_ok (ok _)) (fun _ _ hz => hz.2) size'
  choose ix pick hp using ht
  let i := fun n => ix n + s*s
  have large (m : ℕ) : ∃ q, m < (pick q).cost Set.univ :=
    ⟨m,by rw [costAll]; exact hp m⟩
  have zero (q : ℕ) : (pick q).cost ∅ = 0 := by simp [Capture.cost,targets,mu_empty]
  obtain ⟨b,hb⟩ := eraseCommon (fun q x => (f (i q)).J ((pick q).u x))
    (fun q => (pick q).cost) zero s (fun q x => (ok (i q)).1 _) large
  refine ⟨s+s+t+b,?_⟩
  intro n
  obtain ⟨q,U,Q,hU,com,rem⟩ := hb (n+s*s)
  have ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,zero] at hU; omega)
  obtain ⟨x,hx⟩ := ne
  have card := (Finset.card_le_card (com x hx)).trans ((ok (i q)).1 _)
  have loss := (keptCost (pick q) (thin_ok (ok (i q))) U Q).trans
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right s card))
  refine ⟨i q,(pick q).next U Q,nextOk (pick q) U Q (thin_ok (ok (i q))) rem,?_,
    undoThin (transferStep (pick q) U Q)⟩
  exact Nat.lt_of_add_lt_add_right (hU.trans_le loss)

theorem theorem9_of_capture {W : Type} [Finite W] {T : SimpleGraph W}
    (ht : T.IsTree) (a : ℕ) (sel : CaptureSelection (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_backwards ht a (backwardsOfCapture sel)

end
end GS

/-! ### Upstream module `GSProof/Capture.lean` -/

/-! Appendix D. Construct the shadow system and apply the finite version of Lemma 6. -/
namespace GS
open _root_.SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section

variable {p : BipHost} {j : Stage p} {a s : ℕ}

def Stage.reach (j : Stage p) (Q : Set p.V) :=
  {y | ∃ x ∈ Q, p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)}

def BipHost.ends (p : BipHost) (P : p.Edges) : Set p.V :=
  {v | ∃ z ∈ P, z.1 = v ∨ z.2 = v}

theorem side_cost (p : BipHost) {P : p.Edges} (sub : P ⊆ p.all)
    (mass : p.limited a) (v : p.V) :
    p.μ P (p.g.G.neighborSet v) ≤ a+1 := by
  let L := fun y : p.V => if p.side y = p.side v ∨ p.g.G.Adj v y then
    ({()} : Finset Unit) else ∅
  refine (eta_le _ _ _).mpr ⟨Unit,L,?_,?_,?_⟩
  · intro y; unfold L; split <;> simp
  · intro u
    refine ⟨!p.side v,le_trans (p.mono _ ?_) ((mass (!p.side v) v).trans (Nat.le_succ a))⟩
    rintro y ⟨hy,hmem⟩
    refine ⟨hy,?_⟩
    by_contra hn
    have ne : p.side y ≠ p.side v := by rw [hy]; simp
    simp [L,hn,ne] at hmem
  · rintro ⟨x,y⟩ ⟨hz,ht⟩
    have e : p.g.G.Adj x y := sub hz
    change p.g.G.Adj v x ∨ p.g.G.Adj v y at ht
    apply Finset.not_disjoint_iff.mpr
    rcases ht with h|h
    · have he := boolMatch (p.split e) (p.split h.symm)
      exact ⟨(),by simp [L,h],by simp [L,he]⟩
    · have he := boolMatch (p.split e.symm) (p.split h.symm)
      exact ⟨(),by simp [L,he],by simp [L,h]⟩

theorem mu_far (p : BipHost) {P : p.Edges} (sub : P ⊆ p.all)
    (mass : p.limited a) (F : Set p.V) :
    p.μ P {x | ¬ Far p.g.G F x} ≤ F.ncard * ((a+1)+(a+1)) := by
  have hfin : F.Finite := Set.toFinite _
  induction F, hfin using Set.Finite.induction_on with
  | empty =>
    have e : {x | ¬ Far p.g.G ∅ x} = ∅ := by ext; simp [Far]
    rw [e,mu_empty]; omega
  | @insert v F hv h ih =>
    let X := {x | ¬ Far p.g.G F x}
    have cov : {x | ¬ Far p.g.G (insert v F) x} ⊆ X ∪ ({v} ∪ p.g.G.neighborSet v) := by
      intro x hx
      apply or_iff_not_imp_left.mpr
      intro hn
      by_contra hc
      apply hx
      rintro y (rfl|hy)
      · exact fun e => hc (e.imp Eq.symm id)
      · exact not_not.mp (show ¬ x ∈ X from hn) y hy
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    exact (mu_mono (Set.Subset.refl _) cov).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add ih ((mu_subadd _ _ _ _).trans
        (Nat.add_le_add (mu_point p sub mass v) (side_cost p sub mass v)))))

/-- P is the retained subset of the old stage's prescribed edges. -/
structure Bridge (j : Stage p) (d : Bool) (P : p.Edges) (q : Pair p.g.G) : Prop where
  sub : P ⊆ j.F
  source : ∀ x ∈ q.C, x ∈ j.ends ∧ p.side x ≠ d ∧ x ∉ p.ends P
  target : ∀ x ∈ q.D, p.side x = d
  val : ∀ Q Z, q.mu Q Z = p.μ P (Z ∩ j.reach Q)

def bridgeWorld (j : Stage p) (d : Bool) (mass : p.limited a) :
    World p.g.G ((a+1)+(a+1)) where
  ok q := ∃ P, Bridge j d P q
  trim := by
    rintro q ⟨P,h⟩ Q Z hQ hZ
    exact ⟨P,h.sub,fun x hx => h.source x (hQ hx),fun x hx => h.target x (hZ hx),h.val⟩
  point := by
    rintro q ⟨P,h⟩ x _
    rw [h.val]
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) ((side_cost p (h.sub.trans j.sub)
      mass x).trans (Nat.le_add_right _ _))
    rintro y ⟨_,u,hu,e,_⟩
    change u = x at hu
    subst u; exact e
  cost := by
    rintro q ⟨P,h⟩ F
    rw [h.val]
    refine le_trans (mu_mono (Set.Subset.refl _) ?_)
      (mu_far p (h.sub.trans j.sub) mass F)
    exact fun _ hx => hx.1.2

def bridgePair (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V)
    (sc : ∀ x ∈ C, p.side x ≠ d) (sd : ∀ y ∈ D, p.side y = d) : Pair p.g.G where
  C := C
  D := D
  mu Q Z := p.μ P (Z ∩ j.reach Q)
  empty := by intro Z; simp [Stage.reach,mu_empty]
  empty' := by intro Q; simp [mu_empty]
  mono := by
    intro Q Q' Z Z' hQ hZ
    apply mu_mono (Set.Subset.refl _)
    rintro y ⟨hy,x,hx,e,dis⟩
    exact ⟨hZ hy,x,hQ hx,e,dis⟩
  sub := by
    intro Q A B
    rw [Set.union_inter_distrib_right]
    apply mu_subadd
  sub' := by
    intro A B Z
    have eq : j.reach (A ∪ B) = j.reach A ∪ j.reach B := by
      ext y; simp [Stage.reach,or_and_right,exists_or]
    rw [eq,Set.inter_union_distrib_left]
    apply mu_subadd
  sep := Set.disjoint_left.mpr fun x hx hy => sc x hx (sd x hy)
  indep := p.g.G.isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e (boolMatch (sc x hx).symm (sc y hy).symm)

/-- The intermediate covering conclusion following (28). -/
structure Seed (j : Stage p) (d : Bool) (P : p.Edges) where
  Q : p.Edges
  sub : Q ⊆ P
  C : Set p.V
  source : ∀ x ∈ C, x ∈ p.ends P ∧ p.side x ≠ d ∧ x ∉ p.ends Q
  covers : ∀ z ∈ Q, (z.1 ∈ targets p d (j.reach C) ∨ z.2 ∈ targets p d (j.reach C))

def StageEligible (j : Stage p) := ∀ z ∈ j.F, Disjoint (j.J z.1) (j.J z.2)

def SeedSupply (allowed : BipHost → Prop) :=
  ∀ d s m, ∃ n, ∀ p, allowed p → ∀ j : Stage p, j.ok s → StageEligible j →
    ∀ P ⊆ j.F, n < p.η P → ∃ b : Seed j d P, m < p.η b.Q

variable {d : Bool} {P : p.Edges}
def Seed.D (b : Seed j d P) :=
  p.ends b.Q ∩ targets p d (j.reach b.C)

def Seed.pair (b : Seed j d P) :=
  bridgePair j d b.Q b.C b.D (fun x hx => (b.source x hx).2.1) (fun _ hy => hy.2.1)

theorem seed_ok (b : Seed j d P) (sub : P ⊆ j.F) (mass : p.limited a) :
    (bridgeWorld j d mass).ok b.pair := by
  refine ⟨b.Q,b.sub.trans sub,?_,fun _ h => h.2.1,fun _ _ => rfl⟩
  intro x hx
  obtain ⟨⟨z,hz,he⟩,hd,hn⟩ := b.source x hx
  exact ⟨⟨z,sub hz,he⟩,hd,hn⟩

theorem seed_size (b : Seed j d P) : p.η b.Q ≤ b.pair.total := by
  apply eta_mono
  intro z hz
  refine ⟨hz,?_⟩
  rcases b.covers z hz with h|h
  · exact Or.inl ⟨⟨⟨z,hz,Or.inl rfl⟩,h⟩,h.2⟩
  · exact Or.inr ⟨⟨⟨z,hz,Or.inr rfl⟩,h⟩,h.2⟩

/-- Remove all edges affected by the old forbidden set before applying seed
selection again. This supplies the domination condition in the second pair. -/
theorem bridge_second (mass : p.limited a)
    {b m n : ℕ}
    (supply : ∀ P ⊆ j.F, n < p.η P → ∃ seed : Seed j d P, m < p.η seed.Q)
    (q : Pair p.g.G) (hq : (bridgeWorld j d mass).ok q)
    (big : n + b * ((a+1)+(a+1)) < q.total) (F : Set p.V) (small : F.ncard ≤ b) :
    ∃ q', (bridgeWorld j d mass).ok q' ∧ m < q'.total ∧ q'.D ⊆ q.D ∧
        (∀ y ∈ q'.C, y ∉ q.C ∧ Far p.g.G F y) ∧
        ∀ Z ⊆ q'.D, q'.mu q'.C Z ≤ q.mu q.C Z := by
  obtain ⟨R,hr⟩ := hq
  let U := q.D ∩ j.reach q.C
  let bad := {x | ¬ Far p.g.G F x}
  let P := p.touch R U \ p.touch R bad
  have pr : P ⊆ R := fun _ h => h.1.1
  have le : q.total ≤ p.η P + b * ((a+1)+(a+1)) := by
    have sub : p.touch R U ⊆ P ∪ p.touch R bad :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
    rw [Pair.total,hr.val]
    exact (eta_mono sub).trans ((eta_subadd p _ _).trans
      (Nat.add_le_add le_rfl ((mu_far p (hr.sub.trans j.sub) mass F).trans
      (Nat.mul_le_mul_right _ small))))
  obtain ⟨seed,hseed⟩ := supply P (pr.trans hr.sub) (by omega)
  have tgt : seed.D ⊆ U := by
    rintro x ⟨⟨z,hz,eq⟩,hd,_⟩
    have hz' := seed.sub hz
    have ne := p.split (show p.g.G.Adj z.1 z.2 from j.sub (hr.sub hz'.1.1))
    rcases eq with rfl|rfl <;> rcases hz'.1.2 with hl|hr'
    · exact hl
    · exact (ne (hd.trans (hr.target _ hr'.1).symm)).elim
    · exact (ne ((hr.target _ hl.1).trans hd.symm)).elim
    · exact hr'
  refine ⟨seed.pair,seed_ok _ (pr.trans hr.sub) mass,hseed.trans_le (seed_size _),
    fun _ h => (tgt h).1,?_,?_⟩
  · intro y hy
    obtain ⟨⟨z,hz,eq⟩,_⟩ := seed.source _ hy
    refine ⟨fun h => (hr.source y h).2.2 ⟨z,pr hz,eq⟩,?_⟩
    by_contra hn
    apply hz.2
    refine ⟨pr hz,?_⟩
    rcases eq with rfl|rfl
    · exact Or.inl hn
    · exact Or.inr hn
  · intro Z hZ
    rw [hr.val]
    exact mu_mono (seed.sub.trans pr) (fun _ hx => ⟨hx.1,(tgt (hZ hx.1)).2⟩)

variable {W : Type} {T : SimpleGraph W}
def selectionSystem (ht : SeedSupply (BipFamily T a)) (d : Bool) (s : ℕ)
    (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (hg : ∀ i, BipFamily T a (g i)) (ok : ∀ i, (f i).ok s)
    (elig : ∀ i, StageEligible (f i)) (big : ∀ i, i < (g i).η (f i).F) :
    System T ((a+1)+(a+1)) where
  I := ℕ
  g i := (g i).g
  free i := (hg i).1
  w i := bridgeWorld (f i) d (hg i).2
  large := by
    intro m
    obtain ⟨n,hn⟩ := ht d s m
    obtain ⟨b,hb⟩ := hn _ (hg n) _ (ok n) (elig n) _ (Set.Subset.refl _) (big n)
    exact ⟨n,b.pair,seed_ok _ (Set.Subset.refl _) (hg n).2,hb.trans_le (seed_size b)⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := ht d s m
    exact ⟨n+b*((a+1)+(a+1)),fun i =>
      bridge_second (hg i).2 (hn _ (hg i) _ (ok i) (elig i))⟩

theorem bipClique (p : BipHost) : p.g.G.cliqueNum ≤ 2 := by
  have hc : p.g.G.Colorable 2 := by
    refine ⟨Coloring.mk (fun x => if p.side x then 1 else 0) ?_⟩
    intro x y e
    have h := p.split e
    cases hx : p.side x <;> cases hy : p.side y <;> simp_all
  exact Nat.cast_le.mp ((p.g.G.cliqueNum_le_chromaticNumber).trans hc.chromaticNumber_le)

/-- A thin subcover. Source symbols are bounded through eligible contacts,
whereas each target symbol has bounded trace on the target itself. -/
structure ThinPiece (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V) (t : ℕ) where
  M : Set p.V
  Y : Set p.V
  sub : M ⊆ C
  st : Y ⊆ D
  cover : Y ⊆ j.reach M
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  traceK : ∀ a, p.μ P (Y ∩ j.reach {x | x ∈ M ∧ a ∈ K x}) ≤ t
  traceL : ∀ a, p.μ P {y | y ∈ Y ∧ a ∈ L y} ≤ t
  hit : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → ¬ Disjoint (K x) (L y)

variable {q : Pair p.g.G}

theorem captureOfThin (br : Bridge j d P q) (piece : ThinPiece j d P q.C q.D t) :
    ∃ c : Capture j d (t+t), c.P = p.touch P piece.Y := by
  have pick (x : p.V) : ∃ u, x ∈ piece.Y →
      u ∈ piece.M ∧ p.g.G.Adj u x ∧ Disjoint (j.J u) (j.J x) := by
    by_cases h : x ∈ piece.Y
    · obtain ⟨u,hu⟩ := piece.cover h
      exact ⟨u,fun _ => hu⟩
    exact ⟨x,fun hx => (h hx).elim⟩
  choose u hu using pick
  let I := fun x => if x ∈ piece.Y then piece.L x ∪ piece.K (u x) else ∅
  have wi (x) : (I x).card ≤ t+t := by
    unfold I; split
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (piece.wL _) (piece.wK _))
    · simp
  let Q := p.touch P piece.Y
  have sub : Q ⊆ P := fun _ hz => hz.1
  have tr (b : piece.A) : p.μ Q {x | b ∈ I x} ≤ t+t := by
    refine le_trans (mu_mono sub ?_) ((mu_subadd p P _ _).trans
      (Nat.add_le_add (piece.traceL b) (piece.traceK b)))
    intro x hx
    by_cases h : x ∈ piece.Y
    · change b ∈ I x at hx
      rw [show I x = piece.L x ∪ piece.K (u x) by simp [I,h]] at hx
      rcases Finset.mem_union.mp hx with hb|hb
      · exact Or.inl ⟨h,hb⟩
      · exact Or.inr ⟨h,u x,⟨(hu x h).1,hb⟩,(hu x h).2⟩
    · simp [I,h] at hx
  have tgt (x) (hx : x ∈ p.ends Q) (hd : p.side x = d) : x ∈ piece.Y := by
    obtain ⟨z,hz,eq⟩ := hx
    have ne := p.split (show p.g.G.Adj z.1 z.2 from j.sub (br.sub hz.1))
    rcases eq with rfl|rfl <;> rcases hz.2 with h|h
    · exact h
    · exact (ne (hd.trans (br.target _ (piece.st h)).symm)).elim
    · exact (ne ((br.target _ (piece.st h)).trans hd.symm)).elim
    · exact h
  refine ⟨⟨Q,sub.trans br.sub,u,piece.A,I,wi,tr,?_⟩,rfl⟩
  intro x hx hd
  have h := tgt x hx hd
  have he := hu x h
  have src := br.source _ (piece.sub he.1)
  refine ⟨src.1,?_,he.2.1,he.2.2,?_⟩
  · rintro ⟨z,hz,eq⟩; exact src.2.2 ⟨z,sub hz,eq⟩
  · intro y hy yd dis e
    have ky := tgt y hy yd
    apply piece.hit _ he.1 y ky e
    rw [show I x = piece.L x ∪ piece.K (u x) by simp [I,h],
      show I y = piece.L y ∪ piece.K (u y) by simp [I,ky]] at dis
    exact dis.mono Finset.subset_union_right Finset.subset_union_left

/-- The bounded-shadow application of the marking argument in Appendix C,
just before choosing u(x) in the proof of Lemma 21. -/
def ThinSupply (allowed : BipHost → Prop) :=
  ∀ (s b : ℕ) (d : Bool) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i, Bridge (f i) d (P i) (q i)) → (∀ i, i < (q i).total) →
    (∀ i x, x ∈ (q i).D → (q i).value x ≤ b) →
    ∃ t, ∀ m, ∃ i, ∃ h : ThinPiece (f i) d (P i) (q i).C (q i).D t, m < (g i).μ (P i) h.Y

theorem captureSelection [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (seed : SeedSupply (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    CaptureSelection (BipFamily T a) := by
  intro d s g f hg ok elig big
  let L := selectionSystem seed d s g f hg ok elig big
  obtain ⟨b,hb⟩ := GS.Shadow.lemma6 ht L 2 (fun i => bipClique (g i)) net
  have pick (m : ℕ) : ∃ i, ∃ q : Pair (g i).g.G, ∃ P : (g i).Edges,
      Bridge (f i) d P q ∧ m < q.total ∧ ∀ x ∈ q.D, q.value x ≤ b := by
    obtain ⟨i,q,⟨P,h⟩,hm,low⟩ := hb m
    exact ⟨i,q,P,h,hm,low⟩
  choose i q P br large low using pick
  obtain ⟨t,hh⟩ := thin s b d (fun m => g (i m)) (fun m => f (i m)) q P
    (fun m => hg _) (fun m => ok _) br large low
  refine ⟨t+t,?_⟩
  intro m
  obtain ⟨u,h,hm⟩ := hh m
  obtain ⟨c,eq⟩ := captureOfThin (br u) h
  exact ⟨i u,c,by rw [eq]; exact hm⟩

theorem theorem9_of_supply [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (seed : SeedSupply (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_capture ht a (captureSelection ht net seed thin)

/-- Marking output of Lemma 11 with λ given by prescribed-edge complexity.
Only the bounded hitting lists at the M-neighbours and the trace bound on
the covering side are used. The residual prescribed edges have bounded η. -/
structure EdgeMarks (j : Stage p) (d : Bool) (P : p.Edges) (t : ℕ) where
  R : p.Edges
  sub : R ⊆ P
  M : Set p.V
  side : ∀ x ∈ M, x ∈ p.ends P ∧ p.side x ≠ d
  A : Type
  J : p.V → Finset A
  width : ∀ x, (J x).card ≤ t
  trace : ∀ a, p.μ R {x | p.side x = (!d) ∧ a ∈ J x} ≤ t
  meet : ∀ z ∈ p.touch R M, ¬ Disjoint (J z.1) (J z.2)
  residual : p.η (R \ (p.touch R M ∪ p.touch R (targets p d (j.reach M)))) ≤ t

/-- For any divergent sequence the restricted marking output has bounded
parameters on a large subsequence. -/
def EdgeMarking (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i)) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) → (∀ i, StageEligible (f i)) →
    (∀ i, P i ⊆ (f i).F) → (∀ i, i < (g i).η (P i)) →
    ∃ t, ∀ m, ∃ i, ∃ h : EdgeMarks (f i) d (P i) t, m < (g i).η h.R

theorem mark28 {P : p.Edges} (sub : P ⊆ j.F) (h : EdgeMarks j d P t) :
    ∃ b : Seed j d P, p.η h.R ≤ p.η b.Q + t*t + t := by
  have cost : p.η (p.touch h.R h.M) ≤ t*t :=
    eta_composition (P := p.touch h.R h.M) (fun _ hz => hz.1) (h.sub.trans (sub.trans j.sub)) t h.J h.width
      (fun a => ⟨!d,h.trace a⟩) h.meet
  let T := p.touch h.R (targets p d (j.reach h.M))
  let Z := p.touch h.R h.M
  let Q := T \ Z
  let b : Seed j d P := {
    Q := Q
    sub := fun _ hz => h.sub hz.1.1
    C := h.M
    source := by
      intro x hx
      refine ⟨(h.side x hx).1,(h.side x hx).2,?_⟩
      rintro ⟨z,hz,eq⟩
      apply hz.2
      refine ⟨hz.1.1,?_⟩
      rcases eq with rfl|rfl
      · exact Or.inl hx
      · exact Or.inr hx
    covers := fun _ hz => hz.1.2 }
  refine ⟨b,?_⟩
  have cover : h.R ⊆ (Q ∪ Z) ∪ (h.R \ (Z ∪ T)) := by
    intro z hz
    by_cases hZ : z ∈ Z
    · exact Or.inl (.inr hZ)
    by_cases hT : z ∈ T
    · exact Or.inl (.inl ⟨hT,hZ⟩)
    exact Or.inr ⟨hz,fun h => h.elim hZ hT⟩
  exact (eta_mono cover).trans ((eta_subadd p _ _).trans
    (Nat.add_le_add ((eta_subadd p Q Z).trans (Nat.add_le_add le_rfl cost)) h.residual))

theorem seedOfMarking {allowed : BipHost → Prop} (mark : EdgeMarking allowed) :
    SeedSupply allowed := by
  intro d s m
  by_contra! failed
  choose g hg f ok elig P sub big no using failed
  obtain ⟨t,h⟩ := mark d s g f P hg ok elig sub big
  obtain ⟨i,h,he⟩ := h (m+t*t+t)
  obtain ⟨b,le⟩ := mark28 (sub i) h
  exact (no i b).not_gt (Nat.lt_of_add_lt_add_right
    (Nat.lt_of_add_lt_add_right (he.trans_le le)))

theorem theorem9_of_marking [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (mark : EdgeMarking (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_supply ht net (seedOfMarking mark) thin

/-- The second use of marking, with the measure of reached targets.
Original symbols survive in K precisely to control ineligible contacts.
The small set B(y) indexes the selected matching at target y. -/
structure ShadowMarks (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V) (t : ℕ) where
  M : Set p.V
  Y : Set p.V
  sub : M ⊆ C
  st : Y ⊆ D
  cover : Y ⊆ j.reach M
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  traceK : ∀ a, p.μ P (Y ∩ j.reach {x | x ∈ M ∧ a ∈ K x}) ≤ t
  traceL : ∀ a, p.μ P {y | y ∈ Y ∧ a ∈ L y} ≤ t
  old : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (K x) (L y)
  B : p.V → Finset p.V
  count : ∀ y, (B y).card ≤ t
  valid : ∀ y ∈ Y, ∀ x ∈ B y, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)
  maximal : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
    ∃ z ∈ B y, ¬ Disjoint (K x) (K z)

theorem appendMatching {C D : Set p.V} (h : ShadowMarks j d P C D t) :
    ∃ b : ThinPiece j d P C D (t+t*t+t), b.Y = h.Y := by
  let U := fun y => (h.B y).biUnion h.K
  let I := fun y => h.L y ∪ U y
  have width (y) : (I y).card ≤ t+t*t+t := by
    have low : (U y).card ≤ t*t := by
      apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_card_nsmul _ _ _ (fun x _ => h.wK x)).trans
      exact Nat.mul_le_mul_right _ (h.count y)
    exact ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (h.wL y) low)).trans (Nat.le_add_right _ _)
  have tr (a) : p.μ P {y | y ∈ h.Y ∧ a ∈ I y} ≤ t+t*t+t := by
    have small : p.μ P {y | y ∈ h.Y ∧ a ∈ I y} ≤ t+t := by
      refine le_trans (mu_mono (Set.Subset.refl _) ?_) ((mu_subadd _ _ _ _).trans
        (Nat.add_le_add (h.traceL a) (h.traceK a)))
      rintro y ⟨hy,ha⟩
      rcases Finset.mem_union.mp ha with hm|hm
      · exact Or.inl ⟨hy,hm⟩
      obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp hm
      have he := h.valid y hy x hx
      exact Or.inr ⟨hy,x,⟨he.1,hm⟩,he.2⟩
    omega
  have hit : ∀ x ∈ h.M, ∀ y ∈ h.Y, p.g.G.Adj x y → ¬ Disjoint (h.K x) (I y) := by
    intro x hx y hy e dis
    by_cases el : Disjoint (j.J x) (j.J y)
    · obtain ⟨z,hz,hne⟩ := h.maximal x hx y hy e el
      exact hne (dis.mono_right (Finset.Subset.trans (Finset.subset_biUnion_of_mem h.K hz)
        Finset.subset_union_right))
    exact h.old x hx y hy e el (dis.mono_right Finset.subset_union_left)
  exact ⟨⟨h.M,h.Y,h.sub,h.st,h.cover,h.A,h.K,I,
    fun x => (h.wK x).trans (by omega),width,fun a => (h.traceK a).trans (by omega),tr,hit⟩,rfl⟩

def ShadowMarking (allowed : BipHost → Prop) :=
  ∀ (s b : ℕ) (d : Bool) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i, Bridge (f i) d (P i) (q i)) → (∀ i, i < (q i).total) →
    (∀ i x, x ∈ (q i).D → (q i).value x ≤ b) →
    ∃ t, ∀ m, ∃ i, ∃ h : ShadowMarks (f i) d (P i) (q i).C (q i).D t, m < (g i).μ (P i) h.Y

theorem thinOfMarking {allowed : BipHost → Prop} (mark : ShadowMarking allowed) :
    ThinSupply allowed := by
  intro s b d g f q P hg ok br big low
  obtain ⟨t,h⟩ := mark s b d g f q P hg ok br big low
  refine ⟨t+t*t+t,?_⟩
  intro m
  obtain ⟨i,h,hm⟩ := h m
  obtain ⟨b,eq⟩ := appendMatching h
  exact ⟨i,b,by rw [eq]; exact hm⟩

/-- Theorem 9 reduced to the sampling input for Lemma 6 and the two
specialized marking outputs used in Appendix D and the end of Appendix C. -/
theorem theorem9_remaining [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (mark : EdgeMarking (BipFamily T a)) (shadow : ShadowMarking (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_marking ht net mark (thinOfMarking shadow)

end
end GS

/-! ### Upstream module `GSProof/Marking.lean` -/

/-! Appendix C / D. Deduce the two applications of the marking lemma
from a common bipartite special case of Lemma 11. -/
namespace GS
open _root_.SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section

variable {p : BipHost} {j : Stage p} {s t : ℕ} {d : Bool} {q : Pair p.g.G}
  {P : p.Edges}

/-- A matching in the lists at eligible neighbours of a target. -/
def Packed {A : Type} (j : Stage p) (K : p.V → Finset A) (M : Set p.V)
    (y : p.V) (B : Finset p.V) : Prop :=
  (∀ x ∈ B, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)) ∧
  ∀ x ∈ B, ∀ z ∈ B, x ≠ z → Disjoint (K x) (K z)

theorem packed_max {A : Type} (j : Stage p) (K : p.V → Finset A) (M : Set p.V)
    (y : p.V) (hne : ∀ x ∈ M, (K x).Nonempty) :
    ∃ B, Packed j K M y B ∧ ∀ x ∈ M, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
      ∃ z ∈ B, ¬ Disjoint (K x) (K z) := by
  let _ := Fintype.ofFinite p.g.V
  let F := Finset.univ.filter (Packed j K M y)
  have hF : F.Nonempty := ⟨∅,by simp [F,Packed]⟩
  obtain ⟨B,hB,mx⟩ := Finset.exists_max_image F Finset.card hF
  have hb := (Finset.mem_filter.mp hB).2
  refine ⟨B,hb,?_⟩
  intro x hx e hx'
  by_contra! bad
  have xn : x ∉ B := by
    intro h
    obtain ⟨a,ha⟩ := hne x hx
    exact Finset.disjoint_left.mp (bad x h) ha ha
  have h : Packed j K M y (insert x B) := by
    constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨hx,e,hx'⟩
      · exact hb.1 z hz
    · intro u hu v hv ne
      rcases Finset.mem_insert.mp hu with rfl|huB
      · exact bad v ((Finset.mem_insert.mp hv).resolve_left ne.symm)
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact (bad u huB).symm
      exact hb.2 u huB v hv ne
  have le := mx (insert x B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [Finset.card_insert_of_notMem xn] at le
  omega

def Safe {A : Type} (j : Stage p) (K : p.V → Finset A) (H : ℕ)
    (M U : Set p.V) : Prop :=
  ∀ y ∈ U, ∀ B, Packed j K M y B → B.card ≤ H

/-- Choose M maximal subject to the local cap. Its saturated rows cover
the omitted source vertices. -/
theorem maximalMarked {A : Type} (j : Stage p) (K : p.V → Finset A) (H : ℕ)
    (W U : Set p.V) :
    ∃ M ⊆ W, Safe j K H M U ∧
      ∀ x ∈ W \ M, ∃ y ∈ U, p.g.G.Adj x y ∧
        ∃ B, Packed j K M y B ∧ H ≤ B.card := by
  let _ := Fintype.ofFinite p.g.V
  let F := Finset.univ.filter (fun B : Finset p.V => ↑B ⊆ W ∧ Safe j K H B U)
  have hF : F.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,?_⟩⟩
    intro y _ B h
    have e : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (Finset.notMem_empty x) (h.1 x hx).1
    simp [e]
  obtain ⟨M,hM,mx⟩ := F.exists_max_image Finset.card hF
  obtain ⟨mw,cap⟩ := (Finset.mem_filter.mp hM).2
  refine ⟨M,mw,cap,?_⟩
  rintro x ⟨hx,hn⟩
  have bad : ¬ Safe j K H (↑(insert x M : Finset p.V)) U := by
    intro h
    have inc : ↑(insert x M : Finset p.V) ⊆ W := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hx mw
    have le := mx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc,h⟩)
    rw [Finset.card_insert_of_notMem hn] at le
    omega
  unfold Safe at bad
  push Not at bad
  obtain ⟨y,hy,B,hB,big⟩ := bad
  have xb : x ∈ B := by
    by_contra nx
    apply big.not_ge
    exact cap y hy B ⟨fun z hz => ⟨(Finset.mem_insert.mp (hB.1 z hz).1).resolve_left
      (fun e => nx (e ▸ hz)),(hB.1 z hz).2⟩, hB.2⟩
  refine ⟨y,hy,(hB.1 x xb).2.1,B.erase x,⟨?_,?_⟩,?_⟩
  · intro z hz
    have h := hB.1 z (Finset.mem_of_mem_erase hz)
    exact ⟨(Finset.mem_insert.mp h.1).resolve_left (Finset.ne_of_mem_erase hz),h.2⟩
  · exact fun u hu v hv => hB.2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  · rw [Finset.card_erase_of_mem xb]; omega

/-- λ is given by q.mu. On a bipartition the two marginal measures
together dominate λ. We specify bounds at neighbourhoods on both sides. -/
structure MarkInput (j : Stage p) (d : Bool) (q : Pair p.g.G) (s : ℕ) where
  Cside : ∀ x ∈ q.C, p.side x ≠ d
  Dside : ∀ y ∈ q.D, p.side y = d
  Cbound : ∀ y ∈ q.D, q.mu (q.C ∩ p.g.G.neighborSet y) q.D ≤ s
  Dbound : ∀ x ∈ q.C, q.mu q.C (q.D ∩ p.g.G.neighborSet x) ≤ s
  Cpoint : ∀ x ∈ q.C, q.mu {x} q.D ≤ s
  Dpoint : ∀ y ∈ q.D, q.mu q.C {y} ≤ s
  A : Type
  D : p.V → Finset A
  L : p.V → Finset A
  widthD : ∀ x, (D x).card ≤ s
  widthL : ∀ y, (L y).card ≤ s
  traceD : ∀ a, q.mu {x | x ∈ q.C ∧ a ∈ D x} q.D ≤ s
  traceL : ∀ a, q.mu q.C {y | y ∈ q.D ∧ a ∈ L y} ≤ s
  hit : ∀ x ∈ q.C, ∀ y ∈ q.D, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (D x) (L y)

/-- Weak form of the marking conclusion sufficient here. We keep just the
cross-edge consequence of extending the initial lists. -/
structure MarkOutput (j : Stage p) (q : Pair p.g.G) (t : ℕ) where
  W : Set p.V
  U : Set p.V
  wc : W ⊆ q.C
  ud : U ⊆ q.D
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  ne : ∀ x ∈ W, (K x).Nonempty
  trK : ∀ a, q.mu {x | x ∈ W ∧ a ∈ K x} U ≤ t
  trL : ∀ a, q.mu W {y | y ∈ U ∧ a ∈ L y} ≤ t
  hit : ∀ x ∈ W, ∀ y ∈ U, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (K x) (L y)
  H : ℕ
  pos : 0 < H
  le : H ≤ t
  residual : ∀ M ⊆ W, ∀ S ⊆ U, S ⊆ j.reach M →
    (∀ y ∈ S, ∃ B, Packed j K M y B ∧ H ≤ B.card) →
    (∀ x ∈ W \ M, ∃ y ∈ S, p.g.G.Adj x y) →
    q.mu (W \ M) (U \ j.reach M) ≤ t

def BipartiteMarking (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G),
    (∀ i, allowed (g i)) → (∀ i, MarkInput (f i) d (q i) s) →
    (∀ i, i < (q i).total) → ∃ t, ∀ m, ∃ i, ∃ h : MarkOutput (f i) (q i) t,
      m < (q i).mu h.W h.U

structure Trim (j : Stage p) (q : Pair p.g.G) (t : ℕ) (h : MarkOutput j q t) where
  M : Set p.V
  mw : M ⊆ h.W
  B : p.V → Finset p.V
  count : ∀ y, (B y).card ≤ t
  valid : ∀ y ∈ h.U, ∀ x ∈ B y, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)
  maximal : ∀ x ∈ M, ∀ y ∈ h.U, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
    ∃ z ∈ B y, ¬ Disjoint (h.K x) (h.K z)
  residual : q.mu (h.W \ M) (h.U \ j.reach M) ≤ t

theorem trimMarked (h : MarkOutput j q t) : Nonempty (Trim j q t h) := by
  obtain ⟨M,mw,cap,sat⟩ := maximalMarked j h.K h.H h.W h.U
  let S := {y | y ∈ h.U ∧ ∃ B, Packed j h.K M y B ∧ h.H ≤ B.card}
  have tr : S ⊆ j.reach M := by
    rintro y ⟨_,B,hB,lb⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (h.pos.trans_le lb)
    exact ⟨x,hB.1 x hx⟩
  have res := h.residual M mw S (fun _ h => h.1) tr (fun _ h => h.2) (by
    intro x hx
    obtain ⟨y,hy,e,bt⟩ := sat _ hx
    exact ⟨y,⟨hy,bt⟩,e⟩)
  choose B hb mx using fun y => packed_max j h.K M y (fun x hx => h.ne x (mw hx))
  let B' := fun y => if y ∈ h.U then B y else ∅
  refine ⟨⟨M,mw,B',?_,?_,?_,res⟩⟩
  · intro y
    unfold B'; split
    · exact (cap y ‹_› (B y) (hb y)).trans h.le
    · simp
  · intro y hy
    rw [show B' y = B y by simp [B',hy]]
    exact (hb y).1
  · intro x hx y hy
    rw [show B' y = B y by simp [B',hy]]
    exact mx y x hx

def BipHost.crossing (p : BipHost) (P : p.Edges) (X Y : Set p.V) :=
  p.touch P X ∩ p.touch P Y

def edgePair (p : BipHost) (P : p.Edges) (d : Bool) : Pair p.g.G where
  C := {x | x ∈ p.ends P ∧ p.side x ≠ d}
  D := {x | x ∈ p.ends P ∧ p.side x = d}
  mu X Y := p.η (p.crossing P X Y)
  empty := by intro; simp [BipHost.crossing,BipHost.touch,eta_empty]
  empty' := by intro; simp [BipHost.crossing,BipHost.touch,eta_empty]
  mono := by
    intro Q Q' U U' hQ hU
    apply eta_mono
    rintro z ⟨⟨hz,hx⟩,_,hy⟩
    exact ⟨⟨hz,hx.imp (@hQ _) (@hQ _)⟩,hz,hy.imp (@hU _) (@hU _)⟩
  sub := by
    intro X Y Z
    refine le_trans (eta_mono ?_) (eta_subadd p _ _)
    rintro z ⟨hx,hz,(a|a)|(a|a)⟩
    · exact Or.inl ⟨hx,hz,Or.inl a⟩
    · exact Or.inr ⟨hx,hz,Or.inl a⟩
    · exact Or.inl ⟨hx,hz,Or.inr a⟩
    · exact Or.inr ⟨hx,hz,Or.inr a⟩
  sub' := by
    intro X Y Z
    refine le_trans (eta_mono ?_) (eta_subadd p _ _)
    rintro z ⟨⟨hz,(a|a)|(a|a)⟩,hy⟩
    · exact Or.inl ⟨⟨hz,Or.inl a⟩,hy⟩
    · exact Or.inr ⟨⟨hz,Or.inl a⟩,hy⟩
    · exact Or.inl ⟨⟨hz,Or.inr a⟩,hy⟩
    · exact Or.inr ⟨⟨hz,Or.inr a⟩,hy⟩
  sep := Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  indep := p.g.G.isIndepSet_iff.mpr fun _ hx _ hy _ e =>
    p.split e (boolMatch hx.2.symm hy.2.symm)

theorem edgeTotal (sub : P ⊆ p.all) (d : Bool) : p.η P ≤ (edgePair p P d).total := by
  apply eta_mono
  intro z hz
  have ne := p.split (show p.g.G.Adj z.1 z.2 from sub hz)
  have fst : z.1 ∈ p.ends P := ⟨z,hz,Or.inl rfl⟩
  have snd : z.2 ∈ p.ends P := ⟨z,hz,Or.inr rfl⟩
  by_cases e : p.side z.1 = d
  · exact ⟨⟨hz,.inr ⟨snd,fun h => ne (e.trans h.symm)⟩⟩,hz,.inl ⟨fst,e⟩⟩
  · exact ⟨⟨hz,.inl ⟨fst,e⟩⟩,hz,.inr ⟨snd,boolMatch ne e⟩⟩

def edgeInput (sub : P ⊆ j.F) {a : ℕ} (mass : p.limited a)
    (ok : j.ok s) (d : Bool) : MarkInput j d (edgePair p P d) (a+1+s) where
  Cside _ hx := hx.2
  Dside _ hy := hy.2
  Cbound y _ := by
    refine le_trans (eta_mono ?_) ((side_cost p (sub.trans j.sub) mass y).trans (Nat.le_add_right _ _))
    exact fun _ h => ⟨h.1.1,h.1.2.imp And.right And.right⟩
  Dbound x _ := by
    refine le_trans (eta_mono ?_) ((side_cost p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
    exact fun _ h => ⟨h.2.1,h.2.2.imp And.right And.right⟩
  Cpoint x _ := le_trans (eta_mono (fun _ h => h.1))
    ((mu_point p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
  Dpoint x _ := le_trans (eta_mono (fun _ h => h.2))
    ((mu_point p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
  A := j.A
  D := j.J
  L := j.J
  widthD x := (ok.1 x).trans (Nat.le_add_left _ _)
  widthL x := (ok.1 x).trans (Nat.le_add_left _ _)
  traceD a := by
    refine le_trans (eta_mono ?_) ((ok.2.1 a).trans (Nat.le_add_left _ _))
    exact fun _ h => ⟨sub h.1.1,h.1.2.imp And.right And.right⟩
  traceL a := by
    refine le_trans (eta_mono ?_) ((ok.2.1 a).trans (Nat.le_add_left _ _))
    exact fun _ h => ⟨sub h.2.1,h.2.2.imp And.right And.right⟩
  hit _ _ _ _ _ h := h

theorem edgeOutput (sub : P ⊆ j.F) (elig : StageEligible j)
    (h : MarkOutput j (edgePair p P d) t) :
    ∃ b : EdgeMarks j d P (t + t*t), b.R = p.crossing P h.W h.U := by
  obtain ⟨k⟩ := trimMarked h
  let J := fun x => if x ∈ k.M then h.K x else
    (if x ∈ h.U then (k.B x).biUnion h.K else ∅)
  let R := p.crossing P h.W h.U
  have wu : ∀ x ∈ h.W, p.side x ≠ d := fun _ hx => (h.wc hx).2
  have ud : ∀ y ∈ h.U, p.side y = d := fun _ hy => (h.ud hy).2
  have meet (x y) (hx : x ∈ k.M) (hy : y ∈ h.U) (e : p.g.G.Adj x y)
      (dis : Disjoint (j.J x) (j.J y)) : ¬ Disjoint (J x) (J y) := by
    obtain ⟨z,hz,hn⟩ := k.maximal x hx y hy e dis
    have ym : y ∉ k.M := fun h' => wu y (k.mw h') (ud y hy)
    rw [show J x = h.K x by simp [J,hx],
      show J y = (k.B y).biUnion h.K by simp [J,ym,hy]]
    exact fun h' => hn (h'.mono_right (Finset.subset_biUnion_of_mem h.K hz))
  refine ⟨⟨R,fun _ hz => hz.1.1,k.M,fun _ hx => h.wc (k.mw hx),h.A,J,?_,?_,?_,?_⟩,rfl⟩
  · intro x
    unfold J
    split
    · exact (h.wK x).trans (Nat.le_add_right _ _)
    split
    · apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_card_nsmul _ _ _ (fun z _ => h.wK z)).trans
      exact (Nat.mul_le_mul_right _ (k.count x)).trans (Nat.le_add_left _ _)
    · simp
  · intro a
    have key (x) (hx : p.side x = !d ∧ a ∈ J x) : x ∈ h.W ∧ a ∈ h.K x := by
      have hn : x ∉ h.U := by intro hy; have := (ud x hy).symm.trans hx.1; simp at this
      by_cases hm : x ∈ k.M
      · exact ⟨k.mw hm,by simpa [J,hm] using hx.2⟩
      · simp [J,hm,hn] at hx
    refine le_trans (eta_mono ?_) ((h.trK a).trans (Nat.le_add_right _ _))
    exact fun z hz => ⟨⟨hz.1.1.1,hz.2.imp (key _) (key _)⟩,hz.1.2⟩
  · rintro z ⟨hz,hmem⟩
    have e : p.g.G.Adj z.1 z.2 := j.sub (sub hz.1.1)
    have dis := elig z (sub hz.1.1)
    rcases hmem with hx | hy
    · exact meet _ _ hx (hz.2.2.resolve_left (fun h' => wu _ (k.mw hx) (ud _ h'))) e dis
    · exact fun bad => meet _ _ hy (hz.2.2.resolve_right
        (fun h' => wu _ (k.mw hy) (ud _ h'))) e.symm dis.symm bad.symm
  · refine le_trans (eta_mono ?_) (k.residual.trans (Nat.le_add_right _ _))
    rintro z ⟨hz,hn⟩
    refine ⟨⟨hz.1.1,?_⟩,hz.1.1,?_⟩
    · exact hz.1.2.imp (fun h' => ⟨h',fun h'' => hn (.inl ⟨hz,.inl h''⟩)⟩)
        (fun h' => ⟨h',fun h'' => hn (.inl ⟨hz,.inr h''⟩)⟩)
    · exact hz.2.2.imp (fun h' => ⟨h',fun h'' => hn (.inr ⟨hz,.inl ⟨ud _ h',h''⟩⟩)⟩)
        (fun h' => ⟨h',fun h'' => hn (.inr ⟨hz,.inr ⟨ud _ h',h''⟩⟩)⟩)

theorem edgeOfBipartiteMarking {T : SimpleGraph W} {a : ℕ}
    (mark : BipartiteMarking (BipFamily T a)) : EdgeMarking (BipFamily T a) := by
  intro d s g f P hg ok elig sub big
  obtain ⟨t,ht⟩ := mark d (a+1+s) g f (fun i => edgePair (g i) (P i) d) hg
    (fun i => edgeInput (sub i) (hg i).2 (ok i) d)
    (fun i => (big i).trans_le (edgeTotal ((sub i).trans (f i).sub) d))
  refine ⟨t+t*t,?_⟩
  intro m
  obtain ⟨i,h,hm⟩ := ht m
  obtain ⟨b,eq⟩ := edgeOutput (sub i) (elig i) h
  exact ⟨i,b,by rw [eq]; exact hm⟩

theorem shadowOutput (br : Bridge j d P q) (h : MarkOutput j q t) {m : ℕ}
    (big : m+t < q.mu h.W h.U) :
    ∃ b : ShadowMarks j d P q.C q.D t, m < p.μ P b.Y := by
  obtain ⟨k⟩ := trimMarked h
  let Y := h.U ∩ j.reach k.M
  have large : m < p.μ P Y := by
    have res := k.residual
    rw [br.val] at big res
    have inc : h.U ∩ j.reach h.W ⊆ Y ∪ ((h.U \ j.reach k.M) ∩ j.reach (h.W \ k.M)) := by
      rintro y ⟨hy,x,hx,e,el⟩
      by_cases hn : y ∈ j.reach k.M
      · exact Or.inl ⟨hy,hn⟩
      exact Or.inr ⟨⟨hy,hn⟩,x,⟨hx,fun hm => hn ⟨x,hm,e,el⟩⟩,e,el⟩
    have le := (mu_mono (Set.Subset.refl P) inc).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add le_rfl res))
    omega
  refine ⟨⟨k.M,Y,k.mw.trans h.wc,fun _ hy => h.ud hy.1,fun _ hy => hy.2,h.A,h.K,h.L,
    h.wK,h.wL,?_,?_,fun x hx y hy => h.hit x (k.mw hx) y hy.1,
    k.B,k.count,fun y hy => k.valid y hy.1,fun x hx y hy => k.maximal x hx y hy.1⟩,large⟩
  · intro a
    have le := h.trK a
    rw [br.val] at le
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) le
    rintro y ⟨hy,x,⟨hx,ha⟩,e,el⟩
    exact ⟨hy.1,x,⟨k.mw hx,ha⟩,e,el⟩
  · intro a
    have le := h.trL a
    rw [br.val] at le
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) le
    rintro y ⟨⟨hy,x,hx,e,el⟩,ha⟩
    exact ⟨⟨hy,ha⟩,x,k.mw hx,e,el⟩

variable {a b r n : ℕ}

def erasedPair (j : Stage p) (q : Pair p.g.G) (U : Set p.V) (Q : Finset j.A) :=
  q.trim (q.C ∩ U) (q.D \ j.bad Q) (fun _ h => h.1) (fun _ h => h.1)

theorem erasedBridge (br : Bridge j d P q) (U : Set p.V) (Q : Finset j.A) :
    Bridge j d P (erasedPair j q U Q) :=
  ⟨br.sub,fun x hx => br.source x hx.1,fun x hx => br.target x hx.1,br.val⟩

theorem erasedLarge (br : Bridge j d P q) (ok : j.ok s) {U : Set p.V} {Q : Finset j.A}
    (big : n+s*s < q.mu (q.C ∩ U) q.D) (com : ∀ x ∈ U, Q ⊆ j.J x) :
    n < (erasedPair j q U Q).total := by
  have ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    rintro rfl
    simp [q.empty] at big)
  obtain ⟨x,hx⟩ := ne
  have le : q.mu (q.C ∩ U) (j.bad Q) ≤ s*s := by
    rw [br.val]
    exact (mu_mono br.sub (by exact fun _ h => h.1)).trans ((badCost ok Q).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card (com _ hx)).trans (ok.1 x))))
  have cov : q.D ⊆ (q.D \ j.bad Q) ∪ j.bad Q :=
    fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
  have le' := (q.mono (Set.Subset.refl (q.C ∩ U)) cov).trans ((q.sub _ _ _).trans
    (Nat.add_le_add le_rfl le))
  change n < q.mu (q.C ∩ U) (q.D \ j.bad Q)
  omega

def shadowInput (br : Bridge j d P q) (ok : j.ok s) (mass : p.limited a)
    (low : ∀ y ∈ q.D, q.value y ≤ b) (U : Set p.V) (Q : Finset j.A)
    (rem : ∀ c ∉ Q, q.mu (q.C ∩ {x | x ∈ U ∧ c ∈ j.J x}) q.D ≤ r) :
    MarkInput j d (erasedPair j q U Q) (a+1+s+b+r) where
  Cside x hx := (br.source x hx.1).2.1
  Dside x hx := br.target x hx.1
  Cbound y hy := by
    refine (q.mono ?_ (by exact fun _ h => h.1)).trans ((low y hy.1).trans (by omega))
    exact fun _ h => ⟨h.1.1,h.2⟩
  Dbound x _ := by
    rw [(erasedBridge br U Q).val]
    refine (mu_mono (Set.Subset.refl _) ?_).trans
      ((side_cost p (br.sub.trans j.sub) mass x).trans (by omega))
    exact fun _ h => h.1.2
  Cpoint x _ := by
    rw [(erasedBridge br U Q).val]
    refine (mu_mono (Set.Subset.refl _) ?_).trans
      ((side_cost p (br.sub.trans j.sub) mass x).trans (by omega))
    rintro y ⟨_,z,hz,e,_⟩
    change z = x at hz
    subst z
    exact e
  Dpoint y _ := by
    rw [(erasedBridge br U Q).val]
    exact (mu_mono (Set.Subset.refl _) (by exact fun _ h => h.1)).trans
      ((mu_point p (br.sub.trans j.sub) mass y).trans (by omega))
  A := j.A
  D x := j.J x \ Q
  L := j.J
  widthD x := (Finset.card_le_card Finset.sdiff_subset).trans ((ok.1 x).trans (by omega))
  widthL x := (ok.1 x).trans (by omega)
  traceD c := by
    by_cases hc : c ∈ Q
    · simp [hc,(erasedPair j q U Q).empty]
    · refine (q.mono ?_ (by exact fun _ h => h.1)).trans ((rem c hc).trans (by omega))
      exact fun _ h => ⟨h.1.1,h.1.2,(Finset.mem_sdiff.mp h.2).1⟩
  traceL c := by
    rw [(erasedBridge br U Q).val]
    exact (mu_mono br.sub (by exact fun _ h => h.1.2)).trans ((ok.2.1 c).trans (by omega))
  hit x _ y hy _ h := by
    obtain ⟨c,hx,hc⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.not_disjoint_iff.mpr ⟨c,Finset.mem_sdiff.mpr ⟨hx,fun h => hy.2 ⟨c,h,hc⟩⟩,hc⟩

theorem shadowOfBipartiteMarking {T : SimpleGraph W} {a : ℕ}
    (mark : BipartiteMarking (BipFamily T a)) : ShadowMarking (BipFamily T a) := by
  intro s b d g f q P hg ok br big low
  obtain ⟨r,small⟩ := eraseCommon (fun i => (f i).J)
    (fun i X => (q i).mu ((q i).C ∩ X) (q i).D)
    (fun i => by simp [(q i).empty]) s (fun i => (ok i).1)
    (fun n => ⟨n,by simpa [Pair.total] using big n⟩)
  choose i U Q large com rem using fun n => small (n+s*s)
  obtain ⟨t,ht⟩ := mark d (a+1+s+b+r) (fun n => g (i n)) (fun n => f (i n))
    (fun n => erasedPair (f (i n)) (q (i n)) (U n) (Q n)) (fun n => hg (i n))
    (fun n => shadowInput (br (i n)) (ok (i n)) (hg (i n)).2 (low (i n)) (U n) (Q n) (rem n))
    (fun n => erasedLarge (br (i n)) (ok (i n)) (large n) (com n))
  refine ⟨t,?_⟩
  intro m
  obtain ⟨n,h,hm⟩ := ht (m+t)
  obtain ⟨piece,le⟩ := shadowOutput (erasedBridge (br (i n)) (U n) (Q n)) h hm
  exact ⟨i n,{piece with
    sub := fun _ hx => (piece.sub hx).1
    st := fun _ hy => (piece.st hy).1},le⟩

/-- The two uses of marking suffice, with the sampling theorem discharged. -/
theorem theorem9_of_bipartite_marking {W : Type} [Finite W] {T : SimpleGraph W}
    {a : ℕ} (ht : T.IsTree) (mark : BipartiteMarking (BipFamily T a)) :
    BipartiteLists T a :=
  theorem9_remaining ht epsilonNet (edgeOfBipartiteMarking mark) (shadowOfBipartiteMarking mark)

end
end GS

/-! ### Upstream module `GSProof/Mark.lean` -/

/-! Appendix C, the bipartite case of Claim 20 and Lemma 11. -/
namespace GS.Mark
open _root_.SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section
variable {W : Type} {T : SimpleGraph W} {p : BipHost} {d : Bool} {s t b h H : ℕ}

def nb (p : BipHost) (X : Set p.V) := {y | ∃ x ∈ X, p.g.G.Adj x y}

structure Cover (p : BipHost) (d : Bool) (b : ℕ) where
  C : Set p.V
  D : Set p.V
  sc : ∀ x ∈ C, p.side x = d
  sd : ∀ x ∈ D, p.side x ≠ d
  ν : Set p.V → ℕ
  zero : ν ∅ = 0
  mono : Monotone ν
  sub : ∀ X Y, ν (X ∪ Y) ≤ ν X + ν Y
  cov : D ⊆ nb p C
  shadow : ∀ x ∈ D, ν (D ∩ nb p (C ∩ p.g.G.neighborSet x)) ≤ b

structure Thin (c : Cover p d b) (t : ℕ) where
  U : Set p.V
  V : Set p.V
  uc : U ⊆ c.C
  vd : V ⊆ c.D
  cov : V ⊆ nb p U
  A : Type
  K : p.V → Finset A
  I : p.V → Finset A
  widthK : ∀ x, (K x).card ≤ t
  widthI : ∀ y, (I y).card ≤ t
  cross : ∀ x ∈ U, ∀ y ∈ V, p.g.G.Adj x y → ¬ Disjoint (K x) (I y)
  trK : ∀ a, c.ν (V ∩ nb p {x | x ∈ U ∧ a ∈ K x}) ≤ t
  trI : ∀ a, c.ν {y | y ∈ V ∧ a ∈ I y} ≤ t

abbrev Family := ∀ (p : BipHost), Set p.V → Set p.V → Prop

def Fair (T : SimpleGraph W) (d : Bool) (R : Family) : Prop :=
  ∀ b (g : ℕ → BipHost) (c : ∀ i, Cover (g i) d b),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (c i).D (c i).C) →
    (∀ i, i < (c i).ν (c i).D) →
    ∃ t, ∀ m, ∃ i, ∃ u : Thin (c i) t, m < (c i).ν u.V

def Her (R : Family) := ∀ {p X Y X' Y'}, R p X Y → X' ⊆ X → Y' ⊆ Y → R p X' Y'

def Goal (T : SimpleGraph W) (d : Bool) (R : Family) :=
  ∀ s (g : ℕ → BipHost) (j : ∀ i, Stage (g i)) (q : ∀ i, Pair (g i).g.G),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (q i).C (q i).D) →
    (∀ i, MarkInput (j i) d (q i) s) → (∀ i, i < (q i).total) →
    ∃ t, ∀ m, ∃ i, ∃ h : MarkOutput (j i) (q i) t, m < (q i).mu h.W h.U

structure Job (p : BipHost) (d : Bool) (s : ℕ) where
  j : Stage p
  q : Pair p.g.G
  l : MarkInput j d q s
  ne : ∀ x ∈ q.C, (l.D x).Nonempty

variable (w : Job p d s)

def mask : SimpleGraph p.V where
  Adj x y := p.g.G.Adj x y ∧ x ∈ w.q.C ∪ w.q.D ∧ y ∈ w.q.C ∪ w.q.D
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem masked [Finite W] (ht : T.IsTree) (free : ¬ T ⊴ p.g.G) : ¬ T ⊴ mask w := by
  rintro ⟨f⟩
  apply free
  refine ⟨⟨f.toEmbedding,?_⟩⟩
  intro x y
  change p.g.G.Adj (f x) (f y) ↔ T.Adj x y
  by_cases eq : x = y
  · simp [eq]
  have inside (a b : W) (ne : a ≠ b) : f a ∈ w.q.C ∪ w.q.D := by
    obtain ⟨u⟩ := ht.connected a b
    cases u with
    | nil => exact (ne rfl).elim
    | cons e _ => exact (f.map_rel_iff.mpr e).2.1
  exact ⟨fun e => f.map_rel_iff.mp ⟨e,inside x y eq,inside y x (Ne.symm eq)⟩,
    fun e => (f.map_rel_iff.mpr e).1⟩

def maskedHost : BipHost :=
  {p with g := ⟨p.g.V,p.g.fin,mask w⟩,split := fun h => p.split h.1}

structure Zone (H : ℕ) (u : Pair (mask w)) where
  M : Set p.V
  Y : Set p.V
  mc : M ⊆ w.q.C
  yd : Y ⊆ w.q.D
  split : u.C ⊆ w.q.D \ Y
  dc : u.D ⊆ w.q.C \ M
  away : ∀ y ∈ Y, y ∉ w.j.reach M
  sat : ∀ y ∈ u.C, ∃ B, Packed w.j w.l.D M y B ∧ H ≤ B.card
  val : ∀ A B, u.mu A B = w.q.mu (B ∩ nb p A) Y

def zonePair (U V Y : Set p.V) (uc : U ⊆ w.q.D) (vc : V ⊆ w.q.C) : Pair (mask w) where
  C := U
  D := V
  mu A B := w.q.mu (B ∩ nb p A) Y
  empty := by intro; simp [nb,w.q.empty]
  empty' := by intro; simp [w.q.empty]
  mono := by
    intro A A' B B' hA hB
    apply w.q.mono _ (Set.Subset.refl _)
    rintro y ⟨hy,x,hx,e⟩
    exact ⟨hB hy,x,hA hx,e⟩
  sub := by
    intro A B C
    rw [Set.union_inter_distrib_right]
    exact w.q.sub' _ _ _
  sub' := by
    intro A B C
    rw [show nb p (A ∪ B) = nb p A ∪ nb p B by ext; simp [nb,or_and_right,exists_or],
      Set.inter_union_distrib_left]
    exact w.q.sub' _ _ _
  sep := w.q.sep.symm.mono uc vc
  indep := (mask w).isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e.1 ((w.l.Dside x (uc hx)).trans (w.l.Dside y (uc hy)).symm)

theorem maskCost (X : Set p.V) (xc : X ⊆ w.q.C) (F : Set p.V) :
    w.q.mu {x | x ∈ X ∧ ¬ Far (mask w) F x} w.q.D ≤ F.ncard * (s+s) := by
  have hf := Set.toFinite F
  induction F,hf using Set.Finite.induction_on with
  | empty => simp [Far,w.q.empty]
  | @insert v F hv _ ih =>
    let Z := X ∩ (mask w).neighborSet v
    have small : w.q.mu Z w.q.D ≤ s := by
      by_cases hd : v ∈ w.q.D
      · refine (w.q.mono ?_ (Set.Subset.refl _)).trans (w.l.Cbound v hd)
        exact fun _ h => ⟨xc h.1,h.2.1⟩
      have e : Z = ∅ := by
        ext x
        refine iff_of_false (fun h => ?_) (by simp)
        exact p.split h.2.1 (boolMatch (w.l.Cside v (h.2.2.1.resolve_right hd)).symm
          (w.l.Cside x (xc h.1)).symm)
      rw [e,w.q.empty]; omega
    have pt : w.q.mu (X ∩ {v}) w.q.D ≤ s := by
      by_cases h : v ∈ X
      · exact (w.q.mono Set.inter_subset_right (Set.Subset.refl _)).trans (w.l.Cpoint v (xc h))
      simp [show X ∩ {v} = ∅ by ext; simp; grind,w.q.empty]
    let A := {x | x ∈ X ∧ ¬ Far (mask w) F x}
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    refine (w.q.mono ?_ (Set.Subset.refl _)).trans ((w.q.sub' A (X ∩ {v} ∪ Z) _).trans
      (Nat.add_le_add ih ((w.q.sub' _ _ _).trans (Nat.add_le_add pt small))))
    rintro x ⟨hx,hn⟩
    by_contra hc
    apply hn
    rintro y (rfl|hy)
    · rintro (rfl|e)
      · exact hc (.inr (.inl ⟨hx,rfl⟩))
      · exact hc (.inr (.inr ⟨hx,e⟩))
    · exact fun e => hc (.inl ⟨hx,fun f => f _ hy e⟩)

def zoneWorld (H : ℕ) : World (mask w) (s+s) where
  ok u := Nonempty (Zone w H u)
  trim := by
    rintro u ⟨z⟩ A B hA hB
    exact ⟨⟨z.M,z.Y,z.mc,z.yd,hA.trans z.split,hB.trans z.dc,z.away,
      fun x hx => z.sat x (hA hx),z.val⟩⟩
  point := by
    rintro u ⟨z⟩ x hx
    rw [z.val]
    refine (w.q.mono ?_ z.yd).trans ((w.l.Cbound x (z.split hx).1).trans (by omega))
    rintro y ⟨hy,a,(rfl : a = x),e⟩
    exact ⟨(z.dc hy).1,e⟩
  cost := by
    rintro u ⟨z⟩ F
    rw [z.val]
    exact (w.q.mono (by exact fun _ h => h.1) z.yd).trans (maskCost w u.D (fun _ h => (z.dc h).1) F)

theorem rowCost (X : Set p.V) (xd : X ⊆ w.q.D) (F : Set p.V) :
    w.q.mu w.q.C {x | x ∈ X ∧ ¬ Far (mask w) F x} ≤ F.ncard * (s+s) := by
  have hf := Set.toFinite F
  induction F,hf using Set.Finite.induction_on with
  | empty => simp [Far,w.q.empty']
  | @insert v F hv _ ih =>
    let Z := X ∩ (mask w).neighborSet v
    have small : w.q.mu w.q.C Z ≤ s := by
      by_cases hc : v ∈ w.q.C
      · refine (w.q.mono (Set.Subset.refl _) ?_).trans (w.l.Dbound v hc)
        exact fun _ h => ⟨xd h.1,h.2.1⟩
      have e : Z = ∅ := by
        ext x
        refine iff_of_false (fun h => ?_) (by simp)
        exact p.split h.2.1 ((w.l.Dside v (h.2.2.1.resolve_left hc)).trans
          (w.l.Dside x (xd h.1)).symm)
      rw [e,w.q.empty']; omega
    have pt : w.q.mu w.q.C (X ∩ {v}) ≤ s := by
      by_cases h : v ∈ X
      · exact (w.q.mono (Set.Subset.refl _) Set.inter_subset_right).trans (w.l.Dpoint v (xd h))
      simp [show X ∩ {v} = ∅ by ext; simp; grind,w.q.empty']
    let A := {x | x ∈ X ∧ ¬ Far (mask w) F x}
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    refine (w.q.mono (Set.Subset.refl _) ?_).trans ((w.q.sub _ A (X ∩ {v} ∪ Z)).trans
      (Nat.add_le_add ih ((w.q.sub _ _ _).trans (Nat.add_le_add pt small))))
    rintro x ⟨hx,hn⟩
    by_contra hc
    apply hn
    rintro y (rfl|hy)
    · rintro (rfl|e)
      · exact hc (.inr (.inl ⟨hx,rfl⟩))
      · exact hc (.inr (.inr ⟨hx,e⟩))
    · exact fun e => hc (.inl ⟨hx,fun f => f _ hy e⟩)

def Failed (m n : ℕ) :=
  ∀ h : MarkOutput w.j w.q m, w.q.mu h.W h.U ≤ n

theorem extractZone {m n : ℕ} (pos : 0 < H) (fail : Failed w (m+H+s) n)
    (X Y : Set p.V) (xc : X ⊆ w.q.C) (yd : Y ⊆ w.q.D) (large : n < w.q.mu X Y) :
    ∃ u : Pair (mask w), ∃ z : Zone w H u,
      m < u.total ∧ u.C ⊆ Y ∧ u.D ⊆ X ∧ z.Y ⊆ Y := by
  have bad : ¬ (∀ M ⊆ X, ∀ S ⊆ Y, S ⊆ w.j.reach M →
      (∀ y ∈ S, ∃ B, Packed w.j w.l.D M y B ∧ H ≤ B.card) →
      (∀ x ∈ X \ M, ∃ y ∈ S, p.g.G.Adj x y) →
      w.q.mu (X \ M) (Y \ w.j.reach M) ≤ m+H+s) := by
    intro good
    refine large.not_ge (fail ⟨X,Y,xc,yd,w.l.A,w.l.D,w.l.L,
      fun x => (w.l.widthD x).trans (by omega),fun x => (w.l.widthL x).trans (by omega),
      fun x hx => w.ne x (xc hx),?_,?_,fun x hx y hy => w.l.hit x (xc hx) y (yd hy),
      H,pos,by omega,good⟩)
    · intro a
      refine (w.q.mono ?_ yd).trans ((w.l.traceD a).trans (by omega))
      exact fun _ h => ⟨xc h.1,h.2⟩
    · intro a
      refine (w.q.mono xc ?_).trans ((w.l.traceL a).trans (by omega))
      exact fun _ h => ⟨yd h.1,h.2⟩
  push Not at bad
  obtain ⟨M,mx,S,sy,reach,sat,cov,gt⟩ := bad
  let V := X \ M
  let A := Y \ w.j.reach M
  have vc : V ⊆ w.q.C := fun _ h => xc h.1
  have ad : A ⊆ w.q.D := fun _ h => yd h.1
  refine ⟨zonePair w S V A (sy.trans yd) vc,
    ⟨M,A,mx.trans xc,ad,fun _ h => ⟨yd (sy h),fun a => a.2 (reach h)⟩,
      fun _ h => ⟨xc h.1,h.2⟩,fun _ h => h.2,sat,fun _ _ => rfl⟩,?_,sy,
      fun _ h => h.1,fun _ h => h.1⟩
  change m < w.q.mu (V ∩ nb p S) A
  have h : V ⊆ nb p S := by
    intro x hx
    obtain ⟨y,hy,e⟩ := cov x hx
    exact ⟨y,hy,e.symm⟩
  rw [Set.inter_eq_left.mpr h]
  exact (Nat.le_add_right m _).trans_lt ((Nat.le_add_right _ s).trans_lt gt)

variable {g : ℕ → BipHost} (f : ∀ i, Job (g i) d s)
def Fails := ∀ t, ∃ n, ∀ i, Failed (f i) t n

def zones (free : ∀ i, ¬ T ⊴ (g i).g.G) [Finite W] (ht : T.IsTree)
    (big : ∀ i, i < (f i).q.total) (fail : Fails f) (pos : 0 < H) :
    System T (s+s) where
  I := ℕ
  g i := (maskedHost (f i)).g
  free i := masked _ ht (free i)
  w i := zoneWorld (f i) H
  large := by
    intro m
    obtain ⟨n,hn⟩ := fail (m+H+s)
    obtain ⟨u,z,gt,_⟩ := extractZone (f n) pos (hn n) _ _
      (Set.Subset.refl _) (Set.Subset.refl _) (big n)
    exact ⟨n,u,⟨z⟩,gt⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := fail (m+H+s)
    refine ⟨n+b*(s+s),?_⟩
    rintro i u ⟨z⟩ gt F hf
    let X := u.D ∩ nb (g i) u.C
    let A := {y | y ∈ z.Y ∧ Far (mask (f i)) F y}
    let B := {y | y ∈ z.Y ∧ ¬ Far (mask (f i)) F y}
    have xc : X ⊆ (f i).q.C := fun _ h => (z.dc h.1).1
    have le : u.total ≤ (f i).q.mu X A + b*(s+s) := by
      erw [Pair.total,z.val]
      have cov : z.Y ⊆ A ∪ B := fun y hy => (em _).imp (And.intro hy) (And.intro hy)
      exact ((f i).q.mono (Set.Subset.refl _) cov).trans (((f i).q.sub _ _ _).trans
        (Nat.add_le_add le_rfl (((f i).q.mono xc (Set.Subset.refl _)).trans
          ((rowCost _ _ z.yd F).trans (Nat.mul_le_mul_right _ hf)))))
    obtain ⟨v,l,hv,va,vx,la⟩ := extractZone (f i) pos (hn i) X A xc (fun _ h => z.yd h.1)
      (by omega)
    refine ⟨v,⟨l⟩,hv,fun _ h => (vx h).1,
      fun _ h => ⟨fun h' => (z.split h').2 (va h).1,(va h).2⟩,?_⟩
    intro Z hz
    erw [l.val,z.val]
    exact (f i).q.mono (fun _ h => ⟨h.1,(vx (hz h.1)).2⟩) (fun _ h => (la h).1)

variable {w} {u : Pair (mask w)} (z : Zone w H u)

def cover (low : ∀ x ∈ u.D, u.value x ≤ b) : Cover p d b where
  C := u.C
  D := u.D ∩ nb p u.C
  sc x hx := w.l.Dside x (z.split hx).1
  sd x hx := w.l.Cside x (z.dc hx.1).1
  ν X := w.q.mu X z.Y
  zero := w.q.empty _
  mono _ _ h := w.q.mono h (Set.Subset.refl _)
  sub X Y := w.q.sub' X Y z.Y
  cov _ h := h.2
  shadow x hx := by
    have le := low x hx.1
    rw [Pair.value,z.val] at le
    refine (w.q.mono ?_ (Set.Subset.refl _)).trans le
    rintro y ⟨hy,a,⟨ha,e⟩,e'⟩
    exact ⟨hy.1,a,⟨ha,e,Or.inl (z.dc hx.1).1,Or.inr (z.split ha).1⟩,e'⟩

structure Reverse (w : Job p d s) (v : Job p d t) (H : ℕ) : Prop where
  src : v.q.C ⊆ w.q.C
  tgt : v.q.D ⊆ w.q.D
  fail : ∀ m n, Failed w m n → Failed v m n
  old : ∀ x y, Disjoint (v.l.D x) (v.l.D y) → Disjoint (w.l.D x) (w.l.D y)
  lift : ∀ x ∈ v.q.C, ∃ a ∈ w.q.D, a ∉ v.q.D ∧ p.g.G.Adj a x ∧
    (∀ y ∈ v.q.C, Disjoint (v.l.D x) (v.l.D y) → ¬ p.g.G.Adj a y) ∧
    ∃ M ⊆ w.q.C, ∃ B, Packed w.j w.l.D M a B ∧ H ≤ B.card ∧
      ∀ y ∈ v.q.D, y ∉ w.j.reach M

theorem advance {low : ∀ x ∈ u.D, u.value x ≤ b} (a : Thin (cover z low) t) :
    ∃ v : Job p d (s+(t+t)), Reverse w v H ∧ v.q.total = (cover z low).ν a.V := by
  have get : ∀ x, x ∈ a.V → ∃ y ∈ a.U, p.g.G.Adj y x := fun _ h => a.cov h
  let r := fun x => if hx : x ∈ a.V then (get x hx).choose else x
  have hr (x) (hx : x ∈ a.V) : r x ∈ a.U ∧ p.g.G.Adj (r x) x := by
    simp only [r,dite_eq_left hx]
    exact (get x hx).choose_spec
  let L := fun x => a.I x ∪ a.K (r x)
  let D := fun x => ((w.l.D x).map (Function.Embedding.inl (β := a.A))) ∪
    ((L x).map Function.Embedding.inr)
  let E := fun x => (w.l.L x).map (Function.Embedding.inl (β := a.A))
  have xc : a.V ⊆ w.q.C := fun _ h => (z.dc (a.vd h).1).1
  let q := w.q.trim a.V z.Y xc z.yd
  let l : MarkInput w.j d q (s+(t+t)) := by
    refine ⟨fun _ hx => w.l.Cside _ (xc hx),fun _ hy => w.l.Dside _ (z.yd hy),
      ?_,?_,?_,?_,w.l.A ⊕ a.A,D,E,?_,?_,?_,?_,?_⟩
    · intro y hy
      refine (w.q.mono ?_ z.yd).trans ((w.l.Cbound y (z.yd hy)).trans (by omega))
      exact fun _ h => ⟨xc h.1,h.2⟩
    · intro x hx
      refine (w.q.mono xc ?_).trans ((w.l.Dbound x (xc hx)).trans (by omega))
      exact fun _ h => ⟨z.yd h.1,h.2⟩
    · exact fun x hx => (w.q.mono (Set.Subset.refl _) z.yd).trans
        ((w.l.Cpoint x (xc hx)).trans (by omega))
    · exact fun y hy => (w.q.mono xc (Set.Subset.refl _)).trans
        ((w.l.Dpoint y (z.yd hy)).trans (by omega))
    · intro x
      exact (Finset.card_union_le _ _).trans (by
        simpa using Nat.add_le_add (w.l.widthD x)
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (a.widthI x) (a.widthK (r x)))))
    · intro x
      simpa [E] using (w.l.widthL x).trans (Nat.le_add_right s (t+t))
    · rintro (c|c)
      · refine (w.q.mono ?_ z.yd).trans ((w.l.traceD c).trans (by omega))
        exact fun _ h => ⟨xc h.1,by simpa [D,GS.inlValue,GS.inrValue] using h.2⟩
      · refine (w.q.mono ?_ (Set.Subset.refl _)).trans ((w.q.sub' _ _ _).trans
          ((Nat.add_le_add (a.trI c) (a.trK c)).trans (by omega)))
        rintro x ⟨hx,hc⟩
        simp only [D,L] at hc
        have hh : c ∈ L x := by simpa [L] using hc
        exact (Finset.mem_union.mp hh).imp (And.intro hx) (fun h =>
          ⟨hx,r x,⟨(hr x hx).1,h⟩,(hr x hx).2⟩)
    · rintro (c|c)
      · refine (w.q.mono xc ?_).trans ((w.l.traceL c).trans (by omega))
        exact fun _ h => ⟨z.yd h.1,by simpa [E,GS.inlValue] using h.2⟩
      · change w.q.mu a.V {y | y ∈ z.Y ∧ Sum.inr c ∈ E y} ≤ _
        simp [E,w.q.empty']
    · intro x hx y hy e bad
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (w.l.hit x (xc hx) y (z.yd hy) e bad)
      exact Finset.not_disjoint_iff.mpr ⟨.inl c,by simp [D,hc],
        by simp [E,hc']⟩
  have ne : ∀ x ∈ q.C, (l.D x).Nonempty := by
    intro x hx
    obtain ⟨c,hc⟩ := w.ne x (xc hx)
    exact ⟨Sum.inl c,show Sum.inl c ∈ D x by simp [D,hc]⟩
  let v : Job p d (s+(t+t)) := ⟨w.j,q,l,ne⟩
  refine ⟨v,⟨xc,z.yd,?_,?_,?_⟩,rfl⟩
  · intro m n hn out
    exact hn {out with wc := out.wc.trans xc,ud := out.ud.trans z.yd}
  · intro x y dis
    change Disjoint (D x) (D y) at dis
    exact Finset.disjoint_left.mpr fun c hx hy => Finset.disjoint_left.mp dis
      (show Sum.inl c ∈ D x by simp [D,hx])
      (by simp [D,hy])
  · intro x hx
    have hc : r x ∈ u.C := a.uc (hr x hx).1
    obtain ⟨B,hB,le⟩ := z.sat _ hc
    refine ⟨r x,(z.split hc).1,(z.split hc).2,(hr x hx).2,?_,z.M,z.mc,B,hB,le,z.away⟩
    intro y hy dis e
    obtain ⟨c,hl,hr'⟩ := Finset.not_disjoint_iff.mp (a.cross _ (hr x hx).1 y hy e)
    change Disjoint (D x) (D y) at dis
    exact Finset.disjoint_left.mp dis
      (show Sum.inr c ∈ D x by simp [D,L,hl])
      (by simp [D,L,hr'])

variable {R : Family}
theorem round [Finite W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R)
    (free : ∀ i, ¬ T ⊴ (g i).g.G) (rel : ∀ i, R (g i) (f i).q.C (f i).q.D)
    (big : ∀ i, i < (f i).q.total) (fail : Fails f) (pos : 0 < H) :
    ∃ t, ∀ m, ∃ i, ∃ v : Job (g i) d t, Reverse (f i) v H ∧ m < v.q.total := by
  let L := zones f free ht big fail pos
  obtain ⟨b,hb⟩ := GS.Shadow.lemma6 ht L 2 (fun i => bipClique (maskedHost (f i))) epsilonNet
  have pick (m : ℕ) : ∃ i, ∃ u : Pair (mask (f i)), ∃ _ : Zone (f i) H u,
      m < u.total ∧ ∀ x ∈ u.D, u.value x ≤ b := by
    obtain ⟨i,u,⟨z⟩,hu,low⟩ := hb m
    exact ⟨i,u,z,hu,low⟩
  choose i u z hu low using pick
  let c := fun m => cover (z m) (low m)
  have large m : m < (c m).ν (c m).D := by
    have gt := hu m
    rw [Pair.total,(z m).val] at gt
    exact gt
  obtain ⟨t,thin⟩ := fair b (fun m => g (i m)) c (fun m => free (i m))
    (fun m => her (rel _) (fun _ h => ((z m).dc h.1).1) (fun _ h => ((z m).split h).1)) large
  refine ⟨s+(t+t),?_⟩
  intro m
  obtain ⟨n,a,ha⟩ := thin m
  obtain ⟨v,rev,eq⟩ := advance (z n) a
  exact ⟨i n,v,rev,by rw [eq]; exact ha⟩

structure Start (T : SimpleGraph W) (E O : Set W) : Prop where
  ne : E.Nonempty
  dis : Disjoint E O
  even : ∀ x ∈ E, ∀ y ∈ E, ¬ T.Adj x y
  odd : ∀ x ∈ O, ∀ y ∈ O, ¬ T.Adj x y
  closed : ∀ x ∈ O, ∀ y, T.Adj x y → y ∈ E
  conn : ∀ A : Set W, ∀ x ∈ E ∪ O, x ∈ A →
    (∀ y ∈ E ∪ O, y ∈ A → ∀ z ∈ E ∪ O, T.Adj y z → z ∈ A) → E ∪ O ⊆ A

structure Grow (T : SimpleGraph W) (E O : Set W) (x y : W) (K : Set W) : Prop where
  xe : x ∈ E
  out : y ∉ E ∪ O
  leaf : ∀ u ∈ E, T.Adj y u ↔ u = x
  fresh : ∀ v ∈ K, v ∉ E ∪ O
  att : ∀ v ∈ K, T.Adj y v
  avoid : ∀ v ∈ K, ∀ u ∈ O, ¬ T.Adj u v

variable {E O K : Set W} {x y : W}
theorem grow (ht : T.IsTree) (st : Start T E O) (sub : E ∪ O ≠ Set.univ) :
    ∃ x y K, Grow T E O x y K ∧ Start T (E ∪ K) (insert y O) := by
  have pick : ∃ x ∈ E, ∃ y ∉ E ∪ O, T.Adj x y := by
    by_contra! no
    obtain ⟨a,ha⟩ := st.ne
    have aux {b c : W} (u : T.Walk b c) (hb : b ∈ E ∪ O) : c ∈ E ∪ O := by
      induction u with
      | nil => exact hb
      | cons e _ ih =>
        apply ih
        rcases hb with hb|hb
        · exact by_contra fun hn => no _ hb _ hn e
        exact Or.inl (st.closed _ hb _ e)
    exact sub (Set.eq_univ_of_forall fun b => (ht.connected a b).elim fun u => aux u (.inl ha))
  obtain ⟨x,hx,y,hy,edge⟩ := pick
  obtain ⟨A,ax,ay,cross⟩ := cut ht.isAcyclic edge
  have sa : E ∪ O ⊆ A := st.conn A _ (Or.inl hx) ax (by
    intro u _ hu v hv e
    exact by_contra fun hn => hy (((cross u hu v hn).mp e).2 ▸ hv))
  let K := T.neighborSet y \ {x}
  have ka (v) (hv : v ∈ K) : v ∉ A := by
    intro av
    exact hv.2 ((cross v av y ay).mp hv.1.symm).1
  have miss (u) (hu : u ∈ E ∪ O) (v) (hv : v ∈ K) : ¬ T.Adj u v := by
    intro e
    exact hv.1.ne ((cross _ (sa hu) v (ka v hv)).mp e).2.symm
  have gr : Grow T E O x y K := ⟨hx,hy,fun u hu =>
    ⟨fun e => ((cross u (sa (.inl hu)) y ay).mp e.symm).1,by rintro rfl; exact edge.symm⟩,
    fun v hv h => ka v hv (sa h),fun _ h => h.1,fun _ hv _ hu => miss _ (.inr hu) _ hv⟩
  refine ⟨x,y,K,gr,⟨⟨x,.inl hx⟩,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    rintro v (he|hk) (rfl|ho)
    · exact hy (.inl he)
    · exact Set.disjoint_left.mp st.dis he ho
    · exact hk.1.ne rfl
    · exact gr.fresh _ hk (.inr ho)
  · rintro u (hu|hu) v (hv|hv)
    · exact st.even u hu v hv
    · exact miss u (.inl hu) v hv
    · exact fun e => miss v (.inl hv) u hu e.symm
    · intro e
      have k := isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic e
      obtain ⟨B,bu,bv,c⟩ := cut ht.isAcyclic e
      by_cases h : y ∈ B
      · exact hu.1.ne ((c y h v bv).mp hv.1).1
      exact hv.1.ne ((c u bu y h).mp hu.1.symm).2
  · rintro u (rfl|hu) v (rfl|hv)
    · exact T.loopless.irrefl _
    · exact fun e => hy (.inl (st.closed _ hv _ e.symm))
    · exact fun e => hy (.inl (st.closed _ hu _ e))
    · exact st.odd u hu v hv
  · rintro u (rfl|hu) v e
    · by_cases h : v = x
      · exact Or.inl (h.symm ▸ hx)
      · exact Or.inr ⟨e,h⟩
    · exact Or.inl (st.closed _ hu _ e)
  · intro B v hv bv step
    have inc : E ∪ O ⊆ (E ∪ K) ∪ insert y O :=
      fun _ h => h.imp Or.inl Or.inr
    have yn : y ∈ (E ∪ K) ∪ insert y O := .inr (.inl rfl)
    have old : ∃ u ∈ E ∪ O, u ∈ B := by
      rcases hv with (he|hk)|(rfl|ho)
      · exact ⟨_,.inl he,bv⟩
      · exact ⟨x,.inl hx,step y yn (step v (.inl (.inr hk)) bv y yn hk.1.symm)
          x (inc (.inl hx)) edge.symm⟩
      · exact ⟨x,.inl hx,step _ yn bv x (inc (.inl hx)) edge.symm⟩
      · exact ⟨_,.inr ho,bv⟩
    obtain ⟨u,hu,hb⟩ := old
    have old' := st.conn B u hu hb (fun _ hi h _ hj => step _ (inc hi) h _ (inc hj))
    have yb := step x (inc (.inl hx)) (old' (.inl hx)) y yn edge
    rintro z ((he|hk)|(rfl|ho))
    · exact old' (.inl he)
    · exact step _ yn yb _ (.inl (.inr hk)) hk.1
    · exact yb
    · exact old' (.inr ho)

structure Placed (w : Job p d s) (T : SimpleGraph W) (E O : Set W) where
  e : W → p.V
  o : W → p.V
  src : ∀ x ∈ E, e x ∈ w.q.C
  tgt : ∀ y ∈ O, o y ∈ w.q.D
  dis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (w.l.D (e x)) (w.l.D (e y))
  inj : Set.InjOn o O
  adj : ∀ x ∈ E, ∀ y ∈ O, p.g.G.Adj (o y) (e x) ↔ T.Adj y x

theorem complete (st : Start T E O) (eq : E ∪ O = Set.univ) (u : Placed w T E O) :
    T ⊴ p.g.G := by
  let j := fun x => if x ∈ E then u.e x else u.o x
  have eo (x) (hx : x ∉ E) : x ∈ O :=
    Or.resolve_left (show x ∈ E ∪ O by simp [eq]) hx
  have ne (x) (hx : x ∈ E) (y) (hy : y ∈ O) : u.e x ≠ u.o y := fun e =>
    w.l.Cside _ (u.src x hx) ((congrArg p.side e).trans (w.l.Dside _ (u.tgt y hy)))
  refine ⟨⟨⟨j,?_⟩,?_⟩⟩
  · intro x y e
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false] at e
    · by_contra h
      obtain ⟨a,ha⟩ := w.ne _ (u.src x hx)
      exact Finset.disjoint_left.mp (u.dis x hx y hy h) ha (e ▸ ha)
    · exact (ne x hx y (eo y hy) e).elim
    · exact (ne y hy x (eo x hx) e.symm).elim
    · exact u.inj (eo x hx) (eo y hy) e
  · intro x y
    change p.g.G.Adj (j x) (j y) ↔ _
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false]
    · exact iff_of_false (fun e => p.split e (boolMatch (w.l.Cside _ (u.src x hx)).symm
        (w.l.Cside _ (u.src y hy)).symm)) (st.even x hx y hy)
    · rw [p.g.G.adj_comm,T.adj_comm]; exact u.adj x hx y (eo y hy)
    · exact u.adj y hy x (eo x hx)
    · exact iff_of_false (fun e => p.split e ((w.l.Dside _ (u.tgt x (eo x hx))).trans
        (w.l.Dside _ (u.tgt y (eo y hy))).symm)) (st.odd x (eo x hx) y (eo y hy))

def cap (n s : ℕ) := n*s + n*s + n + 1

theorem lift [Fintype W] {v : Job p d t} (gr : Grow T E O x y K)
    (step : Reverse w v (cap (Fintype.card W) s)) (u : Placed v T E O) :
    Nonempty (Placed w T (E ∪ K) (insert y O)) := by
  obtain ⟨a,ha,na,ea,miss,M,mc,B,hB,big,away⟩ := step.lift _ (u.src x gr.xe)
  let D := Finset.univ.biUnion fun i => w.l.D (u.e i)
  let L := Finset.univ.biUnion fun i => w.l.L (u.o i)
  let n := Fintype.card W
  have width : (D ∪ L).card + n ≤ B.card := by
    refine le_trans ?_ big
    unfold cap
    refine le_trans ?_ (Nat.le_succ _)
    refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) _
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ s (fun i _ => w.l.widthD _))
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ s (fun i _ => w.l.widthL _))
  obtain ⟨A,ab,cnt,good⟩ := avoidUsed w.l.D B (D ∪ L) hB.2 n width
  let r := (Fintype.equivOfCardEq (α := W) (β := A) (by simpa [n] using cnt.symm))
  let k := fun i => (r i).val
  have kb i : k i ∈ B := ab (r i).property
  have kd i j : Disjoint (w.l.D (k i)) (w.l.D (u.e j)) :=
    (good _ (r i).property).mono_right ((Finset.subset_biUnion_of_mem
      (fun i => w.l.D (u.e i)) (Finset.mem_univ j)).trans Finset.subset_union_left)
  have ok i j (hj : j ∈ O) : ¬ p.g.G.Adj (u.o j) (k i) := by
    intro e
    have h' := hB.1 _ (kb i)
    have tgt := u.tgt j hj
    have hit := w.l.hit _ (mc h'.1) _ (step.tgt tgt) e.symm
      (fun dis => away _ tgt ⟨k i,h'.1,e.symm,dis⟩)
    exact hit ((good _ (r i).property).mono_right ((Finset.subset_biUnion_of_mem
      (fun i => w.l.L (u.o i)) (Finset.mem_univ j)).trans Finset.subset_union_right))
  let e := fun i => if i ∈ E then u.e i else k i
  let o := fun i => if i = y then a else u.o i
  have ek (i) (hi : i ∈ K) : e i = k i := ite_eq_right fun h => gr.fresh _ hi (.inl h)
  have oo (i) (hi : i ∈ O) : o i = u.o i := ite_eq_right fun (h : i = y) => gr.out (.inr (h ▸ hi))
  refine ⟨⟨e,o,?_,?_,?_,?_,?_⟩⟩
  · rintro i (hi|hi)
    · rw [show e i = u.e i from ite_eq_left hi]; exact step.src (u.src i hi)
    · rw [ek i hi]; exact mc (hB.1 _ (kb i)).1
  · rintro i (rfl|hi)
    · simpa [o] using ha
    · rw [oo _ hi]; exact step.tgt (u.tgt _ hi)
  · rintro i (hi|hi) j (hj|hj) hn
    · simp only [e,hi,hj,ite_true]; exact step.old _ _ (u.dis i hi j hj hn)
    · rw [ek j hj,show e i = u.e i from ite_eq_left hi]; exact (kd j i).symm
    · rw [ek i hi,show e j = u.e j from ite_eq_left hj]; exact kd i j
    · rw [ek i hi,ek j hj]
      exact hB.2 _ (kb i) _ (kb j) (fun h => hn (r.injective (Subtype.ext h)))
  · rintro i (rfl|hi) j (rfl|hj) he
    · rfl
    · rw [oo _ hj,show o _ = a from ite_eq_left rfl] at he
      exact (na (he.symm ▸ u.tgt _ hj)).elim
    · rw [oo _ hi,show o _ = a from ite_eq_left rfl] at he
      exact (na (he ▸ u.tgt _ hi)).elim
    · rw [oo _ hi,oo _ hj] at he; exact u.inj hi hj he
  · rintro i (hi|hi) j (rfl|hj)
    · rw [show e i = u.e i from ite_eq_left hi,show o _ = a from ite_eq_left rfl,gr.leaf i hi]
      exact ⟨fun h => by_contra fun hn => miss _ (u.src i hi) (u.dis x gr.xe i hi (Ne.symm hn)) h,
        by rintro rfl; exact ea⟩
    · rw [show e i = u.e i from ite_eq_left hi,oo _ hj]; exact u.adj i hi _ hj
    · rw [ek i hi,show o _ = a from ite_eq_left rfl]
      exact iff_of_true (hB.1 _ (kb i)).2.1.symm (gr.att _ hi)
    · rw [ek i hi,oo _ hj]; exact iff_of_false (ok i j hj) (gr.avoid i hi j hj)

def Force (T : SimpleGraph W) (d : Bool) (R : Family) (E O : Set W) :=
  ∀ s (g : ℕ → BipHost) (f : ∀ i, Job (g i) d s),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (f i).q.C (f i).q.D) →
    (∀ i, i < (f i).q.total) → Fails f →
    ∃ i, Nonempty (Placed (f i) T E O)

theorem one (T : SimpleGraph W) (d : Bool) (R : Family) (x : W) :
    Force T d R {x} ∅ := by
  intro s g f _ _ big _
  have ne : (f 0).q.C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    have h := big 0
    rw [Pair.total,e,(f 0).q.empty] at h
    omega)
  obtain ⟨a,ha⟩ := ne
  exact ⟨0,⟨⟨fun _ => a,fun _ => a,fun _ _ => ha,by simp,by simp,by simp [Set.InjOn],by simp⟩⟩⟩

theorem more [Fintype W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R)
    (gr : Grow T E O x y K) (ih : Force T d R E O) : Force T d R (E ∪ K) (insert y O) := by
  intro s g f free rel big fail
  obtain ⟨t,h⟩ := round f ht her fair free rel big fail
    (show 0 < cap (Fintype.card W) s by unfold cap; omega)
  choose i v rev large using h
  have bad : Fails v := by
    intro t
    obtain ⟨n,hn⟩ := fail t
    exact ⟨n,fun m => (rev m).fail _ _ (hn _)⟩
  obtain ⟨m,⟨u⟩⟩ := ih t (fun m => g (i m)) v (fun _ => free _)
    (fun m => her (rel _) (rev m).src (rev m).tgt) large bad
  exact ⟨i m,lift gr (rev m) u⟩

theorem all [Fintype W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R) :
    ∃ E O, Start T E O ∧ E ∪ O = Set.univ ∧ Force T d R E O := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let S := Finset.univ.filter fun O : Finset W => ∃ E, Start T E O ∧ Force T d R E O
  have st : Start T {x} ∅ :=
    ⟨⟨x,rfl⟩,by simp,by simp,by simp,by simp,by simp⟩
  have ns : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (show ∃ E, Start T E ∅ ∧ Force T d R E ∅ from ⟨_,st,one _ _ _ x⟩)⟩⟩
  obtain ⟨O,hO,mx⟩ := S.exists_max_image Finset.card ns
  obtain ⟨E,st,force⟩ := (Finset.mem_filter.mp hO).2
  refine ⟨E,O,st,?_,force⟩
  by_contra hn
  obtain ⟨x,y,K,gr,st'⟩ := grow ht st hn
  have le := mx (insert y O) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [Finset.coe_insert]
    exact ⟨_,st',more ht her fair gr force⟩⟩)
  rw [Finset.card_insert_of_notMem (show y ∉ O from fun h => gr.out (.inr h))] at le
  omega

def init {j : Stage p} {q : Pair p.g.G} (a : MarkInput j d q s) : Job p d (s+1) where
  j := j
  q := q
  l := by
    let L := fun x => (a.L x).map (Function.Embedding.inl (β := p.V))
    refine ⟨a.Cside,a.Dside,fun x hx => (a.Cbound x hx).trans (by omega),
      fun x hx => (a.Dbound x hx).trans (by omega),fun x hx => (a.Cpoint x hx).trans (by omega),
      fun x hx => (a.Dpoint x hx).trans (by omega),a.A ⊕ p.V,named a.D,L,namedWidth _ a.widthD,
      fun x => by simpa [L] using (a.widthL x).trans (Nat.le_succ _),?_,?_,?_⟩
    · rintro (c|x)
      · simpa [named,GS.inlValue] using (a.traceD c).trans (Nat.le_succ _)
      · by_cases hx : x ∈ q.C
        · have he : {y | y ∈ q.C ∧ Sum.inr x ∈ named a.D y} = {x} := by
            ext; simp [named]; grind
          rw [he]; exact (a.Cpoint x hx).trans (Nat.le_succ _)
        · have he : {y | y ∈ q.C ∧ Sum.inr x ∈ named a.D y} = ∅ := by
            ext; simp [named]; grind
          rw [he,q.empty]; omega
    · rintro (c|x)
      · simpa [L,GS.inlValue] using (a.traceL c).trans (Nat.le_succ _)
      · simp [L,q.empty']
    · intro x hx y hy e bad
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (a.hit _ hx _ hy e bad)
      exact Finset.not_disjoint_iff.mpr ⟨.inl c,by simp [named,hc],
        by simp [L,hc']⟩
  ne := fun x _ => ⟨Sum.inr x,Finset.mem_insert_self _ _⟩

theorem claim20 [Finite W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R) :
    Goal T d R := by
  let _ := Fintype.ofFinite W
  obtain ⟨E,O,st,eq,force⟩ := all ht her fair
  intro s g j q free rel l big
  by_contra! fail
  obtain ⟨i,⟨u⟩⟩ := force (s+1) g (fun i => init (l i)) free rel big fail
  exact free i (complete st eq u)

/- The private neighbours in Lemma 11. Use all rooted subtrees of T with at
most k vertices, so no auxiliary complete d-ary tree is needed. -/
structure Grove (T : SimpleGraph W) (k : ℕ) (p : BipHost) (C D : Set p.V) where
  F : p.V → Set p.V
  root : ∀ x ∈ C, x ∈ F x
  quiet : ∀ x ∈ C, ∀ y ∈ F x, y ≠ x → Far p.g.G D y
  sep : ∀ x ∈ C, ∀ z ∈ C, x ≠ z → ∀ u ∈ F x, ∀ v ∈ F z, ¬ Near p.g.G u v
  tree : ∀ x ∈ C, ∀ a S, Plan T a S → S.ncard ≤ k →
    ∃ f, CopyOn T p.g.G S f ∧ f a = x ∧ ∀ i ∈ S, f i ∈ F x

def Trees (T : SimpleGraph W) (k : ℕ) : Family := fun p C D => Nonempty (Grove T k p C D)
variable {k m : ℕ} {c : Cover p d b} {U V : Set p.V}

theorem treesHer (T : SimpleGraph W) (k : ℕ) : Her (Trees T k) := by
  rintro p X Y X' Y' ⟨a⟩ hx hy
  exact ⟨⟨a.F,fun _ h => a.root _ (hx h),fun _ h _ hv ne _ hu =>
    a.quiet _ (hx h) _ hv ne _ (hy hu),fun _ h _ g => a.sep _ (hx h) _ (hx g),
    fun _ h => a.tree _ (hx h)⟩⟩

structure Saved (c : Cover p d b) (k : ℕ) (U V : Set p.V) where
  uc : U ⊆ c.C
  vd : V ⊆ c.D
  cov : V ⊆ nb p U
  S : p.V → Set p.V
  many : ∀ x ∈ U, k ≤ (S x).ncard
  sub : ∀ x ∈ U, S x ⊆ c.D \ V
  hit : ∀ x ∈ U, ∀ z ∈ S x, ∀ y ∈ U, p.g.G.Adj y z ↔ y = x

theorem revNear {u v : p.V} (h : Near p.g.G u v) : Near p.g.G v u :=
  h.imp Eq.symm Adj.symm

theorem nextTrees [Finite W] (a : Grove T k p c.D c.C)
    (r : Saved c (k+2) U V) : Trees T (k+1) p U V := by
  let Y := fun x => {v | ∃ z ∈ r.S x, v ∈ a.F z}
  let F := fun x => insert x (Y x)
  have sub (x) (hx : x ∈ U) (z) (hz : z ∈ r.S x) := (r.sub x hx hz).1
  have miss (x) (hx : x ∈ U) (z) (hz : z ∈ r.S x)
      (y) (hy : y ∈ U) (ne : y ≠ x) (v) (hv : v ∈ a.F z) : ¬ Near p.g.G y v := by
    by_cases e : v = z
    · subst v
      rintro (rfl|h)
      · exact c.sd _ (sub _ hx _ hz) (c.sc _ (r.uc hy))
      · exact ne ((r.hit _ hx _ hz _ hy).mp h)
    exact a.quiet _ (sub _ hx _ hz) _ hv e _ (r.uc hy)
  refine ⟨⟨F,fun _ _ => .inl rfl,?_,?_,?_⟩⟩
  · rintro x hx v (rfl|⟨z,hz,hv⟩) ne y hy
    · exact (ne rfl).elim
    exact a.sep y (r.vd hy) z (sub _ hx _ hz) (fun e => (r.sub _ hx hz).2 (e ▸ hy))
      y (a.root y (r.vd hy)) v hv
  · rintro x hx y hy ne u (rfl|⟨z,hz,hu⟩) v (rfl|⟨w,hw,hv⟩)
    · exact fun h => h.elim ne fun e => p.split e
        ((c.sc _ (r.uc hx)).trans (c.sc _ (r.uc hy)).symm)
    · exact miss _ hy _ hw _ hx ne v hv
    · exact fun h => miss _ hx _ hz _ hy ne.symm u hu (revNear h)
    · have zw : z ≠ w := by
        intro e; subst w
        exact ne ((r.hit _ hy _ hw _ hx).mp ((r.hit _ hx _ hz _ hx).mpr rfl))
      exact a.sep _ (sub _ hx _ hz) _ (sub _ hy _ hw) zw _ hu _ hv
  · intro x hx i A plan bound
    have put : ∀ j B, Plan T j B → B.ncard < A.ncard →
        ∀ D : Set p.V, D.ncard ≤ k+1 → (∀ v ∈ D, v ∈ Y x) →
        ∃ f, CopyOn T p.g.G B f ∧ p.g.G.Adj x (f j) ∧
          (∀ i ∈ B, f i ∈ Y x ∧ Far p.g.G D (f i)) ∧
          ∀ i ∈ B, i ≠ j → ¬ Near p.g.G x (f i) := by
      intro j B t small D hd good
      let own := fun v => if hv : v ∈ D then (good v hv).choose else x
      have ho (v) (hv : v ∈ D) : own v ∈ r.S x ∧ v ∈ a.F (own v) := by
        simp only [own,dite_eq_left hv]
        exact (good v hv).choose_spec
      have big := r.many x hx
      have ex : ¬ r.S x ⊆ own '' D := fun h => by
        have := (Set.ncard_le_ncard h).trans Set.ncard_image_le
        omega
      obtain ⟨z,hz,hn⟩ := Set.not_subset.mp ex
      obtain ⟨f,hf,eq,mem⟩ := a.tree z (sub _ hx _ hz) j B t (by omega)
      refine ⟨f,hf,by rw [eq]; exact (r.hit _ hx _ hz _ hx).mpr rfl,?_,?_⟩
      · intro i hi
        refine ⟨⟨z,hz,mem i hi⟩,?_⟩
        intro v hv
        exact a.sep _ (sub _ hx _ (ho v hv).1) z (sub _ hx _ hz)
          (fun e => hn ⟨v,hv,e⟩) v (ho v hv).2 _ (mem i hi)
      · intro i hi ne
        exact a.quiet z (sub _ hx _ hz) _ (mem i hi)
          (fun e => ne (hf.inj hi (root_mem t) (e.trans eq.symm))) _ (r.uc hx)
    obtain ⟨f,hf,he,mem⟩ := assemble plan x (fun v => v ∈ Y x) ∅ (k+1)
      (by simpa using bound) put (by simp)
    refine ⟨f,hf,he,?_⟩
    intro j hj
    by_cases h : j = i
    · exact Or.inl (h ▸ he)
    exact Or.inr (mem j hj h).1

theorem singleton (y : p.V) (hy : y ∈ c.D) : c.ν {y} ≤ b := by
  obtain ⟨x,hx,e⟩ := c.cov hy
  refine (c.mono ?_).trans (c.shadow y hy)
  rintro _ (rfl : _ = y)
  exact ⟨hy,x,⟨hx,e.symm⟩,e⟩

theorem minimal (uc : U ⊆ c.C) (vd : V ⊆ c.D) (cov : V ⊆ nb p U) :
    ∃ X ⊆ U, V ⊆ nb p X ∧ ∃ a : Thin c (b+1), a.U = X ∧ a.V ⊆ V ∧
      ∀ x ∈ X, ∃ z ∈ a.V, ∀ y ∈ X, p.g.G.Adj y z ↔ y = x := by
  let _ := Fintype.ofFinite p.g.V
  let G := Finset.univ.filter fun A : Finset p.V => ↑A ⊆ U ∧ V ⊆ nb p ↑A
  have ng : G.Nonempty := ⟨U.toFinset,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa⟩⟩
  obtain ⟨A,hA,mn⟩ := G.exists_min_image Finset.card ng
  obtain ⟨au,va⟩ := (Finset.mem_filter.mp hA).2
  have ex (x : p.V) (hx : x ∈ A) : ∃ z ∈ V, ∀ y ∈ A, p.g.G.Adj y z ↔ y = x := by
    have hn : ¬ V ⊆ nb p ↑(A.erase x) := by
      intro h
      have le := mn (A.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ h => au (Finset.mem_of_mem_erase h),h⟩)
      rw [Finset.card_erase_of_mem hx] at le
      have := Finset.card_pos.mpr ⟨x,hx⟩
      omega
    obtain ⟨z,hz,nz⟩ := Set.not_subset.mp hn
    have one (y) (hy : y ∈ A) (e : p.g.G.Adj y z) : y = x :=
      by_contra fun ne => nz ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,e⟩
    obtain ⟨y,hy,e⟩ := va hz
    exact ⟨z,hz,fun u hu => ⟨one u hu,fun eq => (show y = u from
      (one y hy e).trans eq.symm) ▸ e⟩⟩
  let z := fun x => if h : x ∈ A then (ex x h).choose else x
  have hz (x) (hx : x ∈ A) : z x ∈ V ∧ ∀ y ∈ A, p.g.G.Adj y (z x) ↔ y = x := by
    simp only [z,dite_eq_left hx]
    exact (ex x hx).choose_spec
  let Z := z '' (A : Set p.V)
  have zv : Z ⊆ V := by rintro _ ⟨x,hx,rfl⟩; exact (hz x hx).1
  let own := fun y => if h : y ∈ Z then h.choose else y
  have owner (x) (hx : x ∈ A) : own (z x) = x := by
    have h : z x ∈ Z := ⟨x,hx,rfl⟩
    have h' := h.choose_spec
    simp only [own,dite_eq_left h]
    apply ((hz x hx).2 _ h'.1).mp
    have ee := ((hz _ h'.1).2 _ h'.1).mpr rfl
    rw [h'.2] at ee
    exact ee
  have bound (x : p.V) (B : Set p.V) (sub : B ⊆ Z)
      (unique : ∀ y ∈ B, own y = x) : c.ν B ≤ b+1 := by
    rcases B.eq_empty_or_nonempty with e|⟨y,hy⟩
    · rw [e,c.zero]; omega
    obtain ⟨i,hi,he⟩ := sub hy
    have e : B ⊆ {y} := by
      intro u hu
      obtain ⟨j,hj,hj'⟩ := sub hu
      have ij : i = j := by
        rw [← owner i hi,he,← owner j hj,hj',unique _ hy,unique _ hu]
      exact hj'.symm.trans ((congrArg z ij.symm).trans he)
    exact (c.mono e).trans ((singleton _ (vd (zv (sub hy)))).trans (by omega))
  refine ⟨A,au,va,⟨A,Z,au.trans uc,zv.trans vd,zv.trans va,p.V,fun x => {x},fun y => {own y},
    by simp,by simp,?_,?_,?_⟩,rfl,zv,fun x hx => ⟨z x,⟨x,hx,rfl⟩,(hz x hx).2⟩⟩
  · rintro x hx _ ⟨y,hy,rfl⟩ e
    simp [owner _ hy,((hz _ hy).2 x hx).mp e]
  · intro x
    refine bound x _ (fun _ h => h.1) ?_
    rintro _ ⟨⟨y,hy,rfl⟩,i,⟨hi,hm⟩,e⟩
    exact (owner _ hy).trans ((((hz y hy).2 i hi).mp e).symm.trans (Finset.mem_singleton.mp hm).symm)
  · exact fun x => bound x _ (fun _ h => h.1) (fun _ h => (Finset.mem_singleton.mp h.2).symm)

theorem save (bad : ∀ u : Thin c (b+1), c.ν u.V ≤ m) (k : ℕ) :
    ∃ U V, Nonempty (Saved c k U V) ∧ c.ν c.D ≤ c.ν V + k*m := by
  induction k with
  | zero =>
    exact ⟨_,_,⟨⟨Set.Subset.refl _,Set.Subset.refl _,c.cov,fun _ => ∅,
      by simp,by simp,by simp⟩⟩,by simp⟩
  | succ k ih =>
    obtain ⟨U,V,⟨r⟩,le⟩ := ih
    obtain ⟨X,xu,cov,a,_,av,pick⟩ := minimal r.uc r.vd r.cov
    let S := fun x => r.S x ∪ {z | z ∈ a.V ∧ ∀ y ∈ X, p.g.G.Adj y z ↔ y = x}
    refine ⟨X,V \ a.V,⟨⟨xu.trans r.uc,fun _ h => r.vd h.1,fun _ h => cov h.1,S,?_,?_,?_⟩⟩,?_⟩
    · intro x hx
      obtain ⟨z,hz,hp⟩ := pick x hx
      have h : z ∉ r.S x := fun h => (r.sub _ (xu hx) h).2 (av hz)
      refine (Nat.succ_le_succ (r.many _ (xu hx))).trans ?_
      rw [Nat.succ_eq_add_one,← Set.ncard_insert_of_notMem h]
      exact Set.ncard_le_ncard (Set.insert_subset (.inr ⟨hz,hp⟩) Set.subset_union_left)
    · rintro x hx z (h|h)
      · exact ⟨(r.sub _ (xu hx) h).1,fun e => (r.sub _ (xu hx) h).2 e.1⟩
      · exact ⟨a.vd h.1,fun e => e.2 h.1⟩
    · rintro x hx z (h|h) y hy
      · exact r.hit x (xu hx) z h y (xu hy)
      exact h.2 _ hy
    · have u : V ⊆ (V \ a.V) ∪ a.V := fun _ h =>
        or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
      have := (c.mono u).trans (c.sub _ _)
      have := bad a
      rw [Nat.succ_mul]
      omega

def ordinary (p : BipHost) : Stage p := ⟨∅,Set.empty_subset _,Unit,fun _ => ∅⟩

def ordinaryPair (r : Saved c k U V) : Pair p.g.G where
  C := U
  D := V
  mu A B := c.ν (B ∩ nb p A)
  empty := by intro; simp [nb,c.zero]
  empty' := by intro; simp [c.zero]
  mono := by
    intro A A' B B' hA hB
    apply c.mono
    rintro y ⟨hy,x,hx,e⟩
    exact ⟨hB hy,x,hA hx,e⟩
  sub := by
    intro A B C
    rw [Set.union_inter_distrib_right]
    exact c.sub _ _
  sub' := by
    intro A B C
    rw [show nb p (A ∪ B) = nb p A ∪ nb p B by ext; simp [nb,or_and_right,exists_or],
      Set.inter_union_distrib_left]
    exact c.sub _ _
  sep := Set.disjoint_left.mpr fun x hx hy => c.sd x (r.vd hy) (c.sc x (r.uc hx))
  indep := p.g.G.isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e ((c.sc x (r.uc hx)).trans (c.sc y (r.uc hy)).symm)

theorem hood (x) (hx : x ∈ c.C) : c.ν (c.D ∩ p.g.G.neighborSet x) ≤ b := by
  rcases (c.D ∩ p.g.G.neighborSet x).eq_empty_or_nonempty with h|⟨y,hy,e⟩
  · rw [h,c.zero]; omega
  refine (c.mono ?_).trans (c.shadow y hy)
  exact fun _ h => ⟨h.1,x,⟨hx,e.symm⟩,h.2⟩

def ordinaryInput (r : Saved c k U V) :
    MarkInput (ordinary p) (!d) (ordinaryPair r) b where
  Cside x hx := by rw [c.sc x (r.uc hx)]; simp
  Dside y hy := boolMatch (c.sd y (r.vd hy)).symm (by simp)
  Cbound y hy := by
    refine (c.mono ?_).trans (c.shadow y (r.vd hy))
    rintro z ⟨hz,x,⟨hx,e⟩,e'⟩
    exact ⟨r.vd hz,x,⟨r.uc hx,e⟩,e'⟩
  Dbound x hx := by
    refine (c.mono ?_).trans (hood x (r.uc hx))
    exact fun _ h => ⟨r.vd h.1.1,h.1.2⟩
  Cpoint x hx := by
    refine (c.mono ?_).trans (hood x (r.uc hx))
    rintro y ⟨hy,z,(rfl : z = x),e⟩
    exact ⟨r.vd hy,e⟩
  Dpoint y hy := (c.mono Set.inter_subset_left).trans (singleton _ (r.vd hy))
  A := Empty
  D _ := ∅
  L _ := ∅
  widthD := by simp
  widthL := by simp
  traceD a := nomatch a
  traceL a := nomatch a
  hit _ _ _ _ _ bad := (bad (Finset.disjoint_left.mpr fun _ h => (Finset.notMem_empty _ h).elim)).elim

theorem getThin {r : Saved c k U V} (h : MarkOutput (ordinary p) (ordinaryPair r) t)
    (large : m+t < (ordinaryPair r).mu h.W h.U) :
    ∃ a : Thin c (t+t*t), m < c.ν a.V := by
  obtain ⟨z⟩ := trimMarked h
  let Y := h.U ∩ nb p z.M
  have big : m < c.ν Y := by
    have inc : h.U ∩ nb p h.W ⊆ Y ∪ ((h.U \ (ordinary p).reach z.M) ∩ nb p (h.W \ z.M)) := by
      rintro y ⟨hy,x,hx,e⟩
      by_cases hn : y ∈ nb p z.M
      · exact Or.inl ⟨hy,hn⟩
      refine Or.inr ⟨⟨hy,?_⟩,x,⟨hx,fun h => hn ⟨x,h,e⟩⟩,e⟩
      rintro ⟨w,hw,e,_⟩; exact hn ⟨w,hw,e⟩
    have le : (ordinaryPair r).mu h.W h.U ≤ c.ν Y + t :=
      (c.mono inc).trans ((c.sub _ _).trans (Nat.add_le_add le_rfl z.residual))
    omega
  let I := fun y => (z.B y).biUnion h.K
  have tr (a) : c.ν (Y ∩ nb p {x | x ∈ z.M ∧ a ∈ h.K x}) ≤ t+t*t := by
    refine (c.mono ?_).trans ((h.trK a).trans (by omega))
    rintro y ⟨hy,x,⟨hx,ha⟩,e⟩
    exact ⟨hy.1,x,⟨z.mw hx,ha⟩,e⟩
  refine ⟨⟨z.M,Y,z.mw.trans (h.wc.trans r.uc),fun _ hy => r.vd (h.ud hy.1),
    fun _ h => h.2,h.A,h.K,I,fun x => (h.wK x).trans (by omega),?_,?_,tr,?_⟩,big⟩
  · intro y
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun x _ => h.wK x)).trans
    exact (Nat.mul_le_mul_right _ (z.count y)).trans (Nat.le_add_left _ _)
  · intro x hx y hy e
    obtain ⟨w,hw,hn⟩ := z.maximal x hx y hy.1 e (Finset.disjoint_left.mpr fun _ bad => (Finset.notMem_empty _ bad).elim)
    exact fun bad => hn (bad.mono_right (Finset.subset_biUnion_of_mem _ hw))
  · intro a
    refine (c.mono ?_).trans (tr a)
    rintro y ⟨hy,ha⟩
    obtain ⟨x,hx,hc⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hm,e,_⟩ := z.valid _ hy.1 _ hx
    exact ⟨hy,x,⟨hm,hc⟩,e⟩

theorem fairNext (goal : Goal T (!d) (Trees T (k+1))) [Finite W] :
    Fair T d (Trees T k) := by
  intro b g c free trees big
  by_contra! bad
  obtain ⟨m,hm⟩ := bad (b+1)
  let i := fun n => n+(k+2)*m
  have pick (n : ℕ) : ∃ U V, ∃ r : Saved (c (i n)) (k+2) U V, n < (ordinaryPair r).total := by
    obtain ⟨U,V,⟨r⟩,le⟩ := save (hm (i n)) (k+2)
    refine ⟨U,V,r,?_⟩
    have h := big (i n)
    change n + (k+2)*m < _ at h
    change n < (c (i n)).ν (V ∩ nb _ U)
    rw [Set.inter_eq_left.mpr r.cov]
    omega
  choose U V r large using pick
  obtain ⟨t,ht⟩ := goal b (fun n => g (i n)) (fun n => ordinary (g (i n)))
    (fun n => ordinaryPair (r n)) (fun n => free _)
    (fun n => nextTrees (Classical.choice (trees (i n))) (r n))
    (fun n => ordinaryInput (r n)) large
  obtain ⟨m',hm'⟩ := bad (t+t*t)
  obtain ⟨n,h,le⟩ := ht (m'+t)
  obtain ⟨a,gt⟩ := getThin h le
  exact gt.not_ge (hm' (i n) a)

theorem inductionMark [Finite W] (ht : T.IsTree) (n k : ℕ)
    (room : (Set.univ : Set W).ncard ≤ k+n) (d : Bool) : Goal T d (Trees T k) := by
  induction n generalizing k d with
  | succ n ih =>
    exact claim20 ht (treesHer T k) (fairNext (ih (k+1) (by omega) (!d)))
  | zero =>
    intro s g j q free trees _ big
    obtain ⟨a⟩ := trees 0
    have ne : (q 0).C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e
      have h := big 0
      rw [Pair.total,e,(q 0).empty] at h
      omega)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y⟩ := ht.connected.nonempty
    obtain ⟨f,hf,_⟩ := a.tree x hx y _ (plan_all ht y) room
    exact (free 0 ⟨⟨⟨f,fun _ _ eq => hf.inj trivial trivial eq⟩,
      fun {_ _} => hf.adj _ trivial _ trivial⟩⟩).elim

theorem bipartiteMarking [Finite W] (ht : T.IsTree) (a : ℕ) :
    BipartiteMarking (BipFamily T a) := by
  intro d s g j q hg l big
  apply inductionMark ht (Set.univ : Set W).ncard 0 (by omega) d
    s g j q (fun i => (hg i).1) _ l big
  intro i
  refine ⟨⟨fun x => {x},fun _ _ => rfl,fun _ _ _ h ne => (ne h).elim,?_,?_⟩⟩
  · rintro x hx y hy ne _ (rfl : _ = x) _ (rfl : _ = y)
    exact fun h => h.elim ne fun e => (g i).split e (boolMatch ((l i).Cside _ hx).symm ((l i).Cside _ hy).symm)
  · intro x hx y S t h
    have := Set.ncard_lt_ncard (show ∅ ⊂ S from ⟨Set.empty_subset _,fun e => e (root_mem t)⟩)
    omega

theorem theorem9 [Finite W] (ht : T.IsTree) (a : ℕ) : BipartiteLists T a :=
  theorem9_of_bipartite_marking ht (bipartiteMarking ht a)

end
end GS.Mark

/-! ### Upstream module `GSProof/Appendix.lean` -/

namespace GS
variable {W : Type} [Finite W] {T : SimpleGraph W}

/-- Ordinary case of Appendix A, including the finite realizations of every word test. -/
theorem ordinary18 (ht : T.IsTree) (k : ℕ) : Ordinary18 T k := by
  classical
  let := Fintype.ofFinite W
  have sub := universal ht (Fintype.equivFin W).toEmbedding
  apply ordinaryRealized
  intro g free clique play
  obtain ⟨t,s⟩ := Batch.ordPlay g play (Batch.partition (Batch.o18Reject sub g free clique))
  obtain ⟨a,ha⟩ := Batch.ordLimit g free clique t s
  exact ⟨_,_,a,sub,ha⟩

/-- Ordered case of Appendix A, with the original arrows retained throughout. -/
theorem ordered18 (ht : T.IsTree) (k : ℕ) : Arrow18 T k := by
  classical
  let := Fintype.ofFinite W
  have sub := universal ht (Fintype.equivFin W).toEmbedding
  apply arrowRealized
  intro e f X _ play
  obtain ⟨t,s⟩ := Batch.arrPlay e f X play (Batch.partition (Batch.a18Reject sub e f))
  obtain ⟨a,ha⟩ := Batch.arrLimit e f t s
  exact ⟨_,_,a,sub,ha⟩

theorem theorem17 (ht : T.IsTree) : Ordered17 T :=
  ordered17 (fun k _ => ordered18 ht k) (fun k _ => profiles ht k)

theorem listBound (ht : T.IsTree) : ListBound T := lemma3 ht (theorem17 ht)

theorem lemma6 (ht : T.IsTree) (k a : ℕ) (s : Shadow.System T a)
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) : Shadow.Conclusion s :=
  Shadow.lemma6 ht s k clique Sampling.epsilonNet

theorem theorem9 (ht : T.IsTree) (a : ℕ) : BipartiteLists T a :=
  Mark.theorem9 ht a

theorem vertexSuccessor {k F β h} (ht : T.IsTree) (a : Normal T k F β)
    (c : Cover F h) : Vertex F (h+1) :=
  Layer.vertexStep a (Layer.fromClaim7 a (lemma6 ht k) (Layer.claim7 a (listBound ht))) c
end GS

/-! ### Upstream module `GSProof/Cover.lean` -/

/-! Sections 5 and 6. The final choices can be made deterministically.
Assign rounds consecutively, one group per parent, then choose the
parents from the last group to the first. Every test involving another
parent only uses a choice which has already been fixed. -/
namespace GS
open _root_.SimpleGraph

theorem reversePools {B A : Type} [Nonempty B] {m : ℕ} (P : Fin m → Finset B)
    (J : B → Finset A)
    (H : Fin m → (Fin m → B) → Finset A)
    (dis : ∀ i, ∀ b ∈ P i, ∀ c ∈ P i, b ≠ c → Disjoint (J b) (J c))
    (room : ∀ i f, (∀ j, i < j → f j ∈ P j) → (H i f).card < (P i).card)
    (later : ∀ i f f', (∀ j, i < j → f j = f' j) → H i f = H i f') :
    ∃ f, ∀ i, f i ∈ P i ∧ Disjoint (J (f i)) (H i f) := by
  classical
  let b := Classical.choice (inferInstance : Nonempty B)
  have aux (k : ℕ) : ∃ f : Fin m → B,
      ∀ i, m ≤ i.val + k → f i ∈ P i ∧ Disjoint (J (f i)) (H i f) := by
    induction k with
    | zero => exact ⟨fun _ => b,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨f,hf⟩ := ih
      by_cases hm : m ≤ k
      · exact ⟨f,fun i _ => hf i (by omega)⟩
      let i : Fin m := ⟨m-(k+1), by omega⟩
      have hi : i.val + k + 1 = m := by simp only [i]; omega
      have avail := room i f fun j hj => (hf j (by change i.val < j.val at hj; omega)).1
      obtain ⟨x,hx,dx⟩ : ∃ x ∈ P i, Disjoint (J x) (H i f) := by
        by_contra! bad
        exact avail.not_ge (countHits J _ _ (dis i) bad)
      let f' := Function.update f i x
      have same (j : Fin m) (hj : i ≤ j) : H j f' = H j f :=
        later j f' f fun z hz => Function.update_of_ne (ne_of_gt (lt_of_le_of_lt hj hz)) _ _
      refine ⟨f',fun j hj => ?_⟩
      have ij : i ≤ j := by change i.val ≤ j.val; omega
      rw [same j ij]
      rcases eq_or_lt_of_le ij with rfl | lt
      · simpa only [f', Function.update_self] using And.intro hx dx
      · rw [show f' j = f j from Function.update_of_ne (ne_of_gt lt) _ _]
        exact hf j (by change i.val < j.val at lt; omega)
  obtain ⟨f,hf⟩ := aux m
  exact ⟨f,fun i => hf i (by omega)⟩

/-- A subadditive proxy for the original measure in the first case of §6. -/
structure Proxy {g : Graph} {r : ℕ} (p : Blocks g r) where
  ν : Set p.B → ℕ
  mono : Monotone ν
  add : ∀ S T, ν (S ∪ T) ≤ ν S + ν T
  dom : ∀ S, ν S ≤ p.ρ S

variable {g : Graph} {r : ℕ} {p : Blocks g r} {n m K : ℕ}

/-- Simultaneous private support estimate. The row map may initially
have repeated values. The estimate forces distinctness at each leaf. -/
theorem privateMass (q : Proxy p) (Y : Fin n → g.V) (i : Fin n)
    (D : Set p.B) (c : ℕ) (sub : D ⊆ p.support (Y i))
    (large : K + n*c < q.ν D)
    (overlap : ∀ j, i ≠ j → q.ν (D ∩ p.support (Y j)) ≤ c) :
    K < p.ρ (p.kept (Set.range Y) (Y i)) ∧ ∀ j, i ≠ j → Y i ≠ Y j := by
  classical
  have distinct (j) (ne : i ≠ j) : Y i ≠ Y j := by
    intro eq
    have bound := overlap j ne
    rw [← eq,Set.inter_eq_self_of_subset_left sub] at bound
    have : c ≤ n*c := Nat.le_mul_of_pos_left c (by omega)
    omega
  refine ⟨?_,distinct⟩
  let bad (J : Finset (Fin n)) := {b | b ∈ D ∧ ∃ j ∈ J, b ∈ p.support (Y j)}
  have loss (J : Finset (Fin n)) (hi : i ∉ J) : q.ν (bad J) ≤ J.card*c := by
    induction J using Finset.induction_on with
    | empty =>
      have he : bad ∅ = ∅ := by ext; simp [bad]
      rw [he]
      exact (q.dom _).trans ((p.card _).trans (by simp))
    | @insert j J hj ih =>
      have ne : i ≠ j := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
      have sub' : bad (insert j J) ⊆ bad J ∪ (D ∩ p.support (Y j)) := by
        rintro b ⟨hb,l,hl,hy⟩
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact Or.inr ⟨hb,hy⟩
        · exact Or.inl ⟨hb,l,hl,hy⟩
      rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
      exact (q.mono sub').trans ((q.add _ _).trans (Nat.add_le_add
        (ih fun h => hi (Finset.mem_insert_of_mem h)) (overlap _ ne)))
  let J := Finset.univ.erase i
  have low : q.ν (bad J) ≤ n*c :=
    (loss J (Finset.notMem_erase _ _)).trans
      (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ J))
  have inc : D ⊆ p.kept (Set.range Y) (Y i) ∪ bad J := by
    intro b hb
    refine or_iff_not_imp_right.mpr fun hn => ⟨sub hb,?_⟩
    rintro _ ⟨j,rfl⟩ ne hy
    exact hn ⟨hb,j,Finset.mem_erase.mpr ⟨fun e => ne (congrArg Y e),Finset.mem_univ _⟩,hy⟩
  exact lt_of_not_ge fun h => large.not_ge ((q.mono inc).trans
    ((q.add _ _).trans (Nat.add_le_add ((q.dom _).trans h) low)))

/-- Record data for a leaf of the second kind. The fixed forbidden symbols
are the union of the H-lists of that row in all prior rounds. The earlier
chosen rows have their own K-lists. These can be united at the end. -/
structure SecondRecord (p : Blocks g r) (Y : Fin n → g.V) (i : Fin n) (K : ℕ) where
  A : Type
  J : p.B → Finset A
  hits : Fin n → Finset A
  avoid : Finset A
  active : Set p.B
  reserve : Set p.B
  penalty : ℕ
  u : ℕ
  l : ℕ
  rounds : ℕ
  earlier : i.val ≤ rounds
  avoidBound : avoid.card ≤ rounds*u
  hitsBound : ∀ j, j < i → (hits j).card ≤ l
  support : active ⊆ p.support (Y i)
  inReserve : ∀ b ∈ active, Disjoint (J b) avoid → b ∈ reserve
  record : ∀ j, j < i → ∀ b ∈ active, b ∈ p.support (Y j) → ¬ Disjoint (J b) (hits j)
  deletion : ∀ j, i < j → p.ρ (reserve ∩ p.support (Y j)) ≤ penalty
  many : ∀ D : Finset A, D.card ≤ rounds*(u+l) →
    K + n*penalty < p.ρ {b | b ∈ active ∧ Disjoint (J b) D}

theorem secondPrivate {Y : Fin n → g.V} {i : Fin n}
    (a : SecondRecord p Y i K) :
    K < p.ρ (p.kept (Set.range Y) (Y i)) ∧ ∀ j, i ≠ j → Y i ≠ Y j := by
  classical
  let E := Finset.univ.filter (fun j => j < i)
  have count : E.card ≤ a.rounds := by
    apply le_trans _ a.earlier
    rw [← Finset.card_range i.val]
    apply Finset.card_le_card_of_injOn Fin.val
    · exact fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ e => Fin.ext e
  let D := a.avoid ∪ E.biUnion a.hits
  have bound : D.card ≤ a.rounds*(a.u+a.l) := by
    rw [Nat.mul_add]
    apply (Finset.card_union_le _ _).trans
    refine Nat.add_le_add a.avoidBound (Finset.card_biUnion_le.trans ?_)
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j hj =>
      a.hitsBound j (Finset.mem_filter.mp hj).2)).trans
    exact Nat.mul_le_mul_right _ count
  let S := {b | b ∈ a.active ∧ Disjoint (a.J b) D}
  let q : Proxy p := ⟨p.ρ,p.mono,p.subadd,fun _ => le_rfl⟩
  refine privateMass q Y i S a.penalty (fun _ h => a.support h.1) (a.many D bound) ?_
  intro j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · apply le_trans _ (a.deletion j lt)
    exact p.mono (fun b h => ⟨a.inReserve b h.1.1
      (h.1.2.mono_right Finset.subset_union_left),h.2⟩)
  · have empty : S ∩ p.support (Y j) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro b ⟨⟨hb,hd⟩,hy⟩
      apply a.record j gt b hb hy
      exact hd.mono_right ((Finset.subset_biUnion_of_mem a.hits
        (show j ∈ E from Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩)).trans
          Finset.subset_union_right)
    rw [empty]
    exact (p.card ∅).trans (by simp)

/-- Parents are numbered in increasing order. Consecutive groups of rounds
are assigned to them. The indices of the top rows come after all designated
rows and the map at those indices is independent of the parent choices.
At height one, there is a single parent and every row is designated. -/
structure RoundData (p : Blocks g r) (n m K : ℕ) where
  block : p.B
  position : Fin r
  leaf : Fin n → Prop
  owner : Fin n → Fin m
  ordered : ∀ i j, i < j → leaf j → leaf i ∧ owner i ≤ owner j
  top : Finset p.B
  pool : Fin m → Finset p.B
  value : Fin n → p.B → g.V
  fixed : ∀ i, ¬ leaf i → ∀ b b', value i b = value i b'
  rows : ∀ i b, b ∈ pool (owner i) → value i b ∈ p.X
  touch : ∀ i, leaf i → ∀ b ∈ pool (owner i), g.G.Adj (value i b) (p.pos (b,position))
  A : Type
  J : p.B → Finset A
  tag : Fin n → p.B → Finset A
  exceptions : Fin n → g.V → Finset A
  nonempty : ∀ b, (J b).Nonempty
  spread : ∀ a, ∀ b ∈ pool a, ∀ c ∈ pool a, b ≠ c → Disjoint (J b) (J c)
  tagSub : ∀ i, leaf i → ∀ b ∈ pool (owner i), tag i b ⊆ J b
  record : ∀ i, leaf i → ∀ b ∈ pool (owner i), ∀ c, (c ∈ top ∨ ∃ a, c ∈ pool a) →
    c ∈ p.support (value i b) → ¬ Disjoint (tag i b) (J c)
  v : ℕ
  u : ℕ
  width : ∀ b, (J b).card ≤ v
  narrow : ∀ i y, (exceptions i y).card ≤ u
  room : ∀ a, top.card*v + m*v + n*n*u < (pool a).card

namespace RoundData
variable (a : RoundData p n m K)

def chosen (f : Fin m → p.B) (i : Fin n) := a.value i (f (a.owner i))

/-- The designation is allowed to depend on the choice for its own
parent. In the second case the pre-round records must work for every
legal choice of later and earlier designations. -/
def Kinds : Prop :=
  (∃ (q : Proxy p) (c : ℕ),
    (∀ i, a.leaf i → ∀ b ∈ a.pool (a.owner i),
      K + n*c < q.ν (p.support (a.value i b))) ∧
    (∀ i j, i < j → a.leaf i → ∀ b ∈ a.pool (a.owner i), ∀ b' ∈ a.pool (a.owner j),
      Disjoint (a.tag i b) (a.exceptions i (a.value j b')) →
      q.ν (p.support (a.value i b) ∩ p.support (a.value j b')) ≤ c) ∧
    (∀ i j, i < j → a.leaf i → a.leaf j → a.owner i = a.owner j →
      ∀ b ∈ a.pool (a.owner i), Disjoint (a.tag i b) (a.exceptions i (a.value j b)))) ∨
  (∀ f, (∀ b, f b ∈ a.pool b) → ∀ i, a.leaf i →
      Nonempty (SecondRecord p (a.chosen f) i K))

structure Good (f : Fin m → p.B) : Prop where
  member : ∀ b, f b ∈ a.pool b
  separate : ∀ b c, b ≠ c → Disjoint (a.J (f b)) (a.J (f c))
  top : ∀ b c, c ∈ a.top → Disjoint (a.J (f b)) (a.J c)
  test : ∀ i j, i < j → a.leaf i → (a.leaf j → a.owner i ≠ a.owner j) →
    Disjoint (a.tag i (f (a.owner i))) (a.exceptions i (a.chosen f j))

open scoped Classical in
noncomputable def blocked (b : Fin m) (f : Fin m → p.B) : Finset a.A :=
  a.top.biUnion a.J ∪
    (Finset.univ.filter fun c => b < c).biUnion (fun c => a.J (f c)) ∪
    (Finset.univ.filter fun ij : Fin n × Fin n =>
      ¬ a.leaf ij.2 ∨ b < a.owner ij.2).biUnion
        (fun ij => a.exceptions ij.1 (a.chosen f ij.2))

theorem sizeUnion {A I : Type} (D : Finset I) (L : I → Finset A) [DecidableEq A]
    (b : ℕ) (width : ∀ x, (L x).card ≤ b) :
    (D.biUnion L).card ≤ D.card*b :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => width i)).trans
    (by simp))

theorem blockedSmall (b : Fin m) (f : Fin m → p.B) :
    (a.blocked b f).card < (a.pool b).card := by
  classical
  unfold blocked
  apply lt_of_le_of_lt _ (a.room b)
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (sizeUnion _ _ _ a.width) ?_)) ?_
  · apply (sizeUnion _ _ a.v (fun c => a.width (f c))).trans
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
  · apply (sizeUnion _ _ a.u (fun ij => a.narrow _ _)).trans
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))

theorem suffix (b : Fin m) (f f' : Fin m → p.B) (h : ∀ j, b < j → f j = f' j) :
    a.blocked b f = a.blocked b f' := by
  classical
  unfold blocked
  congr 1
  · congr 1
    apply Finset.biUnion_congr rfl
    intro c hc
    rw [h c (Finset.mem_filter.mp hc).2]
  · apply Finset.biUnion_congr rfl
    intro ij hij
    unfold chosen
    rcases (Finset.mem_filter.mp hij).2 with hn | lt
    · rw [a.fixed ij.2 hn (f (a.owner ij.2)) (f' (a.owner ij.2))]
    · rw [h _ lt]

theorem select : ∃ f, a.Good f := by
  classical
  let : Nonempty p.B := ⟨a.block⟩
  obtain ⟨f,h⟩ := reversePools a.pool a.J a.blocked a.spread
    (fun b f _ => a.blockedSmall b f) a.suffix
  have dis (b c : Fin m) (lt : b < c) : Disjoint (a.J (f b)) (a.J (f c)) := by
    apply (h b).2.mono_right
    unfold blocked
    exact (Finset.subset_biUnion_of_mem (fun c => a.J (f c))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ c,lt⟩)).trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
  refine ⟨f,fun b => (h b).1,?_,?_,?_⟩
  · intro b c ne
    exact (lt_or_gt_of_ne ne).elim (dis b c) (fun lt => (dis c b lt).symm)
  · intro b c hc
    apply (h b).2.mono_right
    unfold blocked
    exact (Finset.subset_biUnion_of_mem a.J hc).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  · intro i j lt hi ne
    have keep : ¬ a.leaf j ∨ a.owner i < a.owner j :=
      or_iff_not_imp_left.mpr fun nn => lt_of_le_of_ne (a.ordered i j lt (not_not.mp nn)).2
        (ne (not_not.mp nn))
    apply Disjoint.mono (a.tagSub i hi _ (h _).1) _ (h (a.owner i)).2
    unfold blocked
    apply Finset.Subset.trans _ Finset.subset_union_right
    exact Finset.subset_biUnion_of_mem (fun ij => a.exceptions ij.1 (a.chosen f ij.2))
      (show (i,j) ∈ (Finset.univ.filter fun ij : Fin n × Fin n =>
        ¬ a.leaf ij.2 ∨ a.owner i < a.owner ij.2) from
       Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j),keep⟩)

theorem protects (kind : a.Kinds) {f} (good : a.Good f) (i) (hi : a.leaf i) :
    K < p.ρ (p.kept (Set.range (a.chosen f)) (a.chosen f i)) ∧
      ∀ j, i ≠ j → a.chosen f i ≠ a.chosen f j := by
  rcases kind with ⟨q,c,large,small,siblings⟩ | second
  · have bound (j l : Fin n) (lt : j < l) (hj : a.leaf j) :
        q.ν (p.support (a.chosen f j) ∩ p.support (a.chosen f l)) ≤ c := by
      apply small j l lt hj _ (good.member _) _ (good.member _)
      by_cases sib : a.leaf l ∧ a.owner j = a.owner l
      · rw [← sib.2]
        exact siblings j l lt hj sib.1 sib.2 _ (good.member _)
      · exact good.test j l lt hj fun hl same => sib ⟨hl,same⟩
    apply privateMass q _ _ _ c (Set.Subset.refl _) (large i hi _ (good.member _))
    intro j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact bound i j lt hi
    · rw [Set.inter_comm]
      exact bound j i gt (a.ordered j i gt hi).1
  · obtain ⟨b⟩ := second f good.member i hi
    exact secondPrivate b

theorem exclusive {f} (good : a.Good f) (i) (hi : a.leaf i) (b) :
    g.G.Adj (a.chosen f i) (p.pos (f b,a.position)) ↔ a.owner i = b := by
  constructor
  · intro h
    by_contra ne
    exact a.record i hi _ (good.member _) _ (Or.inr ⟨b,good.member b⟩)
      ⟨a.position,h⟩ ((good.separate _ _ ne).mono_left (a.tagSub i hi _ (good.member _)))
  · rintro rfl
    exact a.touch i hi _ (good.member _)

theorem missesTop {f} (good : a.Good f) (i) (hi : a.leaf i) (b) (hb : b ∈ a.top) :
    b ∉ p.support (a.chosen f i) := fun h =>
  a.record i hi _ (good.member _) b (Or.inl hb) h
    ((good.top _ b hb).mono_left (a.tagSub i hi _ (good.member _)))

theorem injective {f} (good : a.Good f) : Function.Injective f := by
  intro i j eq
  by_contra ne
  obtain ⟨x,hx⟩ := a.nonempty (f i)
  exact Finset.disjoint_left.mp (good.separate i j ne) hx (by rw [← eq]; exact hx)

theorem outsideTop {f} (good : a.Good f) (b) : f b ∉ a.top := by
  intro hb
  obtain ⟨x,hx⟩ := a.nonempty (f b)
  exact Finset.disjoint_left.mp (good.top _ _ hb) hx hx

/-- A template for the old tree together with the designated rows and
the new parent positions. Row numbers may include unused candidates. -/
abbrev Slot := Fin n ⊕ (↥a.top ⊕ Fin m)

def edgeBlock (i : Fin n) : (↥a.top ⊕ Fin m) → Prop
  | .inl b => ¬ a.leaf i ∧ g.G.Adj (a.value i a.block) (p.pos (b.val,a.position))
  | .inr b => (a.leaf i ∧ a.owner i = b) ∨ (¬ a.leaf i ∧
      ∀ z ∈ a.pool b, g.G.Adj (a.value i a.block) (p.pos (z,a.position)))

def edge : a.Slot → a.Slot → Prop
  | .inl i, .inl j => ¬ a.leaf i ∧ ¬ a.leaf j ∧ g.G.Adj (a.value i a.block) (a.value j a.block)
  | .inl i, .inr b => a.edgeBlock i b
  | .inr b, .inl i => a.edgeBlock i b
  | .inr _, .inr _ => False

def placed (f : Fin m → p.B) : (↥a.top ⊕ Fin m) → p.B
  | .inl b => b.val
  | .inr b => f b

def realize (f : Fin m → p.B) : a.Slot → g.V
  | .inl i => a.chosen f i
  | .inr b => p.pos (a.placed f b,a.position)

/-- In the h ≥ 2 case these are the top-tree and record conditions.
For h = 1 only the selected independent subset is used. -/
structure Template (d h : ℕ) where
  code : Addr d h ↪ a.Slot
  shape : ∀ x y, a.edge (code x) (code y) ↔ (Full d h).Adj x y
  leaves : ∀ x : Addr d h, x.val.length = h → ∃ i, a.leaf i ∧ code x = .inl i
  oldDistinct : ∀ i j, ¬ a.leaf i → ¬ a.leaf j → a.value i a.block = a.value j a.block → i = j
  oldContacts : ∀ i, ¬ a.leaf i → ∀ b z, z ∈ a.pool b →
    g.G.Adj (a.value i a.block) (p.pos (z,a.position)) →
    ∀ z' ∈ a.pool b, g.G.Adj (a.value i a.block) (p.pos (z',a.position))

theorem realizeInj {d h} (t : a.Template d h) (kind : a.Kinds) {f} (good : a.Good f) :
    Function.Injective (a.realize f) := by
  have pinj : Function.Injective (a.placed f) := by
    rintro (b|b) (c|c) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (a.outsideTop good c ((show b.val = f c from e) ▸ b.property)).elim
    · exact (a.outsideTop good b ((show f b = c.val from e).symm ▸ c.property)).elim
    · exact congrArg Sum.inr (a.injective good e)
  have row (i) : a.chosen f i ∈ p.X := a.rows i _ (good.member _)
  rintro (i|b) (j|c) e
  · apply congrArg Sum.inl
    change a.chosen f i = a.chosen f j at e
    by_cases hi : a.leaf i
    · exact by_contra fun ne => (a.protects kind good i hi).2 j ne e
    by_cases hj : a.leaf j
    · exact by_contra fun ne => (a.protects kind good j hj).2 i (Ne.symm ne) e.symm
    apply t.oldDistinct i j hi hj
    exact (a.fixed i hi _ _).trans (e.trans (a.fixed j hj _ _))
  · have hr : a.realize f (.inr c) ∈ p.X := by rw [← e]; exact row i
    exact (p.outside _ hr).elim
  · have hr : a.realize f (.inr b) ∈ p.X := by rw [e]; exact row j
    exact (p.outside _ hr).elim
  · exact congrArg Sum.inr (pinj (congrArg Prod.fst (p.pos.injective e)))

theorem contacts {d h} (t : a.Template d h) {f} (good : a.Good f) (i b) :
    g.G.Adj (a.chosen f i) (p.pos (a.placed f b,a.position)) ↔ a.edgeBlock i b := by
  cases b with
  | inl b =>
    by_cases hi : a.leaf i
    · exact iff_of_false (fun e => a.missesTop good i hi b b.property ⟨a.position,e⟩)
        (fun h => h.1 hi)
    · simp only [edgeBlock,placed,chosen,hi,not_false_eq_true,true_and,
        a.fixed i hi (f (a.owner i)) a.block]
  | inr b =>
    by_cases hi : a.leaf i
    · simpa only [edgeBlock,placed,hi,true_and,not_true_eq_false,false_and,or_false]
        using a.exclusive good i hi b
    · simp only [edgeBlock,placed,chosen,hi,not_false_eq_true,true_and,false_and,false_or,
        a.fixed i hi (f (a.owner i)) a.block]
      exact ⟨t.oldContacts i hi _ _ (good.member _),fun hp => hp _ (good.member _)⟩

theorem build {d h} (t : a.Template d h) (kind : a.Kinds) {f} (good : a.Good f)
    (deletion : ∀ i j, Sum.inl i ∈ Set.range t.code → Sum.inl j ∈ Set.range t.code →
      a.leaf i → ¬ g.G.Adj (a.chosen f i) (a.chosen f j)) : p.Result d h K := by
  let z := a.realize f ∘ t.code
  have edgeOk (x y : a.Slot) (hx : x ∈ Set.range t.code) (hy : y ∈ Set.range t.code) :
      g.G.Adj (a.realize f x) (a.realize f y) ↔ a.edge x y := by
    cases x <;> cases y
    case inl.inl i j =>
      by_cases hi : a.leaf i
      · exact iff_of_false (deletion i j hx hy hi) (fun he => he.1 hi)
      by_cases hj : a.leaf j
      · exact iff_of_false (fun he => deletion j i hy hx hj he.symm) (fun he => he.2.1 hj)
      simp only [edge,realize,chosen,hi,hj,not_false_eq_true,true_and,
        a.fixed i hi (f (a.owner i)) a.block,a.fixed j hj (f (a.owner j)) a.block]
    case inl.inr i b => exact a.contacts t good i b
    case inr.inl b i => exact ⟨fun e => (a.contacts t good i b).mp e.symm,fun e => ((a.contacts t good i b).mpr e).symm⟩
    case inr.inr b c => exact iff_of_false (p.independent _ _ _) id
  let e : Full d h ↪g g.G := ⟨⟨z,(a.realizeInj t kind good).comp t.code.injective⟩,
    fun {x y} => (edgeOk _ _ ⟨x,rfl⟩ ⟨y,rfl⟩).trans (t.shape x y)⟩
  have inc : Set.range e ∩ p.X ⊆ Set.range (a.chosen f) := by
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    change a.realize f (t.code x) ∈ p.X at hx
    change a.realize f (t.code x) ∈ _
    cases hcode : t.code x with
    | inl i => exact ⟨i,rfl⟩
    | inr b =>
      rw [hcode] at hx
      exact (p.outside _ hx).elim
  refine ⟨a.position,e,?_,?_⟩
  · intro x
    change a.realize f (t.code x) ∈ p.X ∨ ∃ b, a.realize f (t.code x) = _
    cases t.code x with
    | inl i => exact Or.inl (a.rows i _ (good.member _))
    | inr b => exact Or.inr ⟨a.placed f b,rfl⟩
  · intro x hx
    obtain ⟨i,hi,he⟩ := t.leaves x hx
    have eq : e x = a.chosen f i := congrArg (a.realize f) he
    rw [eq]
    exact ⟨a.rows i _ (good.member _),lt_of_lt_of_le (a.protects kind good i hi).1
      (p.mono fun _ hb => ⟨hb.1,fun y hy => hb.2 y (inc hy)⟩)⟩

/-- The height-one template takes any prescribed subset of the
designations, using the common block as its centre. -/
def starShape {d : ℕ} (one : m = 1) (all : ∀ i, a.leaf i) (e : Fin d ↪ Fin n) :
    a.Template d 1 := by
  let b : Fin m := ⟨0,by omega⟩
  let code : Addr d 1 → a.Slot := fun x =>
    x.val.head?.elim (.inr (.inr b)) (fun j => .inl (e j))
  have unique (i : Fin n) : a.owner i = b := Fin.ext (by omega)
  have inj : Function.Injective code := by
    intro x y h
    rcases heightOneCases x with rfl|⟨i,rfl⟩ <;> rcases heightOneCases y with rfl|⟨j,rfl⟩
    · rfl
    · simp [code,root,tip] at h
    · simp [code,root,tip] at h
    · exact congrArg tip (e.injective (Sum.inl.inj h))
  refine ⟨⟨code,inj⟩,?_,?_,fun i _ hn => (hn (all i)).elim,fun i hn => (hn (all i)).elim⟩
  · intro x y
    change a.edge (code x) (code y) ↔ _
    rcases heightOneCases x with rfl|⟨i,rfl⟩ <;> rcases heightOneCases y with rfl|⟨j,rfl⟩
    · exact iff_of_false id ((Full d 1).loopless.irrefl _)
    · exact iff_of_true (Or.inl ⟨all _,unique _⟩) (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (Or.inl ⟨all _,unique _⟩) (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (fun h => h.1 (all _)) (by simp [tip,Full])
  · intro x hx
    rcases heightOneCases x with rfl|⟨i,rfl⟩
    · simp [root] at hx
    · exact ⟨e i,all _,rfl⟩

theorem heightOne {d k : ℕ} (one : m = 1) (all : ∀ i, a.leaf i)
    (clique : g.G.cliqueNum ≤ k) (big : (k+d).choose k ≤ n)
    (kind : a.Kinds) : p.Result (d+1) 1 K := by
  classical
  obtain ⟨f,good⟩ := a.select
  have inj : Function.Injective (a.chosen f) := by
    intro i j e
    exact by_contra fun ne => (a.protects kind good i (all i)).2 j ne e
  let S := Finset.univ.image (a.chosen f)
  have size : S.card = n := by simp [S,Finset.card_image_of_injective _ inj]
  rcases ramsey g.G S k d (by rw [size]; exact big) with ⟨A,_,hc⟩|⟨A,hA,hc,ind⟩
  · exact False.elim <| ((clique_iff _ _).mp clique) A hc
  have pick (x : A) : ∃ j, a.chosen f j = x.val := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (hA x.property)
    exact ⟨j,e⟩
  choose row hrow using pick
  have ri : Function.Injective row := fun x y e =>
    Subtype.ext ((hrow x).symm.trans ((congrArg (a.chosen f) e).trans (hrow y)))
  let u : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using hc)
  let e := u.symm.toEmbedding.trans (⟨row,ri⟩ : A ↪ Fin n)
  let t := a.starShape one all e
  have used (i) (hi : Sum.inl i ∈ Set.range t.code) : a.chosen f i ∈ A := by
    obtain ⟨x,hx⟩ := hi
    rcases heightOneCases x with rfl|⟨j,rfl⟩
    · change Sum.inr _ = Sum.inl i at hx
      contradiction
    · have he : row (u.symm j) = i := Sum.inl.inj hx
      rw [← he,hrow]
      exact (u.symm j).property
  apply a.build t kind good
  intro i j hi hj _ adj
  exact (g.G.isIndepSet_iff.mp ind) (used i hi) (used j hj) adj.ne adj

theorem higher {d h : ℕ} (t : a.Template d (h+2)) (kind : a.Kinds)
    (deletion : ∀ i j, a.leaf i → ∀ b ∈ a.pool (a.owner i), ∀ c ∈ a.pool (a.owner j),
      ¬ g.G.Adj (a.value i b) (a.value j c)) : p.Result d (h+2) K := by
  obtain ⟨f,good⟩ := a.select
  exact a.build t kind good fun i j _ _ hi => deletion i j hi _ (good.member _) _ (good.member _)
end RoundData

/-- A sequence in the negation of C_h. The index is a strict lower
bound both for the row chromatic number and for all support values. -/
structure FailedC (F : Graph → Prop) (d h r σ K : ℕ) (w : ℕ → ℕ) where
  g : ℕ → Graph
  member : ∀ i, F (g i)
  p : ∀ i, Blocks (g i) r
  reg : ∀ i, (p i).Regular σ w
  large : ∀ i, i < χ (g i).G (p i).X
  support : ∀ i, ∀ x ∈ (p i).X, i < (p i).ρ ((p i).support x)
  fails : ∀ i, ¬ (p i).Result d h K

namespace FailedC
variable {F : Graph → Prop} {d h σ : ℕ} {w : ℕ → ℕ}
    (s : FailedC F d h r σ K w)

/-- A finite threshold form of (8) on the whole support, for every
restriction. Large exceptional sets have been excluded by Lemma 8. -/
def Escape : Prop :=
  ∀ a t e E : ℕ, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    (∀ x ∈ U, n < (s.p i).ρ (W ∩ (s.p i).support x)) →
    ∀ {A : Type} (J : (s.p i).B → Finset A), (∀ b, (J b).card ≤ a) →
    (∀ z, (s.p i).κ {b | b ∈ W ∧ z ∈ J b} U ≤ e) →
    χ (s.g i).G {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ t ∧
      (s.p i).ρ {b | b ∈ W ∩ (s.p i).support x ∧ Disjoint (J b) D} ≤ E} ≤ n

theorem escape (her : ∀ g, F g → ∀ S, F (g.sub S))
    (v : Vertex F h) (hd : 2 ≤ d) (hr : 0 < r) : s.Escape := by
  intro a t e E
  obtain ⟨n,hn⟩ := avoidance her v hd r a t e E σ K hr w
  exact ⟨n,fun i => hn _ (s.member i) _ (s.reg i) (s.fails i)⟩
end FailedC

/-- The remaining construction before the final choice of parents. Both
fields require actual finite pools and their record/list data. The higher
case also requires the top tree together with its private pools.
No inductive assertion at the requested height is supplied. -/
structure ExtractRounds (F : Graph → Prop) (k : ℕ) : Prop where
  star : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      ∃ i n, (k+d).choose k ≤ n ∧
        ∃ a : RoundData (s.p i) n 1 K, (∀ j, a.leaf j) ∧ a.Kinds
  higher : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∃ i n m, ∃ a : RoundData (s.p i) n m K, a.Kinds ∧
        Nonempty (a.Template d (h+2)) ∧
        ∀ j l, a.leaf j → ∀ b ∈ a.pool (a.owner j), ∀ c ∈ a.pool (a.owner l),
          ¬ (s.g i).G.Adj (a.value j b) (a.value l c)

theorem coverSequence {F : Graph → Prop} {h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h)
    (stop : ∀ d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
      ∀ s : FailedC F d h r σ K w, s.Escape → False) : Cover F h := by
  classical
  intro d hd r hr σ K w
  by_contra! bad
  choose g member p reg large support fails using bad
  let s : FailedC F d h r σ K w := ⟨g,member,p,reg,large,support,fails⟩
  exact stop d hd r hr σ K w s (s.escape her v hd hr)

theorem coverFirst {F : Graph → Prop} {k : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S))
    (clique : ∀ g, F g → g.G.cliqueNum ≤ k)
    (ex : ExtractRounds F k) (v : Vertex F 1) (c : Cover F 0) : Cover F 1 := by
  apply coverSequence her v
  intro d hd r hr σ K w s esc
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨i,n,big,a,all,kind⟩ := ex.star d hd r hr σ K w s esc v c
    exact s.fails i (a.heightOne rfl all (clique _ (s.member i)) big kind)

theorem coverHigher {F : Graph → Prop} {k : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (ex : ExtractRounds F k)
    (h : ℕ) (v : Vertex F (h+2)) (v' : Vertex F h)
    (c : Cover F (h+1)) (c' : Cover F h) : Cover F (h+2) := by
  apply coverSequence her v
  intro d hd r hr σ K w s esc
  obtain ⟨i,n,m,a,kind,⟨t⟩,del⟩ := ex.higher h d hd r hr σ K w s esc v v' c c'
  exact s.fails i (a.higher t kind del)

theorem stepsFromRounds {W : Type} {T : SimpleGraph W} {k F β}
    (a : Normal T k F β) (ex : ExtractRounds F k)
    (vertex : ∀ h, Cover F (h+1) → Vertex F (h+2)) : Steps F :=
  ⟨vertex,coverFirst a.hereditary a.clique ex,coverHigher a.hereditary ex⟩
end GS

/-! ### Upstream module `GSProof/Rounds.lean` -/

/-! Sections 3–6. Matching measures, restriction to a single position,
and the private pools of the upper tree. -/
namespace GS
open _root_.SimpleGraph

section Match
variable {A B : Type} [Finite B] (J : B → Finset A)

def Separated (D : Finset B) : Prop :=
  ∀ b ∈ D, ∀ c ∈ D, b ≠ c → Disjoint (J b) (J c)

def Eligible (W : Set B) (D : Finset B) : Prop := ↑D ⊆ W ∧ Separated J D

omit [Finite B] in
theorem eligible_subset {W : Set B} {C D : Finset B} (hc : C ⊆ D)
    (h : Eligible J W D) : Eligible J W C :=
  ⟨fun _ hx => h.1 (hc hx),fun b hb c hc' => h.2 b (hc hb) c (hc hc')⟩

theorem maxEligible (W : Set B) :
    ∃ D, Eligible J W D ∧ ∀ C, Eligible J W C → C.card ≤ D.card := by
  classical
  let := Fintype.ofFinite B
  let S := Finset.univ.filter (Eligible J W)
  have ne : S.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simp [Eligible,Separated]
  obtain ⟨D,hd,h⟩ := S.exists_max_image Finset.card ne
  exact ⟨D,(Finset.mem_filter.mp hd).2,fun C hc =>
    h C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)⟩

noncomputable def mat (W : Set B) : ℕ := (maxEligible J W).choose.card

theorem matWitness (W : Set B) : ∃ D, Eligible J W D ∧ D.card = mat J W :=
  ⟨_,(maxEligible J W).choose_spec.1,rfl⟩

theorem matBound {W : Set B} {D : Finset B} (h : Eligible J W D) :
    D.card ≤ mat J W := (maxEligible J W).choose_spec.2 D h

theorem matMono : Monotone (mat J) := by
  intro U W h
  obtain ⟨D,hd,e⟩ := matWitness J U
  rw [← e]
  exact matBound J ⟨hd.1.trans h,hd.2⟩

theorem matSub (U W : Set B) : mat J (U ∪ W) ≤ mat J U + mat J W := by
  classical
  obtain ⟨D,hd,e⟩ := matWitness J (U ∪ W)
  rw [← e,← D.card_filter_add_card_filter_not (fun b => b ∈ U)]
  apply Nat.add_le_add <;> apply matBound <;> constructor
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · exact (eligible_subset J (Finset.filter_subset _ _) hd).2
  · intro b hb
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hb
    exact (hd.1 hm).resolve_left hn
  · exact (eligible_subset J (Finset.filter_subset _ _) hd).2

theorem matCard (U : Set B) : mat J U ≤ U.ncard := by
  obtain ⟨D,hd,e⟩ := matWitness J U
  rw [← e,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hd.1

theorem matShort (t : ℕ) (U : Set B) (h : t < mat J U) :
    ∃ D ⊆ U, Set.ncard D ≤ t+1 ∧ t < mat J D := by
  obtain ⟨D,hd,e⟩ := matWitness J U
  obtain ⟨C,hc,eq⟩ := Finset.exists_subset_card_eq (s := D)
    (show t+1 ≤ D.card by omega)
  have he := eligible_subset J hc hd
  exact ⟨↑C,he.1,by simp [eq],lt_of_lt_of_le (show t < C.card by omega)
    (matBound J ⟨Set.Subset.refl _,he.2⟩)⟩

end Match

variable {g : Graph} {r d h σ : ℕ} {p : Blocks g r} {A : Type}

namespace Blocks
variable (p : Blocks g r)
def slice (i : Fin r) (x : g.V) : Set p.B := {b | g.G.Adj x (p.pos (b,i))}

/-- Use the subtype of active blocks, since assigning zero weight to inactive
blocks could still allow one of them to occur internally in a tree. -/
noncomputable def atPosition (U : Set g.V) (sub : U ⊆ p.X) (i : Fin r)
    (W : Set p.B) (J : p.B → Finset A) : Blocks g 1 := by
  classical
  letI := p.fin
  let emb : W × Fin 1 ↪ g.V := ⟨fun bi => p.pos (bi.1.val,i),by
    intro x y e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (p.pos.injective e)))
      (Subsingleton.elim _ _)⟩
  exact ⟨U,W,inferInstance,emb,fun z e => p.outside _ (sub e),
    fun _ a b => p.independent i a.val b.val,
    mat (fun b : W => J b), matMono _, matSub _, matCard _⟩

theorem posRegular {w : ℕ → ℕ} (reg : p.Regular σ w)
    (U : Set g.V) (sub : U ⊆ p.X) (i : Fin r) (W : Set p.B) (J : p.B → Finset A) :
    (p.atPosition U sub i W J).Regular σ (fun t => t+1) := by
  have := p.fin
  constructor
  · intro x hx
    refine le_trans (chi_mono _ ?_) (reg.1 x (sub hx))
    rintro y ⟨hy,b,⟨_,hx'⟩,⟨_,hy'⟩⟩
    exact ⟨sub hy,b.val,⟨i,hx'⟩,i,hy'⟩
  constructor
  · intro S j
    let q := p.atPosition U sub i W J
    have e : q.rows S \ q.rowsAt S j = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨⟨hy,b,hb,_,hadj⟩,no⟩
      exact no ⟨hy,b,hb,hadj⟩
    rw [e,chi_zero]
    exact Nat.zero_le _
  · exact matShort (fun b : W => J b)
end Blocks

/-- A top tree together with its choice pools after deleting all used
blocks. The contact test here is at the single selected position. -/
structure TopPools (p : Blocks g r) (U : Set g.V) (W : Set p.B) (i : Fin r)
    (J : p.B → Finset A) (d h M : ℕ) where
  tree : Full d h ↪g g.G
  top : Finset p.B
  inside : (top : Set p.B) ⊆ W
  small : top.card ≤ Nat.card (Addr d h)
  layout : ∀ u, tree u ∈ U ∨ ∃ b ∈ top, tree u = p.pos (b,i)
  leaves : ∀ u : Addr d h, u.val.length = h → tree u ∈ U
  choices : ∀ u : Addr d h, u.val.length = h → ∃ D : Finset p.B,
    M < D.card ∧ Separated J D ∧ ∀ b ∈ D, b ∈ W ∧ b ∉ top ∧
      ∀ y ∈ Set.range tree ∩ U, g.G.Adj y (p.pos (b,i)) ↔ y = tree u

namespace Blocks
variable (p : Blocks g r)

theorem sliceLarge (U : Set g.V) (sub : U ⊆ p.X) (W : Set p.B)
    (i : Fin r) (J : p.B → Finset A) (x : g.V) [Finite p.B] :
    mat J (W ∩ p.slice i x) ≤
      (p.atPosition U sub i W J).ρ ((p.atPosition U sub i W J).support x) := by
  classical
  obtain ⟨D,hd,e⟩ := matWitness J (W ∩ p.slice i x)
  let toW : D ↪ W := ⟨fun b => ⟨b.val,(hd.1 b.property).1⟩,
    fun _ _ e => Subtype.ext (congrArg (fun b : W => b.val) e)⟩
  have count : (Finset.univ.map toW).card = mat J (W ∩ p.slice i x) := by simp [e]
  rw [← count]
  apply matBound
  constructor
  · intro z hz
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨0,(hd.1 b.property).2⟩
  · intro b hb c hc ne
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hc
    exact hd.2 _ b.property _ c.property fun eq => ne (congrArg toW (Subtype.ext eq))

theorem liftPools (U : Set g.V) (sub : U ⊆ p.X) (W : Set p.B)
    (i : Fin r) (J : p.B → Finset A) (M : ℕ)
    (res : (p.atPosition U sub i W J).Result d h (M + Nat.card (Addr d h))) :
    Nonempty (TopPools p U W i J d h M) := by
  classical
  let := p.fin
  let := Fintype.ofFinite (Addr d h)
  let := Fintype.ofFinite p.B
  obtain ⟨_,f,inside,private'⟩ := res
  let S := Finset.univ.filter (fun b : p.B => b ∈ W ∧ p.pos (b,i) ∈ Set.range f)
  have topCard : S.card ≤ Nat.card (Addr d h) := by
    have eq : (Finset.univ.image f).card = Nat.card (Addr d h) := by
      rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Nat.card_eq_fintype_card]
    rw [← eq]
    apply Finset.card_le_card_of_injOn (fun b => p.pos (b,i))
    · intro b hb
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
    · exact fun _ _ _ _ e => congrArg Prod.fst (p.pos.injective e)
  refine ⟨⟨f,S,fun _ hb => (Finset.mem_filter.mp hb).2.1,topCard,?_,
    fun u hu => (private' u hu).1,?_⟩⟩
  · intro u
    rcases inside u with hu | ⟨b,hb⟩
    · exact Or.inl hu
    · exact Or.inr ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property,u,hb⟩,hb⟩
  · intro u hu
    let q := p.atPosition U sub i W J
    let T : Set W := q.kept (Set.range f ∩ U) (f u)
    have high : M + Nat.card (Addr d h) < mat (fun b : W => J b) T := (private' u hu).2
    obtain ⟨D,hd,ed⟩ := matWitness (fun b : W => J b) T
    let B := D.map (Function.Embedding.subtype _)
    have count : B.card = D.card := Finset.card_map _
    have dis : Separated J B := by
      intro b hb c hc ne
      obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨c,mc,rfl⟩ := Finset.mem_map.mp hc
      exact hd.2 b mb c mc fun e => ne (congrArg Subtype.val e)
    refine ⟨B \ S,?_,?_,?_⟩
    · have := Finset.le_card_sdiff S B
      omega
    · exact fun b hb c hc => dis b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1
    · intro b hb
      obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
      refine ⟨b.property,hn,?_⟩
      intro y hy
      have hkeep : b ∈ q.kept (Set.range f ∩ U) (f u) := hd.1 mb
      constructor
      · intro adj
        exact by_contra fun ne => hkeep.2 y hy ne ⟨0,adj⟩
      · rintro rfl
        obtain ⟨j,hj⟩ := hkeep.1
        exact hj

end Blocks

theorem topThreshold {F : Graph → Prop} (hd : 2 ≤ d) (c : Cover F h) (σ M : ℕ) :
    ∃ n, ∀ g, F g → ∀ (r : ℕ) (p : Blocks g r) [Finite p.B] (w : ℕ → ℕ),
      p.Regular σ w → ∀ U ⊆ p.X, ∀ (i : Fin r) (W : Set p.B) {A : Type} (J : p.B → Finset A),
        n < χ g.G U → (∀ x ∈ U, n < mat J (W ∩ p.slice i x)) →
        Nonempty (TopPools p U W i J d h M) := by
  obtain ⟨n,hn⟩ := c d hd 1 Nat.zero_lt_one σ (M + Nat.card (Addr d h)) (fun t => t+1)
  refine ⟨n,?_⟩
  intro g hg r p _ w reg U sub i W A J big quality
  apply p.liftPools U sub W i J M
  exact hn g hg _ (p.posRegular reg U sub i W J) big
    (fun x hx => lt_of_lt_of_le (quality x hx) (p.sliceLarge U sub W i J x))

/-- Finite pigeonhole bound for the rounds at each block. -/
theorem commonChoice {t q : ℕ} (hr : 0 < r) (ht : r*2*q ≤ t)
    (f : Fin t → Fin r × Bool) :
    ∃ z : Fin r × Bool, ∃ D : Finset (Fin t), q ≤ D.card ∧ ∀ j ∈ D, f j = z := by
  classical
  let L := fun z => Finset.univ.filter (fun i => f i = z)
  by_cases h : q = 0
  · exact ⟨(⟨0,hr⟩,false),∅,by simp [h],by simp⟩
  by_contra! bad
  have bound (z) : (L z).card ≤ q-1 := by
    by_contra! lt
    obtain ⟨i,hi,ne⟩ := bad z (L z) (by omega)
    exact ne (Finset.mem_filter.mp hi).2
  have exactCard : Finset.univ.biUnion L = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact iff_true_intro ⟨f i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have le := RoundData.sizeUnion Finset.univ L _ bound
  rw [exactCard,Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] at le
  exact (Nat.mul_lt_mul_of_pos_left (show q-1 < q by omega)
    (show 0 < r*2 by omega)).not_ge (ht.trans le)

/-- Subadditivity of κ converts boundedly many types to a common
choice of rounds, position and kind on a large restricted input. -/
theorem kappaPartition {I : Type} [Fintype I] (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (label : p.B → I) (b : ℕ)
    (big : Fintype.card I*b < p.κ W U) :
    ∃ i : I, b < p.κ {z | z ∈ W ∧ label z = i} U := by
  classical
  by_contra! low
  let S := fun D : Finset I => {z | z ∈ W ∧ label z ∈ D}
  have bound (D : Finset I) : p.κ (S D) U ≤ D.card*b := by
    induction D using Finset.induction_on with
    | empty =>
      have e : S ∅ = ∅ := by ext; simp [S]
      rw [e]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert i D hi ih =>
      have inc : S (insert i D) ⊆ S D ∪ {z | z ∈ W ∧ label z = i} := by
        rintro z ⟨hz,hl⟩
        rcases Finset.mem_insert.mp hl with e|mem
        · exact Or.inr ⟨hz,e⟩
        · exact Or.inl ⟨hz,mem⟩
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact (p.kappa_mono inc (Set.Subset.refl _)).trans
        ((p.kappa_subadd _ _ _).trans (Nat.add_le_add ih (low i)))
  have e : S Finset.univ = W := by ext; simp [S]
  have h := bound Finset.univ
  rw [e,Finset.card_univ] at h
  exact big.not_ge h

abbrev ChoiceLabel (r t : ℕ) := (Fin r × Bool) × Finset (Fin t)

theorem commonLarge {t q : ℕ} (hr : 0 < r) (ht : r*2*q ≤ t)
    (p : Blocks g r) (W : Set p.B) (U : Set g.V)
    (f : p.B → Fin t → Fin r × Bool) (b : ℕ)
    (big : Fintype.card (ChoiceLabel r t)*b < p.κ W U) :
    ∃ W' ⊆ W, b < p.κ W' U ∧
      ∃ z : Fin r × Bool, ∃ D : Finset (Fin t), q ≤ D.card ∧
        ∀ x ∈ W', ∀ j ∈ D, f x j = z := by
  classical
  choose z D large same using fun x => commonChoice hr ht (f x)
  obtain ⟨i,h⟩ := kappaPartition p W U (fun x => (z x,D x)) b big
  let W' := {x | x ∈ W ∧ (z x,D x) = i}
  have ne : W'.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro e
    have h' : b < p.κ W' U := h
    rw [e] at h'
    exact h'.not_ge ((p.kappa_rows _ _).trans (by simp [chi_zero]))
  obtain ⟨x,hx⟩ := ne
  refine ⟨W',fun _ h => h.1,h,z x,D x,large x,?_⟩
  intro y hy j hj
  have eq : (z y,D y) = (z x,D x) := hy.2.trans hx.2.symm
  obtain ⟨hz,hd⟩ := Prod.mk.inj eq
  rw [← hz]
  exact same y j (hd.symm ▸ hj)

def Homogeneous {t : ℕ} (p : Blocks g r) (label : p.B → Fin t → Fin r × Bool)
    (W : Set p.B) (z : Fin r × Bool) (D : Finset (Fin t)) : Prop :=
  ∀ x ∈ W, ∀ j ∈ D, label x j = z

/-- Removing the rows whose matching number is small loses at most their
κ-value. This converts the negation of the bad-position test to a
uniform lower bound for matching numbers on all retained rows. -/
theorem matchingRows (p : Blocks g r) [Finite p.B]
    (J : p.B → Finset A) (U : Set g.V) (W : Set p.B) (i : Fin r) (n b : ℕ)
    (big : n+b < p.κ W U)
    (good : p.κ W {x | x ∈ U ∧ mat J (W ∩ p.slice i x) ≤ n} ≤ b) :
    ∃ Y ⊆ U, n < χ g.G Y ∧ ∀ x ∈ Y, n < mat J (W ∩ p.slice i x) := by
  let Y := {x | x ∈ U ∧ n < mat J (W ∩ p.slice i x)}
  let L := {x | x ∈ U ∧ mat J (W ∩ p.slice i x) ≤ n}
  have sub : U ⊆ Y ∪ L := fun x hx =>
    (lt_or_ge n (mat J (W ∩ p.slice i x))).imp (fun ht => ⟨hx,ht⟩) (fun ht => ⟨hx,ht⟩)
  refine ⟨Y,fun x hx => hx.1, ?_,fun x hx => hx.2⟩
  have low : p.κ W Y ≤ χ g.G Y :=
    (p.kappa_rows _ _).trans (chi_mono _ fun _ h => h.1)
  exact lt_of_not_ge fun h => big.not_ge
    ((p.kappa_mono (Set.Subset.refl _) sub).trans
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add (low.trans h) good)))

/-- The homogeneous choice of rounds and invocation of C_h in section 6.
The threshold for good positions is allowed to depend on the input.
Uniformity is required only of the pool-size request and n. -/
theorem commonPools {F : Graph → Prop} (hd : 2 ≤ d) (c : Cover F h) (σ M : ℕ) :
    ∃ n, ∀ g, F g → ∀ (r : ℕ) (p : Blocks g r) [Finite p.B] (w : ℕ → ℕ),
      p.Regular σ w → ∀ U ⊆ p.X, ∀ (W : Set p.B) {A : Type} (J : p.B → Finset A)
      (t q b : ℕ) (label : p.B → Fin t → Fin r × Bool),
      0 < r → r*2*q ≤ t → Fintype.card (ChoiceLabel r t)*(n+b) < p.κ W U →
      (∀ W' ⊆ W, ∀ (z : Fin r × Bool) (D : Finset (Fin t)),
        q ≤ D.card → Homogeneous p label W' z D →
        p.κ W' {x | x ∈ U ∧ mat J (W' ∩ p.slice z.1 x) ≤ n} ≤ b) →
      ∃ W' ⊆ W, ∃ Y ⊆ U, ∃ (z : Fin r × Bool) (D : Finset (Fin t)),
        q ≤ D.card ∧ Homogeneous p label W' z D ∧
        Nonempty (TopPools p Y W' z.1 J d h M) := by
  obtain ⟨n,hn⟩ := topThreshold hd c σ M
  refine ⟨n,?_⟩
  intro g hg r p _ w reg U sub W A J t q b label hr ht big good
  obtain ⟨W',hw,large,z,D,hd',flat⟩ := commonLarge hr ht p W U label (n+b) big
  obtain ⟨Y,hy,by',quality⟩ := matchingRows p J U W' z.1 n b large (good W' hw z D hd' flat)
  exact ⟨W',hw,Y,hy,z,D,hd',flat,hn _ hg _ _ w reg Y (hy.trans sub) z.1 W' J by' quality⟩

/-- A useful bound for the star case. If a family of blocks with
nonempty lists has small matching number and bounded traces, its κ
value is bounded. This step does not assume a good position. -/
theorem traceLoss (p : Blocks g r) [Finite p.B] (J : p.B → Finset A)
    (W : Set p.B) (U : Set g.V) (s e : ℕ)
    (width : ∀ b, (J b).card ≤ s) (ne : ∀ b ∈ W, (J b).Nonempty)
    (trace : ∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ e) :
    p.κ W U ≤ mat J W * s * e := by
  classical
  obtain ⟨D,hd,he⟩ := matWitness J W
  let S := D.biUnion J
  have hit (b) (hb : b ∈ W) : ¬ Disjoint (J b) S := by
    intro dis
    have nmem : b ∉ D := by
      intro mem
      obtain ⟨x,hx⟩ := ne b hb
      exact Finset.disjoint_left.mp dis hx (Finset.mem_biUnion.mpr ⟨b,mem,hx⟩)
    have valid : Eligible J W (insert b D) := by
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact hb
        · exact hd.1 hx
      · intro i hi j hj ij
        rcases Finset.mem_insert.mp hi with rfl|mi <;>
          rcases Finset.mem_insert.mp hj with rfl|mj
        · exact (ij rfl).elim
        · exact dis.mono_right (Finset.subset_biUnion_of_mem J mj)
        · exact (dis.mono_right (Finset.subset_biUnion_of_mem J mi)).symm
        · exact hd.2 i mi j mj ij
    have bound := matBound J valid
    rw [Finset.card_insert_of_notMem nmem,he] at bound
    omega
  let V := fun T : Finset A => {b | b ∈ W ∧ ¬ Disjoint (J b) T}
  have bound (T : Finset A) : p.κ (V T) U ≤ T.card*e := by
    induction T using Finset.induction_on with
    | empty =>
      have ev : V ∅ = ∅ := by ext; simp [V]
      rw [ev]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert x T hn ih =>
      have inc : V (insert x T) ⊆ V T ∪ {b | b ∈ W ∧ x ∈ J b} := by
        rintro b ⟨hb,ht⟩
        obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp ht
        rcases Finset.mem_insert.mp ha' with rfl|ha'
        · exact Or.inr ⟨hb,ha⟩
        · exact Or.inl ⟨hb,Finset.not_disjoint_iff.mpr ⟨a,ha,ha'⟩⟩
      rw [Finset.card_insert_of_notMem hn,Nat.succ_mul]
      exact (p.kappa_mono inc (Set.Subset.refl _)).trans
        ((p.kappa_subadd _ _ _).trans (Nat.add_le_add ih (trace x)))
  have inc : W ⊆ V S := fun b hb => ⟨hb,hit b hb⟩
  rw [← he]
  exact (p.kappa_mono inc (Set.Subset.refl _)).trans ((bound S).trans
    (Nat.mul_le_mul_right e (RoundData.sizeUnion D J s width)))

theorem commonStarPool {t q : ℕ} (hr : 0 < r) (ht : r*2*q ≤ t)
    (p : Blocks g r) [Finite p.B] (W : Set p.B) (U : Set g.V)
    (J : p.B → Finset A) (label : p.B → Fin t → Fin r × Bool) (s e M : ℕ)
    (width : ∀ b, (J b).card ≤ s) (ne : ∀ b ∈ W, (J b).Nonempty)
    (trace : ∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ e)
    (big : Fintype.card (ChoiceLabel r t)*(M*s*e) < p.κ W U) :
    ∃ P : Finset p.B, ↑P ⊆ W ∧ M < P.card ∧ Separated J P ∧
      ∃ z : Fin r × Bool, ∃ D : Finset (Fin t), q ≤ D.card ∧ Homogeneous p label P z D := by
  obtain ⟨W',sub,high,z,D,hd,flat⟩ := commonLarge hr ht p W U label _ big
  have trace' (a) : p.κ {b | b ∈ W' ∧ a ∈ J b} U ≤ e :=
    le_trans (p.kappa_mono (W' := {b | b ∈ W ∧ a ∈ J b}) (fun b hb => ⟨sub hb.1,hb.2⟩) (Set.Subset.refl _)) (trace a)
  obtain ⟨P,hP,eq⟩ := matWitness J W'
  refine ⟨P,hP.1.trans sub,?_,hP.2,z,D,hd,fun b hb => flat b (hP.1 hb)⟩
  rw [eq]
  exact lt_of_not_ge fun h => high.not_ge
    ((traceLoss p J W' U s e width (fun b hb => ne b (sub hb)) trace').trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))

/-- Remaining record obligations, stated before partitioning by the kind and
position of the designations. The assembly fields translate the survivor
records to the indexed format of RoundData after the pools are constructed.
The star pool is a disjoint matching drawn from all remaining blocks.
The high-tree procedure must work uniformly in the requested matching
threshold, with a fixed pool size M large enough for the final tests. -/
structure StarSurvivors {F : Graph → Prop} {σ K : ℕ} {w : ℕ → ℕ}
    (s : FailedC F (d+1) 1 r σ K w) (k : ℕ) where
  j : ℕ
  t : ℕ
  rounds : r*2*(k+d).choose k ≤ t
  W : Set (s.p j).B
  U : Set (s.g j).V
  A : Type
  J : (s.p j).B → Finset A
  label : (s.p j).B → Fin t → Fin r × Bool
  len : ℕ
  e : ℕ
  M : ℕ
  width : ∀ b, (J b).card ≤ len
  names : ∀ b ∈ W, (J b).Nonempty
  trace : ∀ a, (s.p j).κ {b | b ∈ W ∧ a ∈ J b} U ≤ e
  large : Fintype.card (ChoiceLabel r t)*(M*len*e) < (s.p j).κ W U
  assemble : ∀ P : Finset (s.p j).B, ↑P ⊆ W → M < P.card → Separated J P →
    ∀ (z : Fin r × Bool) (D : Finset (Fin t)), (k+d).choose k ≤ D.card →
    Homogeneous (s.p j) label P z D →
      ∃ a : RoundData (s.p j) ((k+d).choose k) 1 K,
        a.position = z.1 ∧ (∀ i, a.pool i = P) ∧ (∀ i, a.leaf i) ∧ a.Kinds

structure HighSurvivors {F : Graph → Prop} {σ K : ℕ} {w : ℕ → ℕ}
    (s : FailedC F d (h+2) r σ K w) (M n : ℕ) where
  j : ℕ
  t : ℕ
  rounds : r*2*d^(h+2) ≤ t
  W : Set (s.p j).B
  U : Set (s.g j).V
  sub : U ⊆ (s.p j).X
  A : Type
  J : (s.p j).B → Finset A
  label : (s.p j).B → Fin t → Fin r × Bool
  b : ℕ
  large : Fintype.card (ChoiceLabel r t)*(n+b) < (s.p j).κ W U
  good : letI := (s.p j).fin
         ∀ W' ⊆ W, ∀ (z : Fin r × Bool) (D : Finset (Fin t)), d^(h+2) ≤ D.card →
           Homogeneous (s.p j) label W' z D →
           (s.p j).κ W' {x | x ∈ U ∧ mat J (W' ∩ (s.p j).slice z.1 x) ≤ n} ≤ b
  assemble : ∀ W' ⊆ W, ∀ Y ⊆ U, ∀ (z : Fin r × Bool) (D : Finset (Fin t)),
    d^(h+2) ≤ D.card → Homogeneous (s.p j) label W' z D →
    ∀ top : TopPools (s.p j) Y W' z.1 J d h M,
      ∃ u m, ∃ a : RoundData (s.p j) u m K, a.position = z.1 ∧ a.top = top.top ∧
        a.Kinds ∧ Nonempty (a.Template d (h+2)) ∧
        ∀ l l', a.leaf l → ∀ b ∈ a.pool (a.owner l), ∀ c ∈ a.pool (a.owner l'),
          ¬ (s.g j).G.Adj (a.value l b) (a.value l' c)

structure RecordConstruction (F : Graph → Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∃ M, ∀ n, Nonempty (HighSurvivors s M n)

theorem extractFromRecords {F : Graph → Prop} {k : ℕ}
    (recData : RecordConstruction F k) : ExtractRounds F k := by
  constructor
  · intro d hd r hr σ K w s esc v c
    obtain ⟨a⟩ := recData.low d hd r hr σ K w s esc v c
    let := (s.p a.j).fin
    obtain ⟨P,hp,big,sep,z,D,hD,flat⟩ := commonStarPool hr a.rounds (s.p a.j) a.W a.U
      a.J a.label a.len a.e a.M a.width a.names a.trace a.large
    obtain ⟨R,_,_,leaf,kinds⟩ := a.assemble P hp big sep z D hD flat
    exact ⟨a.j,_,le_rfl,R,leaf,kinds⟩
  · intro h d hd r hr σ K w s esc v v' c c'
    obtain ⟨M,req⟩ := recData.high h d hd r hr σ K w s esc v v' c c'
    obtain ⟨n,ready⟩ := commonPools hd c' σ M
    obtain ⟨a⟩ := req n
    let := (s.p a.j).fin
    obtain ⟨W',hw,Y,hy,z,D,hD,flat,⟨top⟩⟩ := ready _ (s.member a.j) r _ w
      (s.reg a.j) a.U a.sub a.W a.J _ _ _ a.label hr a.rounds a.large a.good
    obtain ⟨u,m,R,_,_,kind,template,del⟩ := a.assemble W' hw Y hy z D hD flat top
    exact ⟨a.j,u,m,R,kind,template,del⟩
end GS

/-! ### Upstream module `GSProof/Positions.lean` -/

/-! Section 3. Choose a minimal set of positions. Short lists on the two
sides encode the incidences lost by removing positions. Maximal matchings
provide the lists for each new removal. -/
namespace GS
namespace Positions
open _root_.SimpleGraph
open scoped Classical
noncomputable section

variable {g : Graph} {r d h k σ K : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
    {F : Graph → Prop}

def good (p : Blocks g r) (L : Finset (Fin r)) (x : g.V) : Set p.B :=
  {b | ∃ i ∈ L, b ∈ p.slice i x}

def TwoLists (p : Blocks g r) (W : Set p.B) (U : Set g.V)
    (R : p.B → g.V → Prop) (t : ℕ) : Prop :=
  ∃ (A : Type) (I : p.B → Finset A) (D : g.V → Finset A),
    (∀ b, (I b).card ≤ t) ∧ (∀ x, (D x).card ≤ t) ∧
    (∀ a, p.κ {b | b ∈ W ∧ a ∈ I b} U ≤ t ∨ χ g.G {x | x ∈ U ∧ a ∈ D x} ≤ t) ∧
    ∀ b ∈ W, ∀ x ∈ U, R b x → ¬ Disjoint (I b) (D x)

variable {W : Set p.B} {U : Set g.V} {R S : p.B → g.V → Prop} {t v : ℕ}

theorem restrictLists (a : TwoLists p W U R t) {W' : Set p.B} {U' : Set g.V}
    (sw : W' ⊆ W) (su : U' ⊆ U) : TwoLists p W' U' R t := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  refine ⟨A,I,D,wi,wd,?_,fun b hb x hx => hit b (sw hb) x (su hx)⟩
  intro z
  rcases tr z with h|h
  · left
    exact le_trans (p.kappa_mono (show {b | b ∈ W' ∧ z ∈ I b} ⊆ {b | b ∈ W ∧ z ∈ I b}
      from fun b hb => ⟨sw hb.1,hb.2⟩) su) h
  · right
    exact le_trans (chi_mono _ (show {x | x ∈ U' ∧ z ∈ D x} ⊆ {x | x ∈ U ∧ z ∈ D x}
      from fun x hx => ⟨su hx.1,hx.2⟩)) h

theorem joint (a : TwoLists p W U R t) (b : TwoLists p W U S v) :
    TwoLists p W U (fun b x => R b x ∨ S b x) (t+v) := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  obtain ⟨B,J,E,wj,we,tr',hit'⟩ := b
  let plus : Finset A → Finset B → Finset (A ⊕ B) := fun (L : Finset A) (M : Finset B) =>
    L.map Function.Embedding.inl ∪ M.map Function.Embedding.inr
  refine ⟨A ⊕ B,fun b => plus (I b) (J b),fun x => plus (D x) (E x),?_,?_,?_,?_⟩
  · intro u
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (wi u) (wj u))
  · intro x
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (wd x) (we x))
  · rintro (z|z)
    · simpa [plus,GS.inlValue,GS.inrValue] using
        (tr z).imp (fun e => e.trans (Nat.le_add_right t v)) (fun e => e.trans (Nat.le_add_right t v))
    · simpa [plus,GS.inlValue,GS.inrValue] using
        (tr' z).imp (fun e => e.trans (Nat.le_add_left v t)) (fun e => e.trans (Nat.le_add_left v t))
  · rintro u hu x hx (hr|hs)
    · obtain ⟨z,hi,hd⟩ := Finset.not_disjoint_iff.mp (hit _ hu _ hx hr)
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inl z,by simp [plus,hi],
        by simp [plus,hd]⟩
    · obtain ⟨z,hj,he⟩ := Finset.not_disjoint_iff.mp (hit' _ hu _ hx hs)
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inr z,by simp [plus,hj],
        by simp [plus,he]⟩

theorem weaken (a : TwoLists p W U R t)
    (inc : ∀ b ∈ W, ∀ x ∈ U, S b x → R b x) : TwoLists p W U S t := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  exact ⟨A,I,D,wi,wd,tr,fun b hb x hx h => hit b hb x hx (inc b hb x hx h)⟩

theorem emptyRelation (p : Blocks g r) (W : Set p.B) (U : Set g.V) :
    TwoLists p W U (fun _ _ => False) 0 :=
  ⟨Empty,fun _ => ∅,fun _ => ∅,by simp,by simp,by simp,by simp⟩

def lost (p : Blocks g r) (L : Finset (Fin r)) (b : p.B) (x : g.V) :=
  b ∈ p.support x ∧ b ∉ good p L x

theorem removePosition [Finite p.B] {A : Type} (L : Finset (Fin r)) (i : Fin r)
    (a : TwoLists p W U (lost p L) t) (J : p.B → Finset A)
    (width : ∀ b, (J b).card ≤ v) (ne : ∀ b ∈ W, (J b).Nonempty)
    (trace : ∀ z, p.κ {b | b ∈ W ∧ z ∈ J b} U ≤ v)
    (n : ℕ) (short : ∀ x ∈ U, mat J (W ∩ p.slice i x) ≤ n) :
    TwoLists p W U (lost p (L.erase i)) (t+(v+n*v)) := by
  have lists : TwoLists p W U (fun b x => b ∈ p.slice i x) (v+n*v) := by
    have aux (x : g.V) : ∃ D : Finset A, D.card ≤ n*v ∧
        (x ∈ U → ∀ b ∈ W ∩ p.slice i x, ¬ Disjoint (J b) D) := by
      by_cases hx : x ∈ U
      · obtain ⟨D,hd,eq⟩ := matWitness J (W ∩ p.slice i x)
        refine ⟨D.biUnion J,(RoundData.sizeUnion D J _ width).trans
          (Nat.mul_le_mul_right _ (eq.le.trans (short x hx))),?_⟩
        intro _ b hb dis
        have nmem : b ∉ D := by
          intro mem
          obtain ⟨z,hz⟩ := ne b hb.1
          exact Finset.disjoint_left.mp dis hz (Finset.mem_biUnion.mpr ⟨b,mem,hz⟩)
        have valid : Eligible J (W ∩ p.slice i x) (insert b D) := by
          constructor
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl|hu
            · exact hb
            · exact hd.1 hu
          · intro s hs l hl sl
            rcases Finset.mem_insert.mp hs with rfl|ms <;>
              rcases Finset.mem_insert.mp hl with rfl|ml
            · exact (sl rfl).elim
            · exact dis.mono_right (Finset.subset_biUnion_of_mem J ml)
            · exact (dis.mono_right (Finset.subset_biUnion_of_mem J ms)).symm
            · exact hd.2 s ms l ml sl
        have bound := matBound J valid
        rw [Finset.card_insert_of_notMem nmem,eq] at bound
        omega
      · exact ⟨∅,by simp,fun h => (hx h).elim⟩
    choose D wd sd using aux
    exact ⟨A,J,D,fun b => (width b).trans (Nat.le_add_right _ _),
      fun x => (wd x).trans (Nat.le_add_left _ _),
      fun z => Or.inl ((trace z).trans (Nat.le_add_right _ _)),
      fun b hb x hx he => sd x hx b ⟨hb,he⟩⟩
  apply weaken (joint a lists)
  rintro b hb x hx ⟨hs,hg⟩
  apply or_iff_not_imp_right.mpr
  intro hn
  exact ⟨hs,fun h => by
    obtain ⟨j,hj,hadj⟩ := h
    by_cases he : j = i
    · subst j; exact hn hadj
    exact hg ⟨j,Finset.mem_erase.mpr ⟨he,hj⟩,hadj⟩⟩

variable (s : FailedC F d h r σ K w)

def BoundedDescriptions : Prop :=
  ∀ t E, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    ∀ R, TwoLists (s.p i) W U R t →
    (∀ x ∈ U, (s.p i).ρ {b | b ∈ W ∩ (s.p i).support x ∧ ¬ R b x} ≤ E) →
    (s.p i).κ W U ≤ n

theorem boundedDescriptions (her : ∀ g, F g → ∀ S, F (g.sub S))
    (ver : Vertex F h) (hd : 2 ≤ d) (hr : 0 < r) : BoundedDescriptions s := by
  intro t E
  obtain ⟨n,bd⟩ := lemma8 her ver hd r t t t E σ K hr w
  refine ⟨n,?_⟩
  rintro i W U sub R ⟨A,I,D,wi,wd,tr,hit⟩ err
  apply ((s.p i).kappa_le _ _ _).mpr
  have rem : ∀ x ∈ U, (s.p i).ρ
      {b | b ∈ W ∩ (s.p i).support x ∧ Disjoint (I b) (D x)} ≤ E := by
    intro x hx
    refine le_trans ((s.p i).mono ?_) (err x hx)
    exact fun b hb => ⟨hb.1,fun e => hit b hb.1.1 x hx e hb.2⟩
  exact bd ⟨_,s.member i,s.p i,U,sub,W,A,I,D,wi,wd,
    fun z => (tr z).imp_left (((s.p i).kappa_le _ _ _).mp),rem⟩ (s.reg i) (s.fails i)

def Rich (L : Finset (Fin r)) (t : ℕ) :=
  ∀ n, ∃ i, ∃ W : Set (s.p i).B, ∃ U : Set (s.g i).V, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ n < (s.p i).κ W U

theorem richInitial : Rich s Finset.univ 0 := by
  intro i
  refine ⟨i,Set.univ,(s.p i).X,Set.Subset.refl _,weaken (emptyRelation _ _ _) ?_,?_⟩
  · rintro b _ x _ ⟨⟨j,hj⟩,hn⟩
    exact hn ⟨j,Finset.mem_univ j,hj⟩
  · apply ((s.p i).kappa_large _ _ _).mpr
    refine ⟨_,Set.Subset.refl _,s.large i,?_⟩
    intro x hx
    rw [Set.univ_inter]
    exact s.support i x hx

theorem richNonempty (bd : BoundedDescriptions s) {L : Finset (Fin r)}
    (rich : Rich s L t) : L.Nonempty := by
  obtain ⟨n,hn⟩ := bd t 0
  obtain ⟨i,W,U,sub,ls,big⟩ := rich n
  by_contra hem
  apply big.not_ge
  apply hn i W U sub _ ls
  intro x _
  refine ((s.p i).card _).trans ?_
  have no : {b | b ∈ W ∩ (s.p i).support x ∧ ¬ lost (s.p i) L b x} = ∅ := by
    ext b
    exact iff_of_false (fun hb => hb.2 ⟨hb.1.2,fun ⟨j,hj,_⟩ => hem ⟨j,hj⟩⟩) id
  rw [no,Set.ncard_empty]

def GoodBounds (L : Finset (Fin r)) (t v n b : ℕ) : Prop :=
  ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    ∀ j ∈ L, ∀ {A : Type} (J : (s.p i).B → Finset A), (∀ u, (J u).card ≤ v) →
    (∀ u ∈ W, (J u).Nonempty) → (∀ z, (s.p i).κ {u | u ∈ W ∧ z ∈ J u} U ≤ v) →
    letI := (s.p i).fin
    (s.p i).κ W {x | x ∈ U ∧ mat J (W ∩ (s.p i).slice j x) ≤ n} ≤ b

def GoodEscape (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ v E, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    (∀ x ∈ U, n < (s.p i).ρ (W ∩ (s.p i).support x)) →
    ∀ {A : Type} (J : (s.p i).B → Finset A), (∀ b, (J b).card ≤ v) →
    (∀ z, (s.p i).κ {b | b ∈ W ∧ z ∈ J b} U ≤ v) →
    χ (s.g i).G {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ v ∧
      (s.p i).ρ {b | b ∈ W ∩ good (s.p i) L x ∧ Disjoint (J b) D} ≤ E} ≤ n

theorem goodEscape (bd : BoundedDescriptions s) (L : Finset (Fin r)) (t : ℕ) :
    GoodEscape s L t := by
  intro v E
  obtain ⟨n,bound⟩ := bd (t+v) E
  refine ⟨n,?_⟩
  intro i W U sub ls big A J width tr
  let Y := {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ v ∧
    (s.p i).ρ {b | b ∈ W ∩ good (s.p i) L x ∧ Disjoint (J b) D} ≤ E}
  have sy : Y ⊆ U := fun _ hx => hx.1
  have aux (x : (s.g i).V) : ∃ D : Finset A, D.card ≤ v ∧ (x ∈ Y →
      (s.p i).ρ {b | b ∈ W ∩ good (s.p i) L x ∧ Disjoint (J b) D} ≤ E) := by
    by_cases hx : x ∈ Y
    · obtain ⟨D,hd,he⟩ := hx.2
      exact ⟨D,hd,fun _ => he⟩
    · exact ⟨∅,by simp,fun h => (hx h).elim⟩
  choose D wd err using aux
  have neu : TwoLists (s.p i) W U (fun b x => ¬ Disjoint (J b) (D x)) v :=
    ⟨A,J,D,width,wd,fun z => Or.inl (tr z),fun _ _ _ _ e => e⟩
  have joined := restrictLists (joint ls neu) (Set.Subset.refl _) sy
  have small : (s.p i).κ W Y ≤ n := by
    apply bound i W Y (sy.trans sub) _ joined
    intro x hx
    refine le_trans ((s.p i).mono ?_) (err x hx)
    intro b hb
    exact ⟨⟨hb.1.1,Classical.byContradiction fun no => hb.2 (.inl ⟨hb.1.2,no⟩)⟩,
      Classical.byContradiction fun no => hb.2 (.inr no)⟩
  exact le_of_not_gt fun gt => small.not_gt (((s.p i).kappa_large W Y n).mpr
    ⟨Y,Set.Subset.refl _,gt,fun x hx => big x hx.1⟩)

structure GoodSet (L : Finset (Fin r)) (t : ℕ) : Prop where
  ne : L.Nonempty
  rich : Rich s L t
  bound : ∀ v n, ∃ b, GoodBounds s L t v n b
  escape : GoodEscape s L t

theorem chooseGood (bd : BoundedDescriptions s) : ∃ L t, GoodSet s L t := by
  let Q := Finset.univ.filter (fun L : Finset (Fin r) => ∃ t, Rich s L t)
  have all : Finset.univ ∈ Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,richInitial s⟩
  obtain ⟨L,hl,mn⟩ := Q.exists_min_image Finset.card ⟨_,all⟩
  obtain ⟨t,rich⟩ := (Finset.mem_filter.mp hl).2
  refine ⟨L,t,richNonempty s bd rich,rich,?_,goodEscape s bd L t⟩
  intro v n
  let u := t+(v+n*v)
  have one (j : Fin r) : ∃ b, j ∈ L → ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),
      U ⊆ (s.p i).X → TwoLists (s.p i) W U (lost (s.p i) (L.erase j)) u →
      (s.p i).κ W U ≤ b := by
    by_cases hj : j ∈ L
    · have nope : ¬ Rich s (L.erase j) u := by
        intro h
        exact (Finset.card_erase_lt_of_mem hj).not_ge
          (mn _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,h⟩))
      unfold Rich at nope
      push Not at nope
      obtain ⟨b,hb⟩ := nope
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose b hb using one
  refine ⟨L.sup b,?_⟩
  intro i W U sub ls j hj A J width ne tr
  let := (s.p i).fin
  let Y := {x | x ∈ U ∧ mat J (W ∩ (s.p i).slice j x) ≤ n}
  have sy : Y ⊆ U := fun _ hx => hx.1
  refine le_trans (hb j hj i W Y (sy.trans sub) ?_) (Finset.le_sup hj)
  exact removePosition L j (restrictLists ls (Set.Subset.refl _) sy) J width ne
    (fun z => ((s.p i).kappa_mono (Set.Subset.refl _) sy).trans (tr z)) n (fun _ hx => hx.2)

/- Section 3. Use the two actual measures in the bipartite argument.
On the block side κ itself is subadditive and bounded by χ of the rows. -/
def pre {A : Type} {Y : Set g.V} (S : Set A) (f : A → g.V) (D : Set Y) : Set A :=
  {a | a ∈ S ∧ ∃ h : f a ∈ Y, (⟨f a,h⟩ : Y) ∈ D}

theorem preMono {A : Type} {Y : Set g.V} {S : Set A} {f : A → g.V} {D E : Set Y}
    (sub : D ⊆ E) : pre (g := g) S f D ⊆ pre S f E :=
  fun _ ha => ⟨ha.1,ha.2.imp fun _ h => sub h⟩

theorem preUnion {A : Type} {Y : Set g.V} (S : Set A) (f : A → g.V) (D E : Set Y) :
    pre (g := g) S f (D ∪ E) = pre S f D ∪ pre S f E := by
  ext x
  simp only [pre,Set.mem_ofPred_eq,Set.mem_union,exists_or,and_or_left]

variable {V : Type} {T : SimpleGraph V} {β : ℕ → ℕ}

set_option maxHeartbeats 700000 in
theorem oneSlot (norm : Normal T k F β) (hg : F g)
    {a c : ℕ} (bound : ∀ q, BipFamily T (max a σ) q → q.meets q.all c)
    (sub : U ⊆ p.X) (reg : p.Regular σ w) (i : Fin r)
    (f : g.V → g.V) (inside : ∀ x ∈ U, f x ∈ p.X)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ g.G.Adj (f x) (f y))
    (limited : ∀ b ∈ W, χ g.G {x | x ∈ U ∧ g.G.Adj (f x) (p.pos (b,i))} ≤ a) :
    TwoLists p W U (fun b x => g.G.Adj (f x) (p.pos (b,i))) c := by
  let z := fun b => p.pos (b,i)
  let Y := f '' U ∪ z '' W
  let side := fun y : Y => decide (y.val ∈ p.X)
  have sideF (x : g.V) (hx : x ∈ U) (h : f x ∈ Y) : side ⟨f x,h⟩ = true :=
    decide_eq_true (inside x hx)
  have sideZ (b : p.B) (h : z b ∈ Y) : side ⟨z b,h⟩ = false :=
    decide_eq_false (p.outside _)
  have split : ∀ {x y : Y}, (g.sub Y).G.Adj x y → side x ≠ side y := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    change g.G.Adj x y at e
    obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
    · obtain ⟨v,hv,rfl⟩|⟨b,hb,rfl⟩ := hy
      · exact (ind u hu v hv e).elim
      · rw [sideF u hu (.inl ⟨u,hu,rfl⟩),sideZ b (.inr ⟨b,hb,rfl⟩)]
        decide
    · obtain ⟨v,hv,rfl⟩|⟨c,hc,rfl⟩ := hy
      · rw [sideZ b (.inr ⟨b,hb,rfl⟩),sideF v hv (.inl ⟨v,hv,rfl⟩)]
        decide
      · exact (p.independent i b c e).elim
  let mass := fun (d : Bool) (D : Set Y) =>
    if d then χ g.G (pre (g := g) U f D) else p.κ (pre (g := g) W z D) U
  let q : BipHost :=
    ⟨g.sub Y,side,split,mass,by
      intro d
      change mass d (∅ : Set Y) = 0
      cases d
      · apply Nat.eq_zero_of_le_zero
        exact (p.kappa_rows _ _).trans (by simp [pre,chi_zero])
      · simp [mass,pre,chi_zero],
    by
      intro d D E sub'
      cases d
      · exact p.kappa_mono (preMono (g := g) sub') (Set.Subset.refl _)
      · exact chi_mono _ (preMono (g := g) sub'),
    by
      intro d D E
      change mass d ((D : Set Y) ∪ E) ≤ _
      cases d
      · change p.κ (pre (g := g) W z (D ∪ E)) U ≤ _
        rw [preUnion (g := g) W z D E]
        exact p.kappa_subadd _ _ _
      · change χ g.G (pre (g := g) U f (D ∪ E)) ≤ _
        rw [preUnion (g := g) U f D E]
        exact chi_union _ _ _⟩
  have lim : q.limited (max a σ) := by
    intro d x
    cases d
    · change p.κ (pre (g := g) W z {y : Y | side y = false ∧ g.G.Adj x.val y.val}) U ≤ _
      refine le_trans (p.kappa_rows _ _) ?_
      rcases x with ⟨x,hx⟩
      change g.V at x
      change x ∈ Y at hx
      obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
      · refine (chi_mono _ ?_).trans ((reg.1 _ (inside _ hu)).trans (le_max_right a σ))
        rintro y ⟨hy,c,⟨_,_,_,e⟩,hc⟩
        exact ⟨sub hy,c,⟨i,e⟩,hc⟩
      · refine le_trans (chi_mono _ (U := ∅) ?_) (by simp [chi_zero])
        rintro y ⟨hy,c,⟨_,_,_,e⟩,hc⟩
        exact (p.independent i b c e).elim
    · change χ g.G (pre (g := g) U f {y : Y | side y = true ∧ g.G.Adj x.val y.val}) ≤ _
      rcases x with ⟨x,hx⟩
      change g.V at x
      change x ∈ Y at hx
      obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
      · refine le_trans (chi_mono _ (U := ∅) ?_) (by simp [chi_zero])
        rintro y ⟨hy,_,_,e⟩
        exact (ind _ hu _ hy e).elim
      · refine (chi_mono _ ?_).trans ((limited b hb).trans (le_max_left a σ))
        rintro y ⟨hy,_,_,e⟩
        exact ⟨hy,e.symm⟩
  obtain ⟨A,L,wl,tr,hit⟩ := bound q ⟨norm.free _ (norm.hereditary _ hg Y),lim⟩
  have zy (b : p.B) (hb : b ∈ W) : z b ∈ Y := Or.inr ⟨b,hb,rfl⟩
  have fy (x : g.V) (hx : x ∈ U) : f x ∈ Y := Or.inl ⟨x,hx,rfl⟩
  let I := fun b => if h : b ∈ W then L ⟨z b,zy b h⟩ else ∅
  let D := fun x => if h : x ∈ U then L ⟨f x,fy x h⟩ else ∅
  refine ⟨A,I,D,?_,?_,?_,?_⟩
  · intro b
    dsimp only [I]
    split
    · exact wl _
    · simp
  · intro x
    dsimp only [D]
    split
    · exact wl _
    · simp
  · intro a
    obtain ⟨d,hd⟩ := tr a
    cases d
    · left
      refine le_trans (p.kappa_mono ?_ (Set.Subset.refl _)) hd
      rintro b ⟨hb,ha⟩
      simp only [I,dite_eq_left hb] at ha
      exact ⟨hb,zy b hb,sideZ _ _,ha⟩
    · right
      refine le_trans (chi_mono _ ?_) hd
      rintro x ⟨hx,ha⟩
      simp only [D,dite_eq_left hx] at ha
      exact ⟨hx,fy x hx,sideF x hx _,ha⟩
  · intro b hb x hx e
    simp only [I,D,dite_eq_left hb,dite_eq_left hx]
    exact hit (⟨z b,zy b hb⟩,⟨f x,fy x hx⟩) e.symm

theorem manyLists {A : Type} (D : Finset A) (R : A → p.B → g.V → Prop)
    (ls : ∀ a ∈ D, TwoLists p W U (R a) t) :
    TwoLists p W U (fun b x => ∃ a ∈ D, R a b x) (D.card*t) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul]
    exact weaken (emptyRelation _ _ _) (by simp)
  | @insert u D hu ih =>
    rw [Finset.card_insert_of_notMem hu,Nat.succ_mul]
    apply weaken (joint (ih fun a ha => ls _ (Finset.mem_insert_of_mem ha))
      (ls _ (Finset.mem_insert_self _ _)))
    rintro b _ x _ ⟨a,ha,e⟩
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact Or.inr e
    · exact Or.inl ⟨a,h,e⟩

/-- Lemma 10, final paragraph, after the rows have been partitioned by
blank slots and colours and (6) has been imposed. The number m counts
the filled slots of this part. -/
def BoundedSlots (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ m a E : ℕ, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),
    U ⊆ (s.p i).X → TwoLists (s.p i) W U (lost (s.p i) L) t →
    ∀ f : Fin m → (s.g i).V → (s.g i).V,
      (∀ j, ∀ x ∈ U, f j x ∈ (s.p i).X) →
      (∀ j, ∀ x ∈ U, ∀ y ∈ U, ¬ (s.g i).G.Adj (f j x) (f j y)) →
      (∀ j l, ∀ b ∈ W, χ (s.g i).G
        {x | x ∈ U ∧ (s.g i).G.Adj (f j x) ((s.p i).pos (b,l))} ≤ a) →
      (∀ x ∈ U, (s.p i).ρ {b | b ∈ W ∩ good (s.p i) L x ∧
        ∀ j, b ∉ (s.p i).support (f j x)} ≤ E) →
      (s.p i).κ W U ≤ n

theorem boundedSlots (norm : Normal T k F β) (lists : ∀ a, BipartiteLists T a)
    (bd : BoundedDescriptions s) (L : Finset (Fin r)) (t : ℕ) : BoundedSlots s L t := by
  intro m a E
  obtain ⟨c,ap⟩ := lists (max a σ)
  let D : Finset (Fin m × Fin r) := Finset.univ
  obtain ⟨n,hn⟩ := bd (t+D.card*c) E
  refine ⟨n,?_⟩
  intro i W U sub ls f fs ind lim rem
  let R := fun (z : Fin m × Fin r) b x =>
    (s.g i).G.Adj (f z.1 x) ((s.p i).pos (b,z.2))
  have sets : ∀ z ∈ D, TwoLists (s.p i) W U (R z) c := fun z _ =>
    oneSlot norm (s.member i) ap sub (s.reg i) z.2 (f z.1) (fs z.1) (ind z.1) (lim z.1 z.2)
  apply hn i W U sub _ (joint ls (manyLists D R sets))
  intro x hx
  refine le_trans ((s.p i).mono ?_) (rem x hx)
  intro b hb
  refine ⟨⟨hb.1.1,Classical.byContradiction fun hg =>
    hb.2 (Or.inl ⟨hb.1.2,hg⟩)⟩,?_⟩
  rintro j ⟨l,e⟩
  exact hb.2 (Or.inr ⟨(j,l),Finset.mem_univ _,e⟩)

/- The data still needed after the selection of good positions. -/
structure PendingHigh (q : FailedC F d (h+2) r σ K w)
    (L : Finset (Fin r)) (t M n v b : ℕ) where
  j : ℕ
  m : ℕ
  rounds : r*2*d^(h+2) ≤ m
  W : Set (q.p j).B
  U : Set (q.g j).V
  sub : U ⊆ (q.p j).X
  stage : TwoLists (q.p j) W U (lost (q.p j) L) t
  A : Type
  J : (q.p j).B → Finset A
  label : (q.p j).B → Fin m → Fin r × Bool
  uses : ∀ u ∈ W, ∀ l, (label u l).1 ∈ L
  width : ∀ u, (J u).card ≤ v
  names : ∀ u ∈ W, (J u).Nonempty
  traces : ∀ a, (q.p j).κ {u | u ∈ W ∧ a ∈ J u} U ≤ v
  large : Fintype.card (ChoiceLabel r m)*(n+b) < (q.p j).κ W U
  assemble : ∀ W' ⊆ W, ∀ Y ⊆ U, ∀ (z : Fin r × Bool) (D : Finset (Fin m)),
    d^(h+2) ≤ D.card → Homogeneous (q.p j) label W' z D →
    ∀ top : TopPools (q.p j) Y W' z.1 J d h M,
      ∃ u m, ∃ a : RoundData (q.p j) u m K, a.position = z.1 ∧ a.top = top.top ∧
        a.Kinds ∧ Nonempty (a.Template d (h+2)) ∧
        ∀ l l', a.leaf l → ∀ b ∈ a.pool (a.owner l), ∀ c ∈ a.pool (a.owner l'),
          ¬ (q.g j).G.Adj (a.value l b) (a.value l' c)

theorem prepareHigh {q : FailedC F d (h+2) r σ K w} {L : Finset (Fin r)}
    {M n b : ℕ} (hd : 2 ≤ d) (bound : GoodBounds q L t v n b)
    (a : PendingHigh q L t M n v b) : Nonempty (HighSurvivors q M n) := by
  refine ⟨⟨a.j,a.m,a.rounds,a.W,a.U,a.sub,a.A,a.J,a.label,b,a.large,?_,a.assemble⟩⟩
  intro W' sub z D card same
  rcases W'.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · exact ((q.p a.j).kappa_rows _ _).trans (by simp [chi_zero])
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos (by omega : 0 < d) _) card)
  have ok := a.uses u (sub hu) l
  rw [same _ hu _ hl] at ok
  refine bound a.j W' a.U a.sub (restrictLists a.stage sub (Set.Subset.refl _)) z.1 ok
    a.J a.width (fun u hu => a.names _ (sub hu)) ?_
  intro x
  exact le_trans ((q.p a.j).kappa_mono
    (show {u | u ∈ W' ∧ x ∈ a.J u} ⊆ {u | u ∈ a.W ∧ x ∈ a.J u}
      from fun u hu => ⟨sub hu.1,hu.2⟩) (Set.Subset.refl _)) (a.traces x)

structure BeforeSelection (F : Graph → Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      Rich s Finset.univ 0 → GoodEscape s Finset.univ 0 → BoundedSlots s Finset.univ 0 →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∀ L t, GoodSet s L t → BoundedSlots s L t →
        ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b)

theorem recordsFromSelection (norm : Normal T k F β) (lists : ∀ a, BipartiteLists T a)
    (pending : BeforeSelection F k) : RecordConstruction F k := by
  constructor
  · intro d hd r hr σ K w s esc v c
    have bd := boundedDescriptions s norm.hereditary v hd hr
    exact pending.low d hd r hr σ K w s esc v c (richInitial s) (goodEscape s bd _ _)
      (boundedSlots s norm lists bd _ _)
  · intro h d hd r hr σ K w s esc ver ver' c c'
    have bd := boundedDescriptions s norm.hereditary ver hd hr
    obtain ⟨L,t,good⟩ := chooseGood s bd
    obtain ⟨M,req⟩ := pending.high h d hd r hr σ K w s esc ver ver' c c' L t good
      (boundedSlots s norm lists bd _ _)
    refine ⟨M,?_⟩
    intro n
    obtain ⟨v,req'⟩ := req n
    obtain ⟨b,hb⟩ := good.bound v n
    exact (req' b).elim (prepareHigh hd hb)
end
end Positions
end GS

/-! ### Upstream module `GSProof/Representative.lean` -/

namespace GS
namespace Positions

open _root_.SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section

variable {g : Graph} {r d h k σ K m t c E : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
    {F : Graph → Prop} {Z : Type} {T : SimpleGraph Z} {β : ℕ → ℕ}

variable (s : FailedC F d h r σ K w)

/-- Lemma 10 in uniform threshold form. -/
def Lemma10 (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ m c E : ℕ, ∀ P : ∀ i, Set (s.p i).B → Set (s.g i).V → Prop,
    (∀ i W U, P i W U → ∀ D ⊆ W, ∀ V ⊆ U, P i D V) →
    (∀ n, ∃ i W U, P i W U ∧ U ⊆ (s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t ∧ n < (s.p i).κ W U) →
    ∃ b, ∀ n, ∃ i W U, P i W U ∧ U ⊆ (s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t ∧ n < (s.p i).κ W U ∧
      ∀ W' ⊆ W, ∀ U' ⊆ U, ∀ D ⊆ W', ∀ V ⊆ U', ∀ A : (s.g i).V → Set (s.g i).V,
        (∀ x ∈ V, A x ⊆ U' ∧ (A x).ncard ≤ m) →
        χ (s.g i).G {y | ∃ x ∈ V, y ∈ A x} ≤ c →
        (∀ x ∈ V, (s.p i).ρ {b | b ∈ D ∩ good (s.p i) L x ∧
          ∀ y ∈ A x, b ∉ (s.p i).support y} ≤ E) →
        (s.p i).κ D V ≤ b

namespace Rep

structure Offer (p : Blocks g r) (W : Set p.B) (U : Set g.V) (L : Finset (Fin r))
    (m E : ℕ) (J : Finset (Fin m × Fin r)) (a : ℕ) where
  D : Set p.B
  V : Set g.V
  f : Fin m → g.V → g.V
  sw : D ⊆ W
  su : V ⊆ U
  rows : ∀ j, ∀ x ∈ V, f j x ∈ U ∧ f j x ∉ V
  share : ∀ j, ∀ x ∈ V, ∃ b ∈ p.support x, b ∈ p.support (f j x)
  ind : ∀ j, ∀ x ∈ V, ∀ y ∈ V, ¬ g.G.Adj (f j x) (f j y)
  err : ∀ x ∈ V, p.ρ {b | b ∈ D ∩ good p L x ∧ ∀ j, b ∉ p.support (f j x)} ≤ E
  cost : ∀ z ∈ J, ∀ b ∈ D, χ g.G {x | x ∈ V ∧ g.G.Adj (f z.1 x) (p.pos (b,z.2))} ≤ a

variable {W : Set p.B} {U : Set g.V} {L : Finset (Fin r)}
  {J : Finset (Fin m × Fin r)} {a : ℕ}

def Offer.extend (o : Offer p W U L m E J a) {W' : Set p.B} {U' : Set g.V}
    (dw : W ⊆ W') (du : U ⊆ U') : Offer p W' U' L m E J a :=
  {o with
    sw := o.sw.trans dw
    su := o.su.trans du
    rows := fun j x hx => ⟨du (o.rows j x hx).1,(o.rows j x hx).2⟩}

structure Input (s : FailedC F d h r σ K w) where
  i : ℕ
  W : Set (s.p i).B
  U : Set (s.g i).V

namespace Input
variable {s}
inductive Smaller : Input s → Input s → Prop
  | sub {i W U D V} (dw : D ⊆ W) (vu : V ⊆ U) :
    Smaller ⟨i,D,V⟩ ⟨i,W,U⟩

instance : Preorder (Input s) where
  le := Smaller
  le_refl x := .sub (Set.Subset.refl _) (Set.Subset.refl _)
  le_trans := by
    intro x y z h h'
    cases h with | sub a b =>
      cases h' with | sub c d => exact .sub (a.trans c) (b.trans d)

def size (x : Input s) := (s.p x.i).κ x.W x.U

def out (L : Finset (Fin r)) (E : ℕ) (J : Finset (Fin m × Fin r)) (x : Input s) (a : ℕ) :=
  sSup {n : ℕ | ∃ o : Offer (s.p x.i) x.W x.U L m E J a, n = (s.p x.i).κ o.D o.V}

theorem exceeds {x : Input s} {n : ℕ} : n < out L E J x a ↔
    ∃ o : Offer (s.p x.i) x.W x.U L m E J a, n < (s.p x.i).κ o.D o.V := by
  unfold out
  constructor
  · intro h; by_contra! bad
    apply h.not_ge; apply csSup_le'; rintro _ ⟨o,rfl⟩; exact bad o
  · rintro ⟨o,h⟩
    apply lt_of_lt_of_le h
    refine le_csSup (s := {n : ℕ | ∃ o : Offer (s.p x.i) x.W x.U L m E J a,
      n = (s.p x.i).κ o.D o.V}) ?_ ⟨o,rfl⟩
    refine ⟨x.size,?_⟩
    rintro _ ⟨q,rfl⟩
    exact (s.p _).kappa_mono q.sw q.su

theorem out_mono (L : Finset (Fin r)) (E : ℕ) (J : Finset (Fin m × Fin r))
    {x y : Input s} (h : x ≤ y) (a : ℕ) : out L E J x a ≤ out L E J y a := by
  rcases y with ⟨i,W,U⟩
  cases h with
  | sub dw du =>
    by_contra! bad
    obtain ⟨o,gt⟩ := exceeds.mp bad
    exact (lt_irrefl _ ((exceeds (x := ⟨i,W,U⟩) (s := s) (J:=J) (a:=a) (L:=L) (E:=E)).mpr ⟨o.extend dw du,gt⟩))

end Input

def host (p : Blocks g r) (i : Fin r) := p.X ∪ Set.range (fun b => p.pos (b,i))

def col (p : Blocks g r) (i : Fin r) (b : p.B) : host p i := ⟨p.pos (b,i),Or.inr ⟨b,rfl⟩⟩

def pulled (p : Blocks g r) (i : Fin r) (D : Set p.B) (Q : Set (host p i)) :=
  {b | b ∈ D ∧ col p i b ∈ Q}

def chosen (p : Blocks g r) (i : Fin r) (V : Set g.V) (f : g.V → g.V)
    (Q : Set (host p i)) := {x | x ∈ V ∧ ∃ y ∈ Q, y.val = f x}

def Offer.row (o : Offer p W U L m E J a) (sub : U ⊆ p.X)
    (z : Fin m × Fin r) (x : o.V) : host p z.2 :=
  ⟨o.f z.1 x.val,Or.inl (sub (o.rows _ _ x.property).1)⟩

def Offer.toPair (o : Offer p W U L m E J a) (sub : U ⊆ p.X)
    (z : Fin m × Fin r) : Pair (g.sub (host p z.2)).G where
  C := Set.range (o.row sub z)
  D := col p z.2 '' o.D
  mu Q Z := p.κ (pulled p z.2 o.D Z) (chosen p z.2 o.V (o.f z.1) Q)
  empty Z := by
    refine Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans
      ((chi_mono _ (U := ∅) ?_).trans (chi_zero _).le))
    rintro x ⟨⟨_,y,hy,_⟩,_⟩
    exact False.elim hy
  empty' Q := by
    refine Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans
      ((chi_mono _ (U := ∅) ?_).trans (chi_zero _).le))
    rintro x ⟨_,b,⟨_,hb⟩,_⟩
    exact False.elim hb
  mono hq hz := by
    refine p.kappa_mono (fun _ h => ⟨h.1,hz h.2⟩) ?_
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (p.kappa_mono ?_ (Set.Subset.refl _)) (p.kappa_subadd _ _ _)
    exact fun b hb => hb.2.imp (fun h => ⟨hb.1,h⟩) (fun h => ⟨hb.1,h⟩)
  sub' A B Z := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨b,_,eq⟩
    have mem := sub (o.rows z.1 x.val x.property).1
    exact p.outside _ ((congrArg Subtype.val eq).symm ▸
      (show (o.row sub z x).val ∈ p.X from mem))
  indep := by
    apply (g.sub (host p z.2)).G.isIndepSet_iff.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact o.ind _ _ x.property _ y.property

theorem Offer.mass (o : Offer p W U L m E J a) (sub : U ⊆ p.X) (z : Fin m × Fin r) :
    p.κ o.D o.V ≤ (o.toPair sub z).total :=
  p.kappa_mono (fun b hb => ⟨hb,b,hb,rfl⟩)
    (fun x hx => ⟨hx,o.row sub z ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩)

def visible (p : Blocks g r) (i : Fin r) (y : host p i) :=
  {x | x ∈ p.X ∧ ∃ b ∈ p.support x, Near (g.sub (host p i)).G y (col p i b)}

theorem visible_cost (reg : p.Regular σ w) (i : Fin r) (y : host p i) :
    χ g.G (visible p i y) ≤ σ := by
  rcases y with ⟨y,h|⟨b,rfl⟩⟩
  · refine le_trans (chi_mono _ ?_) (reg.1 y h)
    rintro x ⟨hx,b,hb,hit⟩
    refine ⟨hx,b,⟨i,?_⟩,hb⟩
    rcases hit with e|e
    · exact (p.outside (b,i) ((show y = p.pos (b,i) from congrArg Subtype.val e) ▸ h)).elim
    exact e
  rcases (visible p i ⟨_,Or.inr ⟨b,rfl⟩⟩).eq_empty_or_nonempty with emp|⟨x,hx⟩
  · rw [emp,chi_zero]; exact Nat.zero_le _
  have block : ∀ z ∈ visible p i ⟨_,Or.inr ⟨b,rfl⟩⟩, b ∈ p.support z := by
    rintro z ⟨_,c,hc,e|e⟩
    · have eq : b = c := congrArg Prod.fst (p.pos.injective (congrArg Subtype.val e))
      exact eq.symm ▸ hc
    exact (p.independent _ _ _ e).elim
  refine le_trans (chi_mono _ ?_) (reg.1 x hx.1)
  exact fun z hz => ⟨hz.1,b,block x hx,block z hz⟩

def world (reg : p.Regular σ w) (sub : U ⊆ p.X) (W : Set p.B) (L : Finset (Fin r))
    (E : ℕ) (J : Finset (Fin m × Fin r)) (a : ℕ) (z : Fin m × Fin r) :
    World (g.sub (host p z.2)).G σ where
  ok q := ∃ o : Offer p W U L m E J a,
    q.C ⊆ (o.toPair sub z).C ∧ q.D ⊆ (o.toPair sub z).D ∧
    ∀ Q Z, q.mu Q Z = (o.toPair sub z).mu Q Z
  trim := by
    rintro q ⟨o,hc,hd,hm⟩ Q Z hq hz
    exact ⟨o,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨o,hc,hd,hm⟩ y hy
    rw [hm]
    obtain ⟨v,rfl⟩ := hc hy
    refine le_trans (p.kappa_rows _ _ |>.trans (chi_mono _ ?_))
      (reg.1 _ (sub (o.rows z.1 v.val v.property).1))
    rintro x ⟨⟨hx,y,rfl,e⟩,_⟩
    obtain ⟨b,hb,hb'⟩ := o.share z.1 x hx
    exact ⟨sub (o.su hx),b,(show o.f z.1 x = o.f z.1 v.val from e.symm) ▸ hb',hb⟩
  cost := by
    rintro q ⟨o,hc,hd,hm⟩ D
    rw [hm]
    let := Fintype.ofFinite D
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_))
      ((chi_cover _ D.toFinset (visible p z.2) σ (fun y _ => visible_cost reg z.2 y)).trans
        (by simp))
    rintro x ⟨hx,b,hb,hxb⟩
    by_contra no
    apply hb.2.2
    intro y hy near
    exact no ⟨y,Set.mem_toFinset.mpr hy,sub (o.su hx.1),b,hxb,near⟩

theorem improve {z : Fin m × Fin r} {b n : ℕ} {sub : U ⊆ p.X}
    (q : Pair (g.sub (host p z.2)).G) (o : Offer p W U L m E J a)
    (hm : ∀ Q Z, q.mu Q Z = (o.toPair sub z).mu Q Z)
    (gt : max n b < q.total) (low : ∀ x ∈ q.D, q.value x ≤ b) :
    ∃ u : Offer p W U L m E (insert z J) (max b a), n < p.κ u.D u.V := by
  let D := pulled p z.2 o.D q.D
  let V := chosen p z.2 o.V (o.f z.1) q.C
  have size : max n b < p.κ D V := by
    unfold Pair.total at gt
    rw [hm] at gt; exact gt
  obtain ⟨Y,sy,big,heavy⟩ := (p.kappa_large _ _ _).mp size
  have inc : Y ⊆ o.V := fun _ h => (sy h).1
  refine ⟨⟨D,Y,o.f,fun _ h => o.sw h.1,inc.trans o.su,
    fun j x h => ⟨(o.rows j _ (inc h)).1,fun e => (o.rows j _ (inc h)).2 (inc e)⟩,
    fun j _ h => o.share j _ (inc h),
    fun j _ h _ h' => o.ind j _ (inc h) _ (inc h'),?_,?_⟩,?_⟩
  · intro x hx
    apply le_trans _ (o.err x (inc hx))
    exact p.mono (fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩)
  · intro j hj v hv
    rcases Finset.mem_insert.mp hj with rfl|hj
    · have val := low (col p j.2 v) hv.2
      unfold Pair.value at val
      rw [hm] at val
      have small : p.small D (chosen p j.2 o.V (o.f j.1) (q.atRow (col p j.2 v))) b :=
        (p.kappa_le _ _ _).mp val
      apply le_max_of_le_left
      refine le_trans (chi_mono _ ?_) small
      rintro x ⟨hx,e⟩
      obtain ⟨_,y,hy,eq⟩ := sy hx
      refine ⟨⟨inc hx,y,⟨hy,?_⟩,eq⟩,(le_max_right _ _).trans_lt (heavy x hx)⟩
      change g.G.Adj (p.pos (v,j.2)) y.val
      rw [eq]; exact e.symm
    refine le_max_of_le_right (le_trans (chi_mono _ ?_) (o.cost j hj v hv.1))
    exact fun _ h => ⟨inc h.1,h.2⟩
  · exact (p.kappa_large _ _ _).mpr ⟨Y,Set.Subset.refl _,(le_max_left _ _).trans_lt big,
      fun x hx => (le_max_left _ _).trans_lt (heavy x hx)⟩

open Input

variable {s}
variable (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)

include norm lemma6 in
theorem supply {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S, x.U ⊆ (s.p x.i).X)
    (un : Unavoidable size S (out L E J) a) (z : Fin m × Fin r) :
    ∃ b, ∀ n, ∃ x ∈ S, n < out L E (insert z J) x b := by
  let X := fun x : S => host (s.p x.val.i) z.2
  let G := fun x : S => (s.g x.val.i).sub (X x)
  have mem (x : S) : F (G x) := norm.hereditary _ (s.member x.val.i) _
  let v := fun x : S => world (s.reg x.val.i) (ok x.val x.property) x.val.W L E J a z
  have large : ∀ n, ∃ x : S, ∃ q, (v x).ok q ∧ n < q.total := by
    intro n
    obtain ⟨l,hl⟩ := un n
    obtain ⟨x,hx,gt⟩ := hs.1 l
    obtain ⟨o,ho⟩ := exceeds.mp (hl x hx gt)
    exact ⟨⟨x,hx⟩,o.toPair (ok x hx) z,⟨o,Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,
      ho.trans_le (o.mass _ _)⟩
  have ex : ∃ R : Shadow.System T σ, ((∀ i, (R.g i).G.cliqueNum ≤ k) ∧
      (Shadow.Conclusion R → ∃ b, ∀ n, ∃ x ∈ S, n < out L E (insert z J) x b)) := by
    refine ⟨⟨S,G,fun x => norm.free _ (mem x),v,large,?_⟩,
      (fun x => norm.clique _ (mem x)),?_⟩
    · intro t l
      obtain ⟨n,hn⟩ := un l
      refine ⟨n+t*(β 1+1),?_⟩
      rintro x q ⟨o,hc,hd,hm⟩ big B hb
      let p := s.p x.val.i
      let D := pulled p z.2 o.D q.D
      let V := chosen p z.2 o.V (o.f z.1) q.C
      let Y := {y | y ∈ V ∧ Far (s.g x.val.i).G (Subtype.val '' B) y}
      have sy : Y ⊆ x.val.U := fun _ hy => o.su hy.1.1
      have sd : D ⊆ x.val.W := fun _ h => o.sw h.1
      have ylarge : n < p.κ D Y := by
        let H := {y | ¬ Far (s.g x.val.i).G (Subtype.val '' B) y}
        have inc : V ⊆ Y ∪ H := fun y hy =>
          (em (Far _ (Subtype.val '' B) y)).imp_left (fun h => ⟨hy,h⟩)
        have cost : p.κ D H ≤ t*(β 1+1) := by
          refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ (Set.sep_subset _ _))) ?_
          exact (Layer.costFar norm (s.member x.val.i) _).trans
            (Nat.mul_le_mul_right _ ((Set.ncard_image_le (s := B) (f := Subtype.val)).trans hb))
        have bound : q.total ≤ p.κ D Y + t*(β 1+1) := by
          unfold Pair.total
          rw [hm]
          exact (p.kappa_mono (Set.Subset.refl D) inc).trans
            ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le_rfl cost))
        exact Nat.lt_of_add_lt_add_right (big.trans_le bound)
      let y : Input s := ⟨x.val.i,D,Y⟩
      have hy := hs.2 x.property (show y ≤ x.val from Input.Smaller.sub sd sy)
      obtain ⟨u,hu⟩ := exceeds.mp (hn y hy ylarge)
      let u' := u.extend sd sy
      refine ⟨u'.toPair (ok _ x.property) z,
        ⟨u',Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,
        hu.trans_le (u'.mass _ _),?_,?_,?_⟩
      · rintro _ ⟨b,hb,rfl⟩
        exact (u.sw hb).2
      · rintro _ ⟨b,rfl⟩
        have hy' := (u.rows z.1 b.val b.property).1
        constructor
        · intro h
          obtain ⟨w,eq⟩ := hc h
          have same : o.f z.1 w.val = u.f z.1 b.val := congrArg Subtype.val eq
          exact (o.rows _ _ w.property).2 (same.symm ▸ hy'.1.1)
        · exact fun t ht e => hy'.2 _ ⟨t,ht,rfl⟩ (e.imp (congrArg Subtype.val) id)
      · intro Z hz
        rw [hm]
        refine p.kappa_mono (fun b h => ⟨(u.sw h.1).1,h.2⟩) ?_
        exact fun _ h => (u.su h.1).1
    · rintro ⟨b,low⟩
      refine ⟨max b a,?_⟩
      intro n
      obtain ⟨x,q,⟨o,_,_,hm⟩,gt,hq⟩ := low (max n b)
      exact ⟨x.val,x.property,exceeds.mpr (improve q o hm gt hq)⟩
  obtain ⟨R,hr,final⟩ := ex
  exact final (lemma6 _ R hr)

include norm lemma6 in
theorem impose (J : Finset (Fin m × Fin r)) {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S, x.U ⊆ (s.p x.i).X)
    (un : Unavoidable size S (out L E (∅ : Finset (Fin m × Fin r))) 0) :
    ∃ R ⊆ S, LargeClosed size R ∧ ∃ b, Unavoidable size R (out L E J) b := by
  induction J using Finset.induction_on with
  | empty => exact ⟨S,Set.Subset.refl _,hs,0,un⟩
  | @insert i J _ ih =>
    obtain ⟨R,sub,hr,b,hb⟩ := ih
    let sz := fun x : R => size x.val
    have lift (D : Set R) (hd : LargeClosed sz D) :
        LargeClosed size (Subtype.val '' D) := by
      constructor
      · intro n
        obtain ⟨x,hx,h⟩ := hd.1 n
        exact ⟨x.val,⟨x,hx,rfl⟩,h⟩
      · rintro _ y ⟨x,hx,rfl⟩ hy
        exact ⟨⟨y,hr.2 x.property hy⟩,hd.2 hx hy,rfl⟩
    let out' := fun x : R => out L E (insert i J) x.val
    have give (D : Set R) (hd : LargeClosed sz D) :
        ∃ w, ∀ n, ∃ x ∈ D, n < out' x w := by
      have sub' : Subtype.val '' D ⊆ R := Set.image_subset_iff.mpr fun x _ => x.property
      have hu : Unavoidable size (Subtype.val '' D) (out L E J) b := by
        intro l
        obtain ⟨n,hn⟩ := hb l
        exact ⟨n,fun x hx => hn x (sub' hx)⟩
      obtain ⟨w,hw⟩ := supply norm lemma6 (lift D hd) (fun x hx => ok x (sub (sub' hx))) hu i
      refine ⟨w,?_⟩
      intro n
      obtain ⟨_,⟨x,hx,rfl⟩,gt⟩ := hw n
      exact ⟨x,hx,gt⟩
    obtain ⟨D,hd,w,hw⟩ := selection sz out'
      (fun {x y} h => out_mono L E (insert i J) (x:=x.val) (y:=y.val) h)
      (fun n => by obtain ⟨x,hx,gt⟩ := hr.1 n; exact ⟨⟨x,hx⟩,gt⟩) give
    refine ⟨Subtype.val '' D,Set.image_subset_iff.mpr (fun x _ => sub x.property),
      lift _ hd,w,?_⟩
    intro l
    obtain ⟨n,hn⟩ := hw l
    refine ⟨n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx

theorem impossible (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S, x.U ⊆ (s.p x.i).X)
    (ls : ∀ x ∈ S, TwoLists (s.p x.i) x.W x.U (lost (s.p x.i) L) t)
    (bd : BoundedSlots s L t)
    (un : Unavoidable size S (out L E (∅ : Finset (Fin m × Fin r))) 0) : False := by
  obtain ⟨R,sub,hr,b,hb⟩ := impose norm lemma6 Finset.univ hs ok un
  obtain ⟨n,hn⟩ := bd m b E
  obtain ⟨l,hl⟩ := hb n
  obtain ⟨x,hx,gt⟩ := hr.1 l
  obtain ⟨o,ho⟩ := exceeds.mp (hl x hx gt)
  exact ho.not_ge (hn x.i o.D o.V (o.su.trans (ok x (sub hx)))
    (restrictLists (ls x (sub hx)) o.sw o.su) o.f
    (fun j y h => ok x (sub hx) (o.rows j y h).1) o.ind
    (fun j l => o.cost (j,l) (Finset.mem_univ _)) o.err)

theorem rowsPartition {I : Type} [Fintype I] (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (label : g.V → I) (b : ℕ)
    (big : Fintype.card I*b < p.κ W U) :
    ∃ i : I, b < p.κ W {z | z ∈ U ∧ label z = i} := by
  by_contra! low
  let S := fun D : Finset I => {z | z ∈ U ∧ label z ∈ D}
  have bound (D : Finset I) : p.κ W (S D) ≤ D.card*b := by
    induction D using Finset.induction_on with
    | empty =>
      have e : S ∅ = ∅ := by ext; simp [S]
      rw [e]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert i D hi ih =>
      have inc : S (insert i D) ⊆ S D ∪ {z | z ∈ U ∧ label z = i} := by
        rintro z ⟨hz,hl⟩
        rcases Finset.mem_insert.mp hl with e|mem
        · exact Or.inr ⟨hz,e⟩
        · exact Or.inl ⟨hz,mem⟩
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact (p.kappa_mono (Set.Subset.refl _) inc).trans
        ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add ih (low i)))
  have e : S Finset.univ = U := by ext; simp [S]
  have h := bound Finset.univ
  rw [e,Finset.card_univ] at h
  exact big.not_ge h

theorem enumerate (V : Set g.V) (R : g.V → Set g.V)
    (bounds : ∀ x ∈ V, (R x).Nonempty ∧ (R x).ncard ≤ m) :
    ∃ f : Fin m → g.V → g.V, ∀ x ∈ V, (∀ j, f j x ∈ R x) ∧
      ∀ y ∈ R x, ∃ j, f j x = y := by
  have one (x : g.V) : ∃ f : Fin m → g.V, x ∈ V →
      (∀ j, f j ∈ R x) ∧ ∀ y ∈ R x, ∃ j, f j = y := by
    by_cases hx : x ∈ V
    · let := Fintype.ofFinite (R x)
      let : Nonempty (R x) := (bounds x hx).1.to_subtype
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (R x) ≤ Fintype.card (Fin m) by simpa using (bounds x hx).2)
      refine ⟨fun j => (Function.invFun e j).val,fun _ => ⟨fun j => (Function.invFun e j).property,?_⟩⟩
      intro y hy
      exact ⟨e ⟨y,hy⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨y,hy⟩)⟩
    exact ⟨fun _ => x,fun h => (hx h).elim⟩
  choose f hf using one
  exact ⟨fun j x => f x j,hf⟩

def Output (p : Blocks g r) (W : Set p.B) (U : Set g.V) (L : Finset (Fin r))
    (m c E n : ℕ) : Prop :=
  ∃ D ⊆ W, ∃ V ⊆ U, ∃ A : g.V → Set g.V,
    (∀ x ∈ V, A x ⊆ U ∧ (A x).ncard ≤ m) ∧
    χ g.G {y | ∃ x ∈ V, y ∈ A x} ≤ c ∧
    (∀ x ∈ V, p.ρ {b | b ∈ D ∩ good p L x ∧ ∀ y ∈ A x, b ∉ p.support y} ≤ E) ∧
    n < p.κ D V

theorem prep {l n : ℕ}
    (empty : ∀ D ⊆ W, ∀ V ⊆ U, (∀ x ∈ V, p.ρ (D ∩ good p L x) ≤ E) → p.κ D V ≤ l)
    (large : Output p W U L m c E (Fintype.card (Fin m → Fin (c+1))*n+(c+l))) :
    ∃ o : Offer p W U L m E ∅ 0, n < p.κ o.D o.V := by
  obtain ⟨D,sd,V,sv,A,card,color,err,big⟩ := large
  let H := {y | ∃ x ∈ V, y ∈ A x}
  let R := fun x => {y | y ∈ A x ∧ ∃ b ∈ p.support x, b ∈ p.support y}
  let N := {x | x ∈ V ∧ ¬ (R x).Nonempty}
  have small : p.κ D N ≤ l := by
    apply empty D sd N (fun _ h => sv h.1)
    intro x hx
    refine le_trans (p.mono ?_) (err x hx.1)
    intro b hb
    refine ⟨hb,?_⟩
    intro y hy by'
    obtain ⟨i,_,hi⟩ := hb.2
    exact hx.2 ⟨y,hy,b,⟨i,hi⟩,by'⟩
  let Y := {x | x ∈ V ∧ x ∉ H ∧ (R x).Nonempty}
  have inc : V ⊆ Y ∪ (H ∪ N) := by
    intro x hx
    by_cases h : x ∈ H
    · exact Or.inr (Or.inl h)
    by_cases a : (R x).Nonempty
    · exact Or.inl ⟨hx,h,a⟩
    exact Or.inr (Or.inr ⟨hx,a⟩)
  have cost : p.κ D (H ∪ N) ≤ c+l :=
    (p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add
      ((p.kappa_rows _ _).trans ((chi_mono _ (Set.sep_subset _ _)).trans color)) small)
  have gt := Nat.lt_of_add_lt_add_right (big.trans_le
    ((p.kappa_mono (Set.Subset.refl _) inc).trans ((p.kappa_subadd_rows _ _ _).trans
      (Nat.add_le_add le_rfl cost))))
  obtain ⟨f,hf⟩ := enumerate (g:=g) Y R (m:=m) (fun x hx =>
    ⟨hx.2.2,(Set.ncard_le_ncard (Set.sep_subset _ _)).trans (card x hx.1).2⟩)
  obtain ⟨clr,bound,proper⟩ := (chi_le _ _ _).mp color
  let label := fun x j => (⟨min (clr (f j x)) c, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (c+1))
  obtain ⟨pat,hpat⟩ := rowsPartition p D Y label n gt
  let Z := {x | x ∈ Y ∧ label x = pat}
  have inH (j) (x) (hx : x ∈ Z) : f j x ∈ H := ⟨x,hx.1.1,((hf x hx.1).1 j).1⟩
  have eq (j) (x) (hx : x ∈ Z) : clr (f j x) = (pat j).val := by
    rw [← hx.2]; exact (min_eq_left (bound _ (inH j x hx)).le).symm
  refine ⟨⟨D,Z,f,sd,fun _ h => sv h.1.1,
    fun j x h => ⟨(card x h.1.1).1 ((hf x h.1).1 j).1,fun e => e.1.2.1 (inH j x h)⟩,
    fun j x h => ((hf x h.1).1 j).2,
    fun j x hx y hy e => proper _ (inH j x hx) _ (inH j y hy) e
      ((eq j x hx).trans (eq j y hy).symm),?_,by simp⟩,hpat⟩
  intro x hx
  refine le_trans (p.mono ?_) (err x hx.1.1)
  intro b hb
  refine ⟨hb.1,?_⟩
  intro y hy mem
  obtain ⟨i,_,hi⟩ := hb.1.2
  obtain ⟨j,e⟩ := (hf _ hx.1).2 y ⟨hy,b,⟨i,hi⟩,mem⟩
  exact hb.2 j (e.symm ▸ mem)

end Rep

open Rep Rep.Input

theorem lemma10 (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    {L : Finset (Fin r)} {t : ℕ} (bd : BoundedSlots s L t) : Lemma10 s L t := by
  intro m c E P closed large
  let S := {x : Input s | P x.i x.W x.U ∧ x.U ⊆ (s.p x.i).X ∧
    TwoLists (s.p x.i) x.W x.U (lost (s.p x.i) L) t}
  have hs : LargeClosed size S := by
    constructor
    · intro n
      obtain ⟨i,W,U,hp,sub,ls,gt⟩ := large n
      exact ⟨⟨i,W,U⟩,⟨hp,sub,ls⟩,gt⟩
    · intro x y hx hy
      cases hy with
      | sub dw vu =>
        exact ⟨closed _ _ _ hx.1 _ dw _ vu,vu.trans hx.2.1,restrictLists hx.2.2 dw vu⟩
  have bound : ∃ b, ∀ n, ∃ x ∈ S, n < size x ∧
      ¬ Output (s.p x.i) x.W x.U L m c E b := by
    by_contra! bad
    apply impossible (m:=m) (E:=E) norm lemma6 hs (fun _ h => h.2.1) (fun _ h => h.2.2) bd
    intro n
    obtain ⟨l,hl⟩ := bd 0 0 E
    obtain ⟨j,hj⟩ := bad (Fintype.card (Fin m → Fin (c+1))*n+(c+l))
    refine ⟨j,?_⟩
    intro x hx big
    apply exceeds.mpr
    apply prep (l:=l) (c:=c) _ (hj x hx big)
    intro D sd V sv small
    let f : Fin 0 → (s.g x.i).V → (s.g x.i).V := Fin.elim0
    refine hl x.i D V (sv.trans hx.2.1) (restrictLists hx.2.2 sd sv) f
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
    intro y hy
    exact ((s.p x.i).mono (Set.sep_subset _ _)).trans (small y hy)
  obtain ⟨b,hb⟩ := bound
  refine ⟨b,?_⟩
  intro n
  obtain ⟨x,hx,big,no⟩ := hb n
  refine ⟨x.i,x.W,x.U,hx.1,hx.2.1,hx.2.2,big,?_⟩
  intro W' sw U' su D sd V sv A valid color err
  exact le_of_not_gt (fun gt => no ⟨D,sd.trans sw,V,sv.trans su,A,
    fun y hy => ⟨(valid y hy).1.trans su,(valid y hy).2⟩,color,err,gt⟩)

end
end Positions
end GS

/-! ### Upstream module `GSProof/Records.lean` -/

/-! Admissible sets and the record construction, Section 4. -/
namespace GS
namespace Records
open _root_.SimpleGraph Positions
open scoped Classical
noncomputable section

variable {g : Graph} {r d h σ K n b : ℕ} {p : Blocks g r}
  {W : Set p.B} {L : Finset (Fin r)} {U : Set g.V} {C : Finset g.V}

def seen (p : Blocks g r) (A : Finset g.V) :=
  {u | ∃ x ∈ A, u ∈ p.support x}

def touched (p : Blocks g r) (L : Finset (Fin r)) (C : Finset g.V) :=
  {u | ∃ z ∈ C, u ∈ good p L z}

def near (h : ℕ) (g : Graph) (C : Finset g.V) :=
  {x | 2 ≤ h ∧ ∃ z ∈ C, g.G.Adj x z}

def apart (h : ℕ) (g : Graph) (C : Finset g.V) : Prop :=
  2 ≤ h → ∀ z ∈ C, ∀ z' ∈ C, ¬ g.G.Adj z z'

/-- (10). Tests can use all rows in the domain, including candidates. -/
structure Admissible (p : Blocks g r) (h n K : ℕ) (U : Set g.V)
    (C : Finset g.V) : Prop where
  sub : ↑C ⊆ U
  ind : apart h g C
  test : ∀ A : Finset g.V, ↑A ⊆ U → A.card ≤ n →
    (C.filter fun z => p.ρ (p.support z \ seen p A) ≤ K).card ≤ n

def level (K n b j : ℕ) := K + (n-j)*b

def failsTest (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (n K b : ℕ) (A : Finset g.V) (z : g.V) :=
  p.ρ ((W ∩ good p L z) \ seen p A) ≤ level K n b A.card

/-- (11). The tests used to choose the maximal admissible class. -/
structure Strong (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) (C : Finset g.V) : Prop where
  sub : ↑C ⊆ U
  ind : apart h g C
  test : ∀ A : Finset g.V, ↑A ⊆ U → A.card ≤ n →
    (C.filter (failsTest p L W n K b A)).card ≤ A.card

theorem Strong.admissible (a : Strong p L W h n K b U C) : Admissible p h n K U C := by
  refine ⟨a.sub,a.ind,?_⟩
  intro A sub size
  refine le_trans (Finset.card_le_card ?_) ((a.test A sub size).trans size)
  intro z hz
  obtain ⟨hc,low⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hc,?_⟩
  apply le_trans _ (le_trans low (Nat.le_add_right _ _))
  apply p.mono
  rintro u ⟨⟨_,i,_,he⟩,ne⟩
  exact ⟨⟨i,he⟩,ne⟩

theorem maximal (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) :
    ∃ C, Strong p L W h n K b U C ∧
      ∀ x ∉ C, ¬ Strong p L W h n K b U (insert x C) := by
  let := Fintype.ofFinite g.V
  let D := Finset.univ.filter (Strong p L W h n K b U)
  have empty : ∅ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp,by simp [apart],by simp⟩
  obtain ⟨C,hc,hi⟩ := D.exists_max_image Finset.card ⟨_,empty⟩
  refine ⟨C,(Finset.mem_filter.mp hc).2,?_⟩
  intro x hx hs
  have le := hi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
  rw [Finset.card_insert_of_notMem hx] at le
  omega

theorem blocked (a : Strong p L W h n K b U C)
    {x : g.V} (hx : x ∈ U) (free : x ∉ near h g C)
    (no : ¬ Strong p L W h n K b U (insert x C)) :
    ∃ A : Finset g.V, ↑A ⊆ U ∧ A.card ≤ n ∧
      (C.filter (failsTest p L W n K b A)).card = A.card ∧ failsTest p L W n K b A x := by
  by_contra absent
  apply no
  constructor
  · rw [Finset.coe_insert]
    exact Set.insert_subset hx a.sub
  · intro hh z hz y hy
    rcases Finset.mem_insert.mp hz with rfl|hc <;> rcases Finset.mem_insert.mp hy with rfl|hc'
    · exact fun e => e.ne rfl
    · exact fun e => free ⟨hh,y,hc',e⟩
    · exact fun e => free ⟨hh,z,hc,e.symm⟩
    · exact a.ind hh z hc y hc'
  intro A sub size
  have le := a.test A sub size
  rw [Finset.filter_insert]
  split
  next hits =>
    have ne := fun eq => absent ⟨A,sub,size,eq,hits⟩
    exact (Finset.card_insert_le _ _).trans (lt_of_le_of_ne le ne)
  · exact le

def heavy (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B) (b : ℕ)
    (U : Set g.V) (C : Finset g.V) : Set g.V :=
  {y | y ∈ U ∧ b < p.ρ ((W ∩ touched p L C) ∩ p.support y)}

/-- Removing a light row from a saturated test would violate (11). -/
theorem onlyHeavy (a : Strong p L W h n K b U C)
    {A : Finset g.V} (sub : ↑A ⊆ U) (size : A.card ≤ n)
    (sat : (C.filter (failsTest p L W n K b A)).card = A.card) :
    ↑A ⊆ heavy p L W b U C := by
  intro y hy
  refine ⟨sub hy,?_⟩
  by_contra! low
  have small : (A.erase y).card < A.card := Finset.card_erase_lt_of_mem hy
  have le := a.test (A.erase y) (fun _ h => sub (Finset.mem_of_mem_erase h))
    (small.le.trans size)
  have add : level K n b (A.erase y).card = level K n b A.card + b := by
    have eq := Finset.card_erase_add_one hy
    unfold level
    rw [show n - (A.erase y).card = n - A.card + 1 by omega,Nat.succ_mul,Nat.add_assoc]
  refine small.not_ge (le_trans (le_trans sat.ge (Finset.card_le_card ?_)) le)
  intro z hz
  obtain ⟨hc,fz⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hc,?_⟩
  unfold failsTest
  rw [add]
  refine (p.mono ?_).trans ((p.subadd _ _).trans (Nat.add_le_add fz low))
  rintro u ⟨⟨hw,hg⟩,no⟩
  apply or_iff_not_imp_right.mpr
  refine fun hn => ⟨⟨hw,hg⟩,?_⟩
  rintro ⟨x,hx,e⟩
  by_cases eq : x = y
  · subst x
    exact hn ⟨⟨hw,z,hc,hg⟩,e⟩
  exact no ⟨x,Finset.mem_erase.mpr ⟨eq,hx⟩,e⟩

/-- The neighbourhood bound in Claim 12, with the height-one case
expressed by the empty exceptional set. -/
def Clean (p : Blocks g r) (h n K : ℕ) (U : Set g.V) (a : ℕ) :=
  ∀ Y ⊆ U, ∀ C, Admissible p h n K Y C → χ g.G (Y ∩ near h g C) ≤ a

theorem cleanOne (p : Blocks g r) (n K : ℕ) (U : Set g.V) : Clean p 1 n K U 0 := by
  intro Y _ C _
  simp [near,chi_zero]

def Scarce (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) :=
  ∀ Y ⊆ U, ∀ C, Admissible p h n K Y C → p.κ (W ∩ touched p L C) Y ≤ b

theorem representatives {a : ℕ} (clean : Clean p h n K U a)
    (poor : Scarce p L W h n K b U)
    (many : ∀ x ∈ U, b < p.ρ (W ∩ good p L x)) :
    ∃ V ⊆ U, χ g.G (U \ V) ≤ b+a ∧
    ∃ A : g.V → Set g.V, (∀ x ∈ V, A x ⊆ U ∧ (A x).ncard ≤ n) ∧
      χ g.G {y | ∃ x ∈ V, y ∈ A x} ≤ b ∧
      (∀ x ∈ V, p.ρ {u | u ∈ W ∩ good p L x ∧ ∀ y ∈ A x, u ∉ p.support y} ≤ level K n b 0) := by
  obtain ⟨C,st,mx⟩ := maximal p L W h n K b U
  let H := heavy p L W b U C
  have small : χ g.G H ≤ b :=
    (p.kappa_le _ _ _).mp (poor U (Set.Subset.refl _) C st.admissible)
  have inc : ↑C ⊆ H := by
    intro x hx
    have hu := st.sub hx
    refine ⟨hu,(many x hu).trans_le (p.mono ?_)⟩
    rintro u ⟨hw,j,hj,e⟩
    exact ⟨⟨hw,x,hx,j,hj,e⟩,j,e⟩
  let V := U \ (H ∪ near h g C)
  have aux (x : g.V) : ∃ A : Finset g.V, x ∈ V →
      ↑A ⊆ H ∧ A.card ≤ n ∧ failsTest p L W n K b A x := by
    by_cases hx : x ∈ V
    · have no : x ∉ C := fun he => hx.2 (Or.inl (inc he))
      obtain ⟨A,sub,size,sat,f⟩ := blocked st hx.1 (fun he => hx.2 (Or.inr he)) (mx x no)
      exact ⟨A,fun _ => ⟨onlyHeavy st sub size sat,size,f⟩⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose A ha using aux
  refine ⟨V,Set.sdiff_subset,?_,fun x => ↑(A x),?_,?_,?_⟩
  · refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add small (clean U (Set.Subset.refl _) C st.admissible)))
    rintro x ⟨hx,no⟩
    exact or_iff_not_imp_left.mpr fun hn => ⟨hx,Classical.byContradiction fun hn' =>
      no ⟨hx,fun h => h.elim hn hn'⟩⟩
  · intro x hx
    exact ⟨fun y hy => ((ha x hx).1 hy).1,by simpa using (ha x hx).2.1⟩
  · refine (chi_mono _ ?_).trans small
    rintro y ⟨x,hx,hy⟩
    exact (ha x hx).1 hy
  · intro x hx
    have he := (ha x hx).2.2
    unfold failsTest at he
    refine (p.mono ?_).trans (he.trans ?_)
    · rintro u ⟨hu,ne⟩
      exact ⟨hu,fun ⟨y,hy,e⟩ => ne y hy e⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

variable {F : Graph → Prop} {w : ℕ → ℕ} {t : ℕ} {s : FailedC F d h r σ K w}

/-- Claim 13. A uniform threshold gives a class at every requested
fixed value of κ. At height one the cleanliness premise is automatic. -/
theorem claim13 (rep : Lemma10 s L t) (escape : GoodEscape s L t)
    (n K' b a : ℕ) :
    ∃ N, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
      TwoLists (s.p i) W U (lost (s.p i) L) t →
      Clean (s.p i) h n K' U a → N < (s.p i).κ W U →
      ∃ Y ⊆ U, ∃ C, Admissible (s.p i) h n K' Y C ∧
        b < (s.p i).κ (W ∩ touched (s.p i) L C) Y := by
  let P := fun i (W : Set (s.p i).B) U =>
    Clean (s.p i) h n K' U a ∧ Scarce (s.p i) L W h n K' b U
  have closed : ∀ i W U, P i W U → ∀ D ⊆ W, ∀ Y ⊆ U, P i D Y := by
    intro i W U hp D hD Y hY
    exact ⟨fun Z hZ => hp.1 Z (hZ.trans hY),fun Z hZ C adm =>
      ((s.p i).kappa_mono (Set.inter_subset_inter hD (Set.Subset.refl _)) (Set.Subset.refl _)).trans
        (hp.2 Z (hZ.trans hY) C adm)⟩
  by_contra! bad
  have large : ∀ n, ∃ i W U, P i W U ∧ U ⊆ (s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t ∧ n < (s.p i).κ W U := by
    intro N
    obtain ⟨i,W,U,sub,ls,cl,big,hpoor⟩ := bad N
    exact ⟨i,W,U,⟨cl,hpoor⟩,sub,ls,big⟩
  obtain ⟨c,pick⟩ := rep n b (level K' n b 0) P closed large
  obtain ⟨e,esc⟩ := escape 0 b
  obtain ⟨i,W,U,hp,sub,ls,big,bound⟩ := pick (c+(b+a)+e)
  obtain ⟨Z,hZ,hχ,hρ⟩ := ((s.p i).kappa_large W U _).mp big
  let Y := {x | x ∈ Z ∧ b < (s.p i).ρ (W ∩ good (s.p i) L x)}
  have sy : Y ⊆ U := fun _ hy => hZ hy.1
  have loss : χ (s.g i).G (Z \ Y) ≤ e := by
    have aux := esc i W Z (hZ.trans sub) (Positions.restrictLists ls (Set.Subset.refl _) hZ)
      (fun x hx => lt_of_le_of_lt (Nat.le_add_left _ _) (hρ x hx))
      (fun _ => (∅ : Finset Empty)) (by simp) (by simp)
    refine (chi_mono _ ?_).trans aux
    rintro x ⟨hx,no⟩
    refine ⟨hx,∅,by simp,?_⟩
    have le : (s.p i).ρ (W ∩ good (s.p i) L x) ≤ b := le_of_not_gt fun h => no ⟨hx,h⟩
    refine ((s.p i).mono ?_).trans le
    exact fun _ hb => hb.1
  have py := closed i W U hp W (Set.Subset.refl _) Y sy
  obtain ⟨V,hV,del,A,ha,small,err⟩ := representatives py.1 py.2 (fun x hx => hx.2)
  have lo := bound W (Set.Subset.refl _) Y sy W (Set.Subset.refl _) V hV A ha small err
  have gt : c < χ (s.g i).G V := by
    by_contra! lt
    refine hχ.not_ge ((chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add ((chi_union _ _ _).trans (Nat.add_le_add lt del)) loss)))
    intro x hx
    by_cases hy : x ∈ Y
    · exact Or.inl ((em (x ∈ V)).imp_right fun h => ⟨hy,h⟩)
    · exact Or.inr ⟨hx,hy⟩
  exact lo.not_gt (((s.p i).kappa_large _ _ _).mpr
    ⟨V,Set.Subset.refl _,gt,fun x hx =>
      lt_of_le_of_lt (by omega) (hρ _ (hV hx).1)⟩)

/-- Finite sampling by exchanging a single coordinate. Each test forbids
at most n values conditional on the other coordinates. -/
theorem sample {I : Type} [Fintype I] (P : I → Type) [DecidableEq I] [∀ i, Fintype (P i)]
    (bad : ∀ i, (∀ j, P j) → Finset (P i))
    (stable : ∀ i f v, bad i (Function.update f i v) = bad i f)
    (few : ∀ i f, (bad i f).card ≤ n)
    (big : ∀ i, Fintype.card I * n < Fintype.card (P i)) :
    ∃ f : ∀ j, P j, ∀ i, f i ∉ bad i f := by
  let X := ∀ j, P j
  have pt : ∀ i, Nonempty (P i) := fun i => Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (big i))
  let nx : Nonempty X := ⟨fun i => Classical.choice (pt i)⟩
  let D := fun i => Finset.univ.filter fun f : X => f i ∈ bad i f
  have count (i : I) : (D i).card * Fintype.card (P i) ≤ Fintype.card X * n := by
    let sw := fun y : X × P i => (Function.update y.1 i y.2,y.1 i)
    have inv : Function.Involutive sw := by
      intro y
      simp [sw,Function.update_idem]
    let B := fun f : X => ({f} : Finset X) ×ˢ bad i f
    rw [← Finset.card_univ,← Finset.card_product]
    refine (Finset.card_le_card_of_injOn (t := Finset.univ.biUnion B) sw ?_
      inv.injective.injOn).trans ?_
    · rintro ⟨f,v⟩ h
      obtain ⟨hf,_⟩ := Finset.mem_product.mp h
      refine Finset.mem_biUnion.mpr ⟨Function.update f i v,Finset.mem_univ _,?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        by rw [stable]; exact (Finset.mem_filter.mp hf).2⟩
    · rw [← Finset.card_univ]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun f _ => by simpa [B] using few i f
  by_contra! no
  have nonempty : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨i,_⟩ := no (Classical.choice nx)
    exact ⟨i,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => (D i).card) nonempty
  have all : (Finset.univ : Finset X) ⊆ Finset.univ.biUnion D := by
    intro f _
    obtain ⟨j,hj⟩ := no f
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have le : Fintype.card X ≤ Fintype.card I * (D i).card := by
    simpa only [Finset.card_univ] using ((Finset.card_le_card all).trans
      (Finset.card_biUnion_le_card_mul _ _ _ hi))
  have pos : 0 < (D i).card :=
    Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := X)).trans_le le)
  have lt := Nat.mul_lt_mul_of_pos_left (big i) pos
  have eq : (D i).card * (Fintype.card I * n) = Fintype.card I * (D i).card * n := by
    rw [← Nat.mul_assoc,Nat.mul_comm (D i).card]
  rw [eq] at lt
  exact lt.not_ge ((count i).trans (Nat.mul_le_mul_right _ le))

/-- Sampling consequence of (10), for arbitrary prescribed pools. -/
theorem Admissible.samplePrivate {m : ℕ} (a : Admissible p h n K U C)
    (P : Fin m → Finset g.V) (inside : ∀ i, P i ⊆ C)
    (A : Finset g.V) (sub : ↑A ⊆ U) (size : A.card + m ≤ n)
    (big : ∀ i, m*n < (P i).card) :
    ∃ f : Fin m → g.V, (∀ i, f i ∈ P i) ∧ Function.Injective f ∧
      ∀ i, K < p.ρ (p.support (f i) \ seen p (A ∪ (Finset.univ.erase i).image f)) := by
  let X := ∀ i, ↥(P i)
  let val := fun (f : X) i => (f i).val
  let test := fun (i : Fin m) f => A ∪ (Finset.univ.erase i).image (val f)
  let bad := fun (i : Fin m) (f : X) =>
    Finset.univ.filter fun z : P i => p.ρ (p.support z.val \ seen p (test i f)) ≤ K
  have aux (i : Fin m) (f : X) (v : P i) : bad i (Function.update f i v) = bad i f := by
    have eq : test i (Function.update f i v) = test i f := by
      unfold test
      apply congrArg (fun D => A ∪ D)
      apply Finset.image_congr
      intro j hj
      simp only [val,Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [bad,eq]
  have few (i : Fin m) (f : X) : (bad i f).card ≤ n := by
    have st : ↑(test i f) ⊆ U := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact sub hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact a.sub (inside j (f j).property)
    have sz : (test i f).card ≤ n :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add_left
        (Finset.card_image_le.trans (by simp)) _).trans size)
    refine (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
      (a.test _ st sz)
    intro z hz
    exact Finset.mem_filter.mpr ⟨inside _ z.property,(Finset.mem_filter.mp hz).2⟩
  obtain ⟨f,hf⟩ := sample (fun i => ↥(P i)) bad aux few (fun i => by simpa using big i)
  have gt (i : Fin m) : K < p.ρ (p.support (val f i) \ seen p (test i f)) :=
    lt_of_not_ge fun le => hf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩)
  refine ⟨val f,fun i => (f i).property,?_,gt⟩
  intro i j e
  by_contra ne
  have no : p.support (val f i) \ seen p (test i f) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro u ⟨hu,hn⟩
    exact hn ⟨val f i,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩,e.symm⟩),hu⟩
  exact (gt i).not_ge ((p.card _).trans (by rw [no,Set.ncard_empty]; omega))

variable {k : ℕ}

theorem inducedStar (u : p.B) (l : Fin r) (f : Fin d → g.V)
    (inj : Function.Injective f) (sub : ∀ i, f i ∈ p.X)
    (edge : ∀ i, g.G.Adj (f i) (p.pos (u,l)))
    (ind : ∀ i j, ¬ g.G.Adj (f i) (f j))
    (priv : ∀ i, K < p.ρ (p.kept (Set.range f) (f i))) :
    p.Result d 1 K := by
  let Y : Addr d 1 → g.V := fun a => a.val.head?.elim (p.pos (u,l)) f
  have fi : Function.Injective Y := by
    intro a b e
    rcases heightOneCases a with rfl|⟨i,rfl⟩ <;> rcases heightOneCases b with rfl|⟨j,rfl⟩
    · rfl
    · exact ((edge j).ne e.symm).elim
    · exact ((edge i).ne e).elim
    · exact congrArg tip (inj e)
  have fa : ∀ {a b}, g.G.Adj (Y a) (Y b) ↔ (Full d 1).Adj a b := by
    intro a b
    rcases heightOneCases a with rfl|⟨i,rfl⟩ <;> rcases heightOneCases b with rfl|⟨j,rfl⟩
    · simp
    · exact iff_of_true (edge j).symm (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (edge i) (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (ind i j) (by simp [Full,tip])
  refine ⟨l,⟨⟨Y,fi⟩,fa⟩,?_,?_⟩
  · intro x
    rcases heightOneCases x with rfl|⟨i,rfl⟩
    · exact Or.inr ⟨u,rfl⟩
    · exact Or.inl (sub i)
  intro x hx
  rcases heightOneCases x with rfl|⟨i,rfl⟩
  · simp [root] at hx
  refine ⟨sub i,(priv i).trans_le (p.mono ?_)⟩
  rintro b ⟨hb,no⟩
  refine ⟨hb,?_⟩
  rintro y ⟨⟨z,rfl⟩,hz⟩ ne
  rcases heightOneCases z with rfl|⟨j,rfl⟩
  · exact (p.outside _ hz).elim
  · exact no (f j) ⟨j,rfl⟩ ne

/-- The height-one bound after (10). Independent sampling avoids
the hypergraph Ramsey argument and yields a polynomial bound in n. -/
theorem fewAt (clique : g.G.cliqueNum ≤ k) (fail : ¬ p.Result (d+1) 1 K)
    (adm : Admissible p 1 n K U C) (sub : U ⊆ p.X) (enough : (k+d).choose k ≤ n)
    (u : p.B) (l : Fin r) :
    (C.filter fun z => g.G.Adj z (p.pos (u,l))).card ≤ (k+d).choose k * n := by
  by_contra! gt
  let m := (k+d).choose k
  let P := C.filter fun z => g.G.Adj z (p.pos (u,l))
  obtain ⟨f,hf,inj,priv⟩ := adm.samplePrivate (m := m) (fun _ => P)
    (fun _ => Finset.filter_subset _ _) ∅ (by simp) (by simpa using enough) (fun _ => gt)
  let S := Finset.univ.image f
  have size : S.card = m := by simp [S,Finset.card_image_of_injective _ inj]
  rcases ramsey g.G S k d (by rw [size]) with ⟨A,_,hc⟩|⟨A,hA,hc,ind⟩
  · exact ((clique_iff _ _).mp clique) A hc
  let e : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using hc)
  have all (i : Fin (d+1)) : ∃ j, f j = (e.symm i).val := by
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (hA (e.symm i).property)
    exact ⟨j,eq⟩
  choose row eq using all
  apply fail
  apply inducedStar u l (fun i => f (row i))
  · intro i j he
    dsimp only at he
    rw [eq,eq] at he
    exact e.symm.injective (Subtype.ext he)
  · intro i
    exact sub (adm.sub (Finset.mem_filter.mp (hf _)).1)
  · intro i
    exact (Finset.mem_filter.mp (hf _)).2
  · intro i j adj
    rw [eq,eq] at adj
    exact g.G.isIndepSet_iff.mp ind (e.symm i).property (e.symm j).property adj.ne adj
  intro i
  refine (priv (row i)).trans_le (p.mono ?_)
  rintro b ⟨hb,hn⟩
  refine ⟨hb,?_⟩
  rintro _ ⟨j,rfl⟩ ne seen'
  have dif : row j ≠ row i := fun he => ne (congrArg f he)
  exact hn ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨_,Finset.mem_erase.mpr ⟨dif,Finset.mem_univ _⟩,rfl⟩),seen'⟩

def names (p : Blocks g r) (C : Finset g.V) (u : p.B) :=
  C.filter fun z => u ∈ p.support z

theorem width (clique : g.G.cliqueNum ≤ k) (fail : ¬ p.Result (d+1) 1 K)
    (adm : Admissible p 1 n K U C) (sub : U ⊆ p.X) (enough : (k+d).choose k ≤ n)
    (u : p.B) : (names p C u).card ≤ r*((k+d).choose k*n) := by
  let J := fun l : Fin r => C.filter fun z => g.G.Adj z (p.pos (u,l))
  have bound := Finset.card_biUnion_le_card_mul Finset.univ J _
    (fun l _ => fewAt clique fail adm sub enough u l)
  rw [Finset.card_univ,Fintype.card_fin] at bound
  refine (Finset.card_le_card ?_).trans bound
  intro z hz
  obtain ⟨hc,l,he⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,he⟩⟩

theorem trace (reg : p.Regular σ w) (adm : Admissible p h n K U C)
    (sub : U ⊆ p.X) (z : g.V) :
    p.κ {u | z ∈ names p C u} p.X ≤ σ := by
  by_cases hz : z ∈ C
  · refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.1 _ (sub (adm.sub hz))))
    rintro x ⟨hx,u,hu,hs⟩
    exact ⟨hx,u,(Finset.mem_filter.mp hu).2,hs⟩
  · exact (p.kappa_rows _ _).trans (by simp [names,hz,chi_zero])

/-- The initial record, prior to any erasures. B is one common bound
for the list lengths and κ of each block-side trace. -/
structure Record (p : Blocks g r) (h n K B E : ℕ) (U : Set g.V) where
  domain : Set g.V
  sub : domain ⊆ U
  C : Finset g.V
  adm : Admissible p h n K domain C
  Y : Set g.V
  rows : Y ⊆ domain
  anti : 2 ≤ h → ∀ x ∈ Y, ∀ z ∈ C, ¬ g.G.Adj x z
  A : Type
  I : p.B → Finset A
  R : g.V → Finset A
  permanent : g.V ↪ A
  owns : ∀ z y, permanent y ∈ R z ↔ y = z
  lengths : (∀ z, (R z).card ≤ B) ∧ (∀ u, (I u).card ≤ B)
  traces : ∀ a, p.κ {u | a ∈ I u} p.X ≤ B
  exceptional : Set p.B
  error : ∀ y ∈ Y, p.ρ (exceptional ∩ p.support y) ≤ E
  meet : ∀ z ∈ C, ∀ u ∈ p.support z, u ∉ exceptional → ¬ Disjoint (I u) (R z)

/-- Equation (16) as a finite threshold assertion on a chosen row domain.
H records any domain restrictions needed to supply the records. -/
def Production (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n K' B E : ℕ)
    (H : ∀ i, Set (s.g i).V → Prop) : Prop :=
  ∀ b, ∃ N, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    H i U → N < (s.p i).κ W U →
    ∃ recd : Record (s.p i) h n K' B E U, b < (s.p i).κ (W ∩ touched (s.p i) L recd.C) recd.Y

theorem starProduction {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k)
    (rep : Lemma10 s L t) (esc : GoodEscape s L t)
    (enough : (k+d).choose k ≤ n) (K' : ℕ) (le : K ≤ K') :
    Production s L t n K' (1+σ+r*((k+d).choose k*n)) 0 (fun _ _ => True) := by
  intro b
  obtain ⟨N,hn⟩ := claim13 rep esc n K' b 0
  refine ⟨N,?_⟩
  intro i W U sub ls _ big
  obtain ⟨Y,hY,C,adm,gt⟩ := hn i W U sub ls (cleanOne _ _ _ _) big
  let p := s.p i
  have relax : Admissible p 1 n K Y C := by
    refine ⟨adm.sub,adm.ind,?_⟩
    intro A sa sz
    refine (Finset.card_le_card ?_).trans (adm.test A sa sz)
    intro z hz
    obtain ⟨hc,lo⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hc,lo.trans le⟩
  have wi := width (clique i) (s.fails i) relax (hY.trans sub) enough
  have tr := trace (s.reg i) adm (hY.trans sub)
  refine ⟨⟨Y,hY,C,adm,Y,Set.Subset.refl _,by omega,(s.g i).V,names p C,fun x => {x},
    Function.Embedding.refl _,by simp,⟨?_,?_⟩,?_,∅,?_,?_⟩,gt⟩
  · intro z
    rw [Finset.card_singleton]
    omega
  · intro u
    exact (wi u).trans (Nat.le_add_left _ _)
  · intro z
    exact (tr z).trans (by omega)
  · intro y _
    exact (p.card _).trans (by simp)
  · intro z hz u hu _
    exact Finset.not_disjoint_iff.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hu⟩,by simp⟩

/-- Data needed from (9) and the repeated maximisations in Claim 14.
Lz contains the union of the serving lists. Outside the exceptional set
each block has boundedly many still-unaccounted-for incidences. -/
structure Controls (p : Blocks g r) (C : Finset g.V) (Y : Set g.V) (a E : ℕ) where
  A : Type
  J : p.B → Finset A
  Lz : g.V → Finset A
  wj : ∀ u, (J u).card ≤ a
  wl : ∀ z, (Lz z).card ≤ a
  tr : ∀ z, p.κ {u | z ∈ J u} p.X ≤ a
  B₀ : Set p.B
  bound : p.κ B₀ Y ≤ E
  missed : ∀ u ∉ B₀, (C.filter fun z =>
    u ∈ p.support z ∧ Disjoint (J u) (Lz z)).card ≤ a

def survivors (g : Graph) (h : ℕ) (U : Set g.V) (C : Finset g.V) :=
  U \ near h g C

def Controlled (p : Blocks g r) (h n K a E : ℕ) (U : Set g.V) : Prop :=
  Clean p h n K U a ∧
  ∀ Z ⊆ U, ∀ C, Admissible p h n K Z C →
    Nonempty (Controls p C (survivors g h Z C) a E)

theorem highRecord {a E : ℕ} {Z : Set g.V}
    (reg : p.Regular σ w) (sub : U ⊆ p.X) (ok : Controlled p h n K a E U)
    (hz : Z ⊆ U) (adm : Admissible p h n K Z C) :
    ∃ recd : Record p h n K (1+σ+a+a) E U, recd.C = C ∧ χ g.G (Z \ recd.Y) ≤ a+E := by
  obtain ⟨c⟩ := ok.2 Z hz C adm
  let D := survivors g h Z C
  let F₀ := {y | y ∈ D ∧ E < p.ρ (c.B₀ ∩ p.support y)}
  have loss : χ g.G F₀ ≤ E := (p.kappa_le _ _ _).mp c.bound
  let Y := D \ F₀
  let missed := fun u => if u ∈ c.B₀ then (∅ : Finset g.V) else
    C.filter fun z => u ∈ p.support z ∧ Disjoint (c.J u) (c.Lz z)
  let I := fun u => (c.J u).map (Function.Embedding.inl : c.A ↪ c.A ⊕ g.V) ∪
    (missed u).map Function.Embedding.inr
  let R := fun z => (c.Lz z).map (Function.Embedding.inl : c.A ↪ c.A ⊕ g.V) ∪ {Sum.inr z}
  refine ⟨⟨Z,hz,C,adm,Y,fun _ hy => hy.1.1,?_,c.A ⊕ g.V,I,R,
    Function.Embedding.inr,?_,⟨?_,?_⟩,?_,c.B₀,?_,?_⟩,rfl,?_⟩
  · intro hh x hx z hc e
    exact hx.1.2 ⟨hh,z,hc,e⟩
  · simp [R]
  · intro z
    apply le_trans (Finset.card_union_le _ _)
    rw [Finset.card_map,Finset.card_singleton]
    have := c.wl z
    omega
  · intro u
    apply le_trans (Finset.card_union_le _ _)
    rw [Finset.card_map,Finset.card_map]
    have : (missed u).card ≤ a := by
      by_cases he : u ∈ c.B₀
      · simp [missed,he]
      · simpa only [missed,ite_eq_right he] using c.missed u he
    have := c.wj u
    omega
  · rintro (x|x)
    · apply le_trans (b := a) _ (by omega)
      simpa [I,GS.inlValue,GS.inrValue] using c.tr x
    · refine le_trans ((p.kappa_mono ?_ (Set.Subset.refl _)).trans
        (trace reg adm (hz.trans sub) x)) (by omega)
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu
      have hmem : x ∈ missed u := by
        simpa [I,GS.inlValue,GS.inrValue] using hu
      by_cases he : u ∈ c.B₀
      · simp [missed,he] at hmem
      simp only [missed,ite_eq_right he] at hmem
      obtain ⟨hx,hu,_⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨hx,hu⟩
  · intro y hy
    exact le_of_not_gt fun gt => hy.2 ⟨hy.1,gt⟩
  · intro z hc u hu ok'
    by_cases dis : Disjoint (c.J u) (c.Lz z)
    · have hm : z ∈ missed u := by
        simp only [missed,ite_eq_right ok']
        exact Finset.mem_filter.mpr ⟨hc,hu,dis⟩
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inr z,by simp [I,hm],
        by simp [R]⟩
    · obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp dis
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inl x,by simp [I,hx],
        by simp [R,hy]⟩
  · refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add (ok.1 Z hz C adm) loss))
    rintro x ⟨hx,hn⟩
    by_cases ne : x ∈ near h g C
    · exact Or.inl ⟨hx,ne⟩
    exact Or.inr (Classical.byContradiction fun no => hn ⟨⟨hx,ne⟩,no⟩)

theorem highProduction (rep : Lemma10 s L t) (esc : GoodEscape s L t)
    (n K' a E : ℕ) :
    Production s L t n K' (1+σ+a+a) E
      (fun i => Controlled (s.p i) h n K' a E) := by
  intro b
  obtain ⟨N,hn⟩ := claim13 rep esc n K' (b+(a+E)) a
  refine ⟨N,?_⟩
  intro i W U sub ls ok big
  obtain ⟨Z,hZ,C,adm,gt⟩ := hn i W U sub ls ok.1 big
  obtain ⟨recd,eq,loss⟩ := highRecord (s.reg i) sub ok hZ adm
  refine ⟨recd,?_⟩
  rw [eq]
  by_contra! le
  apply gt.not_ge
  refine ((s.p i).kappa_mono (Set.Subset.refl _)
    (show Z ⊆ recd.Y ∪ (Z \ recd.Y) from fun x hx =>
      (em (x ∈ recd.Y)).imp_right fun h => ⟨hx,h⟩)).trans
        (((s.p i).kappa_subadd_rows _ _ _).trans (Nat.add_le_add le ?_))
  refine ((s.p i).kappa_rows _ _).trans ((chi_mono _ ?_).trans loss)
  exact fun _ hx => hx.1

/-- Remaining tasks before Section 6. At height one the initial records
exist on all restrictions. At higher heights one still needs the clean
domains of Claim 12 and controls supplied by (9) and Claim 14. -/
structure AfterProduction (F : Graph → Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      Rich s Finset.univ 0 → GoodEscape s Finset.univ 0 →
      (∀ n, (k+d).choose k ≤ n → ∀ K' ≥ K,
        Production s Finset.univ 0 n K' (1+σ+r*((k+d).choose k*n)) 0 (fun _ _ => True)) →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∀ L t, GoodSet s L t →
      (∀ n K' a E, Production s L t n K' (1+σ+a+a) E
        (fun i => Controlled (s.p i) (h+2) n K' a E)) →
      ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b)

variable {Z : Type} {T : SimpleGraph Z} {β : ℕ → ℕ}

theorem beforeOfProduction (norm : Normal T k F β)
    (rep : ∀ {d h r σ K w} (s : FailedC F d h r σ K w) L t, BoundedSlots s L t → Lemma10 s L t)
    (later : AfterProduction F k) : BeforeSelection F k := by
  constructor
  · intro d hd r hr σ K w s esc ver c rich ge bd
    exact later.low d hd r hr σ K w s esc ver c rich ge
      (fun _ enough => starProduction (fun i => norm.clique _ (s.member i)) (rep s _ _ bd) ge enough)
  · intro h d hd r hr σ K w s esc ver ver' c c' L t good bd
    exact later.high h d hd r hr σ K w s esc ver ver' c c' L t good
      (highProduction (rep s L t bd) good.escape)

theorem roundsOfProduction (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (lists : ∀ a, BipartiteLists T a)
    (later : AfterProduction F k) : ExtractRounds F k :=
  extractFromRecords (recordsFromSelection norm lists (beforeOfProduction norm
      (fun s _ _ bd => lemma10 s norm lemma6 bd) later))
end
end Records
end GS

/-! ### Upstream module `GSProof/Clean.lean` -/

namespace GS
namespace Records
open _root_.SimpleGraph Layer Shadow Sampling
open scoped Classical
noncomputable section

variable {g : Graph} {r d h k σ K n a b : ℕ} {p : Blocks g r}
  {W : Set p.B} {U Y Q : Set g.V} {C : Finset g.V} {w : ℕ → ℕ}
  {F : Graph → Prop} {Z : Type} {T : SimpleGraph Z} {β : ℕ → ℕ}

abbrev shoots (d h : ℕ) := EndPt d h × Fin d

def places (d h : ℕ) := Nat.card (Addr d h) + Nat.card (shoots d h)

def Need (d h n : ℕ) := Nat.card (shoots d h)*n + Nat.card (Addr d h)

def subcover (g : Graph) (Q Y : Set g.V) (sep : Disjoint Q Y)
    (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y) : Blocks g 1 :=
  ⟨Y,Q,inferInstance,
    ⟨fun z => z.1.val, fun _ _ e => Prod.ext (Subtype.ext e) (Subsingleton.elim _ _)⟩,
    fun z => Set.disjoint_left.mp sep z.1.property,
    fun _ x y => ind x x.property y y.property, Set.ncard,
    fun _ _ h => Set.ncard_le_ncard h, Set.ncard_union_le, fun _ => le_rfl⟩

theorem raiseTree (hr : 0 < r) (hn : places d (h+1) ≤ n)
    (adm : Admissible p (h+2) n K U C) (sub : U ⊆ p.X)
    (cq : Q ⊆ ↑C) (cy : Y ⊆ U)
    (sep : Disjoint Q Y) (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y)
    (res : (subcover g Q Y sep ind).Result d (h+1) (Need d (h+1) n)) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+1))
  let := Fintype.ofFinite (shoots d (h+1))
  let m := Fintype.card (shoots d (h+1))
  let e : shoots d (h+1) ≃ Fin m := Fintype.equivFin _
  let q := subcover g Q Y sep ind
  obtain ⟨i,f,inside,priv⟩ := res
  let A := Finset.univ.image f
  have mem : ↑A ⊆ U := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    rcases inside u with hu|⟨b,hb⟩
    · exact cy hu
    rw [hb]
    exact adm.sub (cq b.property)
  have card : A.card ≤ Nat.card (Addr d (h+1)) := by
    simpa [A,Nat.card_eq_fintype_card] using (Finset.card_image_le (f:=f) (s:=Finset.univ))
  have count : A.card + m ≤ n := by
    unfold places at hn
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at hn
    exact (Nat.add_le_add_right card _).trans hn
  let keep (x : EndPt d (h+1)) := q.kept (Set.range f ∩ q.X) (f x.val)
  let B (x : EndPt d (h+1)) := Subtype.val '' (keep x : Set Q)
  let := Fintype.ofFinite g.V
  let P (j : Fin m) := (B (e.symm j).1).toFinset \ A
  have inc (j) : P j ⊆ C := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1
    exact cq z.property
  have big (j) : m*n < (P j).card := by
    have gt := (priv (e.symm j).1.val (e.symm j).1.property).2
    have eq : (B (e.symm j).1).toFinset.card = (keep (e.symm j).1).ncard := by
      have tmp : (B (e.symm j).1).ncard = (keep (e.symm j).1).ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      rw [← Set.ncard_eq_toFinset_card']; exact tmp
    have lower : Need d (h+1) n < (B (e.symm j).1).toFinset.card := by rw [eq]; exact gt
    unfold Need at lower
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at lower
    refine lt_of_lt_of_le ?_ (Finset.le_card_sdiff _ _)
    unfold m
    omega
  obtain ⟨y,hy,inj,avoid⟩ := adm.samplePrivate P inc A mem count big
  have atQ (j) : y j ∈ Q := by
      obtain ⟨z,_,eq⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hy j)).1
      exact eq ▸ z.property
  have outside (u) (z : shoots d (h+1)) : f u ≠ y (e z) :=
    fun eq => (Finset.mem_sdiff.mp (hy (e z))).2 (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,eq⟩)
  have attach (u) (z : shoots d (h+1)) : g.G.Adj (f u) (y (e z)) ↔ u = z.1.val := by
    obtain ⟨b,hb,eq⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hy (e z))).1
    rw [e.symm_apply_apply] at hb
    rw [← eq]
    constructor
    · intro edge
      rcases inside u with hu|⟨v,hv⟩
      · by_contra ne
        exact hb.2 _ ⟨⟨u,rfl⟩,hu⟩ (f.injective.ne ne) ⟨0,edge⟩
      rw [hv] at edge
      exact (ind _ v.property _ b.property edge).elim
    · rintro rfl
      obtain ⟨_,edge⟩ := hb.1
      exact edge
  obtain ⟨f',old,new⟩ := graft f (fun z => y (e z)) (inj.comp e.injective)
    outside attach (fun _ _ => ind _ (atQ _) _ (atQ _))
  have all (u) : f' u ∈ p.X := by
    apply sub
    rcases split u with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [old]
      exact mem (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
    rw [new]
    exact adm.sub (inc _ (hy _))
  refine ⟨⟨0,hr⟩,f',fun u => Or.inl (all u),?_⟩
  intro u hu
  obtain ⟨z,hz⟩ := exact_depth (d:=d) (h:=h+1) ⟨u,hu⟩
  change u = child z at hz
  refine ⟨all u,?_⟩
  rw [hz,new]
  refine lt_of_lt_of_le (avoid (e z)) (p.mono ?_)
  rintro b ⟨hb,miss⟩
  refine ⟨hb,?_⟩
  rintro _ ⟨⟨v,rfl⟩,_⟩ ne mem'
  apply miss
  refine ⟨f' v,?_,mem'⟩
  rcases split v with ⟨x,rfl⟩|⟨t,rfl⟩
  · rw [old]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  rw [new] at ne ⊢
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨e t,Finset.mem_erase.mpr ⟨fun h => ne (congrArg y h),Finset.mem_univ _⟩,rfl⟩)

theorem regSub (sep : Disjoint Q Y) (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y)
    (cost : ∀ x ∈ Y, χ g.G (shadow g.G Q Y x) ≤ b) :
    (subcover g Q Y sep ind).Regular b (fun t => t+1) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    refine le_trans (chi_mono _ ?_) (cost x hx)
    rintro y ⟨hy,v,⟨_,hxv⟩,⟨_,hyv⟩⟩
    exact ⟨hy,v.val,⟨v.property,hxv⟩,hyv⟩
  · intro D i
    refine le_trans (chi_mono _ (U := ∅) ?_) ((chi_zero _).le.trans (Nat.zero_le _))
    rintro x ⟨⟨hx,v,hv,⟨_,e⟩⟩,hn⟩
    exact (hn ⟨hx,v,hv,e⟩).elim
  · intro t D gt
    obtain ⟨V,hv,sz⟩ := Set.exists_subset_card_eq (s:=D) (show t+1 ≤ D.ncard from gt)
    exact ⟨V,hv,sz.le,by change t < V.ncard; omega⟩

theorem finishClean (norm : Normal T k F β) (cover : Cover F (h+1))
    (hd : 2 ≤ d) (hr : 0 < r) (hn : places d (h+1) ≤ n) (b : ℕ) :
    ∃ l, ∀ g, F g → ∀ p : Blocks g r, ¬ p.Result d (h+2) K →
    ∀ U ⊆ p.X, ∀ C, Admissible p (h+2) n K U C →
    ∀ Q ⊆ (↑C : Set g.V), ∀ Y ⊆ U, Disjoint Q Y → l < χ g.G Y →
      (∀ x ∈ Y, ∃ v ∈ Q, g.G.Adj x v) →
      (∀ x ∈ Y, χ g.G (shadow g.G Q Y x) ≤ b) → False := by
  obtain ⟨l,tree⟩ := cover d hd 1 (by decide) b (Need d (h+1) n) (fun t => t+1)
  refine ⟨l+β l,?_⟩
  intro g hg p fail U sub C adm Q cq Y cy sep big touch low
  let V := {x | x ∈ Y ∧ l < (Q ∩ g.G.neighborSet x).ncard}
  have vsub : V ⊆ Y := fun _ h => h.1
  have high : l < χ g.G V := by
    have inc : Y ⊆ V ∪ {x | x ∉ Q ∧ 1 ≤ (Q ∩ g.G.neighborSet x).ncard ∧
        (Q ∩ g.G.neighborSet x).ncard ≤ l} := by
      intro x hx
      rcases lt_or_ge l (Q ∩ g.G.neighborSet x).ncard with lt|le
      · exact Or.inl ⟨hx,lt⟩
      obtain ⟨v,hv,e⟩ := touch _ hx
      exact Or.inr ⟨Set.disjoint_left.mp sep.symm hx,(Set.ncard_pos (Set.toFinite _)).mpr ⟨v,hv,e⟩,le⟩
    exact Nat.lt_of_add_lt_add_right (big.trans_le ((chi_mono _ inc).trans
      ((chi_union _ _ _).trans (Nat.add_le_add le_rfl (norm.sparse _ hg Q l)))))
  have ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y :=
    fun _ hx _ hy => adm.ind (by omega) _ (cq hx) _ (cq hy)
  have sep' := sep.mono_right vsub
  apply fail
  apply raiseTree hr hn adm sub cq (vsub.trans cy) sep' ind
  refine tree g hg _ (regSub sep' ind ?_) high ?_
  · intro x hx
    refine le_trans (chi_mono _ ?_) (low _ (vsub hx))
    exact fun _ h => ⟨vsub h.1,h.2⟩
  intro x hx
  let q := subcover g Q V sep' ind
  apply lt_of_lt_of_le hx.2
  refine le_trans (Set.ncard_le_ncard (t := Subtype.val '' (q.support x : Set Q)) ?_)
    Set.ncard_image_le
  rintro y ⟨hy,e⟩
  exact ⟨⟨y,hy⟩,⟨0,e⟩,rfl⟩

def kPair (p : Blocks g r) (W : Set p.B) (adm : Admissible p (h+2) n K U C) :
    Pair g.G where
  C := C
  D := U ∩ near (h+2) g C
  mu Q D := p.κ W (hit g.G Q D)
  empty _ := Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [hit,chi_zero]))
  empty' _ := Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [hit,chi_zero]))
  mono hq hd := by
    refine p.kappa_mono (Set.Subset.refl _) ?_
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hd hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,e⟩
    exact hx.imp (fun h => ⟨h,e⟩) (fun h => ⟨h,e⟩)
  sub' A B D := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨_,_,y,hy,e⟩
    exact adm.ind (by omega) _ hx _ hy e
  indep := g.G.isIndepSet_iff.mpr (fun _ hx _ hy _ => adm.ind (by omega) _ hx _ hy)

def cleanWorld (norm : Normal T k F β) (hg : F g) (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (h n K : ℕ) : World g.G (β 1+1) where
  ok q := ∃ V ⊆ U, ∃ C, Admissible p (h+2) n K V C ∧ q.C ⊆ ↑C ∧ q.D ⊆ V ∧
    ∀ Q D, q.mu Q D = p.κ W (hit g.G Q D)
  trim := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ Q D hq hz
    exact ⟨V,sv,C,adm,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ x hx
    rw [hm]
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_))
      ((chi_le _ _ _).mpr (localFromM norm _ hg x) |>.trans (Nat.le_succ _))
    rintro y ⟨⟨_,_,rfl,e⟩,_⟩
    exact e.symm
  cost := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ D
    rw [hm]
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_)) (costFar norm hg D)
    exact fun _ h => h.1.1.2

theorem makePair (norm : Normal T k F β) (hg : F g) (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (h n K l t : ℕ)
    (no : ∀ V ⊆ U, t < p.κ W V → ¬ Clean p (h+2) n K V l)
    (big : max t l < p.κ W U) :
    ∃ q, (cleanWorld norm hg p W U h n K).ok q ∧ l < q.total ∧ q.C ⊆ U ∧ q.D ⊆ U := by
  obtain ⟨V,sv,gt,high⟩ := (p.kappa_large _ _ _).mp big
  have bad := no V sv ((p.kappa_large _ _ _).mpr
    ⟨V,Set.Subset.refl _,(le_max_left _ _).trans_lt gt,
      fun x hx => (le_max_left _ _).trans_lt (high x hx)⟩)
  unfold Clean at bad
  push Not at bad
  obtain ⟨Y,sy,C,adm,rich⟩ := bad
  refine ⟨kPair p W adm,⟨Y,sy.trans sv,C,adm,Set.Subset.refl _,Set.inter_subset_left,
    fun _ _ => rfl⟩,?_,adm.sub.trans (sy.trans sv),fun _ hx => sv (sy hx.1)⟩
  apply (p.kappa_large _ _ _).mpr
  refine ⟨_,?_,rich,fun x hx => (le_max_right _ _).trans_lt (high x (sy hx.1))⟩
  rintro x ⟨hy,a,y,hy',e⟩
  exact ⟨⟨hy,a,y,hy',e⟩,y,hy',e⟩

/-- Claim 12. A family closed under row restriction has a large sequence
with uniform chromatic bounds for every admissible test domain. -/
theorem claim12 (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 ≤ d) (hr : 0 < r) (cover : Cover F (h+1))
    (hn : places d (h+1) ≤ n)
    (P : ∀ i, Set (s.p i).B → Set (s.g i).V → Prop)
    (closed : ∀ i W U, P i W U → ∀ V ⊆ U, P i W V)
    (large : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧ P i W U ∧ j < (s.p i).κ W U) :
    ∃ a, ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧ P i W U ∧ j < (s.p i).κ W U ∧
      Clean (s.p i) (h+2) n K U a := by
  by_contra! bad
  choose t ht using bad
  let I := {x : Positions.Rep.Input s // x.U ⊆ (s.p x.i).X ∧ P x.i x.W x.U}
  let v := fun x : I => cleanWorld norm (s.member x.val.i) (s.p x.val.i) x.val.W x.val.U h n K
  have give : ∀ l, ∃ x : I, ∃ q, (v x).ok q ∧ l < q.total := by
    intro l
    obtain ⟨i,W,U,sub,hp,big⟩ := large (max (t l) l)
    obtain ⟨q,ok,gt,_⟩ := makePair norm (s.member i) (s.p i) W U h n K l (t l)
      (fun V sv => ht l i W V (sv.trans sub) (closed _ _ _ hp _ sv)) big
    exact ⟨⟨⟨i,W,U⟩,sub,hp⟩,q,ok,gt⟩
  have ex : ∃ R : Shadow.System T (β 1+1), (∀ i, (R.g i).G.cliqueNum ≤ k) ∧
      ¬ Shadow.Conclusion R := by
    refine ⟨⟨I,fun x => s.g x.val.i,fun _ => norm.free _ (s.member _),v,give,?_⟩,
      fun _ => norm.clique _ (s.member _),?_⟩
    · intro b m
      refine ⟨max (t m) m + b*(β 1+1),?_⟩
      rintro x q ⟨V,sv,C,adm,hc,hd,hm⟩ big B hb
      let G := (s.g x.val.i).G
      let p := s.p x.val.i
      let W := x.val.W
      let Y := {y | y ∈ hit G q.C q.D ∧ Far G B y}
      have sy : Y ⊆ x.val.U := fun _ hy => sv (hd hy.1.1)
      have gt : max (t m) m < p.κ W Y := by
        let H := {y | ¬ Far G B y}
        have inc : hit G q.C q.D ⊆ Y ∪ H := fun y hy =>
          (em (Far G B y)).imp_left (fun h => ⟨hy,h⟩)
        have cost : p.κ W H ≤ b*(β 1+1) :=
          ((p.kappa_rows _ _).trans (chi_mono _ (Set.sep_subset _ _))).trans
            ((costFar norm (s.member x.val.i) B).trans (Nat.mul_le_mul_right _ hb))
        have bound : q.total ≤ p.κ W Y + b*(β 1+1) := by
          unfold Pair.total
          rw [hm]
          exact (p.kappa_mono (Set.Subset.refl W) inc).trans
            ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le_rfl cost))
        exact Nat.lt_of_add_lt_add_right (big.trans_le bound)
      obtain ⟨q',⟨V',sv',C',adm',hc',hd',hm'⟩,rich,sC,sD⟩ :=
        makePair norm (s.member x.val.i) p W Y h n K m (t m)
          (fun Z' sz => ht m x.val.i W Z' (sz.trans (sy.trans x.property.1))
            (closed _ _ _ x.property.2 _ (sz.trans sy))) gt
      refine ⟨q',⟨V',sv'.trans sy,C',adm',hc',hd',hm'⟩,rich,fun _ e => (sD e).1.1,?_,?_⟩
      · exact fun _ e => ⟨fun hy => Set.disjoint_left.mp q.sep hy (sC e).1.1,(sC e).2⟩
      intro D inc
      rw [hm,hm']
      exact p.kappa_mono (Set.Subset.refl _) (fun _ h => ⟨h.1,(sD (inc h.1)).1.2⟩)
    · rintro ⟨b,low⟩
      obtain ⟨l,finish⟩ := finishClean (K:=K) norm cover hd hr hn b
      obtain ⟨x,q,⟨V,sv,C,adm,hc,hd',hm⟩,rich,light⟩ := low (max l b)
      unfold Pair.total at rich
      rw [hm] at rich
      obtain ⟨Y,sy,gt,high⟩ := ((s.p x.val.i).kappa_large _ _ _).mp rich
      refine finish _ (s.member x.val.i) _ (s.fails _) V (sv.trans x.property.1) C adm q.C hc Y
        (fun _ hy => hd' (sy hy).1) (q.sep.mono_right (fun _ hy => (sy hy).1))
        ((le_max_left _ _).trans_lt gt) (fun _ hy => (sy hy).2) ?_
      intro y hy
      have bound := light y (sy hy).1
      unfold Pair.value at bound
      rw [hm] at bound
      refine le_trans (chi_mono _ ?_) (((s.p x.val.i).kappa_le _ _ _).mp bound)
      exact fun z hz => ⟨⟨(sy hz.1).1,hz.2⟩,(le_max_right _ _).trans_lt (high _ hz.1)⟩
  obtain ⟨R,cl,no⟩ := ex
  exact no (lemma6 _ R cl)
end
end Records
end GS

/-! ### Upstream module `GSProof/Controls.lean` -/

/-! Section 4. Repeated optimisation for the serving relation.
The marked lists and Claim 14 give the incident lists and exceptional
blocks for the record construction. -/
namespace GS
namespace Records
open _root_.SimpleGraph Positions
open scoped Classical
noncomputable section

variable {g : Graph} {r d h σ K n b H a D c : ℕ} {p : Blocks g r}
  {U Y : Set g.V} {C : Finset g.V} {A : Type} {i : Fin r}
  {J : p.B → Finset A} {L : g.V → Finset A}

def touchedAt (p : Blocks g r) (i : Fin r) (S : Finset g.V) :=
  {b | ∃ z ∈ S, b ∈ p.slice i z}

def reached (p : Blocks g r) (i : Fin r) (Y : Set g.V) (M : Set p.B) :=
  {y | y ∈ Y ∧ ∃ u ∈ M, u ∈ p.slice i y}

/-- The conclusion (9) of the higher marking step on the initial system.
Y is disjoint and anticomplete to S. -/
structure Marks (p : Blocks g r) (H a : ℕ) where
  A : Type
  J : p.B → Finset A
  names : ∀ u, (J u).Nonempty
  width : ∀ u, (J u).card ≤ a
  tr : ∀ z, p.κ {u | z ∈ J u} p.X ≤ a
  drain : ∀ (i : Fin r) (S : Finset g.V), ↑S ⊆ p.X →
    (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
    ∀ Y ⊆ p.X, (∀ y ∈ Y, y ∉ S ∧ ∀ z ∈ S, ¬ g.G.Adj y z) →
    ∀ M : Set p.B, (∀ z ∈ S, ∃ B, Eligible J (M ∩ p.slice i z) B ∧ B.card = H) →
    p.κ (touchedAt p i S) (Y \ reached p i Y M) ≤ a

def served (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (L : g.V → Finset A) (R : Finset p.B) :=
  C.filter fun z => ∃ u ∈ R, u ∈ p.slice i z ∧ Disjoint (J u) (L z)

def Maximises (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (L : g.V → Finset A) (D : ℕ) (R : Finset p.B) :=
  ∀ M, (served p C J i L M).card + D*R.card ≤ (served p C J i L R).card + D*M.card

theorem maximise (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (L : g.V → Finset A) (D : ℕ) :
    ∃ R, Maximises p C J i L D R := by
  let := p.fin
  let := Fintype.ofFinite p.B
  let N := Fintype.card p.B
  let f := fun R : Finset p.B => (served p C J i L R).card + D*(N - R.card)
  obtain ⟨R,_,mx⟩ := Finset.univ.exists_max_image f (Finset.univ_nonempty)
  refine ⟨R,?_⟩
  intro M
  have h := mx M (Finset.mem_univ _)
  dsimp only [f] at h
  have l (V : Finset p.B) : D*(N - V.card) + D*V.card = D*N := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (Finset.card_le_univ _)]
  have := l R
  have := l M
  omega

theorem addition {R : Finset p.B} (mx : Maximises p C J i L D R) (u : p.B) :
    (C.filter fun z => z ∉ served p C J i L R ∧ u ∈ p.slice i z ∧
      Disjoint (J u) (L z)).card ≤ D := by
  let B := C.filter fun z => z ∉ served p C J i L R ∧ u ∈ p.slice i z ∧ Disjoint (J u) (L z)
  have dis : Disjoint (served p C J i L R) B :=
    Finset.disjoint_left.mpr fun _ hs hb => (Finset.mem_filter.mp hb).2.1 hs
  have inc : served p C J i L R ∪ B ⊆ served p C J i L (insert u R) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hs|hb
    · obtain ⟨hc,v,hv,e⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hc,v,Finset.mem_insert_of_mem hv,e⟩
    · obtain ⟨hc,_,e⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hc,u,Finset.mem_insert_self _ _,e⟩
  have le := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis] at le
  have up := Nat.mul_le_mul_left D (Finset.card_insert_le u R)
  rw [Nat.mul_succ] at up
  have := mx (insert u R)
  change B.card ≤ _
  omega

/-- The other direction of the same optimisation, used at the start of
Claim 14. The chosen block alone serves at least D rows. -/
theorem deletion {R : Finset p.B} (mx : Maximises p C J i L D R) (u : p.B) (hu : u ∈ R) :
    D ≤ (served p C J i L R \ served p C J i L (R.erase u)).card := by
  have low := mx (R.erase u)
  have eq : D*R.card = D*(R.erase u).card + D := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Finset.card_erase_add_one hu]
  have le := Finset.le_card_sdiff (served p C J i L (R.erase u)) (served p C J i L R)
  omega

def Hold (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (Y : Set g.V) (H a D c : ℕ) :=
  ∀ L : g.V → Finset A, (∀ z, (L z).card ≤ H*a) →
    ∀ R, Maximises p C J i L D R → χ g.G (reached p i Y ↑R) ≤ c

structure Stack (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (Y : Set g.V) (a D c t : ℕ) where
  M : Set p.B
  S : Finset g.V
  L : g.V → Finset A
  sub : S ⊆ C
  cost : χ g.G (reached p i Y M) ≤ t*c
  width : ∀ z, (L z).card ≤ t*a
  matchings : ∀ z ∈ S, ∃ B, Eligible J (M ∩ p.slice i z) B ∧ B.card = t ∧
    ∀ u ∈ B, J u ⊆ L z
  missed : ∀ u, (C.filter fun z => z ∉ S ∧ u ∈ p.slice i z ∧
    Disjoint (J u) (L z)).card ≤ t*D

theorem buildStack (names : ∀ u, (J u).Nonempty) (width : ∀ u, (J u).card ≤ a)
    (small : Hold p C J i Y H a D c) (t : ℕ) (ht : t ≤ H) :
    Nonempty (Stack p C J i Y a D c t) := by
  induction t with
  | zero =>
    exact ⟨⟨∅,C,fun _ => ∅,Finset.Subset.refl _,by simp [reached,chi_zero],
      by simp,fun _ _ => ⟨∅,by simp [Eligible,Separated],rfl,by simp⟩,by simp; grind⟩⟩
  | succ t ih =>
    obtain ⟨q⟩ := ih (by omega)
    obtain ⟨R,mx⟩ := maximise p C J i q.L D
    let T := served p C J i q.L R
    have chooseRow (z : g.V) : ∃ P : Finset A, P.card ≤ a ∧
        (z ∈ T → ∃ u ∈ R, u ∈ p.slice i z ∧ Disjoint (J u) (q.L z) ∧ P = J u) := by
      by_cases hz : z ∈ T
      · obtain ⟨_,u,hu,he,dis⟩ := Finset.mem_filter.mp hz
        exact ⟨J u,width u,fun _ => ⟨u,hu,he,dis,rfl⟩⟩
      · exact ⟨∅,by simp,fun h => (hz h).elim⟩
    choose P wp pick using chooseRow
    refine ⟨⟨q.M ∪ ↑R,q.S ∩ T,fun z => q.L z ∪ P z,Finset.Subset.trans
      Finset.inter_subset_left q.sub,?_,?_,?_,?_⟩⟩
    · have lt := small q.L (fun z => (q.width z).trans (Nat.mul_le_mul_right _ (by omega))) R mx
      rw [Nat.succ_mul]
      refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add q.cost lt))
      rintro y ⟨hy,u,hu,e⟩
      exact hu.imp (fun h => ⟨hy,u,h,e⟩) (fun h => ⟨hy,u,h,e⟩)
    · intro z
      rw [Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (q.width z) (wp z))
    · intro z hz
      obtain ⟨hs,hT⟩ := Finset.mem_inter.mp hz
      obtain ⟨B,good,sz,sub⟩ := q.matchings z hs
      obtain ⟨u,hu,he,dis,eq⟩ := pick z hT
      have no : u ∉ B := by
        intro h
        obtain ⟨x,hx⟩ := names u
        exact Finset.disjoint_left.mp dis hx (sub u h hx)
      refine ⟨insert u B,⟨?_,?_⟩,by rw [Finset.card_insert_of_notMem no,sz],?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact ⟨Or.inr hu,he⟩
        · exact ⟨Or.inl (good.1 hv).1,(good.1 hv).2⟩
      · intro v hv v' hv' ne
        rcases Finset.mem_insert.mp hv with rfl|hvB
        · exact dis.mono_right (sub _ ((Finset.mem_insert.mp hv').resolve_left ne.symm))
        rcases Finset.mem_insert.mp hv' with rfl|hv'
        · exact (dis.mono_right (sub _ hvB)).symm
        · exact good.2 v hvB v' hv' ne
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · rw [eq]
          exact Finset.subset_union_right
        · exact (sub _ hv).trans Finset.subset_union_left
    · intro u
      rw [Nat.succ_mul]
      refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (q.missed u) (addition mx u)))
      intro z hz
      obtain ⟨hc,no,he,dis⟩ := Finset.mem_filter.mp hz
      have dis' := dis.mono_right Finset.subset_union_left
      by_cases hs : z ∈ q.S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hc,fun h => no (Finset.mem_inter.mpr ⟨hs,h⟩),he,dis'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc,hs,he,dis'⟩)

theorem kappaSum {I : Type} (p : Blocks g r) (M : I → Set p.B) (Y : Set g.V)
    (D : Finset I) (b : ℕ) (low : ∀ i ∈ D, p.κ (M i) Y ≤ b) :
    p.κ {u | ∃ i ∈ D, u ∈ M i} Y ≤ D.card*b := by
  induction D using Finset.induction_on with
  | empty => exact (p.kappa_rows _ _).trans (by simp [chi_zero])
  | @insert i D hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      ((p.kappa_subadd _ _ _).trans (Nat.add_le_add
        (ih fun j hj => low _ (Finset.mem_insert_of_mem hj)) (low i (Finset.mem_insert_self _ _))))
    rintro u ⟨j,hj,e⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inr e
    · exact Or.inl ⟨j,hj,e⟩

def outsideRows (g : Graph) (h : ℕ) (U : Set g.V) (C : Finset g.V) :=
  survivors g h U C \ ↑C

theorem drainStack (m : Marks p H a)
    (sub : U ⊆ p.X) (adm : Admissible p (h+2) n K U C)
    (q : Stack p C m.J i (outsideRows g (h+2) U C) a D c H) :
    p.κ (touchedAt p i q.S) (survivors g (h+2) U C) ≤ a + H*c + 1 := by
  let Y := outsideRows g (h+2) U C
  have low : p.κ (touchedAt p i q.S) (Y \ reached p i Y q.M) ≤ a := by
    refine m.drain i q.S (fun z hz => sub (adm.sub (q.sub hz))) ?_ Y
      (fun _ h => sub h.1.1) ?_ q.M ?_
    · exact fun _ hx _ hy => adm.ind (by omega) _ (q.sub hx) _ (q.sub hy)
    · exact fun _ hy => ⟨fun h => hy.2 (q.sub h),
        fun z hz e => hy.1.2 ⟨by omega,z,q.sub hz,e⟩⟩
    · intro z hz
      obtain ⟨B,hB,eq,_⟩ := q.matchings z hz
      exact ⟨B,hB,eq⟩
  have cost : p.κ (touchedAt p i q.S) (reached p i Y q.M) ≤ H*c :=
    (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans q.cost)
  have ind : χ g.G ↑C ≤ 1 := by
    apply (chi_le _ _ _).mpr
    exact ⟨fun _ => 0,by simp,fun x hx y hy e => (adm.ind (by omega) _ hx _ hy e).elim⟩
  have one : p.κ (touchedAt p i q.S) ↑C ≤ 1 :=
    (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans ind)
  refine (p.kappa_mono (Set.Subset.refl _) ?_).trans
    ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add low cost)) one))
  intro y hy
  by_cases hc : y ∈ C
  · exact Or.inr hc
  exact Or.inl ((em (y ∈ reached p i Y q.M)).symm.imp_left fun h => ⟨⟨hy,hc⟩,h⟩)

def listBound (r H a D : ℕ) := a + r*(H*a) + r*(H*D)

theorem makeControls (m : Marks p H a)
    (sub : U ⊆ p.X) (adm : Admissible p (h+2) n K U C)
    (small : ∀ i, Hold p C m.J i (outsideRows g (h+2) U C) H a D c)
    (enough : listBound r H a D ≤ b) :
    Nonempty (Controls p C (survivors g (h+2) U C) b (r*(a + H*c + 1))) := by
  let q := fun i => Classical.choice (buildStack m.names m.width (small i) H le_rfl)
  let M := fun i => touchedAt p i (q i).S
  let B₀ := {u | ∃ i ∈ (Finset.univ : Finset (Fin r)), u ∈ M i}
  let L := fun z => Finset.univ.biUnion fun i => (q i).L z
  unfold listBound at enough
  refine ⟨⟨m.A,m.J,L,fun u => (m.width u).trans (by omega),?_,
    fun z => (m.tr z).trans (by omega),B₀,?_,?_⟩⟩
  · intro z
    refine (Finset.card_biUnion_le_card_mul Finset.univ (fun i => (q i).L z) (H*a)
      (fun i _ => (q i).width z)).trans ?_
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  · have low := kappaSum p M _ Finset.univ _ (fun i _ => drainStack m sub adm (q i))
    simpa only [Finset.card_univ,Fintype.card_fin] using low
  · intro u hu
    let X := fun i => C.filter fun z => z ∉ (q i).S ∧ u ∈ p.slice i z ∧
      Disjoint (m.J u) ((q i).L z)
    have low := Finset.card_biUnion_le_card_mul Finset.univ X _ (fun i _ => (q i).missed u)
    rw [Finset.card_univ,Fintype.card_fin] at low
    refine (Finset.card_le_card ?_).trans (low.trans (by omega))
    intro z hz
    obtain ⟨hc,⟨i,e⟩,dis⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨hc,fun h => hu ⟨i,Finset.mem_univ _,z,h,e⟩,e,dis.mono_right
        (Finset.subset_biUnion_of_mem (fun i => (q i).L z) (Finset.mem_univ i))⟩⟩

/-- The D private witnesses for each selected block and their symbol
lists. These are exactly the incidences required in (12). -/
structure Witnesses (p : Blocks g r) (C : Finset g.V) (J : p.B → Finset A)
    (i : Fin r) (R : Finset p.B) (D v : ℕ) where
  pool : p.B → Finset g.V
  sub : ∀ u ∈ R, pool u ⊆ C
  size : ∀ u ∈ R, (pool u).card = D
  sep : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → Disjoint (pool u) (pool u')
  contact : ∀ u ∈ R, ∀ z ∈ pool u, u ∈ p.slice i z
  T : p.B → Finset A
  width : ∀ u ∈ R, (T u).card ≤ D*v
  safe : ∀ u ∈ R, Disjoint (J u) (T u)
  meet : ∀ u ∈ R, ∀ v ∈ R, u ≠ v →
    v ∈ touchedAt p i (pool u) → ¬ Disjoint (J v) (T u)

theorem witnessPools {R : Finset p.B} {v : ℕ}
    (mx : Maximises p C J i L D R) (wl : ∀ z, (L z).card ≤ v) :
    Nonempty (Witnesses p C J i R D v) := by
  have aux : ∀ u, ∃ P : Finset g.V, u ∈ R →
      P.card = D ∧ ∀ z ∈ P, z ∈ C ∧ u ∈ p.slice i z ∧ Disjoint (J u) (L z) ∧
        ∀ v ∈ R, u ≠ v → v ∈ p.slice i z → ¬ Disjoint (J v) (L z) := by
    intro u
    by_cases hu : u ∈ R
    · obtain ⟨P,hP,sz⟩ := Finset.exists_subset_card_eq (deletion mx u hu)
      refine ⟨P,fun _ => ⟨sz,?_⟩⟩
      intro z hz
      obtain ⟨hs,no⟩ := Finset.mem_sdiff.mp (hP hz)
      obtain ⟨hc,v,hv,e,dis⟩ := Finset.mem_filter.mp hs
      have only (w) (hw : w ∈ R) (ne : u ≠ w) (edge : w ∈ p.slice i z)
          (ok : Disjoint (J w) (L z)) : False :=
        no (Finset.mem_filter.mpr ⟨hc,w,Finset.mem_erase.mpr ⟨ne.symm,hw⟩,edge,ok⟩)
      have eq : u = v := Classical.byContradiction fun h => only _ hv h e dis
      subst v
      exact ⟨hc,e,dis,only⟩
    · exact ⟨∅,fun h => (hu h).elim⟩
  choose P hp using aux
  refine ⟨⟨P,fun u hu _ hz => ((hp u hu).2 _ hz).1,fun u hu => (hp u hu).1,
    ?_,fun u hu _ hz => ((hp u hu).2 _ hz).2.1,fun u => (P u).biUnion L,?_,?_,?_⟩⟩
  · intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_,e,dis,_⟩ := (hp v hv).2 z hz'
    exact ((hp u hu).2 z hz).2.2.2 v hv ne e dis
  · intro u hu
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => wl z)).trans
      (by rw [(hp u hu).1])
  · intro u hu
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨z,hz,hx'⟩ := Finset.mem_biUnion.mp hx'
    exact Finset.disjoint_left.mp ((hp u hu).2 _ hz).2.2.1 hx hx'
  · rintro u hu v hv ne ⟨z,hz,e⟩ dis
    exact ((hp u hu).2 _ hz).2.2.2 v hv ne e
      (dis.mono_right (Finset.subset_biUnion_of_mem L hz))

variable {F : Graph → Prop} {w : ℕ → ℕ} {k : ℕ} {β : ℕ → ℕ}
    {Z : Type} {T : SimpleGraph Z}

/-- The remainder of Claim 14, after the private witnesses (12) have
been obtained from the maximisation. -/
def PoolsBound (F : Graph → Prop) : Prop :=
  ∀ h d, 2 ≤ d → ∀ r, 0 < r → ∀ σ K w, ∀ s : FailedC F d (h+2) r σ K w,
    Vertex F h → Cover F h → ∀ n, places d (h+1) ≤ n → ∀ a H, ∃ D c,
    ∀ j, ∀ U ⊆ (s.p j).X, ∀ C, Admissible (s.p j) (h+2) n K U C →
    ∀ (A : Type) (J : (s.p j).B → Finset A), (∀ u, (J u).card ≤ a) →
    ∀ (i : Fin r) (R : Finset (s.p j).B), Nonempty (Witnesses (s.p j) C J i R D (H*a)) →
    χ (s.g j).G (reached (s.p j) i (outsideRows (s.g j) (h+2) U C) ↑R) ≤ c

/-- Replacing a counterexample sequence by one with (9). -/
def MarkedSequence (F : Graph → Prop) : Prop :=
  ∀ h d, 2 ≤ d → ∀ r, 0 < r → ∀ σ K w, FailedC F d (h+2) r σ K w →
    ∃ H a, ∃ s : FailedC F d (h+2) r σ K w, ∀ i, Nonempty (Marks (s.p i) H a)

theorem Admissible.relax {K' : ℕ} (adm : Admissible p h n K' U C) (le : K ≤ K') :
    Admissible p h n K U C := by
  refine ⟨adm.sub,adm.ind,?_⟩
  intro A sub size
  refine (Finset.card_le_card ?_).trans (adm.test A sub size)
  intro z hz
  obtain ⟨hc,lo⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hc,lo.trans le⟩

/-- The starting domain and records for Section 5. The value E is
chosen before the strengthened privacy threshold K'. -/
def Initial (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n : ℕ) :=
  ∃ e B E, (∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ j < (s.p i).κ W U ∧
    Clean (s.p i) h n K U e) ∧
    ∀ K' ≥ K, Production s L t n K' B E (fun i U => Clean (s.p i) h n K U e)

theorem initial (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (pools : PoolsBound F)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 ≤ d) (hr : 0 < r)
    (ver : Vertex F h) (cov : Cover F (h+1)) (cov' : Cover F h)
    (hn : places d (h+1) ≤ n) (marks : ∀ i, Nonempty (Marks (s.p i) H a))
    {L : Finset (Fin r)} {t : ℕ} (good : GoodSet s L t) (rep : Lemma10 s L t) :
    Initial s L t n := by
  let P := fun j W U => TwoLists (s.p j) W U (lost (s.p j) L) t
  obtain ⟨e,large⟩ := claim12 norm lemma6 s hd hr cov hn P
    (fun _ _ _ ls _ sv => Positions.restrictLists ls (Set.Subset.refl _) sv) good.rich
  obtain ⟨D,c,low⟩ := pools h d hd r hr σ K w s ver cov' n hn a H
  let b := e + listBound r H a D
  let E := r * (a + H*c + 1)
  refine ⟨e,1+σ+b+b,E,large,?_⟩
  intro K' le v
  obtain ⟨N,prod⟩ := highProduction rep good.escape n K' b E v
  refine ⟨N,?_⟩
  intro j W U sub ls clean gt
  apply prod j W U sub ls _ gt
  constructor
  · intro Z hZ C adm
    exact (clean Z hZ C (adm.relax le)).trans (Nat.le_add_right _ _)
  · intro Z hZ C adm
    obtain ⟨m⟩ := marks j
    refine makeControls (D := D) (c := c) m (hZ.trans sub) adm ?_ (Nat.le_add_left _ _)
    intro i Lz wl R mx
    exact low j Z (hZ.trans sub) C (adm.relax le) m.A m.J m.width i R (witnessPools mx wl)

/-- The remaining assertions start at the intersections of supports
in Section 5 and end at the designated rows and template in Section 6. -/
structure AfterInitial (F : Graph → Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      Rich s Finset.univ 0 → GoodEscape s Finset.univ 0 →
      (∀ n, (k+d).choose k ≤ n → ∀ K' ≥ K,
        Production s Finset.univ 0 n K' (1+σ+r*((k+d).choose k*n)) 0 (fun _ _ => True)) →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∀ L t, GoodSet s L t →
      (∀ n, places d (h+1) ≤ n → Initial s L t n) →
      ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b)

theorem stopMarked (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (lists : ∀ a, BipartiteLists T a) (pools : PoolsBound F) (later : AfterInitial F k)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 ≤ d) (hr : 0 < r)
    (ver : Vertex F (h+2)) (ver' : Vertex F h) (cov : Cover F (h+1)) (cov' : Cover F h)
    (marks : ∀ i, Nonempty (Marks (s.p i) H a)) : False := by
  have bd := boundedDescriptions s norm.hereditary ver hd hr
  obtain ⟨L,t,good⟩ := chooseGood s bd
  have rep := lemma10 s norm lemma6 (boundedSlots s norm lists bd L t)
  obtain ⟨M,req⟩ := later.high h d hd r hr σ K w s (s.escape norm.hereditary ver hd hr)
    ver ver' cov cov' L t good
    (fun n hn => initial norm lemma6 pools s hd hr ver' cov cov' hn marks good rep)
  obtain ⟨n,ready⟩ := commonPools hd cov' σ M
  obtain ⟨v,rest⟩ := req n
  obtain ⟨b,hb⟩ := good.bound v n
  obtain ⟨pending⟩ := rest b
  obtain ⟨a⟩ := prepareHigh hd hb pending
  let := (s.p a.j).fin
  obtain ⟨W',hw,Y,hy,z,D,hD,flat,⟨top⟩⟩ := ready _ (s.member a.j) r _ w
    (s.reg a.j) a.U a.sub a.W a.J _ _ _ a.label hr a.rounds a.large a.good
  obtain ⟨u,m,R,_,_,kind,⟨template⟩,del⟩ := a.assemble W' hw Y hy z D hD flat top
  exact s.fails a.j (R.higher template kind del)

theorem roundsOfInitial (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a), (∀ i, (R.g i).G.cliqueNum ≤ k) → Shadow.Conclusion R)
    (lists : ∀ a, BipartiteLists T a) (marked : MarkedSequence F)
    (pools : PoolsBound F) (later : AfterInitial F k) : ExtractRounds F k := by
  apply roundsOfProduction norm lemma6 lists
  refine ⟨later.low,?_⟩
  intro h d hd r hr σ K w s _ ver ver' cov cov' _ _ _ _
  obtain ⟨H,a,s',marks⟩ := marked h d hd r hr σ K w s
  exact (stopMarked norm lemma6 lists pools later s' hd hr ver ver' cov cov' marks).elim
end
end Records
end GS

namespace GS.Records
noncomputable section
variable {g : Graph} {r : ℕ}

structure On (p : Blocks g r) (I : Finset (Fin r)) (H a : ℕ) where
  W : Set p.B
  Y : Set g.V
  sy : Y ⊆ p.X
  A : Type
  J : p.B → Finset A
  names : ∀ u, (J u).Nonempty
  width : ∀ u, (J u).card ≤ a
  tr : ∀ z, p.κ {u | u ∈ W ∧ z ∈ J u} Y ≤ a
  drain : ∀ i ∈ I, ∀ S : Finset g.V, ↑S ⊆ Y →
    (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
    ∀ U ⊆ Y, (∀ y ∈ U, y ∉ S ∧ ∀ z ∈ S, ¬ g.G.Adj y z) →
    ∀ M : Set p.B, M ⊆ W → (∀ z ∈ S, ∃ B, Eligible J (M ∩ p.slice i z) B ∧ B.card = H) →
    p.κ (W ∩ touchedAt p i S) (U \ reached p i U M) ≤ a

def RestrictionMark (F : Graph → Prop) : Prop :=
  ∀ h d, 2 ≤ d → ∀ r, 0 < r → ∀ σ K w, ∀ s : FailedC F d (h+2) r σ K w,
    ∃ H a, ∀ n, ∃ i, ∃ b : On (s.p i) Finset.univ H a, n < (s.p i).κ b.W b.Y
end
end GS.Records

/-! ### Upstream module `GSProof/Restrictions.lean` -/

/-! Restricting a marked configuration to the remaining blocks and rows. -/
namespace GS.Records
open _root_.SimpleGraph
noncomputable section
variable {g : Graph} {r d h K H a σ : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
    {I : Finset (Fin r)}

namespace On
variable (b : On p I H a) (U : Set g.V) (sub : U ⊆ b.Y)

def reduced (sub : U ⊆ b.Y) : Blocks g r := by
  letI := p.fin
  let pos : b.W × Fin r ↪ g.V := ⟨fun z => p.pos (z.1.val,z.2),by
    intro x y e
    have h := p.pos.injective e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.mk.inj h).2⟩
  refine ⟨U,b.W,inferInstance,pos,fun _ h => p.outside _ (b.sy (sub h)),
    fun i x y => p.independent i x.val y.val,
    fun D => p.ρ (Subtype.val '' D),fun _ _ h => p.mono (Set.image_mono h),?_,?_⟩
  · intro D E
    rw [Set.image_union]
    exact p.subadd _ _
  · intro D
    exact (p.card _).trans (Set.ncard_image_le)

theorem regular (reg : p.Regular σ w) : (b.reduced U sub).Regular σ w := by
  let := p.fin
  let q := b.reduced U sub
  constructor
  · intro x hx
    refine (chi_mono _ ?_).trans (reg.1 x (b.sy (sub hx)))
    rintro y ⟨hy,u,⟨i,e⟩,⟨j,e'⟩⟩
    exact ⟨b.sy (sub hy),u.val,⟨i,e⟩,j,e'⟩
  constructor
  · intro D i
    refine (chi_mono _ ?_).trans (reg.2.1 (Subtype.val '' D) i)
    rintro y ⟨⟨hy,u,hu,j,e⟩,no⟩
    refine ⟨⟨b.sy (sub hy),u.val,⟨u,hu,rfl⟩,j,e⟩,?_⟩
    rintro ⟨_,_,⟨v,hv,rfl⟩,e'⟩
    exact no ⟨hy,v,hv,e'⟩
  · intro t D gt
    obtain ⟨E,hE,sz,big⟩ := reg.2.2 t (Subtype.val '' D) gt
    let F := {u : b.W | u.val ∈ E}
    have fe : Subtype.val '' F = E := by
      ext u
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact hv
      · intro hu
        obtain ⟨v,_,rfl⟩ := hE hu
        exact ⟨v,hu,rfl⟩
    refine ⟨F,?_,?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,eq⟩ := hE hv
      exact (Subtype.ext eq : u = v) ▸ hu
    · exact le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h)
        Subtype.val_injective.injOn) sz
    · change t < p.ρ (Subtype.val '' F)
      rw [fe]
      exact big

theorem support (x : g.V) :
    (b.reduced U sub).ρ ((b.reduced U sub).support x) = p.ρ (b.W ∩ p.support x) := by
  apply congrArg p.ρ
  ext u
  constructor
  · rintro ⟨v,⟨i,e⟩,rfl⟩
    exact ⟨v.property,i,e⟩
  · rintro ⟨hw,i,e⟩
    exact ⟨⟨u,hw⟩,⟨i,e⟩,rfl⟩

theorem liftResult (res : (b.reduced U sub).Result d h K) : p.Result d h K := by
  obtain ⟨i,f,inside,leaves⟩ := res
  refine ⟨i,f,?_,?_⟩
  · intro x
    rcases inside x with hx|⟨v,eq⟩
    · exact Or.inl (b.sy (sub hx))
    · exact Or.inr ⟨v.val,eq⟩
  intro x hx
  obtain ⟨hu,gt⟩ := leaves x hx
  refine ⟨b.sy (sub hu),?_⟩
  let q := b.reduced U sub
  change K < p.ρ (Subtype.val '' q.kept (Set.range f ∩ U) (f x)) at gt
  refine gt.trans_le (p.mono ?_)
  rintro _ ⟨v,⟨⟨j,e⟩,no⟩,rfl⟩
  refine ⟨⟨j,e⟩,?_⟩
  rintro y ⟨⟨z,rfl⟩,hy⟩ ne ⟨l,he⟩
  rcases inside z with hz|⟨u,eq⟩
  · exact no (f z) ⟨⟨z,rfl⟩,hz⟩ ne ⟨l,he⟩
  · exact p.outside (u.val,i) (eq ▸ hy)

theorem transfer (D : Set b.W) (E : Set p.B) (V : Set g.V)
    (inc : ∀ u ∈ D, u.val ∈ E) : (b.reduced U sub).κ D V ≤ p.κ E V := by
  apply ((b.reduced U sub).kappa_le _ _ _).mpr
  apply (chi_mono _ _).trans ((p.kappa_le E V _).mp le_rfl)
  rintro y ⟨hy,gt⟩
  refine ⟨hy,?_⟩
  change _ < p.ρ (Subtype.val '' (D ∩ (b.reduced U sub).support y)) at gt
  refine gt.trans_le (p.mono ?_)
  rintro _ ⟨v,⟨hv,i,e⟩,rfl⟩
  exact ⟨inc v hv,i,e⟩
end On

theorem reducedMarks (b : On p Finset.univ H a) (U : Set g.V) (sub : U ⊆ b.Y) :
    Nonempty (Marks (b.reduced U sub) H a) := by
  let q := b.reduced U sub
  let J := fun v : b.W => b.J v.val
  refine ⟨⟨b.A,J,fun v => b.names _,fun v => b.width _,?_,?_⟩⟩
  · intro z
    refine (b.transfer U sub _ _ _ ?_).trans
      ((p.kappa_mono (Set.Subset.refl _) sub).trans (b.tr z))
    exact fun u hu => ⟨u.property,hu⟩
  intro i S hS ind Y hY anti M hall
  let A := Subtype.val '' M
  have am : A ⊆ b.W := by rintro _ ⟨u,_,rfl⟩; exact u.property
  have lift : ∀ z ∈ S, ∃ D, Eligible b.J (A ∩ p.slice i z) D ∧ D.card = H := by
    intro z hz
    obtain ⟨B,hB,sz⟩ := hall z hz
    let f : b.W ↪ p.B := Function.Embedding.subtype _
    refine ⟨B.map f,⟨?_,?_⟩,by erw [Finset.card_map,sz]⟩
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
      exact ⟨⟨v,(hB.1 hv).1,rfl⟩,(hB.1 hv).2⟩
    · intro u hu v hv ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
      exact hB.2 x hx y hy (fun e => ne (congrArg f e))
  have low := b.drain i (Finset.mem_univ _) S (hS.trans sub) ind Y (hY.trans sub) anti A am lift
  refine (b.transfer U sub _ (b.W ∩ touchedAt p i S) _ ?_).trans
    ((p.kappa_mono (Set.Subset.refl _) ?_).trans low)
  · rintro u ⟨z,hz,e⟩
    exact ⟨u.property,z,hz,e⟩
  · rintro y ⟨hy,no⟩
    refine ⟨hy,?_⟩
    rintro ⟨_,_,⟨v,hv,rfl⟩,e⟩
    exact no ⟨hy,v,hv,e⟩

theorem markedOfRestriction {F : Graph → Prop} (mk : RestrictionMark F) :
    MarkedSequence F := by
  intro h d hd r hr σ K w s
  obtain ⟨H,a,large⟩ := mk h d hd r hr σ K w s
  have pick (n : ℕ) : ∃ i, ∃ p : Blocks (s.g i) r,
      p.Regular σ w ∧ n < χ (s.g i).G p.X ∧
      (∀ x ∈ p.X, n < p.ρ (p.support x)) ∧
      ¬ p.Result d (h+2) K ∧ Nonempty (Marks p H a) := by
    obtain ⟨i,b,big⟩ := large n
    obtain ⟨U,sub,gt,rho⟩ := ((s.p i).kappa_large _ _ _).mp big
    refine ⟨i,b.reduced U sub,b.regular U sub (s.reg i),gt,?_,
      fun h => s.fails i (b.liftResult U sub h),reducedMarks b U sub⟩
    intro x hx
    rw [b.support U sub]
    exact rho x hx
  choose i p reg large mass fail marks using pick
  exact ⟨H,a,⟨fun j => s.g (i j),fun j => s.member (i j),p,reg,large,mass,fail⟩,marks⟩
end
end GS.Records

/-! ### Upstream module `GSProof/GeneralMark.lean` -/

/-! Section 4. Process the positions one by one. The row side can have
internal edges. We use Lemma 6 on the independent sets of saturated rows,
and apply the ordinary thin-cover theorem on the resulting bipartite pairs. -/
namespace GS.Records
namespace Drain
open _root_.SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section

variable {Z : Type} {T : SimpleGraph Z} {F : Graph → Prop} {β w : ℕ → ℕ}
  {g : Graph} {r d h k σ K b H a m n : ℕ} {p : Blocks g r}
  {i : Fin r} {I : Finset (Fin r)}

def fence (g : Graph) (S : Set g.V) : SimpleGraph g.V where
  Adj x y := g.G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem free (ht : T.IsTree) (fr : ¬ T ⊴ g.G) (S : Set g.V) : ¬ T ⊴ fence g S := by
  rintro ⟨f⟩
  apply fr
  refine ⟨⟨f.toEmbedding,?_⟩⟩
  intro x y
  change g.G.Adj (f x) (f y) ↔ T.Adj x y
  by_cases eq : x = y
  · simp [eq]
  have inside (x y : Z) (ne : x ≠ y) : f x ∈ S := by
    obtain ⟨u⟩ := ht.connected x y
    cases u with
    | nil => exact (ne rfl).elim
    | cons e _ => exact (f.map_rel_iff.mpr e).2.1
  exact ⟨fun e => f.map_rel_iff.mp ⟨e,inside x y eq,inside y x (Ne.symm eq)⟩,
    fun e => (f.map_rel_iff.mpr e).1⟩

theorem cl (le : g.G.cliqueNum ≤ k) (S : Set g.V) : (fence g S).cliqueNum ≤ k := by
  apply (clique_iff _ _).mpr
  intro s hs
  exact (clique_iff _ _).mp le s ⟨fun _ ha _ hb ne => (hs.isClique ha hb ne).1,hs.card_eq⟩

def v (p : Blocks g r) (i : Fin r) (u : p.B) := p.pos (u,i)
theorem vinj (p : Blocks g r) (i : Fin r) : Function.Injective (v p i) :=
  fun _ _ e => congrArg Prod.fst (p.pos.injective e)

def board (p : Blocks g r) (i : Fin r) := p.X ∪ Set.range (v p i)
def arena (p : Blocks g r) (i : Fin r) := fence g (board p i)

theorem single (p : Blocks g r) (u : p.B) (Y : Set g.V) : p.κ {u} Y ≤ 1 := by
  apply (p.kappa_le _ _ _).mpr
  unfold Blocks.small
  have h (x) : p.ρ ({u} ∩ p.support x) ≤ 1 :=
    (p.card _).trans ((Set.ncard_le_ncard Set.inter_subset_left).trans (by simp))
  simp [not_lt.mpr (h _),chi_zero]

theorem zero (p : Blocks g r) (Y : Set g.V) : p.κ ∅ Y = 0 := by
  exact Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [chi_zero]))

theorem localBlock (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y ⊆ p.X)
    (x : g.V) : p.κ {u | (arena p i).Adj x (v p i u)} Y ≤ σ := by
  by_cases hx : x ∈ p.X
  · refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.1 x hx))
    rintro y ⟨hy,u,hu,e⟩
    exact ⟨sy hy,u,⟨i,hu.1⟩,e⟩
  have eq : {u | (arena p i).Adj x (v p i u)} = ∅ := by
    ext u
    refine iff_of_false (fun h => ?_) (by simp)
    obtain ⟨z,rfl⟩ := h.2.1.resolve_left hx
    exact p.independent i z u h.1
  rw [eq,zero]; omega

set_option maxHeartbeats 2000000 in
theorem localClosed (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y ⊆ p.X)
    (x : g.V) : p.κ {u | Near (arena p i) x (v p i u)} Y ≤ 1+σ := by
  have eq : p.κ {u | x = v p i u} Y ≤ 1 := by
    rcases ({u | x = v p i u} : Set p.B).eq_empty_or_nonempty with e|⟨u,hu⟩
    · rw [e,zero]; omega
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (single p u Y)
    exact fun _ h => vinj _ _ ((Eq.symm h).trans hu)
  exact (p.kappa_subadd _ _ _).trans (Nat.add_le_add eq (localBlock reg i sy x))

theorem farBlock (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y ⊆ p.X)
    (E : Set g.V) : p.κ {u | ¬ Far (arena p i) E (v p i u)} Y ≤ E.ncard * (1+σ) := by
  have hf := Set.toFinite E
  induction E,hf using Set.Finite.induction_on with
  | empty => simp [Far,zero]
  | @insert x E hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx,Nat.succ_mul]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
      (Nat.add_le_add ih (localClosed reg i sy x)))
    intro u hu
    by_contra hn
    apply hu
    rintro y (rfl|hy)
    · exact fun e => hn (.inr e)
    · exact fun e => hn (.inl fun h => h y hy e)

theorem farRow (norm : Normal T k F β) (hg : F g) (p : Blocks g r) (i : Fin r)
    (E : Set g.V) : χ g.G {y | ¬ Far (arena p i) E y} ≤ E.ncard * (1+β 1) := by
  have hf := Set.toFinite E
  induction E,hf using Set.Finite.induction_on with
  | empty => simp [Far,chi_zero]
  | @insert x E hx _ ih =>
    have low := (chi_le _ _ _).mpr (localFromM norm _ hg x)
    rw [Set.ncard_insert_of_notMem hx,Nat.succ_mul]
    refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add ih ((chi_union _ _ _).trans (Nat.add_le_add (nameTrace g.G x) low))))
    intro u hu
    by_contra hn
    apply hu
    rintro y (rfl|hy)
    · rintro (e|e)
      · exact hn (.inr (.inl e.symm))
      · exact hn (.inr (.inr e.1))
    · exact fun e => hn (.inl fun h => h y hy e)

theorem restore (reg : p.Regular σ w)
    (i : Fin r) (M : Set p.B) {Y : Set g.V} (sy : Y ⊆ p.X) :
    p.κ M (Y \ reached p i Y M) ≤ σ := by
  refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.2.1 M i))
  rintro x ⟨⟨hx,no⟩,u,hu,e⟩
  exact ⟨⟨sy hx,u,hu,e⟩,fun h => no ⟨hx,h.2⟩⟩

variable (q : On p I H a)
def domain (p : Blocks g r) (i : Fin r) (A B : Set g.V) :=
  {u | v p i u ∈ B ∧ ∃ y ∈ A, u ∈ p.slice i y}

structure Zone (i : Fin r) (L : ℕ) (u : Pair (arena p i)) where
  X : Set p.B
  Y : Set g.V
  M : Set p.B
  sub : X ⊆ q.W
  vu : u.D = v p i '' X
  rows : u.C ⊆ q.Y
  yd : Y ⊆ q.Y
  mc : M ⊆ q.W
  away : ∀ y ∈ Y, ∀ z ∈ u.C, y ≠ z ∧ ¬ g.G.Adj y z
  miss : ∀ y ∈ Y, ∀ b ∈ M, b ∉ p.slice i y
  sat : ∀ z ∈ u.C, ∃ B, Eligible q.J (M ∩ p.slice i z) B ∧ B.card = L
  val : ∀ A B, u.mu A B = p.κ (domain p i A B) Y

def pair (p : Blocks g r) (i : Fin r) (S : Finset g.V)
    (sy : ↑S ⊆ p.X) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) (X : Set p.B) (Y : Set g.V) :
    Pair (arena p i) where
  C := S
  D := v p i '' X
  mu A B := p.κ (domain p i A B) Y
  empty := by intro; simp [domain,zero]
  empty' := by intro; simp [domain,zero]
  mono := by
    intro A A' B B' hA hB
    apply p.kappa_mono _ (Set.Subset.refl _)
    rintro b ⟨hb,x,hx,e⟩
    exact ⟨hB hb,x,hA hx,e⟩
  sub := by
    intro A B C
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (p.kappa_subadd _ _ _)
    rintro b ⟨hb,h⟩
    exact hb.imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h⟩)
  sub' := by
    intro A B C
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (p.kappa_subadd _ _ _)
    rintro b ⟨hb,x,hx,e⟩
    exact hx.imp (fun h => ⟨hb,x,h,e⟩) (fun h => ⟨hb,x,h,e⟩)
  sep := Set.disjoint_left.mpr (by
    rintro _ h ⟨u,_,rfl⟩
    exact p.outside _ (sy h))
  indep := (arena p i).isIndepSet_iff.mpr fun x hx y hy _ h => ind x hx y hy h.1

variable {L : ℕ} {u : Pair (arena p i)}
theorem dx (z : Zone q i L u) {b : p.B} (hb : v p i b ∈ u.D) : b ∈ z.X := by
  rw [z.vu] at hb
  obtain ⟨b',hb',e⟩ := hb
  exact vinj _ _ e ▸ hb'

def world (reg : p.Regular σ w) (i : Fin r) (L : ℕ) : World (arena p i) (1+σ) where
  ok u := Nonempty (Zone q i L u)
  trim := by
    rintro u ⟨z⟩ A B ha hb
    refine ⟨⟨{b | v p i b ∈ B},z.Y,z.M,fun _ h => z.sub (dx q z (hb h)),?_,
      ha.trans z.rows,z.yd,z.mc,fun y hy x hx => z.away y hy x (ha hx),z.miss,
      fun x hx => z.sat x (ha hx),z.val⟩⟩
    apply Set.Subset.antisymm _ (by rintro _ ⟨b,hb,rfl⟩; exact hb)
    intro y hy
    have h := hb hy
    rw [z.vu] at h
    obtain ⟨b,_,rfl⟩ := h
    exact ⟨b,hy,rfl⟩
  point := by
    rintro u ⟨z⟩ y hy
    rw [z.val]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      (localClosed reg i (z.yd.trans q.sy) y)
    rintro b ⟨_,x,(rfl : x = y),e⟩
    exact Or.inr ⟨e,Or.inl (q.sy (z.rows hy)),Or.inr ⟨b,rfl⟩⟩
  cost := by
    rintro u ⟨z⟩ E
    rw [z.val]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      (farBlock reg i (z.yd.trans q.sy) E)
    exact fun _ h => h.1.2

theorem drainOld {X : Set p.B} {Y : Set g.V} (xw : X ⊆ q.W) (yy : Y ⊆ q.Y)
    (hi : i ∈ I) {S : Finset g.V} (sy : ↑S ⊆ Y) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y)
    {U : Set g.V} (su : U ⊆ Y) (sep : ∀ y ∈ U, y ∉ S ∧ ∀ z ∈ S, ¬ g.G.Adj y z)
    {M : Set p.B} (mx : M ⊆ X) (hh : H ≤ L)
    (sat : ∀ z ∈ S, ∃ B, Eligible q.J (M ∩ p.slice i z) B ∧ B.card = L) :
    p.κ (X ∩ touchedAt p i S) (U \ reached p i U M) ≤ a := by
  refine (p.kappa_mono (Set.inter_subset_inter_left _ xw) (Set.Subset.refl _)).trans
    (q.drain i hi S (sy.trans yy) ind U (su.trans yy) sep M (mx.trans xw) ?_)
  intro z hz
  obtain ⟨B,hB,ct⟩ := sat z hz
  obtain ⟨C,cb,hc⟩ := Finset.exists_subset_card_eq (hh.trans ct.ge)
  exact ⟨C,eligible_subset _ cb hB,hc⟩

def Bounded (p : Blocks g r) (I : Finset (Fin r)) (L a n : ℕ) :=
  ∀ f : On p I L a, p.κ f.W f.Y ≤ n

theorem extract (reg : p.Regular σ w) (hl : H ≤ L)
    (fail : Bounded p (insert i I) L (a+(m+σ)) n)
    (X : Set p.B) (A : Set g.V) (xw : X ⊆ q.W) (ay : A ⊆ q.Y)
    (big : n < p.κ X A) :
    ∃ u : Pair (arena p i), ∃ z : Zone q i L u,
      m < u.total ∧ u.C ⊆ A ∧ z.X ⊆ X ∧ z.Y ⊆ A := by
  have bad : ¬ (∀ S : Finset g.V, ↑S ⊆ A →
      (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
      ∀ U ⊆ A, (∀ y ∈ U, y ∉ S ∧ ∀ z ∈ S, ¬ g.G.Adj y z) →
      ∀ M ⊆ X, (∀ z ∈ S, ∃ B, Eligible q.J (M ∩ p.slice i z) B ∧ B.card = L) →
      p.κ (X ∩ touchedAt p i S) (U \ reached p i U M) ≤ a+(m+σ)) := by
    intro yes
    refine big.not_ge (fail ⟨X,A,ay.trans q.sy,q.A,q.J,q.names,
      fun b => (q.width b).trans (by omega),?_,?_⟩)
    · intro c
      refine (p.kappa_mono ?_ ay).trans ((q.tr c).trans (by omega))
      exact fun _ h => ⟨xw h.1,h.2⟩
    · intro j hj S sy ind U su sep M mx sat
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact yes S sy ind U su sep M mx sat
      · exact (drainOld q xw ay h sy ind su sep mx hl sat).trans (by omega)
  push Not at bad
  obtain ⟨S,sa,ind,U,ua,apart,M,mx,sat,large⟩ := bad
  let V := (X ∩ touchedAt p i S) \ M
  let Y := U \ reached p i U M
  have mass : m < p.κ V Y := by
    have inc : X ∩ touchedAt p i S ⊆ V ∪ M :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
    have le := (p.kappa_mono inc (Set.Subset.refl Y)).trans ((p.kappa_subadd _ _ _).trans
      (Nat.add_le_add le_rfl (restore reg i M (ua.trans (ay.trans q.sy)))))
    change a+(m+σ) < p.κ _ Y at large
    omega
  refine ⟨pair p i S (sa.trans (ay.trans q.sy)) ind V Y,
    ⟨V,Y,M,fun _ h => xw h.1.1,rfl,sa.trans ay,fun _ h => ay (ua h.1),mx.trans xw,
      fun y hy z hz => ⟨fun e => (apart y hy.1).1 (e.symm ▸ hz),(apart y hy.1).2 z hz⟩,
      fun _ hy b hb e => hy.2 ⟨hy.1,b,hb,e⟩,sat,fun _ _ => rfl⟩,?_,sa,
      fun _ h => h.1.1,fun _ h => ua h.1⟩
  exact mass.trans_le (p.kappa_mono (fun b h => ⟨⟨b,h,rfl⟩,h.1.2⟩) (Set.Subset.refl _))

variable (norm : Normal T k F β) (ht : T.IsTree)

theorem second (norm : Normal T k F β) (hg : F g) (reg : p.Regular σ w) (hl : H ≤ L)
    (fail : Bounded p (insert i I) L (a+(m+σ)) n)
    (u : Pair (arena p i)) (z : Zone q i L u) (E : Set g.V) (few : E.ncard ≤ b)
    (big : n+b*(1+β 1) < u.total) :
    ∃ j : Pair (arena p i), Nonempty (Zone q i L j) ∧ m < j.total ∧ j.D ⊆ u.D ∧
      (∀ y ∈ j.C, y ∉ u.C ∧ Far (arena p i) E y) ∧
      ∀ Z ⊆ j.D, j.mu j.C Z ≤ u.mu u.C Z := by
  let X := domain p i u.C u.D
  let A := {y | y ∈ z.Y ∧ Far (arena p i) E y}
  let B := {y | ¬ Far (arena p i) E y}
  have low : p.κ X B ≤ b*(1+β 1) := by
    refine (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans
      ((farRow norm hg p i E).trans (Nat.mul_le_mul_right _ few)))
  have large : n < p.κ X A := by
    have cov : z.Y ⊆ A ∪ B :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,not_not.mp hn⟩
    have le := (p.kappa_mono (Set.Subset.refl X) cov).trans (p.kappa_subadd_rows _ _ _)
    rw [Pair.total,z.val] at big
    change n+b*(1+β 1) < p.κ X z.Y at big
    omega
  obtain ⟨j,t,h,ja,tx,ta⟩ := extract q reg hl fail X A
    (fun _ h => z.sub (dx q z h.1)) (fun _ h => z.yd h.1) large
  refine ⟨j,⟨t⟩,h,?_,fun y hy => ⟨fun h => (z.away y (ja hy).1 y h).1 rfl,(ja hy).2⟩,?_⟩
  · rw [t.vu]
    rintro _ ⟨x,hx,rfl⟩
    exact (tx hx).1
  intro Z hz
  rw [t.val,z.val]
  exact p.kappa_mono (fun b h => ⟨h.1,(tx (dx q t (hz h.1))).2⟩) (fun _ h => (ta h).1)

variable {G : ℕ → Graph} {P : ∀ n, Blocks (G n) r} (Q : ∀ n, On (P n) I H a)

def system (norm : Normal T k F β) (ht : T.IsTree)
    (hg : ∀ n, F (G n)) (reg : ∀ n, (P n).Regular σ w)
    (hl : H ≤ L) (fail : ∀ m, ∃ n, ∀ j, Bounded (P j) (insert i I) L (a+(m+σ)) n)
    (big : ∀ n, n < (P n).κ (Q n).W (Q n).Y) :
    System T (1+σ) where
  I := ℕ
  g j := ⟨(G j).V,(G j).fin,arena (P j) i⟩
  free j := free ht (norm.free _ (hg j)) _
  w j := world (Q j) (reg j) i L
  large := by
    intro m
    obtain ⟨n,hn⟩ := fail m
    obtain ⟨u,z,gt,_⟩ := extract (Q n) (reg n) hl (hn n) _ _
      (Set.Subset.refl _) (Set.Subset.refl _) (big n)
    exact ⟨n,u,⟨z⟩,gt⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := fail m
    refine ⟨n+b*(1+β 1),?_⟩
    rintro j u ⟨z⟩ gt E few
    exact second (Q j) norm (hg j) (reg j) hl (hn j) u z E few gt

variable {q}

theorem indC (z : Zone q i L u) {x y : g.V} (hx : x ∈ u.C) (hy : y ∈ u.C) :
    ¬ g.G.Adj x y := by
  intro e
  exact (arena p i).isIndepSet_iff.mp u.indep hx hy e.ne
    ⟨e,.inl (q.sy (z.rows hx)),.inl (q.sy (z.rows hy))⟩

theorem indD (z : Zone q i L u) {x y : g.V} (hx : x ∈ u.D) (hy : y ∈ u.D) :
    ¬ g.G.Adj x y := by
  rw [z.vu] at hx hy
  obtain ⟨a,_,rfl⟩ := hx
  obtain ⟨b,_,rfl⟩ := hy
  exact p.independent _ _ _

def host (z : Zone q i L u) : BipHost where
  g := ⟨g.V,g.fin,fence g (u.C ∪ u.D)⟩
  side x := decide (x ∈ u.C)
  split := by
    rintro x y ⟨e,hx,hy⟩ eq
    have he : x ∈ u.C ↔ y ∈ u.C := by simpa using eq
    by_cases h : x ∈ u.C
    · exact indC z h (he.mp h) e
    exact indD z (hx.resolve_left h) (hy.resolve_left (mt he.mpr h)) e
  mass _ _ := 0
  empty _ := rfl
  mono _ _ _ _ := le_rfl
  subadd _ _ _ := le_rfl

def cover (z : Zone q i L u) (low : ∀ x ∈ u.D, u.value x ≤ b) :
    Mark.Cover (host z) true b where
  C := u.C
  D := u.D ∩ Mark.nb (host z) u.C
  sc _ h := decide_eq_true h
  sd _ h := by
    change decide (_ ∈ u.C) ≠ true
    intro e
    exact Set.disjoint_left.mp u.sep (of_decide_eq_true e) h.1
  ν B := p.κ (v p i ⁻¹' B) z.Y
  zero := zero p z.Y
  mono _ _ h := p.kappa_mono (Set.preimage_mono h) (Set.Subset.refl _)
  sub A B := p.kappa_subadd (v p i ⁻¹' A) (v p i ⁻¹' B) z.Y
  cov _ h := h.2
  shadow x hx := by
    have le := low x hx.1
    erw [Pair.value,z.val] at le
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans le
    rintro a ⟨ha,y,⟨hy,e⟩,e'⟩
    obtain ⟨a',_,eq⟩ := (show x ∈ v p i '' z.X by rw [← z.vu]; exact hx.1)
    subst x
    exact ⟨ha.1,y,⟨hy,e.1,Or.inr ⟨a',rfl⟩,Or.inl (q.sy (z.rows hy))⟩,e'.1⟩

theorem total (z : Zone q i L u) (low : ∀ x ∈ u.D, u.value x ≤ b) :
    u.total ≤ (cover z low).ν (cover z low).D := by
  rw [Pair.total,z.val]
  refine p.kappa_mono ?_ (Set.Subset.refl _)
  rintro a ⟨ha,y,hy,e⟩
  exact ⟨ha,y,hy,e,Or.inl hy,Or.inr ha⟩

structure Rev (q : On p I H a) (q' : On p I H b) (i : Fin r) (L : ℕ) : Prop where
  src : q'.W ⊆ q.W
  tgt : q'.Y ⊆ q.Y
  old : ∀ x y, Disjoint (q'.J x) (q'.J y) → Disjoint (q.J x) (q.J y)
  lift : ∀ x ∈ q'.W, ∃ z ∈ q.Y, (∀ y ∈ q'.Y, z ≠ y ∧ ¬ g.G.Adj z y) ∧ x ∈ p.slice i z ∧
    (∀ y ∈ q'.W, Disjoint (q'.J x) (q'.J y) → y ∉ p.slice i z) ∧
    ∃ M ⊆ q.W, ∃ B, Eligible q.J (M ∩ p.slice i z) B ∧ B.card = L ∧
      ∀ y ∈ q'.Y, ∀ c ∈ M, c ∉ p.slice i y

variable {t : ℕ}
theorem advance (z : Zone q i L u) {low : ∀ x ∈ u.D, u.value x ≤ b}
    (a' : Mark.Thin (cover z low) t) :
    ∃ q' : On p I H (a+(t+t)), Rev q q' i L ∧ p.κ q'.W q'.Y = (cover z low).ν a'.V := by
  let X := v (g := g) p i ⁻¹' a'.V
  have get : ∀ x, x ∈ X → ∃ y ∈ a'.U, (host z).g.G.Adj y (v (g := g) p i x) :=
    fun _ h => a'.cov h
  let r := fun x => if hx : x ∈ X then (get x hx).choose else v (g := g) p i x
  have hr (x) (hx : x ∈ X) : r x ∈ a'.U ∧ (host z).g.G.Adj (r x) (v (g := g) p i x) := by
    have eq : r x = (get x hx).choose := dite_eq_left hx
    erw [eq]
    exact (get x hx).choose_spec
  let D := fun x => a'.I (v (g := g) p i x) ∪ a'.K (r x)
  let J := fun x => ((q.J x).map (Function.Embedding.inl (β := a'.A))) ∪
    ((D x).map Function.Embedding.inr)
  have xw : X ⊆ q.W := fun _ h => z.sub (dx q z (a'.vd h).1)
  have old : ∀ x y, Disjoint (J x) (J y) → Disjoint (q.J x) (q.J y) := by
    intro x y dis
    exact Finset.disjoint_left.mpr fun c hx hy => Finset.disjoint_left.mp dis
      (show Sum.inl c ∈ J x by simp [J,hx])
      (by simp [J,hy])
  let q' : On p I H (a+(t+t)) := by
    refine ⟨X,z.Y,z.yd.trans q.sy,q.A ⊕ a'.A,J,?_,?_,?_,?_⟩
    · intro x
      obtain ⟨c,hc⟩ := q.names x
      exact ⟨Sum.inl c,by simp [J,hc]⟩
    · intro x
      exact (Finset.card_union_le _ _).trans (by
        simpa using Nat.add_le_add (q.width x)
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (a'.widthI (v (g := g) p i x)) (a'.widthK (r x)))))
    · rintro (c|c)
      · refine (p.kappa_mono ?_ z.yd).trans ((q.tr c).trans (by omega))
        exact fun _ h => ⟨xw h.1,by simpa [J,GS.inlValue,GS.inrValue] using h.2⟩
      · refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
          ((Nat.add_le_add (a'.trI c) (a'.trK c)).trans (by omega)))
        rintro x ⟨hx,hc⟩
        have hh : c ∈ D x := by simpa [J,GS.inlValue,GS.inrValue] using hc
        exact (Finset.mem_union.mp hh).imp (And.intro hx) (fun h =>
          ⟨hx,r x,⟨(hr x hx).1,h⟩,(hr x hx).2⟩)
    · intro j hj S sy ind U su sep M mx sat
      refine (drainOld q xw z.yd hj sy ind su sep mx le_rfl ?_).trans (by omega)
      intro y hy
      obtain ⟨B,hB,sz⟩ := sat y hy
      exact ⟨B,⟨hB.1,fun _ hi _ hk ne => old _ _ (hB.2 _ hi _ hk ne)⟩,sz⟩
  refine ⟨q',⟨xw,z.yd,old,?_⟩,rfl⟩
  intro x hx
  have hc : r x ∈ u.C := a'.uc (hr x hx).1
  obtain ⟨B,hB,cnt⟩ := z.sat _ hc
  refine ⟨r x,z.rows hc,fun y hy => ⟨(z.away y hy _ hc).1.symm,
    fun e => (z.away y hy _ hc).2 e.symm⟩,(hr x hx).2.1,?_,z.M,z.mc,B,hB,cnt,z.miss⟩
  intro y hy dis e
  have edge : (host z).g.G.Adj (r x) (v (g := g) p i y) :=
    ⟨e,Or.inl hc,Or.inr (a'.vd hy).1⟩
  obtain ⟨c,hl,hc'⟩ := Finset.not_disjoint_iff.mp (a'.cross _ (hr x hx).1 _ hy edge)
  change Disjoint (J x) (J y) at dis
  exact Finset.disjoint_left.mp dis
    (show Sum.inr c ∈ J x by simp [J,D,hl])
    (by simp [J,D,hc'])

theorem fair [Finite Z] (ht : T.IsTree) : Mark.Fair T true (fun _ _ _ => True) := by
  have h : Mark.Fair T true (Mark.Trees T 0) :=
    Mark.fairNext (Mark.inductionMark ht (Set.univ : Set Z).ncard 1 (by omega) _)
  intro b G C fg _ big
  refine h b G C fg ?_ big
  intro j
  refine ⟨⟨fun x => {x},fun _ _ => rfl,fun _ _ _ h ne => (ne h).elim,?_,?_⟩⟩
  · rintro x hx y hy ne _ (rfl : _ = x) _ (rfl : _ = y)
    exact fun h => h.elim ne fun e => (G j).split e
      (boolMatch ((C j).sd _ hx).symm ((C j).sd _ hy).symm)
  · intro x hx y S t h
    have := Set.ncard_lt_ncard (show ∅ ⊂ S from ⟨Set.empty_subset _,fun e => e (root_mem t)⟩)
    omega

theorem round [Finite Z] (norm : Normal T k F β) (ht : T.IsTree)
    (hg : ∀ n, F (G n)) (reg : ∀ n, (P n).Regular σ w)
    (hl : H ≤ L) (fail : ∀ m, ∃ n, ∀ j, Bounded (P j) (insert i I) L (a+(m+σ)) n)
    (big : ∀ n, n < (P n).κ (Q n).W (Q n).Y) :
    ∃ t, ∀ m, ∃ j, ∃ c : On (P j) I H t, Rev (Q j) c i L ∧ m < (P j).κ c.W c.Y := by
  let R := system Q norm ht hg reg hl fail big
  obtain ⟨b,hb⟩ := GS.Shadow.lemma6 ht R k (fun j => cl (norm.clique _ (hg j)) _) epsilonNet
  have pick (m : ℕ) : ∃ j, ∃ u : Pair (arena (P j) i), ∃ _ : Zone (Q j) i L u,
      m < u.total ∧ ∀ x ∈ u.D, u.value x ≤ b := by
    obtain ⟨j,u,⟨z⟩,hu,low⟩ := hb m
    exact ⟨j,u,z,hu,low⟩
  choose j u z hu low using pick
  let c := fun m => cover (z m) (low m)
  obtain ⟨t,thin⟩ := fair ht b (fun m => host (z m)) c
    (fun m => free ht (norm.free _ (hg (j m))) _) (fun _ => trivial)
    (fun m => (hu m).trans_le (total (z m) (low m)))
  refine ⟨a+(t+t),?_⟩
  intro m
  obtain ⟨n,f,hf⟩ := thin m
  obtain ⟨q',rev,eq⟩ := advance (z n) f
  exact ⟨j n,q',rev,by rw [eq]; exact hf⟩

variable {x y : Z} {E O R : Set Z}

structure Placed (q : On p I H a) (i : Fin r) (T : SimpleGraph Z) (E O : Set Z) where
  e : Z → p.B
  o : Z → g.V
  src : ∀ x ∈ E, e x ∈ q.W
  tgt : ∀ y ∈ O, o y ∈ q.Y
  dis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (q.J (e x)) (q.J (e y))
  inj : Set.InjOn o O
  ind : ∀ x ∈ O, ∀ y ∈ O, ¬ g.G.Adj (o x) (o y)
  adj : ∀ x ∈ E, ∀ y ∈ O, e x ∈ p.slice i (o y) ↔ T.Adj y x

theorem complete (st : Mark.Start T E O) (eq : E ∪ O = Set.univ)
    (u : Placed q i T E O) : T ⊴ g.G := by
  let j := fun x => if x ∈ E then v p i (u.e x) else u.o x
  have eo (x) (hx : x ∉ E) : x ∈ O := Or.resolve_left (show x ∈ E ∪ O by simp [eq]) hx
  have ne (x) (y) (hy : y ∈ O) : v p i (u.e x) ≠ u.o y :=
    fun e => p.outside _ (e.symm ▸ q.sy (u.tgt y hy))
  refine ⟨⟨⟨j,?_⟩,?_⟩⟩
  · intro x y e
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false] at e
    · by_contra h
      obtain ⟨a,ha⟩ := q.names (u.e x)
      exact Finset.disjoint_left.mp (u.dis x hx y hy h) ha (vinj p i e ▸ ha)
    · exact (ne x y (eo y hy) e).elim
    · exact (ne y x (eo x hx) e.symm).elim
    · exact u.inj (eo x hx) (eo y hy) e
  · intro x y
    change g.G.Adj (j x) (j y) ↔ _
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false]
    · exact iff_of_false (p.independent i _ _) (st.even x hx y hy)
    · rw [g.G.adj_comm,T.adj_comm]; exact u.adj x hx y (eo y hy)
    · exact u.adj y hy x (eo x hx)
    · exact iff_of_false (u.ind x (eo x hx) y (eo y hy)) (st.odd x (eo x hx) y (eo y hy))

theorem lift [Fintype Z] {q' : On p I H t} (gr : Mark.Grow T E O x y R)
    (step : Rev q q' i (H + (Fintype.card Z * a + Fintype.card Z))) (u : Placed q' i T E O) :
    Nonempty (Placed q i T (E ∪ R) (insert y O)) := by
  obtain ⟨z,hz,na,ea,miss,M,mc,B,hB,big,away⟩ := step.lift _ (u.src x gr.xe)
  let D := Finset.univ.biUnion fun j => q.J (u.e j)
  let n := Fintype.card Z
  have width : D.card + n ≤ B.card := by
    rw [big]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add_right (Finset.card_biUnion_le_card_mul _ _ a (fun _ _ => q.width _)) _
  obtain ⟨A,ab,cnt,good⟩ := avoidUsed q.J B D hB.2 n width
  let r := (Fintype.equivOfCardEq (α := Z) (β := A) (by simpa [n] using cnt.symm))
  let k := fun j => (r j).val
  have kb j : k j ∈ B := ab (r j).property
  have kd j l : Disjoint (q.J (k j)) (q.J (u.e l)) :=
    (good _ (r j).property).mono_right (Finset.subset_biUnion_of_mem
      (fun j => q.J (u.e j)) (Finset.mem_univ l))
  have ok j l (hl : l ∈ O) : k j ∉ p.slice i (u.o l) :=
    away _ (u.tgt l hl) _ (hB.1 (kb j)).1
  let e := fun j => if j ∈ E then u.e j else k j
  let o := fun j => if j = y then z else u.o j
  have ek (j) (hj : j ∈ R) : e j = k j := ite_eq_right fun h => gr.fresh _ hj (.inl h)
  have oo (j) (hj : j ∈ O) : o j = u.o j :=
    ite_eq_right fun (h : j = y) => gr.out (.inr (h ▸ hj))
  refine ⟨⟨e,o,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro j (hj|hj)
    · rw [show e j = u.e j from ite_eq_left hj]; exact step.src (u.src j hj)
    · rw [ek j hj]; exact mc (hB.1 (kb j)).1
  · rintro j (rfl|hj)
    · simpa [o] using hz
    · rw [oo _ hj]; exact step.tgt (u.tgt _ hj)
  · rintro j (hj|hj) l (hl|hl) hn
    · simp only [e,hj,hl,ite_true]; exact step.old _ _ (u.dis j hj l hl hn)
    · rw [ek l hl,show e j = u.e j from ite_eq_left hj]; exact (kd l j).symm
    · rw [ek j hj,show e l = u.e l from ite_eq_left hl]; exact kd j l
    · rw [ek j hj,ek l hl]
      exact hB.2 _ (kb j) _ (kb l) (fun h => hn (r.injective (Subtype.ext h)))
  · rintro j (rfl|hj) l (rfl|hl) he
    · rfl
    · rw [oo _ hl,show o _ = z from ite_eq_left rfl] at he
      exact ((na _ (u.tgt _ hl)).1 he).elim
    · rw [oo _ hj,show o _ = z from ite_eq_left rfl] at he
      exact ((na _ (u.tgt _ hj)).1 he.symm).elim
    · rw [oo _ hj,oo _ hl] at he; exact u.inj hj hl he
  · rintro j (rfl|hj) l (rfl|hl)
    · exact g.G.loopless.irrefl _
    · rw [oo _ hl,show o _ = z from ite_eq_left rfl]; exact (na _ (u.tgt _ hl)).2
    · rw [oo _ hj,show o _ = z from ite_eq_left rfl]; exact fun e => (na _ (u.tgt _ hj)).2 e.symm
    · rw [oo _ hj,oo _ hl]; exact u.ind _ hj _ hl
  · rintro j (hj|hj) l (rfl|hl)
    · rw [show e j = u.e j from ite_eq_left hj,show o _ = z from ite_eq_left rfl,gr.leaf j hj]
      exact ⟨fun h => by_contra fun hn => miss _ (u.src j hj) (u.dis x gr.xe j hj (Ne.symm hn)) h,
        by rintro rfl; exact ea⟩
    · rw [show e j = u.e j from ite_eq_left hj,oo _ hl]; exact u.adj j hj _ hl
    · rw [ek j hj,show o _ = z from ite_eq_left rfl]
      exact iff_of_true (hB.1 (kb j)).2 (gr.att _ hj)
    · rw [ek j hj,oo _ hl]; exact iff_of_false (ok j l hl) (gr.avoid j hj l hl)

def Fails (P : ∀ n, Blocks (G n) r) (J : Finset (Fin r)) :=
  ∀ L a, ∃ n, ∀ j, Bounded (P j) J L a n

def Force (T : SimpleGraph Z) (F : Graph → Prop) (I : Finset (Fin r)) (i : Fin r)
    (E O : Set Z) :=
  ∀ H a σ w (G : ℕ → Graph) (P : ∀ n, Blocks (G n) r) (Q : ∀ n, On (P n) I H a),
    (∀ j, F (G j)) → (∀ j, (P j).Regular σ w) →
    (∀ j, j < (P j).κ (Q j).W (Q j).Y) → Fails P (insert i I) →
    ∃ j, Nonempty (Placed (Q j) i T E O)

theorem one (T : SimpleGraph Z) (F : Graph → Prop) (I : Finset (Fin r)) (i : Fin r)
    (x : Z) : Force T F I i {x} ∅ := by
  intro H a σ w G P Q _ _ big _
  have ne : (Q 0).W.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    have h := big 0
    rw [e,zero] at h
    omega)
  obtain ⟨b,hb⟩ := ne
  exact ⟨0,⟨⟨fun _ => b,fun _ => v (P 0) i b,fun _ _ => hb,by simp,by simp,
    by simp [Set.InjOn],by simp,by simp⟩⟩⟩

theorem more [Fintype Z] (norm : Normal T k F β) (ht : T.IsTree)
    (gr : Mark.Grow T E O x y R) (ih : Force T F I i E O) :
    Force T F I i (E ∪ R) (insert y O) := by
  intro H a σ w G P Q hg reg big fail
  let L := H + (Fintype.card Z * a + Fintype.card Z)
  obtain ⟨t,h⟩ := round Q norm ht hg reg (show H ≤ L from Nat.le_add_right _ _)
    (fun m => fail L (a+(m+σ))) big
  choose j V rev large using h
  have bad : Fails (fun m => P (j m)) (insert i I) := by
    intro L a
    obtain ⟨n,hn⟩ := fail L a
    exact ⟨n,fun m => hn _⟩
  obtain ⟨m,⟨u⟩⟩ := ih H t σ w (fun m => G (j m)) (fun m => P (j m)) V
    (fun _ => hg _) (fun _ => reg _) large bad
  exact ⟨j m,lift gr (rev m) u⟩

theorem full [Fintype Z] (norm : Normal T k F β) (ht : T.IsTree)
    (I : Finset (Fin r)) (i : Fin r) :
    ∃ E O, Mark.Start T E O ∧ E ∪ O = Set.univ ∧ Force T F I i E O := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let S := Finset.univ.filter fun O : Finset Z => ∃ E, Mark.Start T E O ∧ Force T F I i E O
  have st : Mark.Start T {x} ∅ :=
    ⟨⟨x,rfl⟩,by simp,by simp,by simp,by simp,by simp⟩
  have ns : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (show ∃ E, Mark.Start T E ∅ ∧ Force T F I i E ∅ from ⟨_,st,one _ _ _ _ x⟩)⟩⟩
  obtain ⟨O,hO,mx⟩ := S.exists_max_image Finset.card ns
  obtain ⟨E,st,force⟩ := (Finset.mem_filter.mp hO).2
  refine ⟨E,O,st,?_,force⟩
  by_contra hn
  obtain ⟨x,y,R,gr,st'⟩ := Mark.grow ht st hn
  have le := mx (insert y O) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [Finset.coe_insert]
    exact ⟨_,st',more norm ht gr force⟩⟩)
  rw [Finset.card_insert_of_notMem (show y ∉ O from fun h => gr.out (.inr h))] at le
  omega

theorem step [Finite Z] (norm : Normal T k F β) (ht : T.IsTree)
    (hg : ∀ j, F (G j)) (reg : ∀ j, (P j).Regular σ w)
    (big : ∀ j, j < (P j).κ (Q j).W (Q j).Y) (i : Fin r) :
    ∃ L t, ∀ n, ∃ j, ∃ v : On (P j) (insert i I) L t, n < (P j).κ v.W v.Y := by
  let _ := Fintype.ofFinite Z
  obtain ⟨E,O,st,eq,force⟩ := full norm ht I i
  by_contra! bad
  obtain ⟨j,⟨u⟩⟩ := force H a σ w G P Q hg reg big bad
  exact norm.free _ (hg j) (complete st eq u)

def init (p : Blocks g r) : On p ∅ 1 1 where
  W := Set.univ
  Y := p.X
  sy := Set.Subset.refl _
  A := p.B
  J u := {u}
  names := by simp
  width := by simp
  tr := by
    intro u
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (single p u p.X)
    exact fun _ h => (Finset.mem_singleton.mp h.2).symm
  drain := by simp

theorem many [Finite Z] (norm : Normal T k F β) (ht : T.IsTree)
    (s : FailedC F d h r σ K w) (I : Finset (Fin r)) :
    ∃ H a, ∀ n, ∃ j, ∃ v : On (s.p j) I H a, n < (s.p j).κ v.W v.Y := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨1,1,fun n => ⟨n,init (s.p n),((s.p n).kappa_large _ _ _).mpr
      ⟨(s.p n).X,Set.Subset.refl _,s.large n,?_⟩⟩⟩
    intro y hy
    simpa [init] using s.support n y hy
  | @insert i I _ ih =>
    obtain ⟨H,a,large⟩ := ih
    choose j V big using large
    obtain ⟨L,t,pick⟩ := step V norm ht (fun n => s.member (j n)) (fun n => s.reg (j n)) big i
    refine ⟨L,t,?_⟩
    intro n
    obtain ⟨m,u,h⟩ := pick n
    exact ⟨j m,u,h⟩

end
end Drain

theorem markedSequence {W : Type} [Finite W] {T : SimpleGraph W} {k F β}
    (ht : T.IsTree) (a : Normal T k F β) : MarkedSequence F := by
  apply markedOfRestriction
  intro h d _ r _ σ K w s
  exact Drain.many a ht s Finset.univ

end GS.Records

/-! ### Upstream module `GSProof/Serving.lean` -/

namespace GS
namespace Records
open _root_.SimpleGraph Layer
open scoped Classical
noncomputable section
namespace Serving

variable {A B : Type} {J T : B → Finset A} {R : Set B} {u m n : ℕ}

/-- A quantitative version of erasing common entries, keeping track of
the side on which each common entry occurs. The target size can depend
on the eventual uniform trace bound. -/
theorem peel (u : ℕ) (q : ℕ → ℕ) :
    ∃ l, ∀ {A B : Type} (J T : B → Finset A) (R : Set B) (μ : Set B → ℕ),
      μ ∅ = 0 → Monotone μ → (∀ U V, μ (U ∪ V) ≤ μ U + μ V) →
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      l < μ R →
      ∃ S ⊆ R, ∃ D : Finset A, ∃ b, q b < μ S ∧
        (∀ x ∈ S, D ⊆ J x ∪ T x) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ J x, a ∈ T y → a ∉ D) ∧
        ∀ a, μ {x | x ∈ S ∧ a ∈ (J x ∪ T x) \ D} ≤ b := by
  induction u with
  | zero =>
    refine ⟨q 0,?_⟩
    intro A B J T R μ zero mono add width safe big
    refine ⟨R,Set.Subset.refl _,∅,0,big,by simp,by simp,?_⟩
    intro a
    have e : {x | x ∈ R ∧ a ∈ (J x ∪ T x) \ ∅} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx,h⟩
      simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (width x hx))] at h
    rw [e]
    exact zero.le
  | succ u ih =>
    obtain ⟨l,ih⟩ := ih
    refine ⟨q (l+l),?_⟩
    intro A B J T R μ zero mono add width safe big
    by_cases low : ∀ a, μ {x | x ∈ R ∧ a ∈ J x ∪ T x} ≤ l+l
    · exact ⟨R,Set.Subset.refl _,∅,l+l,big,by simp,by simp,by simpa using low⟩
    push Not at low
    obtain ⟨a,ha⟩ := low
    have choose : ∃ S ⊆ R, l < μ S ∧ ((∀ x ∈ S, a ∈ J x) ∨ (∀ x ∈ S, a ∈ T x)) := by
      let U := {x | x ∈ R ∧ a ∈ J x}
      let V := {x | x ∈ R ∧ a ∈ T x}
      have inc : {x | x ∈ R ∧ a ∈ J x ∪ T x} ⊆ U ∪ V := fun x hx =>
        (Finset.mem_union.mp hx.2).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨hx.1,h⟩)
      by_cases hi : l < μ U
      · exact ⟨U,Set.sep_subset _ _,hi,Or.inl (fun _ h => h.2)⟩
      have bound := ha.trans_le ((mono inc).trans (add U V))
      exact ⟨V,Set.sep_subset _ _,by omega,Or.inr (fun _ h => h.2)⟩
    obtain ⟨S,sub,hs,side⟩ := choose
    have mem (x) (hx : x ∈ S) : a ∈ J x ∪ T x :=
      Finset.mem_union.mpr (side.imp (fun h => h _ hx) (fun h => h _ hx))
    have eq (x) : (J x).erase a ∪ (T x).erase a = (J x ∪ T x).erase a := by
      ext; simp; tauto
    have small (x) (hx : x ∈ S) : ((J x).erase a ∪ (T x).erase a).card ≤ u := by
      rw [eq,Finset.card_erase_of_mem (mem x hx)]
      have := width x (sub hx)
      omega
    obtain ⟨Z,hz,D,b,gt,common,ok,cost⟩ :=
      ih (fun x => (J x).erase a) (fun x => (T x).erase a) S μ zero mono add small
        (fun x hx => (safe x (sub hx)).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hs
    refine ⟨Z,hz.trans sub,insert a D,b,gt,?_,?_,?_⟩
    · intro x hx
      have lo := common x hx
      rw [eq] at lo
      exact Finset.insert_subset (mem x (hz hx)) (lo.trans (Finset.erase_subset _ _))
    · intro x hx y hy z jx ty
      have ne : z ≠ a := by
        rintro rfl
        rcases side with j|t
        · exact Finset.disjoint_left.mp (safe y (sub (hz hy))) (j _ (hz hy)) ty
        exact Finset.disjoint_left.mp (safe x (sub (hz hx))) jx (t _ (hz hx))
      exact fun h => ok x hx y hy z (Finset.mem_erase.mpr ⟨ne,jx⟩)
        (Finset.mem_erase.mpr ⟨ne,ty⟩) ((Finset.mem_insert.mp h).resolve_left ne)
    · intro z
      refine le_trans (mono ?_) (cost z)
      rintro x ⟨hx,h⟩
      refine ⟨hx,?_⟩
      rw [eq]
      simp at h ⊢; tauto

theorem coverMatching [Finite B] (L : B → Finset A) (S : Set B) :
    ∃ E : Finset B, Eligible L S E ∧ E.card = mat L S ∧
      ∀ x ∈ S, x ∉ E → ¬ Disjoint (L x) (E.biUnion L) := by
  obtain ⟨D,hd,eq⟩ := matWitness L S
  refine ⟨D,hd,eq,?_⟩
  intro x hx no dis
  have eligible : Eligible L S (insert x D) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hx
      exact hd.1 hy
    intro i hi j hj ij
    rcases Finset.mem_insert.mp hi with rfl|mi <;>
      rcases Finset.mem_insert.mp hj with rfl|mj
    · exact (ij rfl).elim
    · exact dis.mono_right (Finset.subset_biUnion_of_mem L mj)
    · exact (dis.mono_right (Finset.subset_biUnion_of_mem L mi)).symm
    exact hd.2 i mi j mj ij
  have bound := matBound L eligible
  rw [Finset.card_insert_of_notMem no,eq] at bound
  omega

theorem sunflower (u m : ℕ) :
    ∃ l, ∀ {A B : Type} [Finite B] (J T : B → Finset A) (R : Set B),
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      l < R.ncard →
      ∃ (P : Finset B) (D : Finset A), (↑P : Set B) ⊆ R ∧ m < P.card ∧
        (∀ x ∈ P, D ⊆ J x ∪ T x) ∧
        (∀ x ∈ P, ∀ y ∈ P, Disjoint (J x) (T y)) ∧
        Separated (fun x => (J x ∪ T x) \ D) P := by
  obtain ⟨l,applyPeel⟩ := peel u (fun b => m + m*u*b)
  refine ⟨l,?_⟩
  intro A B _ J T R width safe big
  let := Fintype.ofFinite B
  obtain ⟨S,sub,D,b,gt,common,ok,tr⟩ :=
    applyPeel J T R Set.ncard (Set.ncard_empty _)
      (fun _ _ h => Set.ncard_le_ncard h) Set.ncard_union_le width safe big
  let L := fun x => (J x ∪ T x) \ D
  obtain ⟨P,hp,_,hits⟩ := coverMatching L S
  refine ⟨P,D,hp.1.trans sub,?_,fun _ h => common _ (hp.1 h),?_,hp.2⟩
  · by_contra! small
    let F := P.biUnion L
    let trace := fun a => {x | x ∈ S ∧ a ∈ L x}
    have card : F.card ≤ m*u := by
      exact (Finset.card_biUnion_le_card_mul _ _ u (fun x hx =>
        (Finset.card_le_card Finset.sdiff_subset).trans (width _ (sub (hp.1 hx))))).trans
          (Nat.mul_le_mul_right _ small)
    have inc : S.toFinset ⊆ P ∪ F.biUnion (fun a => (trace a).toFinset) := by
      intro x hx
      have mem := Set.mem_toFinset.mp hx
      by_cases h : x ∈ P
      · exact Finset.mem_union_left _ h
      obtain ⟨a,ha,hf⟩ := Finset.not_disjoint_iff.mp (hits x mem h)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a,hf,Set.mem_toFinset.mpr ⟨mem,ha⟩⟩)
    rw [Set.ncard_eq_toFinset_card'] at gt
    apply gt.not_ge
    refine (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add small ((Finset.card_biUnion_le_card_mul _ _ b ?_).trans
        (Nat.mul_le_mul_right _ card))))
    intro a _
    rw [← Set.ncard_eq_toFinset_card']
    exact tr a
  · intro x hx y hy
    by_cases e : x = y
    · subst y; exact safe _ (sub (hp.1 hx))
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have no := ok x (hp.1 hx) y (hp.1 hy) a ha hb
    exact Finset.disjoint_left.mp (hp.2 _ hx _ hy e)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha,no⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb,no⟩)

variable {g : Graph} {r h d D K a v : ℕ} {p : Blocks g r} {i : Fin r}
    {U Y : Set g.V} {C : Finset g.V} {W : Set p.B} {w : ℕ → ℕ}
    {F : Graph → Prop} {σ : ℕ}

structure Canopy (p : Blocks g r) (Y : Set g.V) (W : Set p.B)
    (i : Fin r) (J T : p.B → Finset A) (d h : ℕ) where
  tree : Full d h ↪g g.G
  top : Finset p.B
  sub : ↑top ⊆ W
  layout : ∀ u, tree u ∈ Y ∨ ∃ b ∈ top, tree u = p.pos (b,i)
  childAt : shoots d h → p.B
  mem : ∀ z, childAt z ∈ W
  outside : ∀ z, childAt z ∉ top
  inj : Function.Injective childAt
  edge : ∀ x z, g.G.Adj (tree x) (p.pos (childAt z,i)) ↔ x = z.1.val
  guard : ∀ z b, b ∈ top ∨ b ∈ Set.range childAt → Disjoint (J b) (T (childAt z))

theorem finishCanopy {R : Finset p.B} {J : p.B → Finset A}
    (sub : U ⊆ p.X) (adm : Admissible p (h+2) n K U C)
    (hn : places d (h+1) ≤ n) (large : Nat.card (shoots d (h+1))*n < D)
    (wit : Witnesses p C J i R D v) (sw : W ⊆ ↑R)
    (can : Canopy p (outsideRows g (h+2) U C) W i J wit.T d h) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+1))
  let := Fintype.ofFinite (shoots d (h+1))
  let b := can.childAt
  let s := fun z => p.pos (b z,i)
  have bs (z) : b z ∈ R := sw (can.mem z)
  have outside (x z) : can.tree x ≠ s z := by
    intro eq
    rcases can.layout x with hx|⟨v,hv,ev⟩
    · rw [eq] at hx
      exact p.outside _ (sub hx.1.1)
    have e : b z = v := congrArg Prod.fst (p.pos.injective (eq.symm.trans ev))
    apply can.outside z
    change b z ∈ can.top
    rwa [e]
  have inj : Function.Injective s := fun _ _ e =>
    can.inj (congrArg Prod.fst (p.pos.injective e))
  obtain ⟨f,old,new⟩ := graft can.tree s inj outside can.edge (fun _ _ => p.independent _ _ _)
  let j := fun z : shoots d (h+1) => (exact_depth z.1).choose
  have loc (z : shoots d (h+1)) : z.1.val = child (j z) := (exact_depth z.1).choose_spec
  let m := Fintype.card (shoots d (h+1))
  let e : shoots d (h+1) ≃ Fin m := Fintype.equivFin _
  let P := fun l => wit.pool (b (j (e.symm l)))
  let V := outsideRows g (h+2) U C
  let X := (Finset.univ.image f).filter (· ∈ V)
  have inside (l) : P l ⊆ C := wit.sub _ (bs _)
  have count : X.card + m ≤ n := by
    have card : X.card ≤ Nat.card (Addr d (h+1)) := by
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      simp [Nat.card_eq_fintype_card]
    unfold places at hn
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at hn
    exact (Nat.add_le_add_right card _).trans hn
  have big (l) : m*n < (P l).card := by
    rw [Nat.card_eq_fintype_card] at large
    unfold P
    rw [wit.size _ (bs _)]
    exact large
  obtain ⟨y,hy,distinct,avoid⟩ := adm.samplePrivate P inside X
    (fun _ hx => (Finset.mem_filter.mp hx).2.1.1) count big
  have inC (z) : y (e z) ∈ C := inside _ (hy _)
  have inP (z) : y (e z) ∈ wit.pool (b (j z)) := by
    have a := hy (e z)
    simpa only [P,e.symm_apply_apply] using a
  let := Fintype.ofFinite (shoots d h)
  have layout (x) : f x ∈ V ∨ ∃ u ∈ can.top ∪ Finset.univ.image b, f x = p.pos (u,i) := by
    let := Fintype.ofFinite (shoots d h)
    rcases split x with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [old]
      rcases can.layout w with h|⟨u,hu,rfl'⟩
      · exact Or.inl h
      exact Or.inr ⟨u,Finset.mem_union_left _ hu,rfl'⟩
    rw [new]
    exact Or.inr ⟨b w,Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩),rfl⟩
  have miss (z : shoots d (h+1)) (u) (hu : u ∈ can.top ∨ u ∈ Set.range b)
      (ne : b (j z) ≠ u) : ¬ g.G.Adj (p.pos (u,i)) (y (e z)) := by
    have mem : u ∈ R := by
      rcases hu with h|⟨v,rfl⟩
      · exact sw (can.sub h)
      exact bs _
    exact fun e' => wit.meet _ (bs _) u mem ne ⟨_,inP z,e'.symm⟩ (can.guard _ u hu)
  have diff (x z) : f x ≠ y (e z) := by
    intro eq
    rcases layout x with h|⟨u,_,hu⟩
    · exact h.2 (eq.symm ▸ inC z)
    exact p.outside _ ((eq.symm.trans hu) ▸ sub (adm.sub (inC z)))
  have attach (x z) : g.G.Adj (f x) (y (e z)) ↔ x = z.1.val := by
    constructor
    · intro edge
      rcases split x with ⟨v,rfl⟩|⟨v,rfl⟩
      · rw [old] at edge
        rcases can.layout v with hv|⟨u,hu,eq⟩
        · exact (hv.1.2 ⟨by omega,_,inC z,edge⟩).elim
        rw [eq] at edge
        exact (miss z u (Or.inl hu) (fun e => can.outside _ (e.symm ▸ hu)) edge).elim
      rw [new] at edge
      by_cases eq : b (j z) = b v
      · rw [loc,can.inj eq]
      exact (miss z _ (Or.inr ⟨v,rfl⟩) eq edge).elim
    · rintro rfl
      rw [loc,new]
      exact (show g.G.Adj (y (e z)) (s (j z)) from wit.contact _ (bs _) _ (inP z)).symm
  obtain ⟨f',old',new'⟩ := graft f (y ∘ e) (distinct.comp e.injective) diff attach
    (fun z w => adm.ind (by omega) _ (inC z) _ (inC w))
  refine ⟨i,f',?_,?_⟩
  · intro x
    rcases split x with ⟨v,rfl⟩|⟨z,rfl⟩
    · rw [old']
      exact (layout v).imp (fun h => sub h.1.1) (fun ⟨u,_,hu⟩ => ⟨u,hu⟩)
    rw [new']
    exact Or.inl (sub (adm.sub (inC z)))
  intro x hx
  obtain ⟨z,hz⟩ := exact_depth (d:=d) (h:=h+1) ⟨x,hx⟩
  change x = child z at hz
  rw [hz,new',Function.comp_apply]
  refine ⟨sub (adm.sub (inC z)),lt_of_lt_of_le (avoid (e z)) (p.mono ?_)⟩
  rintro u ⟨hu,miss⟩
  refine ⟨hu,?_⟩
  rintro _ ⟨⟨v,rfl⟩,hv⟩ ne mem'
  apply miss
  refine ⟨f' v,?_,mem'⟩
  rcases split v with ⟨v,rfl⟩|⟨t,rfl⟩
  · rw [old'] at hv ⊢
    rcases layout v with h|⟨u,_,eq⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,h⟩)
    exact (p.outside _ (eq ▸ hv)).elim
  rw [new',Function.comp_apply] at ne ⊢
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨e t,Finset.mem_erase.mpr ⟨fun h => ne (congrArg y h),Finset.mem_univ _⟩,rfl⟩)

def room (d h u v : ℕ) := Nat.card (Addr d h)*u + Nat.card (shoots d h)*v

theorem canopyLarge {J T : p.B → Finset A}
    (width : ∀ x, (J x ∪ T x).card ≤ u)
    (safe : ∀ x ∈ W, Disjoint (J x) (T x))
    (names : ∀ x ∈ W, (J x ∪ T x).Nonempty)
    (top : TopPools p Y W i (fun x => J x ∪ T x) d h (room d h u u)) :
    Nonempty (Canopy p Y W i J T d h) := by
  let L := fun x => J x ∪ T x
  let E := top.top.biUnion L
  have count : E.card ≤ Nat.card (Addr d h)*u :=
    (Finset.card_biUnion_le_card_mul _ _ u (fun x _ => width x)).trans
      (Nat.mul_le_mul_right _ top.small)
  choose P size sep ok using fun x : EndPt d h => top.choices x.val x.property
  obtain ⟨f,hf,dis⟩ := chooseAll (I:=shoots d h) L (fun z => P z.1) E u width
    (fun z => sep z.1) (fun z => (Nat.add_le_add_right count _).trans_lt (size z.1))
  have good (z) := ok z.1 (f z) (hf z).1
  have inj : Function.Injective f := by
    intro z w eq
    by_contra ne
    obtain ⟨a,ha⟩ := names _ (good z).1
    exact Finset.disjoint_left.mp (dis z w ne) ha (eq ▸ ha)
  refine ⟨⟨top.tree,top.top,top.inside,top.layout,f,fun z => (good z).1,
    fun z => (good z).2.1,inj,?_,?_⟩⟩
  · intro x z
    constructor
    · intro edge
      rcases top.layout x with h|⟨u,_,e⟩
      · exact top.tree.injective (((good z).2.2 _ ⟨⟨x,rfl⟩,h⟩).mp edge)
      rw [e] at edge
      exact (p.independent _ _ _ edge).elim
    · rintro rfl
      exact ((good z).2.2 _ ⟨⟨_,rfl⟩,top.leaves _ z.1.property⟩).mpr rfl
  · rintro z b (hb|⟨w,rfl⟩)
    · exact (hf z).2.symm.mono
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem L hb)) Finset.subset_union_right
    by_cases e : w = z
    · subst w; exact safe _ (good z).1
    exact (dis _ _ e).mono Finset.subset_union_left Finset.subset_union_right

/-- A bounded row list hits the list of every incident block. A large
subfamily has a common core and disjoint remainders, and its terms of
opposite sides do not meet. -/
structure Bouquet (J T : B → Finset A) (R : Set B) (u m : ℕ) where
  H : Finset A
  width : H.card ≤ u
  hit : ∀ x ∈ R, ¬ Disjoint (J x ∪ T x) H
  trace : ∀ a ∈ H, ∃ x ∈ R, a ∈ J x ∪ T x
  pool : Finset B
  sub : ↑pool ⊆ R
  big : m < pool.card
  core : Finset A
  part : core ⊆ H
  sep : Separated (fun x => (J x ∪ T x) \ core) pool
  ok : ∀ x ∈ pool, ∀ y ∈ pool, Disjoint (J x) (T y)

theorem bouquets (u m n : ℕ) :
    ∃ l, ∀ {A B : Type} [Finite B] (J T : B → Finset A) (R : Set B),
      (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
      (∀ x ∈ R, (J x ∪ T x).Nonempty) →
      mat (fun x => J x ∪ T x) R ≤ n → l < R.ncard →
      Nonempty (Bouquet J T R (n*u+u) m) := by
  obtain ⟨l,hl⟩ := sunflower u m
  refine ⟨l,?_⟩
  intro A B _ J T R width safe names low high
  obtain ⟨P,D,sub,big,common,ok,sep⟩ := hl J T R width safe high
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt big)
  let L := fun x => J x ∪ T x
  obtain ⟨E,he,eq,hit⟩ := coverMatching L R
  refine ⟨⟨E.biUnion L ∪ D,?_,?_,?_,P,sub,big,D,Finset.subset_union_right,sep,ok⟩⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_
      ((Finset.card_le_card (common _ hz)).trans (width _ (sub hz))))
    refine (Finset.card_biUnion_le_card_mul _ _ u (fun x hx => width _ (he.1 hx))).trans ?_
    exact Nat.mul_le_mul_right _ (eq.le.trans low)
  · intro x hx dis
    by_cases e : x ∈ E
    · obtain ⟨c,hc⟩ := names _ hx
      exact Finset.disjoint_left.mp dis hc (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨x,e,hc⟩))
    exact hit x hx e (dis.mono_right Finset.subset_union_left)
  · intro a ha
    rcases Finset.mem_union.mp ha with he'|hd
    · obtain ⟨x,hx,mem⟩ := Finset.mem_biUnion.mp he'
      exact ⟨x,he.1 hx,mem⟩
    exact ⟨z,sub hz,common z hz hd⟩

theorem canopySmall {J T : p.B → Finset A}
    (width : ∀ x, (J x ∪ T x).card ≤ u)
    (kits : ∀ y : Y, Bouquet J T (W ∩ p.slice i y.val) v (room d h v (u+1)))
    (tree : Full d h ↪g g.G) (mem : ∀ x, tree x ∈ Y)
    (avoid : ∀ z : EndPt d h, ∀ x, z.val ≠ x →
      Disjoint (kits ⟨tree z.val,mem _⟩).H (kits ⟨tree x,mem _⟩).H) :
    Nonempty (Canopy p Y W i J T d h) := by
  let := Fintype.ofFinite (Addr d h)
  let k := fun x => kits ⟨tree x,mem x⟩
  let H := fun x => (k x).H
  let D := Finset.univ.biUnion H
  have count : D.card ≤ Nat.card (Addr d h)*v :=
    (Finset.card_biUnion_le_card_mul _ _ v (fun x _ => (k x).width)).trans (by
      simp [Nat.card_eq_fintype_card])
  let L := fun b => J b ∪ T b
  let diff := fun x b => L b \ (k x).core
  let lab := fun z : Addr d h × p.B =>
    (insert (.inr z.2) ((diff z.1 z.2).map Function.Embedding.inl) : Finset (A ⊕ p.B))
  let pack (x : Addr d h) : p.B ↪ Addr d h × p.B :=
    ⟨fun b => (x,b),fun _ _ eq => congrArg Prod.snd eq⟩
  let pool := fun x => (k x).pool.map (pack x)
  have narrow (z) : (lab z).card ≤ u+1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    rw [Finset.card_map]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (width _)
  have sep (x) (b) (hb : b ∈ pool x) (c) (hc : c ∈ pool x) (ne : b ≠ c) :
      Disjoint (lab b) (lab c) := by
    obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c,mc,rfl⟩ := Finset.mem_map.mp hc
    have n : b ≠ c := fun e => ne (congrArg (pack x) e)
    apply Finset.disjoint_left.mpr
    rintro (a|a) ha ha' <;> simp [lab,pack] at ha ha'
    · exact Finset.disjoint_left.mp ((k x).sep b mb c mc n) ha ha'
    exact n (ha.symm.trans ha')
  obtain ⟨f,hf,pair⟩ := chooseAll (I:=shoots d h) lab (fun z => pool z.1.val)
    (D.map Function.Embedding.inl) (u+1) narrow (fun z => sep z.1.val)
    (fun z => by rw [Finset.card_map]; unfold pool; rw [Finset.card_map]
                 exact (Nat.add_le_add_right count _).trans_lt (k z.1.val).big)
  let b := fun z => (f z).2
  have pick (z : shoots d h) : b z ∈ (k z.1.val).pool ∧ f z = (z.1.val,b z) := by
    obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp (hf z).1
    unfold b
    rw [← eq]
    exact ⟨hv,rfl⟩
  have good (z : shoots d h) := (k z.1.val).sub (pick z).1
  have inj : Function.Injective b := by
    intro z w eq
    by_contra ne
    exact Finset.disjoint_left.mp (pair _ _ ne) (Finset.mem_insert_self _ _)
      (Finset.mem_insert.mpr (Or.inl (congrArg Sum.inr eq)))
  have clear (z : shoots d h) (a) (ha : a ∈ diff z.1.val (b z)) (x) : a ∉ H x := by
    intro hx
    have dis := (hf z).2
    rw [(pick z).2] at dis
    exact Finset.disjoint_left.mp dis (Finset.mem_insert_of_mem
      (Finset.mem_map_of_mem _ ha)) (Finset.mem_map_of_mem _
        (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩))
  have misses (z : shoots d h) (x) (ne : z.1.val ≠ x) : Disjoint (L (b z)) (H x) := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    by_cases h : a ∈ (k z.1.val).core
    · exact Finset.disjoint_left.mp (avoid _ _ ne) ((k z.1.val).part h) hx
    exact clear z a (Finset.mem_sdiff.mpr ⟨ha,h⟩) x hx
  refine ⟨⟨tree,∅,by simp,fun x => Or.inl (mem x),b,fun z => (good z).1,by simp,inj,?_,?_⟩⟩
  · intro x z
    constructor
    · intro e
      by_contra ne
      exact (k x).hit _ ⟨(good z).1,e⟩ (misses z x (Ne.symm ne))
    · rintro rfl; exact (good z).2
  · rintro z y (h|⟨w,rfl⟩)
    · exact (Finset.notMem_empty _ h).elim
    by_cases eq : w.1.val = z.1.val
    · have hw := (pick w).1
      rw [eq] at hw
      exact (k z.1.val).ok _ hw _ (pick z).1
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have left := Finset.mem_union_left (T (b w)) ha
    have right := Finset.mem_union_right (J (b z)) ha'
    have dw : a ∈ diff w.1.val (b w) := Finset.mem_sdiff.mpr ⟨left,
      fun h => Finset.disjoint_left.mp (misses z _ (Ne.symm eq)) right ((k w.1.val).part h)⟩
    have dz : a ∈ diff z.1.val (b z) := Finset.mem_sdiff.mpr ⟨right,
      fun h => Finset.disjoint_left.mp (misses w _ eq) left ((k z.1.val).part h)⟩
    have dis := pair w z (fun e => eq (congrArg (fun u : shoots d h => u.1.val) e))
    rw [(pick w).2,(pick z).2] at dis
    exact Finset.disjoint_left.mp dis
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ dw))
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ dz))

def Canopy.enlarge {J T : p.B → Finset A} (can : Canopy p Y W i J T d h)
    (sub : Y ⊆ U) : Canopy p U W i J T d h :=
  {can with layout := fun x => (can.layout x).imp_left (fun h => sub h)}

variable {Z : Type} {G : SimpleGraph Z} {β : ℕ → ℕ} {k : ℕ}

/-- Low degree at the specified position costs boundedly many colours. -/
theorem lowDegree (norm : Normal G k F β) (hg : F g) (sub : Y ⊆ p.X) (i : Fin r)
    (W : Set p.B) (M : ℕ) :
    χ g.G {y | y ∈ reached p i Y W ∧ (W ∩ p.slice i y).ncard ≤ M} ≤ β M := by
  let := p.fin
  let f := fun b => p.pos (b,i)
  let S := f '' W
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst (p.pos.injective e)
  refine le_trans (chi_mono _ ?_) (norm.sparse g hg S M)
  rintro x ⟨⟨hx,b,hb,e⟩,low⟩
  refine ⟨?_,(Set.ncard_pos (Set.toFinite _)).mpr ⟨f b,⟨b,hb,rfl⟩,e⟩,?_⟩
  · rintro ⟨b,_,rfl⟩
    exact p.outside _ (sub hx)
  have inc : S ∩ g.G.neighborSet x ⊆ f '' (W ∩ p.slice i x) := by
    rintro _ ⟨⟨b,hb,rfl⟩,e⟩
    exact ⟨b,⟨hb,e⟩,rfl⟩
  exact (Set.ncard_le_ncard inc).trans ((Set.ncard_image_of_injective _ inj).le.trans low)

theorem construct (norm : Normal G k F β) (hd : 2 ≤ d)
    (ver : Vertex F h) (cov : Cover F h) (σ u a : ℕ) :
    ∃ N, ∀ g, F g → ∀ r (p : Blocks g r) (w : ℕ → ℕ), p.Regular σ w →
      ∀ (i : Fin r) (Y : Set g.V), Y ⊆ p.X → ∀ W : Set p.B,
      ∀ {A : Type} (J T : p.B → Finset A),
        (∀ x, (J x ∪ T x).card ≤ u) → (∀ x ∈ W, Disjoint (J x) (T x)) →
        (∀ x ∈ W, (J x ∪ T x).Nonempty) →
        (∀ z, χ g.G (reached p i Y {x | x ∈ W ∧ z ∈ J x ∪ T x}) ≤ a) →
        N < χ g.G (reached p i Y W) → Nonempty (Canopy p Y W i J T d h) := by
  obtain ⟨n,top⟩ := topThreshold hd cov σ (room d h u u)
  let v := n*u+u
  let m := room d h v (u+1)
  obtain ⟨M,bouquet⟩ := bouquets u m n
  obtain ⟨l,tree⟩ := ver d hd v a
  refine ⟨n + β M + l,?_⟩
  intro g hg r p w reg i Y sub W A J T width safe names trace big
  let := p.fin
  let L := fun b => J b ∪ T b
  let Q := reached p i Y W
  let rich := {x | x ∈ Q ∧ n < mat L (W ∩ p.slice i x)}
  have sr : rich ⊆ Y := fun _ h => h.1.1
  by_cases high : n < χ g.G rich
  · obtain ⟨pools⟩ := top g hg r p w reg rich (sr.trans sub) i W L high (fun _ h => h.2)
    obtain ⟨can⟩ := canopyLarge width safe names pools
    exact ⟨can.enlarge sr⟩
  let poor := {x | x ∈ Q ∧ mat L (W ∩ p.slice i x) ≤ n ∧ M < (W ∩ p.slice i x).ncard}
  have sp : poor ⊆ Y := fun _ h => h.1.1
  have high' : l < χ g.G poor := by
    by_contra! low
    apply big.not_ge
    refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add
      ((chi_union _ _ _).trans (Nat.add_le_add (not_lt.mp high)
        (lowDegree norm hg sub i W M))) low))
    intro x hx
    rcases lt_or_ge n (mat L (W ∩ p.slice i x)) with lt|le
    · exact Or.inl (Or.inl ⟨hx,lt⟩)
    rcases lt_or_ge M (W ∩ p.slice i x).ncard with gt|lo
    · exact Or.inr ⟨hx,le,gt⟩
    exact Or.inl (Or.inr ⟨hx,lo⟩)
  let kits := fun x : poor =>
    Classical.choice (bouquet J T (W ∩ p.slice i x.val) (fun b _ => width b)
      (fun b h => safe b h.1) (fun b h => names b h.1) x.property.2.1 x.property.2.2)
  have tr (z) : χ (g.sub poor).G {x : poor | z ∈ (kits x).H} ≤ a := by
    obtain ⟨f,hf,pf⟩ := (chi_le _ _ _).mp (trace z)
    have inc (x : poor) (hx : z ∈ (kits x).H) :
        x.val ∈ reached p i Y {b | b ∈ W ∧ z ∈ J b ∪ T b} := by
      obtain ⟨b,hb,mem⟩ := (kits x).trace z hx
      exact ⟨sp x.property,b,⟨hb.1,mem⟩,hb.2⟩
    exact (chi_le _ _ _).mpr ⟨fun x : poor => f x.val,fun x hx => hf _ (inc x hx),
      fun x hx y hy => pf _ (inc x hx) _ (inc y hy)⟩
  obtain ⟨f,hf⟩ := tree (g.sub poor) (norm.hereditary _ hg poor) (by rw [chi_sub]; exact high')
    (fun x : poor => (kits x).H) (fun x => (kits x).width) tr
  let t : Full d h ↪g g.G :=
    ⟨⟨fun x => (show poor from f x).val,fun _ _ e => f.injective (Subtype.ext e)⟩,f.map_rel_iff⟩
  obtain ⟨can⟩ := canopySmall (Y:=poor) width kits t (fun x => (show poor from f x).property)
    (fun z x ne => hf z.val z.property x ne)
  exact ⟨can.enlarge sp⟩

theorem erasure (norm : Normal G k F β) (hd : 2 ≤ d)
    (ver : Vertex F h) (cov : Cover F h) (σ u : ℕ) :
    ∃ N, ∀ g, F g → ∀ r (p : Blocks g r) (w : ℕ → ℕ), p.Regular σ w →
      ∀ (i : Fin r) (Y : Set g.V), Y ⊆ p.X → ∀ R : Set p.B,
      ∀ {A : Type} (J T : p.B → Finset A),
        (∀ x ∈ R, (J x ∪ T x).card ≤ u) → (∀ x ∈ R, Disjoint (J x) (T x)) →
        N < χ g.G (reached p i Y R) → Nonempty (Canopy p Y R i J T d h) := by
  choose q run using fun a => construct norm hd ver cov σ (u+1) (a + β 1)
  obtain ⟨N,applyPeel⟩ := peel u q
  refine ⟨N,?_⟩
  intro g hg r p w reg i Y sub R A J T width safe big
  let μ := fun S => χ g.G (reached p i Y S)
  have zero : μ ∅ = 0 := by simp [μ,reached,chi_zero]
  have mono : Monotone μ := by
    intro S S' inc
    apply chi_mono
    rintro y ⟨hy,b,hb,he⟩
    exact ⟨hy,b,inc hb,he⟩
  have add (S V) : μ (S ∪ V) ≤ μ S + μ V := by
    refine le_trans (chi_mono _ ?_) (chi_union _ _ _)
    rintro y ⟨hy,b,hb,he⟩
    exact hb.imp (fun h => ⟨hy,b,h,he⟩) (fun h => ⟨hy,b,h,he⟩)
  obtain ⟨W,sw,D,a,gt,_,ok,cost⟩ := applyPeel J T R μ zero mono add width safe big
  let : DecidableEq (A ⊕ p.B) := Classical.typeDecidableEq _
  let left := fun x => (if x ∈ W then
    insert (.inr x) (((J x) \ D).map Function.Embedding.inl) else ∅ : Finset (A ⊕ p.B))
  let right := fun x => (if x ∈ W then
    ((T x \ D).map Function.Embedding.inl) else ∅ : Finset (A ⊕ p.B))
  have memL (x) (hx : x ∈ W) (a) : Sum.inl a ∈ left x ↔ a ∈ J x ∧ a ∉ D := by
    simp [left,hx]
  have memR (x) (hx : x ∈ W) (a) : Sum.inl a ∈ right x ↔ a ∈ T x ∧ a ∉ D := by
    simp [right,hx]
  have names (x) (hx : x ∈ W) (b) : Sum.inr b ∈ left x ∪ right x ↔ b = x := by
    simp [left,right,hx]
  have narrow (x) : (left x ∪ right x).card ≤ u+1 := by
    by_cases hx : x ∈ W
    · have inc : left x ∪ right x ⊆ insert (Sum.inr x) ((J x ∪ T x).map Function.Embedding.inl) := by
        rintro (a|b) ha
        · rw [Finset.mem_union,memL _ hx,memR _ hx] at ha
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _
            (Finset.mem_union.mpr (ha.imp And.left And.left)))
        exact Finset.mem_insert.mpr (Or.inl (congrArg Sum.inr ((names _ hx b).mp ha)))
      refine (Finset.card_le_card inc).trans ((Finset.card_insert_le _ _).trans ?_)
      rw [Finset.card_map]; exact Nat.succ_le_succ (width x (sw hx))
    simp [left,right,hx]
  have sep (x) (hx : x ∈ W) : Disjoint (left x) (right x) := by
    apply Finset.disjoint_left.mpr
    rintro (a|b) hl hr
    · exact Finset.disjoint_left.mp (safe x (sw hx))
        ((memL _ hx _).mp hl).1 ((memR _ hx _).mp hr).1
    simp [right,hx] at hr
  have tr (z : A ⊕ p.B) : μ {b | b ∈ W ∧ z ∈ left b ∪ right b} ≤ a + β 1 := by
    cases z with
    | inl z =>
      refine le_trans (mono ?_) ((cost z).trans (Nat.le_add_right _ _))
      rintro x ⟨hx,mem⟩
      rw [Finset.mem_union,memL _ hx,memR _ hx] at mem
      exact ⟨hx,Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (mem.imp And.left And.left),
        mem.elim And.right And.right⟩⟩
    | inr b =>
      refine le_trans (chi_mono _ ?_) (((chi_le _ _ _).mpr
        (localFromM norm _ hg (p.pos (b,i)))).trans (Nat.le_add_left _ _))
      rintro y ⟨_,x,⟨hx,mem⟩,e⟩
      rw [(names _ hx _).mp mem]
      exact (show g.G.Adj y (p.pos (x,i)) from e).symm
  obtain ⟨can⟩ := run a g hg r p w reg i Y sub W left right narrow sep
    (fun x hx => ⟨_,(names x hx _).mpr rfl⟩) tr gt
  refine ⟨⟨can.tree,can.top,can.sub.trans sw,can.layout,can.childAt,fun z => sw (can.mem z),
    can.outside,can.inj,can.edge,?_⟩⟩
  intro z x hx
  have h : x ∈ W := by
    rcases hx with ht|⟨v,rfl⟩
    · exact can.sub ht
    exact can.mem _
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have no := ok _ h _ (can.mem z) a ha hb
  exact Finset.disjoint_left.mp (can.guard z x hx) ((memL _ h _).mpr ⟨ha,no⟩)
    ((memR _ (can.mem z) _).mpr ⟨hb,no⟩)

end Serving

/-- Claim 14 from the private witnesses (12) at a maximizing family.
The side-sensitive erasure also gives the finite sunflower at each
low-matching row. Both cases lead to the two successive grafts. -/
theorem claim14 {Z : Type} {G : SimpleGraph Z} {β : ℕ → ℕ} {k : ℕ} {F : Graph → Prop}
    (norm : Normal G k F β) : PoolsBound F := by
  intro h d hd r _ σ K w s ver cov n hn a H
  let D := Nat.card (shoots d (h+1))*n+1
  obtain ⟨c,make⟩ := Serving.erasure norm hd ver cov σ (a + D*(H*a))
  refine ⟨D,c,?_⟩
  rintro j U sub C adm A J width i R ⟨wit⟩
  by_contra! big
  obtain ⟨can⟩ := make _ (s.member j) r _ w (s.reg j) i (outsideRows _ (h+2) U C)
    (fun _ h => sub h.1.1) ↑R J wit.T
    (fun x hx => (Finset.card_union_le _ _).trans (Nat.add_le_add (width x) (wit.width x hx)))
    wit.safe big
  exact s.fails j (Serving.finishCanopy sub adm hn (Nat.lt_succ_self _) wit
    (Set.Subset.refl _) can)
end
end Records
end GS

/-! ### Upstream module `GSProof/Overlap.lean` -/

/-! Section 5. Successive matching measures and the uniform overlap estimate. -/
namespace GS.Overlap
open Records Positions
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d : ℕ} {p : Blocks g r} {X : Set g.V}
  {A : Type} {w : ℕ → ℕ} {F : Graph → Prop}

def heavy (q : Proxy p) (C : Finset g.V) (i : Fin r) (S : Set p.B) (t : ℕ) :=
  {x | x ∈ C ∧ t < q.ν (S ∩ p.slice i x)}

theorem heavyMono (q : Proxy p) (C : Finset g.V) (i : Fin r)
    {S T : Set p.B} (sub : S ⊆ T) {t u : ℕ} (le : t ≤ u) :
    heavy q C i S u ⊆ heavy q C i T t := fun _ hx =>
  ⟨hx.1,lt_of_le_of_lt le (lt_of_lt_of_le hx.2
    (q.mono (Set.inter_subset_inter sub (Set.Subset.refl _))))⟩

variable (q : Proxy p) (C : Finset g.V) (J : g.V → Finset A) (i : Fin r)

theorem existsSmall (S : Set p.B) : ∃ t, mat J (heavy q C i S t) ≤ t := by
  refine ⟨q.ν S,(matCard _ _).trans ?_⟩
  have he : heavy q C i S (q.ν S) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.not_ge (q.mono Set.inter_subset_left)
  simp [he]

def score (S : Set p.B) := Nat.find (existsSmall q C J i S)

theorem score_le (S : Set p.B) (t : ℕ) :
    score q C J i S ≤ t ↔ mat J (heavy q C i S t) ≤ t := by
  refine ⟨fun h => ?_,Nat.find_min' (existsSmall q C J i S)⟩
  exact (matMono J (heavyMono q C i (Set.Subset.refl _) h)).trans
    ((Nat.find_spec (existsSmall q C J i S)).trans h)

theorem score_dom (S : Set p.B) : score q C J i S ≤ q.ν S := by
  rw [score_le]
  have he : heavy q C i S (q.ν S) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.not_ge (q.mono Set.inter_subset_left)
  exact (matCard _ _).trans (by simp [he])

def next (q : Proxy p) (C : Finset g.V) (J : g.V → Finset A) (i : Fin r) : Proxy p where
  ν := score q C J i
  mono := by
    intro S T sub
    rw [score_le]
    exact (matMono _ (heavyMono _ _ _ sub le_rfl)).trans ((score_le _ _ _ _ T _).mp le_rfl)
  dom := fun S => (score_dom _ _ _ _ _).trans (q.dom S)
  add := by
    intro S T
    rw [score_le]
    have hs := (score_le q C J i S _).mp le_rfl
    have ht := (score_le q C J i T _).mp le_rfl
    refine le_trans (matMono J ?_) ((matSub J _ _).trans (Nat.add_le_add hs ht))
    rintro x ⟨hx,gt⟩
    rw [Set.union_inter_distrib_right] at gt
    have := q.add (S ∩ p.slice i x) (T ∩ p.slice i x)
    exact or_iff_not_imp_left.mpr fun hh => ⟨hx, by
      have low := le_of_not_gt fun h => hh ⟨hx,h⟩
      omega⟩

theorem options (S : Set p.B) (t : ℕ) : t < (next q C J i).ν S ↔
    ∃ D : Finset g.V, t < D.card ∧ Separated J D ∧
      ∀ x ∈ D, x ∈ C ∧ t < q.ν (S ∩ p.slice i x) := by
  change t < score q C J i S ↔ _
  rw [← not_le,score_le,not_le]
  constructor
  · intro gt
    obtain ⟨D,hd,e⟩ := matWitness J (heavy q C i S t)
    exact ⟨D,e.symm ▸ gt,hd.2,fun _ hx => hd.1 hx⟩
  · rintro ⟨D,gt,sep,sub⟩
    exact gt.trans_le (matBound J ⟨fun _ hx => sub _ hx,sep⟩)

def Witness (q : Proxy p) (w : ℕ → ℕ) :=
  ∀ t S, t < q.ν S → ∃ Z ⊆ S, Set.ncard Z ≤ w t ∧ t < q.ν Z

theorem supportWitness (hw : Witness q w) :
    Witness (next q C J i) (fun t => (t+1)*w t) := by
  intro t S gt
  obtain ⟨D,size,sep,h⟩ := (options q C J i S t).mp gt
  obtain ⟨Y,sub,num⟩ := Finset.exists_subset_card_eq (s := D) (show t+1 ≤ D.card from size)
  have one (x) (hx : x ∈ Y) := hw t _ (h x (sub hx)).2
  choose! Z contained bound big using one
  let U := {b | ∃ x ∈ Y, b ∈ Z x}
  have := p.fin
  refine ⟨U,?_,?_,(options _ _ _ _ _ _).mpr ⟨Y,by omega,
    fun x hx y hy => sep x (sub hx) y (sub hy),?_⟩⟩
  · rintro b ⟨x,hx,hb⟩
    exact (contained x hx hb).1
  · let D' := fun x => (Set.toFinite (Z x)).toFinset
    have eq : U = ↑(Y.biUnion D') := by ext; simp [U,D']
    simp only [eq,Set.ncard_coe_finset,← num]
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_card_nsmul _ _ _
    intro x hx
    exact (Set.ncard_eq_toFinset_card (Z x)).symm.le.trans (bound x hx)
  · intro x hx
    exact ⟨(h x (sub hx)).1,(big x hx).trans_le (q.mono fun u hu =>
      ⟨⟨x,hx,hu⟩,(contained x hx hu).2⟩)⟩

def base (p : Blocks g r) : Proxy p := ⟨p.ρ,p.mono,p.subadd,fun _ => le_rfl⟩

/-- The threshold t applies to the starting rows of every extension.
The final support test is supplied separately. -/
inductive Chain (p : Blocks g r) (h n K B E t : ℕ) : ℕ → Proxy p → Set g.V → Prop
| start (X : Set g.V) (sub : X ⊆ p.X) : Chain p h n K B E t 0 (base p) X
| step {l : ℕ} {q : Proxy p} {X : Set g.V} (prev : Chain p h n K B E t l q X) {U : Set g.V} (sub : U ⊆ X)
    (rec : Record p h n K B E U) (i : Fin r)
    (big : ∀ x ∈ U, t < q.ν (p.slice i x)) :
    Chain p h n K B E t (l+1) (next q rec.C rec.R i) rec.Y

def Stops (s : FailedC F d h r σ k w) (n K B E : ℕ) :=
  ∃ l t, ∀ j q X, Chain (s.p j) h n K B E t l q X →
    ∀ Y ⊆ X, (∀ x ∈ Y, t < q.ν ((s.p j).support x)) → χ (s.g j).G Y ≤ t

def ControlledOverlap (q : Proxy p) (X : Set g.V) (h n K B E c : ℕ) :=
  ∀ U ⊆ X, ∀ rec : Record p h n K B E U,
    ∃ Y ⊆ rec.Y, χ g.G (rec.Y \ Y) ≤ c ∧
      ∃ H : g.V → Finset rec.A, (∀ y, (H y).card ≤ c*B) ∧
        ∀ z ∈ rec.C, ∀ y ∈ Y, Disjoint (rec.R z) (H y) →
          q.ν (p.support z ∩ p.support y) ≤ c
end
end GS.Overlap

/-! ### Upstream module `GSProof/Intersection.lean` -/

namespace GS.Overlap
open Records Positions
open scoped Classical
noncomputable section

variable {g : Graph} {r h n K B E σ k d t c : ℕ} {p : Blocks g r} {X : Set g.V}
  {w : ℕ → ℕ} {F : Graph → Prop}

/-- Maximal matching converts a matching threshold into a bounded hitting list. -/
theorem hitting (q : Proxy p) (u : Record p h n K B E X) (y : g.V) (t : ℕ)
    (low : ∀ i, (next q u.C u.R i).ν (p.support y) ≤ t) :
    ∃ H : Finset u.A, H.card ≤ r*t*B ∧
      ∀ z ∈ u.C, Disjoint (u.R z) H → q.ν (p.support z ∩ p.support y) ≤ r*t := by
  let E := fun i => heavy q u.C i (p.support y) t
  have num (i) : mat u.R (E i) ≤ t := (score_le _ _ _ _ _ t).mp (low i)
  choose D hd eq using fun i => matWitness u.R (E i)
  let M := Finset.univ.biUnion D
  have bd : M.card ≤ r*t := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (D i).card) t
      (fun i _ => (eq i).le.trans (num i))
  refine ⟨M.biUnion u.R, (RoundData.sizeUnion _ _ _ u.lengths.1).trans
    (Nat.mul_le_mul_right _ bd),?_⟩
  intro z hz dis
  have avoid (i) : q.ν (p.support y ∩ p.slice i z) ≤ t := by
    by_contra! high
    have fresh : z ∉ D i := by
      intro mem
      have own := (u.owns z z).mpr rfl
      exact Finset.disjoint_left.mp dis own (Finset.mem_biUnion.mpr
        ⟨z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩,own⟩)
    have valid : Eligible u.R (E i) (insert z (D i)) := by
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|mx
        · exact ⟨hz,high⟩
        · exact (hd i).1 mx
      · have sub (x) (hx : x ∈ D i) : u.R x ⊆ M.biUnion u.R :=
          Finset.subset_biUnion_of_mem _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
        intro x hx v hv ne
        rcases Finset.mem_insert.mp hx with rfl|mx <;> rcases Finset.mem_insert.mp hv with rfl|mv
        · exact (ne rfl).elim
        · exact dis.mono_right (sub v mv)
        · exact (dis.mono_right (sub x mx)).symm
        · exact (hd i).2 x mx v mv ne
    have b := matBound _ valid
    rw [Finset.card_insert_of_notMem fresh,eq] at b
    omega
  let U := fun S : Finset (Fin r) => {v | v ∈ p.support y ∧ ∃ i ∈ S, v ∈ p.slice i z}
  have aux (S) : q.ν (U S) ≤ S.card*t := by
    induction S using Finset.induction_on with
    | empty =>
      exact (q.dom _).trans ((p.card _).trans (by simp [U]))
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      refine le_trans (q.mono ?_) ((q.add _ _).trans (Nat.add_le_add ih (avoid i)))
      rintro v ⟨hy,j,hj,hv⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr ⟨hy,hv⟩
      · exact Or.inl ⟨hy,j,hj,hv⟩
  have b := aux Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at b
  refine le_trans (q.mono ?_) b
  rintro v ⟨⟨i,hv⟩,hy⟩
  exact ⟨hy,i,Finset.mem_univ _,hv⟩

theorem stableRows (q : Proxy p) (X : Set g.V) (a b : ℕ)
    (big : Fintype.card (Fin r → Bool)*b < χ g.G X) :
    ∃ Y ⊆ X, b < χ g.G Y ∧ ∀ i, (∀ x ∈ Y, a < q.ν (p.slice i x)) ∨
      (∀ x ∈ Y, q.ν (p.slice i x) ≤ a) := by
  let test := fun x (i : Fin r) => decide (a < q.ν (p.slice i x))
  let Z := fun f => {x | x ∈ X ∧ test x = f}
  by_cases small : ∀ f, χ g.G (Z f) ≤ b
  · have le := chi_cover g.G Finset.univ Z b (fun f _ => small f)
    rw [Finset.card_univ] at le
    refine (big.not_ge ((chi_mono _ ?_).trans le)).elim
    exact fun x hx => ⟨test x,Finset.mem_univ _,hx,rfl⟩
  push Not at small
  obtain ⟨f,hf⟩ := small
  refine ⟨Z f,fun _ hx => hx.1,hf,?_⟩
  intro i
  by_cases h : f i = true
  · exact Or.inl fun x hx => of_decide_eq_true ((congrFun hx.2 i).trans h)
  · exact Or.inr fun x hx => le_of_not_gt fun gt =>
      h ((congrFun hx.2 i).symm.trans (decide_eq_true gt))

variable {s : FailedC F d h r σ k w} {L : Finset (Fin r)}
    {H : ∀ i, Set (s.g i).V → Prop}

def Long (s : FailedC F d h r σ k w) (L : Finset (Fin r)) (t : ℕ)
    (H : ∀ i, Set (s.g i).V → Prop) (n K B E l : ℕ) :=
  ∀ a, ∃ j W X Y q, Chain (s.p j) h n K B E a l q X ∧ Y ⊆ X ∧ Y ⊆ (s.p j).X ∧
    TwoLists (s.p j) W Y (lost (s.p j) L) t ∧ (∀ Z ⊆ Y, H j Z) ∧
    (∀ y ∈ Y, a < q.ν ((s.p j).support y)) ∧ a < (s.p j).κ W Y

theorem weaken {l a b} {q : Proxy p} (ch : Chain p h n K B E a l q X) (le : b ≤ a) :
    Chain p h n K B E b l q X := by
  induction ch with
  | start Y sub => exact .start Y sub
  | step prev sub u i big ih => exact .step ih sub u i (fun _ hx => le.trans_lt (big _ hx))

theorem longest (rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z)
    (stop : Stops s n K B E) :
    ∃ l, Long s L t H n K B E l ∧ ¬ Long s L t H n K B E (l+1) := by
  have zero : Long s L t H n K B E 0 := by
    intro a
    obtain ⟨i,W,U,sub,ls,big,hi⟩ := rich a
    obtain ⟨Y,sy,yb,ys⟩ := ((s.p i).kappa_large _ _ _).mp big
    exact ⟨i,W,U,Y,base _,.start U sub,sy,sy.trans sub,
      Positions.restrictLists ls (Set.Subset.refl _) sy,fun Z sz => hi _ (sz.trans sy),
      fun y hy => (ys y hy).trans_le ((s.p i).mono Set.inter_subset_right),
      ((s.p i).kappa_large _ _ _).mpr ⟨Y,Set.Subset.refl _,yb,ys⟩⟩
  by_contra! no
  obtain ⟨l,a,hl⟩ := stop
  have all : ∀ b, Long s L t H n K B E b := Nat.rec zero no
  obtain ⟨i,W,X,Y,q,ch,sy,_,_,_,large,big⟩ := all l a
  obtain ⟨Z,sz,gt,_⟩ := ((s.p i).kappa_large _ _ _).mp big
  exact gt.not_ge ((chi_mono _ sz).trans (hl i q X ch Y sy large))

/-- Claim 16. Stabilize the finitely many slice tests at the one threshold
where the chain cannot extend. This suffices in place of a diagonal subsequence. -/
theorem claim16 (rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z)
    (stop : Stops s n K B E) :
    ∃ c, ∀ b, ∃ i W U q, U ⊆ (s.p i).X ∧ TwoLists (s.p i) W U (lost (s.p i) L) t ∧
      (∀ Z ⊆ U, H i Z) ∧ ControlledOverlap q U h n K B E c ∧
      (∀ x ∈ U, k+n*c < q.ν ((s.p i).support x)) ∧ b < (s.p i).κ W U := by
  obtain ⟨l,long,no⟩ := longest rich stop
  unfold Long at no
  push Not at no
  obtain ⟨a,ha⟩ := no
  refine ⟨r*a,?_⟩
  intro b
  let M := a + b + k+n*(r*a) + Fintype.card (Fin r → Bool)*b
  obtain ⟨i,W,X,Y,q,ch,xy,sub,ls,dom,large,big⟩ := long M
  obtain ⟨Z,zy,zbig,cost⟩ := ((s.p i).kappa_large _ _ _).mp big
  obtain ⟨U,uz,ub,flat⟩ := stableRows q Z a b (lt_of_le_of_lt (by dsimp [M]; omega) zbig)
  have uy := uz.trans zy
  have keep (V) (sv : V ⊆ U) := Positions.restrictLists ls (Set.Subset.refl _) (sv.trans uy)
  have mass (x) (hx : x ∈ U) := cost x (uz hx)
  refine ⟨i,W,U,q,uy.trans sub,keep U (Set.Subset.refl _),fun V sv => dom _ (sv.trans uy),?_,
    fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (large x (uy hx)),
    ((s.p i).kappa_large _ _ _).mpr ⟨U,Set.Subset.refl _,ub,
      fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (mass x hx)⟩⟩
  intro V vu recd
  have sy := recd.rows.trans (recd.sub.trans vu)
  let R := fun j => next q recd.C recd.R j
  let bad := fun j => {y | y ∈ recd.Y ∧ a < (R j).ν ((s.p i).support y)}
  have low (j) : χ (s.g i).G (bad j) ≤ a := by
    rcases flat j with hi|lo
    · have hq : Chain (s.p i) h n K B E a (l+1) (R j) recd.Y :=
        .step (weaken ch (by dsimp [M]; omega)) (vu.trans (uy.trans xy)) recd j
          (fun x hx => hi _ (vu hx))
      have u : bad j ⊆ U := fun _ hy => sy hy.1
      have small := ha i W recd.Y (bad j) (R j) hq (fun _ hy => hy.1)
        (u.trans (uy.trans sub)) (keep _ u) (fun S ss => dom _ (ss.trans (u.trans uy)))
        (fun _ hy => hy.2)
      exact le_of_not_gt fun gt => small.not_gt (((s.p i).kappa_large _ _ _).mpr
        ⟨_,Set.Subset.refl _,gt,fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (mass x (u hx))⟩)
    · have emp : bad j = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro y ⟨_,gt⟩
        obtain ⟨D,sz,_,good⟩ := (options _ _ _ _ _ _).mp gt
        obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt sz)
        have u := vu (recd.sub (recd.adm.sub (good z hz).1))
        exact (good z hz).2.not_ge ((q.mono Set.inter_subset_right).trans (lo _ u))
      simp [emp,chi_zero]
  let Y' := {y | y ∈ recd.Y ∧ ∀ j, (R j).ν ((s.p i).support y) ≤ a}
  refine ⟨Y',fun _ hy => hy.1,?_,?_⟩
  · have bound := chi_cover (s.g i).G Finset.univ bad a (fun j _ => low j)
    rw [Finset.card_univ,Fintype.card_fin] at bound
    refine (chi_mono _ ?_).trans bound
    rintro y ⟨hy,hn⟩
    have ex : ¬ ∀ j, (R j).ν ((s.p i).support y) ≤ a := fun he => hn ⟨hy,he⟩
    push Not at ex
    obtain ⟨j,hj⟩ := ex
    exact ⟨j,Finset.mem_univ _,hy,hj⟩
  · choose! H hH hsmall using fun y (hy : y ∈ Y') => hitting q recd y a hy.2
    refine ⟨fun y => if y ∈ Y' then H y else ∅,?_,?_⟩
    · intro y
      dsimp only
      split
      · exact hH y ‹_›
      · simp
    · intro z hz y hy
      dsimp only
      rw [ite_eq_left hy]
      exact hsmall y hy z hz

end
end GS.Overlap

/-! ### Upstream module `GSProof/MaxChain.lean` -/

/-!
Claim 15. At an occurrence of the chosen position, select rows by
conditional sampling. Reserve private witnesses for all small tests
before moving on to an earlier occurrence. This keeps the threshold
for the successive matching measures independent of the input size.
-/

namespace GS.Overlap
open Records _root_.SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d u m c a z t l Q : ℕ} {p : Blocks g r}
    {U X : Set g.V} {W : Set p.B} {i : Fin r} {w : ℕ → ℕ} {F : Graph → Prop}
    {I : Type} [Fintype I] {S : I → Set p.B} {T : Finset g.V} {Z : Finset p.B}

/-- Selected branches, before deleting conflicts. T and Z are the top
rows and blocks. Each row is private against every test of size at
most n, even when the test involves other tentative branches. -/
structure Selected (p : Blocks g r) (h n K B u : ℕ) (i : Fin r)
    (T : Finset g.V) (Z : Finset p.B) (S : I → Set p.B) where
  row : Fin u → I → g.V
  block : I → p.B
  blocks : ∀ j, block j ∈ S j
  adj : ∀ k j, g.G.Adj (row k j) (p.pos (block j,i))
  inj : ∀ k j l v, row k j = row l v → k = l ∧ j = v
  avoid : ∀ k j, row k j ∉ T
  inside : ∀ k j, row k j ∈ p.X
  anti : 2 ≤ h → ∀ k j l v, ¬ g.G.Adj (row k j) (row l v)
  antitop : 2 ≤ h → ∀ k j y, y ∈ T → ¬ g.G.Adj (row k j) y
  miss : ∀ k j b, b ∈ Z → b ∉ p.support (row k j)
  priv : ∀ k j (A : Finset g.V), ↑A ⊆ (↑T : Set g.V) ∪ Set.range (Function.uncurry row) →
    A.card ≤ n → K < p.ρ (p.kept (↑A) (row k j))
  few : ∀ v k, (Finset.univ.filter fun j => block v ∈ p.support (row k j)).card ≤ B

def reserveCost (c a b : ℕ) := c*(2^(a+c)*b)
def badCost (c a z n B : ℕ) := a + z*B + c*B + 2^(a+c)*n

/-- A common threshold for u successive choices on at most c sets. -/
def budget (c B n b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | u+1, a, z => max (c * badCost c a z n B)
    (budget c B n b u (a+c) (z + reserveCost c a b))

def Supply (p : Blocks g r) (h n K B u : ℕ) (w : ℕ → ℕ)
    (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r) : Prop :=
  ∀ {I : Type} [Fintype I] (c a z Q : ℕ), Fintype.card I ≤ c →
    budget c B n (w K) u a z ≤ Q →
    ∀ (T : Finset g.V) (Z : Finset p.B), T.card ≤ a → Z.card ≤ z → ↑T ⊆ X → ↑Z ⊆ W →
    ∀ S : I → Set p.B, (∀ j, S j ⊆ W) → (∀ j, Q < q.ν (S j)) →
      Nonempty (Selected p h n K B u i T Z S)

section Pick

/-- A family of pairwise disjoint lists can meet a given list at
most once per symbol. -/
theorem countMeet {α β : Type} (D : Finset α) (J : α → Finset β)
    (sep : Separated J D) (A : Finset β) :
    (D.filter fun x => ¬ Disjoint (J x) A).card ≤ A.card := by
  let R := D.filter fun x => ¬ Disjoint (J x) A
  by_cases ne : Nonempty β
  · let := ne
    have pick (x) (hx : x ∈ R) := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2
    choose! f hf hg using pick
    apply Finset.card_le_card_of_injOn f (fun x hx => hg x hx)
    intro x hx y hy eq
    by_contra hne
    have dis := sep _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1 hne
    exact Finset.disjoint_left.mp dis (hf _ hx) (eq.symm ▸ hf _ hy)
  · have empty : R = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact ne ⟨(Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2).choose⟩
    exact (show R.card ≤ A.card by simp [empty])

/-- All tests for a row are indexed by subsets of the top rows and
the other tentative choices. -/
def testsFor (n : ℕ) (D : Finset g.V) :=
  D.powerset.filter (fun A => A.card ≤ n)

theorem testCount (D : Finset g.V) (bound : D.card ≤ a+c) :
    (testsFor n D).card ≤ 2^(a+c) := by
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) bound

variable (R : Record p h n K B E U)

/-- Select one option in each pool. All the simultaneous tests on
an option are independent of its own coordinate. -/
theorem sampleRows (D : I → Finset g.V)
    (sep : ∀ j, Separated R.R (D j)) (sub : ∀ j, D j ⊆ R.C)
    (top : ↑T ⊆ R.domain) (ready : ∀ b ∈ Z, b ∉ R.exceptional)
    (ci : Fintype.card I ≤ c) (ta : T.card ≤ a) (zz : Z.card ≤ z)
    (big : ∀ j, c * badCost c a z n B < (D j).card) :
    ∃ f : I → g.V, (∀ j, f j ∈ D j) ∧ Function.Injective f ∧
      (∀ j, f j ∉ T) ∧ (∀ j b, b ∈ Z → b ∉ p.support (f j)) ∧
      (∀ j v, j ≠ v → Disjoint (R.R (f j)) (R.R (f v))) ∧
      ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (p.support (f j) \ seen p A) := by
  let X := ∀ j, ↥(D j)
  let val := fun (f : X) j => (f j).val
  let others := fun (j : I) f => (Finset.univ.erase j).image (val f)
  let hit := fun j L => (D j).filter fun y => ¬ Disjoint (R.R y) L
  let test := fun A => R.C.filter fun y => p.ρ (p.support y \ seen p A) ≤ K
  let excl := fun j (f : X) =>
    ((T ∪ Z.biUnion (fun b => hit j (R.I b))) ∪
      (others j f).biUnion (fun y => hit j (R.R y))) ∪
      (testsFor n (T ∪ others j f)).biUnion test
  let bad := fun j f => Finset.univ.filter fun y : D j => y.val ∈ excl j f
  have stable (j) (f : X) (v : D j) : bad j (Function.update f j v) = bad j f := by
    have eq : others j (Function.update f j v) = others j f := by
      apply Finset.image_congr
      intro l hl
      simp only [val,Function.update_of_ne (Finset.mem_erase.mp hl).1]
    simp only [bad,excl,eq]
  have few (j) (f : X) : (bad j f).card ≤ badCost c a z n B := by
    have oc : (others j f).card ≤ c :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans ci)
    have tc : (T ∪ others j f).card ≤ a+c :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ta oc)
    have low (A) (hA : A ∈ testsFor n (T ∪ others j f)) : (test A).card ≤ n := by
      obtain ⟨ha,le⟩ := Finset.mem_filter.mp hA
      refine R.adm.test A ?_ le
      intro x hx
      rcases Finset.mem_union.mp ((Finset.mem_powerset.mp ha) hx) with y|y
      · exact top y
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp y
      exact R.adm.sub (sub l (f l).property)
    refine le_trans (Finset.card_le_card_of_injOn (t := excl j f) Subtype.val
      (fun _ hx => (Finset.mem_filter.mp hx).2) Subtype.val_injective.injOn) ?_
    unfold excl badCost
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ta ?_)) ?_)) ?_)
    · exact (Finset.card_biUnion_le_card_mul _ _ B (fun b _ =>
        (countMeet (D j) R.R (sep j) _).trans (R.lengths.2 b))).trans
        (Nat.mul_le_mul_right B zz)
    · exact (Finset.card_biUnion_le_card_mul _ _ B (fun y _ =>
        (countMeet (D j) R.R (sep j) _).trans (R.lengths.1 y))).trans
        (Nat.mul_le_mul_right B oc)
    · exact (Finset.card_biUnion_le_card_mul _ _ n low).trans
        (Nat.mul_le_mul_right n (testCount _ tc))
  obtain ⟨f,hf⟩ := sample (fun i => ↥(D i)) bad stable few
    (fun i => by simpa using lt_of_le_of_lt (Nat.mul_le_mul_right _ ci) (big i))
  have no (j) : val f j ∉ excl j f :=
    fun h => hf j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have dis (j v) (ne : j ≠ v) : Disjoint (R.R (val f j)) (R.R (val f v)) := by
    by_contra hn
    apply no j
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨val f v,Finset.mem_image.mpr
      ⟨v,Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩,rfl⟩,
      Finset.mem_filter.mpr ⟨(f j).property,hn⟩⟩
  refine ⟨val f,fun j => (f j).property,?_,?_,?_,dis,?_⟩
  · intro j v eq
    by_contra ne
    exact Finset.disjoint_left.mp (dis j v ne) ((R.owns _ _).mpr rfl)
      ((R.owns _ _).mpr eq)
  · exact fun j h => no j (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ h)))
  · intro j b hb h
    apply no j
    have nn := R.meet _ (sub _ (f j).property) b h (ready b hb)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨(f j).property,
        fun d => nn d.symm⟩⟩)))
  · intro j A s l
    by_contra! low
    exact no j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s,l⟩,
      Finset.mem_filter.mpr ⟨sub j (f j).property,low⟩⟩))
end Pick

/-- Interface for finishing the argument at either height. -/
def Termination (s : FailedC F d h r σ K w) (n B m : ℕ) : Prop :=
  ∃ t, ∀ j (q : Proxy (s.p j)) (X : Set (s.g j).V) (W : Set (s.p j).B) (i : Fin r),
    X ⊆ (s.p j).X → Witness q (fun u => (u+1)^(r*m)*w u) →
    Supply (s.p j) h n K B m w q X W i →
    t < χ (s.g j).G X → (∀ x ∈ X, t < q.ν (W ∩ (s.p j).slice i x)) → False

/-- Reserve a small private witness for each test, avoiding all
exceptional blocks of the earlier records. -/
theorem reserve {b : ℕ} (reg : p.Regular σ w) (f : I → g.V)
    (ci : Fintype.card I ≤ c) (ta : T.card ≤ a)
    (loss : ∀ j, p.ρ (p.support (f j) \ W) ≤ b)
    (test : ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K+b < p.ρ (p.support (f j) \ seen p A)) :
    ∃ H : Finset p.B, ↑H ⊆ W ∧ H.card ≤ reserveCost c a (w K) ∧
      ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (↑H ∩ (p.support (f j) \ seen p A)) := by
  let := p.fin
  let D := fun j => T ∪ (Finset.univ.erase j).image f
  let L := fun j => testsFor n (D j)
  have ll (j) : (L j).card ≤ 2^(a+c) := testCount _
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ta (Finset.card_image_le.trans ((Finset.card_le_univ _).trans ci))))
  have one (j) (A : Finset g.V) (ha : A ∈ L j) :
      ∃ V : Finset p.B, ↑V ⊆ W ∩ (p.support (f j) \ seen p A) ∧ V.card ≤ w K ∧ K < p.ρ ↑V := by
    obtain ⟨sub,le⟩ := Finset.mem_filter.mp ha
    have gt := test j A (Finset.mem_powerset.mp sub) le
    have high : K < p.ρ (W ∩ (p.support (f j) \ seen p A)) := by
      by_contra! low
      refine gt.not_ge ((p.mono ?_).trans ((p.subadd _ _).trans (Nat.add_le_add low (loss j))))
      intro u hu
      exact (em (u ∈ W)).imp (fun h => ⟨h,hu⟩) (fun h => ⟨hu.1,h⟩)
    obtain ⟨V,hv,card,good⟩ := reg.2.2 _ _ high
    refine ⟨(Set.toFinite V).toFinset,?_⟩
    rw [Set.Finite.coe_toFinset,← Set.ncard_eq_toFinset_card]
    exact ⟨hv,card,good⟩
  choose! V inside bound ok using one
  let H := Finset.univ.biUnion fun j => (L j).biUnion (V j)
  refine ⟨H,?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨A,ha,hv⟩ := Finset.mem_biUnion.mp h
    exact (inside j A ha hv).1
  · refine (Finset.card_biUnion_le_card_mul _ _ (2^(a+c) * w K) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using ci))
    intro j _
    exact (Finset.card_biUnion_le_card_mul _ _ _ (bound j)).trans
      (Nat.mul_le_mul_right _ (ll j))
  · intro j A sub le
    have ha : A ∈ L j := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,le⟩
    refine (ok j A ha).trans_le (p.mono ?_)
    intro u hu
    exact ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨A,ha,hu⟩⟩,
      (inside j A ha hu).2⟩

theorem fewLists {A : Type} (J : I → Finset A) (D : Finset A)
    (dis : ∀ j v, j ≠ v → Disjoint (J j) (J v)) {P : I → Prop}
    (hit : ∀ j, P j → ¬ Disjoint D (J j)) :
    (Finset.univ.filter P).card ≤ D.card :=
  (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    show ¬ Disjoint (J j) D from fun e => hit j (Finset.mem_filter.mp hj).2 e.symm⟩)).trans
    (countMeet Finset.univ J (fun j _ v _ => dis j v) D)

/-- Attach the choices made at the present occurrence to the earlier
ones. For a new row, test privacy only against rows already present,
then use the fact that earlier choices miss all reserved blocks. -/
theorem prepend {f : I → g.V} {H : Finset p.B}
    (tail : Selected p h n K B u i (T ∪ Finset.univ.image f) (Z ∪ H)
      (fun j => S j ∩ p.slice i (f j)))
    (inj : Function.Injective f)
    (sub : ∀ j, f j ∈ p.X) (avoid : ∀ j, f j ∉ T)
    (ind : 2 ≤ h → ∀ j v, ¬ g.G.Adj (f j) (f v))
    (anti : 2 ≤ h → ∀ j y, y ∈ T → ¬ g.G.Adj (f j) y)
    (miss : ∀ j b, b ∈ Z → b ∉ p.support (f j))
    (priv : ∀ j (A : Finset g.V), A ⊆ T ∪ (Finset.univ.erase j).image f → A.card ≤ n →
        K < p.ρ (↑H ∩ (p.support (f j) \ seen p A)))
    (few : ∀ v, (Finset.univ.filter fun j => tail.block v ∈ p.support (f j)).card ≤ B) :
    Nonempty (Selected p h n K B (u+1) i T Z S) := by
  let r : Fin (u+1) → I → g.V := Fin.cons f tail.row
  have zero (j) : r 0 j = f j := rfl
  have succ (k : Fin u) (j) : r k.succ j = tail.row k j := rfl
  have ft (j) : f j ∈ T ∪ Finset.univ.image f :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ _))
  have up (A : Finset g.V) (sub : ↑A ⊆ (↑T : Set g.V) ∪ Set.range (Function.uncurry r)) :
      ↑A ⊆ (↑(T ∪ Finset.univ.image f) : Set g.V) ∪ Set.range (Function.uncurry tail.row) := by
    intro y hy
    rcases sub hy with h|⟨⟨k,j⟩,rfl⟩
    · exact Or.inl (Finset.mem_union_left _ h)
    cases k using Fin.cases with
    | zero => exact Or.inl (ft _)
    | succ k => exact Or.inr ⟨(k,j),rfl⟩
  refine ⟨⟨r,tail.block,fun j => (tail.blocks j).1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact Fin.forall_fin_succ.mpr ⟨fun j => (tail.blocks j).2,tail.adj⟩
  · intro k j l v eq
    cases k using Fin.cases <;> cases l using Fin.cases
    · exact ⟨rfl,inj eq⟩
    · rename_i l
      exact (tail.avoid l v (by rw [← succ,← eq,zero]; exact ft j)).elim
    · rename_i k
      exact (tail.avoid k j (by rw [← succ,eq,zero]; exact ft v)).elim
    · rename_i k l
      obtain ⟨rfl,rfl⟩ := tail.inj k j l v eq
      exact ⟨rfl,rfl⟩
  · exact Fin.forall_fin_succ.mpr ⟨avoid,fun k j h => tail.avoid k j (Finset.mem_union_left _ h)⟩
  · exact Fin.forall_fin_succ.mpr ⟨sub,tail.inside⟩
  · intro hh k j l v
    cases k using Fin.cases <;> cases l using Fin.cases
    · exact ind hh j v
    · exact fun e => tail.antitop hh _ v _ (ft j) e.symm
    · exact tail.antitop hh _ j _ (ft v)
    · exact tail.anti hh _ j _ v
  · intro hh
    exact Fin.forall_fin_succ.mpr ⟨anti hh,
      fun k j y hy => tail.antitop hh k j y (Finset.mem_union_left _ hy)⟩
  · exact Fin.forall_fin_succ.mpr ⟨miss,
      fun k j b hb => tail.miss k j b (Finset.mem_union_left _ hb)⟩
  · intro k j A ha le
    cases k using Fin.cases with
    | succ k => exact tail.priv k j A (up A ha) le
    | zero =>
      let M := T ∪ (Finset.univ.erase j).image f
      refine (priv j (A ∩ M) Finset.inter_subset_right
        ((Finset.card_le_card Finset.inter_subset_left).trans le)).trans_le (p.mono ?_)
      rintro b ⟨hb,hb',hn⟩
      refine ⟨hb',?_⟩
      intro y hy ne
      rcases ha hy with ht|⟨⟨l,v⟩,rfl⟩
      · exact fun seen => hn ⟨y,Finset.mem_inter.mpr ⟨hy,Finset.mem_union_left _ ht⟩,seen⟩
      cases l using Fin.cases with
      | zero =>
        have vj : v ≠ j := fun e => ne (congrArg f e)
        exact fun seen => hn ⟨f v,Finset.mem_inter.mpr ⟨hy,Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨vj,Finset.mem_univ _⟩,rfl⟩)⟩,seen⟩
      | succ l => exact tail.miss l v b (Finset.mem_union_right _ hb)
  · exact fun v => Fin.forall_fin_succ.mpr ⟨few v,tail.few v⟩

variable {q q' : Proxy p}

theorem supplyZero : Supply p h n K B 0 w q X W i := by
  intro I _ c a z Q ci budget T Z ta zz sub inside S mem high
  let := p.fin
  have ok (j) : (S j).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp ((Nat.zero_lt_of_lt (high j)).trans_le ((q.dom _).trans (p.card _)))
  choose b hb using ok
  exact ⟨⟨fun k => Fin.elim0 k,b,hb,fun k => Fin.elim0 k,fun k => Fin.elim0 k,
    fun k => Fin.elim0 k,fun k => Fin.elim0 k,fun _ k => Fin.elim0 k,
    fun _ k => Fin.elim0 k,fun k => Fin.elim0 k,fun k => Fin.elim0 k,
    fun _ k => Fin.elim0 k⟩⟩

theorem Supply.restrict (old : Supply p h n K B u w q X W i)
    {X' : Set g.V} {W' : Set p.B} (xs : X' ⊆ X) (ws : W' ⊆ W)
    (dom : ∀ S, q'.ν S ≤ q.ν S) : Supply p h n K B u w q' X' W' i := by
  intro I _ c a z Q ci budget T Z ta zz sub inside S mem high
  exact old c a z Q ci budget T Z ta zz (sub.trans xs) (inside.trans ws)
    S (fun j => (mem j).trans ws) (fun j => (high j).trans_le (dom _))

theorem Supply.step {b : ℕ} (old : Supply p h n K B u w q X W i)
    (reg : p.Regular σ w) (sub : X ⊆ p.X) (loss : ∀ x ∈ X, p.ρ (p.support x \ W) ≤ b)
    (R : Record p h n (K+b) B E U) (us : U ⊆ X) :
    Supply p h n K B (u+1) w (next q R.C R.R i) R.Y (W \ R.exceptional) i := by
  intro I _ c a z Q ci budget T Z ta zz top inside S mem high
  rw [Overlap.budget,max_le_iff] at budget
  have one (j) := (options q R.C R.R i _ Q).mp (high j)
  choose D big sep good using one
  have top' : ↑T ⊆ R.domain := top.trans R.rows
  have subC (j) : D j ⊆ R.C := fun _ hx => (good j _ hx).1
  obtain ⟨f,hf,inj,av,miss,dis,test⟩ := sampleRows R D sep subC top'
    (fun b hb => (inside hb).2) ci ta zz (fun j => lt_of_le_of_lt budget.1 (big j))
  have fc (j) : f j ∈ R.C := subC j (hf j)
  have fx (j) : f j ∈ X := us (R.sub (R.adm.sub (fc j)))
  obtain ⟨H,hw,card,priv⟩ := reserve reg f ci ta (fun j => loss _ (fx j)) test
  have ts : ↑(T ∪ Finset.univ.image f) ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with ht|ht
    · exact us (R.sub (top' ht))
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact fx j
  have zs : ↑(Z ∪ H) ⊆ W := by
    intro b hb
    exact (Finset.mem_union.mp hb).elim (fun a => (inside a).1) (fun a => hw a)
  obtain ⟨tail⟩ := old c (a+c) (z + reserveCost c a (w K)) Q ci budget.2
    (T ∪ Finset.univ.image f) (Z ∪ H)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ta
      (Finset.card_image_le.trans (by simpa using ci))))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add zz card)) ts zs
    (fun j => S j ∩ p.slice i (f j)) (fun j _ h => (mem j h.1).1)
    (fun j => (good j _ (hf j)).2)
  refine prepend tail inj (fun j => sub (fx j)) av
    (fun hh j v => R.adm.ind hh _ (fc j) _ (fc v))
    (fun hh j y hy e => R.anti hh _ (top hy) _ (fc j) e.symm) miss priv ?_
  intro v
  have outside := (mem v (tail.blocks v).1).2
  exact (fewLists (fun j => R.R (f j)) (R.I (tail.block v)) dis
    (fun j h => R.meet _ (fc j) _ h outside)).trans (R.lengths.2 _)

def Ended (p : Blocks g r) (h n K B m t : ℕ) (w : ℕ → ℕ) :=
  ∀ (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r),
    X ⊆ p.X → Witness q (fun u => (u+1)^(r*m)*w u) →
    Supply p h n K B m w q X W i →
    t < χ g.G X → (∀ x ∈ X, t < q.ν (W ∩ p.slice i x)) → False

/-- Count the occurrences of each position. When a new record would
give a position its (m+1)st occurrence, apply the termination argument
on the starting rows of that record. -/
theorem countChain (reg : p.Regular σ w) (stop : Ended p h n K B m t w)
    (ch : Chain p h n (K+r*m*E) B E (t+r*m*E) l q X)
    (len : l ≤ r*m+1) (large : t+r*m*E < χ g.G X) :
    X ⊆ p.X ∧ Witness q (fun u => (u+1)^l*w u) ∧
    ∃ (W : Set p.B) (N : Fin r → ℕ), (∑ i, N i) = l ∧
      (∀ x ∈ X, p.ρ (p.support x \ W) ≤ l*E) ∧
      ∀ i, N i ≤ m ∧ Supply p h n K B (N i) w q X W i := by
  induction ch with
  | start X sub =>
    refine ⟨sub,?_,Set.univ,fun _ => 0,by simp,?_,fun _ => ⟨Nat.zero_le _,supplyZero⟩⟩
    · intro u S gt
      simpa only [pow_zero,one_mul,base] using reg.2.2 u S gt
    · intro x _
      exact (p.card _).trans (by simp)
  | @step l q X prev U us R i big ih =>
    have ys := R.rows.trans R.sub
    have lu : t+r*m*E < χ g.G U := large.trans_le (chi_mono _ ys)
    have ll : l ≤ r*m := by omega
    obtain ⟨sub,hw,W,N,sum,loss,all⟩ := ih (by omega) (lu.trans_le (chi_mono _ us))
    have low (x) (hx : x ∈ X) : p.ρ (p.support x \ W) ≤ r*m*E :=
      (loss x hx).trans (Nat.mul_le_mul_right E ll)
    have strict : N i < m := by
      by_contra! hge
      have eq : N i = m := le_antisymm (all i).1 hge
      have wit : Witness q (fun u => (u+1)^(r*m)*w u) := by
        intro u S gt
        obtain ⟨A,sub,small,v⟩ := hw u S gt
        exact ⟨A,sub,small.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ll)),v⟩
      have sp : Supply p h n K B m w q U W i := by
        rw [← eq]
        exact Supply.restrict (all i).2 us Set.Subset.rfl (fun _ => le_rfl)
      apply stop q U W i (us.trans sub) wit sp (lt_of_le_of_lt (Nat.le_add_right _ _) lu)
      intro x hx
      by_contra! small
      refine (big x hx).not_ge ((q.mono ?_).trans ((q.add _ _).trans
        (Nat.add_le_add small ((q.dom _).trans (low x (us hx))))))
      intro b hb
      exact (em (b ∈ W)).imp (fun h => ⟨h,hb⟩) (fun h => ⟨⟨i,hb⟩,h⟩)
    refine ⟨ys.trans (us.trans sub),?_,W \ R.exceptional,
      fun j => N j + if i = j then 1 else 0,?_,?_,?_⟩
    · have wh := supportWitness q R.C R.R i hw
      simpa only [pow_succ',Nat.mul_assoc] using wh
    · simp [Finset.sum_add_distrib,sum]
    · intro x hx
      rw [Nat.succ_mul]
      refine (p.mono ?_).trans ((p.subadd _ _).trans
        (Nat.add_le_add (loss x (us (ys hx))) (R.error x hx)))
      rintro b ⟨hb,no⟩
      exact (em (b ∈ W)).elim (fun h => Or.inr ⟨by by_contra hn; exact no ⟨h,hn⟩,hb⟩)
        (fun h => Or.inl ⟨hb,h⟩)
    · intro j
      by_cases e : i = j
      · subst j
        simp only
        exact ⟨strict,Supply.step (all i).2 reg sub low R us⟩
      · simp only [ite_eq_right e,Nat.add_zero]
        exact ⟨(all j).1,Supply.restrict (all j).2 (ys.trans us) Set.sdiff_subset
          (score_dom q R.C R.R i)⟩

theorem stops {s : FailedC F d h r σ K w} (term : Termination s n B m) (E : ℕ) :
    Stops s n (K+r*m*E) B E := by
  obtain ⟨t,ht⟩ := term
  refine ⟨r*m+1,t+r*m*E,?_⟩
  intro j q X ch Y sub _
  by_contra! gt
  have ended : Ended (s.p j) h n K B m t w := ht j
  obtain ⟨_,_,W,N,eq,_,all⟩ :=
    countChain (s.reg j) ended ch le_rfl (gt.trans_le (chi_mono _ sub))
  have le : ∑ i, N i ≤ r*m := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (all i).1))
  omega

/-- At height one a single pool suffices. All selected rows have a
common neighbour. Passing to an independent subset preserves privacy. -/
theorem lowTerm {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i, (s.g i).G.cliqueNum ≤ k) (n B : ℕ)
    (enough : (k+d).choose k ≤ n) : Termination s n B ((k+d).choose k) := by
  let m := (k+d).choose k
  let t := budget 1 B n (w K) m 0 0
  refine ⟨t,?_⟩
  intro j q X W i _ _ supply large high
  have ne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    rw [e,chi_zero] at large
    omega)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z⟩ := supply (I := Unit) 1 0 0 t (by simp) le_rfl ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (fun _ => W)
    (fun _ => Set.Subset.rfl) (fun _ => (high _ hx).trans_le (q.mono Set.inter_subset_left))
  let f := fun l => z.row l ()
  let S := Finset.univ.image f
  have inj : Function.Injective f := fun l v e => (z.inj l () v () e).1
  have count : S.card = m := by simp [S,Finset.card_image_of_injective _ inj,m]
  rcases ramsey (s.g j).G S k d count.ge with ⟨A,_,hc⟩|⟨A,sub,size,ind⟩
  · exact ((clique_iff _ _).mp (clique j)) A hc
  let e : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using size)
  have one (v : Fin (d+1)) : ∃ l, f l = (e.symm v).val := by
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp (sub (e.symm v).property)
    exact ⟨l,eq⟩
  choose row eq using one
  apply s.fails j
  refine inducedStar (z.block ()) i (fun v => f (row v)) ?_
    (fun _ => z.inside _ _) (fun _ => z.adj _ _) ?_ ?_
  · intro v u he
    dsimp only at he
    rw [eq,eq] at he
    exact e.symm.injective (Subtype.ext he)
  · intro v u adj
    rw [eq,eq] at adj
    exact (s.g j).G.isIndepSet_iff.mp ind (e.symm v).property (e.symm u).property adj.ne adj
  · intro v
    have st : (↑S : Set (s.g j).V) ⊆ ↑(∅ : Finset (s.g j).V) ∪
        Set.range (Function.uncurry z.row) := by
      intro y hy
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
      exact Or.inr ⟨(l,()),rfl⟩
    refine (z.priv (row v) () S st (count.trans_le enough)).trans_le ((s.p j).mono ?_)
    rintro b ⟨hb,hn⟩
    refine ⟨hb,?_⟩
    rintro _ ⟨u,rfl⟩ ne
    exact hn _ (Finset.mem_image_of_mem f (Finset.mem_univ (row u))) ne

end
end GS.Overlap

/-! ### Upstream module `GSProof/Prune.lean` -/

/-! Claim 15. Give each child coordinate its own m alternatives.
Conditional on the other choices, forbid the targets of all incoming
conflicts. The number of such targets is at most the sum of the
out-degree bounds of the fixed choices. -/
namespace GS.Overlap
open Records _root_.SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r d h n K B : ℕ} {p : Blocks g r}
    {i : Fin r} {T : Finset g.V} {Z : Finset p.B}

theorem prune {J : Type} [Fintype J] {m : ℕ} {S : J × Fin m → Set p.B}
    (a : Selected p (h+2) n K B d i T Z S)
    (room : Fintype.card J * (Fintype.card J * (d*B)) < m) :
    ∃ f : J → Fin m, ∀ j k, j ≠ k → ∀ x, a.block (j,f j) ∉ p.support (a.row x (k,f k)) := by
  let victims := fun (k : J) (v : J × Fin m) (x : Fin d) =>
    Finset.univ.filter fun t => a.block v ∈ p.support (a.row x (k,t))
  let targets := fun k v => Finset.univ.biUnion (victims k v)
  let bad := fun (k : J) (f : J → Fin m) =>
    (Finset.univ.erase k).biUnion (fun j => targets k (j,f j))
  have cost (k v x) : (victims k v x).card ≤ B := by
    refine (Finset.card_le_card_of_injOn (fun t => (k,t)) ?_ ?_).trans (a.few v x)
    · exact fun _ ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  have total (k v) : (targets k v).card ≤ d*B := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ (victims k v) B (fun x _ => cost k v x)
  have stable (k : J) (f : J → Fin m) (v : Fin m) : bad k (Function.update f k v) = bad k f := by
    unfold bad
    apply Finset.biUnion_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have few (k f) : (bad k f).card ≤ Fintype.card J * (d*B) :=
    (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => total _ _)).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
  obtain ⟨f,hf⟩ := sample (fun _ : J => Fin m) bad stable few (fun _ => by simpa using room)
  refine ⟨f,?_⟩
  intro j k ne x e
  exact hf k (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩⟩)
end
end GS.Overlap

/-! ### Upstream module `GSProof/Upper.lean` -/

namespace GS.Overlap
open _root_.SimpleGraph Records Layer
open scoped Classical
noncomputable section
variable {g : Graph} {r h d n K σ B Q : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
   {X : Set g.V} {W : Set p.B} {F : Graph → Prop} {q : Proxy p} {i : Fin r}

def zoom (p : Blocks g r) (q : Proxy p) (X : Set g.V) (sub : X ⊆ p.X)
    (W : Set p.B) (i : Fin r) : Blocks g 1 := by
  letI := p.fin
  exact { p.atPosition X sub i W (fun _ => (∅ : Finset Unit)) with
    ρ := fun S : Set W => q.ν (Subtype.val '' S)
    mono := fun _ _ h => q.mono (Set.image_mono h)
    subadd := fun S T => by
      refine le_trans (q.mono ?_) (q.add _ _)
      rintro _ ⟨x,hx,rfl⟩
      exact hx.imp (fun h => ⟨x,h,rfl⟩) (fun h => ⟨x,h,rfl⟩)
    card := fun S => (q.dom _).trans ((p.card _).trans (Set.ncard_image_le)) }

theorem zoom_reg (reg : p.Regular σ w) (sub : X ⊆ p.X) {v : ℕ → ℕ} (wit : Witness q v)
    (W : Set p.B) (i : Fin r) : (zoom p q X sub W i).Regular σ v := by
  let := p.fin
  have orig := p.posRegular reg X sub i W (fun _ => (∅ : Finset Unit))
  refine ⟨orig.1,orig.2.1,?_⟩
  intro t U gt
  obtain ⟨Z,sz,small,big⟩ := wit t (Subtype.val '' U) gt
  let A : Set W := Subtype.val ⁻¹' Z
  have incl : A ⊆ U := by
    intro x hx
    obtain ⟨z,hz,eq⟩ := sz hx
    exact Subtype.val_injective eq ▸ hz
  have eq : Subtype.val '' A = Z := Set.image_preimage_eq_of_subset
    (sz.trans (Set.image_subset_range _ _))
  refine ⟨A,incl,?_,?_⟩
  · have nc := Set.ncard_image_of_injective A (f := Subtype.val) Subtype.val_injective
    rw [eq] at nc
    exact nc.ge.trans small
  · change t < q.ν (Subtype.val '' A)
    rwa [eq]

theorem zoom_mass (sub : X ⊆ p.X) (y : g.V) :
    q.ν (W ∩ p.slice i y) ≤
      (zoom p q X sub W i).ρ ((zoom p q X sub W i).support y) := by
  apply q.mono
  exact fun b hb => ⟨⟨b,hb.1⟩,⟨0,hb.2⟩,rfl⟩

structure Canopy (p : Blocks g r) (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r)
    (d h Q : ℕ) where
  f : Full d h ↪g g.G
  T : Finset g.V
  Z : Finset p.B
  sites : EndPt d h → Set p.B
  rows : ↑T ⊆ X
  used : ↑Z ⊆ W
  numT : T.card ≤ Nat.card (Addr d h)
  numZ : Z.card ≤ Nat.card (Addr d h)
  shape : ∀ x, f x ∈ T ∨ ∃ b ∈ Z, f x = p.pos (b,i)
  ins : ∀ u, sites u ⊆ W
  mass : ∀ u, Q < q.ν (sites u)
  fresh : ∀ u, ∀ b ∈ sites u, b ∉ Z
  adj : ∀ u, ∀ b ∈ sites u, ∀ x, g.G.Adj (f x) (p.pos (b,i)) ↔ x = u.val

theorem canopy (sub : X ⊆ p.X)
    (res : (zoom p q X sub W i).Result d h (Q + Nat.card (Addr d h))) :
    Nonempty (Canopy p q X W i d h Q) := by
  let := p.fin
  let := Fintype.ofFinite p.B
  let := Fintype.ofFinite (Addr d h)
  obtain ⟨_,f,shape,leaf⟩ := res
  let T := (Finset.univ.image f).filter (· ∈ X)
  let Z := Finset.univ.filter (fun b : p.B => b ∈ W ∧ p.pos (b,i) ∈ Set.range f)
  have sz : Z.card ≤ Nat.card (Addr d h) := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    refine le_trans ?_ (Finset.card_image_le (f := f))
    apply Finset.card_le_card_of_injOn (fun b => p.pos (b,i))
    · intro b hb
      obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
    · exact fun _ _ _ _ eq => congrArg Prod.fst (p.pos.injective eq)
  let D := fun u : EndPt d h => (zoom p q X sub W i).kept (Set.range f ∩ X) (f u.val)
  let S := fun u => Subtype.val '' D u
  refine ⟨⟨f,T,Z,fun u => S u \ ↑Z,fun _ hx => (Finset.mem_filter.mp hx).2,
    fun _ hz => (Finset.mem_filter.mp hz).2.1,?_,sz,?_,?_,?_,fun _ _ h => h.2,?_⟩⟩
  · rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  · intro x
    rcases shape x with h|⟨b,hb⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),h⟩)
    · exact Or.inr ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property,x,hb⟩,hb⟩
  · rintro u _ ⟨⟨b,hb,rfl⟩,_⟩
    exact b.property
  · intro u
    have big : Q + Nat.card (Addr d h) < q.ν (S u) := (leaf u.val u.property).2
    have cov : S u ⊆ (S u \ ↑Z) ∪ ↑Z := fun _ hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩
    have cost := (q.dom ↑Z).trans ((p.card _).trans (Set.ncard_coe_finset _).le)
    have add := (q.mono cov).trans (q.add _ _)
    exact lt_of_not_ge fun le => big.not_ge (add.trans (Nat.add_le_add le (cost.trans sz)))
  · rintro u _ ⟨⟨b,hb,rfl⟩,_⟩ x
    constructor
    · intro adj
      rcases shape x with hx|⟨z,hz⟩
      · exact f.injective (by_contra fun ne => hb.2 (f x) ⟨⟨x,rfl⟩,hx⟩ ne ⟨0,adj⟩)
      · rw [hz] at adj
        exact (p.independent i z.val b.val adj).elim
    · rintro rfl
      obtain ⟨_,he⟩ := hb.1
      exact he

abbrev Site (d h : ℕ) := EndPt d h × Fin d

def back (v : EndPt d (h+1)) := (exact_depth v).choose

theorem right (v : EndPt d (h+1)) : child (back v) = v.val := (exact_depth v).choose_spec.symm

theorem back_inj : Function.Injective (@back d h) := by
  intro x y he
  apply Subtype.ext
  rw [← right x,← right y,he]

theorem finishHigh (hd : 2 ≤ d) (hn : Nat.card (Addr d (h+2)) ≤ n)
    (sub : X ⊆ p.X) (t : Canopy p q X W i d h Q)
    [Fintype (Site d h)] {m : ℕ}
    (a : Selected p (h+2) n K B d i t.T t.Z
      (fun x : Site d h × Fin m => t.sites x.1.1))
    (u : Site d h → Fin m)
    (avoid : ∀ j k, j ≠ k → ∀ x, a.block (j,u j) ∉ p.support (a.row x (k,u k))) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+2))
  let b := fun z : Site d h => a.block (z,u z)
  let y := fun z => p.pos (b z,i)
  let R := fun (z : Site d (h+1)) => a.row z.2 (back z.1,u (back z.1))
  have bi : Function.Injective b := by
    intro j k he
    by_contra ne
    let x : Fin d := ⟨0,by omega⟩
    apply avoid j k ne x
    change b j ∈ _
    rw [he]
    exact ⟨i,a.adj _ _⟩
  have yi : Function.Injective y := fun _ _ he => bi (congrArg Prod.fst (p.pos.injective he))
  have yout (z) : y z ∉ p.X := p.outside _
  have ri : Function.Injective R := by
    intro j k he
    obtain ⟨eq1,eq2⟩ := a.inj j.2 (back j.1,u (back j.1)) k.2 (back k.1,u (back k.1)) he
    exact Prod.ext (back_inj (congrArg Prod.fst eq2)) eq1
  have ry (z v) : g.G.Adj (y z) (R v) ↔ z = back v.1 := by
    constructor
    · intro h
      exact by_contra fun ne => avoid z _ ne v.2 ⟨i,h.symm⟩
    · rintro rfl
      exact (a.adj _ _).symm
  have xy (x z) : t.f x ≠ y z := by
    intro he
    rcases t.shape x with hx|⟨v,hv,hx⟩
    · exact yout z (he ▸ sub (t.rows hx))
    · have eq : v = b z := congrArg Prod.fst (p.pos.injective (hx.symm.trans he))
      exact t.fresh z.1 _ (a.blocks (z,u z)) (show b z ∈ t.Z from eq ▸ hv)
  obtain ⟨f,fo,fn'⟩ := graft t.f y yi xy (fun x z => t.adj _ _ (a.blocks (z,u z)) x)
    (fun _ _ => p.independent _ _ _)
  have old (x) (v) : ¬ g.G.Adj (t.f x) (R v) := by
    intro edge
    rcases t.shape x with hx|⟨l,hl,hx⟩
    · exact a.antitop (by omega) _ _ _ hx edge.symm
    · rw [hx] at edge
      exact a.miss _ _ _ hl ⟨i,edge.symm⟩
  have diff (x) (v) : f x ≠ R v := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo]
      intro e
      rcases t.shape x with hx|⟨l,_,hx⟩
      · exact a.avoid _ _ (e ▸ hx)
      · exact p.outside (l,i) ((e.symm.trans hx) ▸ a.inside v.2 (back v.1,u (back v.1)))
    · rw [fn']
      exact fun eq => yout z (eq.symm ▸ a.inside v.2 (back v.1,u (back v.1)))
  have attach (x) (v : Site d (h+1)) : g.G.Adj (f x) (R v) ↔ x = v.1.val := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo]
      refine iff_of_false (old _ _) ?_
      intro eq
      have depth := v.1.property
      rw [← eq] at depth
      change x.val.length = h+1 at depth
      have := x.property
      omega
    · rw [fn',ry,← right v.1]
      exact child_inj.eq_iff.symm
  obtain ⟨f',fo',fn''⟩ := graft f R ri diff attach (fun _ _ => a.anti (by omega) _ _ _ _)
  have shape (x) : f' x ∈ t.T ∨ f' x ∈ Set.range (Function.uncurry a.row) ∨
      ∃ b, f' x = p.pos (b,i) := by
    rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [fo']
      rcases Layer.split x with ⟨x,rfl⟩|⟨z,rfl⟩
      · rw [fo]
        exact (t.shape x).imp_right fun ⟨v,_,eq⟩ => Or.inr ⟨v,eq⟩
      · exact Or.inr (Or.inr ⟨b z,fn' z⟩)
    · exact Or.inr (Or.inl ⟨(z.2,(back z.1,u (back z.1))),(fn'' _).symm⟩)
  refine ⟨i,f',?_,?_⟩
  · intro x
    rcases shape x with hx|⟨⟨z,j⟩,e⟩|ht
    · exact Or.inl (sub (t.rows hx))
    · exact Or.inl (e ▸ a.inside z j)
    · exact Or.inr ht
  · intro x hx
    obtain ⟨z,rfl⟩ := exact_depth (⟨x,hx⟩ : EndPt d (h+2))
    rw [fn'']
    let U := Set.range f' ∩ p.X
    let A := (Set.toFinite U).toFinset
    have subA : ↑A ⊆ (↑t.T : Set g.V) ∪ Set.range (Function.uncurry a.row) := by
      rw [show (↑A : Set g.V) = U by simp [A]]
      rintro v ⟨⟨x,rfl⟩,hv⟩
      rcases shape x with h|h|⟨u,e⟩
      · exact .inl h
      · exact .inr h
      · exact (p.outside _ (e ▸ hv)).elim
    have size : A.card ≤ n := by
      rw [← Set.ncard_eq_toFinset_card]
      exact (Set.ncard_le_ncard (Set.inter_subset_left (s := Set.range f') (t := p.X))).trans
        ((Set.ncard_range_of_injective f'.injective).le.trans hn)
    refine ⟨a.inside _ _,?_⟩
    have ok := a.priv z.2 (back z.1,u (back z.1)) A subA size
    simpa only [A,Set.Finite.coe_toFinset] using ok

/-- End of Claim 15 for the higher covers. The sets are copied once per
prospective child, with separate alternatives in each such coordinate. -/
theorem highTerm {s : FailedC F d (h+2) r σ K w} (hd : 2 ≤ d) (cover : Cover F h)
    (n B : ℕ) (enough : Nat.card (Addr d (h+2)) ≤ n) : Termination s n B d := by
  let := Fintype.ofFinite (Site d h)
  let L := Fintype.card (Site d h)
  let m := L * (L * (d*B)) + 1
  let I := Site d h × Fin m
  let N := Nat.card (Addr d h)
  let Q := budget (Fintype.card I) B n (w K) d N N
  obtain ⟨t,step⟩ := cover d hd 1 Nat.zero_lt_one σ (Q+N) (fun u => (u+1)^(r*d)*w u)
  refine ⟨t,?_⟩
  intro j q X W i sub wit supply big high
  obtain ⟨z⟩ := canopy (Q := Q) sub (step _ (s.member j) (zoom (s.p j) q X sub W i)
    (zoom_reg (s.reg j) sub wit W i) big
    (fun y hy => (high y hy).trans_le (zoom_mass sub y)))
  let S := fun x : I => z.sites x.1.1
  obtain ⟨sel⟩ := supply (Fintype.card I) N N Q le_rfl le_rfl z.T z.Z
    z.numT z.numZ z.rows z.used S (fun x => z.ins _) (fun x => z.mass _)
  obtain ⟨u,avoid⟩ := prune sel (Nat.lt_succ_self _)
  exact s.fails j (finishHigh hd enough sub z sel u avoid)

end
end GS.Overlap

/-! ### Upstream module `GSProof/Book.lean` -/

namespace GS.Designation
open _root_.SimpleGraph Positions
variable {g : Graph} {r : ℕ}

/-- Data after m rounds of Section 6. The functions are total, with
the designated entries specified on W. A true label denotes case (i). -/
structure Book (p : Blocks g r) (L : Finset (Fin r)) (h n K c u v m : ℕ)
    (W : Set p.B) (U : Set g.V) where
  q : Proxy p
  big : ∀ x ∈ U, K+n*c < q.ν (p.support x)
  sub : U ⊆ p.X
  A : Type
  J : p.B → Finset A
  width : ∀ b, (J b).card ≤ v
  names : ∀ b, (J b).Nonempty
  traces : ∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ v
  label : p.B → Fin m → Fin r × Bool
  uses : ∀ b ∈ W, ∀ i, (label b i).1 ∈ L
  value : Fin m → p.B → g.V
  rows : ∀ i, ∀ b ∈ W, value i b ∈ p.X
  touch : ∀ i, ∀ b ∈ W, g.G.Adj (value i b) (p.pos (b,(label b i).1))
  mass : ∀ i, ∀ b ∈ W, K+n*c < q.ν (p.support (value i b))
  anti : 2 ≤ h → ∀ i j, ∀ b ∈ W, ∀ b' ∈ W, ¬ g.G.Adj (value i b) (value j b')
  avoids : 2 ≤ h → ∀ i, ∀ b ∈ W, ∀ y ∈ U, ¬ g.G.Adj (value i b) y
  tag : Fin m → p.B → Finset A
  H : Fin m → g.V → Finset A
  narrow : ∀ i y, (H i y).card ≤ u
  tagSub : ∀ i, ∀ b ∈ W, tag i b ⊆ J b
  record : ∀ i, ∀ b ∈ W, ∀ b' ∈ W, b' ∈ p.support (value i b) → ¬ Disjoint (tag i b) (J b')
  overlap : ∀ i, ∀ b ∈ W, ∀ y, (y ∈ U ∨ ∃ j > i, ∃ b' ∈ W, y = value j b') →
    Disjoint (tag i b) (H i y) → q.ν (p.support (value i b) ∩ p.support y) ≤ c
  same : ∀ i j, i < j → ∀ b ∈ W, (label b j).2 = true → Disjoint (tag i b) (H i (value j b))
  second : ∀ i, ∀ b ∈ W, (label b i).2 = false → ∀ t, t ≤ n → ∀ Y : Fin t → g.V, ∀ j : Fin t,
    Y j = value i b → (∀ j' < j, ∃ i' < i, ∃ b' ∈ W, Y j' = value i' b') →
    (∀ j' > j, Y j' ∈ U ∨ ∃ i' > i, ∃ b' ∈ W, Y j' = value i' b') →
    Nonempty (SecondRecord p Y j K)

def Books {F : Graph → Prop} {d h σ K : ℕ} {w : ℕ → ℕ}
    (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n c u m : ℕ) :=
  ∃ v, ∀ b, ∃ (i : ℕ) (W : Set (s.p i).B) (U : Set (s.g i).V),
    TwoLists (s.p i) W U (lost (s.p i) L) t ∧ b < (s.p i).κ W U ∧
    Nonempty (Book (s.p i) L h n K c u v m W U)

end GS.Designation

/-! ### Upstream module `GSProof/Erasures.lean` -/

/-! Section 6. Observation 4 on the candidate lists, keeping the
permanent names. Erasing a symbol adds its entire I-trace to the
exceptional blocks, so the fixed record bound controls the cost. -/
namespace GS.Records
open _root_.SimpleGraph Positions
open scoped Classical
noncomputable section

variable {r h n K B E σ : ℕ} {w : ℕ → ℕ}
    {g : Graph} {p : Blocks g r} {U : Set g.V}

def culled (R : Record p h n K B E U) (S : Set g.V) :=
  R.C.filter fun z => z ∈ S

theorem mem_culled {R : Record p h n K B E U} {S : Set g.V} {z : g.V} :
    z ∈ culled R S ↔ z ∈ R.C ∧ z ∈ S := Finset.mem_filter

def nonpermanent (R : Record p h n K B E U) (z : g.V) :=
  (R.R z).filter fun x => x ∉ Set.range R.permanent

def removed (R : Record p h n K B E U) (D : Finset R.A) :=
  {u | ∃ x ∈ D, x ∈ R.I u}

def remain (R : Record p h n K B E U) (D : Finset R.A) :=
  {y | y ∈ R.Y ∧ p.ρ (removed R D ∩ p.support y) ≤ B*B}

theorem eraseCost (R : Record p h n K B E U) (sub : U ⊆ p.X)
    (D : Finset R.A) (size : D.card ≤ B) :
    χ g.G (R.Y \ remain R D) ≤ B*B := by
  have le : p.κ (removed R D) R.Y ≤ B*B :=
    (p.kappa_mono (Set.Subset.refl _) (R.rows.trans (R.sub.trans sub))).trans
      ((kappaSum p (fun x => {u | x ∈ R.I u}) _ D B (fun x _ => R.traces x)).trans
        (Nat.mul_le_mul_right _ size))
  refine (chi_mono _ ?_).trans ((p.kappa_le _ _ _).mp le)
  exact fun _ h => ⟨h.1,lt_of_not_ge fun hn => h.2 ⟨h.1,hn⟩⟩

def eraseRecord (R : Record p h n K B E U) (S : Set g.V) (D : Finset R.A)
    (safe : ∀ x ∈ D, x ∉ Set.range R.permanent) :
    Record p h n K B (E+B*B) U where
  domain := R.domain
  sub := R.sub
  C := culled R S
  adm := by
    have inc : culled R S ⊆ R.C := Finset.filter_subset _ _
    refine ⟨fun _ hz => R.adm.sub (inc hz),fun hh _ hz _ hy => R.adm.ind hh _ (inc hz) _ (inc hy),?_⟩
    intro A sub size
    exact (Finset.card_le_card (Finset.filter_subset_filter _ inc)).trans (R.adm.test A sub size)
  Y := remain R D
  rows := fun _ h => R.rows h.1
  anti := fun hh _ h z hz => R.anti hh _ h.1 _ (Finset.mem_filter.mp hz).1
  A := R.A
  I := R.I
  R := fun z => R.R z \ D
  permanent := R.permanent
  owns := by
    intro z y
    have hn : R.permanent y ∉ D := fun h => safe _ h ⟨y,rfl⟩
    rw [Finset.mem_sdiff,R.owns,and_iff_left hn]
  lengths := ⟨fun z => (Finset.card_le_card Finset.sdiff_subset).trans (R.lengths.1 z),R.lengths.2⟩
  traces := R.traces
  exceptional := R.exceptional ∪ removed R D
  error := by
    intro y hy
    rw [Set.union_inter_distrib_right]
    exact (p.subadd _ _).trans (Nat.add_le_add (R.error y hy.1) hy.2)
  meet := by
    intro z hz u hu no
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp
      (R.meet z (Finset.mem_filter.mp hz).1 u hu (fun h => no (Or.inl h)))
    exact Finset.not_disjoint_iff.mpr ⟨x,hx,Finset.mem_sdiff.mpr
      ⟨hy,fun he => no (Or.inr ⟨x,he,hx⟩)⟩⟩

def charge (R : Record p h n K B E U) (W : Set p.B) (L : Finset (Fin r))
    (S : Set g.V) := p.κ (W ∩ touched p L (culled R S)) R.Y

theorem chargeZero (R : Record p h n K B E U) (W : Set p.B) (L : Finset (Fin r)) :
    charge R W L ∅ = 0 := by
  exact Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [culled,touched,chi_zero]))

theorem eraseOne (R : Record p h n K B E U) (sub : U ⊆ p.X)
    (reg : p.Regular σ w) (W : Set p.B) (L : Finset (Fin r))
    (S : Set g.V) (D : Finset R.A) (b T : ℕ)
    (big : b+B*B < charge R W L S) (common : ∀ z ∈ S, D ⊆ nonpermanent R z)
    (low : ∀ a ∉ D, charge R W L {z | z ∈ S ∧ a ∈ nonpermanent R z} ≤ T) :
    ∃ Q : Record p h n K B (E+B*B) U,
      b < p.κ (W ∩ touched p L Q.C) Q.Y ∧
      ∀ a, p.κ {u | u ∈ W ∧ ∃ z ∈ Q.C, u ∈ good p L z ∧ a ∈ Q.R z} Q.Y ≤ max σ T := by
  have ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by
    rw [h,chargeZero] at big
    omega
  obtain ⟨z,hz⟩ := ne
  have size := ((Finset.card_le_card (common _ hz)).trans
    (Finset.card_le_card (Finset.filter_subset _ _))).trans (R.lengths.1 z)
  have safe : ∀ x ∈ D, x ∉ Set.range R.permanent :=
    fun _ hx => (Finset.mem_filter.mp (common _ hz hx)).2
  let Q := eraseRecord R S D safe
  have rows : Q.Y ⊆ R.Y := fun _ h => h.1
  refine ⟨Q,?_,?_⟩
  · by_contra! le
    apply big.not_ge
    refine (p.kappa_mono (Set.Subset.refl _)
      (show R.Y ⊆ Q.Y ∪ (R.Y \ Q.Y) from fun _ h =>
        (em _).imp_right (fun hn => ⟨h,hn⟩))).trans
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le ?_))
    exact (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans (eraseCost R sub D size))
  intro a
  by_cases per : a ∈ Set.range R.permanent
  · obtain ⟨y,rfl⟩ := per
    have sy := rows.trans (R.rows.trans (R.sub.trans sub))
    refine (p.kappa_mono ?_ sy).trans ((trace reg R.adm (R.sub.trans sub) y).trans
      (le_max_left _ _))
    rintro u ⟨_,z,hc,⟨i,_,he⟩,hz⟩
    have eq := (R.owns z y).mp (Finset.mem_sdiff.mp hz).1
    subst y
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,i,he⟩
  by_cases ha : a ∈ D
  · refine le_trans (p.kappa_rows _ _) ?_
    refine (chi_mono _ (U := ∅) ?_).trans (by simp [chi_zero])
    rintro y ⟨_,u,⟨_,z,_,_,hz⟩,_⟩
    exact ((Finset.mem_sdiff.mp hz).2 ha).elim
  · refine (p.kappa_mono ?_ rows).trans ((low a ha).trans (le_max_right _ _))
    rintro u ⟨hw,z,hc,he,hz⟩
    obtain ⟨hc,hs⟩ := Finset.mem_filter.mp hc
    exact ⟨hw,z,mem_culled.mpr ⟨hc,hs,Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hz).1,per⟩⟩,he⟩

theorem eraseSequence (g : ℕ → Graph) (p : ∀ i, Blocks (g i) r)
    (W : ∀ i, Set (p i).B) (U : ∀ i, Set (g i).V) (L : Finset (Fin r))
    (reg : ∀ i, (p i).Regular σ w) (sub : ∀ i, U i ⊆ (p i).X)
    (recd : ∀ i, Record (p i) h n K B E (U i))
    (large : ∀ i, i < (p i).κ (W i ∩ touched (p i) L (recd i).C) (recd i).Y) :
    ∃ T, ∀ b, ∃ i > b, ∃ R : Record (p i) h n K B (E+B*B) (U i),
      b < (p i).κ (W i ∩ touched (p i) L R.C) R.Y ∧
      ∀ a, (p i).κ {u | u ∈ W i ∧ ∃ z ∈ R.C, u ∈ good (p i) L z ∧ a ∈ R.R z} R.Y ≤ T := by
  have big : ∀ j, ∃ i, j < charge (recd i) (W i) L Set.univ := by
    intro j
    exact ⟨j,by simpa [charge,culled] using large j⟩
  obtain ⟨T,choose⟩ := eraseCommon (fun i => nonpermanent (recd i))
    (fun i => charge (recd i) (W i) L) (fun i => chargeZero _ _ _) B
    (fun i x => (Finset.card_le_card (Finset.filter_subset _ _)).trans ((recd i).lengths.1 x)) big
  refine ⟨max σ T,?_⟩
  intro b
  let f := fun i => (p i).κ (W i) (recd i).Y
  obtain ⟨i,S,D,gt,hD,low⟩ := choose (max (b+B*B) ((Finset.range (b+1)).sup f))
  have late : b < i := by
    by_contra! le
    apply gt.not_ge
    exact ((p i).kappa_mono Set.inter_subset_left (Set.Subset.refl _)).trans
      ((Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))).trans
        (le_max_right _ _))
  exact ⟨i,late,eraseOne (recd i) (sub i) (reg i) (W i) L S D b T
    (lt_of_le_of_lt (le_max_left _ _) gt) hD low⟩
end
end GS.Records

/-! ### Upstream module `GSProof/Designation.lean` -/

/-! Section 6. One designation round, with the reserve fixed before
discarding blocks. Each appended round stores its own certificate of
privacy against any permitted earlier and later choices. -/

namespace GS.Designation
open _root_.SimpleGraph Positions Records Overlap
open scoped Classical
noncomputable section
variable {g : Graph} {r h d n K c u v m B E K' T σ t : ℕ} {w : ℕ → ℕ}
    {p : Blocks g r} {L : Finset (Fin r)} {W : Set p.B} {U D : Set g.V}
    {F : Graph → Prop}

namespace Book

def active (W : Set p.B) (L : Finset (Fin r)) (x : g.V) := W ∩ good p L x

variable (a : Book p L h n K c u v m W U)

def accepts (b : p.B) (x : g.V) := ∀ i, Disjoint (a.tag i b) (a.H i x)

def reserve (C : Finset g.V) :=
  {b | ∃ x ∈ C, b ∈ active (p:=p) W L x ∧ a.accepts b x}

def many (x : g.V) (e : ℕ) :=
  ∀ S : Finset a.A, S.card ≤ n*(m*u+v) →
    K + n*e < p.ρ {b | b ∈ active (p:=p) W L x ∧ Disjoint (a.J b) S}

/-- The second-kind witness only needs the row positions chosen so
far. The earlier tags are small because they lie in the old lists. -/
theorem secondWitness (C : Finset g.V) (z : g.V) (hz : z ∈ C) (e : ℕ)
    (many : a.many z e) {s : ℕ} (le : s ≤ n) (Y : Fin s → g.V) (j : Fin s)
    (y : Y j = z)
    (early : ∀ i < j, ∃ l, ∃ b ∈ W, Y i = a.value l b)
    (late : ∀ i > j, p.ρ (a.reserve C ∩ p.support (Y i)) ≤ e) :
    Nonempty (SecondRecord p Y j K) := by
  subst z
  have one (i : Fin s) : ∃ R : Finset a.A, R.card ≤ v ∧
      (i < j → ∀ b ∈ W, b ∈ p.support (Y i) → ¬ Disjoint (a.J b) R) := by
    by_cases hi : i < j
    · obtain ⟨l,b,hb,eq⟩ := early i hi
      refine ⟨a.tag l b,(Finset.card_le_card (a.tagSub _ _ hb)).trans (a.width b),?_⟩
      intro _ b' hb' hy dis
      rw [eq] at hy
      exact a.record l b hb b' hb' hy dis.symm
    · exact ⟨∅,by simp,fun h => (hi h).elim⟩
  choose hits bound ht using one
  let avoid := Finset.univ.biUnion (fun l => a.H l (Y j))
  have sz : avoid.card ≤ m*u := by
    simpa using RoundData.sizeUnion Finset.univ _ u (fun l => a.narrow l (Y j))
  refine ⟨⟨a.A,a.J,hits,avoid,active (p:=p) W L (Y j),a.reserve C,e,m*u,v,n,
    j.isLt.le.trans le,sz.trans (Nat.le_mul_of_pos_left (m*u) ((Nat.zero_lt_of_lt j.isLt).trans_le le)),
    fun i _ => bound i,?_,?_,fun i hi b hb => ht i hi b hb.1,late,fun S hS => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right e le) K) (many S hS)⟩⟩
  · rintro b ⟨_,i,_,adj⟩
    exact ⟨i,adj⟩
  · intro b hb dis
    exact ⟨Y j,hz,hb,fun i => dis.mono (a.tagSub i b hb.1)
      (Finset.subset_biUnion_of_mem (fun l => a.H l (Y j)) (Finset.mem_univ i))⟩

structure Step (R : Record p h n K' B E D) (T : ℕ) where
  domain : D ⊆ U
  V : Set p.B
  Y : Set g.V
  sub : V ⊆ W
  sy : Y ⊆ R.Y
  clean : ∀ b ∈ V, b ∉ R.exceptional
  z : p.B → g.V
  pos : p.B → Fin r
  sees : ∀ b ∈ V, z b ∈ R.C ∧ pos b ∈ L ∧ g.G.Adj (z b) (p.pos (b,pos b))
  H : g.V → Finset R.A
  width : ∀ y, (H y).card ≤ u
  overlap : ∀ b ∈ V, ∀ y ∈ Y, Disjoint (R.R (z b)) (H y) →
    a.q.ν (p.support (z b) ∩ p.support y) ≤ c
  traces : ∀ x, p.κ {b | b ∈ V ∧ x ∈ R.R (z b)} Y ≤ T
  first : Bool
  accepts : first = true → ∀ b ∈ V, a.accepts b (z b)
  penalty : ℕ
  many : first = false → ∀ b ∈ V, a.many (z b) penalty
  low : first = false → ∀ y ∈ Y, p.ρ (a.reserve R.C ∩ p.support y) ≤ penalty

namespace Step
variable {a} {R : Record p h n K' B E D} (s : Step a R T)

theorem rows : s.Y ⊆ U := s.sy.trans (R.rows.trans (R.sub.trans s.domain))

theorem des (b : p.B) (hb : b ∈ s.V) : s.z b ∈ U :=
  s.domain (R.sub (R.adm.sub (s.sees _ hb).1))

def value : Fin (m+1) → p.B → g.V := Fin.lastCases s.z a.value

def label (b : p.B) : Fin (m+1) → Fin r × Bool :=
  Fin.lastCases (s.pos b,s.first) (a.label b)

theorem future {i : Fin m} {y : g.V}
    (later : y ∈ s.Y ∨ ∃ j > i.castSucc, ∃ b' ∈ s.V, y = s.value j b') :
    y ∈ U ∨ ∃ j > i, ∃ b' ∈ W, y = a.value j b' := by
  rcases later with hy|⟨j,lt,b,hb,rfl⟩
  · exact Or.inl (s.rows hy)
  induction j using Fin.lastCases with
  | last => exact Or.inl (by simpa [value] using s.des b hb)
  | cast j => exact Or.inr ⟨j,Fin.castSucc_lt_castSucc_iff.mp lt,b,s.sub hb,by simp [value]⟩

theorem second :
    ∀ i, ∀ b ∈ s.V, (s.label b i).2 = false → ∀ t, t ≤ n → ∀ Y : Fin t → g.V, ∀ j : Fin t,
    Y j = s.value i b → (∀ j' < j, ∃ i' < i, ∃ b' ∈ s.V, Y j' = s.value i' b') →
    (∀ j' > j, Y j' ∈ s.Y ∨ ∃ i' > i, ∃ b' ∈ s.V, Y j' = s.value i' b') →
    Nonempty (SecondRecord p Y j K) := by
  intro i b hb hi t le Y j val past later
  induction i using Fin.lastCases with
  | last =>
    simp only [value,label,Fin.lastCases_last] at val hi
    refine a.secondWitness R.C _ (s.sees _ hb).1 _ (s.many hi _ hb) le Y j val ?_ ?_
    · intro l hl
      obtain ⟨i,lt,b',h',eq⟩ := past _ hl
      induction i using Fin.lastCases with
      | last => exact lt.false.elim
      | cast i => exact ⟨i,b',s.sub h',by simpa [value] using eq⟩
    · intro l hl
      apply s.low hi
      rcases later l hl with hy|⟨i,lt,_⟩
      · exact hy
      · exact ((Fin.le_last i).not_gt lt).elim
  | cast i =>
    simp only [value,label,Fin.lastCases_castSucc] at val hi
    refine a.second i b (s.sub hb) hi t le Y j val ?_ (fun l hl => s.future (later l hl))
    intro l hl
    obtain ⟨i',lt,b',h',eq⟩ := past _ hl
    induction i' using Fin.lastCases with
    | last => exact ((Fin.le_last i.castSucc).not_gt lt).elim
    | cast i' => exact ⟨i',Fin.castSucc_lt_castSucc_iff.mp lt,b',s.sub h',by simpa [value] using eq⟩

def J (b : p.B) : Finset (a.A ⊕ R.A) :=
  (a.J b).map Function.Embedding.inl ∪ (R.I b ∪ R.R (s.z b)).map Function.Embedding.inr

def tag : Fin (m+1) → p.B → Finset (a.A ⊕ R.A) :=
  Fin.lastCases (fun b => (R.R (s.z b)).map Function.Embedding.inr)
    (fun i b => (a.tag i b).map Function.Embedding.inl)
def except : Fin (m+1) → g.V → Finset (a.A ⊕ R.A) :=
  Fin.lastCases (fun y => (s.H y).map Function.Embedding.inr)
    (fun i y => (a.H i y).map Function.Embedding.inl)

theorem trace (x) : p.κ {b | b ∈ s.V ∧ x ∈ s.J b} s.Y ≤ v+B+B+T := by
  cases x with
  | inl x =>
    apply le_trans _ (show p.κ {b | b ∈ W ∧ x ∈ a.J b} U ≤ v+B+B+T from
      (a.traces _).trans (by omega))
    apply p.kappa_mono _ s.rows
    intro b hb
    exact ⟨s.sub hb.1,by simpa [J] using hb.2⟩
  | inr x =>
    let V₁ := {b | x ∈ R.I b}
    let V₂ := {b | b ∈ s.V ∧ x ∈ R.R (s.z b)}
    have inc : {b | b ∈ s.V ∧ Sum.inr x ∈ s.J b} ⊆ V₁ ∪ V₂ := by
      intro b hb
      have h : x ∈ R.I b ∨ x ∈ R.R (s.z b) := by simpa [J] using hb.2
      exact h.imp_right (fun he => ⟨hb.1,he⟩)
    have tr : p.κ V₁ s.Y ≤ B :=
      (p.kappa_mono (Set.Subset.refl _) (s.rows.trans a.sub)).trans (R.traces _)
    refine (p.kappa_mono inc (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
      ((Nat.add_le_add tr (s.traces _)).trans (by omega)))

theorem oldsub (b) : (a.J b).map Function.Embedding.inl ⊆ s.J b :=
  Finset.subset_union_left

theorem newsub (b) : (R.I b).map Function.Embedding.inr ⊆ s.J b :=
  (Finset.map_subset_map.mpr Finset.subset_union_left).trans Finset.subset_union_right

def append : Book p L h n K c u (v+B+B+T) (m+1) s.V s.Y where
  q := a.q
  big := fun x hx => a.big x (s.rows hx)
  sub := s.rows.trans a.sub
  A := a.A ⊕ R.A
  J := s.J
  width := by
    intro b
    unfold J
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map,Finset.card_map]
    apply (Nat.add_le_add (a.width b) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (R.lengths.2 _) (R.lengths.1 _)))).trans
    omega
  names := fun b => (a.names b).map.mono (s.oldsub b)
  traces := s.trace
  label := s.label
  uses := by
    intro b hb i
    induction i using Fin.lastCases with
    | last => simpa [label] using (s.sees _ hb).2.1
    | cast i => simpa [label] using a.uses _ (s.sub hb) i
  value := s.value
  rows := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [value] using a.sub (s.des _ hb)
    | cast i => simpa [value] using a.rows i _ (s.sub hb)
  touch := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [label,value] using (s.sees _ hb).2.2
    | cast i => simpa [label,value] using a.touch i _ (s.sub hb)
  mass := by
    intro i b hb
    induction i using Fin.lastCases with
    | last => simpa [value] using a.big _ (s.des _ hb)
    | cast i => simpa [value] using a.mass i _ (s.sub hb)
  anti := by
    intro hh i j b hb b' hb'
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only
      [value,Fin.lastCases_last,Fin.lastCases_castSucc]
    · exact R.adm.ind hh _ (s.sees _ hb).1 _ (s.sees _ hb').1
    · exact fun e => a.avoids hh _ _ (s.sub hb') _ (s.des _ hb) e.symm
    · exact a.avoids hh _ _ (s.sub hb) _ (s.des _ hb')
    · exact a.anti hh _ _ _ (s.sub hb) _ (s.sub hb')
  avoids := by
    intro hh i b hb y hy
    induction i using Fin.lastCases with
    | last =>
      simp only [value,Fin.lastCases_last]
      exact fun e => R.anti hh _ (s.sy hy) _ (s.sees _ hb).1 e.symm
    | cast i => simpa [value] using a.avoids hh i _ (s.sub hb) _ (s.rows hy)
  tag := s.tag
  H := s.except
  narrow := by
    intro i y
    induction i using Fin.lastCases with
    | last => simpa [except] using s.width y
    | cast i => simpa [except] using a.narrow i y
  tagSub := by
    intro i b hb
    induction i using Fin.lastCases with
    | last =>
      simp only [tag,Fin.lastCases_last]
      exact (Finset.map_subset_map.mpr Finset.subset_union_right).trans Finset.subset_union_right
    | cast i =>
      simp only [tag,Fin.lastCases_castSucc]
      exact (Finset.map_subset_map.mpr (a.tagSub i b (s.sub hb))).trans (s.oldsub b)
  record := by
    intro i b hb b' hb' hy dis
    induction i using Fin.lastCases with
    | last =>
      simp only [value,tag,Fin.lastCases_last] at hy dis
      apply R.meet _ (s.sees _ hb).1 _ hy (s.clean _ hb')
      exact (Finset.disjoint_map _).mp (dis.mono_right (s.newsub _)).symm
    | cast i =>
      simp only [value,tag,Fin.lastCases_castSucc] at hy dis
      apply a.record _ _ (s.sub hb) _ (s.sub hb') hy
      exact (Finset.disjoint_map _).mp (dis.mono_right (s.oldsub _))
  overlap := by
    intro i b hb y hy dis
    induction i using Fin.lastCases with
    | last =>
      simp only [value,tag,except,Fin.lastCases_last,Finset.disjoint_map] at dis ⊢
      exact s.overlap _ hb _ (hy.resolve_right fun ⟨i,h,_⟩ => (Fin.le_last i).not_gt h) dis
    | cast i =>
      simp only [value,tag,except,Fin.lastCases_castSucc,Finset.disjoint_map] at dis ⊢
      exact a.overlap _ _ (s.sub hb) _ (s.future hy) dis
  same := by
    intro i j ij b hb kind
    induction i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt ij).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [value,tag,except,label,Fin.lastCases_castSucc,Fin.lastCases_last,
          Finset.disjoint_map] at kind ⊢
        exact s.accepts kind b hb i
      | cast j =>
        simp only [value,tag,except,label,Fin.lastCases_castSucc,Finset.disjoint_map] at kind ⊢
        exact a.same i j (Fin.castSucc_lt_castSucc_iff.mp ij) b (s.sub hb) kind
  second := s.second
end Step
end Book

theorem shrinkRows {k b : ℕ} (size : k+b < p.κ W U)
    (loss : χ g.G (U \ D) ≤ b) : k < p.κ W D := by
  by_contra! no
  have inc : U ⊆ D ∪ (U \ D) := fun x hx => (em (x ∈ D)).imp_right (fun h => ⟨hx,h⟩)
  exact size.not_ge ((p.kappa_mono (Set.Subset.refl _) inc).trans
    ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add no
      ((p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ hx => hx.1)).trans loss)))))

theorem shrinkBlocks {k b : ℕ} {S : Set p.B} (size : k+b < p.κ W U)
    (loss : p.κ S U ≤ b) : k < p.κ (W \ S) U := by
  by_contra! no
  have inc : W ⊆ (W \ S) ∪ S := fun x hx => (em (x ∈ S)).symm.imp_left (fun h => ⟨hx,h⟩)
  exact size.not_ge ((p.kappa_mono inc (Set.Subset.refl _)).trans
    ((p.kappa_subadd _ _ _).trans (Nat.add_le_add no loss)))

theorem kappaZero (p : Blocks g r) {S : Set p.B} {U : Set g.V} {b : ℕ}
    (h : ∀ x ∈ U, p.ρ (S ∩ p.support x) ≤ b) : p.κ S U ≤ b := by
  apply (p.kappa_le _ _ _).mpr
  have empty : {x | x ∈ U ∧ b < p.ρ (S ∩ p.support x)} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ hx => hx.2.not_ge (h _ hx.1))
  simp [Blocks.small,empty,chi_zero]

namespace Book

/-- A finite version of the two cases on page 14. Choose the penalty e
to exceed the target by the exceptional block loss. -/
theorem dichotomy (a : Book p L h n K c u v m W U) (R : Record p h n K' B E D)
    {Y : Set g.V} (sub : Y ⊆ R.Y)
    (k e : ℕ) (ek : k+E ≤ e)
    (big : k+E+e+e < p.κ (W ∩ touched p L R.C) Y) :
    ∃ (V : Set p.B) (Z : Set g.V) (first : Bool), V ⊆ W ∧ Z ⊆ Y ∧
      k < p.κ V Z ∧ (∀ b ∈ V, b ∉ R.exceptional) ∧
      (∀ b ∈ V, ∃ z ∈ R.C, b ∈ good p L z ∧ (first = true → a.accepts b z)) ∧
      (first = false → ∀ y ∈ Z, p.ρ (a.reserve R.C ∩ p.support y) ≤ e) := by
  let S := W ∩ touched p L R.C
  let A := a.reserve R.C
  have err := kappaZero p (S:=R.exceptional) (U:=Y) (b:=E)
    (fun x hx => R.error x (sub hx))
  by_cases small : p.κ A Y ≤ e
  · let Z := {y | y ∈ Y ∧ p.ρ (A ∩ p.support y) ≤ e}
    have loss : χ g.G (Y \ Z) ≤ e := by
      refine (chi_mono _ ?_).trans ((p.kappa_le A Y e).mp small)
      exact fun _ h => ⟨h.1,lt_of_not_ge fun le => h.2 ⟨h.1,le⟩⟩
    have rem : k+E+e < p.κ (S \ A) Y := shrinkBlocks big small
    have num := shrinkRows (D:=Z) rem loss
    have zy : Z ⊆ Y := fun _ h => h.1
    have bnd := (p.kappa_mono (Set.Subset.refl _) zy).trans err
    refine ⟨(S \ A) \ R.exceptional,Z,false,fun _ h => h.1.1.1,zy,
      shrinkBlocks num bnd,fun _ h => h.2,?_,fun _ _ hy => hy.2⟩
    intro b hb
    obtain ⟨z,hz,good⟩ := hb.1.1.2
    exact ⟨z,hz,good,by simp⟩
  · have large : k+E < p.κ A Y := ek.trans_lt (lt_of_not_ge small)
    refine ⟨A \ R.exceptional,Y,true,?_,Set.Subset.refl _,shrinkBlocks large err,
      fun _ h => h.2,?_,by simp⟩
    · rintro b ⟨⟨z,_,hb,_⟩,_⟩
      exact hb.1
    · rintro b ⟨⟨z,hz,hb,ok⟩,_⟩
      exact ⟨z,hz,hb.2,fun _ => ok⟩

theorem step (a : Book p L h n K c (c*B) v m W U) (R : Record p h n K' B E D)
    (ctl : ControlledOverlap a.q U h n K' B E c)
    (dom : D ⊆ U) (k e : ℕ) (ek : k+E ≤ e)
    (many : ∀ x ∈ D, a.many x e)
    (big : k+E+e+e+c < p.κ (W ∩ touched p L R.C) R.Y)
    (traces : ∀ x, p.κ {b | b ∈ W ∧ ∃ z ∈ R.C, b ∈ good p L z ∧ x ∈ R.R z} R.Y ≤ T) :
    ∃ s : Step a R T, k < p.κ s.V s.Y := by
  obtain ⟨Y,sub,cost,H,hw,over_⟩ := ctl D dom R
  obtain ⟨V,Z,flag,vw,zy,num,clean,touch,low⟩ := a.dichotomy R sub k e ek
    (shrinkRows big cost)
  have ne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr fun empty =>
    num.not_ge ((p.kappa_rows _ _).trans (by simp [empty,chi_zero]))
  obtain ⟨b,hb⟩ := ne
  obtain ⟨x,_,⟨i,_⟩,_⟩ := touch b hb
  have one (b : p.B) : ∃ z i, b ∈ V → z ∈ R.C ∧ i ∈ L ∧
      g.G.Adj z (p.pos (b,i)) ∧ (flag = true → a.accepts b z) := by
    by_cases h : b ∈ V
    · obtain ⟨z,hz,⟨i,hi,e⟩,acc⟩ := touch b h
      exact ⟨z,i,fun _ => ⟨hz,hi,e,acc⟩⟩
    · exact ⟨x,i,fun hv => (h hv).elim⟩
  choose z pos info using one
  have sy := zy.trans sub
  refine ⟨⟨dom,V,Z,vw,sy,clean,z,pos,?_,H,hw,?_,?_,flag,?_,e,?_,low⟩,num⟩
  · intro b hb
    obtain ⟨hz,hi,e,_⟩ := info b hb
    exact ⟨hz,hi,e⟩
  · exact fun b hb y hy => over_ _ (info _ hb).1 _ (zy hy)
  · intro x
    refine (p.kappa_mono ?_ sy).trans (traces x)
    intro b hb
    obtain ⟨hz,hi,e,_⟩ := info b hb.1
    exact ⟨vw hb.1,z b,hz,⟨pos b,hi,e⟩,hb.2⟩
  · exact fun hf b hb => (info _ hb).2.2.2 hf
  · exact fun _ b hb => many _ (R.sub (R.adm.sub (info _ hb).1))

/-- Initial lists consist of a different permanent symbol for every block. -/
def start (q : Proxy p) (sub : U ⊆ p.X)
    (big : ∀ x ∈ U, K+n*c < q.ν (p.support x)) : Book p L h n K c u 1 0 W U where
  q := q
  sub := sub
  big := big
  A := p.B
  J := fun b => {b}
  width := by simp
  names := by simp
  traces := by
    intro b
    apply kappaZero
    intro y _
    refine (p.card _).trans ?_
    have inc : {x | x ∈ W ∧ b ∈ ({x} : Finset p.B)} ∩ p.support y ⊆ {b} :=
      fun _ hx => (Finset.mem_singleton.mp hx.1.2).symm
    exact (Set.ncard_le_ncard inc).trans (by simp)
  label := fun _ => Fin.elim0
  uses := fun _ _ i => Fin.elim0 i
  value := Fin.elim0
  rows := fun i => Fin.elim0 i
  touch := fun i => Fin.elim0 i
  mass := fun i => Fin.elim0 i
  anti := fun _ i => Fin.elim0 i
  avoids := fun _ i => Fin.elim0 i
  tag := Fin.elim0
  H := Fin.elim0
  narrow := fun i => Fin.elim0 i
  tagSub := fun i => Fin.elim0 i
  record := fun i => Fin.elim0 i
  overlap := fun i => Fin.elim0 i
  same := fun i => Fin.elim0 i
  second := fun i => Fin.elim0 i

end Book

structure Work (s : FailedC F d h r σ K w) (L : Finset (Fin r))
    (H : ∀ i, Set (s.g i).V → Prop) (t n K' B E c v m : ℕ) where
  i : ℕ
  W : Set (s.p i).B
  U : Set (s.g i).V
  a : Book (s.p i) L h n K c (c*B) v m W U
  ls : TwoLists (s.p i) W U (lost (s.p i) L) t
  dom : ∀ Z ⊆ U, H i Z
  ctl : ControlledOverlap a.q U h n K' B (E+B*B) c

variable {s : FailedC F d h r σ K w} {H : ∀ i, Set (s.g i).V → Prop}

def Large (s : FailedC F d h r σ K w) (L : Finset (Fin r))
    (H : ∀ i, Set (s.g i).V → Prop) (t n K' B E c v m : ℕ) :=
  ∀ j, ∃ z : Work s L H t n K' B E c v m, j < (s.p z.i).κ z.W z.U

/-- Ensure (19) before producing the record. No bound on the trace
width of the next designation is needed here. -/
theorem prepare (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (large : Large s L H t n K' B E c v m) (j : ℕ) :
    ∃ z : Work s L H t n K' B E c v m, ∃ D ⊆ z.U, (∀ x ∈ D, z.a.many x j) ∧
      ∃ R : Record (s.p z.i) h n K' B E D,
        j < (s.p z.i).κ (z.W ∩ touched (s.p z.i) L R.C) R.Y := by
  let v' := v + n*(m*(c*B)+v)
  obtain ⟨M,hm⟩ := esc v' (K+n*j)
  obtain ⟨N,hn⟩ := prod j
  obtain ⟨z,big⟩ := large (N+M)
  let p := s.p z.i
  obtain ⟨U,sub,high,thick⟩ := (p.kappa_large _ _ _).mp big
  let D := {x | x ∈ U ∧ z.a.many x j}
  have du : D ⊆ U := fun _ h => h.1
  have trace (a) : p.κ {b | b ∈ z.W ∧ a ∈ z.a.J b} U ≤ v' :=
    (p.kappa_mono (Set.Subset.refl _) sub).trans
      ((z.a.traces a).trans (Nat.le_add_right _ _))
  have loss : χ (s.g z.i).G (U \ D) ≤ M := by
    refine (chi_mono _ ?_).trans
      (hm z.i z.W U (sub.trans z.a.sub)
        (Positions.restrictLists z.ls (Set.Subset.refl _) sub)
        (fun x hx => (Nat.le_add_left M N).trans_lt (thick x hx)) z.a.J
        (fun b => (z.a.width b).trans (Nat.le_add_right _ _)) trace)
    intro x hx
    have fail : ¬ z.a.many x j := fun h => hx.2 ⟨hx.1,h⟩
    unfold Book.many at fail
    push Not at fail
    obtain ⟨S,sz,low⟩ := fail
    exact ⟨hx.1,S,sz.trans (Nat.le_add_left _ _),low⟩
  have tall : N+M < p.κ z.W U :=
    (p.kappa_large _ _ _).mpr ⟨U,Set.Subset.refl _,high,thick⟩
  have num := shrinkRows tall loss
  have dz := du.trans sub
  exact ⟨z,D,dz,fun _ hx => hx.2,hn z.i z.W D (dz.trans z.a.sub)
    (Positions.restrictLists z.ls (Set.Subset.refl _) dz) (z.dom D dz) num⟩

/-- Choose a fixed enlarged width after erasure, before the next
target is prescribed. The old reserve and avoidance estimate are
unchanged by the subsequent deletions. -/
theorem advance (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (large : Large s L H t n K' B E c v m) :
    ∃ v', Large s L H t n K' B E c v' (m+1) := by
  choose z D sub many R num using prepare esc prod large
  obtain ⟨T,erased⟩ := eraseSequence (fun j => s.g (z j).i)
    (fun j => s.p (z j).i) (fun j => (z j).W) D L
    (fun j => s.reg (z j).i) (fun j => (sub j).trans (z j).a.sub) R num
  refine ⟨v+B+B+T,?_⟩
  intro k
  let e := k + (E+B*B)
  obtain ⟨j,late,R',gt,tr⟩ := erased (k+(E+B*B)+e+e+c)
  have past (x) (hx : x ∈ D j) : (z j).a.many x e := by
    intro S hs
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left n (show e ≤ j by omega)) _)
      (many j x hx S hs)
  obtain ⟨d,sz⟩ := (z j).a.step R' (z j).ctl (sub j) k e le_rfl past gt tr
  exact ⟨⟨(z j).i,d.V,d.Y,d.append,Positions.restrictLists (z j).ls d.sub d.rows,
    fun Z hz => (z j).dom Z (hz.trans d.rows),
    fun Z hz => (z j).ctl Z (hz.trans d.rows)⟩,sz⟩

/-- Section 6 up to the choice of the common position and rounds. -/
theorem designate (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (ready : ∀ b, ∃ i W U q, U ⊆ (s.p i).X ∧ TwoLists (s.p i) W U (lost (s.p i) L) t ∧
      (∀ Z ⊆ U, H i Z) ∧ ControlledOverlap q U h n K' B (E+B*B) c ∧
      (∀ x ∈ U, K+n*c < q.ν ((s.p i).support x)) ∧ b < (s.p i).κ W U)
    (m : ℕ) : Books s L t n c (c*B) m := by
  have seq (j : ℕ) : ∃ v, Large s L H t n K' B E c v j := by
    induction j with
    | zero =>
      refine ⟨1,?_⟩
      intro b
      obtain ⟨i,W,U,q,sub,ls,dom,ctl,big,num⟩ := ready b
      exact ⟨⟨i,W,U,Book.start q sub big,ls,dom,ctl⟩,num⟩
    | succ j ih =>
      obtain ⟨_,large⟩ := ih
      exact advance esc prod large
  obtain ⟨v,large⟩ := seq m
  refine ⟨v,?_⟩
  intro b
  obtain ⟨z,big⟩ := large b
  exact ⟨z.i,z.W,z.U,z.ls,big,⟨z.a⟩⟩

end
end GS.Designation

/-! ### Upstream module `GSProof/Assembly.lean` -/

/-! Section 6, final assembly. The designated rows use the initial
indices, ordered by selected round. The remaining indices enumerate the
old rows of the top tree. -/
namespace GS.Designation
open _root_.SimpleGraph Positions
noncomputable section
variable {g : Graph} {r d h n K c u v m q t a : ℕ} {p : Blocks g r}
  {L : Finset (Fin r)} {W : Set p.B} {U : Set g.V}
  {B : Book p L h n K c u v m W U}

/-- A choice of rounds in increasing order, one round per leaf. -/
theorem selectRounds (D : Finset (Fin m)) (size : q ≤ D.card) :
    ∃ f : Fin q → Fin m, StrictMono f ∧ ∀ i, f i ∈ D := by
  obtain ⟨S,sub,eq⟩ := Finset.exists_subset_card_eq size
  exact ⟨S.orderEmbOfFin eq,(S.orderEmbOfFin eq).strictMono,
    fun i => sub (S.orderEmbOfFin_mem eq i)⟩

structure Plan (B : Book p L h n K c u v m W U) (q t a : ℕ) where
  block : p.B
  label : Fin r × Bool
  round : Fin q → Fin m
  inc : StrictMono round
  owner : Fin q → Fin a
  mono : Monotone owner
  default : Fin a
  old : Fin t → g.V
  oldMem : ∀ j, old j ∈ U
  top : Finset p.B
  inside : (top : Set p.B) ⊆ W
  pool : Fin a → Finset p.B
  active : ∀ i, (pool i : Set p.B) ⊆ W
  spread : ∀ i, Separated B.J (pool i)
  same : ∀ i, ∀ b ∈ pool i, ∀ j, B.label b (round j) = label
  count : q+t ≤ n
  room : ∀ i, top.card*v + a*v + (q+t)*(q+t)*u < (pool i).card

namespace Plan
variable (s : Plan B q t a)

def own : Fin (q+t) → Fin a :=
  Fin.addCases (motive := fun _ => Fin a) s.owner (fun _ => s.default)

def val : Fin (q+t) → p.B → g.V :=
  Fin.addCases (motive := fun _ => p.B → g.V) (fun i => B.value (s.round i))
    (fun j _ => s.old j)

def stamp : Fin (q+t) → p.B → Finset B.A :=
  Fin.addCases (motive := fun _ => p.B → Finset B.A) (fun i => B.tag (s.round i))
    (fun _ _ => ∅)

def avoid : Fin (q+t) → g.V → Finset B.A :=
  Fin.addCases (motive := fun _ => g.V → Finset B.A) (fun i => B.H (s.round i))
    (fun _ _ => ∅)

theorem right (j : Fin t) : ¬ (Fin.natAdd q j).val < q := by simp

theorem indexed (i : Fin (q+t)) (hi : i.val < q) :
    ∃ j : Fin q, i = Fin.castAdd t j := ⟨⟨i.val,hi⟩,rfl⟩

theorem previous (i : Fin (q+t)) (hi : ¬ i.val < q) :
    ∃ j : Fin t, i = Fin.natAdd q j :=
  ⟨⟨i.val-q,by omega⟩,Fin.ext (by simp;omega)⟩

def data : RoundData p (q+t) a K where
  block := s.block
  position := s.label.1
  leaf i := i.val < q
  owner := s.own
  top := s.top
  pool := s.pool
  value := s.val
  A := B.A
  J := B.J
  tag := s.stamp
  exceptions := s.avoid
  nonempty := B.names
  spread := s.spread
  v := v
  u := u
  width := B.width
  room := s.room
  ordered := by
    intro i j lt hj
    have hi : i.val < q := Nat.lt_trans lt hj
    refine ⟨hi,?_⟩
    obtain ⟨i,rfl⟩ := indexed _ hi
    obtain ⟨j,rfl⟩ := indexed _ hj
    simpa only [own,Fin.addCases_left] using s.mono (show i ≤ j from le_of_lt lt)
  fixed := by
    intro i hi b b'
    obtain ⟨i,rfl⟩ := previous _ hi
    simp only [val,Fin.addCases_right]
  rows := by
    intro i b hb
    by_cases hi : i.val < q
    · obtain ⟨i,rfl⟩ := indexed _ hi
      simp only [val,Fin.addCases_left]
      exact B.rows _ _ (s.active _ hb)
    · obtain ⟨i,rfl⟩ := previous _ hi
      simp only [val,Fin.addCases_right]
      exact B.sub (s.oldMem i)
  touch := by
    intro i hi b hb
    obtain ⟨i,rfl⟩ := indexed _ hi
    have e := B.touch (s.round i) b (s.active _ hb)
    rw [s.same _ _ hb i] at e
    simpa only [val,Fin.addCases_left] using e
  tagSub := by
    intro i hi b hb
    obtain ⟨i,rfl⟩ := indexed _ hi
    simp only [stamp,Fin.addCases_left]
    exact B.tagSub _ b (s.active _ hb)
  record := by
    intro i hi b hb b' hb'
    obtain ⟨i,rfl⟩ := indexed _ hi
    simp only [val,stamp,Fin.addCases_left]
    apply B.record _ b (s.active _ hb)
    rcases hb' with hu|⟨a,ha⟩
    · exact s.inside hu
    · exact s.active a ha
  narrow := by
    intro i y
    by_cases hi : i.val < q
    · obtain ⟨i,rfl⟩ := indexed _ hi
      simpa only [avoid,Fin.addCases_left] using B.narrow (s.round i) y
    · obtain ⟨j,rfl⟩ := previous _ hi
      simp [avoid]

@[simp] theorem newVal (i : Fin q) (b) :
    s.data.value (Fin.castAdd t i) b = B.value (s.round i) b := by simp [data,val]
@[simp] theorem oldVal (j : Fin t) (b) :
    s.data.value (Fin.natAdd q j) b = s.old j := by simp [data,val]
@[simp] theorem newOwn (i : Fin q) :
    s.data.owner (Fin.castAdd t i) = s.owner i := by simp [data,own]
@[simp] theorem newTag (i : Fin q) (b) :
    s.data.tag (Fin.castAdd t i) b = B.tag (s.round i) b := by simp [data,stamp]
@[simp] theorem newExc (i : Fin q) (x) :
    s.data.exceptions (Fin.castAdd t i) x = B.H (s.round i) x := by simp [data,avoid]

theorem later (i : Fin q) (j : Fin (q+t)) (lt : Fin.castAdd t i < j)
    (b) (hb : b ∈ s.data.pool (s.data.owner j)) :
    s.data.value j b ∈ U ∨ ∃ l > s.round i, ∃ x ∈ W, s.data.value j b = B.value l x := by
  by_cases hj : j.val < q
  · obtain ⟨j,rfl⟩ := indexed _ hj
    exact Or.inr ⟨s.round j,s.inc (show i < j from lt),b,s.active _ hb,s.newVal _ _⟩
  · obtain ⟨j,rfl⟩ := previous _ hj
    rw [s.oldVal]
    exact Or.inl (s.oldMem _)

theorem kinds : s.data.Kinds := by
  cases kind : s.label.2 with
  | true =>
    refine Or.inl ⟨B.q,c,?_,?_,?_⟩
    · intro i hi b hb
      obtain ⟨i,rfl⟩ := indexed i hi
      rw [s.newVal]
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ s.count) _)
        (B.mass _ _ (s.active _ hb))
    · intro i j lt hi b hb b' hb'
      obtain ⟨i,rfl⟩ := indexed i hi
      rw [s.newVal,s.newTag,s.newExc]
      exact B.overlap _ _ (s.active _ hb) _ (s.later _ _ lt _ hb')
    · intro i j lt hi hj _ b hb
      obtain ⟨i,rfl⟩ := indexed i hi
      obtain ⟨j,rfl⟩ := indexed j hj
      rw [s.newTag,s.newExc,s.newVal]
      exact B.same _ _ (s.inc (show i < j from lt)) b (s.active _ hb)
        (by rw [s.same _ _ hb j,kind])
  | false =>
    right
    intro f good i hi
    obtain ⟨i,rfl⟩ := indexed i hi
    let b := f (s.data.owner (Fin.castAdd t i))
    have hb : b ∈ s.data.pool (s.data.owner (Fin.castAdd t i)) := good _
    refine B.second (s.round i) b (s.active _ hb) (by rw [s.same _ _ hb i,kind])
      _ s.count _ _ (s.newVal i b) ?_ ?_
    · intro j lt
      obtain ⟨j,rfl⟩ := indexed j (Nat.lt_trans lt i.isLt)
      exact ⟨s.round j,s.inc (show j < i from lt),_,s.active _ (good _),s.newVal _ _⟩
    · intro j lt
      exact s.later _ _ lt _ (good _)

theorem deletion (high : 2 ≤ h) (i j) (hi : s.data.leaf i)
    (x) (hx : x ∈ s.data.pool (s.data.owner i)) (y) (hy : y ∈ s.data.pool (s.data.owner j)) :
    ¬ g.G.Adj (s.data.value i x) (s.data.value j y) := by
  obtain ⟨i,rfl⟩ := indexed _ hi
  rw [s.newVal]
  by_cases hj : j.val < q
  · obtain ⟨j,rfl⟩ := indexed _ hj
    rw [s.newVal]
    exact B.anti high _ _ _ (s.active _ hx) _ (s.active _ hy)
  · obtain ⟨j,rfl⟩ := previous _ hj
    rw [s.oldVal]
    exact B.avoids high _ _ (s.active _ hx) _ (s.oldMem j)

end Plan

variable {F : Graph → Prop} {σ k : ℕ} {w : ℕ → ℕ}

/-- The one parent can use any of the active blocks in the
homogeneous pool. The two privacy alternatives both come from the
same indexing of the selected rounds. -/
theorem star {s : FailedC F (d+1) 1 r σ K w}
    (prod : Books s L t ((k+d).choose k) c u (r*2*((k+d).choose k))) :
    Nonempty (StarSurvivors s k) := by
  let n := (k+d).choose k
  let m := r*2*n
  obtain ⟨v,more⟩ := prod
  let M := v+n*n*u
  obtain ⟨j,W,U,_,large,⟨B⟩⟩ := more (Fintype.card (ChoiceLabel r m)*(M*v*v))
  refine ⟨⟨j,m,le_rfl,W,U,B.A,B.J,B.label,v,v,M,B.width,fun b _ => B.names b,
    B.traces,large,?_⟩⟩
  intro P sub big sep z D size flat
  obtain ⟨f,inc,mem⟩ := selectRounds D size
  obtain ⟨x,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  let a : Plan B n 0 1 := {
    block := x
    label := z
    round := f
    inc := inc
    owner := fun _ => 0
    mono := monotone_const
    default := 0
    old := Fin.elim0
    oldMem := fun i => Fin.elim0 i
    top := ∅
    inside := by simp
    pool := fun _ => P
    active := fun _ => sub
    spread := fun _ => sep
    same := fun _ b hb i => flat b hb _ (mem i)
    count := le_rfl
    room := fun _ => by simpa [M] using big }
  exact ⟨a.data,rfl,fun _ => rfl,fun i => i.isLt,a.kinds⟩

open Layer
namespace Shape
variable (a : RoundData p n m K)

/-- The tree is first built on slots. The actual blocks for the
parents are chosen afterwards using the reverse-pool argument. -/
def graph : SimpleGraph a.Slot where
  Adj := a.edge
  symm := by
    constructor
    rintro (i|b) (j|b') e
    · exact ⟨e.2.1,e.1,e.2.2.symm⟩
    · exact e
    · exact e
    · exact e
  loopless := by
    constructor
    rintro (i|b) e
    · exact e.2.2.ne rfl
    · exact e

/-- Slots belonging to a prescribed vertex of the old tree. -/
inductive Old : g.V → a.Slot → Prop
  | row (i : Fin n) (hi : ¬ a.leaf i) : Old (a.value i a.block) (.inl i)
  | block (b : ↥a.top) : Old (p.pos (b.val,a.position)) (.inr (.inl b))

variable {a}

theorem actual {x : g.V} {i : a.Slot} (hi : Old a x i) :
    a.realize (fun _ => a.block) i = x := by cases hi <;> rfl

theorem oldEdge {x y : g.V} {i j : a.Slot} (hi : Old a x i) (hj : Old a y j) :
    (graph a).Adj i j ↔ g.G.Adj x y := by
  cases hi <;> cases hj
  case row.row i hi j hj => exact ⟨fun e => e.2.2,fun e => ⟨hi,hj,e⟩⟩
  case row.block i hi b => exact ⟨fun e => e.2,fun e => ⟨hi,e⟩⟩
  case block.row b i hi => exact ⟨fun e => e.2.symm,fun e => ⟨hi,e.symm⟩⟩
  case block.block b c => exact iff_of_false id (p.independent _ _ _)

theorem disjoint {x : g.V} {i : a.Slot} (hi : Old a x i)
    {j : Fin n} (hj : a.leaf j) :
    i ≠ .inl j ∧ ¬ (graph a).Adj i (.inl j) := by
  cases hi with
  | row u hu =>
    exact ⟨fun h => hu ((Sum.inl.inj h).symm ▸ hj),fun e => e.2.1 hj⟩
  | block b => exact ⟨by simp,fun e => e.1 hj⟩

def tip (x : EndPt d h × Fin d) : EndPt d (h+1) := ⟨child x,child_depth x⟩

def childEquiv (d h) : EndPt d h × Fin d ≃ EndPt d (h+1) :=
  Equiv.ofBijective tip ⟨fun _ _ eq => child_inj (congrArg Subtype.val eq),by
    intro x
    obtain ⟨z,hz⟩ := exact_depth x
    exact ⟨z,Subtype.ext hz.symm⟩⟩

theorem size (d h) : Nat.card (EndPt d h) = d^h := by
  induction h with
  | zero =>
    let u : EndPt d 0 := ⟨⟨[],by simp⟩,rfl⟩
    have e : EndPt d 0 ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => u
      left_inv := fun x => Subtype.ext (Subtype.ext (List.length_eq_zero_iff.mp x.property).symm)
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    simp
  | succ h ih =>
    rw [← Nat.card_congr (childEquiv d h), Nat.card_prod,ih,Nat.card_fin,pow_succ]

/-- Ingredients for the grafts. Each new parent slot owns exactly
its group of new leaf slots. -/
structure Layout (a : RoundData p n m K) (d h : ℕ) where
  tree : Full d h ↪g g.G
  cover : ∀ x, ∃ i, Old a (tree x) i
  distinct : ∀ i j, ¬ a.leaf i → ¬ a.leaf j → a.value i a.block = a.value j a.block → i = j
  parent : EndPt d h × Fin d ≃ Fin m
  rows : ∀ z : EndPt d h, tree z.val ∈ p.X
  attach : ∀ i, ¬ a.leaf i → ∀ z, ∀ b ∈ a.pool (parent z),
    g.G.Adj (a.value i a.block) (p.pos (b,a.position)) ↔ a.value i a.block = tree z.1.val
  number : EndPt d (h+1) × Fin d ↪ Fin n
  newRow : ∀ z, a.leaf (number z)
  group : ∀ z, a.owner (number z) = parent ((childEquiv d h).symm z.1)

variable (H : Layout a d h)

theorem attachOld (x : Addr d h) (i : a.Slot) (hi : Old a (H.tree x) i)
    (z : EndPt d h × Fin d) :
    (graph a).Adj i (.inr (.inr (H.parent z))) ↔ x = z.1.val := by
  rw [← H.tree.injective.eq_iff]
  generalize he : H.tree x = y at hi ⊢
  cases hi with
  | row j hj =>
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (a.room (H.parent z)))
    constructor
    · rintro (⟨bad,_⟩|⟨_,all⟩)
      · exact (hj bad).elim
      · exact (H.attach j hj z b hb).mp (all b hb)
    · intro e
      exact Or.inr ⟨hj,fun b' hb' => (H.attach j hj z b' hb').mpr e⟩
  | block b =>
    apply iff_of_false id
    intro e
    exact p.outside _ (e.symm ▸ H.rows z.1)

theorem template (H : Layout a d h) : Nonempty (a.Template d (h+2)) := by
  choose slot old using H.cover
  have inj : Function.Injective slot := by
    intro x y e
    apply H.tree.injective
    rw [← actual (old x),← actual (old y),e]
  let t : Full d h ↪g graph a := ⟨⟨slot,inj⟩,fun {x y} =>
    (oldEdge (old x) (old y)).trans H.tree.map_rel_iff⟩
  let pr := fun z => (Sum.inr (Sum.inr (H.parent z)) : a.Slot)
  have diff (x z) : t x ≠ pr z := by
    change slot x ≠ _
    generalize eq : slot x = i
    have hi := eq ▸ old x
    generalize H.tree x = y at hi
    cases hi <;> simp [pr]
  obtain ⟨s,prev,next⟩ := graft t pr
    (fun _ _ e => H.parent.injective (Sum.inr.inj (Sum.inr.inj e))) diff
    (fun x z => attachOld H x _ (old x) z) (fun _ _ => id)
  let row := fun z => (Sum.inl (H.number z) : a.Slot)
  have dif (x z) : s x ≠ row z := by
    rcases Layer.split x with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [prev]
      exact (disjoint (old y) (H.newRow z)).1
    · rw [next]
      simp [pr,row]
  have attach (x z) : (graph a).Adj (s x) (row z) ↔ x = z.1.val := by
    rcases Layer.split x with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [prev]
      apply iff_of_false (disjoint (old y) (H.newRow z)).2
      intro he
      have len := congrArg (fun v : Addr d (h+1) => v.val.length) he
      change y.val.length = z.1.val.val.length at len
      rw [z.1.property] at len
      have := y.property
      omega
    · rw [next]
      change (a.leaf (H.number z) ∧ a.owner (H.number z) = H.parent y ∨
        (¬ a.leaf (H.number z) ∧ _)) ↔ _
      simp only [H.newRow,true_and,not_true_eq_false,false_and,or_false,H.group,
        H.parent.injective.eq_iff]
      rw [Equiv.symm_apply_eq]
      exact ⟨fun e => (congrArg Subtype.val e).symm,
        fun e => Subtype.ext e.symm⟩
  obtain ⟨g',_,leaves⟩ := graft s row (fun _ _ he => H.number.injective (Sum.inl.inj he))
    dif attach (fun z _ adj => adj.1 (H.newRow z))
  refine ⟨⟨g'.toEmbedding,fun _ _ => g'.map_rel_iff,?_,H.distinct,?_⟩⟩
  · intro x hx
    obtain ⟨z,hz⟩ := exact_depth (⟨x,hx⟩ : EndPt d (h+2))
    change x = child z at hz
    subst x
    exact ⟨H.number z,H.newRow z,leaves z⟩
  · intro i hi b
    obtain ⟨z,rfl⟩ := H.parent.surjective b
    exact fun x hx h y hy => (H.attach i hi z y hy).mpr ((H.attach i hi z x hx).mp h)

end Shape
namespace Shape
/-- Consecutive groups of d rounds belong to consecutive parents. -/
def slot (x : Fin a) (i : Fin d) : Fin (a*d) :=
  ⟨i.val + d*x.val,by
    have b := Nat.mul_le_mul_left d (show x.val + 1 ≤ a from x.isLt)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d a] at b
    omega⟩

theorem owner (x : Fin a) (i : Fin d) : (slot x i).divNat = x := by
  apply Fin.ext
  change (i.val + d*x.val)/d = x.val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,Nat.zero_add]

theorem unique {x y : Fin a} {i j : Fin d} (eq : slot x i = slot y j) :
    x = y ∧ i = j := by
  refine ⟨by rw [← owner x i,eq,owner],?_⟩
  have e := congrArg (fun j : Fin (a*d) => j.val % d) eq
  simpa only [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt,Fin.ext_iff] using e

def numbers (parent : EndPt d h × Fin d ≃ Fin a) (t : ℕ) :
    EndPt d (h+1) × Fin d ↪ Fin (a*d+t) where
  toFun z := Fin.castAdd t (slot (parent ((childEquiv d h).symm z.1)) z.2)
  inj' := by
    intro z w he
    obtain ⟨eq,l⟩ := unique (Fin.castAdd_inj.mp he)
    exact Prod.ext ((childEquiv d h).symm.injective (parent.injective eq)) l

end Shape

def room (d h u v : ℕ) : ℕ :=
  Nat.card (Addr d h)*v + d^(h+1)*v +
    (d^(h+2) + Nat.card (Addr d h))*(d^(h+2) + Nat.card (Addr d h))*u

/-- Assemble all rows and both grafts for an arbitrary homogeneous
choice. The requested matching size is independent of the top tree. -/
theorem buildHigh (hd : 2 ≤ d)
    (B : Book p L (h+2) (d^(h+2) + Nat.card (Addr d h)) K c u v m W U)
    (W' : Set p.B) (sw : W' ⊆ W) (Y : Set g.V) (sy : Y ⊆ U)
    (z : Fin r × Bool) (D : Finset (Fin m)) (size : d^(h+2) ≤ D.card)
    (flat : Homogeneous p B.label W' z D)
    (T : TopPools p Y W' z.1 B.J d h (room d h u v)) :
    ∃ j l, ∃ a : RoundData p j l K, a.position = z.1 ∧ a.top = T.top ∧
      a.Kinds ∧ Nonempty (a.Template d (h+2)) ∧
      ∀ i i', a.leaf i → ∀ b ∈ a.pool (a.owner i), ∀ b' ∈ a.pool (a.owner i'),
        ¬ g.G.Adj (a.value i b) (a.value i' b') := by
  classical
  let a := d^(h+1)
  let q := a*d
  let R := {x : Addr d h // T.tree x ∈ Y}
  let t := Nat.card R
  have total : q = d^(h+2) := (pow_succ _ _).symm
  have oldCount : t ≤ Nat.card (Addr d h) :=
    Nat.card_le_card_of_injective (fun x : R => x.val) Subtype.val_injective
  have sum : q+t ≤ d^(h+2)+Nat.card (Addr d h) := by omega
  let := Fintype.ofFinite R
  let := Fintype.ofFinite (EndPt d h × Fin d)
  let row : R ≃ Fin t := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let parent : EndPt d h × Fin d ≃ Fin a := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Nat.card_prod,Shape.size,Nat.card_fin,← pow_succ])
  obtain ⟨round,inc,mem⟩ := selectRounds D (total.le.trans size)
  have choosePool (i : Fin a) := T.choices (parent.symm i).1.val (parent.symm i).1.property
  choose pool large sep hit using choosePool
  let base : Fin a := ⟨0,pow_pos (by omega) _⟩
  obtain ⟨x,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (large base))
  let s : Plan B q t a := {
    block := x
    label := z
    round := round
    inc := inc
    owner := Fin.divNat
    mono := fun _ _ le => Nat.div_le_div_right (Fin.val_le_of_le le)
    default := base
    old := fun i => T.tree (row.symm i).val
    oldMem := fun i => sy (row.symm i).property
    top := T.top
    inside := T.inside.trans sw
    pool := pool
    active := fun i b hb => sw (hit i b hb).1
    spread := sep
    same := fun i b hb j => flat b (hit i b hb).1 _ (mem j)
    count := sum
    room := fun i => lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right v T.small) le_rfl)
        (Nat.mul_le_mul_right u (Nat.mul_le_mul sum sum))) (large i) }
  refine ⟨q+t,a,s.data,rfl,rfl,s.kinds,?_,s.deletion (by omega)⟩
  apply Shape.template
  refine {
    tree := T.tree
    cover := ?_
    distinct := ?_
    parent := parent
    rows := fun y => B.sub (sy (T.leaves y.val y.property))
    attach := ?_
    number := Shape.numbers parent t
    newRow := fun y => (Shape.slot _ y.2).isLt
    group := ?_ }
  · intro y
    rcases T.layout y with hy|⟨b,hb,eq⟩
    · let i := row ⟨y,hy⟩
      have ni : ¬ s.data.leaf (Fin.natAdd q i) := Plan.right i
      have old := Shape.Old.row (a := s.data) _ ni
      rw [s.oldVal] at old
      have eq : s.old i = T.tree y := by
        change T.tree (row.symm (row (⟨y,hy⟩ : R))).val = _
        rw [row.symm_apply_apply]
      rw [eq] at old
      exact ⟨_,old⟩
    · rw [eq]
      exact ⟨_,Shape.Old.block (a := s.data) ⟨b,hb⟩⟩
  · intro i j hi hj eq
    obtain ⟨i,rfl⟩ := Plan.previous i hi
    obtain ⟨j,rfl⟩ := Plan.previous j hj
    rw [s.oldVal,s.oldVal] at eq
    exact congrArg (Fin.natAdd q) (row.symm.injective (Subtype.ext (T.tree.injective eq)))
  · intro i hi j b hb
    obtain ⟨i,rfl⟩ := Plan.previous i hi
    rw [s.oldVal]
    have hrow : s.old i ∈ Set.range T.tree ∩ Y :=
      ⟨⟨(row.symm i).val,rfl⟩,(row.symm i).property⟩
    have eq := (hit _ b hb).2.2 _ hrow
    rw [parent.symm_apply_apply] at eq
    exact eq
  · intro y
    change s.data.owner (Fin.castAdd t (Shape.slot (parent ((Shape.childEquiv d h).symm y.1)) y.2)) = _
    rw [s.newOwn]
    exact Shape.owner _ _

/-- Final selection of the common pool bound before the matching
threshold and the later size losses are supplied. -/
theorem high {s : FailedC F d (h+2) r σ K w} (hd : 2 ≤ d)
    (prod : Books s L t (d^(h+2)+Nat.card (Addr d h)) c u (r*2*d^(h+2))) :
    ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b) := by
  obtain ⟨v,more⟩ := prod
  let m := r*2*d^(h+2)
  refine ⟨room d h u v,fun n => ⟨v,fun b => ?_⟩⟩
  obtain ⟨i,W,U,stage,large,⟨B⟩⟩ := more (Fintype.card (ChoiceLabel r m)*(n+b))
  exact ⟨⟨i,m,le_rfl,W,U,B.sub,stage,B.A,B.J,B.label,B.uses,B.width,fun b _ => B.names b,
    B.traces,large,buildHigh hd B⟩⟩

/-- Other arguments in Sections 4–5 may require a larger row budget
than the assembly uses. Lowering the budget preserves both cases. -/
def Book.reduce {n' : ℕ} (B : Book p L h n K c u v m W U) (le : n' ≤ n) :
    Book p L h n' K c u v m W U :=
  { B with
    big := fun _ hx => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right c le) K)
      (B.big _ hx)
    mass := fun i b hb => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right c le) K)
      (B.mass i b hb)
    second := fun i b hb label j hj => B.second i b hb label j (hj.trans le) }

theorem Books.reduce {s : FailedC F d h r σ K w} {n' : ℕ}
    (books : Books s L t n c u m) (le : n' ≤ n) : Books s L t n' c u m := by
  obtain ⟨v,more⟩ := books
  refine ⟨v,fun b => ?_⟩
  obtain ⟨i,W,U,tw,gt,⟨B⟩⟩ := more b
  exact ⟨i,W,U,tw,gt,⟨B.reduce le⟩⟩

end
end GS.Designation

/-! ### Upstream module `GSProof/Result.lean` -/

/-! Theorem 1 of Gyarfas-Sumner-simplified.pdf, followed by two
equivalent formulations. All implications are discharged here. -/
namespace GS
open _root_.SimpleGraph Records Positions Overlap Designation

theorem afterInitial {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β) :
    AfterInitial F k := by
  constructor
  · intro d _ r _ σ K w s _ _ _ rich esc prod
    let m := (k+d).choose k
    let B := 1+σ+r*(m*m)
    have term := lowTerm (s := s) (fun i => a.clique _ (s.member i)) m B le_rfl
    have endChain := stops term (0+B*B)
    have large : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
        TwoLists (s.p i) W U (lost (s.p i) Finset.univ) 0 ∧
        j < (s.p i).κ W U ∧ ∀ Z : Set (s.g i).V, Z ⊆ U → True := by
      intro j
      obtain ⟨i,W,U,sub,ls,big⟩ := rich j
      exact ⟨i,W,U,sub,ls,big,fun _ _ => trivial⟩
    obtain ⟨c,ready⟩ := claim16 (H := fun _ _ => True) large endChain
    exact Designation.star (designate esc (prod m le_rfl _ (Nat.le_add_right _ _)) ready _)
  · intro h d hd r _ σ K w s _ _ _ _ cov L t good initial
    let a := d^(h+2)+Nat.card (Addr d h)
    let n := max a (max (places d (h+1)) (Nat.card (Addr d (h+2))))
    obtain ⟨e,B,E,large,prod⟩ := initial n (le_max_of_le_right (le_max_left _ _))
    let H := fun i U => Clean (s.p i) (h+2) n K U e
    have rich : ∀ j, ∃ i W U, U ⊆ (s.p i).X ∧
        TwoLists (s.p i) W U (lost (s.p i) L) t ∧
        j < (s.p i).κ W U ∧ ∀ Z ⊆ U, H i Z := by
      intro j
      obtain ⟨i,W,U,sub,ls,big,clean⟩ := large j
      exact ⟨i,W,U,sub,ls,big,fun Z sz Y sy => clean Y (sy.trans sz)⟩
    have term := highTerm (s := s) hd cov n B (le_max_of_le_right (le_max_right _ _))
    obtain ⟨c,ready⟩ := claim16 (H := H) rich (stops term (E+B*B))
    have book := designate good.escape (prod _ (Nat.le_add_right _ _)) ready (r*2*d^(h+2))
    exact Designation.high hd (book.reduce (le_max_left _ _))

theorem coverSteps {W : Type} [Finite W] {T : SimpleGraph W} {k F β}
    (ht : T.IsTree) (a : Normal T k F β) : Steps F :=
  stepsFromRounds a (roundsOfInitial a (lemma6 ht k) (theorem9 ht)
    (markedSequence ht a) (claim14 a) (afterInitial a)) (fun _ => vertexSuccessor ht a)

theorem fullResult : Paper ∧ Registry ∧ Forcing :=
  fromOrdinary18 (fun _ ht k _ => ordinary18 ht k) (fun _ ht => GS.listBound ht)
    (fun _ ht _ _ _ _ a => coverSteps ht a)

end GS

/-! ### Upstream module `GSProof.lean` -/

/-! ### Upstream module `Solution.lean` -/

section

open _root_.SimpleGraph

/-- The Gyárfás–Sumner conjecture for finite simple graphs. -/
theorem GS.gyarfas_sumner {W : Type} [Finite W] (T : SimpleGraph W) (ht : T.IsTree)
    (k : ℕ) (hk : 0 < k) :
    ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.cliqueNum ≤ k → ¬ Nonempty (T ↪g G) → G.Colorable c :=
  GS.fullResult.1 T ht k hk

end
/-! ### Upstream module `Erdos738Bridge.lean` -/

section

open _root_.SimpleGraph

/-- de Bruijn–Erdős compactness theorem (1951):
if every finite induced subgraph of `G` is `c`-colorable, then `G` is `c`-colorable. -/
theorem deBruijnErdos {V : Type} (G : SimpleGraph V) (c : ℕ)
    (hfin : ∀ S : Finset V, (G.induce (S : Set V)).Colorable c) :
    G.Colorable c := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have : IsEmpty V := ⟨fun v => by
      obtain ⟨col⟩ := hfin {v}
      exact Fin.elim0 (col ⟨v, Finset.mem_singleton_self v⟩)⟩
    exact Colorable.of_isEmpty 0
  · let : TopologicalSpace (Fin c) := ⊥
    have : DiscreteTopology (Fin c) := ⟨rfl⟩
    let E := {e : V × V // G.Adj e.1 e.2}
    let F : E → Set (V → Fin c) := fun e => {f | f e.1.1 ≠ f e.1.2}
    have hclosed : ∀ e : E, IsClosed (F e) := fun e => by
      change IsClosed ((fun f : V → Fin c => (f e.1.1, f e.1.2)) ⁻¹' {p | p.1 ≠ p.2})
      exact (isClosed_discrete _).preimage ((continuous_apply e.1.1).prodMk (continuous_apply e.1.2))
    have hcomp : IsCompact (Set.univ : Set (V → Fin c)) := isCompact_univ
    by_contra hnc
    have hdisj : Disjoint (Set.univ : Set (V → Fin c)) (⋂ e : E, F e) := by
      rw [Set.univ_disjoint]
      refine Set.eq_empty_iff_forall_notMem.mpr fun f hf => hnc ?_
      refine ⟨⟨f, fun {u v} huv => ?_⟩⟩
      exact Set.mem_iInter.mp hf ⟨(u, v), huv⟩
    obtain ⟨U, hU⟩ := (isCompact_iff_finite_subfamily_closed.mp hcomp) F hclosed hdisj
    let S : Finset V := U.image (fun e => e.1.1) ∪ U.image (fun e => e.1.2)
    obtain ⟨col⟩ := hfin S
    let f : V → Fin c := fun v =>
      if hv : v ∈ S then col ⟨v, hv⟩ else ⟨0, hc⟩
    have hf : f ∈ ⋂ e ∈ U, F e := by
      refine Set.mem_iInter₂.mpr fun e he => ?_
      have h1 : e.1.1 ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
      have h2 : e.1.2 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
      change (if hv : e.1.1 ∈ S then col ⟨e.1.1, hv⟩ else ⟨0, hc⟩) ≠
             (if hv : e.1.2 ∈ S then col ⟨e.1.2, hv⟩ else ⟨0, hc⟩)
      simp only [h1, h2, dite_true]
      exact col.valid e.2
    exact Set.disjoint_left.mp hU (Set.mem_univ f) hf

/-- Erdős Problem #738 (JSP-000606), matching `FormalConjectures/ErdosProblems/738.lean`. -/
theorem erdos_738 : ∀ {V : Type} (G : SimpleGraph V), G.chromaticNumber = ⊤ → G.CliqueFree 3 →
    ∀ {W : Type} [Fintype W] (T : SimpleGraph W), T.IsTree → T.IsIndContained G := by
  intro V G hχ htf W _ T ht
  by_contra hno
  obtain ⟨c, hc⟩ := GS.gyarfas_sumner T ht 2 (by omega)
  have hG : G.Colorable c := deBruijnErdos G c fun S => by
    let H := G.induce (S : Set V)
    have hclq : H.cliqueNum ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨t, ht_clq⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := H)
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (by rw [ht_clq.2]; omega : 3 ≤ t.card)
      have hs : G.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        refine ⟨?_, by simp [hs_card]⟩
        intro a ha b hb hab
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact ht_clq.1 (hs_sub ha') (hs_sub hb') (fun h => hab (congrArg Subtype.val h))
      exact htf _ hs
    have hnoH : ¬ Nonempty (T ↪g H) := by
      rintro ⟨φ⟩
      let ι : H ↪g G := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
      exact hno ⟨ι.comp φ⟩
    exact hc H hclq hnoH
  have hle : G.chromaticNumber ≤ c := hG.chromaticNumber_le
  rw [hχ] at hle
  simp at hle

end

#print axioms erdos_738
-- 'Erdos738.erdos_738' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos738
