import Mathlib

namespace Erdos163

/-
# Erdős Problem 163

For any $d\geq 1$ if $H$ is a graph such that every subgraph contains a vertex of degree at most $d$
then $R(H)\ll_d n$.

This is the Burr–Erdős conjecture, proved by Lee: `erdos_163` shows that for every $d \geq 1$ there
is a constant $C$ such that every $d$-degenerate graph $H$ on $n$ vertices has $R(H) \leq Cn$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos163.lean`), with Codex and GPT-5.6
Sol as formal authors; the 41 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_163` does not depend on have been removed.
-/
universe u v w

/-! ### Upstream module `Util/Ramsey.lean` -/

/-!
# Finite Ramsey theory utilities

This file contains the finite two-color Ramsey definitions and elementary bounds shared by
multiple developments.
-/

noncomputable section

open _root_.SimpleGraph in
theorem _root_.SimpleGraph.IndepSetFree.comap {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (f : H ↪g G) : G.IndepSetFree n → H.IndepSetFree n := by
  intro h
  rw [← cliqueFree_compl] at h ⊢
  exact CliqueFree.comap
    (((Embedding.complEquiv (G := H) (H := G)).toFun f).isContained) h

namespace Ramsey

/--
The Ramsey property on `n` vertices: every finite simple graph on `n` vertices contains
either a `k`-clique or an independent set of size `l`.
-/
def RamseyProperty (k l n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ G.IndepSetFree l)

lemma ramseyProperty_of_card {k l n : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = n) (hprop : RamseyProperty k l n) :
    ∀ G : SimpleGraph α, ¬ (G.CliqueFree k ∧ G.IndepSetFree l) := by
  intro G hbad
  let H : SimpleGraph (Fin n) := G.overFin hcard
  let e : G ≃g H := SimpleGraph.overFinIso (G := G) hcard
  have hcf : H.CliqueFree k := hbad.1.comap e.symm.toEmbedding.isContained
  have hcfCompl : Hᶜ.CliqueFree l := by
    have hGCompl : Gᶜ.CliqueFree l := by
      simpa [SimpleGraph.cliqueFree_compl] using hbad.2
    exact hGCompl.comap
      (((SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun e.symm.toEmbedding).isContained)
  have hif : H.IndepSetFree l := by
    simpa [SimpleGraph.cliqueFree_compl] using hcfCompl
  exact hprop H ⟨hcf, hif⟩

lemma ramseyProperty_mono {k l n m : ℕ} (hnm : n ≤ m) :
    RamseyProperty k l n → RamseyProperty k l m := by
  intro h G hbad
  let f : Fin n ↪ Fin m := Fin.castLEEmb hnm
  have hcf : (G.comap f).CliqueFree k :=
    hbad.1.comap (SimpleGraph.Embedding.comap f G).isContained
  have hif : (G.comap f).IndepSetFree l :=
    SimpleGraph.IndepSetFree.comap (SimpleGraph.Embedding.comap f G) hbad.2
  exact h (G.comap f) ⟨hcf, hif⟩

/-- Finite Ramsey's theorem, packaged as the existence of a size satisfying `RamseyProperty`. -/
theorem ramseyProperty_exists (k l : ℕ) : ∃ n, RamseyProperty k l n := by
  revert l
  induction k with
  | zero =>
      intro l
      refine ⟨0, ?_⟩
      intro G hbad
      simpa using hbad.1
  | succ k ih =>
      intro l
      induction l with
      | zero =>
          refine ⟨0, ?_⟩
          intro G hbad
          exact hbad.2 ∅ (by simp [SimpleGraph.isNIndepSet_iff])
      | succ l ihl =>
          rcases ih (l + 1) with ⟨m, hm⟩
          rcases ihl with ⟨n, hn⟩
          refine ⟨m + n + 1, ?_⟩
          intro G hbad
          classical
          let v : Fin (m + n + 1) := 0
          by_cases hdeg : m ≤ G.degree v
          · let H : SimpleGraph (G.neighborSet v) := G.induce (G.neighborSet v)
            have hprop : RamseyProperty k (l + 1) (G.degree v) := ramseyProperty_mono hdeg hm
            have hcf : H.CliqueFree k := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce (G.neighborSet v)).coe).IsNClique k t := by
                rw [← SimpleGraph.induce_eq_coe_induce_top]
                exact ht
              have ht' : G.IsNClique k t' := by
                simpa [H, t'] using
                  (SimpleGraph.IsNClique.of_induce
                    (S := (⊤ : SimpleGraph.Subgraph G)) (F := G.neighborSet v) (cc := htInd))
              have hvt : ∀ b ∈ t', G.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              exact hbad.1 _ (ht'.insert hvt)
            have hif : H.IndepSetFree (l + 1) := by
              exact SimpleGraph.IndepSetFree.comap
                (SimpleGraph.Embedding.induce (G := G) (s := G.neighborSet v)) hbad.2
            exact ramseyProperty_of_card (G.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩
          · let H : SimpleGraph (Gᶜ.neighborSet v) := G.induce (Gᶜ.neighborSet v)
            have hcompdeg : n ≤ Gᶜ.degree v := by
              rw [G.degree_compl (v := v), Fintype.card_fin]
              omega
            have hprop : RamseyProperty (k + 1) l (Gᶜ.degree v) :=
              ramseyProperty_mono hcompdeg hn
            have hcf : H.CliqueFree (k + 1) := by
              exact hbad.1.comap
                (SimpleGraph.Embedding.induce (G := G) (s := Gᶜ.neighborSet v)).isContained
            have hif : H.IndepSetFree l := by
              intro t ht
              let t' : Finset (Fin (m + n + 1)) :=
                Finset.map ⟨Subtype.val, Subtype.val_injective⟩ t
              have htInd :
                  (((⊤ : SimpleGraph.Subgraph G).induce
                    (Gᶜ.neighborSet v)).coe).IsNIndepSet l t := by
                rw [← SimpleGraph.induce_eq_coe_induce_top]
                exact ht
              have ht' : G.IsNIndepSet l t' := by
                simpa [H, t'] using
                  (SimpleGraph.isNIndepSet_induce
                    (G := G) (F := Gᶜ.neighborSet v) (s := t) (n := l)).1 htInd
              have ht'compl : Gᶜ.IsNClique l t' := by
                simpa using ht'
              have hvt : ∀ b ∈ t', Gᶜ.Adj v b := by
                intro b hb
                rcases Finset.mem_map.mp hb with ⟨x, hx, rfl⟩
                exact x.property
              have ht'' : G.IsNIndepSet (l + 1) (insert v t') := by
                simpa using ht'compl.insert hvt
              exact hbad.2 _ ht''
            exact ramseyProperty_of_card (Gᶜ.card_neighborSet_eq_degree v) hprop H ⟨hcf, hif⟩

/-- The off-diagonal Ramsey number `R(k, l)`. -/
def ramseyNumber (k l : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (ramseyProperty_exists k l)

lemma ramseyNumber_spec (k l : ℕ) : RamseyProperty k l (ramseyNumber k l) :=
  by
    classical
    exact Nat.find_spec (ramseyProperty_exists k l)

lemma ramseyProperty_mono_vertices {k l n m : ℕ} (hnm : n ≤ m) :
    RamseyProperty k l n → RamseyProperty k l m := by
  intro h G hbad
  let f : Fin n ↪ Fin m := Fin.castLEEmb hnm
  have hcf : (G.comap f).CliqueFree k :=
    hbad.1.comap (SimpleGraph.Embedding.comap f G).isContained
  have hif : (G.comap f).IndepSetFree l :=
    SimpleGraph.IndepSetFree.comap (SimpleGraph.Embedding.comap f G) hbad.2
  exact h (G.comap f) ⟨hcf, hif⟩

end Ramsey

end
/-! ### Upstream module `ErdosProblems/Erdos163/Basic.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 163: elementary graph interface

This file fixes the two notions which are easiest to state incorrectly:
degeneracy is tested on every nonempty induced vertex set, and a graph copy
is an ordinary subgraph copy, not an induced copy.
-/

open _root_.Finset

/-- Every nonempty induced vertex set contains a vertex of degree at most `d`. -/
def IsDegenerateAtMost {α : Type u} [Fintype α]
    (H : SimpleGraph α) (d : ℕ) : Prop := by
  classical
  exact ∀ S : Finset α, S.Nonempty →
    ∃ x ∈ S, (S.filter fun y => H.Adj x y).card ≤ d

/-- An ordinary graph copy: injective on vertices and preserving every edge.
Nonedges need not be preserved. -/
structure CopyEmbedding {α : Type u} {β : Type v}
    (H : SimpleGraph α) (G : SimpleGraph β) where
  toFun : α → β
  injective' : Function.Injective toFun
  map_adj' : ∀ ⦃x y : α⦄, H.Adj x y → G.Adj (toFun x) (toFun y)

namespace CopyEmbedding

instance {α : Type u} {β : Type v} {H : SimpleGraph α} {G : SimpleGraph β} :
    CoeFun (CopyEmbedding H G) fun _ => α → β := ⟨toFun⟩

end CopyEmbedding

/-- The host contains an ordinary copy of the target. -/
def HasCopy {α : Type u} {β : Type v}
    (H : SimpleGraph α) (G : SimpleGraph β) : Prop :=
  Nonempty (CopyEmbedding H G)

/-- Every red/blue coloring of `K_N` contains a monochromatic copy of `H`. -/
def RamseyFor {α : Type u} (H : SimpleGraph α) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasCopy H G ∨ HasCopy H Gᶜ

/-- A monochromatic clique of the target order contains every target graph. -/
theorem hasCopy_of_isNClique {n N : ℕ} (H : SimpleGraph (Fin n))
    (G : SimpleGraph (Fin N)) {S : Finset (Fin N)} (hS : G.IsNClique n S) :
    HasCopy H G := by
  classical
  let e : Fin n ≃ S :=
    (Fintype.equivFinOfCardEq (by simpa using hS.card_eq)).symm
  refine ⟨{
    toFun := fun i => (e i : Fin N)
    injective' := fun i j hij => e.injective (Subtype.ext hij)
    map_adj' := ?_
  }⟩
  intro i j hij
  exact hS.1 (e i).property (e j).property fun hval =>
    H.ne_of_adj hij (e.injective (Subtype.ext hval))

theorem ramseyFor_of_ramseyProperty {n N : ℕ} (H : SimpleGraph (Fin n))
    (hR : Ramsey.RamseyProperty n n N) : RamseyFor H N := by
  intro G
  classical
  by_cases hclique : G.CliqueFree n
  · right
    have hindep : ¬G.IndepSetFree n := fun h => hR G ⟨hclique, h⟩
    have hcompl : ¬Gᶜ.CliqueFree n := by
      simpa [SimpleGraph.indepSetFree_compl] using hindep
    have : ∃ S : Finset (Fin N), Gᶜ.IsNClique n S := by
      simpa [SimpleGraph.CliqueFree] using hcompl
    obtain ⟨S, hS⟩ := this
    exact hasCopy_of_isNClique H Gᶜ hS
  · left
    have : ∃ S : Finset (Fin N), G.IsNClique n S := by
      simpa [SimpleGraph.CliqueFree] using hclique
    obtain ⟨S, hS⟩ := this
    exact hasCopy_of_isNClique H G hS

/-! ## Elementary consequences of degeneracy -/

/-- A `d`-degenerate finite graph is colorable with `d+1` colors. -/
theorem colorable_succ_of_degenerate {α : Type u} [Finite α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ)
    (hdeg : ∀ S : Finset α, S.Nonempty →
      ∃ x ∈ S, (S.filter fun y => H.Adj x y).card ≤ d) :
    H.Colorable (d + 1) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨c, hc⟩ : ∃ c : α → Fin (d + 1),
      ∀ x y : α, H.Adj x y → c x ≠ c y := by
    suffices hcolor : ∀ S : Finset α,
        ∃ c : α → Fin (d + 1),
          ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y by
      simpa only [mem_univ, forall_const] using hcolor univ
    intro S
    exact Finset.strongInduction
      (p := fun S => ∃ c : α → Fin (d + 1),
        ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y)
      (fun S ih => by
        by_cases hS : S.Nonempty
        · obtain ⟨x, hxS, hx⟩ := hdeg S hS
          obtain ⟨c, hc⟩ := ih (S.erase x) (Finset.erase_ssubset hxS)
          have hcard :
              (Finset.image c (S.filter fun y => H.Adj x y)).card < d + 1 :=
            lt_of_le_of_lt Finset.card_image_le (Nat.lt_succ_of_le hx)
          obtain ⟨cx, hcx⟩ :
              ∃ cx : Fin (d + 1),
                cx ∉ Finset.image c (S.filter fun y => H.Adj x y) := by
            by_contra h
            push Not at h
            have hall : Finset.image c (S.filter fun y => H.Adj x y) = univ :=
              eq_univ_of_forall h
            simp [hall] at hcard
          refine ⟨fun y => if y = x then cx else c y, ?_⟩
          intro u hu v hv huv
          by_cases hu' : u = x <;> by_cases hv' : v = x
          · subst u; subst v
            exact (H.irrefl huv).elim
          · subst u
            simp only [if_pos, hv', if_false]
            exact fun heq => hcx (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, huv⟩, heq.symm⟩)
          · subst v
            simp only [hu', if_false, if_pos]
            exact fun heq => hcx (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, huv.symm⟩, heq⟩)
          · simp only [hu', hv', if_false]
            exact hc u (mem_erase.mpr ⟨hu', hu⟩) v (mem_erase.mpr ⟨hv', hv⟩) huv
        · exact ⟨fun _ => 0, fun _ hx => (hS ⟨_, hx⟩).elim⟩) S
  exact ⟨c, fun {_ _} h => by simpa using hc _ _ h⟩

theorem colorable_succ {α : Type u} [Fintype α]
    (H : SimpleGraph α) (d : ℕ) (hdeg : IsDegenerateAtMost H d) :
    H.Colorable (d + 1) := by
  classical
  exact colorable_succ_of_degenerate H d hdeg

end

/-! ### Upstream module `ErdosProblems/Erdos163/Defect.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 163: common-neighborhood defect

This is the finite `ℝ≥0∞` version of Lee's defect.  The value at an empty
common neighborhood is genuinely infinite, so none of the later positivity
arguments can silently turn division by zero into zero.
-/

open _root_.Finset

namespace Defect

variable {α : Type u}

/-- Common neighbors in `T` of every entry of an indexed tuple. -/
def commonNeighbors (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α) : Finset α :=
  T.filter fun x => ∀ i, G.Adj (q i) x

@[simp] theorem mem_commonNeighbors (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α) (x : α) :
    x ∈ commonNeighbors G q T ↔ x ∈ T ∧ ∀ i, G.Adj (q i) x := by
  simp [commonNeighbors]

theorem commonNeighbors_subset_target (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α) :
    commonNeighbors G q T ⊆ T :=
  filter_subset _ _

theorem commonNeighbors_mono_target (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] (q : ι → α) {T T' : Finset α} (hTT' : T ⊆ T') :
    commonNeighbors G q T ⊆ commonNeighbors G q T' := by
  intro x hx
  rw [mem_commonNeighbors] at hx ⊢
  exact ⟨hTT' hx.1, hx.2⟩

/-- Adding tuple coordinates can only shrink the common neighborhood. -/
theorem commonNeighbors_anti_coordinates (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → α) (q' : κ → α) (e : ι → κ) (he : q = q' ∘ e) (T : Finset α) :
    commonNeighbors G q' T ⊆ commonNeighbors G q T := by
  intro x hx
  rw [mem_commonNeighbors] at hx ⊢
  refine ⟨hx.1, fun i => ?_⟩
  simpa [he] using hx.2 (e i)

end Defect
end

/-! ### Upstream module `ErdosProblems/Erdos163/FiniteDefect.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 163: finite real-valued defect

All host graphs in the proof are finite.  For real-valued finite expectations
we replace the infinite empty-neighborhood value by the sentinel
`θ * (|V| + 1)`.  It is larger than every finite reciprocal defect that can
occur.  The later small-moment hypotheses therefore exclude empty common
neighborhoods exactly as the extended-real definition does.
-/

open scoped BigOperators
open _root_.Finset

namespace FiniteDefect

variable {α : Type u} [Fintype α]

def commonNeighbors (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α) : Finset α :=
  Defect.commonNeighbors G q T

/-- Real-valued finite defect with a sentinel at denominator zero. -/
noncomputable def defect (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ : ℕ) {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α) : ℝ :=
  let m := (commonNeighbors G q T).card
  if θ ≤ m then 0 else if m = 0 then θ * (Fintype.card α + 1) else θ / m

theorem defect_nonneg (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ : ℕ) {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α) :
    0 ≤ defect G θ q T := by
  unfold defect
  dsimp
  split_ifs
  · exact le_rfl
  · positivity
  · positivity

theorem defect_eq_zero_of_threshold_le (G : SimpleGraph α) [DecidableRel G.Adj]
    {θ : ℕ} {ι : Type*} [Fintype ι] {q : ι → α} {T : Finset α}
    (h : θ ≤ (commonNeighbors G q T).card) : defect G θ q T = 0 := by
  simp [defect, h]

theorem defect_eq_sentinel_of_empty (G : SimpleGraph α) [DecidableRel G.Adj]
    {θ : ℕ} (hθ : 0 < θ) {ι : Type*} [Fintype ι]
    {q : ι → α} {T : Finset α} (h : commonNeighbors G q T = ∅) :
    defect G θ q T = θ * (Fintype.card α + 1) := by
  simp [defect, h, Nat.not_le_of_lt hθ]

theorem defect_eq_div_of_pos_card_lt (G : SimpleGraph α) [DecidableRel G.Adj]
    {θ : ℕ} {ι : Type*} [Fintype ι] {q : ι → α} {T : Finset α}
    (hpos : 0 < (commonNeighbors G q T).card)
    (hlt : (commonNeighbors G q T).card < θ) :
    defect G θ q T = (θ : ℝ) / (commonNeighbors G q T).card := by
  simp [defect, Nat.not_le_of_lt hlt, Nat.ne_of_gt hpos]

theorem one_le_defect_of_ne_zero (G : SimpleGraph α) [DecidableRel G.Adj]
    {θ : ℕ} {ι : Type*} [Fintype ι] {q : ι → α} {T : Finset α}
    (h : defect G θ q T ≠ 0) : 1 ≤ defect G θ q T := by
  have hlt : (commonNeighbors G q T).card < θ := by
    by_contra hnot
    exact h (defect_eq_zero_of_threshold_le G (Nat.le_of_not_gt hnot))
  by_cases hzero : (commonNeighbors G q T).card = 0
  · have hθ : 0 < θ := hzero ▸ hlt
    rw [defect_eq_sentinel_of_empty G hθ (card_eq_zero.mp hzero)]
    have hθR : (1 : ℝ) ≤ θ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hθ)
    calc
      (1 : ℝ) ≤ θ := hθR
      _ ≤ θ * (Fintype.card α + 1) :=
        le_mul_of_one_le_right (by positivity) (by norm_num)
  · rw [defect_eq_div_of_pos_card_lt G (Nat.pos_of_ne_zero hzero) hlt]
    exact (one_le_div₀ (by positivity)).2 (by exact_mod_cast hlt.le)

/-- Adding tuple coordinates and restricting the target can only increase the
finite sentinel defect (at a fixed threshold). -/
theorem defect_mono_coordinates_target (G : SimpleGraph α) [DecidableRel G.Adj]
    {θ : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → α) (q' : κ → α) (e : ι → κ) (he : q = q' ∘ e)
    {T T' : Finset α} (hT : T' ⊆ T) :
    defect G θ q T ≤ defect G θ q' T' := by
  classical
  let m := (commonNeighbors G q T).card
  let m' := (commonNeighbors G q' T').card
  have hsub : commonNeighbors G q' T' ⊆ commonNeighbors G q T := by
    exact (Defect.commonNeighbors_anti_coordinates G q q' e he T').trans
      (Defect.commonNeighbors_mono_target G q hT)
  have hmm : m' ≤ m := Finset.card_le_card hsub
  by_cases hold : θ ≤ m
  · rw [defect_eq_zero_of_threshold_le G hold]
    exact defect_nonneg G θ q' T'
  have hmθ : m < θ := Nat.lt_of_not_ge hold
  by_cases hnewzero : m' = 0
  · have hθ : 0 < θ := lt_of_le_of_lt (Nat.zero_le m) hmθ
    have hnewempty : commonNeighbors G q' T' = ∅ :=
      Finset.card_eq_zero.mp hnewzero
    rw [defect_eq_sentinel_of_empty G hθ hnewempty]
    by_cases holdzero : m = 0
    · have holdempty : commonNeighbors G q T = ∅ := Finset.card_eq_zero.mp holdzero
      rw [defect_eq_sentinel_of_empty G hθ holdempty]
    · rw [defect_eq_div_of_pos_card_lt G (Nat.pos_of_ne_zero holdzero) hmθ]
      have hdiv : (θ : ℝ) / m ≤ θ := by
        exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr holdzero)
      exact hdiv.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  · have hm'pos : 0 < m' := Nat.pos_of_ne_zero hnewzero
    have hm'θ : m' < θ := hmm.trans_lt hmθ
    rw [defect_eq_div_of_pos_card_lt G (lt_of_lt_of_le hm'pos hmm) hmθ,
      defect_eq_div_of_pos_card_lt G hm'pos hm'θ]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hm'pos)
      (by exact_mod_cast hmm)

/-- Lee's convention makes the zeroth power of zero defect equal to zero. -/
noncomputable def defectPower (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ : ℕ) {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α)
    (s : ℕ) : ℝ :=
  if defect G θ q T = 0 then 0 else defect G θ q T ^ s

theorem defectPower_nonneg (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ : ℕ) {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α) (s : ℕ) :
    0 ≤ defectPower G θ q T s := by
  unfold defectPower
  split_ifs
  · exact le_rfl
  · exact pow_nonneg (defect_nonneg G θ q T) _

theorem defectPower_mono_coordinates_target (G : SimpleGraph α) [DecidableRel G.Adj]
    {θ s : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → α) (q' : κ → α) (e : ι → κ) (he : q = q' ∘ e)
    {T T' : Finset α} (hT : T' ⊆ T) :
    defectPower G θ q T s ≤ defectPower G θ q' T' s := by
  classical
  have hdef := defect_mono_coordinates_target G (θ := θ) q q' e he hT
  by_cases hz : defect G θ q T = 0
  · rw [defectPower, if_pos hz]
    exact defectPower_nonneg G θ q' T' s
  · have hz' : defect G θ q' T' ≠ 0 := by
      intro hnew
      apply hz
      have holdle : defect G θ q T ≤ 0 := by simpa [hnew] using hdef
      exact le_antisymm holdle (defect_nonneg G θ q T)
    simp only [defectPower, hz, hz', if_false]
    exact pow_le_pow_left₀ (defect_nonneg G θ q T) hdef s

theorem defectPower_mono_exponent (G : SimpleGraph α) [DecidableRel G.Adj]
    {θ : ℕ} {ι : Type*} [Fintype ι] {q : ι → α} {T : Finset α}
    {s t : ℕ} (hst : s ≤ t) :
    defectPower G θ q T s ≤ defectPower G θ q T t := by
  by_cases hzero : defect G θ q T = 0
  · simp [defectPower, hzero]
  · simp only [defectPower, hzero, if_false]
    exact pow_le_pow_right₀ (one_le_defect_of_ne_zero G hzero) hst

/-- The finite product of coordinate sets, represented as a finset of tuples. -/
def tuples {D : ℕ} (A : Fin D → Finset α) : Finset (Fin D → α) :=
  Fintype.piFinset A

omit [Fintype α] in
@[simp] theorem mem_tuples {D : ℕ} (A : Fin D → Finset α) (q : Fin D → α) :
    q ∈ tuples A ↔ ∀ i, q i ∈ A i := by
  simp [tuples]

omit [Fintype α] in
@[simp] theorem card_tuples {D : ℕ} (A : Fin D → Finset α) :
    (tuples A).card = ∏ i, (A i).card := by
  simp [tuples]

/-- Average defect over a product of coordinate sets. -/
noncomputable def moment (G : SimpleGraph α) [DecidableRel G.Adj]
    {D : ℕ} (θ : ℕ) (s : ℕ) (A : Fin D → Finset α) (T : Finset α) : ℝ :=
  𝔼 q ∈ tuples A, defectPower G θ q T s

theorem moment_nonneg (G : SimpleGraph α) [DecidableRel G.Adj]
    {D : ℕ} (θ : ℕ) (s : ℕ) (A : Fin D → Finset α) (T : Finset α) :
    0 ≤ moment G θ s A T := by
  unfold moment Finset.expect
  apply mul_nonneg
  · positivity
  · exact Finset.sum_nonneg fun q _ => defectPower_nonneg G θ q T s

theorem moment_mono_exponent (G : SimpleGraph α) [DecidableRel G.Adj]
    {D : ℕ} (θ : ℕ) (A : Fin D → Finset α) (T : Finset α)
    {s t : ℕ} (hst : s ≤ t) :
    moment G θ s A T ≤ moment G θ t A T := by
  unfold moment
  exact Finset.expect_le_expect fun q _ => defectPower_mono_exponent G hst

/-- Uniform sample tuples from a fixed vertex set. -/
def samples (t : ℕ) (A : Finset α) : Finset (Fin t → α) :=
  Fintype.piFinset fun _ => A

omit [Fintype α] in
@[simp] theorem mem_samples (t : ℕ) (A : Finset α) (x : Fin t → α) :
    x ∈ samples t A ↔ ∀ i, x i ∈ A := by
  simp [samples]

/-! ## Products indexed by an arbitrary finite type -/

def familyTuples {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset α) : Finset (ι → α) :=
  Fintype.piFinset A

omit [Fintype α] in
@[simp] theorem mem_familyTuples {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset α) (q : ι → α) :
    q ∈ familyTuples A ↔ ∀ i, q i ∈ A i := by
  simp [familyTuples]

omit [Fintype α] in
@[simp] theorem card_familyTuples {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset α) :
    (familyTuples A).card = ∏ i, (A i).card := by
  simp [familyTuples]

noncomputable def familyMoment (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (θ s : ℕ)
    (A : ι → Finset α) (T : Finset α) : ℝ :=
  𝔼 q ∈ familyTuples A, defectPower G θ q T s

theorem familyMoment_nonneg (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (θ s : ℕ)
    (A : ι → Finset α) (T : Finset α) :
    0 ≤ familyMoment G θ s A T := by
  unfold familyMoment Finset.expect
  apply mul_nonneg
  · positivity
  · exact Finset.sum_nonneg fun q _ => defectPower_nonneg G θ q T s

theorem familyMoment_fin (G : SimpleGraph α) [DecidableRel G.Adj]
    {D : ℕ} (θ s : ℕ) (A : Fin D → Finset α) (T : Finset α) :
    familyMoment G θ s A T = moment G θ s A T := by
  rfl

end FiniteDefect
end

/-! ### Upstream module `ErdosProblems/Erdos163/DRC.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 163: finite dependent random choice

The probability space is represented by a literal finite average over tuples
sampled with replacement.  This keeps every use of the probabilistic method
as an equality or inequality between finite sums.
-/

open scoped BigOperators
open _root_.Finset

namespace DRC

variable {α : Type u} [Fintype α]

noncomputable def indicator (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

@[simp] theorem indicator_true {P : Prop} (h : P) : indicator P = 1 := by
  simp [indicator, h]

@[simp] theorem indicator_false {P : Prop} (h : ¬P) : indicator P = 0 := by
  simp [indicator, h]

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  unfold indicator
  split_ifs <;> norm_num

omit [Fintype α] in
theorem sum_indicator_eq_card_filter (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ s, indicator (p x) = ((s.filter p).card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_insert ha, ih, filter_insert]
      by_cases hp : p a
      · rw [indicator_true hp]
        simp [ha, hp]
        ring
      · rw [indicator_false hp]
        simp [hp]

omit [Fintype α] in
theorem card_commonNeighbors_eq_sum_indicator
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] (q : ι → α) (B : Finset α) :
    ((FiniteDefect.commonNeighbors G q B).card : ℝ) =
      ∑ y ∈ B, indicator (∀ i, G.Adj (q i) y) := by
  classical
  rw [sum_indicator_eq_card_filter]
  rfl

omit [Fintype α] in
theorem expect_all_adjacent
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (A : Finset α) (t : ℕ) (y : α) :
    𝔼 x ∈ FiniteDefect.samples t A,
        indicator (∀ i, G.Adj (x i) y) =
      (((A.filter fun z => G.Adj z y).card : ℝ) / A.card) ^ t := by
  classical
  have hsingle :
      𝔼 z ∈ A, indicator (G.Adj z y) =
        ((A.filter fun z => G.Adj z y).card : ℝ) / A.card := by
    rw [Finset.expect_eq_sum_div_card]
    rw [sum_indicator_eq_card_filter]
  calc
    𝔼 x ∈ FiniteDefect.samples t A,
        indicator (∀ i, G.Adj (x i) y) =
        𝔼 x ∈ FiniteDefect.samples t A,
          ∏ i, indicator (G.Adj (x i) y) := by
            apply Finset.expect_congr rfl
            intro x hx
            by_cases h : ∀ i, G.Adj (x i) y
            · rw [indicator_true h]
              exact (Finset.prod_eq_one fun i _ => indicator_true (h i)).symm
            · rw [indicator_false h]
              push Not at h
              obtain ⟨i, hi⟩ := h
              exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_false hi)).symm
    _ = (𝔼 z ∈ A, indicator (G.Adj z y)) ^ t := by
      symm
      simpa [FiniteDefect.samples] using
        (Finset.expect_pow A (fun z => indicator (G.Adj z y)) t)
    _ = (((A.filter fun z => G.Adj z y).card : ℝ) / A.card) ^ t := by
      rw [hsingle]

omit [Fintype α] in
theorem expect_all_predicate (A : Finset α) (t : ℕ) (p : α → Prop)
    [DecidablePred p] :
    𝔼 x ∈ FiniteDefect.samples t A, indicator (∀ i, p (x i)) =
      (((A.filter p).card : ℝ) / A.card) ^ t := by
  classical
  have hsingle :
      𝔼 z ∈ A, indicator (p z) = ((A.filter p).card : ℝ) / A.card := by
    rw [Finset.expect_eq_sum_div_card, sum_indicator_eq_card_filter]
  calc
    𝔼 x ∈ FiniteDefect.samples t A, indicator (∀ i, p (x i)) =
        𝔼 x ∈ FiniteDefect.samples t A, ∏ i, indicator (p (x i)) := by
          apply Finset.expect_congr rfl
          intro x hx
          by_cases h : ∀ i, p (x i)
          · rw [indicator_true h]
            exact (Finset.prod_eq_one fun i _ => indicator_true (h i)).symm
          · rw [indicator_false h]
            push Not at h
            obtain ⟨i, hi⟩ := h
            exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_false hi)).symm
    _ = (𝔼 z ∈ A, indicator (p z)) ^ t := by
      symm
      simpa [FiniteDefect.samples] using
        (Finset.expect_pow A (fun z => indicator (p z)) t)
    _ = (((A.filter p).card : ℝ) / A.card) ^ t := by rw [hsingle]

omit [Fintype α] in
/-- Mean size of the common neighborhood of a sample tuple. -/
theorem expect_card_commonNeighbors
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (A B : Finset α) (t : ℕ) :
    𝔼 x ∈ FiniteDefect.samples t A,
        ((FiniteDefect.commonNeighbors G x B).card : ℝ) =
      ∑ y ∈ B, (((A.filter fun z => G.Adj z y).card : ℝ) / A.card) ^ t := by
  classical
  simp_rw [card_commonNeighbors_eq_sum_indicator]
  rw [Finset.expect_sum_comm]
  congr 1
  funext y
  exact expect_all_adjacent G A t y

/-- Sum of degrees from `B` into `A`, counted with orientation from `B`. -/
def edgeMass (G : SimpleGraph α) [DecidableRel G.Adj]
    (A B : Finset α) : ℕ :=
  ∑ y ∈ B, (A.filter fun z => G.Adj z y).card

omit [Fintype α] in
theorem sum_degree_ratios
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (A B : Finset α) :
    ∑ y ∈ B, ((A.filter fun z => G.Adj z y).card : ℝ) / A.card =
      edgeMass G A B / A.card := by
  classical
  simp only [edgeMass, Nat.cast_sum]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]

/-- Jensen's inequality for a finite uniform average of nonnegative reals. -/
theorem pow_expect_le_expect_pow {ι : Type*} (S : Finset ι)
    (hS : S.Nonempty) (f : ι → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (t : ℕ) :
    (𝔼 x ∈ S, f x) ^ t ≤ 𝔼 x ∈ S, (f x) ^ t := by
  classical
  let w : ι → ℝ := fun _ => (S.card : ℝ)⁻¹
  have hw : ∀ x ∈ S, 0 ≤ w x := fun _ _ => by positivity
  have hw_sum : ∑ x ∈ S, w x = 1 := by
    simp [w, hS.card_ne_zero]
  have hJ := Real.pow_arith_mean_le_arith_mean_pow S w f hw hw_sum hf t
  simpa [Finset.expect, NNRat.smul_def, w, div_eq_inv_mul, ← Finset.mul_sum] using hJ

omit [Fintype α] in
theorem samples_nonempty (t : ℕ) {A : Finset α} (hA : A.Nonempty) :
    (FiniteDefect.samples t A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨fun _ => a, ?_⟩
  simp [FiniteDefect.samples, ha]

omit [Fintype α] in
/-- First Jensen estimate in dependent random choice. -/
theorem expect_card_commonNeighbors_lower
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdensity : ρ * A.card * B.card ≤ edgeMass G A B)
    (t : ℕ) :
    (ρ ^ t) * B.card ≤
      𝔼 x ∈ FiniteDefect.samples t A,
        ((FiniteDefect.commonNeighbors G x B).card : ℝ) := by
  classical
  let f : α → ℝ := fun y =>
    ((A.filter fun z => G.Adj z y).card : ℝ) / A.card
  have hf : ∀ y ∈ B, 0 ≤ f y := fun _ _ => by positivity
  have hmean : ρ ≤ 𝔼 y ∈ B, f y := by
    rw [Finset.expect_eq_sum_div_card, show (∑ y ∈ B, f y) =
      edgeMass G A B / A.card by exact sum_degree_ratios G A B]
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    rw [div_div]
    apply (le_div_iff₀ (mul_pos hApos hBpos)).2
    simpa [mul_assoc] using hdensity
  have hjensen := pow_expect_le_expect_pow B hB f hf t
  have hpow : ρ ^ t ≤ 𝔼 y ∈ B, (f y) ^ t := by
    exact (pow_le_pow_left₀ hρ hmean t).trans hjensen
  rw [expect_card_commonNeighbors G A B t]
  rw [Finset.expect_eq_sum_div_card] at hpow
  have hB0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  apply (le_div_iff₀ (by exact_mod_cast hB.card_pos)).mp at hpow
  simpa [f, mul_comm] using hpow

omit [Fintype α] in
/-- The `D`-th moment form used by defect DRC. -/
theorem expect_card_commonNeighbors_pow_lower
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdensity : ρ * A.card * B.card ≤ edgeMass G A B)
    (t D : ℕ) :
    (ρ ^ (D * t)) * (B.card : ℝ) ^ D ≤
      𝔼 x ∈ FiniteDefect.samples t A,
        ((FiniteDefect.commonNeighbors G x B).card : ℝ) ^ D := by
  classical
  let Ω := FiniteDefect.samples t A
  let f : (Fin t → α) → ℝ := fun x =>
    (FiniteDefect.commonNeighbors G x B).card
  have hΩ : Ω.Nonempty := samples_nonempty t hA
  have hf : ∀ x ∈ Ω, 0 ≤ f x := fun _ _ => by positivity
  have hjensen := pow_expect_le_expect_pow Ω hΩ f hf D
  have hfirst := expect_card_commonNeighbors_lower G hA hB hρ hdensity t
  have hpow : ((ρ ^ t) * B.card) ^ D ≤ (𝔼 x ∈ Ω, f x) ^ D :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hρ _) (by positivity)) hfirst D
  calc
    (ρ ^ (D * t)) * (B.card : ℝ) ^ D = ((ρ ^ t) * B.card) ^ D := by
      rw [mul_pow, ← pow_mul]
      simp [Nat.mul_comm]
    _ ≤ (𝔼 x ∈ Ω, f x) ^ D := hpow
    _ ≤ 𝔼 x ∈ Ω, (f x) ^ D := hjensen

/-- Unnormalized defect sum over `D`-tuples from one set. -/
noncomputable def rawMoment (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ s D : ℕ) (U T : Finset α) : ℝ :=
  ∑ q ∈ FiniteDefect.tuples (fun _ : Fin D => U),
    FiniteDefect.defectPower G θ q T s

theorem rawMoment_as_ambient (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ s D : ℕ) {U B T : Finset α} (hUB : U ⊆ B) :
    rawMoment G θ s D U T =
      ∑ q ∈ FiniteDefect.tuples (fun _ : Fin D => B),
        indicator (∀ i, q i ∈ U) * FiniteDefect.defectPower G θ q T s := by
  classical
  have htuples :
      FiniteDefect.tuples (fun _ : Fin D => U) =
        (FiniteDefect.tuples (fun _ : Fin D => B)).filter fun q => ∀ i, q i ∈ U := by
    ext q
    simp only [FiniteDefect.mem_tuples, mem_filter]
    constructor
    · intro h
      exact ⟨fun i => hUB (h i), h⟩
    · exact fun h => h.2
  rw [rawMoment, htuples, sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : ∀ i, q i ∈ U
  · simp [h, indicator_true]
  · simp [h, indicator_false]

/-- Exact expectation of the unnormalized defect sum after a DRC sample. -/
theorem expect_rawMoment
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (A B : Finset α) (θ s D t : ℕ) :
    𝔼 x ∈ FiniteDefect.samples t A,
        rawMoment G θ s D (FiniteDefect.commonNeighbors G x B) A =
      ∑ q ∈ FiniteDefect.tuples (fun _ : Fin D => B),
        FiniteDefect.defectPower G θ q A s *
          (((FiniteDefect.commonNeighbors G q A).card : ℝ) / A.card) ^ t := by
  classical
  have hsub : ∀ x : Fin t → α, FiniteDefect.commonNeighbors G x B ⊆ B := by
    intro x y hy
    exact (Defect.commonNeighbors_subset_target G x B) hy
  simp_rw [rawMoment_as_ambient G θ s D (hsub _)]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.expect_mul]
  rw [mul_comm (FiniteDefect.defectPower G θ q A s)]
  congr 1
  calc
    𝔼 x ∈ FiniteDefect.samples t A,
        indicator (∀ i, q i ∈ FiniteDefect.commonNeighbors G x B) =
        𝔼 x ∈ FiniteDefect.samples t A,
          indicator (∀ j, x j ∈ FiniteDefect.commonNeighbors G q A) := by
            apply Finset.expect_congr rfl
            intro x hx
            apply congrArg indicator
            have hxA : ∀ j, x j ∈ A := (FiniteDefect.mem_samples t A x).mp hx
            have hqB : ∀ i, q i ∈ B :=
              (FiniteDefect.mem_tuples (fun _ : Fin D => B) q).mp hq
            simp only [FiniteDefect.commonNeighbors, Defect.mem_commonNeighbors]
            apply propext
            constructor
            · intro h j
              exact ⟨hxA j, fun i => (h i).2 j |>.symm⟩
            · intro h i
              exact ⟨hqB i, fun j => (h j).2 i |>.symm⟩
    _ = (((FiniteDefect.commonNeighbors G q A).card : ℝ) / A.card) ^ t := by
      have hfilter :
          A.filter (fun z => z ∈ FiniteDefect.commonNeighbors G q A) =
            FiniteDefect.commonNeighbors G q A := by
        ext z
        simp [FiniteDefect.commonNeighbors, Defect.commonNeighbors]
      have hpred := expect_all_predicate A t
        (fun z => z ∈ FiniteDefect.commonNeighbors G q A)
      rw [hfilter] at hpred
      exact hpred

/-- Pointwise estimate behind the defect part of dependent random choice. -/
theorem defectPower_mul_ratio_pow_le
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {A : Finset α} (hA : A.Nonempty) {θ s D t : ℕ}
    (ht : 0 < t) (hst : s ≤ t) {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hθ : (θ : ℝ) ≤ η * ρ ^ D * A.card)
    (q : Fin D → α) :
    FiniteDefect.defectPower G θ q A s *
        (((FiniteDefect.commonNeighbors G q A).card : ℝ) / A.card) ^ t ≤
      η ^ t * ρ ^ (D * t) := by
  classical
  let k : ℕ := (FiniteDefect.commonNeighbors G q A).card
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  by_cases hlarge : θ ≤ k
  · have hzero : FiniteDefect.defect G θ q A = 0 :=
      FiniteDefect.defect_eq_zero_of_threshold_le G hlarge
    simp only [FiniteDefect.defectPower, hzero, if_pos, zero_mul]
    exact mul_nonneg (pow_nonneg hη _) (pow_nonneg hρ _)
  · have hklt : k < θ := Nat.lt_of_not_ge hlarge
    by_cases hkzero : k = 0
    · have ht0 : t ≠ 0 := Nat.ne_of_gt ht
      have hkcard : (FiniteDefect.commonNeighbors G q A).card = 0 := hkzero
      simp only [hkcard, Nat.cast_zero, zero_div, zero_pow ht0, mul_zero]
      exact mul_nonneg (pow_nonneg hη _) (pow_nonneg hρ _)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hkzero
      have hθpos : 0 < θ := hkpos.trans hklt
      have hdef : FiniteDefect.defect G θ q A = (θ : ℝ) / k := by
        exact FiniteDefect.defect_eq_div_of_pos_card_lt G hkpos hklt
      have hdef0 : FiniteDefect.defect G θ q A ≠ 0 := by
        rw [hdef]
        positivity
      rw [FiniteDefect.defectPower, if_neg hdef0, hdef]
      let r : ℝ := (k : ℝ) / A.card
      let w : ℝ := (θ : ℝ) / k
      let a : ℝ := η * ρ ^ D
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hw : 1 ≤ w := by
        dsimp [w]
        exact (one_le_div₀ (by positivity)).2 (by exact_mod_cast hklt.le)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hrw : r * w = (θ : ℝ) / A.card := by
        dsimp [r, w]
        field_simp
      have hθdiv : (θ : ℝ) / A.card ≤ a := by
        apply (div_le_iff₀ hApos).2
        simpa [a, mul_assoc] using hθ
      have hrw_le : r * w ≤ a := hrw.trans_le hθdiv
      have hr_le : r ≤ a := (le_mul_of_one_le_right hr hw).trans hrw_le
      have hmain : w ^ s * r ^ t ≤ a ^ t := by
        have ht_split : t = s + (t - s) := (Nat.add_sub_of_le hst).symm
        rw [ht_split, pow_add]
        calc
          w ^ s * (r ^ s * r ^ (t - s)) = (r * w) ^ s * r ^ (t - s) := by
            rw [mul_pow]
            ring
          _ ≤ a ^ s * a ^ (t - s) := by
            apply mul_le_mul
            · exact pow_le_pow_left₀ (mul_nonneg hr (zero_le_one.trans hw)) hrw_le s
            · exact pow_le_pow_left₀ hr hr_le (t - s)
            · exact pow_nonneg hr _
            · exact pow_nonneg ha _
          _ = a ^ (s + (t - s)) := (pow_add a s (t - s)).symm
      have hrewrite :
          ((θ : ℝ) / k) ^ s * ((k : ℝ) / A.card) ^ t = w ^ s * r ^ t := rfl
      rw [hrewrite]
      calc
        w ^ s * r ^ t ≤ a ^ t := hmain
        _ = η ^ t * ρ ^ (D * t) := by
          dsimp [a]
          rw [mul_pow, pow_mul]

theorem expect_rawMoment_le
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {A B : Finset α} (hA : A.Nonempty) {θ s D t : ℕ}
    (ht : 0 < t) (hst : s ≤ t) {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hθ : (θ : ℝ) ≤ η * ρ ^ D * A.card) :
    𝔼 x ∈ FiniteDefect.samples t A,
        rawMoment G θ s D (FiniteDefect.commonNeighbors G x B) A ≤
      (B.card : ℝ) ^ D * η ^ t * ρ ^ (D * t) := by
  classical
  rw [expect_rawMoment G A B θ s D t]
  calc
    (∑ q ∈ FiniteDefect.tuples (fun _ : Fin D => B),
        FiniteDefect.defectPower G θ q A s *
          (((FiniteDefect.commonNeighbors G q A).card : ℝ) / A.card) ^ t) ≤
        ∑ _q ∈ FiniteDefect.tuples (fun _ : Fin D => B),
          η ^ t * ρ ^ (D * t) := by
            apply Finset.sum_le_sum
            intro q hq
            exact defectPower_mul_ratio_pow_le G hA ht hst hη hρ hθ q
    _ = (B.card : ℝ) ^ D * η ^ t * ρ ^ (D * t) := by
      rw [sum_const, nsmul_eq_mul]
      simp [FiniteDefect.card_tuples, mul_assoc]

/-- Raw defect sum and normalized moment differ by the number of tuples. -/
theorem rawMoment_eq_card_pow_mul_moment
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ s D : ℕ) (U T : Finset α) :
    rawMoment G θ s D U T = (U.card : ℝ) ^ D *
      FiniteDefect.moment G θ s (fun _ : Fin D => U) T := by
  classical
  unfold rawMoment FiniteDefect.moment
  rw [Finset.expect_eq_sum_div_card]
  have hcard : (FiniteDefect.tuples (fun _ : Fin D => U)).card = U.card ^ D := by
    simp [FiniteDefect.card_tuples]
  rw [hcard]
  by_cases hU : U.card ^ D = 0
  · have htuples : FiniteDefect.tuples (fun _ : Fin D => U) = ∅ := by
      apply Finset.card_eq_zero.mp
      simpa [FiniteDefect.card_tuples] using hU
    simp [htuples, hU]
  · have hcast : ((U.card ^ D : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hU
    field_simp [hcast]
    rw [Nat.cast_pow]

/-- The objective-function selection step in defect DRC. -/
theorem exists_drc_power_and_moment
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty)
    {θ s D t : ℕ} (_hD : 0 < D) (ht : 0 < t) (hst : s ≤ t)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hdensity : ρ * A.card * B.card ≤ edgeMass G A B)
    (hθ : (θ : ℝ) ≤ η * ρ ^ D * A.card) :
    ∃ x ∈ FiniteDefect.samples t A,
      let U := FiniteDefect.commonNeighbors G x B
      ((ρ ^ t) * B.card) ^ D / 2 ≤ (U.card : ℝ) ^ D ∧
      FiniteDefect.moment G θ s (fun _ : Fin D => U) A ≤ 2 * η ^ t := by
  classical
  let Ω := FiniteDefect.samples t A
  let X : (Fin t → α) → ℝ := fun x =>
    ((FiniteDefect.commonNeighbors G x B).card : ℝ) ^ D
  let Z : (Fin t → α) → ℝ := fun x =>
    rawMoment G θ s D (FiniteDefect.commonNeighbors G x B) A
  let L : ℝ := ((ρ ^ t) * B.card) ^ D
  let c : ℝ := 2 * η ^ t
  have hΩ : Ω.Nonempty := samples_nonempty t hA
  have hc : 0 < c := by dsimp [c]; positivity
  have hX : L ≤ 𝔼 x ∈ Ω, X x := by
    dsimp [L, X, Ω]
    have h := expect_card_commonNeighbors_pow_lower G hA hB hρ.le hdensity t D
    calc
      ((ρ ^ t) * B.card) ^ D = ρ ^ (D * t) * (B.card : ℝ) ^ D := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm t D]
      _ ≤ 𝔼 x ∈ FiniteDefect.samples t A,
          ((FiniteDefect.commonNeighbors G x B).card : ℝ) ^ D := h
  have hZ : 𝔼 x ∈ Ω, Z x ≤ (η ^ t) * L := by
    dsimp [Z, Ω]
    have h := expect_rawMoment_le G hA ht hst hη.le hρ.le hθ (B := B)
    dsimp [L]
    calc
      𝔼 x ∈ FiniteDefect.samples t A,
          rawMoment G θ s D (FiniteDefect.commonNeighbors G x B) A ≤
          (B.card : ℝ) ^ D * η ^ t * ρ ^ (D * t) := h
      _ = η ^ t * ((ρ ^ t) * B.card) ^ D := by
        rw [mul_pow, pow_mul]
        ring
  have hobj : L / 2 ≤ 𝔼 x ∈ Ω, (X x - Z x / c) := by
    rw [Finset.expect_sub_distrib, ← Finset.expect_div]
    have hzdiv : (𝔼 x ∈ Ω, Z x) / c ≤ L / 2 := by
      calc
        (𝔼 x ∈ Ω, Z x) / c ≤ (η ^ t * L) / c :=
          div_le_div_of_nonneg_right hZ hc.le
        _ = L / 2 := by
          dsimp [c]
          have hηpow : η ^ t ≠ 0 := pow_ne_zero _ (ne_of_gt hη)
          field_simp
    linarith
  obtain ⟨x, hxΩ, hxobj⟩ := Finset.exists_le_of_le_expect hΩ hobj
  refine ⟨x, hxΩ, ?_⟩
  dsimp [X, Z, L, c] at hxobj ⊢
  let U := FiniteDefect.commonNeighbors G x B
  have hZnonneg : 0 ≤ rawMoment G θ s D U A := by
    unfold rawMoment
    exact Finset.sum_nonneg fun q _ => FiniteDefect.defectPower_nonneg G θ q A s
  have hpower : ((ρ ^ t) * B.card) ^ D / 2 ≤ (U.card : ℝ) ^ D := by
    have : 0 ≤ rawMoment G θ s D U A / (2 * η ^ t) := div_nonneg hZnonneg hc.le
    linarith
  refine ⟨hpower, ?_⟩
  have hbase : 0 < ((ρ ^ t) * B.card : ℝ) := by
    exact mul_pos (pow_pos hρ _) (by exact_mod_cast hB.card_pos)
  have hLhalf : 0 < ((ρ ^ t) * B.card : ℝ) ^ D / 2 := by
    exact div_pos (pow_pos hbase _) (by norm_num)
  have hUposPow : 0 < (U.card : ℝ) ^ D :=
    lt_of_lt_of_le hLhalf hpower
  have hUcard : (U.card : ℝ) ^ D ≠ 0 := ne_of_gt hUposPow
  have hraw : rawMoment G θ s D U A ≤ (2 * η ^ t) * (U.card : ℝ) ^ D := by
    have hdiv : rawMoment G θ s D U A / (2 * η ^ t) ≤ (U.card : ℝ) ^ D := by
      have hLnonneg : 0 ≤ ((ρ ^ t) * B.card : ℝ) ^ D / 2 := by positivity
      linarith
    have := (div_le_iff₀ hc).mp hdiv
    dsimp [c] at this
    simpa [mul_comm] using this
  rw [rawMoment_eq_card_pow_mul_moment G θ s D U A] at hraw
  apply (le_of_mul_le_mul_left ?_ hUposPow)
  simpa [mul_comm, mul_left_comm, mul_assoc] using hraw

/-- DRC with a caller-supplied integral lower bound for the selected set. -/
theorem exists_drc
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty)
    {θ s D t τ : ℕ} (hD : 0 < D) (ht : 0 < t) (hst : s ≤ t)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hdensity : ρ * A.card * B.card ≤ edgeMass G A B)
    (hθ : (θ : ℝ) ≤ η * ρ ^ D * A.card)
    (hτ : (τ : ℝ) ^ D ≤ ((ρ ^ t) * B.card) ^ D / 2) :
    ∃ x ∈ FiniteDefect.samples t A,
      let U := FiniteDefect.commonNeighbors G x B
      τ ≤ U.card ∧
      FiniteDefect.moment G θ s (fun _ : Fin D => U) A ≤ 2 * η ^ t := by
  obtain ⟨x, hx, hpow, hmom⟩ :=
    exists_drc_power_and_moment G hA hB hD ht hst hη hρ hdensity hθ
  refine ⟨x, hx, ?_, hmom⟩
  apply_mod_cast (pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ τ)
    (by positivity : (0 : ℝ) ≤ (FiniteDefect.commonNeighbors G x B).card)
    (Nat.ne_of_gt hD)).mp (hτ.trans hpow)

end DRC
end

/-! ### Upstream module `ErdosProblems/Erdos163/Process.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite sequential averaging

The random-greedy argument is kept entirely finite.  `average` is the
expectation obtained by successively choosing a uniform element of a
nonempty, history-dependent finset.  The accompanying `Run` relation records
the deterministic executions represented by that average.
-/

open scoped BigOperators
open _root_.Finset

namespace Process

variable {α : Type u} {β : Type v} [DecidableEq α]

/-! ## General state process -/

noncomputable def stateAverage {σ : Type w} (choices : α → σ → Finset β)
    (step : α → σ → β → σ) : List α → σ → (σ → ℝ) → ℝ
  | [], state, payoff => payoff state
  | x :: xs, state, payoff =>
      𝔼 y ∈ choices x state,
        stateAverage choices step xs (step x state y) payoff

/-- Change of measure from a uniform nonempty subset to a larger uniform
finset. -/
theorem expect_subset_le_card_ratio {γ : Type*}
    {S T : Finset γ} (hS : S.Nonempty) (hsub : S ⊆ T)
    (f : γ → ℝ) (hf : ∀ x ∈ T, 0 ≤ f x) :
    (𝔼 x ∈ S, f x) ≤
      ((T.card : ℝ) / S.card) * (𝔼 x ∈ T, f x) := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  have hsum : ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hxT hxS => hf x hxT)
  have hScard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTcard : (0 : ℝ) < T.card := by
    exact_mod_cast (hS.card_pos.trans_le (Finset.card_le_card hsub))
  calc
    (∑ x ∈ S, f x) / (S.card : ℝ) ≤
        (∑ x ∈ T, f x) / (S.card : ℝ) :=
      div_le_div_of_nonneg_right hsum hScard.le
    _ = ((T.card : ℝ) / S.card) *
        ((∑ x ∈ T, f x) / (T.card : ℝ)) := by
      field_simp

/-! ## Projection to independent coordinates -/

noncomputable def coordinateAverage (A : α → Finset β) :
    List α → (α → β) → ((α → β) → ℝ) → ℝ :=
  stateAverage (fun x _ => A x) (fun x f z => Function.update f x z)

@[simp] theorem coordinateAverage_nil (A : α → Finset β)
    (f : α → β) (payoff : (α → β) → ℝ) :
    coordinateAverage A [] f payoff = payoff f := rfl

@[simp] theorem coordinateAverage_cons (A : α → Finset β)
    (x : α) (xs : List α) (f : α → β) (payoff : (α → β) → ℝ) :
    coordinateAverage A (x :: xs) f payoff =
      𝔼 z ∈ A x, coordinateAverage A xs (Function.update f x z) payoff := rfl

theorem fixedAverage_congr_on (A : α → Finset β) (S : Finset α)
    (order : List α) (f g : α → β) (payoff : (α → β) → ℝ)
    (hfg : ∀ y ∈ S, y ∉ order → f y = g y)
    (hpayoff : ∀ f g, (∀ y ∈ S, f y = g y) → payoff f = payoff g) :
    coordinateAverage A order f payoff =
      coordinateAverage A order g payoff := by
  induction order generalizing f g with
  | nil =>
      apply hpayoff
      intro y hy
      exact hfg y hy (by simp)
  | cons x xs ih =>
      rw [coordinateAverage_cons, coordinateAverage_cons]
      apply Finset.expect_congr rfl
      intro z hz
      apply ih
      · intro y hy hyxs
        by_cases hyx : y = x
        · subst y
          simp
        · simpa [Function.update, hyx] using
            hfg y hy (by simp [hyx, hyxs])

end Process
end

/-! ### Upstream module `ErdosProblems/Erdos163/RandomGreedy.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 163: finite random-greedy embedding process

This is the exact three-branch process used in Lee's argument, expressed as
nested finite averages.  A state records the partial map, the number of
threshold failures, and the defect observed when each target vertex was
processed.
-/

open _root_.Finset

namespace RandomGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β] [DecidableEq ι]

structure State (α : Type u) (β : Type v) where
  image : α → Option β
  failures : ℕ
  defectSeen : α → ℝ
  costSeen : α → ℝ
  observed : α → ℝ

def initialState : State α β where
  image := fun _ => none
  failures := 0
  defectSeen := fun _ => 0
  costSeen := fun _ => 0
  observed := fun _ => 0

def value (default : β) (state : State α β) (x : α) : β :=
  (state.image x).getD default

/-- Target neighbors which occur earlier in the descending greedy process. -/
def forwardNeighbors (H : SimpleGraph α) [DecidableRel H.Adj]
    (x : α) : Finset α :=
  Finset.univ.filter fun y => H.Adj x y ∧ x < y

/-- Host common neighborhood available before enforcing injectivity. -/
def fullCandidates (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (default : β)
    (state : State α β) (x : α) : Finset β :=
  FiniteDefect.commonNeighbors G
    (fun y : forwardNeighbors H x => value default state y) (host (part x))

/-- Images already occupying the same host part. -/
def usedInPart (part : α → ι) (default : β)
    (state : State α β) (x : α) : Finset β :=
  (Finset.univ.filter fun y => (state.image y).isSome ∧ part y = part x).image
    (fun y => value default state y)

def unusedCandidates (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (default : β)
    (state : State α β) (x : α) : Finset β :=
  fullCandidates G H host part default state x \ usedInPart part default state x

/-- Lee's three branches: a total fallback when the common neighborhood is
empty, the full common neighborhood when deleting occupied vertices loses
more than half, and otherwise the unused common neighborhood. -/
def choices (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (default : β)
    (state : State α β) (x : α) : Finset β :=
  let N := fullCandidates G H host part default state x
  let L := unusedCandidates G H host part default state x
  if N = ∅ then host (part x) else if 2 * L.card < N.card then N else L

/-- Likelihood-ratio cost of replacing the greedy choice at `x` by a
uniform choice in its whole host part. -/
noncomputable def localCost (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (default : β)
    (state : State α β) (x : α) : ℝ :=
  let m := (fullCandidates G H host part default state x).card
  if m = 0 then 1 else 2 * (host (part x)).card / m

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] [Fintype β] in
theorem localCost_nonneg (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (default : β)
    (state : State α β) (x : α) :
    0 ≤ localCost G H host part default state x := by
  unfold localCost
  dsimp
  split_ifs
  · norm_num
  · positivity

omit [DecidableEq α] [Fintype β] in
theorem choices_nonempty (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (default : β) (state : State α β) (x : α) :
    (choices G H host part default state x).Nonempty := by
  classical
  unfold choices
  dsimp
  let N := fullCandidates G H host part default state x
  let L := unusedCandidates G H host part default state x
  change (if N = ∅ then host (part x) else if 2 * L.card < N.card then N else L).Nonempty
  by_cases hN : N = ∅
  · rw [if_pos hN]
    exact hhost _
  rw [if_neg hN]
  by_cases hsmall : 2 * L.card < N.card
  · rw [if_pos hsmall]
    exact Finset.nonempty_iff_ne_empty.mpr hN
  · rw [if_neg hsmall]
    have hNpos : 0 < N.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN)
    apply Finset.card_pos.mp
    by_contra hLpos
    have hLzero : L.card = 0 := Nat.eq_zero_of_not_pos hLpos
    exact hsmall (by simpa [hLzero] using hNpos)

omit [DecidableEq α] [Fintype β] in
theorem choices_subset_host (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (default : β)
    (state : State α β) (x : α) :
    choices G H host part default state x ⊆ host (part x) := by
  classical
  unfold choices
  dsimp
  split_ifs
  · exact subset_rfl
  · exact Defect.commonNeighbors_subset_target G _ _
  · exact (Finset.sdiff_subset.trans
      (Defect.commonNeighbors_subset_target G _ _))

omit [DecidableEq α] [Fintype β] in
theorem host_card_div_choices_card_le_cost
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (default : β) (state : State α β) (x : α) :
    ((host (part x)).card : ℝ) /
        (choices G H host part default state x).card ≤
      localCost G H host part default state x := by
  classical
  unfold choices localCost
  dsimp
  set N := fullCandidates G H host part default state x with hNdef
  set L := unusedCandidates G H host part default state x with hLdef
  by_cases hN : N = ∅
  · have hV0 : ((host (part x)).card : ℝ) ≠ 0 := by
      exact_mod_cast (hhost (part x)).card_ne_zero
    simp [hN, hV0]
  have hNcard : N.card ≠ 0 := by simpa [Finset.card_eq_zero] using hN
  rw [if_neg hN, if_neg hNcard]
  by_cases hsmall : 2 * L.card < N.card
  · rw [if_pos hsmall]
    have hNnonneg : 0 ≤ ((host (part x)).card : ℝ) / N.card := by positivity
    calc
      ((host (part x)).card : ℝ) / N.card ≤
          2 * (((host (part x)).card : ℝ) / N.card) := by linarith
      _ = 2 * (host (part x)).card / N.card := by ring
  · rw [if_neg hsmall]
    have hNpos : (0 : ℝ) < N.card := by exact_mod_cast Nat.pos_of_ne_zero hNcard
    have hLposNat : 0 < L.card := by
      by_contra hnot
      have hLzero : L.card = 0 := Nat.eq_zero_of_not_pos hnot
      exact hsmall (by simpa [hLzero] using Nat.pos_of_ne_zero hNcard)
    have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hLposNat
    apply (div_le_div_iff₀ hLpos hNpos).2
    have hNL : (N.card : ℝ) ≤ 2 * L.card := by
      exact_mod_cast Nat.le_of_not_gt hsmall
    have hmul := mul_le_mul_of_nonneg_left hNL
      (show (0 : ℝ) ≤ (host (part x)).card by positivity)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] in
theorem localCost_le_defect
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : α → ℕ)
    (default : β) (state : State α β) (x : α)
    {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ((host (part x)).card : ℝ) ≤ γ * threshold x) :
    localCost G H host part default state x ≤
      2 * γ * max 1
        (FiniteDefect.defect G (threshold x)
          (fun y : forwardNeighbors H x => value default state y) (host (part x))) := by
  classical
  unfold localCost
  dsimp
  set q : forwardNeighbors H x → β := fun y => value default state y with hq
  set m := (fullCandidates G H host part default state x).card with hmdef
  have hcardEq : (FiniteDefect.commonNeighbors G q (host (part x))).card = m := by
    simp [m, q, fullCandidates]
  by_cases hm : m = 0
  · rw [if_pos hm]
    have : (1 : ℝ) ≤ 2 * γ := by linarith
    have hmax : (1 : ℝ) ≤ max 1
        (FiniteDefect.defect G (threshold x) q (host (part x))) := le_max_left _ _
    apply this.trans
    calc
      (2 * γ : ℝ) = (2 * γ) * 1 := by ring
      _ ≤ (2 * γ) * max 1
          (FiniteDefect.defect G (threshold x) q (host (part x))) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
  rw [if_neg hm]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  by_cases hlarge : threshold x ≤ m
  · have hlarge' : threshold x ≤
        (FiniteDefect.commonNeighbors G q (host (part x))).card := by
      simpa [hcardEq] using hlarge
    rw [FiniteDefect.defect_eq_zero_of_threshold_le G hlarge']
    simp only [max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    apply (div_le_iff₀ hmpos).2
    have hcast : ((threshold x : ℕ) : ℝ) ≤ m := by exact_mod_cast hlarge
    have hγ0 : 0 ≤ γ := hγ.trans' zero_le_one
    have := hsize.trans (mul_le_mul_of_nonneg_left hcast hγ0)
    nlinarith
  · have hsmall : m < threshold x := Nat.lt_of_not_ge hlarge
    have hmpos' : 0 < (FiniteDefect.commonNeighbors G q (host (part x))).card := by
      simpa [hcardEq] using Nat.pos_of_ne_zero hm
    have hsmall' : (FiniteDefect.commonNeighbors G q (host (part x))).card < threshold x := by
      simpa [hcardEq] using hsmall
    rw [FiniteDefect.defect_eq_div_of_pos_card_lt G hmpos' hsmall', hcardEq]
    have hone : (1 : ℝ) ≤ (threshold x : ℝ) / m :=
      (one_le_div₀ hmpos).2 (by exact_mod_cast hsmall.le)
    rw [max_eq_right hone]
    apply (div_le_iff₀ hmpos).2
    have hγ0 : 0 ≤ γ := hγ.trans' zero_le_one
    have hscaled := mul_le_mul_of_nonneg_left hsize (show (0 : ℝ) ≤ 2 by norm_num)
    calc
      (2 : ℝ) * (host (part x)).card ≤ 2 * (γ * threshold x) := hscaled
      _ = (2 * γ * ((threshold x : ℝ) / m)) * m := by field_simp

noncomputable def step (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : α → ℕ)
    (momentExponent : ℕ) (default : β)
    (x : α) (state : State α β) (z : β) : State α β where
  image := Function.update state.image x (some z)
  failures := state.failures +
    if (fullCandidates G H host part default state x).card < threshold x then 1 else 0
  defectSeen := Function.update state.defectSeen x
    (FiniteDefect.defect G (threshold x)
      (fun y : forwardNeighbors H x => value default state y) (host (part x)))
  costSeen := Function.update state.costSeen x
    (localCost G H host part default state x)
  observed := Function.update state.observed x
    (FiniteDefect.defectPower G (threshold x)
      (fun y : forwardNeighbors H x => value default state y)
      (host (part x)) momentExponent)

/-- Descending enumeration of the target vertices. -/
def order : List α := Finset.univ.sort (fun x y => y ≤ x)

omit [DecidableEq α] in
theorem order_nodup : (order : List α).Nodup :=
  Finset.sort_nodup _ _

@[simp] theorem order_toFinset : (order : List α).toFinset = Finset.univ := by
  simp [order]

end RandomGreedy
end

/-! ### Upstream module `ErdosProblems/Erdos163/Embedding.lean` -/

/-!
# Deterministic part of the random-greedy argument

A successful run always chooses an unused common neighbor.  The invariant
below proves directly that every such completed run is an ordinary graph
embedding; no induced-edge condition is introduced.
-/

namespace RandomGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β] [DecidableEq ι]

def assigned (state : State α β) (x : α) : Prop :=
  (state.image x).isSome

omit [DecidableEq β] [DecidableEq ι] in
@[simp] theorem assigned_step_self
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : α → ℕ)
    (momentExponent : ℕ) (default : β) (state : State α β) (x : α) (z : β) :
    assigned (step G H host part threshold momentExponent default x state z) x := by
  simp [assigned, step]

omit [DecidableEq β] [DecidableEq ι] in
@[simp] theorem value_step_self
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : α → ℕ)
    (momentExponent : ℕ) (default : β) (state : State α β) (x : α) (z : β) :
    value default (step G H host part threshold momentExponent default x state z) x = z := by
  simp [value, step]

omit [DecidableEq β] [DecidableEq ι] in
theorem assigned_step_of_ne
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : α → ℕ)
    (momentExponent : ℕ) (default : β) (state : State α β)
    {x y : α} (hyx : y ≠ x) (z : β) :
    assigned (step G H host part threshold momentExponent default x state z) y ↔
      assigned state y := by
  simp [assigned, step, hyx]

omit [DecidableEq β] [DecidableEq ι] in
theorem value_step_of_ne
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : α → ℕ)
    (momentExponent : ℕ) (default : β) (state : State α β)
    {x y : α} (hyx : y ≠ x) (z : β) :
    value default (step G H host part threshold momentExponent default x state z) y =
      value default state y := by
  simp [value, step, hyx]

omit [DecidableEq α] [Fintype β] [LinearOrder α] in
theorem mem_usedInPart_of_assigned
    (part : α → ι) (default : β) (state : State α β)
    {x y : α} (hy : assigned state y) (hpart : part y = part x) :
    value default state y ∈ usedInPart part default state x := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨y, ?_, rfl⟩
  simp [assigned] at hy
  simp [hy, hpart]

/-! ## The recorded failure count selects the successful branch -/

def partVertices (part : α → ι) (x : α) : Finset α :=
  Finset.univ.filter fun y => part y = part x

omit [DecidableEq α] in
theorem order_mem (x : α) : x ∈ (order : List α) := by
  rw [← List.mem_toFinset, order_toFinset]
  exact Finset.mem_univ x

/-! ## Failures are dominated by the recorded defect powers -/

end RandomGreedy
/-! ### Upstream module `ErdosProblems/Erdos163/Neutralization.lean` -/

/-!
# Neutralizing random-greedy transitions

At a neutralized target vertex the process chooses uniformly from its entire
host part.  This file proves the exact finite change-of-measure comparison
between two neutralization sets.
-/

/-! ### Upstream module `ErdosProblems/Erdos163/Propagation.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Propagation of defect moments

This file begins the quantitative half of Lee's random-greedy argument.  It
proves that every recorded likelihood cost is bounded by the corresponding
defect and packages the product estimate needed for neutralization.
-/

open _root_.Finset

namespace RandomGreedy

/-! ## Relations between the two recorded defect fields -/

/-- A product of `q` nonnegative factors is controlled by the largest
`2q`-th power, hence by the sum of all such powers. -/
theorem prod_sq_le_sum_pow_card {κ : Type*}
    {J : Finset κ} (hJ : J.Nonempty) (a : κ → ℝ)
    (ha : ∀ x ∈ J, 0 ≤ a x) :
    (∏ x ∈ J, a x) ^ 2 ≤ ∑ x ∈ J, a x ^ (2 * J.card) := by
  let M := J.sup' hJ a
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hJ
    exact (ha x hx).trans (Finset.le_sup' a hx)
  have hprod : (∏ x ∈ J, a x) ≤ M ^ J.card := by
    calc
      (∏ x ∈ J, a x) ≤ ∏ _x ∈ J, M := by
        apply Finset.prod_le_prod
        · exact ha
        · intro x hx
          exact Finset.le_sup' a hx
      _ = M ^ J.card := by simp
  obtain ⟨x, hx, hMx⟩ := Finset.exists_mem_eq_sup' hJ a
  have hterm : a x ^ (2 * J.card) ≤ ∑ y ∈ J, a y ^ (2 * J.card) := by
    exact Finset.single_le_sum (fun y hy => pow_nonneg (ha y hy) _) hx
  calc
    (∏ x ∈ J, a x) ^ 2 ≤ (M ^ J.card) ^ 2 :=
      pow_le_pow_left₀ (Finset.prod_nonneg ha) hprod 2
    _ = M ^ (2 * J.card) := by rw [← pow_mul]; congr 1; omega
    _ = a x ^ (2 * J.card) := by rw [← hMx]
    _ ≤ ∑ y ∈ J, a y ^ (2 * J.card) := hterm

/-- Scaled Young inequality used at a branching vertex of the propagation
tree.  The factor `J.card` makes the total coefficient of all children at
most one half. -/
theorem two_mul_product_le_scaled_sum {κ : Type*}
    {J : Finset κ} (hJ : J.Nonempty) (a : κ → ℝ)
    (ha : ∀ x ∈ J, 0 ≤ a x) (C X : ℝ) :
    2 * (C ^ J.card * X * ∏ x ∈ J, a x) ≤
      (((J.card : ℝ) * C ^ J.card * X) ^ 2) +
        (∑ x ∈ J, a x ^ (2 * J.card)) / (J.card : ℝ) ^ 2 := by
  have hcard : (0 : ℝ) < J.card := by
    exact_mod_cast hJ.card_pos
  have hprod := prod_sq_le_sum_pow_card hJ a ha
  have hdiv :
      ((∏ x ∈ J, a x) / (J.card : ℝ)) ^ 2 ≤
        (∑ x ∈ J, a x ^ (2 * J.card)) / (J.card : ℝ) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right hprod (sq_nonneg (J.card : ℝ))
  calc
    2 * (C ^ J.card * X * ∏ x ∈ J, a x) =
        2 * ((J.card : ℝ) * C ^ J.card * X) *
          ((∏ x ∈ J, a x) / (J.card : ℝ)) := by
            field_simp
    _ ≤ (((J.card : ℝ) * C ^ J.card * X) ^ 2) +
        ((∏ x ∈ J, a x) / (J.card : ℝ)) ^ 2 :=
      two_mul_le_add_sq _ _
    _ ≤ (((J.card : ℝ) * C ^ J.card * X) ^ 2) +
        (∑ x ∈ J, a x ^ (2 * J.card)) / (J.card : ℝ) ^ 2 :=
      add_le_add_right hdiv _

theorem max_pow_le_sq_add {X d Y : ℝ} {q : ℕ}
    (hX : 1 ≤ X) (hpow : d ^ (2 * q) ≤ Y) :
    (max 1 d) ^ (2 * q) ≤ X ^ 2 + Y := by
  by_cases hd : d ≤ 1
  · rw [max_eq_left hd]
    have hsq : (1 : ℝ) ≤ X ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hX 2
    have hdpow : 0 ≤ d ^ (2 * q) := by
      rw [show 2 * q = q * 2 by omega, pow_mul]
      exact sq_nonneg _
    simpa using hsq.trans (le_add_of_nonneg_right (hdpow.trans hpow))
  · rw [max_eq_right (le_of_not_ge hd)]
    exact hpow.trans (le_add_of_nonneg_left (sq_nonneg X))

/-- Pointwise branching estimate.  A zero root contributes nothing.  For a
nonzero root observation, its being at least one absorbs the `max 1` terms;
the scaled Young inequality leaves total child coefficient at most `1/2`. -/
theorem root_mul_product_le_root_sq_add_children {κ : Type*}
    {J : Finset κ} (hJ : J.Nonempty) (a Y : κ → ℝ) (C X : ℝ)
    (hX : X = 0 ∨ 1 ≤ X) (hY : ∀ y ∈ J, 0 ≤ Y y)
    (hpow : ∀ y ∈ J, a y ^ (2 * J.card) ≤ Y y) :
    C ^ J.card * X * ∏ y ∈ J, max 1 (a y) ≤
      ((((J.card : ℝ) * C ^ J.card) ^ 2 + 1) / 2) * X ^ 2 +
        (∑ y ∈ J, Y y) / (2 * (J.card : ℝ) ^ 2) := by
  rcases hX with rfl | hX
  · simp only [mul_zero, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    simpa only [zero_add] using
      (div_nonneg (Finset.sum_nonneg hY)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (J.card : ℝ))))
  have hcard : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have honecard : (1 : ℝ) ≤ J.card := by exact_mod_cast hJ.card_pos
  have hsum :
      (∑ y ∈ J, (max 1 (a y)) ^ (2 * J.card)) ≤
        (J.card : ℝ) * X ^ 2 + ∑ y ∈ J, Y y := by
    calc
      (∑ y ∈ J, (max 1 (a y)) ^ (2 * J.card)) ≤
          ∑ y ∈ J, (X ^ 2 + Y y) := by
            exact Finset.sum_le_sum fun y hy => max_pow_le_sq_add hX (hpow y hy)
      _ = (J.card : ℝ) * X ^ 2 + ∑ y ∈ J, Y y := by
        rw [Finset.sum_add_distrib]
        simp
  have hqratio :
      ((J.card : ℝ) * X ^ 2) / (J.card : ℝ) ^ 2 ≤ X ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hcard)).2
    have hXsq : 0 ≤ X ^ 2 := sq_nonneg X
    have hq_sq : (J.card : ℝ) ≤ (J.card : ℝ) ^ 2 := by nlinarith
    calc
      (J.card : ℝ) * X ^ 2 ≤ (J.card : ℝ) ^ 2 * X ^ 2 :=
        mul_le_mul_of_nonneg_right hq_sq hXsq
      _ = X ^ 2 * (J.card : ℝ) ^ 2 := by ring
  have hdiv :
      (∑ y ∈ J, (max 1 (a y)) ^ (2 * J.card)) / (J.card : ℝ) ^ 2 ≤
        X ^ 2 + (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2 := by
    calc
      _ ≤ ((J.card : ℝ) * X ^ 2 + ∑ y ∈ J, Y y) /
          (J.card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsum (sq_nonneg _)
      _ = ((J.card : ℝ) * X ^ 2) / (J.card : ℝ) ^ 2 +
          (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2 := by ring
      _ ≤ X ^ 2 + (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2 :=
        add_le_add hqratio le_rfl
  have hyoung := two_mul_product_le_scaled_sum hJ (fun y => max 1 (a y))
    (fun y hy => (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left 1 (a y))) C X
  have htwo :
      2 * (C ^ J.card * X * ∏ y ∈ J, max 1 (a y)) ≤
        (((J.card : ℝ) * C ^ J.card * X) ^ 2) + X ^ 2 +
          (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2 := by
    calc
      _ ≤ (((J.card : ℝ) * C ^ J.card * X) ^ 2) +
          (∑ y ∈ J, (max 1 (a y)) ^ (2 * J.card)) /
            (J.card : ℝ) ^ 2 := hyoung
      _ ≤ (((J.card : ℝ) * C ^ J.card * X) ^ 2) +
          (X ^ 2 + (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2) :=
        calc
          _ = (∑ y ∈ J, (max 1 (a y)) ^ (2 * J.card)) /
                (J.card : ℝ) ^ 2 +
              (((J.card : ℝ) * C ^ J.card * X) ^ 2) := add_comm _ _
          _ ≤ (X ^ 2 + (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2) +
              (((J.card : ℝ) * C ^ J.card * X) ^ 2) :=
            add_le_add_left hdiv _
          _ = (((J.card : ℝ) * C ^ J.card * X) ^ 2) +
              (X ^ 2 + (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2) := add_comm _ _
      _ = (((J.card : ℝ) * C ^ J.card * X) ^ 2) + X ^ 2 +
          (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2 := by ring
  have heq :
      ((((J.card : ℝ) * C ^ J.card * X) ^ 2) + X ^ 2 +
          (∑ y ∈ J, Y y) / (J.card : ℝ) ^ 2) =
        2 * (((((J.card : ℝ) * C ^ J.card) ^ 2 + 1) / 2) * X ^ 2 +
          (∑ y ∈ J, Y y) / (2 * (J.card : ℝ) ^ 2)) := by
    field_simp
  rw [heq] at htwo
  linarith

end RandomGreedy
end

/-! ### Upstream module `ErdosProblems/Erdos163/MomentPropagation.lean` -/

/-!
# The neutralized defect-moment recurrence

This file lifts the pointwise product estimate through the finite
random-greedy expectation.  It is the formal form of the branching step in
Lee's Lemma 4.5.
-/

namespace RandomGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β] [DecidableEq ι]

noncomputable def branchCoefficient (C : ℝ) (q : ℕ) : ℝ :=
  ((((q : ℝ) * C ^ q) ^ 2 + 1) / 2)

theorem branchCoefficient_mono {C : ℝ} (hC : 1 ≤ C) {q D : ℕ} (hqD : q ≤ D) :
    branchCoefficient C q ≤ branchCoefficient C D := by
  have hq : (q : ℝ) ≤ D := by exact_mod_cast hqD
  have hpow : C ^ q ≤ C ^ D := pow_le_pow_right₀ hC hqD
  have hmul : (q : ℝ) * C ^ q ≤ (D : ℝ) * C ^ D := by
    exact mul_le_mul hq hpow (pow_nonneg (zero_le_one.trans hC) _) (by positivity)
  unfold branchCoefficient
  gcongr

/-! ## Finite propagation on the forward-neighbor DAG -/

def higherCount (x : α) : ℕ :=
  (Finset.univ.filter fun y => x < y).card

omit [DecidableEq α] in
theorem higherCount_lt_of_lt {x y : α} (hxy : x < y) :
    higherCount y < higherCount x := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hxy.trans hz
  · intro heq
    have hyx : y ∈ (Finset.univ.filter fun z => x < z) := by
      simp [hxy]
    have hyy : y ∉ (Finset.univ.filter fun z => y < z) := by simp
    exact hyy (heq ▸ hyx)

end RandomGreedy
/-! ### Upstream module `ErdosProblems/Erdos163/TerminalMoment.lean` -/

/-!
# Terminal neutralization and independent product moments

Once every forward neighbor of a target vertex is neutralized, the recorded
defect is a function of independent uniform coordinates.  This file proves
that statement directly for the finite sequential process.
-/

namespace RandomGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β] [DecidableEq ι]

omit [DecidableEq β] in
theorem defectPower_sq (G : SimpleGraph β) [DecidableRel G.Adj]
    (θ D : ℕ) {κ : Type*} [Fintype κ] (q : κ → β) (T : Finset β) :
    (FiniteDefect.defectPower G θ q T (2 * D)) ^ 2 =
      FiniteDefect.defectPower G θ q T (4 * D) := by
  unfold FiniteDefect.defectPower
  by_cases hz : FiniteDefect.defect G θ q T = 0
  · simp [hz]
  · simp only [hz, if_false]
    rw [← pow_mul]
    congr 1
    omega

end RandomGreedy
/-! ### Upstream module `ErdosProblems/Erdos163/ProductAverage.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Nested coordinate averages as product-space averages

This file identifies the sequential independent-coordinate average used by
the neutralized random-greedy process with the literal finite product average
used in `FiniteDefect.familyMoment`.
-/

open scoped BigOperators
namespace Process

variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
/-- Fubini for a finite product whose coordinates are indexed by `Fin (n+1)`. -/
theorem expect_piFinset_cons {n : ℕ} (S : Fin (n + 1) → Finset β)
    (F : (Fin (n + 1) → β) → ℝ) :
    (𝔼 q ∈ Fintype.piFinset S, F q) =
      𝔼 z ∈ S 0, 𝔼 q ∈ Fintype.piFinset (Fin.tail S), F (Fin.cons z q) := by
  let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) :=
    Fin.consEquiv (fun _ : Fin (n + 1) => β)
  have hmem : ∀ p : β × (Fin n → β),
      p ∈ S 0 ×ˢ Fintype.piFinset (Fin.tail S) ↔ e p ∈ Fintype.piFinset S := by
    intro p
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hzero, htail⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [e] using hzero
      · simpa [e, Fin.tail] using htail j
    · intro hall
      constructor
      · simpa [e] using hall 0
      · intro j
        simpa [e, Fin.tail] using hall j.succ
  calc
    (𝔼 q ∈ Fintype.piFinset S, F q) =
        𝔼 p ∈ S 0 ×ˢ Fintype.piFinset (Fin.tail S), F (e p) := by
          symm
          exact Finset.expect_equiv e hmem (fun _ _ => rfl)
    _ = 𝔼 z ∈ S 0, 𝔼 q ∈ Fintype.piFinset (Fin.tail S),
          F (Fin.cons z q) := by
          rw [Finset.expect_product]
          rfl

/-- The coordinate sets attached to the positions of a list. -/
def listTupleSets (A : α → Finset β) (xs : List α) :
    Fin xs.length → Finset β := fun i => A (xs.get i)

/-- Apply a tuple of choices, from left to right, to an initial assignment. -/
def applyTuple : (xs : List α) → (α → β) → (Fin xs.length → β) → α → β
  | [], f, _ => f
  | _x :: xs, f, q =>
      applyTuple xs (Function.update f _x (q 0)) (Fin.tail q)

omit [DecidableEq β] in
theorem coordinateAverage_eq_tupleAverage (A : α → Finset β)
    (xs : List α) (f : α → β) (payoff : (α → β) → ℝ) :
    coordinateAverage A xs f payoff =
      𝔼 q ∈ Fintype.piFinset (listTupleSets A xs),
        payoff (applyTuple xs f q) := by
  induction xs generalizing f with
  | nil => simp [applyTuple]
  | cons x xs ih =>
      rw [coordinateAverage_cons]
      simp_rw [ih]
      symm
      calc
        (𝔼 q ∈ Fintype.piFinset (listTupleSets A (x :: xs)),
            payoff (applyTuple (x :: xs) f q)) =
            𝔼 z ∈ listTupleSets A (x :: xs) 0,
              𝔼 q ∈ Fintype.piFinset (Fin.tail (listTupleSets A (x :: xs))),
                payoff (applyTuple (x :: xs) f (Fin.cons z q)) :=
          expect_piFinset_cons (listTupleSets A (x :: xs)) _
        _ = 𝔼 z ∈ A x,
              𝔼 q ∈ Fintype.piFinset (listTupleSets A xs),
                payoff (applyTuple xs (Function.update f x z) q) := by
          apply Finset.expect_congr
          · rfl
          · intro z hz
            apply Finset.expect_congr
            · congr 1
            · intro q hq
              simp [applyTuple]

omit [DecidableEq β] in
theorem applyTuple_eq_of_not_mem (Axs : List α) (f : α → β)
    (q : Fin Axs.length → β) {a : α} (ha : a ∉ Axs) :
    applyTuple Axs f q a = f a := by
  induction Axs generalizing f with
  | nil => rfl
  | cons x xs ih =>
      simp only [applyTuple]
      have hsplit : a ≠ x ∧ a ∉ xs := by simpa using ha
      rw [ih (Function.update f x (q 0)) (Fin.tail q) hsplit.2]
      have hax : a ≠ x := hsplit.1
      simp [Function.update, hax]

omit [DecidableEq β] in
theorem applyTuple_get {xs : List α} (hxs : xs.Nodup)
    (f : α → β) (q : Fin xs.length → β) (i : Fin xs.length) :
    applyTuple xs f q (xs.get i) = q i := by
  induction xs generalizing f with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
      obtain ⟨hx, htail⟩ := List.nodup_cons.mp hxs
      refine Fin.cases ?_ (fun j => ?_) i
      · change applyTuple xs (Function.update f x (q 0)) (Fin.tail q) x = q 0
        rw [applyTuple_eq_of_not_mem xs (Function.update f x (q 0)) (Fin.tail q) hx]
        simp
      · change applyTuple xs (Function.update f x (q 0)) (Fin.tail q) (xs.get j) = q j.succ
        simpa [Fin.tail] using
          ih htail (Function.update f x (q 0)) (Fin.tail q) j

omit [DecidableEq β] in
/-- A no-duplicate list whose members are exactly `S` realizes the product
average indexed by the subtype `S`.  Outside `S` the initial assignment is
left unchanged. -/
theorem coordinateAverage_eq_familyAverage_on
    (A : α → Finset β) (S : Finset α) (xs : List α) (hxs : xs.Nodup)
    (hmem : ∀ a : α, a ∈ xs ↔ a ∈ S)
    (f : α → β) (payoff : (α → β) → ℝ) :
    coordinateAverage A xs f payoff =
      𝔼 g ∈ FiniteDefect.familyTuples (fun a : S => A a),
        payoff (fun a => if ha : a ∈ S then g ⟨a, ha⟩ else f a) := by
  rw [coordinateAverage_eq_tupleAverage]
  let es : {a // a ∈ xs} ≃ S :=
    { toFun := fun a => ⟨a, (hmem a).mp a.property⟩
      invFun := fun a => ⟨a, (hmem a).mpr a.property⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun a => Subtype.ext rfl }
  let e : Fin xs.length ≃ S := (hxs.getEquiv xs).trans es
  let E : (Fin xs.length → β) ≃ (S → β) :=
    Equiv.piCongrLeft (fun _ : S => β) e
  apply Finset.expect_equiv E
  · intro q
    rw [Fintype.mem_piFinset]
    rw [FiniteDefect.mem_familyTuples (fun a : S => A a) (E q)]
    constructor
    · intro h a
      have hi := h (e.symm a)
      rw [show E q a = q (e.symm a) by
        simpa only [e.apply_symm_apply] using
          (Equiv.piCongrLeft_apply_apply (fun _ : S => β) e q (e.symm a))]
      simpa [e, es, listTupleSets] using hi
    · intro h i
      have hi := h (e i)
      rw [show E q (e i) = q i by
        exact Equiv.piCongrLeft_apply_apply (fun _ : S => β) e q i] at hi
      simpa [e, es, listTupleSets] using hi
  · intro q hq
    congr 1
    funext a
    by_cases ha : a ∈ S
    · let i : Fin xs.length := e.symm ⟨a, ha⟩
      have hget : xs.get i = a := by
        have he := e.apply_symm_apply ⟨a, ha⟩
        exact congrArg Subtype.val he
      calc
        applyTuple xs f q a = applyTuple xs f q (xs.get i) :=
          congrArg (applyTuple xs f q) hget.symm
        _ = q i := applyTuple_get hxs f q i
        _ = E q ⟨a, ha⟩ := by
          have he : e i = ⟨a, ha⟩ := e.apply_symm_apply ⟨a, ha⟩
          rw [← he]
          exact (Equiv.piCongrLeft_apply_apply (fun _ : S => β) e q i).symm
        _ = (if ha' : a ∈ S then E q ⟨a, ha'⟩ else f a) := by
          simp [ha]
    · have hnot : a ∉ xs := fun h => ha ((hmem a).mp h)
      rw [applyTuple_eq_of_not_mem xs f q hnot]
      simp [ha]

omit [DecidableEq β] in
/-- Independent-coordinate averages do not depend on the order of a
duplicate-free enumeration. -/
theorem coordinateAverage_eq_of_nodup_same_mem
    (A : α → Finset β) (xs ys : List α) (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmem : ∀ a : α, a ∈ xs ↔ a ∈ ys)
    (f : α → β) (payoff : (α → β) → ℝ) :
    coordinateAverage A xs f payoff = coordinateAverage A ys f payoff := by
  let S := xs.toFinset
  have hxsS : ∀ a : α, a ∈ xs ↔ a ∈ S := by simp [S]
  have hysS : ∀ a : α, a ∈ ys ↔ a ∈ S := by
    intro a
    rw [← hmem]
    simp [S]
  rw [coordinateAverage_eq_familyAverage_on A S xs hxs hxsS f payoff]
  rw [coordinateAverage_eq_familyAverage_on A S ys hys hysS f payoff]

end Process

end

/-! ### Upstream module `ErdosProblems/Erdos163/HostTools.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite averaging tools for the host-preparation argument

This file collects the normalization and simultaneous-selection facts used
in the dependent-random-choice construction of the monochromatic host.
They are stated for literal finite averages, so every later probabilistic
choice is reduced to a deterministic element of a finite set.
-/

open scoped BigOperators
open _root_.Finset

namespace HostTools

variable {α : Type u} [Fintype α]

theorem expect_const_mul {Ω : Type v}
    (S : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    (𝔼 x ∈ S, c * f x) = c * (𝔼 x ∈ S, f x) := by
  simp only [Finset.expect_eq_sum_div_card, ← Finset.mul_sum]
  ring

/-- The raw sum underlying `FiniteDefect.moment`. -/
noncomputable def rawFamilyMoment
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (A : ι → Finset α) (T : Finset α) : ℝ :=
  ∑ q ∈ FiniteDefect.familyTuples A,
    FiniteDefect.defectPower G θ q T s

/-- Exact conversion between a raw defect sum and the normalized family
moment.  The formula also covers empty products and empty coordinate sets. -/
theorem rawFamilyMoment_eq_card_mul_moment
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (A : ι → Finset α) (T : Finset α) :
    rawFamilyMoment G θ s A T =
      ((FiniteDefect.familyTuples A).card : ℝ) *
        FiniteDefect.familyMoment G θ s A T := by
  classical
  unfold rawFamilyMoment FiniteDefect.familyMoment
  rw [Finset.expect_eq_sum_div_card]
  by_cases hcard : (FiniteDefect.familyTuples A).card = 0
  · have hempty : FiniteDefect.familyTuples A = ∅ := Finset.card_eq_zero.mp hcard
    simp [hempty]
  · have hcast : ((FiniteDefect.familyTuples A).card : ℝ) ≠ 0 := by
      exact_mod_cast hcard
    field_simp

/-- Restricting coordinate sets can only decrease the unnormalized defect
sum. -/
theorem rawFamilyMoment_mono_coordinates
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) {A B : ι → Finset α}
    (hAB : ∀ i, A i ⊆ B i) (T : Finset α) :
    rawFamilyMoment G θ s A T ≤ rawFamilyMoment G θ s B T := by
  classical
  unfold rawFamilyMoment
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [FiniteDefect.mem_familyTuples] at hq ⊢
    exact fun i => hAB i (hq i)
  · intro q hq hnot
    exact FiniteDefect.defectPower_nonneg G θ q T s

/-- A normalized coordinate-restriction estimate.  It is deliberately
written with the literal product cardinalities; later applications discharge
the denominator bounds separately. -/
theorem familyMoment_le_of_coordinate_subset
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) {A B : ι → Finset α}
    (hAB : ∀ i, A i ⊆ B i)
    (hA : (FiniteDefect.familyTuples A).Nonempty)
    (T : Finset α) :
    FiniteDefect.familyMoment G θ s A T ≤
      ((FiniteDefect.familyTuples B).card : ℝ) /
          (FiniteDefect.familyTuples A).card *
        FiniteDefect.familyMoment G θ s B T := by
  classical
  have hAcard : (0 : ℝ) < (FiniteDefect.familyTuples A).card := by
    exact_mod_cast hA.card_pos
  have hraw := rawFamilyMoment_mono_coordinates G θ s hAB T
  rw [rawFamilyMoment_eq_card_mul_moment,
    rawFamilyMoment_eq_card_mul_moment] at hraw
  rw [show
    ((FiniteDefect.familyTuples B).card : ℝ) /
          (FiniteDefect.familyTuples A).card *
        FiniteDefect.familyMoment G θ s B T =
      (((FiniteDefect.familyTuples B).card : ℝ) *
        FiniteDefect.familyMoment G θ s B T) /
          (FiniteDefect.familyTuples A).card by ring]
  apply (le_div_iff₀ hAcard).2
  calc
    FiniteDefect.familyMoment G θ s A T *
          (FiniteDefect.familyTuples A).card =
        ((FiniteDefect.familyTuples A).card : ℝ) *
          FiniteDefect.familyMoment G θ s A T := by ring
    _ ≤ ((FiniteDefect.familyTuples B).card : ℝ) *
          FiniteDefect.familyMoment G θ s B T := hraw
    _ = ((FiniteDefect.familyTuples B).card : ℝ) *
          FiniteDefect.familyMoment G θ s B T := rfl

/-- Uniform specialization of coordinate restriction.  If the ambient
coordinate set is at most `K` times as large as the restricted set, the
normalization loss in `D` coordinates is at most `K^D`. -/
theorem moment_le_pow_mul_of_subset
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ s D K : ℕ) {U B : Finset α} (hU : U.Nonempty)
    (hUB : U ⊆ B) (hcard : B.card ≤ K * U.card) (T : Finset α) :
    FiniteDefect.moment G θ s (fun _ : Fin D => U) T ≤
      (K : ℝ) ^ D *
        FiniteDefect.moment G θ s (fun _ : Fin D => B) T := by
  classical
  have htuples : (FiniteDefect.familyTuples
      (fun _ : Fin D => U)).Nonempty := by
    obtain ⟨u, hu⟩ := hU
    refine ⟨fun _ => u, ?_⟩
    simpa using fun _ => hu
  have hbase := familyMoment_le_of_coordinate_subset G θ s
    (A := fun _ : Fin D => U) (B := fun _ : Fin D => B)
    (fun _ => hUB) htuples T
  rw [FiniteDefect.familyMoment_fin, FiniteDefect.familyMoment_fin] at hbase
  simp only [FiniteDefect.card_familyTuples, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow] at hbase
  have hUpow : (0 : ℝ) < (U.card : ℝ) ^ D := by
    exact pow_pos (by exact_mod_cast hU.card_pos) D
  have hpowNat : B.card ^ D ≤ (K * U.card) ^ D :=
    Nat.pow_le_pow_left hcard D
  have hpowCast : (B.card : ℝ) ^ D ≤
      ((K * U.card : ℕ) : ℝ) ^ D := by
    exact_mod_cast hpowNat
  have hpow : (B.card : ℝ) ^ D ≤
      (K : ℝ) ^ D * (U.card : ℝ) ^ D := by
    simpa [Nat.cast_mul, mul_pow] using hpowCast
  have hratio : (B.card : ℝ) ^ D / (U.card : ℝ) ^ D ≤ (K : ℝ) ^ D := by
    exact (div_le_iff₀ hUpow).2 (by simpa [mul_comm] using hpow)
  exact hbase.trans (mul_le_mul_of_nonneg_right hratio
    (FiniteDefect.moment_nonneg G θ s (fun _ : Fin D => B) T))

/-- Coordinatewise version of `moment_le_pow_mul_of_subset` for a product
indexed by an arbitrary finite type. -/
theorem familyMoment_le_pow_mul_of_subset
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s K : ℕ) {A B : ι → Finset α}
    (hA : ∀ i, (A i).Nonempty) (hAB : ∀ i, A i ⊆ B i)
    (hcard : ∀ i, (B i).card ≤ K * (A i).card) (T : Finset α) :
    FiniteDefect.familyMoment G θ s A T ≤
      (K : ℝ) ^ Fintype.card ι *
        FiniteDefect.familyMoment G θ s B T := by
  classical
  have htuples : (FiniteDefect.familyTuples A).Nonempty := by
    refine ⟨fun i => (hA i).choose, ?_⟩
    rw [FiniteDefect.mem_familyTuples]
    intro i
    exact (hA i).choose_spec
  have hbase := familyMoment_le_of_coordinate_subset G θ s hAB htuples T
  have hprodNat : (∏ i, (B i).card) ≤
      ∏ i, (K * (A i).card) := Finset.prod_le_prod' fun i _ => hcard i
  have hprodRight : (∏ i, (K * (A i).card)) =
      K ^ Fintype.card ι * ∏ i, (A i).card := by
    simp [Finset.prod_mul_distrib]
  rw [hprodRight] at hprodNat
  have hAprod : (0 : ℝ) < (∏ i, (A i).card : ℕ) := by
    exact_mod_cast Finset.prod_pos fun i _ => (hA i).card_pos
  have hprodCast : ((∏ i, (B i).card : ℕ) : ℝ) ≤
      ((K ^ Fintype.card ι * ∏ i, (A i).card : ℕ) : ℝ) := by
    exact_mod_cast hprodNat
  have hprod : ((∏ i, (B i).card : ℕ) : ℝ) ≤
      (K : ℝ) ^ Fintype.card ι * ((∏ i, (A i).card : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hprodCast
  have hratio : ((∏ i, (B i).card : ℕ) : ℝ) /
      ((∏ i, (A i).card : ℕ) : ℝ) ≤ (K : ℝ) ^ Fintype.card ι := by
    exact (div_le_iff₀ hAprod).2 (by simpa [mul_comm] using hprod)
  rw [FiniteDefect.card_familyTuples, FiniteDefect.card_familyTuples] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_right hratio
    (FiniteDefect.familyMoment_nonneg G θ s B T))

/-- Increasing the target set can only decrease each finite defect and hence
the whole family moment. -/
theorem familyMoment_mono_target
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (A : ι → Finset α) {T U : Finset α} (hTU : T ⊆ U) :
    FiniteDefect.familyMoment G θ s A U ≤
      FiniteDefect.familyMoment G θ s A T := by
  classical
  unfold FiniteDefect.familyMoment Finset.expect
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro q hq
  exact FiniteDefect.defectPower_mono_coordinates_target G q q id rfl hTU

/-! ## Adding an independently sampled block of coordinates -/

def appendTupleSets {D t : ℕ} (B A : Finset α) :
    Fin (D + t) → Finset α :=
  Fin.append (fun _ : Fin D => B) (fun _ : Fin t => A)

def appendEquiv (D t : ℕ) :
    (Fin D → α) × (Fin t → α) ≃ (Fin (D + t) → α) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd t i), fun j => z (Fin.natAdd D j))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

omit [Fintype α] in
theorem commonNeighbors_commonNeighbors_eq_append
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {D t : ℕ} (q : Fin D → α) (x : Fin t → α) (T : Finset α) :
    FiniteDefect.commonNeighbors G q
        (FiniteDefect.commonNeighbors G x T) =
      FiniteDefect.commonNeighbors G (Fin.append q x) T := by
  classical
  ext z
  simp only [FiniteDefect.commonNeighbors, Defect.mem_commonNeighbors]
  constructor
  · rintro ⟨⟨hzT, hx⟩, hq⟩
    refine ⟨hzT, ?_⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hq j
    · simpa using hx j
  · rintro ⟨hzT, hall⟩
    refine ⟨⟨hzT, ?_⟩, ?_⟩
    · intro j
      simpa using hall (Fin.natAdd D j)
    · intro j
      simpa using hall (Fin.castAdd t j)

/-- Proposition 5.2 in the finite notation used here: averaging a defect
moment after intersecting the target with the common neighborhood of an
independent sample is exactly the moment obtained by appending that sample
to the defect tuple. -/
theorem expect_moment_commonNeighbors
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (A B T : Finset α) (D t θ s : ℕ) :
    (𝔼 x ∈ FiniteDefect.samples t A,
        FiniteDefect.moment G θ s (fun _ : Fin D => B)
          (FiniteDefect.commonNeighbors G x T)) =
      FiniteDefect.moment G θ s (appendTupleSets (D := D) (t := t) B A) T := by
  classical
  unfold FiniteDefect.moment FiniteDefect.samples FiniteDefect.tuples
  rw [Finset.expect_comm]
  let e : (Fin D → α) × (Fin t → α) ≃ (Fin (D + t) → α) :=
    appendEquiv D t
  calc
    (𝔼 q ∈ Fintype.piFinset (fun _ : Fin D => B),
        𝔼 x ∈ Fintype.piFinset (fun _ : Fin t => A),
          FiniteDefect.defectPower G θ q
            (FiniteDefect.commonNeighbors G x T) s) =
        𝔼 p ∈ (Fintype.piFinset (fun _ : Fin D => B)) ×ˢ
            (Fintype.piFinset (fun _ : Fin t => A)),
          FiniteDefect.defectPower G θ p.1
            (FiniteDefect.commonNeighbors G p.2 T) s := by
              rw [Finset.expect_product]
    _ = 𝔼 z ∈ Fintype.piFinset (appendTupleSets (D := D) (t := t) B A),
          FiniteDefect.defectPower G θ z T s := by
      apply Finset.expect_equiv e
      · intro p
        simp only [Finset.mem_product, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hp, hx⟩ i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · rw [show e p = Fin.append p.1 p.2 from rfl,
              Fin.append_left]
            simpa [appendTupleSets] using hp j
          · rw [show e p = Fin.append p.1 p.2 from rfl,
              Fin.append_right]
            simpa [appendTupleSets] using hx j
        · intro hall
          constructor
          · intro j
            have h := hall (Fin.castAdd t j)
            rw [show e p = Fin.append p.1 p.2 from rfl,
              Fin.append_left] at h
            simpa [appendTupleSets] using h
          · intro j
            have h := hall (Fin.natAdd D j)
            rw [show e p = Fin.append p.1 p.2 from rfl,
              Fin.append_right] at h
            simpa [appendTupleSets] using h
      · intro p hp
        have hcn := commonNeighbors_commonNeighbors_eq_append G p.1 p.2 T
        unfold FiniteDefect.defectPower FiniteDefect.defect
        simp only
        rw [hcn]
        rfl

theorem defectPower_zero_eq_indicator_lt
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] (q : ι → α) (T : Finset α) (θ : ℕ) :
    FiniteDefect.defectPower G θ q T 0 =
      DRC.indicator ((FiniteDefect.commonNeighbors G q T).card < θ) := by
  classical
  by_cases hsmall : (FiniteDefect.commonNeighbors G q T).card < θ
  · rw [DRC.indicator_true hsmall]
    have hdef : FiniteDefect.defect G θ q T ≠ 0 := by
      intro hzero
      have hnonneg := FiniteDefect.defect_nonneg G θ q T
      unfold FiniteDefect.defect at hzero
      simp only [Nat.not_le_of_lt hsmall, if_false] at hzero
      by_cases hcard : (FiniteDefect.commonNeighbors G q T).card = 0
      · simp [hcard, Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hsmall)] at hzero
        have : (0 : ℝ) < Fintype.card α + 1 := by positivity
        linarith
      · have hθ : 0 < θ := (Nat.pos_of_ne_zero hcard).trans hsmall
        have : (0 : ℝ) < (θ : ℝ) /
            (FiniteDefect.commonNeighbors G q T).card := by positivity
        simp [hcard] at hzero
        linarith
    simp [FiniteDefect.defectPower, hdef]
  · have hlarge : θ ≤ (FiniteDefect.commonNeighbors G q T).card :=
      Nat.le_of_not_gt hsmall
    rw [DRC.indicator_false hsmall,
      FiniteDefect.defectPower,
      if_pos (FiniteDefect.defect_eq_zero_of_threshold_le G hlarge)]

theorem moment_zero_eq_expect_indicator
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (A T : Finset α) (D θ : ℕ) :
    FiniteDefect.moment G θ 0 (fun _ : Fin D => A) T =
      𝔼 q ∈ FiniteDefect.samples D A,
        DRC.indicator ((FiniteDefect.commonNeighbors G q T).card < θ) := by
  classical
  unfold FiniteDefect.moment FiniteDefect.samples FiniteDefect.tuples
  apply Finset.expect_congr rfl
  intro q hq
  exact defectPower_zero_eq_indicator_lt G q T θ

/-- Adding independent coordinates can only increase a defect moment on
average. -/
theorem moment_mono_dimension
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {A : Finset α} (hA : A.Nonempty) (T : Finset α)
    (θ s : ℕ) {d e : ℕ} (hde : d ≤ e) :
    FiniteDefect.moment G θ s (fun _ : Fin d => A) T ≤
      FiniteDefect.moment G θ s (fun _ : Fin e => A) T := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  have hsamples : (FiniteDefect.samples k A).Nonempty := DRC.samples_nonempty k hA
  have hpoint : ∀ x ∈ FiniteDefect.samples k A,
      FiniteDefect.moment G θ s (fun _ : Fin d => A) T ≤
        FiniteDefect.moment G θ s (fun _ : Fin d => A)
          (FiniteDefect.commonNeighbors G x T) := by
    intro x hx
    rw [← FiniteDefect.familyMoment_fin, ← FiniteDefect.familyMoment_fin]
    exact familyMoment_mono_target G θ s (fun _ : Fin d => A)
      (Defect.commonNeighbors_subset_target G x T)
  have havg : FiniteDefect.moment G θ s (fun _ : Fin d => A) T ≤
      𝔼 x ∈ FiniteDefect.samples k A,
        FiniteDefect.moment G θ s (fun _ : Fin d => A)
          (FiniteDefect.commonNeighbors G x T) :=
    Finset.le_expect hsamples hpoint
  rw [expect_moment_commonNeighbors G A A T d k θ s] at havg
  have hsets : appendTupleSets (D := d) (t := k) A A =
      (fun _ : Fin (d + k) => A) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [appendTupleSets]
  rw [hsets] at havg
  exact havg

/-- Simultaneously restricting the sampling set and dropping coordinates
costs at most the corresponding cardinality-ratio power. -/
theorem moment_subsample_dimension_le
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {A B : Finset α} (hA : A.Nonempty) (hAB : A ⊆ B)
    (θ s K : ℕ) {d e : ℕ} (hde : d ≤ e)
    (hcard : B.card ≤ K * A.card) (T : Finset α) :
    FiniteDefect.moment G θ s (fun _ : Fin d => A) T ≤
      (K : ℝ) ^ d *
        FiniteDefect.moment G θ s (fun _ : Fin e => B) T := by
  exact (moment_le_pow_mul_of_subset G θ s d K hA hAB hcard T).trans
    (mul_le_mul_of_nonneg_left
      (moment_mono_dimension G (hA.mono hAB) T θ s hde)
      (pow_nonneg (by positivity) d))

/-- Convert a strict raw-sum estimate into a normalized moment estimate once
the selected coordinate set meets its cardinal reserve. -/
theorem moment_lt_of_raw_lt_reserve
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ s D reserve : ℕ) {U T : Finset α} {a : ℝ}
    (hreserve : 0 < reserve) (hcard : reserve ≤ U.card) (ha : 0 ≤ a)
    (hraw : DRC.rawMoment G θ s D U T < (reserve : ℝ) ^ D * a) :
    FiniteDefect.moment G θ s (fun _ : Fin D => U) T < a := by
  rw [DRC.rawMoment_eq_card_pow_mul_moment] at hraw
  have hUpow : (0 : ℝ) < (U.card : ℝ) ^ D := by
    exact pow_pos (by exact_mod_cast hreserve.trans_le hcard) D
  have hpow : (reserve : ℝ) ^ D ≤ (U.card : ℝ) ^ D := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) D
  have hscaled : (reserve : ℝ) ^ D * a ≤ (U.card : ℝ) ^ D * a :=
    mul_le_mul_of_nonneg_right hpow ha
  exact (lt_of_mul_lt_mul_left (hraw.trans_le hscaled) hUpow.le)

theorem rawMoment_mono_coordinates
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (θ s D : ℕ) {U B : Finset α} (hUB : U ⊆ B) (T : Finset α) :
    DRC.rawMoment G θ s D U T ≤ DRC.rawMoment G θ s D B T := by
  classical
  unfold DRC.rawMoment
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [FiniteDefect.mem_tuples] at hq ⊢
    exact fun i => hUB (hq i)
  · intro q hq hnot
    exact FiniteDefect.defectPower_nonneg G θ q T s

end HostTools
end

/-! ### Upstream module `ErdosProblems/Erdos163/HostNested.lean` -/

/-!
# Same-colour nested dependent random choice

The all-direction host lemma starts from a nested chain in one of the two
colours.  This file proves the one-step density and DRC facts with explicit
finite cardinalities.  A fixed lower cardinality reserve is carried through
the iteration, avoiding floors and asymptotic notation.
-/

namespace HostNested

variable {α : Type u} [Fintype α] [DecidableEq α]

def colorGraph (G : SimpleGraph α) : Bool → SimpleGraph α
  | false => G
  | true => Gᶜ

instance colorGraph_decidableAdj (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : Bool) : DecidableRel (colorGraph G c).Adj := by
  cases c <;> simp only [colorGraph] <;> infer_instance

omit [DecidableEq α] [Fintype α] in
@[simp] theorem colorGraph_false (G : SimpleGraph α) : colorGraph G false = G := rfl

omit [DecidableEq α] [Fintype α] in
@[simp] theorem colorGraph_true (G : SimpleGraph α) : colorGraph G true = Gᶜ := rfl

omit [Fintype α] in
theorem neighborFilters_card_add
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) {y : α} (hy : y ∈ S) :
    (S.filter fun z => G.Adj z y).card +
        (S.filter fun z => Gᶜ.Adj z y).card = S.card - 1 := by
  classical
  let R := S.filter fun z => G.Adj z y
  let B := S.filter fun z => Gᶜ.Adj z y
  have hdis : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro z hzR hzB
    have hr : G.Adj z y := (Finset.mem_filter.mp hzR).2
    have hb : Gᶜ.Adj z y := (Finset.mem_filter.mp hzB).2
    simp [SimpleGraph.compl_adj, hr] at hb
  have hunion : R ∪ B = S.erase y := by
    ext z
    simp only [R, B, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hzS, hz⟩ | ⟨hzS, hz⟩)
      · exact ⟨G.ne_of_adj hz, hzS⟩
      · exact ⟨by
          simpa [SimpleGraph.compl_adj] using Gᶜ.ne_of_adj hz, hzS⟩
    · rintro ⟨hzy, hzS⟩
      by_cases hz : G.Adj z y
      · exact Or.inl ⟨hzS, hz⟩
      · exact Or.inr ⟨hzS, by simp [SimpleGraph.compl_adj, hzy, hz]⟩
  calc
    (S.filter fun z => G.Adj z y).card +
          (S.filter fun z => Gᶜ.Adj z y).card = (R ∪ B).card := by
      simpa [R, B] using (Finset.card_union_of_disjoint hdis).symm
    _ = (S.erase y).card := congrArg Finset.card hunion
    _ = S.card - 1 := Finset.card_erase_of_mem hy

omit [Fintype α] in
theorem edgeMass_add_compl
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) :
    DRC.edgeMass G S S + DRC.edgeMass Gᶜ S S = S.card * (S.card - 1) := by
  classical
  unfold DRC.edgeMass
  calc
    (∑ y ∈ S, (S.filter fun z => G.Adj z y).card) +
          ∑ y ∈ S, (S.filter fun z => Gᶜ.Adj z y).card =
        ∑ y ∈ S, ((S.filter fun z => G.Adj z y).card +
          (S.filter fun z => Gᶜ.Adj z y).card) := by
            rw [Finset.sum_add_distrib]
    _ = ∑ _y ∈ S, (S.card - 1) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact neighborFilters_card_add G S hy
    _ = S.card * (S.card - 1) := by simp

omit [Fintype α] in
/-- On a set of at least two vertices, one colour has oriented edge density
at least `1/4`.  The slack from `1/2` absorbs the missing diagonal. -/
theorem exists_color_density_quarter
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {S : Finset α} (hS : 2 ≤ S.card) :
    ∃ c : Bool,
      (1 / 4 : ℝ) * S.card * S.card ≤
        DRC.edgeMass (colorGraph G c) S S := by
  classical
  have htotal := edgeMass_add_compl G S
  have hquad : S.card * S.card ≤ 2 * (S.card * (S.card - 1)) := by
    calc
      S.card * S.card ≤ S.card * (2 * (S.card - 1)) := by
        gcongr
        omega
      _ = 2 * (S.card * (S.card - 1)) := by ring
  by_cases hred : S.card * (S.card - 1) ≤ 2 * DRC.edgeMass G S S
  · refine ⟨false, ?_⟩
    simp only [colorGraph_false]
    have hnat : S.card * S.card ≤ 4 * DRC.edgeMass G S S :=
      hquad.trans (by omega)
    rw [show (1 / 4 : ℝ) * S.card * S.card =
      (S.card : ℝ) * S.card / 4 by ring]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by
      have : ((S.card * S.card : ℕ) : ℝ) ≤
          ((4 * DRC.edgeMass G S S : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, mul_comm] using this)
  · refine ⟨true, ?_⟩
    simp only [colorGraph_true]
    have hblue : S.card * (S.card - 1) ≤ 2 * DRC.edgeMass Gᶜ S S := by
      omega
    have hnat : S.card * S.card ≤ 4 * DRC.edgeMass Gᶜ S S :=
      hquad.trans (by omega)
    rw [show (1 / 4 : ℝ) * S.card * S.card =
      (S.card : ℝ) * S.card / 4 by ring]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by
      have : ((S.card * S.card : ℕ) : ℝ) ≤
          ((4 * DRC.edgeMass Gᶜ S S : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, mul_comm] using this)

def reserveFactor (t : ℕ) : ℕ := 2 * 4 ^ t

theorem reserveFactor_pos (t : ℕ) : 0 < reserveFactor t := by
  simp [reserveFactor]

/-- One same-colour DRC step, with a caller-supplied integral reserve `τ`.
The factor `2*4^t` is intentionally wasteful but makes the `D`-th-power size
selection immediate for every positive `D`. -/
theorem exists_color_drc_step
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {S : Finset α} (hS : S.Nonempty)
    {θ s D t τ : ℕ} (hD : 0 < D) (ht : 0 < t) (hst : s ≤ t)
    (hτ : 0 < τ)
    (hcard : reserveFactor t * τ ≤ S.card)
    {η : ℝ} (hη : 0 < η)
    (hθ : (θ : ℝ) ≤ η * (1 / 4 : ℝ) ^ D * τ) :
    ∃ c : Bool, ∃ U : Finset α,
      U ⊆ S ∧ τ ≤ U.card ∧
      FiniteDefect.moment (colorGraph G c) θ s
        (fun _ : Fin D => U) S ≤ 2 * η ^ t := by
  classical
  have hScard : 2 ≤ S.card := by
    have hfactor : 2 ≤ reserveFactor t := by
      unfold reserveFactor
      have hp : 1 ≤ 4 ^ t := by simpa using Nat.one_le_pow' t 3
      omega
    have : 2 * τ ≤ reserveFactor t * τ := Nat.mul_le_mul_right τ hfactor
    omega
  obtain ⟨c, hdensity⟩ := exists_color_density_quarter G hScard
  have hθS : (θ : ℝ) ≤ η * (1 / 4 : ℝ) ^ D * S.card := by
    have hτS : τ ≤ S.card := by
      exact (Nat.le_mul_of_pos_left τ (reserveFactor_pos t)).trans hcard
    exact hθ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hτS) (by positivity))
  have hτpow : (τ : ℝ) ^ D ≤
      ((((1 / 4 : ℝ) ^ t) * S.card) ^ D) / 2 := by
    have hbase : (2 : ℝ) * τ ≤ (1 / 4 : ℝ) ^ t * S.card := by
      have hc : reserveFactor t * τ ≤ S.card := hcard
      rw [reserveFactor] at hc
      have hcR : ((2 * 4 ^ t * τ : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at hcR
      have hinv : (1 / 4 : ℝ) ^ t * (4 : ℝ) ^ t = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (2 : ℝ) * τ = (1 / 4 : ℝ) ^ t * (2 * 4 ^ t * τ) := by
          calc
            (2 : ℝ) * τ = 2 * 1 * τ := by ring
            _ = 2 * ((1 / 4 : ℝ) ^ t * (4 : ℝ) ^ t) * τ := by rw [hinv]
            _ = (1 / 4 : ℝ) ^ t * (2 * 4 ^ t * τ) := by ring
        _ ≤ (1 / 4 : ℝ) ^ t * S.card :=
          mul_le_mul_of_nonneg_left hcR (by positivity)
    have hnonneg : (0 : ℝ) ≤ 2 * τ := by positivity
    have hpow := pow_le_pow_left₀ hnonneg hbase D
    have htwo : (2 : ℝ) ≤ 2 ^ D := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hD)
    calc
      (τ : ℝ) ^ D ≤ (2 ^ D * (τ : ℝ) ^ D) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        simpa [mul_comm] using mul_le_mul_of_nonneg_right htwo
          (pow_nonneg (by positivity : (0 : ℝ) ≤ τ) D)
      _ = ((2 : ℝ) * τ) ^ D / 2 := by rw [mul_pow]
      _ ≤ ((((1 / 4 : ℝ) ^ t) * S.card) ^ D) / 2 := by
        exact div_le_div_of_nonneg_right hpow (by norm_num)
  obtain ⟨x, hx, hUcard, hmom⟩ :=
    DRC.exists_drc (colorGraph G c) hS hS hD ht hst hη
      (by norm_num : (0 : ℝ) < 1 / 4) hdensity hθS hτpow
  let U := FiniteDefect.commonNeighbors (colorGraph G c) x S
  refine ⟨c, U, ?_, hUcard, hmom⟩
  exact Defect.commonNeighbors_subset_target _ _ _

/-! ## Iterating the step and retaining both colour chains -/

def chainRel (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : Bool) (θ s D : ℕ) (μ : ℝ) (U T : Finset α) : Prop :=
  U ⊆ T ∧
    FiniteDefect.moment (colorGraph G c) θ s
      (fun _ : Fin D => U) T ≤ μ

structure DrcChain (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : Bool) (θ s D τ : ℕ) (μ : ℝ) (current : Finset α) where
  sets : List (Finset α)
  nonempty : sets ≠ []
  current_subset : current ⊆ sets.head nonempty
  linked : sets.IsChain (chainRel G c θ s D μ)
  reserve : ∀ U ∈ sets, τ ≤ U.card

def DrcChain.singleton
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : Bool) (θ s D τ : ℕ) (μ : ℝ) (S : Finset α)
    (hS : τ ≤ S.card) : DrcChain G c θ s D τ μ S where
  sets := [S]
  nonempty := by simp
  current_subset := subset_rfl
  linked := List.isChain_singleton S
  reserve := by
    intro U hU
    simp only [List.mem_singleton] at hU
    subst U
    exact hS

def DrcChain.restrictCurrent
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : Bool) (θ s D τ : ℕ) (μ : ℝ)
    {S U : Finset α} (C : DrcChain G c θ s D τ μ S)
    (hUS : U ⊆ S) : DrcChain G c θ s D τ μ U where
  sets := C.sets
  nonempty := C.nonempty
  current_subset := hUS.trans C.current_subset
  linked := C.linked
  reserve := C.reserve

def DrcChain.extend
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : Bool) (θ s D τ : ℕ) (μ : ℝ)
    {S U : Finset α} (C : DrcChain G c θ s D τ μ S)
    (hU : τ ≤ U.card) (hUS : U ⊆ S)
    (hmom : FiniteDefect.moment (colorGraph G c) θ s
      (fun _ : Fin D => U) S ≤ μ) :
    DrcChain G c θ s D τ μ U where
  sets := U :: C.sets
  nonempty := by simp
  current_subset := by simp
  linked := by
    apply C.linked.cons_of_ne_nil C.nonempty
    refine ⟨hUS.trans C.current_subset, ?_⟩
    rw [← FiniteDefect.familyMoment_fin] at hmom ⊢
    exact (HostTools.familyMoment_mono_target (colorGraph G c) θ s
      (fun _ : Fin D => U) C.current_subset).trans hmom
  reserve := by
    intro V hV
    simp only [List.mem_cons] at hV
    rcases hV with rfl | hV
    · exact hU
    · exact C.reserve V hV

theorem iterate_from
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {S : Finset α} {m θ s D t τ : ℕ}
    (hD : 0 < D) (ht : 0 < t) (hst : s ≤ t) (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η)
    (hθ : (θ : ℝ) ≤ η * (1 / 4 : ℝ) ^ D * τ)
    (hcard : reserveFactor t ^ m * τ ≤ S.card)
    (R : DrcChain G false θ s D τ (2 * η ^ t) S)
    (B : DrcChain G true θ s D τ (2 * η ^ t) S) :
    ∃ U : Finset α,
      ∃ R' : DrcChain G false θ s D τ (2 * η ^ t) U,
      ∃ B' : DrcChain G true θ s D τ (2 * η ^ t) U,
        R'.sets.length + B'.sets.length =
          R.sets.length + B.sets.length + m := by
  induction m generalizing S R B with
  | zero =>
      exact ⟨S, R, B, by simp⟩
  | succ m ih =>
      have hreservePos : 0 < reserveFactor t ^ m * τ :=
        Nat.mul_pos (pow_pos (reserveFactor_pos t) m) hτ
      have hstepCard : reserveFactor t * (reserveFactor t ^ m * τ) ≤ S.card := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hcard
      have hθstep : (θ : ℝ) ≤
          η * (1 / 4 : ℝ) ^ D * ((reserveFactor t ^ m * τ : ℕ) : ℝ) := by
        have hbase : τ ≤ reserveFactor t ^ m * τ := by
          have hp : 1 ≤ reserveFactor t ^ m := by
            exact one_le_pow₀ (Nat.one_le_iff_ne_zero.mpr
              (Nat.ne_of_gt (reserveFactor_pos t)))
          simpa using Nat.mul_le_mul_right τ hp
        exact hθ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hbase)
          (by positivity))
      have hS : S.Nonempty := by
        apply Finset.card_pos.mp
        have : 0 < reserveFactor t * (reserveFactor t ^ m * τ) :=
          Nat.mul_pos (reserveFactor_pos t) hreservePos
        omega
      obtain ⟨c, U, hUS, hUcard, hmom⟩ := exists_color_drc_step G hS hD ht hst
        hreservePos hstepCard hη hθstep
      have hUbase : τ ≤ U.card := by
        exact (Nat.le_mul_of_pos_left τ
          (pow_pos (reserveFactor_pos t) m)).trans hUcard
      cases c with
      | false =>
          let R₁ := R.extend G false θ s D τ (2 * η ^ t) hUbase hUS hmom
          let B₁ := B.restrictCurrent G true θ s D τ (2 * η ^ t) hUS
          obtain ⟨V, R₂, B₂, hlen⟩ := ih hUcard R₁ B₁
          refine ⟨V, R₂, B₂, ?_⟩
          dsimp [R₁, B₁, DrcChain.extend, DrcChain.restrictCurrent] at hlen
          omega
      | true =>
          let R₁ := R.restrictCurrent G false θ s D τ (2 * η ^ t) hUS
          let B₁ := B.extend G true θ s D τ (2 * η ^ t) hUbase hUS hmom
          obtain ⟨V, R₂, B₂, hlen⟩ := ih hUcard R₁ B₁
          refine ⟨V, R₂, B₂, ?_⟩
          dsimp [R₁, B₁, DrcChain.extend, DrcChain.restrictCurrent] at hlen
          omega

theorem isChain_get_succ {X : Type*} {r : X → X → Prop}
    {L : List X} (hL : L.IsChain r) (i : ℕ) (hi : i + 1 < L.length) :
    r L[i] L[i + 1] := by
  rw [List.isChain_iff_getElem] at hL
  exact hL i hi

/-- Qualitative nested same-colour family.  The input reserve is explicit;
all selected sets retain at least `τ` vertices. -/
theorem exists_nested_same_color
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r θ s D t τ : ℕ} (hr : 1 ≤ r)
    (hD : 0 < D) (ht : 0 < t) (hst : s ≤ t) (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η)
    (hθ : (θ : ℝ) ≤ η * (1 / 4 : ℝ) ^ D * τ)
    (hcard : reserveFactor t ^ (2 * (r - 1)) * τ ≤ Fintype.card α) :
    ∃ c : Bool, ∃ A : Fin r → Finset α,
      (∀ i, τ ≤ (A i).card) ∧
      (∀ i : ℕ, ∀ hi : i + 1 < r,
        A ⟨i, (Nat.lt_succ_self i).trans hi⟩ ⊆ A ⟨i + 1, hi⟩) ∧
      (∀ i : ℕ, ∀ hi : i + 1 < r,
        FiniteDefect.moment (colorGraph G c) θ s
          (fun _ : Fin D => A ⟨i, (Nat.lt_succ_self i).trans hi⟩)
          (A ⟨i + 1, hi⟩) ≤ 2 * η ^ t) := by
  classical
  let S : Finset α := Finset.univ
  have hS : τ ≤ S.card := by
    have hp : 1 ≤ reserveFactor t ^ (2 * (r - 1)) := by
      exact one_le_pow₀ (Nat.one_le_iff_ne_zero.mpr
        (Nat.ne_of_gt (reserveFactor_pos t)))
    change τ ≤ Fintype.card α
    nlinarith
  let R := DrcChain.singleton G false θ s D τ (2 * η ^ t) S hS
  let B := DrcChain.singleton G true θ s D τ (2 * η ^ t) S hS
  obtain ⟨U, R', B', hlen⟩ := iterate_from G hD ht hst hτ hη hθ hcard R B
  have hsum : R'.sets.length + B'.sets.length = 2 * r := by
    change R'.sets.length + B'.sets.length = 2 + 2 * (r - 1) at hlen
    omega
  have hlong : r ≤ R'.sets.length ∨ r ≤ B'.sets.length := by omega
  rcases hlong with hR | hB
  · let A : Fin r → Finset α := fun i =>
      R'.sets.get ⟨i.1, i.2.trans_le hR⟩
    refine ⟨false, A, ?_, ?_, ?_⟩
    · intro i
      exact R'.reserve _ (List.get_mem (l := R'.sets) ⟨i.1, i.2.trans_le hR⟩)
    · intro i hi
      exact (isChain_get_succ R'.linked i (by omega)).1
    · intro i hi
      exact (isChain_get_succ R'.linked i (by omega)).2
  · let A : Fin r → Finset α := fun i =>
      B'.sets.get ⟨i.1, i.2.trans_le hB⟩
    refine ⟨true, A, ?_, ?_, ?_⟩
    · intro i
      exact B'.reserve _ (List.get_mem (l := B'.sets) ⟨i.1, i.2.trans_le hB⟩)
    · intro i hi
      exact (isChain_get_succ B'.linked i (by omega)).1
    · intro i hi
      exact (isChain_get_succ B'.linked i (by omega)).2

end HostNested
/-! ### Upstream module `ErdosProblems/Erdos163/HostDirections.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# All-direction host preparation

This file carries out the second dependent-random-choice induction in Lee's
proof.  At a stage `i` a tuple is sampled from the `i`th set, every other set
is intersected with its common neighbourhood, and the `i`th set is fixed.
The elementary definitions and identities below keep that simultaneous
update literal; subsequent lemmas attach the cardinal and defect invariants.
-/

open scoped BigOperators
open _root_.Finset

namespace HostDirections

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Union of all members of a finite family except the indicated one. -/
def unionExcept {r : ℕ} (A : Fin r → Finset α) (j : Fin r) : Finset α :=
  Finset.univ.biUnion fun k => if k = j then ∅ else A k

omit [Fintype α] in
@[simp] theorem mem_unionExcept {r : ℕ} (A : Fin r → Finset α)
    (j : Fin r) (x : α) :
    x ∈ unionExcept A j ↔ ∃ k : Fin r, k ≠ j ∧ x ∈ A k := by
  classical
  simp only [unionExcept, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hx⟩
    by_cases hkj : k = j
    · simp [hkj] at hx
    · exact ⟨k, hkj, by simpa [hkj] using hx⟩
  · rintro ⟨k, hkj, hx⟩
    exact ⟨k, by simpa [hkj] using hx⟩

omit [Fintype α] in
theorem subset_unionExcept {r : ℕ} (A : Fin r → Finset α)
    {j k : Fin r} (hkj : k ≠ j) : A k ⊆ unionExcept A j := by
  intro x hx
  exact mem_unionExcept A j x |>.2 ⟨k, hkj, hx⟩

theorem unionExcept_subset_univ {r : ℕ} (A : Fin r → Finset α)
    (j : Fin r) : unionExcept A j ⊆ Finset.univ := by
  exact Finset.subset_univ _

theorem card_unionExcept_le {r : ℕ} (A : Fin r → Finset α)
    (j : Fin r) : (unionExcept A j).card ≤ Fintype.card α := by
  simpa using Finset.card_le_card (unionExcept_subset_univ A j)

/-- Keep one set and intersect every other set with the common neighbourhood
of the sampled tuple. -/
def intersectOthers (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r) (x : Fin t → α) :
    Fin r → Finset α := fun j =>
  if j = i then A j else FiniteDefect.commonNeighbors G x (A j)

omit [DecidableEq α] [Fintype α] in
@[simp] theorem intersectOthers_self (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r) (x : Fin t → α) :
    intersectOthers G A i x i = A i := by
  simp [intersectOthers]

omit [DecidableEq α] [Fintype α] in
theorem intersectOthers_of_ne (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i j : Fin r) (x : Fin t → α)
    (hji : j ≠ i) :
    intersectOthers G A i x j = FiniteDefect.commonNeighbors G x (A j) := by
  simp [intersectOthers, hji]

omit [DecidableEq α] [Fintype α] in
theorem intersectOthers_subset (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i j : Fin r) (x : Fin t → α) :
    intersectOthers G A i x j ⊆ A j := by
  by_cases hji : j = i
  · subst j
    simp
  · rw [intersectOthers_of_ne G A i j x hji]
    exact Defect.commonNeighbors_subset_target G x (A j)

omit [Fintype α] in
/-- Common neighbourhood distributes over the finite union of all other
parts.  This identifies the raw reverse-direction defect supplied by DRC
with the new union-except product. -/
theorem unionExcept_intersectOthers_self
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r) (x : Fin t → α) :
    unionExcept (intersectOthers G A i x) i =
      FiniteDefect.commonNeighbors G x (unionExcept A i) := by
  classical
  ext z
  simp only [mem_unionExcept, FiniteDefect.commonNeighbors,
    Defect.mem_commonNeighbors]
  constructor
  · rintro ⟨k, hki, hzk⟩
    rw [intersectOthers_of_ne G A i k x hki] at hzk
    change z ∈ Defect.commonNeighbors G x (A k) at hzk
    rw [Defect.mem_commonNeighbors] at hzk
    exact ⟨⟨k, hki, hzk.1⟩, hzk.2⟩
  · rintro ⟨hz, hx⟩
    obtain ⟨k, hki, hzk⟩ := hz
    refine ⟨k, hki, ?_⟩
    rw [intersectOthers_of_ne G A i k x hki,
      FiniteDefect.commonNeighbors, Defect.mem_commonNeighbors]
    exact ⟨hzk, hx⟩

omit [Fintype α] in
theorem unionExcept_mono {r : ℕ} {A B : Fin r → Finset α}
    (hAB : ∀ j, A j ⊆ B j) (i : Fin r) :
    unionExcept A i ⊆ unionExcept B i := by
  intro z hz
  obtain ⟨j, hji, hzj⟩ := (mem_unionExcept A i z).1 hz
  exact (mem_unionExcept B i z).2 ⟨j, hji, hAB j hzj⟩

/-! ## The induction invariant -/

/-- Invariant after the indices `< stage` have been processed.  Future sets
retain the larger reserve `L`; processed sets retain the final reserve `τ`.
The tuple dimension decreases at each stage. -/
structure DirectionState
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (r stage L τ θ s dim : ℕ) (ε : ℝ) where
  sets : Fin r → Finset α
  future_card : ∀ j : Fin r, stage ≤ j.1 → L ≤ (sets j).card
  done_card : ∀ j : Fin r, j.1 < stage → τ ≤ (sets j).card
  future_nested : ∀ j : ℕ, stage ≤ j → ∀ hj : j + 1 < r,
    sets ⟨j, (Nat.lt_succ_self j).trans hj⟩ ⊆ sets ⟨j + 1, hj⟩
  future_moment : ∀ j : ℕ, stage ≤ j → ∀ hj : j + 1 < r,
    FiniteDefect.moment G L 0
      (fun _ : Fin dim => sets ⟨j, (Nat.lt_succ_self j).trans hj⟩)
      (sets ⟨j + 1, hj⟩) ≤ ε
  done_moment : ∀ j : Fin r, j.1 < stage →
    FiniteDefect.moment G θ s
      (fun _ : Fin dim => unionExcept sets j) (sets j) ≤ ε

theorem DirectionState.card_pos_of_future
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r stage L τ θ s dim : ℕ} {ε : ℝ}
    (S : DirectionState G r stage L τ θ s dim ε)
    (hL : 0 < L) (j : Fin r) (hj : stage ≤ j.1) :
    (S.sets j).Nonempty := by
  exact Finset.card_pos.mp (hL.trans_le (S.future_card j hj))

theorem DirectionState.card_pos_of_done
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r stage L τ θ s dim : ℕ} {ε : ℝ}
    (S : DirectionState G r stage L τ θ s dim ε)
    (hτ : 0 < τ) (j : Fin r) (hj : j.1 < stage) :
    (S.sets j).Nonempty := by
  exact Finset.card_pos.mp (hτ.trans_le (S.done_card j hj))

/-- Transitive form of the nesting invariant among unprocessed sets. -/
theorem DirectionState.future_subset
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r stage L τ θ s dim : ℕ} {ε : ℝ}
    (S : DirectionState G r stage L τ θ s dim ε)
    {a b : ℕ} (hstage : stage ≤ a) (hab : a ≤ b) (hb : b < r) :
    S.sets ⟨a, hab.trans_lt hb⟩ ⊆ S.sets ⟨b, hb⟩ := by
  induction b, hab using Nat.le_induction with
  | base => exact subset_rfl
  | succ b hab ih =>
      exact (ih (by omega)).trans (S.future_nested b (hstage.trans hab) hb)

theorem DirectionState.unionExcept_nonempty
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r stage L τ θ s dim : ℕ} {ε : ℝ}
    (S : DirectionState G r stage L τ θ s dim ε)
    (hr : 2 ≤ r) (hL : 0 < L) (hτ : 0 < τ)
    (i : Fin r) : (unionExcept S.sets i).Nonempty := by
  classical
  by_cases hi0 : i.1 = 0
  · let k : Fin r := ⟨1, hr⟩
    have hki : k ≠ i := by
      intro h
      have := congrArg Fin.val h
      simp [k, hi0] at this
    have hkstage : stage ≤ k.1 ∨ k.1 < stage := by omega
    rcases hkstage with hk | hk
    · exact (S.card_pos_of_future G hL k hk).mono
        (subset_unionExcept S.sets hki)
    · exact (S.card_pos_of_done G hτ k hk).mono
        (subset_unionExcept S.sets hki)
  · let k : Fin r := ⟨0, by omega⟩
    have hki : k ≠ i := by
      intro h
      apply hi0
      exact (congrArg Fin.val h).symm
    have hkstage : stage ≤ k.1 ∨ k.1 < stage := by omega
    rcases hkstage with hk | hk
    · exact (S.card_pos_of_future G hL k hk).mono
        (subset_unionExcept S.sets hki)
    · exact (S.card_pos_of_done G hτ k hk).mono
        (subset_unionExcept S.sets hki)

/-- Package one sampled tuple once its cardinal and moment inequalities have
been established.  This lemma is deterministic; the next section obtains
the hypotheses by finite averaging. -/
def DirectionState.next_of_good_sample
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r i L τ θ s dim t : ℕ} {ε ε' : ℝ}
    (S : DirectionState G r i L τ θ s (dim + t) ε)
    (hi : i < r) (hτL : τ ≤ L) (x : Fin t → α)
    (hfutureCard : ∀ j : Fin r, i < j.1 →
      L ≤ (intersectOthers G S.sets ⟨i, hi⟩ x j).card)
    (hdoneCard : ∀ j : Fin r, j.1 < i →
      τ ≤ (intersectOthers G S.sets ⟨i, hi⟩ x j).card)
    (hfutureMoment : ∀ j : ℕ, i + 1 ≤ j → ∀ hj : j + 1 < r,
      FiniteDefect.moment G L 0
        (fun _ : Fin dim =>
          intersectOthers G S.sets ⟨i, hi⟩ x
            ⟨j, (Nat.lt_succ_self j).trans hj⟩)
        (intersectOthers G S.sets ⟨i, hi⟩ x ⟨j + 1, hj⟩) ≤ ε')
    (holdMoment : ∀ j : Fin r, j.1 < i →
      FiniteDefect.moment G θ s
        (fun _ : Fin dim =>
          unionExcept (intersectOthers G S.sets ⟨i, hi⟩ x) j)
        (intersectOthers G S.sets ⟨i, hi⟩ x j) ≤ ε')
    (hnewMoment : FiniteDefect.moment G θ s
      (fun _ : Fin dim =>
        unionExcept (intersectOthers G S.sets ⟨i, hi⟩ x) ⟨i, hi⟩)
      (intersectOthers G S.sets ⟨i, hi⟩ x ⟨i, hi⟩) ≤ ε') :
    DirectionState G r (i + 1) L τ θ s dim ε' := by
  let A := intersectOthers G S.sets ⟨i, hi⟩ x
  refine {
    sets := A
    future_card := ?_
    done_card := ?_
    future_nested := ?_
    future_moment := ?_
    done_moment := ?_ }
  · intro j hj
    exact hfutureCard j (by omega)
  · intro j hj
    by_cases hji : j.1 = i
    · subst i
      rw [show A j = S.sets j by simp [A]]
      exact hτL.trans (S.future_card j (by omega))
    · exact hdoneCard j (by omega)
  · intro j hj hjr
    have hji : (⟨j, (Nat.lt_succ_self j).trans hjr⟩ : Fin r) ≠ ⟨i, hi⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have hsucc : (⟨j + 1, hjr⟩ : Fin r) ≠ ⟨i, hi⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    rw [show A ⟨j, (Nat.lt_succ_self j).trans hjr⟩ =
        FiniteDefect.commonNeighbors G x
          (S.sets ⟨j, (Nat.lt_succ_self j).trans hjr⟩) by
      exact intersectOthers_of_ne G S.sets ⟨i, hi⟩ _ x hji,
      show A ⟨j + 1, hjr⟩ = FiniteDefect.commonNeighbors G x
          (S.sets ⟨j + 1, hjr⟩) by
        exact intersectOthers_of_ne G S.sets ⟨i, hi⟩ _ x hsucc]
    exact Defect.commonNeighbors_mono_target G x
      (S.future_nested j (by omega) hjr)
  · exact hfutureMoment
  · intro j hj
    by_cases hji : j.1 = i
    · have hjeq : j = ⟨i, hi⟩ := Fin.ext hji
      subst j
      exact hnewMoment
    · exact holdMoment j (by omega)

/-! ## A single simultaneous-selection objective -/

noncomputable def cardinalCost
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r)
    (L τ : ℕ) (x : Fin t → α) (j : Fin r) : ℝ :=
  if j = i then 0 else if i.1 < j.1 then
    DRC.indicator ((intersectOthers G A i x j).card < L)
  else DRC.indicator ((intersectOthers G A i x j).card < τ)

noncomputable def futureRawCost
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r)
    (L dim : ℕ) (ε' : ℝ) (x : Fin t → α) (j : Fin r) : ℝ :=
  if h : i.1 < j.1 ∧ j.1 + 1 < r then
    DRC.rawMoment G L 0 dim (intersectOthers G A i x j)
      (intersectOthers G A i x ⟨j.1 + 1, h.2⟩) /
        ((L : ℝ) ^ dim * ε')
  else 0

noncomputable def doneRawCost
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r)
    (θ s dim τ : ℕ) (ε' : ℝ) (x : Fin t → α) (j : Fin r) : ℝ :=
  if j.1 ≤ i.1 then
    DRC.rawMoment G θ s dim
      (unionExcept (intersectOthers G A i x) j)
      (intersectOthers G A i x j) /
        ((τ : ℝ) ^ dim * ε')
  else 0

noncomputable def updateCost
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r)
    (L τ θ s dim : ℕ) (ε' : ℝ) (x : Fin t → α) : ℝ :=
  ∑ j, (cardinalCost G A i L τ x j +
    futureRawCost G A i L dim ε' x j +
    doneRawCost G A i θ s dim τ ε' x j)

omit [DecidableEq α] [Fintype α] in
theorem cardinalCost_nonneg
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r)
    (L τ : ℕ) (x : Fin t → α) (j : Fin r) :
    0 ≤ cardinalCost G A i L τ x j := by
  unfold cardinalCost
  split_ifs
  · exact le_rfl
  · exact DRC.indicator_nonneg _
  · exact DRC.indicator_nonneg _

omit [DecidableEq α] in
theorem futureRawCost_nonneg
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r)
    (L dim : ℕ) {ε' : ℝ} (hε' : 0 < ε')
    (x : Fin t → α) (j : Fin r) :
    0 ≤ futureRawCost G A i L dim ε' x j := by
  unfold futureRawCost
  split_ifs
  · exact div_nonneg (by
      unfold DRC.rawMoment
      exact Finset.sum_nonneg fun q _ =>
        FiniteDefect.defectPower_nonneg G L q _ 0)
      (mul_nonneg (by positivity) hε'.le)
  · exact le_rfl

theorem doneRawCost_nonneg
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r t : ℕ} (A : Fin r → Finset α) (i : Fin r)
    (θ s dim τ : ℕ) {ε' : ℝ} (hε' : 0 < ε')
    (x : Fin t → α) (j : Fin r) :
    0 ≤ doneRawCost G A i θ s dim τ ε' x j := by
  unfold doneRawCost
  split_ifs
  · exact div_nonneg (by
      unfold DRC.rawMoment
      exact Finset.sum_nonneg fun q _ =>
        FiniteDefect.defectPower_nonneg G θ q _ s)
      (mul_nonneg (by positivity) hε'.le)
  · exact le_rfl

theorem expect_cardinalCost_le
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r i L τ s dim t K : ℕ} {ε : ℝ}
    (S : DirectionState G r i L τ τ s (dim + t) ε)
    (hi : i < r) (hτ : 0 < τ) (hτL : τ ≤ L) (hε : 0 ≤ ε)
    (hglobal : Fintype.card α ≤ K * τ) (j : Fin r) :
    (𝔼 x ∈ FiniteDefect.samples t (S.sets ⟨i, hi⟩),
      cardinalCost G S.sets ⟨i, hi⟩ L τ x j) ≤
        (K : ℝ) ^ t * ε := by
  classical
  let ii : Fin r := ⟨i, hi⟩
  by_cases hji : j = ii
  · subst j
    have hrhs : 0 ≤ (K : ℝ) ^ t * ε :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg K) t) hε
    simpa [ii, cardinalCost] using hrhs
  by_cases hfuture : i < j.1
  · have hjpos : 0 < j.1 := by omega
    let p : ℕ := j.1 - 1
    have hp : p + 1 = j.1 := by omega
    have hpi : i ≤ p := by omega
    have hpR : p + 1 < r := by simp [hp]
    let prev : Fin r := ⟨p, (Nat.lt_succ_self p).trans hpR⟩
    have hsub : S.sets ii ⊆ S.sets prev := by
      exact S.future_subset G (a := i) (b := p) (by omega) hpi
        ((Nat.lt_succ_self p).trans hpR)
    have hBi : (S.sets ii).Nonempty := by
      exact Finset.card_pos.mp ((hτ.trans_le hτL).trans_le
        (S.future_card ii (by exact le_rfl)))
    have hcard : (S.sets prev).card ≤ K * (S.sets ii).card := by
      calc
        (S.sets prev).card ≤ Fintype.card α := by
          simpa using Finset.card_le_card (Finset.subset_univ _)
        _ ≤ K * τ := hglobal
        _ ≤ K * (S.sets ii).card :=
          Nat.mul_le_mul_left K (hτL.trans (S.future_card ii (by exact le_rfl)))
    have hmoment := HostTools.moment_subsample_dimension_le G hBi hsub L 0 K
      (d := t) (e := dim + t) (by omega) hcard (S.sets j)
    have hchain : FiniteDefect.moment G L 0
        (fun _ : Fin (dim + t) => S.sets prev) (S.sets j) ≤ ε := by
      have := S.future_moment p hpi hpR
      simpa [prev, hp, Fin.ext_iff] using this
    calc
      (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
          cardinalCost G S.sets ii L τ x j) =
          FiniteDefect.moment G L 0
            (fun _ : Fin t => S.sets ii) (S.sets j) := by
              rw [HostTools.moment_zero_eq_expect_indicator]
              apply Finset.expect_congr rfl
              intro x hx
              simp [cardinalCost, ii, hji, hfuture, intersectOthers]
      _ ≤ (K : ℝ) ^ t * FiniteDefect.moment G L 0
          (fun _ : Fin (dim + t) => S.sets prev) (S.sets j) := hmoment
      _ ≤ (K : ℝ) ^ t * ε :=
        mul_le_mul_of_nonneg_left hchain (pow_nonneg (by positivity) t)
  · have hjlt : j.1 < i := by
      have hne : j.1 ≠ i := by
        intro h
        apply hji
        exact Fin.ext (by simpa [ii] using h)
      omega
    have hsub : S.sets ii ⊆ unionExcept S.sets j :=
      subset_unionExcept S.sets (by
        intro h
        apply hji
        exact h.symm)
    have hBi : (S.sets ii).Nonempty := by
      exact Finset.card_pos.mp ((hτ.trans_le hτL).trans_le
        (S.future_card ii (by exact le_rfl)))
    have hcard : (unionExcept S.sets j).card ≤ K * (S.sets ii).card := by
      calc
        (unionExcept S.sets j).card ≤ Fintype.card α := card_unionExcept_le _ _
        _ ≤ K * τ := hglobal
        _ ≤ K * (S.sets ii).card :=
          Nat.mul_le_mul_left K (hτL.trans (S.future_card ii (by exact le_rfl)))
    have hdim := HostTools.moment_subsample_dimension_le G hBi hsub τ 0 K
      (d := t) (e := dim + t) (by omega) hcard (S.sets j)
    have hexp := FiniteDefect.moment_mono_exponent G τ
      (fun _ : Fin (dim + t) => unionExcept S.sets j) (S.sets j)
      (Nat.zero_le s)
    have hdone := S.done_moment j hjlt
    calc
      (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
          cardinalCost G S.sets ii L τ x j) =
          FiniteDefect.moment G τ 0
            (fun _ : Fin t => S.sets ii) (S.sets j) := by
              rw [HostTools.moment_zero_eq_expect_indicator]
              apply Finset.expect_congr rfl
              intro x hx
              simp [cardinalCost, ii, hji, hfuture, intersectOthers]
      _ ≤ (K : ℝ) ^ t * FiniteDefect.moment G τ 0
          (fun _ : Fin (dim + t) => unionExcept S.sets j) (S.sets j) := hdim
      _ ≤ (K : ℝ) ^ t * FiniteDefect.moment G τ s
          (fun _ : Fin (dim + t) => unionExcept S.sets j) (S.sets j) :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg (by positivity) t)
      _ ≤ (K : ℝ) ^ t * ε :=
        mul_le_mul_of_nonneg_left hdone (pow_nonneg (by positivity) t)

theorem expect_futureRawCost_le
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r i L τ s dim t K : ℕ} {ε ε' : ℝ}
    (S : DirectionState G r i L τ τ s (dim + t) ε)
    (hi : i < r) (hK : 1 ≤ K) (hτ : 0 < τ) (hτL : τ ≤ L)
    (hε : 0 ≤ ε) (hε' : 0 < ε')
    (hglobal : Fintype.card α ≤ K * τ) (j : Fin r) :
    (𝔼 x ∈ FiniteDefect.samples t (S.sets ⟨i, hi⟩),
      futureRawCost G S.sets ⟨i, hi⟩ L dim ε' x j) ≤
        (K : ℝ) ^ (dim + (dim + t)) * ε / ε' := by
  classical
  let ii : Fin r := ⟨i, hi⟩
  by_cases hcond : i < j.1 ∧ j.1 + 1 < r
  · let jn : Fin r := ⟨j.1 + 1, hcond.2⟩
    have hji : j ≠ ii := by
      intro h
      have hv := congrArg Fin.val h
      simp [ii] at hv
      omega
    have hjni : jn ≠ ii := by
      intro h
      have hv := congrArg Fin.val h
      simp [jn, ii] at hv
      omega
    have hBi : (S.sets ii).Nonempty := by
      exact Finset.card_pos.mp ((hτ.trans_le hτL).trans_le
        (S.future_card ii (by exact le_rfl)))
    have hBj : (S.sets j).Nonempty := by
      exact Finset.card_pos.mp ((hτ.trans_le hτL).trans_le
        (S.future_card j hcond.1.le))
    have hsubij : S.sets ii ⊆ S.sets j := by
      exact S.future_subset G (a := i) (b := j.1) (by exact le_rfl)
        hcond.1.le j.2
    have hcardij : (S.sets j).card ≤ K * (S.sets ii).card := by
      calc
        (S.sets j).card ≤ Fintype.card α := by
          simpa using Finset.card_le_card (Finset.subset_univ _)
        _ ≤ K * τ := hglobal
        _ ≤ K * (S.sets ii).card :=
          Nat.mul_le_mul_left K (hτL.trans (S.future_card ii le_rfl))
    let P : Fin (dim + t) → Finset α :=
      HostTools.appendTupleSets (D := dim) (t := t) (S.sets j) (S.sets ii)
    let Q : Fin (dim + t) → Finset α := fun _ => S.sets j
    have hP : ∀ k, (P k).Nonempty := by
      intro k
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k
      · simpa [P, HostTools.appendTupleSets] using hBj
      · simpa [P, HostTools.appendTupleSets] using hBi
    have hPQ : ∀ k, P k ⊆ Q k := by
      intro k
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k
      · simp [P, Q, HostTools.appendTupleSets]
      · simpa [P, Q, HostTools.appendTupleSets] using hsubij
    have hcardPQ : ∀ k, (Q k).card ≤ K * (P k).card := by
      intro k
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k
      · simpa [P, Q, HostTools.appendTupleSets] using
          Nat.mul_le_mul_right (S.sets j).card hK
      · simpa [P, Q, HostTools.appendTupleSets] using hcardij
    have hfamily := HostTools.familyMoment_le_pow_mul_of_subset G L 0 K
      hP hPQ hcardPQ (S.sets jn)
    have happend : FiniteDefect.moment G L 0 P (S.sets jn) ≤
        (K : ℝ) ^ (dim + t) *
          FiniteDefect.moment G L 0 Q (S.sets jn) := by
      simpa [FiniteDefect.familyMoment_fin, P, Q] using hfamily
    have hchain : FiniteDefect.moment G L 0 Q (S.sets jn) ≤ ε := by
      have hc := S.future_moment j.1 hcond.1.le hcond.2
      simpa [Q, jn] using hc
    have hmomentAppend : FiniteDefect.moment G L 0 P (S.sets jn) ≤
        (K : ℝ) ^ (dim + t) * ε :=
      happend.trans (mul_le_mul_of_nonneg_left hchain
        (pow_nonneg (Nat.cast_nonneg K) _))
    have hpoint : ∀ x ∈ FiniteDefect.samples t (S.sets ii),
        DRC.rawMoment G L 0 dim
          (intersectOthers G S.sets ii x j)
          (intersectOthers G S.sets ii x jn) ≤
        DRC.rawMoment G L 0 dim (S.sets j)
          (FiniteDefect.commonNeighbors G x (S.sets jn)) := by
      intro x hx
      rw [intersectOthers_of_ne G S.sets ii jn x hjni]
      exact HostTools.rawMoment_mono_coordinates G L 0 dim
        (intersectOthers_subset G S.sets ii j x) _
    have hmeanRaw : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
        DRC.rawMoment G L 0 dim
          (intersectOthers G S.sets ii x j)
          (intersectOthers G S.sets ii x jn)) ≤
        ((S.sets j).card : ℝ) ^ dim *
          ((K : ℝ) ^ (dim + t) * ε) := by
      calc
        (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
            DRC.rawMoment G L 0 dim
              (intersectOthers G S.sets ii x j)
              (intersectOthers G S.sets ii x jn)) ≤
            𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
              DRC.rawMoment G L 0 dim (S.sets j)
                (FiniteDefect.commonNeighbors G x (S.sets jn)) :=
          Finset.expect_le_expect hpoint
        _ = ((S.sets j).card : ℝ) ^ dim *
            (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
              FiniteDefect.moment G L 0 (fun _ : Fin dim => S.sets j)
                (FiniteDefect.commonNeighbors G x (S.sets jn))) := by
          simp_rw [DRC.rawMoment_eq_card_pow_mul_moment]
          exact HostTools.expect_const_mul _ _ _
        _ = ((S.sets j).card : ℝ) ^ dim *
            FiniteDefect.moment G L 0 P (S.sets jn) := by
          rw [HostTools.expect_moment_commonNeighbors]
        _ ≤ ((S.sets j).card : ℝ) ^ dim *
            ((K : ℝ) ^ (dim + t) * ε) :=
          mul_le_mul_of_nonneg_left hmomentAppend (pow_nonneg (by positivity) _)
    have hBjcard : (S.sets j).card ≤ K * L := by
      calc
        (S.sets j).card ≤ Fintype.card α := by
          simpa using Finset.card_le_card (Finset.subset_univ _)
        _ ≤ K * τ := hglobal
        _ ≤ K * L := Nat.mul_le_mul_left K hτL
    have hBjpow : ((S.sets j).card : ℝ) ^ dim ≤
        (K : ℝ) ^ dim * (L : ℝ) ^ dim := by
      have hn := Nat.pow_le_pow_left hBjcard dim
      have hc : ((S.sets j).card : ℝ) ^ dim ≤
          (((K * L : ℕ) : ℝ) ^ dim) := by exact_mod_cast hn
      simpa [Nat.cast_mul, mul_pow] using hc
    have hrawBound : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
        DRC.rawMoment G L 0 dim
          (intersectOthers G S.sets ii x j)
          (intersectOthers G S.sets ii x jn)) ≤
        (L : ℝ) ^ dim * ((K : ℝ) ^ (dim + (dim + t)) * ε) := by
      calc
        _ ≤ ((S.sets j).card : ℝ) ^ dim *
            ((K : ℝ) ^ (dim + t) * ε) := hmeanRaw
        _ ≤ ((K : ℝ) ^ dim * (L : ℝ) ^ dim) *
            ((K : ℝ) ^ (dim + t) * ε) :=
          mul_le_mul_of_nonneg_right hBjpow
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) _) hε)
        _ = (L : ℝ) ^ dim * ((K : ℝ) ^ (dim + (dim + t)) * ε) := by
          rw [pow_add]
          ring
    have hden : (0 : ℝ) < (L : ℝ) ^ dim * ε' := by
      have hL : 0 < L := hτ.trans_le hτL
      positivity
    calc
      (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
          futureRawCost G S.sets ii L dim ε' x j) =
          (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
            DRC.rawMoment G L 0 dim
              (intersectOthers G S.sets ii x j)
              (intersectOthers G S.sets ii x jn)) /
                ((L : ℝ) ^ dim * ε') := by
        rw [Finset.expect_div]
        apply Finset.expect_congr rfl
        intro x hx
        have hijFin : ii < j := by
          change i < j.1
          exact hcond.1
        simp [futureRawCost, hijFin, hcond.2, jn]
      _ ≤ ((L : ℝ) ^ dim *
          ((K : ℝ) ^ (dim + (dim + t)) * ε)) /
            ((L : ℝ) ^ dim * ε') :=
        div_le_div_of_nonneg_right hrawBound hden.le
      _ = (K : ℝ) ^ (dim + (dim + t)) * ε / ε' := by
        have hLpow : (L : ℝ) ^ dim ≠ 0 := by
          exact pow_ne_zero _ (Nat.cast_ne_zero.mpr
            (Nat.ne_of_gt (hτ.trans_le hτL)))
        field_simp
  · have hzero : ∀ x : Fin t → α,
        futureRawCost G S.sets ⟨i, hi⟩ L dim ε' x j = 0 := by
      intro x
      simp [futureRawCost, hcond]
    rw [show (𝔼 x ∈ FiniteDefect.samples t (S.sets ⟨i, hi⟩),
      futureRawCost G S.sets ⟨i, hi⟩ L dim ε' x j) = 0 by
        apply Finset.expect_eq_zero
        intro x hx
        exact hzero x]
    exact div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) _) hε)
      hε'.le

theorem expect_doneRawCost_le
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r i L τ s dim t K : ℕ} {ε ε' η : ℝ}
    (S : DirectionState G r i L τ τ s (dim + t) ε)
    (hi : i < r) (hK : 1 ≤ K) (hτ : 0 < τ) (hτL : τ ≤ L)
    (ht : 0 < t) (hst : s ≤ t) (hε : 0 ≤ ε) (hε' : 0 < ε')
    (hη : 0 ≤ η) (hglobal : Fintype.card α ≤ K * τ)
    (hthreshold : (τ : ℝ) ≤ η * (S.sets ⟨i, hi⟩).card)
    (j : Fin r) :
    (𝔼 x ∈ FiniteDefect.samples t (S.sets ⟨i, hi⟩),
      doneRawCost G S.sets ⟨i, hi⟩ τ s dim τ ε' x j) ≤
        (K : ℝ) ^ (dim + (dim + t)) * ε / ε' +
          (K : ℝ) ^ dim * η ^ t / ε' := by
  classical
  let ii : Fin r := ⟨i, hi⟩
  have hBi : (S.sets ii).Nonempty := by
    exact Finset.card_pos.mp ((hτ.trans_le hτL).trans_le
      (S.future_card ii le_rfl))
  by_cases hdone : j.1 ≤ i
  · by_cases hji : j = ii
    · subst j
      have hmeanRaw := DRC.expect_rawMoment_le G hBi ht hst hη
        (by norm_num : (0 : ℝ) ≤ 1) (by simpa [ii] using hthreshold)
        (B := unionExcept S.sets ii) (D := dim)
      have hident : ∀ x : Fin t → α,
          DRC.rawMoment G τ s dim
            (unionExcept (intersectOthers G S.sets ii x) ii)
            (intersectOthers G S.sets ii x ii) =
          DRC.rawMoment G τ s dim
            (FiniteDefect.commonNeighbors G x (unionExcept S.sets ii))
            (S.sets ii) := by
        intro x
        rw [unionExcept_intersectOthers_self, intersectOthers_self]
      have hUcard : (unionExcept S.sets ii).card ≤ K * τ := by
        exact (card_unionExcept_le _ _).trans hglobal
      have hUpow : ((unionExcept S.sets ii).card : ℝ) ^ dim ≤
          (K : ℝ) ^ dim * (τ : ℝ) ^ dim := by
        have hn := Nat.pow_le_pow_left hUcard dim
        have hc : ((unionExcept S.sets ii).card : ℝ) ^ dim ≤
            (((K * τ : ℕ) : ℝ) ^ dim) := by exact_mod_cast hn
        simpa [Nat.cast_mul, mul_pow] using hc
      have hrawBound : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
          DRC.rawMoment G τ s dim
            (unionExcept (intersectOthers G S.sets ii x) ii)
            (intersectOthers G S.sets ii x ii)) ≤
          (τ : ℝ) ^ dim * ((K : ℝ) ^ dim * η ^ t) := by
        calc
          _ = 𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
              DRC.rawMoment G τ s dim
                (FiniteDefect.commonNeighbors G x (unionExcept S.sets ii))
                (S.sets ii) := by
            apply Finset.expect_congr rfl
            intro x hx
            exact hident x
          _ ≤ ((unionExcept S.sets ii).card : ℝ) ^ dim * η ^ t := by
            simpa using hmeanRaw
          _ ≤ ((K : ℝ) ^ dim * (τ : ℝ) ^ dim) * η ^ t :=
            mul_le_mul_of_nonneg_right hUpow (pow_nonneg hη t)
          _ = (τ : ℝ) ^ dim * ((K : ℝ) ^ dim * η ^ t) := by ring
      have hden : (0 : ℝ) < (τ : ℝ) ^ dim * ε' := by positivity
      have hnewBound : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
          doneRawCost G S.sets ii τ s dim τ ε' x ii) ≤
          (K : ℝ) ^ dim * η ^ t / ε' := by
        calc
          _ = (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
              DRC.rawMoment G τ s dim
                (unionExcept (intersectOthers G S.sets ii x) ii)
                (intersectOthers G S.sets ii x ii)) /
                  ((τ : ℝ) ^ dim * ε') := by
            rw [Finset.expect_div]
            apply Finset.expect_congr rfl
            intro x hx
            simp [doneRawCost, ii]
          _ ≤ ((τ : ℝ) ^ dim * ((K : ℝ) ^ dim * η ^ t)) /
                ((τ : ℝ) ^ dim * ε') :=
            div_le_div_of_nonneg_right hrawBound hden.le
          _ = (K : ℝ) ^ dim * η ^ t / ε' := by
            have hτpow : (τ : ℝ) ^ dim ≠ 0 := pow_ne_zero _
              (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hτ))
            field_simp
      exact hnewBound.trans (le_add_of_nonneg_left
        (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) _) hε)
          hε'.le))
    · have hjlt : j.1 < i := by
        have hne : j.1 ≠ i := by
          intro h
          apply hji
          exact Fin.ext (by simpa [ii] using h)
        omega
      let U := unionExcept S.sets j
      have hU : U.Nonempty := S.unionExcept_nonempty G (by omega) (hτ.trans_le hτL)
        hτ j
      have hsubi : S.sets ii ⊆ U := subset_unionExcept S.sets (by
        intro h
        apply hji
        exact h.symm)
      have hcardUi : U.card ≤ K * (S.sets ii).card := by
        calc
          U.card ≤ Fintype.card α := card_unionExcept_le _ _
          _ ≤ K * τ := hglobal
          _ ≤ K * (S.sets ii).card := Nat.mul_le_mul_left K
            (hτL.trans (S.future_card ii le_rfl))
      let P : Fin (dim + t) → Finset α :=
        HostTools.appendTupleSets (D := dim) (t := t) U (S.sets ii)
      let Q : Fin (dim + t) → Finset α := fun _ => U
      have hP : ∀ k, (P k).Nonempty := by
        intro k
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k
        · simpa [P, HostTools.appendTupleSets] using hU
        · simpa [P, HostTools.appendTupleSets] using hBi
      have hPQ : ∀ k, P k ⊆ Q k := by
        intro k
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k
        · simp [P, Q, HostTools.appendTupleSets]
        · simpa [P, Q, HostTools.appendTupleSets] using hsubi
      have hcardPQ : ∀ k, (Q k).card ≤ K * (P k).card := by
        intro k
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k
        · simpa [P, Q, HostTools.appendTupleSets] using
            Nat.mul_le_mul_right U.card hK
        · simpa [P, Q, HostTools.appendTupleSets] using hcardUi
      have hfamily := HostTools.familyMoment_le_pow_mul_of_subset G τ s K
        hP hPQ hcardPQ (S.sets j)
      have happend : FiniteDefect.moment G τ s P (S.sets j) ≤
          (K : ℝ) ^ (dim + t) * FiniteDefect.moment G τ s Q (S.sets j) := by
        simpa [FiniteDefect.familyMoment_fin, P, Q] using hfamily
      have hdoneMoment : FiniteDefect.moment G τ s Q (S.sets j) ≤ ε := by
        simpa [Q, U] using S.done_moment j hjlt
      have hmomentAppend : FiniteDefect.moment G τ s P (S.sets j) ≤
          (K : ℝ) ^ (dim + t) * ε := happend.trans
        (mul_le_mul_of_nonneg_left hdoneMoment
          (pow_nonneg (Nat.cast_nonneg K) _))
      have hpoint : ∀ x ∈ FiniteDefect.samples t (S.sets ii),
          DRC.rawMoment G τ s dim
            (unionExcept (intersectOthers G S.sets ii x) j)
            (intersectOthers G S.sets ii x j) ≤
          DRC.rawMoment G τ s dim U
            (FiniteDefect.commonNeighbors G x (S.sets j)) := by
        intro x hx
        rw [intersectOthers_of_ne G S.sets ii j x (by
          intro h
          exact hji h)]
        exact HostTools.rawMoment_mono_coordinates G τ s dim
          (unionExcept_mono (fun k => intersectOthers_subset G S.sets ii k x) j) _
      have hmeanRaw : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
          DRC.rawMoment G τ s dim
            (unionExcept (intersectOthers G S.sets ii x) j)
            (intersectOthers G S.sets ii x j)) ≤
          (U.card : ℝ) ^ dim * ((K : ℝ) ^ (dim + t) * ε) := by
        calc
          _ ≤ 𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
              DRC.rawMoment G τ s dim U
                (FiniteDefect.commonNeighbors G x (S.sets j)) :=
            Finset.expect_le_expect hpoint
          _ = (U.card : ℝ) ^ dim *
              (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
                FiniteDefect.moment G τ s (fun _ : Fin dim => U)
                  (FiniteDefect.commonNeighbors G x (S.sets j))) := by
            simp_rw [DRC.rawMoment_eq_card_pow_mul_moment]
            exact HostTools.expect_const_mul _ _ _
          _ = (U.card : ℝ) ^ dim * FiniteDefect.moment G τ s P (S.sets j) := by
            rw [HostTools.expect_moment_commonNeighbors]
          _ ≤ (U.card : ℝ) ^ dim * ((K : ℝ) ^ (dim + t) * ε) :=
            mul_le_mul_of_nonneg_left hmomentAppend (pow_nonneg (by positivity) _)
      have hUcard : U.card ≤ K * τ := (card_unionExcept_le _ _).trans hglobal
      have hUpow : (U.card : ℝ) ^ dim ≤ (K : ℝ) ^ dim * (τ : ℝ) ^ dim := by
        have hn := Nat.pow_le_pow_left hUcard dim
        have hc : (U.card : ℝ) ^ dim ≤ (((K * τ : ℕ) : ℝ) ^ dim) := by
          exact_mod_cast hn
        simpa [Nat.cast_mul, mul_pow] using hc
      have hrawBound : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
          DRC.rawMoment G τ s dim
            (unionExcept (intersectOthers G S.sets ii x) j)
            (intersectOthers G S.sets ii x j)) ≤
          (τ : ℝ) ^ dim * ((K : ℝ) ^ (dim + (dim + t)) * ε) := by
        calc
          _ ≤ (U.card : ℝ) ^ dim * ((K : ℝ) ^ (dim + t) * ε) := hmeanRaw
          _ ≤ ((K : ℝ) ^ dim * (τ : ℝ) ^ dim) *
              ((K : ℝ) ^ (dim + t) * ε) :=
            mul_le_mul_of_nonneg_right hUpow
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) _) hε)
          _ = (τ : ℝ) ^ dim * ((K : ℝ) ^ (dim + (dim + t)) * ε) := by
            rw [pow_add]
            ring
      have hden : (0 : ℝ) < (τ : ℝ) ^ dim * ε' := by positivity
      have holdBound : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
          doneRawCost G S.sets ii τ s dim τ ε' x j) ≤
          (K : ℝ) ^ (dim + (dim + t)) * ε / ε' := by
        calc
          _ = (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
              DRC.rawMoment G τ s dim
                (unionExcept (intersectOthers G S.sets ii x) j)
                (intersectOthers G S.sets ii x j)) /
                  ((τ : ℝ) ^ dim * ε') := by
            rw [Finset.expect_div]
            apply Finset.expect_congr rfl
            intro x hx
            have hdoneFin : j ≤ ii := by
              change j.1 ≤ i
              exact hdone
            simp [doneRawCost, hdoneFin]
          _ ≤ ((τ : ℝ) ^ dim *
              ((K : ℝ) ^ (dim + (dim + t)) * ε)) /
                ((τ : ℝ) ^ dim * ε') :=
            div_le_div_of_nonneg_right hrawBound hden.le
          _ = (K : ℝ) ^ (dim + (dim + t)) * ε / ε' := by
            have hτpow : (τ : ℝ) ^ dim ≠ 0 := pow_ne_zero _
              (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hτ))
            field_simp
      exact holdBound.trans (le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) _)
          (pow_nonneg hη t)) hε'.le))
  · have hzero : ∀ x : Fin t → α,
        doneRawCost G S.sets ii τ s dim τ ε' x j = 0 := by
      intro x
      have hnotFin : ¬j ≤ ii := by
        intro h
        apply hdone
        exact h
      simp [doneRawCost, hnotFin]
    rw [show (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
      doneRawCost G S.sets ii τ s dim τ ε' x j) = 0 by
        apply Finset.expect_eq_zero
        intro x hx
        exact hzero x]
    exact add_nonneg
      (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) _) hε) hε'.le)
      (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) _)
        (pow_nonneg hη t)) hε'.le)

/-- One quantitative all-direction step.  The displayed numerical
hypothesis is exactly the sum of the three normalized expectation bounds. -/
theorem expect_updateCost_lt_one
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r i L τ s dim t K : ℕ} {ε ε' η : ℝ}
    (S : DirectionState G r i L τ τ s (dim + t) ε)
    (hi : i < r) (_hr : 2 ≤ r) (hK : 1 ≤ K)
    (hτ : 0 < τ) (hτL : τ ≤ L) (ht : 0 < t) (hst : s ≤ t)
    (hε : 0 ≤ ε) (hε' : 0 < ε') (hη : 0 ≤ η)
    (hglobal : Fintype.card α ≤ K * τ)
    (hthreshold : (τ : ℝ) ≤ η * (S.sets ⟨i, hi⟩).card)
    (hnum : (r : ℝ) *
      ((K : ℝ) ^ t * ε +
        (K : ℝ) ^ (dim + (dim + t)) * ε / ε' +
        ((K : ℝ) ^ (dim + (dim + t)) * ε / ε' +
          (K : ℝ) ^ dim * η ^ t / ε')) < 1) :
    (𝔼 x ∈ FiniteDefect.samples t (S.sets ⟨i, hi⟩),
      updateCost G S.sets ⟨i, hi⟩ L τ τ s dim ε' x) < 1 := by
  classical
  let ii : Fin r := ⟨i, hi⟩
  have hBi : (S.sets ii).Nonempty := by
    exact Finset.card_pos.mp ((hτ.trans_le hτL).trans_le
      (S.future_card ii le_rfl))
  have hsample : (FiniteDefect.samples t (S.sets ii)).Nonempty :=
    DRC.samples_nonempty t hBi
  let B : ℝ := (K : ℝ) ^ t * ε +
    (K : ℝ) ^ (dim + (dim + t)) * ε / ε' +
    ((K : ℝ) ^ (dim + (dim + t)) * ε / ε' +
      (K : ℝ) ^ dim * η ^ t / ε')
  have hj (j : Fin r) :
      (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
        (cardinalCost G S.sets ii L τ x j +
          futureRawCost G S.sets ii L dim ε' x j +
          doneRawCost G S.sets ii τ s dim τ ε' x j)) ≤ B := by
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
    exact add_le_add
      (add_le_add
        (expect_cardinalCost_le G S hi hτ hτL hε hglobal j)
        (expect_futureRawCost_le G S hi hK hτ hτL hε hε' hglobal j))
      (expect_doneRawCost_le G S hi hK hτ hτL ht hst hε hε' hη
        hglobal hthreshold j)
  have hmean : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
      updateCost G S.sets ii L τ τ s dim ε' x) < 1 := by
    have hle : (𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
        updateCost G S.sets ii L τ τ s dim ε' x) ≤ (r : ℝ) * B := by
      unfold updateCost
      rw [Finset.expect_sum_comm]
      calc
        (∑ j, 𝔼 x ∈ FiniteDefect.samples t (S.sets ii),
            (cardinalCost G S.sets ii L τ x j +
              futureRawCost G S.sets ii L dim ε' x j +
              doneRawCost G S.sets ii τ s dim τ ε' x j)) ≤
            ∑ _j : Fin r, B := Finset.sum_le_sum fun j _ => hj j
        _ = (r : ℝ) * B := by simp
    exact hle.trans_lt (by simpa [B] using hnum)
  exact hmean

/-- If the combined normalized objective has expectation below one, one
sample advances the complete all-direction invariant. -/
theorem exists_next_of_expect_updateCost_lt_one
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r i L τ θ s dim t : ℕ} {ε ε' : ℝ}
    (S : DirectionState G r i L τ θ s (dim + t) ε)
    (hi : i < r) (hr : 2 ≤ r) (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ L)
    (hε' : 0 < ε')
    (hsample : (FiniteDefect.samples t (S.sets ⟨i, hi⟩)).Nonempty)
    (hmean : (𝔼 x ∈ FiniteDefect.samples t (S.sets ⟨i, hi⟩),
      updateCost G S.sets ⟨i, hi⟩ L τ θ s dim ε' x) < 1) :
    ∃ _S' : DirectionState G r (i + 1) L τ θ s dim ε', True := by
  classical
  obtain ⟨x, hx, hcost⟩ := Finset.exists_lt_of_expect_lt hsample hmean
  have hterm (j : Fin r) :
      cardinalCost G S.sets ⟨i, hi⟩ L τ x j +
          futureRawCost G S.sets ⟨i, hi⟩ L dim ε' x j +
          doneRawCost G S.sets ⟨i, hi⟩ θ s dim τ ε' x j < 1 := by
    apply lt_of_le_of_lt _ hcost
    unfold updateCost
    exact Finset.single_le_sum
      (fun k _ => add_nonneg
        (add_nonneg (cardinalCost_nonneg G S.sets ⟨i, hi⟩ L τ x k)
          (futureRawCost_nonneg G S.sets ⟨i, hi⟩ L dim hε' x k))
        (doneRawCost_nonneg G S.sets ⟨i, hi⟩ θ s dim τ hε' x k))
      (Finset.mem_univ j)
  have hcardTerm (j : Fin r) :
      cardinalCost G S.sets ⟨i, hi⟩ L τ x j < 1 := by
    exact lt_of_le_of_lt (by
      have hfuture := futureRawCost_nonneg G S.sets ⟨i, hi⟩ L dim hε' x j
      have hdone := doneRawCost_nonneg G S.sets ⟨i, hi⟩ θ s dim τ hε' x j
      linarith) (hterm j)
  have hfutureTerm (j : Fin r) :
      futureRawCost G S.sets ⟨i, hi⟩ L dim ε' x j < 1 := by
    exact lt_of_le_of_lt (by
      have hcard := cardinalCost_nonneg G S.sets ⟨i, hi⟩ L τ x j
      have hdone := doneRawCost_nonneg G S.sets ⟨i, hi⟩ θ s dim τ hε' x j
      linarith) (hterm j)
  have hdoneTerm (j : Fin r) :
      doneRawCost G S.sets ⟨i, hi⟩ θ s dim τ ε' x j < 1 := by
    exact lt_of_le_of_lt (by
      have hcard := cardinalCost_nonneg G S.sets ⟨i, hi⟩ L τ x j
      have hfuture := futureRawCost_nonneg G S.sets ⟨i, hi⟩ L dim hε' x j
      linarith) (hterm j)
  let S' := S.next_of_good_sample G hi hτL x
    (fun j hj => by
      have hjne : j ≠ ⟨i, hi⟩ := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hc := hcardTerm j
      simp only [cardinalCost, if_neg hjne, if_pos hj] at hc
      by_contra hbad
      have hlt : (intersectOthers G S.sets ⟨i, hi⟩ x j).card < L :=
        Nat.lt_of_not_ge hbad
      rw [DRC.indicator_true hlt] at hc
      linarith)
    (fun j hj => by
      have hjne : j ≠ ⟨i, hi⟩ := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hnfuture : ¬i < j.1 := by omega
      have hc := hcardTerm j
      simp only [cardinalCost, if_neg hjne, if_neg hnfuture] at hc
      by_contra hbad
      have hlt : (intersectOthers G S.sets ⟨i, hi⟩ x j).card < τ :=
        Nat.lt_of_not_ge hbad
      rw [DRC.indicator_true hlt] at hc
      linarith)
    (fun j hj hjr => by
      let jj : Fin r := ⟨j, (Nat.lt_succ_self j).trans hjr⟩
      have hcond : i < jj.1 ∧ jj.1 + 1 < r := by
        simpa [jj] using And.intro (by omega : i < j) hjr
      have hrawRatio := hfutureTerm jj
      simp only [futureRawCost, dif_pos hcond] at hrawRatio
      have hden : (0 : ℝ) < (L : ℝ) ^ dim * ε' := by positivity
      have hraw : DRC.rawMoment G L 0 dim
          (intersectOthers G S.sets ⟨i, hi⟩ x jj)
          (intersectOthers G S.sets ⟨i, hi⟩ x ⟨j + 1, hjr⟩) <
          (L : ℝ) ^ dim * ε' := by
        exact (div_lt_one hden).mp hrawRatio
      exact (HostTools.moment_lt_of_raw_lt_reserve G L 0 dim L hL
        (by
          have := hcardTerm jj
          have hjne : jj ≠ ⟨i, hi⟩ := by
            intro h
            have := congrArg Fin.val h
            simp [jj] at this
            omega
          simp only [cardinalCost, if_neg hjne, if_pos hcond.1] at this
          by_contra hbad
          have hlt : (intersectOthers G S.sets ⟨i, hi⟩ x jj).card < L :=
            Nat.lt_of_not_ge hbad
          rw [DRC.indicator_true hlt] at this
          linarith)
        hε'.le hraw).le)
    (fun j hj => by
      have hcond : j.1 ≤ i := by omega
      have hrawRatio := hdoneTerm j
      simp only [doneRawCost, if_pos hcond] at hrawRatio
      have hden : (0 : ℝ) < (τ : ℝ) ^ dim * ε' := by positivity
      have hraw : DRC.rawMoment G θ s dim
          (unionExcept (intersectOthers G S.sets ⟨i, hi⟩ x) j)
          (intersectOthers G S.sets ⟨i, hi⟩ x j) <
          (τ : ℝ) ^ dim * ε' := (div_lt_one hden).mp hrawRatio
      have hUcard : τ ≤
          (unionExcept (intersectOthers G S.sets ⟨i, hi⟩ x) j).card := by
        have hij : (⟨i, hi⟩ : Fin r) ≠ j := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        have hsub := subset_unionExcept
          (intersectOthers G S.sets ⟨i, hi⟩ x) hij
        exact hτL.trans ((S.future_card ⟨i, hi⟩ (by simp)).trans
          (Finset.card_le_card (by simpa [intersectOthers] using hsub))
          )
      exact (HostTools.moment_lt_of_raw_lt_reserve G θ s dim τ hτ hUcard
        hε'.le hraw).le)
    (by
      let ii : Fin r := ⟨i, hi⟩
      have hrawRatio := hdoneTerm ii
      simp only [ii, doneRawCost, if_pos (le_refl i), intersectOthers_self] at hrawRatio
      have hden : (0 : ℝ) < (τ : ℝ) ^ dim * ε' := by positivity
      have hraw : DRC.rawMoment G θ s dim
          (unionExcept (intersectOthers G S.sets ii x) ii)
          (S.sets ii) <
          (τ : ℝ) ^ dim * ε' := (div_lt_one hden).mp hrawRatio
      have hUcard : τ ≤
          (unionExcept (intersectOthers G S.sets ii x) ii).card := by
        have hupdatedCard (k : Fin r) (hki : k ≠ ii) :
            τ ≤ (intersectOthers G S.sets ii x k).card := by
          simp only [ii] at hki
          by_cases hik : i < k.1
          · exact hτL.trans (by
              have := hcardTerm k
              simp only [cardinalCost, if_neg hki, if_pos hik] at this
              by_contra hbad
              have hlt : (intersectOthers G S.sets ii x k).card < L :=
                Nat.lt_of_not_ge hbad
              rw [DRC.indicator_true hlt] at this
              linarith)
          · have hkiVal : k.1 < i := by
              have hne : k.1 ≠ i := by
                intro h
                apply hki
                exact Fin.ext h
              omega
            have := hcardTerm k
            simp only [cardinalCost, if_neg hki, if_neg hik] at this
            by_contra hbad
            have hlt : (intersectOthers G S.sets ii x k).card < τ :=
              Nat.lt_of_not_ge hbad
            rw [DRC.indicator_true hlt] at this
            linarith
        by_cases hi0 : i = 0
        · let k : Fin r := ⟨1, hr⟩
          have hki : k ≠ ii := by
            intro h
            have hv := congrArg Fin.val h
            simp [k, ii, hi0] at hv
          exact (hupdatedCard k hki).trans (Finset.card_le_card
            (subset_unionExcept (intersectOthers G S.sets ii x) hki))
        · let k : Fin r := ⟨0, by omega⟩
          have hki : k ≠ ii := by
            intro h
            apply hi0
            have hv := congrArg Fin.val h
            simpa [k, ii] using hv.symm
          exact (hupdatedCard k hki).trans (Finset.card_le_card
            (subset_unionExcept (intersectOthers G S.sets ii x) hki))
      simpa [intersectOthers] using
        (HostTools.moment_lt_of_raw_lt_reserve G θ s dim τ hτ hUcard
          hε'.le hraw).le)
  exact ⟨S', trivial⟩

theorem exists_direction_step
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r i L τ s dim t K : ℕ} {ε ε' η : ℝ}
    (S : DirectionState G r i L τ τ s (dim + t) ε)
    (hi : i < r) (hr : 2 ≤ r) (hK : 1 ≤ K)
    (hτ : 0 < τ) (hτL : τ ≤ L) (ht : 0 < t) (hst : s ≤ t)
    (hε : 0 ≤ ε) (hε' : 0 < ε') (hη : 0 ≤ η)
    (hglobal : Fintype.card α ≤ K * τ)
    (hthreshold : (τ : ℝ) ≤ η * (S.sets ⟨i, hi⟩).card)
    (hnum : (r : ℝ) *
      ((K : ℝ) ^ t * ε +
        (K : ℝ) ^ (dim + (dim + t)) * ε / ε' +
        ((K : ℝ) ^ (dim + (dim + t)) * ε / ε' +
          (K : ℝ) ^ dim * η ^ t / ε')) < 1) :
    ∃ _S' : DirectionState G r (i + 1) L τ τ s dim ε', True := by
  let ii : Fin r := ⟨i, hi⟩
  have hBi : (S.sets ii).Nonempty := by
    exact Finset.card_pos.mp ((hτ.trans_le hτL).trans_le
      (S.future_card ii le_rfl))
  have hsample : (FiniteDefect.samples t (S.sets ii)).Nonempty :=
    DRC.samples_nonempty t hBi
  exact exists_next_of_expect_updateCost_lt_one G S hi hr
    (hτ.trans_le hτL) hτ hτL hε' hsample
    (expect_updateCost_lt_one G S hi hr hK hτ hτL ht hst hε hε' hη
      hglobal hthreshold hnum)

/-- Variable-length form used in Lee's geometric all-direction iteration. -/
theorem iterate_directions_list
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r stage L τ s dim K : ℕ} (widths : List ℕ) (err : ℕ → ℝ) {η : ℝ}
    (S : DirectionState G r stage L τ τ s (dim + widths.sum) (err 0))
    (hstage : stage + widths.length ≤ r) (hr : 2 ≤ r) (hK : 1 ≤ K)
    (hτ : 0 < τ) (hτL : τ ≤ L)
    (hwidth : ∀ w ∈ widths, 0 < w ∧ s ≤ w)
    (hη : 0 ≤ η) (hηL : (τ : ℝ) ≤ η * L)
    (hglobal : Fintype.card α ≤ K * τ)
    (herrpos : ∀ q, q ≤ widths.length → 0 < err q)
    (hnum : ∀ q, ∀ hq : q < widths.length,
      let w := widths.get ⟨q, hq⟩
      let dnext := dim + (widths.drop (q + 1)).sum
      (r : ℝ) *
        ((K : ℝ) ^ w * err q +
          (K : ℝ) ^ (dnext + (dnext + w)) * err q / err (q + 1) +
          ((K : ℝ) ^ (dnext + (dnext + w)) * err q / err (q + 1) +
            (K : ℝ) ^ dnext * η ^ w / err (q + 1))) < 1) :
    ∃ _S' : DirectionState G r (stage + widths.length) L τ τ s dim
      (err widths.length), True := by
  induction widths generalizing stage err with
  | nil =>
      let S0 : DirectionState G r stage L τ τ s dim (err 0) := by
        simpa using S
      exact ⟨S0, trivial⟩
  | cons w ws ih =>
      have hwmem : w ∈ w :: ws := by simp
      have hw := hwidth w hwmem
      have hstageLt : stage < r := by simp only [List.length_cons] at hstage; omega
      let dnext := dim + ws.sum
      have hdim : dim + (w :: ws).sum = dnext + w := by
        simp [dnext, Nat.add_comm, Nat.add_left_comm]
      let S0 : DirectionState G r stage L τ τ s (dnext + w) (err 0) := by
        rw [← hdim]
        exact S
      have hthreshold : (τ : ℝ) ≤ η * (S0.sets ⟨stage, hstageLt⟩).card := by
        calc
          (τ : ℝ) ≤ η * L := hηL
          _ ≤ η * (S0.sets ⟨stage, hstageLt⟩).card :=
            mul_le_mul_of_nonneg_left (by
              exact_mod_cast S0.future_card ⟨stage, hstageLt⟩ le_rfl) hη
      have hnum0 : (r : ℝ) *
          ((K : ℝ) ^ w * err 0 +
            (K : ℝ) ^ (dnext + (dnext + w)) * err 0 / err 1 +
            ((K : ℝ) ^ (dnext + (dnext + w)) * err 0 / err 1 +
              (K : ℝ) ^ dnext * η ^ w / err 1)) < 1 := by
        have hn := hnum 0 (by simp)
        simpa [dnext] using hn
      obtain ⟨S1, -⟩ := exists_direction_step G S0 hstageLt hr hK hτ hτL
        hw.1 hw.2 (herrpos 0 (by simp)).le (herrpos 1 (by simp)) hη hglobal
        hthreshold hnum0
      let err1 : ℕ → ℝ := fun q => err (q + 1)
      have hstage1 : (stage + 1) + ws.length ≤ r := by
        simp only [List.length_cons] at hstage
        omega
      have hwidth1 : ∀ z ∈ ws, 0 < z ∧ s ≤ z := by
        intro z hz
        exact hwidth z (by simp [hz])
      have herrpos1 : ∀ q, q ≤ ws.length → 0 < err1 q := by
        intro q hq
        exact herrpos (q + 1) (by simp; omega)
      have hnum1 : ∀ q, ∀ hq : q < ws.length,
          let z := ws.get ⟨q, hq⟩
          let dn := dim + (ws.drop (q + 1)).sum
          (r : ℝ) *
            ((K : ℝ) ^ z * err1 q +
              (K : ℝ) ^ (dn + (dn + z)) * err1 q / err1 (q + 1) +
              ((K : ℝ) ^ (dn + (dn + z)) * err1 q / err1 (q + 1) +
                (K : ℝ) ^ dn * η ^ z / err1 (q + 1))) < 1 := by
        intro q hq
        have hn := hnum (q + 1) (by simp; omega)
        simpa [err1, Nat.add_assoc] using hn
      obtain ⟨S2, -⟩ := ih err1 S1 hstage1 hwidth1 herrpos1 hnum1
      have herr : err1 ws.length = err (List.length (w :: ws)) := by
        simp [err1]
      rw [herr] at S2
      have hstageEq : (stage + 1) + ws.length = stage + (w :: ws).length := by
        simp
        omega
      rw [hstageEq] at S2
      exact ⟨S2, trivial⟩

theorem exists_all_directions_of_list_parameters
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {r D s t₀ L reserve₀ τ K : ℕ} (widths : List ℕ)
    (err : ℕ → ℝ) {η η₀ : ℝ}
    (hr : 2 ≤ r) (hlen : widths.length = r) (hD : 0 < D)
    (hwidth : ∀ w ∈ widths, 0 < w ∧ s ≤ w)
    (ht₀ : 0 < t₀) (hL : 0 < L) (hLreserve : L ≤ reserve₀)
    (hτ : 0 < τ) (hτL : τ ≤ L) (hK : 1 ≤ K)
    (hη : 0 ≤ η) (hηL : (τ : ℝ) ≤ η * L)
    (hη₀ : 0 < η₀)
    (hnestedThreshold : (L : ℝ) ≤
      η₀ * (1 / 4 : ℝ) ^ (D + widths.sum) * reserve₀)
    (hnestedCard : HostNested.reserveFactor t₀ ^ (2 * (r - 1)) * reserve₀ ≤
      Fintype.card α)
    (hglobal : Fintype.card α ≤ K * τ)
    (herr0 : 2 * η₀ ^ t₀ ≤ err 0)
    (herrpos : ∀ q, q ≤ widths.length → 0 < err q)
    (hnum : ∀ q, ∀ hq : q < widths.length,
      let w := widths.get ⟨q, hq⟩
      let dnext := D + (widths.drop (q + 1)).sum
      (r : ℝ) *
        ((K : ℝ) ^ w * err q +
          (K : ℝ) ^ (dnext + (dnext + w)) * err q / err (q + 1) +
          ((K : ℝ) ^ (dnext + (dnext + w)) * err q / err (q + 1) +
            (K : ℝ) ^ dnext * η ^ w / err (q + 1))) < 1) :
    ∃ c : Bool, ∃ A : Fin r → Finset α,
      (∀ j, τ ≤ (A j).card) ∧
      (∀ j, FiniteDefect.moment (HostNested.colorGraph G c) τ s
        (fun _ : Fin D => unionExcept A j) (A j) ≤ err r) := by
  classical
  have hD0 : 0 < D + widths.sum := by omega
  obtain ⟨c, B, hBcard, hBnested, hBmoment⟩ :=
    HostNested.exists_nested_same_color G (r := r) (θ := L) (s := 0)
      (D := D + widths.sum) (t := t₀) (τ := reserve₀)
      (by omega) hD0 ht₀ (Nat.zero_le t₀) (hL.trans_le hLreserve)
      hη₀ hnestedThreshold hnestedCard
  let S0 : DirectionState (HostNested.colorGraph G c) r 0 L τ τ s
      (D + widths.sum) (err 0) := {
    sets := B
    future_card := fun j _ => hLreserve.trans (hBcard j)
    done_card := by intro j hj; omega
    future_nested := fun j _ hj => hBnested j hj
    future_moment := fun j _ hj => (hBmoment j hj).trans herr0
    done_moment := by intro j hj; omega }
  obtain ⟨Sf, -⟩ := iterate_directions_list (HostNested.colorGraph G c)
    widths err S0 (by simp [hlen]) hr hK hτ hτL hwidth hη hηL hglobal
    herrpos hnum
  have hlen' : widths.length = r := hlen
  rw [hlen'] at Sf
  refine ⟨c, Sf.sets, ?_, ?_⟩
  · intro j
    exact Sf.done_card j (by omega)
  · intro j
    exact Sf.done_moment j (by omega)

end HostDirections
end

/-! ### Upstream module `ErdosProblems/Erdos163/HostSchedule.lean` -/

/-!
# A backward numerical schedule for all-direction DRC

The tuple width at one stage must dominate all later tuple dimensions, while
the error at that stage must be much smaller than the next error.  Building
the lists backwards makes these requirements elementary linear inequalities.
-/

namespace HostSchedule

structure Schedule (D s : ℕ) where
  widths : List ℕ
  exps : List ℕ
  length_exps : exps.length = widths.length + 1
  width_pos : ∀ q, ∀ hq : q < widths.length, 0 < widths.get ⟨q, hq⟩
  width_ge : ∀ q, ∀ hq : q < widths.length, s ≤ widths.get ⟨q, hq⟩
  exp_pos : ∀ q, ∀ hq : q < exps.length, 0 < exps.get ⟨q, hq⟩
  bounds : ∀ q, ∀ hq : q < widths.length,
    let w := widths.get ⟨q, hq⟩
    let dn := D + (widths.drop (q + 1)).sum
    let e := exps.get ⟨q, by omega⟩
    let en := exps.get ⟨q + 1, by omega⟩
    4 * w + 4 ≤ e ∧
      4 * (dn + (dn + w)) + 4 ≤ e - en ∧
      4 * dn + en + 4 ≤ w

def prepend (D s : ℕ) (S : Schedule D s) : Schedule D s := by
  have hlen : 0 < S.exps.length := by
    rw [S.length_exps]
    omega
  let en := S.exps.get ⟨0, hlen⟩
  let dn := D + S.widths.sum
  let w := 100 * (dn + en + s + 1)
  let e := en + 100 * (dn + (dn + w) + w + 1)
  refine {
    widths := w :: S.widths
    exps := e :: S.exps
    length_exps := by simp [S.length_exps]
    width_pos := ?_
    width_ge := ?_
    exp_pos := ?_
    bounds := ?_ }
  · intro q hq
    cases q with
    | zero =>
        change 0 < w
        dsimp [w, dn, en]
        omega
    | succ q =>
        simpa using S.width_pos q (by simpa using hq)
  · intro q hq
    cases q with
    | zero =>
        change s ≤ w
        dsimp [w, dn, en]
        omega
    | succ q =>
        simpa using S.width_ge q (by simpa using hq)
  · intro q hq
    cases q with
    | zero =>
        change 0 < e
        dsimp [e, en]
        omega
    | succ q =>
        simpa using S.exp_pos q (by simpa using hq)
  · intro q hq
    cases q with
    | zero =>
        change 4 * w + 4 ≤ e ∧
          4 * (dn + (dn + w)) + 4 ≤ e - en ∧
          4 * dn + en + 4 ≤ w
        dsimp [w, e, dn, en]
        have hen := S.exp_pos 0 (by rw [S.length_exps]; omega)
        omega
    | succ q =>
        have hold := S.bounds q (by simpa using hq)
        simpa only [List.get_cons_succ, List.drop_succ_cons] using hold

/-- The same backward construction with a caller-supplied positive terminal
error exponent.  Writing it as `extra + 1` keeps positivity definitional. -/
def buildFrom (D s extra : ℕ) : ℕ → Schedule D s
  | 0 => {
      widths := []
      exps := [extra + 1]
      length_exps := by simp
      width_pos := by simp
      width_ge := by simp
      exp_pos := by intro q hq; simp at hq; subst q; simp
      bounds := by simp }
  | Nat.succ r => prepend D s (buildFrom D s extra r)

@[simp] theorem buildFrom_widths_length (D s extra r : ℕ) :
    (buildFrom D s extra r).widths.length = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change (prepend D s (buildFrom D s extra r)).widths.length = r + 1
      simp [prepend, ih]

@[simp] theorem buildFrom_exps_length (D s extra r : ℕ) :
    (buildFrom D s extra r).exps.length = r + 1 := by
  rw [(buildFrom D s extra r).length_exps, buildFrom_widths_length]

theorem buildFrom_width_mem (D s extra r : ℕ) {w : ℕ}
    (hw : w ∈ (buildFrom D s extra r).widths) : 0 < w ∧ s ≤ w := by
  obtain ⟨q, hq⟩ := List.mem_iff_get.mp hw
  subst w
  exact ⟨(buildFrom D s extra r).width_pos q.1 q.2,
    (buildFrom D s extra r).width_ge q.1 q.2⟩

@[simp] theorem buildFrom_final_exp (D s extra r : ℕ) :
    (buildFrom D s extra r).exps.get ⟨r, by
      rw [buildFrom_exps_length]
      omega⟩ = extra + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change (prepend D s (buildFrom D s extra r)).exps.get ⟨r + 1, by
        rw [(prepend D s (buildFrom D s extra r)).length_exps]
        simp [prepend, buildFrom_widths_length]⟩ = extra + 1
      simpa [prepend] using ih

end HostSchedule
/-! ### Upstream module `ErdosProblems/Erdos163/HostDirectionLinear.lean` -/

/-!
# A linear all-direction host lemma

This file instantiates the parameterized all-direction dependent-random-choice
theorem.  Every parameter except the scale is fixed, so the host and all of
its prepared parts grow linearly with the scale.
-/

namespace HostDirectionLinear

theorem pow_mul_inv_pow_le_inv_pow (Z a b e : ℕ) (hZ : 1 ≤ Z)
    (h : a + b ≤ e) :
    (Z : ℝ) ^ a * ((Z : ℝ)⁻¹) ^ e ≤ ((Z : ℝ)⁻¹) ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add]
  have hZpos : (0 : ℝ) < Z := by exact_mod_cast (Nat.zero_lt_one.trans_le hZ)
  have hne : (Z : ℝ) ^ a ≠ 0 := by positivity
  rw [inv_pow]
  calc
    (Z : ℝ) ^ a * (((Z : ℝ) ^ a)⁻¹ *
        ((Z : ℝ)⁻¹) ^ b * ((Z : ℝ)⁻¹) ^ c) =
        (Z : ℝ) ^ a * ((Z : ℝ) ^ a)⁻¹ *
          (((Z : ℝ)⁻¹) ^ b * ((Z : ℝ)⁻¹) ^ c) := by ring
    _ = ((Z : ℝ)⁻¹) ^ b * ((Z : ℝ)⁻¹) ^ c := by
      rw [mul_inv_cancel₀ hne, one_mul]
    _ ≤ ((Z : ℝ)⁻¹) ^ b := by
      have hc : ((Z : ℝ)⁻¹) ^ c ≤ 1 := by
        exact pow_le_one₀ (inv_pos.mpr hZpos).le
          ((inv_le_one₀ hZpos).2 (by exact_mod_cast hZ))
      exact mul_le_of_le_one_right (by positivity) hc

theorem scaled_pow_mul_inv_pow_le (K Z a b e : ℕ) (hZ : 1 ≤ Z)
    (hK : K ≤ Z ^ 4) (h : 4 * a + b ≤ e) :
    (K : ℝ) ^ a * ((Z : ℝ)⁻¹) ^ e ≤ ((Z : ℝ)⁻¹) ^ b := by
  have hKcast : (K : ℝ) ≤ (Z : ℝ) ^ 4 := by
    simpa [Nat.cast_pow] using
      (show (K : ℝ) ≤ (Z ^ 4 : ℕ) by exact_mod_cast hK)
  have hp : (K : ℝ) ^ a ≤ (Z : ℝ) ^ (4 * a) := by
    calc
      (K : ℝ) ^ a ≤ ((Z : ℝ) ^ 4) ^ a :=
        pow_le_pow_left₀ (by positivity) hKcast a
      _ = (Z : ℝ) ^ (4 * a) := by rw [← pow_mul]
  exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    (pow_mul_inv_pow_le_inv_pow Z (4 * a) b e hZ h)

theorem scaled_pow_mul_inv_pow_div_le
    (K Z a b e en : ℕ) (hZ : 1 ≤ Z) (hK : K ≤ Z ^ 4)
    (hen : en ≤ e) (h : 4 * a + b ≤ e - en) :
    (K : ℝ) ^ a * ((Z : ℝ)⁻¹) ^ e / ((Z : ℝ)⁻¹) ^ en ≤
      ((Z : ℝ)⁻¹) ^ b := by
  rw [show e = (e - en) + en by omega, pow_add]
  have hne : ((Z : ℝ)⁻¹) ^ en ≠ 0 := by positivity
  rw [show (K : ℝ) ^ a *
      (((Z : ℝ)⁻¹) ^ (e - en) * ((Z : ℝ)⁻¹) ^ en) =
      ((K : ℝ) ^ a * ((Z : ℝ)⁻¹) ^ (e - en)) *
        ((Z : ℝ)⁻¹) ^ en by ring,
    mul_div_cancel_right₀ _ hne]
  exact scaled_pow_mul_inv_pow_le K Z a b (e - en) hZ hK h

theorem two_mul_inv_pow_succ_le (Z e : ℕ) (hZ : 2 ≤ Z) :
    2 * ((Z : ℝ)⁻¹) ^ (e + 1) ≤ ((Z : ℝ)⁻¹) ^ e := by
  rw [pow_succ]
  have hZpos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have htwo : (2 : ℝ) * (Z : ℝ)⁻¹ ≤ 1 := by
    rw [show (2 : ℝ) * (Z : ℝ)⁻¹ = 2 / Z by rw [div_eq_mul_inv]]
    exact (div_le_one hZpos).2 (by exact_mod_cast hZ)
  calc
    2 * (((Z : ℝ)⁻¹) ^ e * (Z : ℝ)⁻¹) =
        ((Z : ℝ)⁻¹) ^ e * (2 * (Z : ℝ)⁻¹) := by ring
    _ ≤ ((Z : ℝ)⁻¹) ^ e * 1 :=
      mul_le_mul_of_nonneg_left htwo (by positivity)
    _ = _ := by ring

/-- For fixed structural data and any requested reciprocal error scale, there
is a single linear host coefficient.  Every two-colouring of a complete host
of that order has a colour and `r` large parts satisfying all reverse
direction defect moments simultaneously. -/
theorem exists_all_directions_linear
    (r D s T zMin : ℕ) (hr : 2 ≤ r) (hD : 0 < D) (hT : 0 < T)
    (hzMin : 0 < zMin) :
    ∃ C : ℕ, ∃ ε : ℝ,
      0 < C ∧ T ≤ C ∧ 0 < ε ∧ ε ≤ (zMin : ℝ)⁻¹ ∧
      ε * (C : ℝ) ^ D ≤ (T : ℝ) ^ D * (zMin : ℝ)⁻¹ ∧
      ε * (C : ℝ) ^ (6 * D + 10) ≤ 1 ∧
      ∀ m : ℕ, 0 < m →
      ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = C * m →
      ∀ (G : SimpleGraph α) [DecidableRel G.Adj],
        ∃ c : Bool, ∃ A : Fin r → Finset α,
          (∀ j, T * m ≤ (A j).card) ∧
          (∀ j, FiniteDefect.moment (HostNested.colorGraph G c) (T * m) s
            (fun _ : Fin D => HostDirections.unionExcept A j) (A j) ≤ ε) := by
  let S := HostSchedule.buildFrom D s (30 * D + 50) r
  let dim := D + S.widths.sum
  have hexps : S.exps.length = r + 1 := by
    simp [S]
  have he0lt : 0 < S.exps.length := by omega
  have herlt : r < S.exps.length := by omega
  let e0 := S.exps.get ⟨0, he0lt⟩
  let ef := S.exps.get ⟨r, herlt⟩
  let t0 := e0 + 1
  let F := HostNested.reserveFactor t0 ^ (2 * (r - 1))
  let Z := 8 * r + F + 4 ^ dim + zMin + T
  let K := F * Z ^ 2 * 4 ^ dim
  let C := K * T
  let ε : ℝ := ((Z : ℝ)⁻¹) ^ ef
  have hZ8 : 8 * r ≤ Z := by
    change 8 * r ≤ 8 * r + F + 4 ^ dim + zMin + T
    exact ((Nat.le_add_right (8 * r) F).trans
      (Nat.le_add_right (8 * r + F) (4 ^ dim))).trans
        ((Nat.le_add_right (8 * r + F + 4 ^ dim) zMin).trans
          (Nat.le_add_right (8 * r + F + 4 ^ dim + zMin) T))
  have hFZ : F ≤ Z := by
    change F ≤ 8 * r + F + 4 ^ dim + zMin + T
    exact ((Nat.le_add_left F (8 * r)).trans
      (Nat.le_add_right (8 * r + F) (4 ^ dim))).trans
        ((Nat.le_add_right (8 * r + F + 4 ^ dim) zMin).trans
          (Nat.le_add_right (8 * r + F + 4 ^ dim + zMin) T))
  have hfourZ : 4 ^ dim ≤ Z := by
    change 4 ^ dim ≤ 8 * r + F + 4 ^ dim + zMin + T
    omega
  have hzMinZ : zMin ≤ Z := by
    change zMin ≤ 8 * r + F + 4 ^ dim + zMin + T
    exact (Nat.le_add_left zMin (8 * r + F + 4 ^ dim)).trans
      (Nat.le_add_right (8 * r + F + 4 ^ dim + zMin) T)
  have hTZ : T ≤ Z := by
    change T ≤ 8 * r + F + 4 ^ dim + zMin + T
    exact Nat.le_add_left T (8 * r + F + 4 ^ dim + zMin)
  have hZpos : 0 < Z := by omega
  have hZone : 1 ≤ Z := hZpos
  have hZtwo : 2 ≤ Z := by omega
  have hFpos : 0 < F := by
    exact pow_pos (HostNested.reserveFactor_pos t0) _
  have hKpos : 0 < K := by
    exact Nat.mul_pos (Nat.mul_pos hFpos (pow_pos hZpos 2)) (pow_pos (by omega) dim)
  have hKZ : K ≤ Z ^ 4 := by
    dsimp [K]
    calc
      F * Z ^ 2 * 4 ^ dim ≤ Z * Z ^ 2 * Z := by gcongr
      _ = Z ^ 4 := by ring
  have hefpos : 0 < ef := by
    dsimp [ef]
    exact S.exp_pos r herlt
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  have hεsmall : ε ≤ (zMin : ℝ)⁻¹ := by
    have hZposR : (0 : ℝ) < Z := by exact_mod_cast hZpos
    have hzMinposR : (0 : ℝ) < zMin := by exact_mod_cast hzMin
    have hbase : (Z : ℝ)⁻¹ ≤ (zMin : ℝ)⁻¹ := by
      exact inv_anti₀ hzMinposR (by exact_mod_cast hzMinZ)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hefpos)
    rw [show ε = ((Z : ℝ)⁻¹) ^ ef by rfl, hk, pow_succ]
    have hpow : ((Z : ℝ)⁻¹) ^ k ≤ 1 := by
      exact pow_le_one₀ (by positivity)
        ((inv_le_one₀ hZposR).2 (by exact_mod_cast hZone))
    exact (mul_le_of_le_one_left (by positivity) hpow).trans hbase
  have hefEq : ef = 30 * D + 51 := by
    dsimp [ef, S]
    simpa [Nat.add_assoc] using
      HostSchedule.buildFrom_final_exp D s (30 * D + 50) r
  have hεC : ε * (C : ℝ) ^ D ≤
      (T : ℝ) ^ D * (zMin : ℝ)⁻¹ := by
    have hscaled : (K : ℝ) ^ D * ((Z : ℝ)⁻¹) ^ ef ≤
        (Z : ℝ)⁻¹ := by
      simpa using scaled_pow_mul_inv_pow_le K Z D 1 ef hZone hKZ (by omega)
    have hnonneg : (0 : ℝ) ≤ (T : ℝ) ^ D := by positivity
    calc
      ε * (C : ℝ) ^ D =
          (T : ℝ) ^ D * ((K : ℝ) ^ D * ((Z : ℝ)⁻¹) ^ ef) := by
            dsimp [ε, C]
            push_cast
            rw [mul_pow]
            ring
      _ ≤ (T : ℝ) ^ D * (Z : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hscaled hnonneg
      _ ≤ (T : ℝ) ^ D * (zMin : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (by
          exact inv_anti₀ (by exact_mod_cast hzMin)
            (by exact_mod_cast hzMinZ)) hnonneg
  have hCZ : C ≤ Z ^ 5 := by
    dsimp [C]
    calc
      K * T ≤ Z ^ 4 * Z := Nat.mul_le_mul hKZ hTZ
      _ = Z ^ 5 := by ring
  have hstrong : ε * (C : ℝ) ^ (6 * D + 10) ≤ 1 := by
    let p := 6 * D + 10
    have hp : 5 * p ≤ ef := by dsimp [p]; omega
    have hCcast : (C : ℝ) ≤ (Z : ℝ) ^ 5 := by
      exact_mod_cast hCZ
    have hCpow : (C : ℝ) ^ p ≤ (Z : ℝ) ^ (5 * p) := by
      calc
        (C : ℝ) ^ p ≤ ((Z : ℝ) ^ 5) ^ p :=
          pow_le_pow_left₀ (by positivity) hCcast p
        _ = (Z : ℝ) ^ (5 * p) := by rw [← pow_mul]
    have hcancel := pow_mul_inv_pow_le_inv_pow Z (5 * p) 0 ef hZone (by omega)
    calc
      ε * (C : ℝ) ^ (6 * D + 10) ≤
          ((Z : ℝ)⁻¹) ^ ef * (Z : ℝ) ^ (5 * p) := by
            dsimp [ε, p]
            gcongr
      _ = (Z : ℝ) ^ (5 * p) * ((Z : ℝ)⁻¹) ^ ef := by ring
      _ ≤ ((Z : ℝ)⁻¹) ^ 0 := hcancel
      _ = 1 := by simp
  refine ⟨C, ε, Nat.mul_pos hKpos hT,
    (by dsimp [C]; exact Nat.le_mul_of_pos_left T hKpos), hεpos, hεsmall, hεC,
    hstrong, ?_⟩
  intro m hm α _ _ hcard G _
  let τ := T * m
  let L := Z * τ
  let reserve0 := Z * 4 ^ dim * L
  let err : ℕ → ℝ := fun q =>
    if hq : q < S.exps.length then ((Z : ℝ)⁻¹) ^ S.exps.get ⟨q, hq⟩
    else ε
  have hτpos : 0 < τ := Nat.mul_pos hT hm
  have hLpos : 0 < L := Nat.mul_pos hZpos hτpos
  have hreserve0pos : 0 < reserve0 :=
    Nat.mul_pos (Nat.mul_pos hZpos (pow_pos (by omega) dim)) hLpos
  have herr_get (q : ℕ) (hq : q < S.exps.length) :
      err q = ((Z : ℝ)⁻¹) ^ S.exps.get ⟨q, hq⟩ := by
    simp [err, hq]
  have herr_r : err r = ε := by
    rw [herr_get r herlt]
  have hCcard : F * reserve0 = C * m := by
    dsimp [reserve0, L, τ, C, K]
    ring
  have hglobalEq : K * τ = C * m := by
    dsimp [τ, C]
    ring
  have hdim : D + S.widths.sum = dim := rfl
  have hsmall : (r : ℝ) * (4 * ((Z : ℝ)⁻¹)) < 1 := by
    have hZposR : (0 : ℝ) < Z := by exact_mod_cast hZpos
    rw [show (r : ℝ) * (4 * (Z : ℝ)⁻¹) = (r * 4) / Z by
      rw [div_eq_mul_inv]; ring]
    apply (div_lt_one hZposR).2
    have hlt : 4 * r < Z := (by omega : 4 * r < 8 * r).trans_le hZ8
    exact_mod_cast (by simpa [mul_comm] using hlt)
  have hinv4le : ((Z : ℝ)⁻¹) ^ 4 ≤ (Z : ℝ)⁻¹ := by
    rw [show (4 : ℕ) = 1 + 3 by omega, pow_add, pow_one]
    have hZposR : (0 : ℝ) < Z := by exact_mod_cast hZpos
    have hp : ((Z : ℝ)⁻¹) ^ 3 ≤ 1 :=
      pow_le_one₀ (by positivity)
        ((inv_le_one₀ hZposR).2 (by exact_mod_cast hZone))
    exact mul_le_of_le_one_right (by positivity) hp
  have hnum : ∀ q, ∀ hq : q < S.widths.length,
      let w := S.widths.get ⟨q, hq⟩
      let dn := D + (S.widths.drop (q + 1)).sum
      (r : ℝ) *
        ((K : ℝ) ^ w * err q +
          (K : ℝ) ^ (dn + (dn + w)) * err q / err (q + 1) +
          ((K : ℝ) ^ (dn + (dn + w)) * err q / err (q + 1) +
            (K : ℝ) ^ dn * ((Z : ℝ)⁻¹) ^ w / err (q + 1))) < 1 := by
    intro q hq
    let w := S.widths.get ⟨q, hq⟩
    let dn := D + (S.widths.drop (q + 1)).sum
    have hwidthLen : S.widths.length = r := by simp [S]
    have hqr : q < r := by simpa [hwidthLen] using hq
    have hqexp : q < S.exps.length := by rw [hexps]; omega
    have hq1exp : q + 1 < S.exps.length := by rw [hexps]; omega
    let e := S.exps.get ⟨q, hqexp⟩
    let en := S.exps.get ⟨q + 1, hq1exp⟩
    have hb := S.bounds q hq
    change 4 * w + 4 ≤ e ∧
        4 * (dn + (dn + w)) + 4 ≤ e - en ∧
        4 * dn + en + 4 ≤ w at hb
    have heren : err q = ((Z : ℝ)⁻¹) ^ e := by
      simpa [e] using herr_get q hqexp
    have heren1 : err (q + 1) = ((Z : ℝ)⁻¹) ^ en := by
      simpa [en] using herr_get (q + 1) hq1exp
    have henen : en ≤ e := by omega
    have hwen : en ≤ w := by omega
    have h1 : (K : ℝ) ^ w * err q ≤ ((Z : ℝ)⁻¹) ^ 4 := by
      rw [heren]
      exact scaled_pow_mul_inv_pow_le K Z w 4 e hZone hKZ hb.1
    have h2 : (K : ℝ) ^ (dn + (dn + w)) * err q / err (q + 1) ≤
        ((Z : ℝ)⁻¹) ^ 4 := by
      rw [heren, heren1]
      exact scaled_pow_mul_inv_pow_div_le K Z (dn + (dn + w)) 4 e en
        hZone hKZ henen hb.2.1
    have h3 : (K : ℝ) ^ dn * ((Z : ℝ)⁻¹) ^ w / err (q + 1) ≤
        ((Z : ℝ)⁻¹) ^ 4 := by
      rw [heren1]
      apply scaled_pow_mul_inv_pow_div_le K Z dn 4 w en hZone hKZ hwen
      omega
    calc
      (r : ℝ) *
          ((K : ℝ) ^ w * err q +
            (K : ℝ) ^ (dn + (dn + w)) * err q / err (q + 1) +
            ((K : ℝ) ^ (dn + (dn + w)) * err q / err (q + 1) +
              (K : ℝ) ^ dn * ((Z : ℝ)⁻¹) ^ w / err (q + 1))) ≤
          (r : ℝ) * (4 * ((Z : ℝ)⁻¹) ^ 4) := by
            gcongr
            linarith
      _ ≤ (r : ℝ) * (4 * (Z : ℝ)⁻¹) := by gcongr
      _ < 1 := hsmall
  have herrpos : ∀ q, q ≤ S.widths.length → 0 < err q := by
    intro q hq
    have hqexp : q < S.exps.length := by
      rw [S.length_exps]
      omega
    rw [herr_get q hqexp]
    positivity
  obtain ⟨c, A, hAcard, hAmoment⟩ :=
    HostDirections.exists_all_directions_of_list_parameters G
      (r := r) (D := D) (s := s) (t₀ := t0) (L := L)
      (reserve₀ := reserve0) (τ := τ) (K := K)
      (η := (Z : ℝ)⁻¹) (η₀ := (Z : ℝ)⁻¹) S.widths err
      (hr := hr) (hlen := by simp [S]) (hD := hD)
      (hwidth := fun w hw =>
        HostSchedule.buildFrom_width_mem D s (30 * D + 50) r hw)
      (ht₀ := by dsimp [t0]; omega) (hL := hLpos)
      (hLreserve := by
        dsimp [reserve0]
        exact Nat.le_mul_of_pos_left L
          (Nat.mul_pos hZpos (pow_pos (by omega) dim)))
      (hτ := hτpos) (hτL := by dsimp [L]; exact Nat.le_mul_of_pos_left τ hZpos)
      (hK := hKpos) (hη := by positivity) (hηL := by
        dsimp [L, τ]
        have hZneR : (Z : ℝ) ≠ 0 := by positivity
        norm_num [Nat.cast_mul]
        field_simp
        norm_num)
      (hη₀ := by positivity)
      (hnestedThreshold := by
        dsimp [reserve0, L]
        rw [hdim]
        have hZneR : (Z : ℝ) ≠ 0 := by positivity
        have h4ne : (4 : ℝ) ^ dim ≠ 0 := by positivity
        norm_num [Nat.cast_mul, Nat.cast_pow]
        field_simp
        rw [← mul_pow]
        norm_num)
      (hnestedCard := by
        rw [hcard]
        simpa [F] using hCcard.le)
      (hglobal := by rw [hcard, hglobalEq])
      (herr0 := by
        have he0 : err 0 = ((Z : ℝ)⁻¹) ^ e0 := by
          simpa [e0] using herr_get 0 he0lt
        rw [he0]
        exact two_mul_inv_pow_succ_le Z e0 hZtwo)
      (herrpos := herrpos)
      (hnum := hnum)
  refine ⟨c, A, ?_, ?_⟩
  · simpa [τ] using hAcard
  · intro j
    simpa [τ, herr_r] using hAmoment j

end HostDirectionLinear
/-! ### Upstream module `ErdosProblems/Erdos163/Decomposition.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 163: geometric decomposition of a degenerate target

This file proves the deterministic target-graph preparation used in Lee's
embedding argument.  Repeatedly retain the vertices having at least `4*d`
neighbors in the current set.  Degeneracy and the handshaking identity imply
that the retained set has at most half the vertices.
-/

open _root_.Finset

namespace Decomposition

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Degree of `x` into the finite vertex set `S`. -/
def degreeIn (H : SimpleGraph α) [DecidableRel H.Adj]
    (S : Finset α) (x : α) : ℕ :=
  (S.filter fun y => H.Adj x y).card

omit [DecidableEq α] [Fintype α] in
/-- The induced-graph degree is the elementary filtered degree used in the
definition of degeneracy. -/
theorem degree_induce_finset (H : SimpleGraph α) [DecidableRel H.Adj]
    (S : Finset α) (x : S) :
    (H.induce (S : Set α)).degree x = degreeIn H S x := by
  classical
  unfold SimpleGraph.degree SimpleGraph.neighborFinset degreeIn
  rw [Set.toFinset_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact
    { toFun := fun y => ⟨y.1.1, Finset.mem_filter.mpr ⟨y.1.2, y.2⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun y => by ext; rfl
      right_inv := fun y => by ext; rfl }

/-- Removing one vertex from an induced graph gives the induced graph on the
erased finset, up to the canonical equivalence of the two nested subtypes. -/
noncomputable def eraseInduceIso (H : SimpleGraph α) [DecidableRel H.Adj]
    (S : Finset α) {x : α} (hx : x ∈ S) :
    (H.induce (S : Set α)).induce ({(⟨x, hx⟩ : S)}ᶜ) ≃g
      H.induce ((S.erase x : Finset α) : Set α) where
  toEquiv :=
    { toFun := fun y => ⟨y.1.1, by
        have hyS : y.1.1 ∈ S := y.1.2
        have hyx : y.1.1 ≠ x := by
          intro h
          apply y.2
          simpa [Set.mem_singleton_iff, Subtype.ext_iff] using h
        exact Finset.mem_erase.mpr ⟨hyx, hyS⟩⟩
      invFun := fun y => ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, by
        have hyx : y.1 ≠ x := (Finset.mem_erase.mp y.2).1
        simpa [Set.mem_singleton_iff, Subtype.ext_iff] using hyx⟩
      left_inv := fun y => by ext; rfl
      right_inv := fun y => by ext; rfl }
  map_rel_iff' := by
    intro a b
    rfl

omit [DecidableEq α] in
/-- A `d`-degenerate graph has at most `d|S|` edges in every induced vertex
set `S`. -/
theorem card_induced_edges_le (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) (hdeg : IsDegenerateAtMost H d) (S : Finset α) :
    #(H.induce (S : Set α)).edgeFinset ≤ d * S.card := by
  classical
  exact Finset.strongInduction
    (p := fun S => #(H.induce (S : Set α)).edgeFinset ≤ d * S.card)
    (fun S ih => by
      by_cases hS : S.Nonempty
      · obtain ⟨x, hxS, hxdeg⟩ := hdeg S hS
        let K := H.induce (S : Set α)
        let xs : S := ⟨x, hxS⟩
        have hdegree : K.degree xs ≤ d := by
          change (H.induce (S : Set α)).degree xs ≤ d
          rw [degree_induce_finset]
          unfold degreeIn
          change #(@Finset.filter α (fun y => H.Adj x y)
            (fun y => Classical.propDecidable (H.Adj x y)) S) ≤ d at hxdeg
          have hfilter :
              S.filter (fun y => H.Adj x y) =
                @Finset.filter α (fun y => H.Adj x y)
                  (fun y => Classical.propDecidable (H.Adj x y)) S := by
            ext y
            simp
          rw [hfilter]
          exact hxdeg
        have hdel :
            #(K.induce ({xs}ᶜ : Set S)).edgeFinset =
              #K.edgeFinset - K.degree xs := by
          rw [SimpleGraph.card_edgeFinset_induce_compl_singleton,
            SimpleGraph.card_edgeFinset_deleteIncidenceSet]
        have hiso :
            #(K.induce ({xs}ᶜ : Set S)).edgeFinset =
              #(H.induce ((S.erase x : Finset α) : Set α)).edgeFinset := by
          exact (eraseInduceIso H S hxS).card_edgeFinset_eq
        have hrest :
            #(H.induce ((S.erase x : Finset α) : Set α)).edgeFinset ≤
              d * (S.erase x).card :=
          ih (S.erase x) (Finset.erase_ssubset hxS)
        have hdegree_edges : K.degree xs ≤ #K.edgeFinset :=
          K.degree_le_card_edgeFinset xs
        have hsplit :
            #K.edgeFinset =
              #(H.induce ((S.erase x : Finset α) : Set α)).edgeFinset + K.degree xs := by
          rw [← hiso, hdel, Nat.sub_add_cancel hdegree_edges]
        change #K.edgeFinset ≤ d * S.card
        rw [hsplit]
        calc
          #(H.induce ((S.erase x : Finset α) : Set α)).edgeFinset + K.degree xs
              ≤ d * (S.erase x).card + d := Nat.add_le_add hrest hdegree
          _ = d * S.card := by
            rw [← Finset.card_erase_add_one hxS, Nat.mul_add]
            simp
      · simp only [Finset.not_nonempty_iff_eq_empty] at hS
        subst S
        change #(H.induce (∅ : Set α)).edgeFinset ≤ d * #(∅ : Finset α)
        have hempty : (H.induce (∅ : Set α)).edgeFinset = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ a b => simp
        rw [hempty]
        simp) S

omit [DecidableEq α] [Fintype α] in
/-- Handshaking on an induced finset, stated using `degreeIn`. -/
theorem sum_degreeIn_eq_twice_edges (H : SimpleGraph α) [DecidableRel H.Adj]
    (S : Finset α) :
    ∑ x ∈ S, degreeIn H S x = 2 * #(H.induce (S : Set α)).edgeFinset := by
  classical
  rw [← (H.induce (S : Set α)).sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro x hx
  exact (degree_induce_finset H S x).symm

omit [DecidableEq α] in
/-- Consequently, the degree sum in every vertex subset is at most
`2*d*|S|`. -/
theorem sum_degreeIn_le (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) (hdeg : IsDegenerateAtMost H d) (S : Finset α) :
    ∑ x ∈ S, degreeIn H S x ≤ 2 * d * S.card := by
  rw [sum_degreeIn_eq_twice_edges]
  calc
    2 * #(H.induce (S : Set α)).edgeFinset ≤ 2 * (d * S.card) :=
      Nat.mul_le_mul_left 2 (card_induced_edges_le H d hdeg S)
    _ = 2 * d * S.card := by simp [Nat.mul_assoc]

/-- Vertices whose current internal degree is at least `4*d`. -/
def high (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) (S : Finset α) : Finset α :=
  S.filter fun x => 4 * d ≤ degreeIn H S x

omit [DecidableEq α] [Fintype α] in
theorem high_subset (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) (S : Finset α) : high H d S ⊆ S :=
  filter_subset _ _

omit [DecidableEq α] in
/-- At least half the current vertices disappear at each high-degree pruning
step. -/
theorem twice_card_high_le (H : SimpleGraph α) [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d) (S : Finset α) :
    2 * (high H d S).card ≤ S.card := by
  classical
  have hlocal : ∀ x ∈ high H d S, 4 * d ≤ degreeIn H S x := by
    simp [high]
  have hsum_low :
      4 * d * (high H d S).card ≤ ∑ x ∈ S, degreeIn H S x := by
    calc
      4 * d * (high H d S).card =
          ∑ x ∈ high H d S, 4 * d := by
            simp [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ ∑ x ∈ high H d S, degreeIn H S x :=
        Finset.sum_le_sum hlocal
      _ ≤ ∑ x ∈ S, degreeIn H S x :=
        Finset.sum_le_sum_of_subset_of_nonneg (high_subset H d S) (fun _ _ _ => by omega)
  have hbound := hsum_low.trans (sum_degreeIn_le H d hdeg S)
  have hfour :
      4 * d * (high H d S).card =
        (2 * d) * (2 * (high H d S).card) := by ring
  rw [hfour] at hbound
  exact Nat.le_of_mul_le_mul_left hbound (by omega)

/-- The nested filtration obtained by repeatedly retaining the high-degree
vertices. -/
def levels (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ) : ℕ → Finset α
  | 0 => Finset.univ
  | i + 1 => high H d (levels H d i)

omit [DecidableEq α] in
@[simp] theorem levels_zero (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ) :
    levels H d 0 = Finset.univ := rfl

omit [DecidableEq α] in
@[simp] theorem levels_succ (H : SimpleGraph α) [DecidableRel H.Adj]
    (d i : ℕ) : levels H d (i + 1) = high H d (levels H d i) := rfl

omit [DecidableEq α] in
theorem levels_antitone (H : SimpleGraph α) [DecidableRel H.Adj] (d i : ℕ) :
    levels H d (i + 1) ⊆ levels H d i :=
  high_subset H d _

omit [DecidableEq α] in
theorem twice_card_levels_succ_le (H : SimpleGraph α) [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d) (i : ℕ) :
    2 * (levels H d (i + 1)).card ≤ (levels H d i).card := by
  exact twice_card_high_le H hd hdeg _

omit [DecidableEq α] in
/-- Quantitative geometric decay of the filtration. -/
theorem pow_mul_card_levels_le (H : SimpleGraph α) [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d) (i : ℕ) :
    2 ^ i * (levels H d i).card ≤ Fintype.card α := by
  induction i with
  | zero => simp
  | succ i ih =>
      calc
        2 ^ (i + 1) * (levels H d (i + 1)).card =
            2 ^ i * (2 * (levels H d (i + 1)).card) := by ring
        _ ≤ 2 ^ i * (levels H d i).card :=
          Nat.mul_le_mul_left _ (twice_card_levels_succ_le H hd hdeg i)
        _ ≤ Fintype.card α := ih

omit [DecidableEq α] in
/-- Later filtration levels are contained in earlier ones. -/
theorem levels_subset_of_le (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) {i j : ℕ} (hij : i ≤ j) : levels H d j ⊆ levels H d i := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih => exact (levels_antitone H d j).trans ih

omit [DecidableEq α] in
/-- The filtration is empty by the ambient cardinality index. -/
theorem levels_card_eq_empty (H : SimpleGraph α) [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d) :
    levels H d (Fintype.card α) = ∅ := by
  rw [← Finset.card_eq_zero]
  by_contra hcard
  have hpos : 1 ≤ (levels H d (Fintype.card α)).card :=
    Nat.one_le_iff_ne_zero.mpr hcard
  have hdecay := pow_mul_card_levels_le H hd hdeg (Fintype.card α)
  have hpow : 2 ^ Fintype.card α ≤ Fintype.card α := by
    calc
      2 ^ Fintype.card α = 2 ^ Fintype.card α * 1 := by simp
      _ ≤ 2 ^ Fintype.card α * (levels H d (Fintype.card α)).card :=
        Nat.mul_le_mul_left _ hpos
      _ ≤ Fintype.card α := hdecay
  exact Nat.not_le_of_lt (Fintype.card α).lt_two_pow_self hpow

omit [DecidableEq α] in
/-- The bounded search used to assign a pruning layer always has a witness. -/
theorem layerSearch_exists (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) (x : α) :
    ∃ i, i = Fintype.card α ∨ x ∉ levels H d (i + 1) :=
  ⟨Fintype.card α, Or.inl rfl⟩

/-- First pruning step at which a vertex disappears, with the ambient
cardinality as a bounded-search sentinel. -/
noncomputable def layerIndex (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) (x : α) : ℕ :=
  Nat.find (layerSearch_exists H d x)

theorem layerIndex_spec (H : SimpleGraph α) [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d) (x : α) :
    x ∉ levels H d (layerIndex H d x + 1) := by
  rcases Nat.find_spec (layerSearch_exists H d x) with hsentinel | hexit
  · rw [layerIndex, hsentinel]
    intro hx
    have hsub := levels_subset_of_le H d (Nat.le_succ (Fintype.card α)) hx
    rw [levels_card_eq_empty H hd hdeg] at hsub
    simp at hsub
  · exact hexit

theorem layerIndex_le_card (H : SimpleGraph α) [DecidableRel H.Adj]
    {d : ℕ} (_hd : 1 ≤ d) (_hdeg : IsDegenerateAtMost H d) (x : α) :
    layerIndex H d x ≤ Fintype.card α := by
  exact Nat.find_min' (layerSearch_exists H d x) (Or.inl rfl)

theorem mem_levels_layerIndex (H : SimpleGraph α) [DecidableRel H.Adj]
    {d : ℕ} (_hd : 1 ≤ d) (_hdeg : IsDegenerateAtMost H d) (x : α) :
    x ∈ levels H d (layerIndex H d x) := by
  let hsearch := layerSearch_exists H d x
  change x ∈ levels H d (Nat.find hsearch)
  cases hfind : Nat.find hsearch with
  | zero => simp
  | succ i =>
      have hi : i < Nat.find hsearch := by omega
      have hmin := Nat.find_min hsearch hi
      exact Classical.not_not.mp (fun hnot => hmin (Or.inr hnot))

/-- A vertex has fewer than `4*d` neighbors whose layer is no earlier than
its own layer.  This is the forward-degree property used by the embedding
algorithm. -/
theorem card_forward_neighbors_lt (H : SimpleGraph α) [DecidableRel H.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d) (x : α) :
    (Finset.univ.filter fun y =>
      H.Adj x y ∧ layerIndex H d x ≤ layerIndex H d y).card < 4 * d := by
  classical
  let i := layerIndex H d x
  have hxi : x ∈ levels H d i := mem_levels_layerIndex H hd hdeg x
  have hxnext : x ∉ levels H d (i + 1) := layerIndex_spec H hd hdeg x
  have hxlow : degreeIn H (levels H d i) x < 4 * d := by
    rw [levels_succ, high] at hxnext
    simp only [Finset.mem_filter, hxi, true_and] at hxnext
    exact Nat.lt_of_not_ge hxnext
  have hsub :
      (Finset.univ.filter fun y => H.Adj x y ∧ i ≤ layerIndex H d y) ⊆
        (levels H d i).filter fun y => H.Adj x y := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hylayer := mem_levels_layerIndex H hd hdeg y
    have hyi := levels_subset_of_le H d hy.2 hylayer
    exact Finset.mem_filter.mpr ⟨hyi, hy.1⟩
  exact (Finset.card_le_card hsub).trans_lt hxlow

end Decomposition
end

/-! ### Upstream module `ErdosProblems/Erdos163/TargetParts.lean` -/

/-!
# Ordered occupied parts of the target graph

The part of a target vertex records its geometric pruning layer and one
proper colour.  We retain only occupied pairs.  A lexicographic order on
vertices, with the original vertex as a final tie-breaker, makes every edge
point from an earlier part to a later part exactly as required by the greedy
embedding theorem.
-/

namespace TargetParts

noncomputable section

abbrev PartKey (n d : ℕ) := Fin (n + 1) × Fin (d + 1)

instance partKeyLinearOrder (n d : ℕ) : LinearOrder (PartKey n d) :=
  LinearOrder.lift' toLex (fun _ _ h => h)

def boundedKey {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) (x : Fin n) : PartKey n d :=
  (layer x, c x)

def OccupiedPart {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) :=
  {p : PartKey n d // ∃ x, boundedKey layer c x = p}

instance {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) : Fintype (OccupiedPart layer c) :=
  Fintype.ofFinset
    (Finset.univ.filter fun p : PartKey n d => ∃ x, boundedKey layer c x = p)
    (by
      intro p
      constructor
      · intro hp
        exact (Finset.mem_filter.mp hp).2
      · intro hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

instance {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) : LinearOrder (OccupiedPart layer c) :=
  LinearOrder.lift' Subtype.val Subtype.val_injective

def part {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) (x : Fin n) : OccupiedPart layer c :=
  ⟨boundedKey layer c x, ⟨x, rfl⟩⟩

def layerOf {n d : ℕ} {layer : Fin n → Fin (n + 1)}
    {c : Fin n → Fin (d + 1)} (p : OccupiedPart layer c) : ℕ :=
  p.1.1.1

def colorOf {n d : ℕ} {layer : Fin n → Fin (n + 1)}
    {c : Fin n → Fin (d + 1)} (p : OccupiedPart layer c) : Fin (d + 1) :=
  p.1.2

@[simp] theorem layerOf_part {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) (x : Fin n) :
    layerOf (part layer c x) = (layer x).1 := rfl

@[simp] theorem colorOf_part {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) (x : Fin n) :
    colorOf (part layer c x) = c x := rfl

@[implicit_reducible]
def vertexOrder {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) : LinearOrder (Fin n) :=
  LinearOrder.lift'
    (fun x => toLex (part layer c x, x))
    (fun _ _ h => congrArg (fun z => (ofLex z).2) h)

theorem part_ne_of_color_ne {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) {x y : Fin n} (h : c x ≠ c y) :
    part layer c x ≠ part layer c y := by
  intro heq
  exact h <| by simpa using congrArg colorOf heq

theorem vertex_lt_iff_part_lt_of_ne
    {n d : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) {x y : Fin n}
    (hne : part layer c x ≠ part layer c y) :
    @LT.lt (Fin n) (vertexOrder layer c).toLT x y ↔
      part layer c x < part layer c y := by
  change Prod.Lex (· < ·) (· < ·)
      (part layer c x, x) (part layer c y, y) ↔ _
  rw [Prod.lex_iff]
  constructor
  · rintro (h | ⟨heq, -⟩)
    · exact h
    · exact (hne heq).elim
  · exact Or.inl

theorem layer_le_of_part_lt
    {n d : ℕ} {layer : Fin n → Fin (n + 1)}
    {c : Fin n → Fin (d + 1)} {p q : OccupiedPart layer c}
    (h : p < q) : layerOf p ≤ layerOf q := by
  change Prod.Lex (· < ·) (· < ·) p.1 q.1 at h
  rw [Prod.lex_iff] at h
  rcases h with h | ⟨heq, h⟩
  · exact h.le
  · exact le_of_eq (congrArg Fin.val heq)

theorem forwardNeighbors_subset_ge_layer
    {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hcolor : ∀ ⦃x y⦄, H.Adj x y → c x ≠ c y)
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (x : Fin n) :
    letI := vertexOrder layer c
    RandomGreedy.forwardNeighbors H x ⊆
      Finset.univ.filter fun y =>
        H.Adj x y ∧ Decomposition.layerIndex H d x ≤
          Decomposition.layerIndex H d y := by
  let := vertexOrder layer c
  intro y hy
  have hyAdj : H.Adj x y := (Finset.mem_filter.mp hy).2.1
  have hyLt : @LT.lt (Fin n) (vertexOrder layer c).toLT x y := by
    exact (Finset.mem_filter.mp hy).2.2
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ y, hyAdj, ?_⟩
  have hp : part layer c x < part layer c y :=
    (vertex_lt_iff_part_lt_of_ne layer c
      (part_ne_of_color_ne layer c (hcolor hyAdj))).mp hyLt
  have hpLayer := layer_le_of_part_lt hp
  simpa only [layerOf_part, hlayer] using hpLayer

theorem forwardNeighbors_card_le
    {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hcolor : ∀ ⦃x y⦄, H.Adj x y → c x ≠ c y)
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (x : Fin n) :
    letI := vertexOrder layer c
    (RandomGreedy.forwardNeighbors H x).card ≤
      4 * d := by
  let := vertexOrder layer c
  exact (Finset.card_le_card
    (forwardNeighbors_subset_ge_layer H layer c hcolor hlayer x)).trans
      (Nat.le_of_lt (Decomposition.card_forward_neighbors_lt H hd hdeg x))

theorem partVertices_subset_level
    {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (x : Fin n) :
    RandomGreedy.partVertices (part layer c) x ⊆
      Decomposition.levels H d (layer x).1 := by
  intro y hy
  have hpartEq := (Finset.mem_filter.mp hy).2
  have hlayEq : (layer y).1 = (layer x).1 := by
    simpa using congrArg layerOf hpartEq
  have hyLevel := Decomposition.mem_levels_layerIndex H hd hdeg y
  rw [← hlayer y, hlayEq] at hyLevel
  exact hyLevel

theorem pow_mul_partVertices_card_le
    {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (x : Fin n) :
    2 ^ (layer x).1 * (RandomGreedy.partVertices (part layer c) x).card ≤ n := by
  calc
    2 ^ (layer x).1 * (RandomGreedy.partVertices (part layer c) x).card ≤
        2 ^ (layer x).1 * (Decomposition.levels H d (layer x).1).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card
        (partVertices_subset_level H hd hdeg layer c hlayer x))
    _ ≤ Fintype.card (Fin n) :=
      Decomposition.pow_mul_card_levels_le H hd hdeg (layer x).1
    _ = n := Fintype.card_fin n

end
end TargetParts
/-! ### Upstream module `ErdosProblems/Erdos163/TargetWeights.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Geometric weights for the target layers

Lee assigns mass which is constant on blocks of target layers.  The two
elementary estimates below give both the finite total mass and the summable
ratio between a layer size and its assigned mass.
-/

open _root_.Finset

namespace TargetWeights

noncomputable section

def blockWeight (L i : ℕ) : ℝ := (1 / 2 : ℝ) ^ (i / L)

theorem blockWeight_le_one (L i : ℕ) : blockWeight L i ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The block-constant geometric series has total mass at most `2L`. -/
theorem sum_range_blockWeight_le {L : ℕ} (hL : 0 < L) (m : ℕ) :
    ∑ i ∈ Finset.range m, blockWeight L i ≤ 2 * L := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hm : m ≤ L
      · calc
          (∑ i ∈ Finset.range m, blockWeight L i) ≤
              ∑ _i ∈ Finset.range m, (1 : ℝ) := by
            exact Finset.sum_le_sum fun i hi => blockWeight_le_one L i
          _ = m := by simp
          _ ≤ 2 * L := by exact_mod_cast (hm.trans (by omega : L ≤ 2 * L))
      · have hLm : L < m := Nat.lt_of_not_ge hm
        let k := m - L
        have hk : k < m := by dsimp [k]; omega
        have hmEq : L + k = m := by dsimp [k]; omega
        have hshift : ∀ i,
            blockWeight L (L + i) = (1 / 2 : ℝ) * blockWeight L i := by
          intro i
          simp only [blockWeight, Nat.add_div_left i hL, pow_succ]
          ring
        rw [← hmEq, Finset.sum_range_add]
        simp_rw [hshift]
        rw [← Finset.mul_sum]
        have hfirst : (∑ i ∈ Finset.range L, blockWeight L i) ≤ L := by
          calc
            (∑ i ∈ Finset.range L, blockWeight L i) ≤
                ∑ _i ∈ Finset.range L, (1 : ℝ) := by
              exact Finset.sum_le_sum fun i hi => blockWeight_le_one L i
            _ = L := by simp
        have htail := ih k hk
        have hhalf : (1 / 2 : ℝ) *
            (∑ i ∈ Finset.range k, blockWeight L i) ≤ L := by
          calc
            (1 / 2 : ℝ) * (∑ i ∈ Finset.range k, blockWeight L i) ≤
                (1 / 2 : ℝ) * (2 * L) :=
              mul_le_mul_of_nonneg_left htail (by norm_num)
            _ = L := by ring
        exact (add_le_add hfirst hhalf).trans_eq (by ring)

theorem block_le_index {L i : ℕ} (_hL : 0 < L) : i / L ≤ i := by
  exact Nat.div_le_self i L

theorem twice_block_le_index {L i : ℕ} (hL : 2 ≤ L) : 2 * (i / L) ≤ i := by
  have hmul := Nat.div_mul_le_self i L
  have : 2 * (i / L) ≤ L * (i / L) := Nat.mul_le_mul_right (i / L) hL
  exact this.trans (by simpa [Nat.mul_comm] using hmul)

theorem blockGrowth_div_pow_le {L i : ℕ} (hL : 2 ≤ L) :
    (2 : ℝ) ^ (i / L) / (2 : ℝ) ^ i ≤ blockWeight L i := by
  let b := i / L
  have hbi : b ≤ i := block_le_index (by omega : 0 < L)
  have htwice : 2 * b ≤ i := twice_block_le_index hL
  have hpow : (2 : ℝ) ^ i = 2 ^ b * 2 ^ (i - b) := by
    rw [← pow_add, Nat.add_sub_of_le hbi]
  have heq : (2 : ℝ) ^ b / (2 : ℝ) ^ i = (1 / 2 : ℝ) ^ (i - b) := by
    rw [hpow, one_div_pow]
    field_simp
  rw [heq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

def mass {n d : ℕ} {layer : Fin n → Fin (n + 1)}
    {c : Fin n → Fin (d + 1)} (L Q : ℕ)
    (p : TargetParts.OccupiedPart layer c) : ℝ :=
  1 / ((Q : ℝ) * (2 : ℝ) ^ (TargetParts.layerOf p / L))

theorem mass_pos {n d : ℕ} {layer : Fin n → Fin (n + 1)}
    {c : Fin n → Fin (d + 1)} {L Q : ℕ} (hQ : 0 < Q)
    (p : TargetParts.OccupiedPart layer c) : 0 < mass L Q p := by
  unfold mass
  positivity

/-- Passing from occupied pairs to all layer-colour pairs and summing the
block-geometric series gives the total-mass estimate. -/
theorem sum_mass_le {n d L Q : ℕ} (hL : 0 < L)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1)) :
    ∑ p : TargetParts.OccupiedPart layer c, mass L Q p ≤
      ((d + 1 : ℕ) : ℝ) * (2 * L : ℕ) / Q := by
  let f : TargetParts.PartKey n d → ℝ := fun p =>
    1 / ((Q : ℝ) * (2 : ℝ) ^ (p.1.1 / L))
  have hsub : ∑ p : TargetParts.OccupiedPart layer c, f p.1 ≤
      ∑ p : TargetParts.PartKey n d, f p := by
    rw [← Finset.sum_image]
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p hp hnot
      dsimp [f]
      positivity
    · intro a ha b hb hab
      exact Subtype.ext hab
  calc
    (∑ p : TargetParts.OccupiedPart layer c, mass L Q p) =
        ∑ p : TargetParts.OccupiedPart layer c, f p.1 := by rfl
    _ ≤ ∑ p : TargetParts.PartKey n d, f p := hsub
    _ = ∑ l : Fin (n + 1), ∑ _j : Fin (d + 1),
        1 / ((Q : ℝ) * (2 : ℝ) ^ (l.1 / L)) := by
      rw [Fintype.sum_prod_type]
    _ = ((d + 1 : ℕ) : ℝ) *
        (∑ l : Fin (n + 1), blockWeight L l.1) / Q := by
      have hterm : ∀ l : Fin (n + 1),
          1 / ((Q : ℝ) * (2 : ℝ) ^ (l.1 / L)) = blockWeight L l.1 / Q := by
        intro l
        simp only [blockWeight]
        rw [one_div_pow]
        field_simp
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      calc
        (∑ l : Fin (n + 1), ((d + 1 : ℕ) : ℝ) *
            (blockWeight L l.1 / Q)) =
            ((d + 1 : ℕ) : ℝ) *
              (∑ l : Fin (n + 1), blockWeight L l.1 / Q) := by
                rw [Finset.mul_sum]
        _ = ((d + 1 : ℕ) : ℝ) *
              (∑ l : Fin (n + 1), blockWeight L l.1) / Q := by
                norm_num [Nat.cast_add]
                rw [← Finset.sum_div]
                exact (mul_div_assoc _ _ _).symm
    _ = ((d + 1 : ℕ) : ℝ) *
        (∑ l ∈ Finset.range (n + 1), blockWeight L l) / Q := by
      rw [Fin.sum_univ_eq_sum_range]
    _ ≤ ((d + 1 : ℕ) : ℝ) * (2 * L : ℕ) / Q := by
      gcongr
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        sum_range_blockWeight_le hL (n + 1)

def threshold {n d : ℕ} {layer : Fin n → Fin (n + 1)}
    {c : Fin n → Fin (d + 1)} (L Q τ : ℕ)
    (p : TargetParts.OccupiedPart layer c) : ℕ :=
  ⌊mass L Q p * τ / 4⌋₊

theorem real_half_le_floor {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hlt := Nat.lt_floor_add_one x
  have hfloor0 : (0 : ℝ) ≤ ⌊x⌋₊ := by positivity
  nlinarith

theorem blockPow_le_layerPow {L i : ℕ} (hL : 0 < L) :
    2 ^ (i / L) ≤ 2 ^ i := by
  exact Nat.pow_le_pow_right (by omega) (block_le_index hL)

/-- With a base host reserve at least `8Q` times the target order, the
integer threshold attached to a part is at least twice that part's size. -/
theorem twice_partVertices_le_threshold
    {n d L Q τ : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (hL : 0 < L) (hQ : 0 < Q) (hτ : 8 * Q * n ≤ τ)
    (x : Fin n) :
    2 * (RandomGreedy.partVertices (TargetParts.part layer c) x).card ≤
      threshold L Q τ (TargetParts.part layer c x) := by
  let b := 2 ^ ((layer x).1 / L)
  let z := (RandomGreedy.partVertices (TargetParts.part layer c) x).card
  have hb : b ≤ 2 ^ (layer x).1 := blockPow_le_layerPow hL
  have hz := TargetParts.pow_mul_partVertices_card_le
    H hd hdeg layer c hlayer x
  have hbz : b * z ≤ n := by
    exact (Nat.mul_le_mul_right z hb).trans hz
  have hnat : 2 * z * (4 * (Q * b)) ≤ τ := by
    calc
      2 * z * (4 * (Q * b)) = 8 * Q * (b * z) := by ring
      _ ≤ 8 * Q * n := Nat.mul_le_mul_left (8 * Q) hbz
      _ ≤ τ := hτ
  apply Nat.le_floor
  change ((2 * z : ℕ) : ℝ) ≤ mass L Q (TargetParts.part layer c x) * τ / 4
  have hden : (0 : ℝ) < 4 * ((Q : ℝ) * (b : ℝ)) := by positivity
  rw [mass]
  simp only [TargetParts.layerOf_part]
  have hbR : (2 : ℝ) ^ ((layer x).1 / L) = (b : ℝ) := by
    norm_num [b]
  rw [hbR]
  change ((2 * z : ℕ) : ℝ) ≤ (1 / ((Q : ℝ) * (b : ℝ))) * τ / 4
  rw [show (1 / ((Q : ℝ) * (b : ℝ))) * τ / 4 =
      (τ : ℝ) / (4 * ((Q : ℝ) * (b : ℝ))) by ring]
  apply (le_div_iff₀ hden).2
  exact_mod_cast hnat

theorem threshold_pos
    {n d L Q τ : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (hL : 0 < L) (hQ : 0 < Q) (hτ : 8 * Q * n ≤ τ)
    (p : TargetParts.OccupiedPart layer c) : 0 < threshold L Q τ p := by
  obtain ⟨x, hx⟩ := p.property
  have hpx : TargetParts.part layer c x = p := Subtype.ext hx
  rw [← hpx]
  have hnonempty : 0 <
      (RandomGreedy.partVertices (TargetParts.part layer c) x).card := by
    rw [Finset.card_pos]
    exact ⟨x, by simp [RandomGreedy.partVertices]⟩
  exact (by omega : 0 < 2 *
    (RandomGreedy.partVertices (TargetParts.part layer c) x).card).trans_le
      (twice_partVertices_le_threshold H hd hdeg layer c hlayer hL hQ hτ x)

theorem threshold_le_mass_mul
    {n d L Q τ : ℕ} (layer : Fin n → Fin (n + 1))
    (c : Fin n → Fin (d + 1)) (p : TargetParts.OccupiedPart layer c) :
    (threshold L Q τ p : ℝ) ≤ mass L Q p * τ / 4 := by
  apply Nat.floor_le
  unfold mass
  positivity

theorem mass_mul_div_eight_le_threshold
    {n d L Q τ : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (hL : 0 < L) (hQ : 0 < Q) (hτ : 8 * Q * n ≤ τ)
    (p : TargetParts.OccupiedPart layer c) :
    mass L Q p * τ / 8 ≤ (threshold L Q τ p : ℝ) := by
  have hx : (2 : ℝ) ≤ mass L Q p * τ / 4 := by
    obtain ⟨x, hp⟩ := p.property
    have hpx : TargetParts.part layer c x = p := Subtype.ext hp
    have hcard : 0 <
        (RandomGreedy.partVertices (TargetParts.part layer c) x).card := by
      rw [Finset.card_pos]
      exact ⟨x, by simp [RandomGreedy.partVertices]⟩
    have htwo : 2 ≤ threshold L Q τ (TargetParts.part layer c x) :=
      (by omega : 2 ≤ 2 *
        (RandomGreedy.partVertices (TargetParts.part layer c) x).card).trans
        (twice_partVertices_le_threshold H hd hdeg layer c hlayer hL hQ hτ x)
    rw [← hpx]
    exact (Nat.cast_le.2 htwo).trans
      (threshold_le_mass_mul layer c _)
  have := real_half_le_floor hx
  calc
    mass L Q p * τ / 8 = (mass L Q p * τ / 4) / 2 := by ring
    _ ≤ (threshold L Q τ p : ℝ) := by simpa [threshold] using this

/-- The target decomposition makes the reciprocal-mass contribution
summable: layer `i` has at most `n / 2^i` vertices, whereas its reciprocal
mass grows only like `2^(i/L)`. -/
theorem sum_blockPow_layer_le
    {n d L : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (hL : 2 ≤ L) :
    ∑ x : Fin n, (2 : ℝ) ^ ((layer x).1 / L) ≤ (2 * L : ℕ) * n := by
  rw [← Fintype.sum_fiberwise layer
    (fun x : Fin n => (2 : ℝ) ^ ((layer x).1 / L))]
  have hfiber : ∀ l : Fin (n + 1),
      Fintype.card {x : Fin n // layer x = l} ≤
        (Decomposition.levels H d l.1).card := by
    intro l
    let f := fun x : {x : Fin n // layer x = l} =>
      (⟨x.1, by
        have hx := Decomposition.mem_levels_layerIndex H hd hdeg x.1
        have hlval : (layer x.1).1 = l.1 := congrArg Fin.val x.property
        rw [← hlayer x.1, hlval] at hx
        exact hx⟩ : ↥(Decomposition.levels H d l.1))
    have hinj : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (by simpa [f] using congrArg Subtype.val hab)
    have hc := Fintype.card_le_of_injective f hinj
    simpa only [Fintype.card_coe] using hc
  have hterm : ∀ l : Fin (n + 1),
      (∑ x : {x : Fin n // layer x = l},
          (2 : ℝ) ^ ((layer x.1).1 / L)) ≤
        (n : ℝ) * blockWeight L l.1 := by
    intro l
    have hlevel := Decomposition.pow_mul_card_levels_le H hd hdeg l.1
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ l.1 := by positivity
    have hlevelR : ((Decomposition.levels H d l.1).card : ℝ) ≤
        (n : ℝ) / (2 : ℝ) ^ l.1 := by
      apply (le_div_iff₀ hpowpos).2
      have hlevel' : (Decomposition.levels H d l.1).card * 2 ^ l.1 ≤ n := by
        simpa [Nat.mul_comm] using hlevel
      exact_mod_cast hlevel'
    have hfiberR : (Fintype.card {x : Fin n // layer x = l} : ℝ) ≤
        ((Decomposition.levels H d l.1).card : ℝ) := by
      exact_mod_cast hfiber l
    have hratio := blockGrowth_div_pow_le hL (i := l.1)
    calc
      (∑ x : {x : Fin n // layer x = l},
          (2 : ℝ) ^ ((layer x.1).1 / L)) =
          (Fintype.card {x : Fin n // layer x = l} : ℝ) *
            (2 : ℝ) ^ (l.1 / L) := by
        simp only [show ∀ x : {x : Fin n // layer x = l},
          (layer x.1).1 = l.1 from fun x => congrArg Fin.val x.property,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((Decomposition.levels H d l.1).card : ℝ) *
            (2 : ℝ) ^ (l.1 / L) :=
        mul_le_mul_of_nonneg_right hfiberR (by positivity)
      _ ≤ ((n : ℝ) / (2 : ℝ) ^ l.1) *
            (2 : ℝ) ^ (l.1 / L) :=
        mul_le_mul_of_nonneg_right hlevelR (by positivity)
      _ = (n : ℝ) *
            ((2 : ℝ) ^ (l.1 / L) / (2 : ℝ) ^ l.1) := by ring
      _ ≤ (n : ℝ) * blockWeight L l.1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
  calc
    (∑ l : Fin (n + 1),
        ∑ x : {x : Fin n // layer x = l},
          (2 : ℝ) ^ ((layer x.1).1 / L)) ≤
      ∑ l : Fin (n + 1), (n : ℝ) * blockWeight L l.1 :=
        Finset.sum_le_sum fun l hl => hterm l
    _ = (n : ℝ) *
        (∑ i ∈ Finset.range (n + 1), blockWeight L i) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    _ ≤ (n : ℝ) * (2 * L : ℕ) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          sum_range_blockWeight_le (by omega : 0 < L) (n + 1)) (by positivity)
    _ = ((2 * L : ℕ) : ℝ) * n := by ring

theorem sum_two_div_threshold_le
    {n d L Q τ : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (hL : 2 ≤ L) (hQ : 0 < Q) (hτ : 8 * Q * n ≤ τ) :
    ∑ x : Fin n,
        2 / (threshold L Q τ (TargetParts.part layer c x) : ℝ) ≤
      (32 : ℝ) * Q * L * n / τ := by
  have hpoint : ∀ x : Fin n,
      2 / (threshold L Q τ (TargetParts.part layer c x) : ℝ) ≤
        (16 : ℝ) * Q * (2 : ℝ) ^ ((layer x).1 / L) / τ := by
    intro x
    have hlower := mass_mul_div_eight_le_threshold H hd hdeg layer c hlayer
      (by omega : 0 < L) hQ hτ (TargetParts.part layer c x)
    have hmass := mass_pos (L := L) hQ (TargetParts.part layer c x)
    have hτpos : (0 : ℝ) < τ := by
      have hn : 0 < n := x.pos
      exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 8 * Q * n) hτ)
    have hthresholdR : (0 : ℝ) < threshold L Q τ
        (TargetParts.part layer c x) := by
      exact_mod_cast threshold_pos H hd hdeg layer c hlayer
        (by omega : 0 < L) hQ hτ _
    apply (div_le_iff₀ hthresholdR).2
    have hden : (0 : ℝ) < (Q : ℝ) *
        (2 : ℝ) ^ ((layer x).1 / L) := by positivity
    rw [mass, TargetParts.layerOf_part] at hlower hmass
    have hrewrite : (16 : ℝ) * Q *
          (2 : ℝ) ^ ((layer x).1 / L) / τ *
          (mass L Q (TargetParts.part layer c x) * τ / 8) = 2 := by
      rw [mass, TargetParts.layerOf_part]
      field_simp
      ring
    calc
      (2 : ℝ) ≤ (16 : ℝ) * Q * (2 : ℝ) ^ ((layer x).1 / L) / τ *
          (mass L Q (TargetParts.part layer c x) * τ / 8) :=
        le_of_eq hrewrite.symm
      _ ≤ (16 : ℝ) * Q * (2 : ℝ) ^ ((layer x).1 / L) / τ *
          threshold L Q τ (TargetParts.part layer c x) :=
        mul_le_mul_of_nonneg_left hlower (by positivity)
  calc
    (∑ x : Fin n,
        2 / (threshold L Q τ (TargetParts.part layer c x) : ℝ)) ≤
      ∑ x : Fin n,
        (16 : ℝ) * Q * (2 : ℝ) ^ ((layer x).1 / L) / τ :=
      Finset.sum_le_sum fun x hx => hpoint x
    _ = ((16 : ℝ) * Q / τ) *
        ∑ x : Fin n, (2 : ℝ) ^ ((layer x).1 / L) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ ((16 : ℝ) * Q / τ) * ((2 * L : ℕ) * n) :=
      mul_le_mul_of_nonneg_left
        (sum_blockPow_layer_le H hd hdeg layer hlayer hL) (by positivity)
    _ = (32 : ℝ) * Q * L * n / τ := by
      push_cast
      ring

end
end TargetWeights
end

/-! ### Upstream module `ErdosProblems/Erdos136/McDiarmid.lean` -/

/-!
# A finite weighted McDiarmid inequality

This file proves bounded-differences concentration for an arbitrary finite product
distribution.  The coordinates may have different probability weights (and hence the
specialization to `Bool` includes independent, non-identically distributed biased coins).

The proof is finite and elementary apart from Hoeffding's lemma, for which we use the
proved theorem in Mathlib.  All probabilities below are represented explicitly as finite
weighted sums, so consumers do not have to set up measure-theoretic independence.
-/

namespace Erdos136
namespace McDiarmid

open _root_.Finset _root_.Function _root_.MeasureTheory _root_.ProbabilityTheory _root_.Real

attribute [local instance] Classical.propDecidable

noncomputable section

variable {α : Type*} [Fintype α]

/-- The mass of a point in a finite product distribution. -/
def productMass {n : ℕ} (w : Fin n → α → ℝ) (x : Fin n → α) : ℝ :=
  ∏ i, w i (x i)

/-- The (normalized, when the coordinate weights are normalized) weighted expectation. -/
def weightedMean {n : ℕ} (w : Fin n → α → ℝ) (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ x, productMass w x * f x

/-- A finite probability measure associated to normalized real weights. -/
def finiteWeightMeasure [MeasurableSpace α] (w : α → ℝ) : Measure α :=
  Measure.sum fun a ↦ ENNReal.ofReal (w a) • Measure.dirac a

lemma finiteWeightMeasure_isProbability [MeasurableSpace α] (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    IsProbabilityMeasure (finiteWeightMeasure w) := by
  unfold finiteWeightMeasure
  apply HasSum.isProbabilityMeasure_sum_dirac hw0
  simpa [hw1] using hasSum_fintype w

lemma integral_finiteWeightMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (g : α → ℝ) :
    ∫ a, g a ∂finiteWeightMeasure w = ∑ a, w a * g a := by
  rw [finiteWeightMeasure, integral_sum_dirac (by simp)]
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, tsum_fintype]

/-- Hoeffding's lemma for a finite normalized weighted sum. -/
lemma finite_weighted_hoeffding [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (g : α → ℝ) (lo hi lam : ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hg : ∀ a, g a ∈ Set.Icc lo hi) :
    ∑ a, w a * exp (lam * (g a - ∑ z, w z * g z)) ≤
      exp (((hi - lo) / 2) ^ 2 * lam ^ 2 / 2) := by
  let μ := finiteWeightMeasure w
  let : IsProbabilityMeasure μ := finiteWeightMeasure_isProbability w hw0 hw1
  have hmeas : AEMeasurable g μ := AEMeasurable.of_discrete
  have hmem : ∀ᵐ a ∂μ, g a ∈ Set.Icc lo hi := Filter.Eventually.of_forall hg
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ) hmeas hmem
  have hmgf := hsub.mgf_le lam
  rw [mgf, integral_finiteWeightMeasure w hw0] at hmgf
  rw [integral_finiteWeightMeasure w hw0] at hmgf
  have hlohi : lo ≤ hi := by
    let a : α := Classical.choice (inferInstance : Nonempty α)
    exact (hg a).1.trans (hg a).2
  simpa [μ, abs_of_nonneg (sub_nonneg.mpr hlohi)] using hmgf

/-- Hoeffding's lemma in the form useful for bounded differences: only the pairwise
oscillation of the finite random variable is specified. -/
lemma finite_weighted_hoeffding_of_pairwise [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (g : α → ℝ) (b lam : ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (hb : 0 ≤ b)
    (hosc : ∀ a z, |g a - g z| ≤ b) :
    ∑ a, w a * exp (lam * (g a - ∑ z, w z * g z)) ≤
      exp (b ^ 2 * lam ^ 2 / 8) := by
  let S : Finset ℝ := Finset.univ.image g
  have hS : S.Nonempty := by
    let a : α := Classical.choice (inferInstance : Nonempty α)
    exact ⟨g a, Finset.mem_image_of_mem g (Finset.mem_univ a)⟩
  let lo : ℝ := S.min' hS
  let hi : ℝ := S.max' hS
  have hgIcc : ∀ a, g a ∈ Set.Icc lo hi := by
    intro a
    exact ⟨Finset.min'_le S (g a) (Finset.mem_image_of_mem g (Finset.mem_univ a)),
      Finset.le_max' S (g a) (Finset.mem_image_of_mem g (Finset.mem_univ a))⟩
  have hwidth0 : 0 ≤ hi - lo := sub_nonneg.mpr (Finset.min'_le_max' S hS)
  have hwidth : hi - lo ≤ b := by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    dsimp [hi, lo]
    rw [← ha, ← hz]
    exact (le_abs_self (g a - g z)).trans (hosc a z)
  refine (finite_weighted_hoeffding w g lo hi lam hw0 hw1 hgIcc).trans ?_
  apply Real.exp_le_exp.mpr
  have hsquare : (hi - lo) ^ 2 ≤ b ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hsquare (sq_nonneg lam)
  nlinarith

/-! ## Finite product identities -/

lemma sum_fin_succ_eq {n : ℕ} {β : Type*} [AddCommMonoid β]
    (F : (Fin (n + 1) → α) → β) :
    ∑ x, F x = ∑ a : α, ∑ y : Fin n → α, F (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp]
  exact Fintype.sum_prod_type _

omit [Fintype α] in
@[simp] lemma productMass_cons {n : ℕ} (w : Fin (n + 1) → α → ℝ)
    (a : α) (y : Fin n → α) :
    productMass w (Fin.cons a y) =
      w 0 a * productMass (fun i z ↦ w i.succ z) y := by
  simp [productMass, Fin.prod_univ_succ]

/-- Average over the first coordinate, retaining the remaining coordinates. -/
def sectionAverage {n : ℕ} (w : Fin (n + 1) → α → ℝ)
    (f : (Fin (n + 1) → α) → ℝ) (y : Fin n → α) : ℝ :=
  ∑ a, w 0 a * f (Fin.cons a y)

lemma weightedMean_succ {n : ℕ} (w : Fin (n + 1) → α → ℝ)
    (f : (Fin (n + 1) → α) → ℝ) :
    weightedMean w f =
      weightedMean (fun i z ↦ w i.succ z) (sectionAverage w f) := by
  simp only [weightedMean, sum_fin_succ_eq, productMass_cons, sectionAverage]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma sectionAverage_boundedDiff {n : ℕ} (w : Fin (n + 1) → α → ℝ)
    (f : (Fin (n + 1) → α) → ℝ) (b : Fin (n + 1) → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hbd : ∀ i (x y : Fin (n + 1) → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b i) :
    ∀ i (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) →
      |sectionAverage w f x - sectionAverage w f y| ≤ b i.succ := by
  intro i x y hxy
  rw [sectionAverage, sectionAverage, ← Finset.sum_sub_distrib]
  calc
    |∑ a, (w 0 a * f (Fin.cons a x) - w 0 a * f (Fin.cons a y))|
        ≤ ∑ a, |w 0 a * f (Fin.cons a x) - w 0 a * f (Fin.cons a y)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, w 0 a * |f (Fin.cons a x) - f (Fin.cons a y)| := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 0 a)]
    _ ≤ ∑ a, w 0 a * b i.succ := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (hw0 0 a)
          apply hbd i.succ
          intro j hj
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
              exact hxy j (fun h ↦ hj (congrArg (fun k : Fin n ↦ k.succ) h))
    _ = b i.succ := by rw [← Finset.sum_mul, hw1]; simp

omit [Fintype α] in
lemma productMass_nonneg {n : ℕ} (w : Fin n → α → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (x : Fin n → α) :
    0 ≤ productMass w x := by
  exact Finset.prod_nonneg fun i _ ↦ hw0 i (x i)

/-! ## Exponential moments and the tail bound -/

/-- The centered exponential-moment estimate behind McDiarmid's inequality. -/
theorem expMomentBound [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (w : Fin n → α → ℝ)
    (f : (Fin n → α) → ℝ) (b : Fin n → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hb : ∀ i, 0 ≤ b i)
    (hbd : ∀ i (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b i)
    (lam : ℝ) :
    ∑ x, productMass w x * exp (lam * (f x - weightedMean w f)) ≤
      exp (lam ^ 2 / 8 * ∑ i, b i ^ 2) := by
  induction n with
  | zero => simp [productMass, weightedMean]
  | succ n ih =>
      let wt : Fin n → α → ℝ := fun i a ↦ w i.succ a
      let g : (Fin n → α) → ℝ := sectionAverage w f
      let μ : ℝ := weightedMean w f
      have hmean : weightedMean wt g = μ := by
        exact (weightedMean_succ w f).symm
      have hi := ih wt g (fun i ↦ b i.succ)
        (fun i a ↦ hw0 i.succ a) (fun i ↦ hw1 i.succ) (fun i ↦ hb i.succ)
        (sectionAverage_boundedDiff w f b hw0 hw1 hbd)
      rw [hmean] at hi
      have hsection (y : Fin n → α) :
          ∑ a, w 0 a * exp (lam * (f (Fin.cons a y) - μ)) ≤
            exp (b 0 ^ 2 * lam ^ 2 / 8) * exp (lam * (g y - μ)) := by
        have hosc : ∀ a z : α,
            |f (Fin.cons a y) - f (Fin.cons z y)| ≤ b 0 := by
          intro a z
          apply hbd 0
          intro j hj
          cases j using Fin.cases with
          | zero => exact (hj rfl).elim
          | succ j => rfl
        have hh := finite_weighted_hoeffding_of_pairwise
          (w 0) (fun a ↦ f (Fin.cons a y)) (b 0) lam
          (hw0 0) (hw1 0) (hb 0) hosc
        have hfactor :
            ∑ a, w 0 a * exp (lam * (f (Fin.cons a y) - μ)) =
              exp (lam * (g y - μ)) *
                ∑ a, w 0 a * exp
                  (lam * (f (Fin.cons a y) - ∑ z, w 0 z * f (Fin.cons z y))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          have hexp :
              lam * (f (Fin.cons a y) - μ) =
                lam * (g y - μ) +
                  lam * (f (Fin.cons a y) - ∑ z, w 0 z * f (Fin.cons z y)) := by
            dsimp [g, sectionAverage]
            ring
          rw [hexp, Real.exp_add]
          ring
        rw [hfactor]
        calc
          exp (lam * (g y - μ)) *
                ∑ a, w 0 a * exp
                  (lam * (f (Fin.cons a y) - ∑ z, w 0 z * f (Fin.cons z y)))
              ≤ exp (lam * (g y - μ)) * exp (b 0 ^ 2 * lam ^ 2 / 8) :=
                mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
          _ = exp (b 0 ^ 2 * lam ^ 2 / 8) * exp (lam * (g y - μ)) := by ring
      calc
        ∑ x, productMass w x * exp (lam * (f x - weightedMean w f))
            = ∑ y, productMass wt y *
                ∑ a, w 0 a * exp (lam * (f (Fin.cons a y) - μ)) := by
              rw [sum_fin_succ_eq, Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro y _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a _
              rw [productMass_cons]
              dsimp [wt, μ]
              ring
        _ ≤ ∑ y, productMass wt y *
              (exp (b 0 ^ 2 * lam ^ 2 / 8) * exp (lam * (g y - μ))) := by
              apply Finset.sum_le_sum
              intro y _
              exact mul_le_mul_of_nonneg_left (hsection y)
                (productMass_nonneg wt (fun i a ↦ hw0 i.succ a) y)
        _ = exp (b 0 ^ 2 * lam ^ 2 / 8) *
              ∑ y, productMass wt y * exp (lam * (g y - μ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _
              ring
        _ ≤ exp (b 0 ^ 2 * lam ^ 2 / 8) *
              exp (lam ^ 2 / 8 * ∑ i : Fin n, b i.succ ^ 2) :=
              mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _)
        _ = exp (lam ^ 2 / 8 * ∑ i : Fin (n + 1), b i ^ 2) := by
              rw [← Real.exp_add, Fin.sum_univ_succ]
              congr 1
              ring

lemma sum_productMass_eq_one (n : ℕ) (w : Fin n → α → ℝ)
    (hw1 : ∀ i, ∑ a, w i a = 1) :
    ∑ x, productMass w x = 1 := by
  induction n with
  | zero => simp [productMass]
  | succ n ih =>
      rw [sum_fin_succ_eq]
      simp_rw [productMass_cons, ← Finset.mul_sum]
      rw [← Finset.sum_mul, hw1 0]
      simp only [one_mul]
      simpa using ih (fun i a ↦ w i.succ a) (fun i ↦ hw1 i.succ)

/-- Weighted mass of an event in the finite product space. -/
def eventMass {n : ℕ} (w : Fin n → α → ℝ) (E : Set (Fin n → α)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ E), productMass w x

lemma eventMass_univ {n : ℕ} (w : Fin n → α → ℝ)
    (hw1 : ∀ i, ∑ a, w i a = 1) :
    eventMass w Set.univ = 1 := by
  simp [eventMass, sum_productMass_eq_one n w hw1]

lemma eventMass_mono {n : ℕ} (w : Fin n → α → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) {E F : Set (Fin n → α)} (hEF : E ⊆ F) :
    eventMass w E ≤ eventMass w F := by
  unfold eventMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hEF hx.2⟩
  · intro x _ _
    exact productMass_nonneg w hw0 x

lemma eventMass_le_one {n : ℕ} (w : Fin n → α → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (E : Set (Fin n → α)) : eventMass w E ≤ 1 := by
  rw [← eventMass_univ w hw1]
  exact eventMass_mono w hw0 (Set.subset_univ E)

/-- The elementary union bound for the explicit finite product mass. -/
lemma eventMass_union_le {n : ℕ} (w : Fin n → α → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (E F : Set (Fin n → α)) :
    eventMass w (E ∪ F) ≤ eventMass w E + eventMass w F := by
  simp only [eventMass, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F <;>
    simp [hxE, hxF, productMass_nonneg w hw0 x]

/-- Finite union bound, useful for turning one McDiarmid estimate into simultaneous
control of polynomially many bad events. -/
lemma eventMass_biUnion_le_sum {n : ℕ} {ι : Type*}
    (w : Fin n → α → ℝ) (hw0 : ∀ i a, 0 ≤ w i a)
    (s : Finset ι) (E : ι → Set (Fin n → α)) :
    eventMass w (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, eventMass w (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eventMass]
  | @insert i s his ih =>
      have hset : (⋃ j ∈ insert i s, E j) = E i ∪ ⋃ j ∈ s, E j := by
        ext x
        simp
      rw [hset, Finset.sum_insert his]
      exact (eventMass_union_le w hw0 (E i) (⋃ j ∈ s, E j)).trans
        (add_le_add (le_refl _) ih)

/-- Upper-tail McDiarmid inequality for an arbitrary normalized finite product distribution.
The positivity assumption merely excludes the degenerate all-zero bounded-difference budget. -/
theorem mcdiarmid_upper [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (w : Fin n → α → ℝ)
    (f : (Fin n → α) → ℝ) (b : Fin n → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hb : ∀ i, 0 ≤ b i)
    (hbd : ∀ i (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b i)
    (t : ℝ) (ht : 0 ≤ t) (hS : 0 < ∑ i, b i ^ 2) :
    eventMass w {x | weightedMean w f + t ≤ f x} ≤
      exp (-2 * t ^ 2 / ∑ i, b i ^ 2) := by
  let S : ℝ := ∑ i, b i ^ 2
  let lam : ℝ := 4 * t / S
  have hlam : 0 ≤ lam := div_nonneg (mul_nonneg (by norm_num) ht) hS.le
  have hpoint : ∀ x ∈ Finset.univ.filter
      (fun x : Fin n → α ↦ x ∈ {x | weightedMean w f + t ≤ f x}),
      productMass w x * exp (lam * t) ≤
        productMass w x * exp (lam * (f x - weightedMean w f)) := by
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (productMass_nonneg w hw0 x)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hlam
    have hevent := (Finset.mem_filter.mp hx).2
    change weightedMean w f + t ≤ f x at hevent
    linarith
  have hmarkov :
      eventMass w {x | weightedMean w f + t ≤ f x} * exp (lam * t) ≤
        ∑ x, productMass w x * exp (lam * (f x - weightedMean w f)) := by
    calc
      eventMass w {x | weightedMean w f + t ≤ f x} * exp (lam * t)
          = ∑ x ∈ Finset.univ.filter
              (fun x : Fin n → α ↦ x ∈ {x | weightedMean w f + t ≤ f x}),
                productMass w x * exp (lam * t) := by
            simp only [eventMass, Finset.sum_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter
              (fun x : Fin n → α ↦ x ∈ {x | weightedMean w f + t ≤ f x}),
                productMass w x * exp (lam * (f x - weightedMean w f)) := by
            exact Finset.sum_le_sum hpoint
      _ ≤ ∑ x, productMass w x * exp (lam * (f x - weightedMean w f)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro x _ _
            exact mul_nonneg (productMass_nonneg w hw0 x) (Real.exp_nonneg _)
  have hmom := expMomentBound n w f b hw0 hw1 hb hbd lam
  have hdiv : eventMass w {x | weightedMean w f + t ≤ f x} ≤
      exp (lam ^ 2 / 8 * S) / exp (lam * t) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans (by simpa [S] using hmom)
  calc
    eventMass w {x | weightedMean w f + t ≤ f x}
        ≤ exp (lam ^ 2 / 8 * S) / exp (lam * t) := hdiv
    _ = exp (lam ^ 2 / 8 * S - lam * t) := by rw [Real.exp_sub]
    _ = exp (-2 * t ^ 2 / ∑ i, b i ^ 2) := by
      congr 1
      dsimp [lam, S]
      field_simp
      ring

/-- Degenerate-safe upper-tail form.  When all difference bounds vanish, the event has
mass at most one, which is exactly the right-hand side under Lean's division-by-zero
convention. -/
theorem mcdiarmid_upper_all [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (w : Fin n → α → ℝ)
    (f : (Fin n → α) → ℝ) (b : Fin n → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hb : ∀ i, 0 ≤ b i)
    (hbd : ∀ i (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b i)
    (t : ℝ) (ht : 0 ≤ t) :
    eventMass w {x | weightedMean w f + t ≤ f x} ≤
      exp (-2 * t ^ 2 / ∑ i, b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hnonneg.eq_or_lt with hzero | hpos
  · have hzero' : ∑ i, b i ^ 2 = 0 := hzero.symm
    simpa [hzero'] using eventMass_le_one w hw0 hw1
      {x | weightedMean w f + t ≤ f x}
  · exact mcdiarmid_upper n w f b hw0 hw1 hb hbd t ht hpos

@[simp] lemma weightedMean_neg {n : ℕ} (w : Fin n → α → ℝ)
    (f : (Fin n → α) → ℝ) :
    weightedMean w (fun x ↦ -f x) = -weightedMean w f := by
  simp only [weightedMean, mul_neg, Finset.sum_neg_distrib]

/-- Lower-tail McDiarmid inequality. -/
theorem mcdiarmid_lower_all [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (w : Fin n → α → ℝ)
    (f : (Fin n → α) → ℝ) (b : Fin n → ℝ)
    (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (hb : ∀ i, 0 ≤ b i)
    (hbd : ∀ i (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b i)
    (t : ℝ) (ht : 0 ≤ t) :
    eventMass w {x | f x ≤ weightedMean w f - t} ≤
      exp (-2 * t ^ 2 / ∑ i, b i ^ 2) := by
  have hbd_neg : ∀ i (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) →
      |(-f x) - (-f y)| ≤ b i := by
    intro i x y hxy
    simpa only [neg_sub_neg, abs_neg] using
      hbd i y x (fun j hj ↦ (hxy j hj).symm)
  have h := mcdiarmid_upper_all n w (fun x ↦ -f x) b
    hw0 hw1 hb hbd_neg t ht
  have hset : {x | f x ≤ weightedMean w f - t} =
      {x | weightedMean w (fun x ↦ -f x) + t ≤ -f x} := by
    ext x
    simp only [Set.mem_ofPred_eq, weightedMean_neg]
    constructor <;> intro hx <;> linarith
  rw [hset]
  exact h

/-! ## Independent biased Bernoulli specialization -/

end
end McDiarmid
end Erdos136

/-! ### Upstream module `ErdosProblems/Erdos163/HostPartition.lean` -/

/-!
# Target-dependent random host partition

For the Erdős--Burr corollary we may choose the final host buckets after the
target graph is known.  We therefore only need simultaneous lower-tail
control of the finitely many bucket sizes and common-neighbour sets actually
used by that target.  This file develops the finite product-space sampling
lemma for a label distribution with a waste label.
-/

namespace HostPartition

attribute [local instance] Classical.propDecidable

noncomputable section

variable {P : Type u} [Fintype P] [DecidableEq P]

local instance optionMeasurableSpace : MeasurableSpace (Option P) := ⊤
local instance optionMeasurableSingletonClass :
    MeasurableSingletonClass (Option P) := ⟨fun _ => trivial⟩

/-- The one-coordinate distribution which gives label `p` mass `q p` and
puts the unused mass on `none`. -/
def labelWeight (q : P → ℝ) : Option P → ℝ
  | none => 1 - ∑ p, q p
  | some p => q p

omit [DecidableEq P] in
theorem labelWeight_nonneg (q : P → ℝ)
    (hq : ∀ p, 0 ≤ q p) (hqsum : ∑ p, q p ≤ 1) :
    ∀ z, 0 ≤ labelWeight q z := by
  intro z
  cases z with
  | none => simp [labelWeight, sub_nonneg.mpr hqsum]
  | some p => simpa [labelWeight] using hq p

omit [DecidableEq P] in
theorem labelWeight_sum_one (q : P → ℝ) :
    ∑ z : Option P, labelWeight q z = 1 := by
  rw [Fintype.sum_option]
  simp [labelWeight]

/-- Number of active coordinates receiving one prescribed label. -/
def sampleCount {N : ℕ} (active : Fin N → Prop) (p : P)
    (x : Fin N → Option P) : ℝ :=
  ∑ i, if active i ∧ x i = some p then 1 else 0

/-- One coordinate has its prescribed label with exactly its assigned mass. -/
theorem weightedMean_label_eq {N : ℕ} (q : P → ℝ) (i : Fin N) (p : P) :
    Erdos136.McDiarmid.weightedMean (fun _ : Fin N => labelWeight q)
      (fun x : Fin N → Option P => if x i = some p then 1 else 0) = q p := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
      cases i using Fin.cases with
      | zero =>
          rw [Erdos136.McDiarmid.weightedMean_succ]
          have hsection :
              Erdos136.McDiarmid.sectionAverage
                  (fun _ : Fin (N + 1) => labelWeight q)
                  (fun x : Fin (N + 1) → Option P =>
                    if x 0 = some p then (1 : ℝ) else 0) =
                fun _ : Fin N → Option P => q p := by
            funext y
            simp [Erdos136.McDiarmid.sectionAverage, labelWeight]
          rw [hsection]
          simp only [Erdos136.McDiarmid.weightedMean]
          rw [← Finset.sum_mul,
            Erdos136.McDiarmid.sum_productMass_eq_one N
              (fun _ : Fin N => labelWeight q)
              (fun _ => labelWeight_sum_one q)]
          simp
      | succ i =>
          rw [Erdos136.McDiarmid.weightedMean_succ]
          have hsection :
              Erdos136.McDiarmid.sectionAverage
                  (fun _ : Fin (N + 1) => labelWeight q)
                  (fun x : Fin (N + 1) → Option P =>
                    if x i.succ = some p then (1 : ℝ) else 0) =
                fun x : Fin N → Option P => if x i = some p then 1 else 0 := by
            funext y
            by_cases h : y i = some p
            · simpa only [Erdos136.McDiarmid.sectionAverage, Fin.cons_succ,
                h, if_pos, mul_one] using labelWeight_sum_one q
            · simp [Erdos136.McDiarmid.sectionAverage, h]
          rw [hsection]
          exact ih i

theorem weightedMean_sampleCount {N : ℕ} (q : P → ℝ)
    (active : Fin N → Prop) (p : P) :
    Erdos136.McDiarmid.weightedMean (fun _ : Fin N => labelWeight q)
        (sampleCount active p) =
      q p * ((Finset.univ.filter active).card : ℝ) := by
  simp only [Erdos136.McDiarmid.weightedMean, sampleCount, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ i : Fin N, ∑ x : Fin N → Option P,
        Erdos136.McDiarmid.productMass (fun _ : Fin N => labelWeight q) x *
          (if active i ∧ x i = some p then 1 else 0) =
      ∑ i : Fin N, if active i then q p else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hai : active i
        · simpa [hai, Erdos136.McDiarmid.weightedMean] using
            weightedMean_label_eq q i p
        · simp [hai]
    _ = q p * ((Finset.univ.filter active).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [mul_comm]

omit [DecidableEq P] in
theorem sum_product_apply {N : ℕ} (h : Fin N → Option P → ℝ) :
    ∑ x : Fin N → Option P, ∏ i, h i (x i) = ∏ i, ∑ z, h i z := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Erdos136.McDiarmid.sum_fin_succ_eq]
      simp_rw [Fin.prod_univ_succ]
      simp_rw [Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum, ih]

def cylinder {N : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Fin N) (p : ι → P) (x : Fin N → Option P) : Prop :=
  ∀ i, x (g i) = some (p i)

omit [DecidableEq P] in
/-- Distinct requested coordinates have the expected product probability in
the finite label product space. -/
theorem weightedMean_cylinder_of_injective
    {N : ℕ} {ι : Type*} [Fintype ι]
    (q : P → ℝ) (g : ι → Fin N) (p : ι → P)
    (hg : Function.Injective g) :
    Erdos136.McDiarmid.weightedMean (fun _ : Fin N => labelWeight q)
        (fun x => if cylinder g p x then 1 else 0) = ∏ i, q (p i) := by
  let localWeight : Fin N → Option P → ℝ := fun v z =>
    labelWeight q z * (if ∀ i, g i = v → z = some (p i) then 1 else 0)
  have hindicator : ∀ x : Fin N → Option P,
      (if cylinder g p x then (1 : ℝ) else 0) =
        ∏ v, if ∀ i, g i = v → x v = some (p i) then 1 else 0 := by
    intro x
    by_cases hc : cylinder g p x
    · have hall : ∀ v, ∀ i, g i = v → x v = some (p i) := by
        intro v i hi
        simpa [← hi] using hc i
      rw [if_pos hc]
      symm
      apply Finset.prod_eq_one
      intro v hv
      rw [if_pos (hall v)]
    · have hnot : ¬(∀ v, ∀ i, g i = v → x v = some (p i)) := by
        intro hall
        apply hc
        intro i
        exact hall (g i) i rfl
      rw [if_neg hc]
      push Not at hnot
      obtain ⟨v, i, hgi, hne⟩ := hnot
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      rw [if_neg]
      exact fun hall => hne (hall i hgi)
  have hlocal : ∀ v,
      ∑ z : Option P, localWeight v z =
        if hv : v ∈ Finset.univ.image g then
          q (p (Classical.choose (Finset.mem_image.mp hv))) else 1 := by
    intro v
    by_cases hv : v ∈ Finset.univ.image g
    · obtain ⟨i, hi, hgi⟩ := Finset.mem_image.mp hv
      have hconstraint : ∀ z : Option P,
          (∀ j, g j = v → z = some (p j)) ↔ z = some (p i) := by
        intro z
        constructor
        · intro h
          exact h i hgi
        · intro h j hgj
          have hij : j = i := hg (hgj.trans hgi.symm)
          simpa [hij] using h
      have hchoice : p (Classical.choose (Finset.mem_image.mp hv)) = p i := by
        have hc := (Classical.choose_spec (Finset.mem_image.mp hv)).2
        have : Classical.choose (Finset.mem_image.mp hv) = i :=
          hg (hc.trans hgi.symm)
        exact congrArg p this
      rw [dif_pos hv]
      simp_rw [localWeight, hconstraint]
      calc
        (∑ z : Option P, labelWeight q z * if z = some (p i) then 1 else 0) =
            q (p i) := by simp [labelWeight]
        _ = q (p (Classical.choose (Finset.mem_image.mp hv))) :=
          congrArg q hchoice.symm
    · have hnone : ∀ z : Option P, ∀ i, g i = v → z = some (p i) := by
        intro z i hgi
        exfalso
        apply hv
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hgi⟩
      rw [dif_neg hv]
      have hconstraint : ∀ z : Option P,
          ∀ i, g i = v → z = some (p i) := hnone
      simp_rw [localWeight, if_pos (hconstraint _), mul_one]
      exact labelWeight_sum_one q
  unfold Erdos136.McDiarmid.weightedMean Erdos136.McDiarmid.productMass
  simp_rw [hindicator]
  simp_rw [← Finset.prod_mul_distrib]
  change (∑ x : Fin N → Option P, ∏ v, localWeight v (x v)) = _
  rw [sum_product_apply]
  simp_rw [hlocal]
  let e : ι ≃ (Finset.univ.image g : Finset (Fin N)) :=
    { toFun := fun i => ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun v => Classical.choose (Finset.mem_image.mp v.property)
      left_inv := fun i => hg <| by
        simpa using (Classical.choose_spec
          (Finset.mem_image.mp (show g i ∈ Finset.univ.image g from
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))).2
      right_inv := fun v => Subtype.ext <| by
        simpa using (Classical.choose_spec (Finset.mem_image.mp v.property)).2 }
  calc
    ∏ v : Fin N, (if hv : v ∈ Finset.univ.image g then
        q (p (Classical.choose (Finset.mem_image.mp hv))) else 1) =
      ∏ v ∈ Finset.univ.image g, (if hv : v ∈ Finset.univ.image g then
        q (p (Classical.choose (Finset.mem_image.mp hv))) else 1) := by
          symm
          apply Finset.prod_subset (by simp)
          intro v hv hnot
          rw [dif_neg hnot]
    _ =
      ∏ v : (Finset.univ.image g : Finset (Fin N)),
        q (p (Classical.choose (Finset.mem_image.mp v.property))) := by
          simpa using
            (Finset.prod_bij
              (s := Finset.univ.image g)
              (t := (Finset.univ : Finset
                (Finset.univ.image g : Finset (Fin N))))
              (f := fun v => if hv : v ∈ Finset.univ.image g then
                q (p (Classical.choose (Finset.mem_image.mp hv))) else 1)
              (g := fun v : (Finset.univ.image g : Finset (Fin N)) =>
                q (p (Classical.choose (Finset.mem_image.mp v.property))))
              (fun v hv => ⟨v, hv⟩)
              (by simp)
              (by
                intro a₁ ha₁ a₂ ha₂ h
                exact congrArg Subtype.val h)
              (by
                intro b hb
                exact ⟨b.1, b.2, rfl⟩)
              (by
                intro v hv
                rw [dif_pos hv]))
    _ = ∏ i : ι, q (p i) := by
      symm
      apply Fintype.prod_equiv e
      intro i
      dsimp [e]
      congr 2
      apply hg
      simpa using (Classical.choose_spec
        (Finset.mem_image.mp (show g i ∈ Finset.univ.image g from
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))).2.symm

omit [Fintype P] in
theorem sampleCount_oscillation {N : ℕ} (active : Fin N → Prop) (p : P)
    (i : Fin N) (x y : Fin N → Option P)
    (hxy : ∀ j, j ≠ i → x j = y j) :
    |sampleCount active p x - sampleCount active p y| ≤
      if active i then 1 else 0 := by
  let gx : Fin N → ℝ := fun j =>
    if active j ∧ x j = some p then 1 else 0
  let gy : Fin N → ℝ := fun j =>
    if active j ∧ y j = some p then 1 else 0
  have hrest :
      ∑ j ∈ (Finset.univ.erase i), gx j =
        ∑ j ∈ (Finset.univ.erase i), gy j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [gx, gy, hxy j hji]
  have hxsplit : sampleCount active p x =
      (∑ j ∈ (Finset.univ.erase i), gx j) + gx i := by
    simpa [sampleCount, gx] using
      (Finset.sum_erase_add (Finset.univ : Finset (Fin N)) gx
        (Finset.mem_univ i)).symm
  have hysplit : sampleCount active p y =
      (∑ j ∈ (Finset.univ.erase i), gy j) + gy i := by
    simpa [sampleCount, gy] using
      (Finset.sum_erase_add (Finset.univ : Finset (Fin N)) gy
        (Finset.mem_univ i)).symm
  rw [hxsplit, hysplit, hrest]
  by_cases hai : active i
  · by_cases hxi : x i = some p <;> by_cases hyi : y i = some p <;>
      simp [gx, gy, hai, hxi, hyi]
  · simp [gx, gy, hai]

theorem sum_active_bounds_sq {N : ℕ} (active : Fin N → Prop) :
    ∑ i : Fin N, (if active i then (1 : ℝ) else 0) ^ 2 =
      ((Finset.univ.filter active).card : ℝ) := by
  simp

omit [DecidableEq P] in
/-- A strict union bound in the arbitrary finite label product space. -/
theorem exists_avoiding_of_eventMass_sum_lt_one
    {N : ℕ} {K : Type*} [Fintype K]
    (q : P → ℝ) (Bad : K → Set (Fin N → Option P))
    (hq : ∀ p, 0 ≤ q p) (hqsum : ∑ p, q p ≤ 1)
    (hfail :
      ∑ k : K, Erdos136.McDiarmid.eventMass
        (fun _ : Fin N => labelWeight q) (Bad k) < 1) :
    ∃ x : Fin N → Option P, ∀ k, x ∉ Bad k := by
  let w := fun _ : Fin N => labelWeight q
  have hw0 : ∀ i z, 0 ≤ w i z := fun _ => labelWeight_nonneg q hq hqsum
  have hw1 : ∀ i, ∑ z, w i z = 1 := fun _ => labelWeight_sum_one q
  have hunion : Erdos136.McDiarmid.eventMass w
      (⋃ k ∈ (Finset.univ : Finset K), Bad k) < 1 := by
    refine (Erdos136.McDiarmid.eventMass_biUnion_le_sum
      w hw0 Finset.univ Bad).trans_lt ?_
    simpa using hfail
  by_contra hnone
  push Not at hnone
  have hall : (⋃ k ∈ (Finset.univ : Finset K), Bad k) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := hnone x
    exact Set.mem_iUnion_of_mem k
      (Set.mem_iUnion_of_mem (Finset.mem_univ k) hk)
  rw [hall, Erdos136.McDiarmid.eventMass_univ w hw1] at hunion
  exact (lt_irrefl (1 : ℝ)) hunion

/-- Simultaneous lower-tail bucket estimates and upper-tail estimates for an
arbitrary finite family of statistics on the same random labelling.  This is
the finite union-bound form used for Lee's two properties (P1) and (P2). -/
theorem exists_assignment_lower_and_upper
    {N : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    (q : P → ℝ) (active : K → Fin N → Prop) (bucket : K → P)
    (f : L → (Fin N → Option P) → ℝ) (b : L → Fin N → ℝ)
    (t : L → ℝ)
    (hq : ∀ p, 0 ≤ q p) (hqsum : ∑ p, q p ≤ 1)
    (hb : ∀ l i, 0 ≤ b l i)
    (hbd : ∀ l i (x y : Fin N → Option P),
      (∀ j, j ≠ i → x j = y j) → |f l x - f l y| ≤ b l i)
    (ht : ∀ l, 0 ≤ t l)
    (hfail :
      (∑ k : K, Real.exp
        (-2 * (q (bucket k) * ((Finset.univ.filter (active k)).card : ℝ) / 2) ^ 2 /
          ((Finset.univ.filter (active k)).card : ℝ))) +
      ∑ l : L, Real.exp
        (-2 * (t l) ^ 2 / ∑ i : Fin N, (b l i) ^ 2) < 1) :
    ∃ x : Fin N → Option P,
      (∀ k, q (bucket k) *
          ((Finset.univ.filter (active k)).card : ℝ) / 2 <
        sampleCount (active k) (bucket k) x) ∧
      ∀ l, f l x <
        Erdos136.McDiarmid.weightedMean
          (fun _ : Fin N => labelWeight q) (f l) + t l := by
  let w := fun _ : Fin N => labelWeight q
  let Bad : Sum K L → Set (Fin N → Option P)
    | Sum.inl k => {x | sampleCount (active k) (bucket k) x ≤
        q (bucket k) * ((Finset.univ.filter (active k)).card : ℝ) / 2}
    | Sum.inr l => {x |
        Erdos136.McDiarmid.weightedMean w (f l) + t l ≤ f l x}
  have hw0 : ∀ i z, 0 ≤ w i z := fun _ => labelWeight_nonneg q hq hqsum
  have hw1 : ∀ i, ∑ z, w i z = 1 := fun _ => labelWeight_sum_one q
  have hlower : ∀ k, Erdos136.McDiarmid.eventMass w (Bad (Sum.inl k)) ≤
      Real.exp
        (-2 * (q (bucket k) * ((Finset.univ.filter (active k)).card : ℝ) / 2) ^ 2 /
          ((Finset.univ.filter (active k)).card : ℝ)) := by
    intro k
    let bk : Fin N → ℝ := fun i => if active k i then 1 else 0
    have hmean := weightedMean_sampleCount q (active k) (bucket k)
    have hset : Bad (Sum.inl k) =
        {x | sampleCount (active k) (bucket k) x ≤
          Erdos136.McDiarmid.weightedMean w
              (sampleCount (active k) (bucket k)) -
            q (bucket k) * ((Finset.univ.filter (active k)).card : ℝ) / 2} := by
      ext x
      simp only [Bad, Set.mem_ofPred_eq]
      rw [hmean]
      ring_nf
    rw [hset]
    have hmc := Erdos136.McDiarmid.mcdiarmid_lower_all N w
      (sampleCount (active k) (bucket k)) bk hw0 hw1
      (fun i => by dsimp [bk]; split <;> norm_num)
      (fun i x y hxy => sampleCount_oscillation (active k) (bucket k) i x y hxy)
      (q (bucket k) * ((Finset.univ.filter (active k)).card : ℝ) / 2)
      (div_nonneg (mul_nonneg (hq _) (by positivity)) (by norm_num))
    rw [sum_active_bounds_sq] at hmc
    exact hmc
  have hupper : ∀ l, Erdos136.McDiarmid.eventMass w (Bad (Sum.inr l)) ≤
      Real.exp (-2 * (t l) ^ 2 / ∑ i : Fin N, (b l i) ^ 2) := by
    intro l
    exact Erdos136.McDiarmid.mcdiarmid_upper_all N w (f l) (b l)
      hw0 hw1 (hb l) (hbd l) (t l) (ht l)
  have hsum : ∑ z : Sum K L,
      Erdos136.McDiarmid.eventMass w (Bad z) < 1 := by
    rw [Fintype.sum_sum_type]
    exact (add_le_add
      (Finset.sum_le_sum fun k _ => hlower k)
      (Finset.sum_le_sum fun l _ => hupper l)).trans_lt hfail
  obtain ⟨x, hx⟩ := exists_avoiding_of_eventMass_sum_lt_one q Bad hq hqsum hsum
  refine ⟨x, ?_, ?_⟩
  · intro k
    exact lt_of_not_ge (hx (Sum.inl k))
  · intro l
    exact lt_of_not_ge (hx (Sum.inr l))

/-! ## Deterministic conversion of lower-tail events into moment bounds -/

/-- Proportional retention compares the new defect directly with the old
one.  The positive old common-neighbour hypothesis removes the finite
sentinel case. -/
theorem defectPower_restrict_le_of_proportional
    {N θ θ' s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] (g : ι → Fin N)
    (U T : Finset (Fin N)) (q : ℝ) (hq : 0 < q)
    (holdPos : 0 < (FiniteDefect.commonNeighbors G g U).card)
    (hθ : (θ' : ℝ) ≤ q * θ / 2)
    (hretain : q * ((FiniteDefect.commonNeighbors G g U).card : ℝ) / 2 <
      ((FiniteDefect.commonNeighbors G g T).card : ℝ)) :
    FiniteDefect.defectPower G θ' g T s ≤
      FiniteDefect.defectPower G θ g U s := by
  let m := (FiniteDefect.commonNeighbors G g U).card
  let m' := (FiniteDefect.commonNeighbors G g T).card
  have hmR : (0 : ℝ) < m := by exact_mod_cast holdPos
  have hm'R : (0 : ℝ) < m' := by
    have : 0 < q * (m : ℝ) / 2 := by positivity
    exact this.trans hretain
  have hm'Pos : 0 < m' := by exact_mod_cast hm'R
  by_cases holdLarge : θ ≤ m
  · have hnewLarge : θ' ≤ m' := by
      have hmean : q * (θ : ℝ) / 2 ≤ q * (m : ℝ) / 2 := by
        gcongr
      exact_mod_cast (hθ.trans_lt (hmean.trans_lt hretain)).le
    simp [FiniteDefect.defectPower,
      FiniteDefect.defect_eq_zero_of_threshold_le G holdLarge,
      FiniteDefect.defect_eq_zero_of_threshold_le G hnewLarge]
  · have holdSmall : m < θ := Nat.lt_of_not_ge holdLarge
    have hθPos : (0 : ℝ) < θ := by exact_mod_cast holdPos.trans_le holdSmall.le
    by_cases hnewLarge : θ' ≤ m'
    · have hnewZero := FiniteDefect.defect_eq_zero_of_threshold_le G hnewLarge
      rw [FiniteDefect.defectPower, if_pos hnewZero]
      exact FiniteDefect.defectPower_nonneg G θ g U s
    · have hnewSmall : m' < θ' := Nat.lt_of_not_ge hnewLarge
      have holdDef := FiniteDefect.defect_eq_div_of_pos_card_lt G holdPos holdSmall
      have hnewDef := FiniteDefect.defect_eq_div_of_pos_card_lt G hm'Pos hnewSmall
      have hcross : (θ' : ℝ) * m ≤ (θ : ℝ) * m' := by
        have hleft : (θ' : ℝ) * m ≤
            (q * θ / 2) * m :=
          mul_le_mul_of_nonneg_right hθ (by positivity)
        have hright : (q * θ / 2) * m < (θ : ℝ) * m' := by
          have := mul_lt_mul_of_pos_left hretain hθPos
          nlinarith
        exact hleft.trans hright.le
      have hdiv : (θ' : ℝ) / m' ≤ (θ : ℝ) / m := by
        rw [div_le_div_iff₀ hm'R hmR]
        simpa [mul_comm] using hcross
      have hθ'Pos : (0 : ℝ) < θ' := by
        exact_mod_cast hm'Pos.trans_le hnewSmall.le
      have hnewNe : FiniteDefect.defect G θ' g T ≠ 0 := by
        rw [hnewDef]
        exact (div_pos hθ'Pos hm'R).ne'
      have holdNe : FiniteDefect.defect G θ g U ≠ 0 := by
        rw [holdDef]
        exact (div_pos hθPos hmR).ne'
      unfold FiniteDefect.defectPower
      rw [if_neg hnewNe, if_neg holdNe, hnewDef, holdDef]
      exact pow_le_pow_left₀ (by positivity) hdiv s

/-- A constant-coordinate family moment depends only on the cardinality of
its finite index type. -/
theorem familyMoment_const_eq_moment_card
    {N θ s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A T : Finset (Fin N)) :
    FiniteDefect.familyMoment G θ s (fun _ : ι => A) T =
      FiniteDefect.moment G θ s (fun _ : Fin (Fintype.card ι) => A) T := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E : (Fin (Fintype.card ι) → Fin N) ≃ (ι → Fin N) :=
    Equiv.piCongrLeft (fun _ : ι => Fin N) e
  unfold FiniteDefect.familyMoment FiniteDefect.moment
  apply Finset.expect_equiv E.symm
  · intro g
    rw [FiniteDefect.mem_familyTuples, FiniteDefect.mem_tuples]
    constructor
    · intro hg i
      simpa [E] using hg (e i)
    · intro hg i
      simpa [E] using hg (e.symm i)
  · intro g hg
    have hcommon : FiniteDefect.commonNeighbors G g T =
        FiniteDefect.commonNeighbors G (E.symm g) T := by
      ext v
      simp only [FiniteDefect.commonNeighbors, Defect.mem_commonNeighbors]
      constructor
      · rintro ⟨hv, hall⟩
        refine ⟨hv, fun i => ?_⟩
        simpa [E] using hall (e i)
      · rintro ⟨hv, hall⟩
        refine ⟨hv, fun j => ?_⟩
        simpa [E] using hall (e.symm j)
    unfold FiniteDefect.defectPower FiniteDefect.defect
    simp only [hcommon]

/-! ## Reading a label assignment as disjoint host buckets -/

def bucket {N : ℕ} {J : Type*} [DecidableEq J]
    (A : J → Finset (Fin N)) (color : P → J)
    (x : Fin N → Option P) (p : P) : Finset (Fin N) :=
  (A (color p)).filter fun v => x v = some p

omit [Fintype P] in
theorem bucket_subset {N : ℕ} {J : Type*} [DecidableEq J]
    (A : J → Finset (Fin N)) (color : P → J)
    (x : Fin N → Option P) (p : P) :
    bucket A color x p ⊆ A (color p) := by
  exact Finset.filter_subset _ _

omit [Fintype P] in
theorem bucket_disjoint {N : ℕ} {J : Type*} [DecidableEq J]
    (A : J → Finset (Fin N)) (color : P → J)
    (x : Fin N → Option P) {{p p' : P}} (hpp' : p ≠ p') :
    Disjoint (bucket A color x p) (bucket A color x p') := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hv'
  have hp := (Finset.mem_filter.mp hv).2
  have hp' := (Finset.mem_filter.mp hv').2
  exact hpp' (Option.some.inj (hp.symm.trans hp'))

omit [Fintype P] in
theorem sampleCount_eq_filter_card {N : ℕ} (active : Fin N → Prop)
    (x : Fin N → Option P) (p : P) :
    sampleCount active p x =
      (((Finset.univ : Finset (Fin N)).filter fun v =>
        active v ∧ x v = some p).card : ℝ) := by
  have hnat : (∑ v : Fin N,
      if active v ∧ x v = some p then 1 else 0 : ℕ) =
      ((Finset.univ : Finset (Fin N)).filter fun v =>
        active v ∧ x v = some p).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold sampleCount
  exact_mod_cast hnat

omit [Fintype P] in
theorem sampleCount_mem_eq_card {N : ℕ} {J : Type*} [DecidableEq J]
    (A : J → Finset (Fin N)) (color : P → J)
    (x : Fin N → Option P) (p : P) :
    sampleCount (fun v => v ∈ A (color p)) p x =
      ((bucket A color x p).card : ℝ) := by
  rw [sampleCount_eq_filter_card]
  norm_cast
  apply congrArg Finset.card
  ext v
  simp [bucket]

omit [Fintype P] in
theorem sampleCount_common_eq_card
    {N : ℕ} {J : Type*} [DecidableEq J]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : J → Finset (Fin N)) (color : P → J)
    (x : Fin N → Option P) (p : P)
    {ι : Type*} [Fintype ι] (g : ι → Fin N) :
    sampleCount
        (fun v => v ∈ FiniteDefect.commonNeighbors G g (A (color p))) p x =
      ((FiniteDefect.commonNeighbors G g (bucket A color x p)).card : ℝ) := by
  rw [sampleCount_eq_filter_card]
  norm_cast
  apply congrArg Finset.card
  ext v
  simp [bucket, FiniteDefect.commonNeighbors, Defect.commonNeighbors,
    and_comm, and_left_comm, and_assoc]

/-- Test indices for simultaneous bucket-size and common-neighbour lower
tails.  A common-neighbour test stores a tuple from its prescribed ambient
coordinate product. -/
abbrev SamplingTest
    {N : ℕ} (X : Type*) [Fintype X]
    (coord : X → Type*) [∀ a, Fintype (coord a)] [∀ a, DecidableEq (coord a)]
    (base : ∀ a, coord a → Finset (Fin N)) :=
  Sum P (Σ a : X, {g // g ∈ FiniteDefect.familyTuples (base a)})

end
end HostPartition
/-! ### Upstream module `ErdosProblems/Erdos163/Pruning.lean` -/

/-!
# Weighted tuple pruning and diagonal estimates

These are the deterministic counting components of Lee's pruning lemma.
-/

namespace Pruning

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]

def tupleUses {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → V) (v : V) : Prop := v ∈ Finset.univ.image g

def incidentWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (U T : Finset V) (v : V) : ℝ :=
  ∑ g ∈ (FiniteDefect.familyTuples (fun _ : ι => U)).filter
      (fun g => tupleUses g v),
    FiniteDefect.defectPower G θ g T s

theorem incidentWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (U T : Finset V) (v : V) :
    0 ≤ incidentWeight (G := G) ( ι := ι) θ s U T v := by
  unfold incidentWeight
  exact Finset.sum_nonneg fun g _ => FiniteDefect.defectPower_nonneg G θ g T s

/-- Summing incidences counts one tuple at most once for every coordinate. -/
theorem sum_incidentWeight_le_card_mul_raw
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (U T : Finset V) :
    ∑ v : V, incidentWeight (G := G) (ι := ι) θ s U T v ≤
      (Fintype.card ι : ℝ) * HostTools.rawFamilyMoment G θ s
        (fun _ : ι => U) T := by
  unfold incidentWeight HostTools.rawFamilyMoment
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g hg
  have hsumform : (∑ v : V,
      if tupleUses g v then FiniteDefect.defectPower G θ g T s else 0) =
      ∑ v : V, (if tupleUses g v then (1 : ℝ) else 0) *
        FiniteDefect.defectPower G θ g T s := by
    apply Finset.sum_congr rfl
    intro v hv
    by_cases huse : tupleUses g v <;> simp [huse]
  rw [hsumform]
  have hcount : (∑ v : V, if tupleUses g v then (1 : ℝ) else 0) ≤
      Fintype.card ι := by
    have hcard : (Finset.univ.image g).card ≤ Fintype.card ι := by
      simpa using (Finset.card_image_le :
        (Finset.univ.image g).card ≤ (Finset.univ : Finset ι).card)
    have heq : (∑ v : V, if tupleUses g v then (1 : ℝ) else 0) =
        ((Finset.univ.image g).card : ℝ) := by
      have hn : (∑ v : V, if tupleUses g v then 1 else 0 : ℕ) =
          (Finset.univ.image g).card := by
        simp [tupleUses]
      exact_mod_cast hn
    rw [heq]
    exact_mod_cast hcard
  calc
    ∑ v : V, (if tupleUses g v then 1 else 0) *
        FiniteDefect.defectPower G θ g T s =
      (∑ v : V, if tupleUses g v then (1 : ℝ) else 0) *
        FiniteDefect.defectPower G θ g T s := by rw [Finset.sum_mul]
    _ ≤ (Fintype.card ι : ℝ) *
        FiniteDefect.defectPower G θ g T s :=
      mul_le_mul_of_nonneg_right hcount
        (FiniteDefect.defectPower_nonneg G θ g T s)

def badVertices (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (U T : Finset V) (B : ℝ) : Finset V :=
  Finset.univ.filter fun v => B ≤ incidentWeight (G := G) (ι := ι) θ s U T v

theorem badVertices_mul_le
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (U T : Finset V) (B : ℝ) (_hB : 0 ≤ B) :
    ((badVertices (G := G) (ι := ι) θ s U T B).card : ℝ) * B ≤
      (Fintype.card ι : ℝ) * HostTools.rawFamilyMoment G θ s
        (fun _ : ι => U) T := by
  calc
    ((badVertices (G := G) (ι := ι) θ s U T B).card : ℝ) * B =
        ∑ _v ∈ badVertices (G := G) (ι := ι) θ s U T B, B := by simp
    _ ≤ ∑ v ∈ badVertices (G := G) (ι := ι) θ s U T B,
        incidentWeight (G := G) (ι := ι) θ s U T v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : V, incidentWeight (G := G) (ι := ι) θ s U T v := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro v hv hnot
      exact incidentWeight_nonneg G θ s U T v
    _ ≤ _ := sum_incidentWeight_le_card_mul_raw G θ s U T

/-- Incident weights depend only on the cardinality of the coordinate type. -/
theorem incidentWeight_eq_fin_card
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ s : ℕ) (U T : Finset V) (v : V) :
    incidentWeight (G := G) (ι := ι) θ s U T v =
      incidentWeight (G := G) (ι := Fin (Fintype.card ι)) θ s U T v := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E : (ι → V) ≃ (Fin (Fintype.card ι) → V) :=
    { toFun := fun g i => g (e i)
      invFun := fun h i => h (e.symm i)
      left_inv := by intro g; funext i; simp
      right_inv := by intro h; funext i; simp }
  unfold incidentWeight
  apply Finset.sum_bij (fun g hg => E g)
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨?_, ?_⟩
    · rw [FiniteDefect.mem_familyTuples] at hg ⊢
      intro i
      exact hg.1 (e i)
    · simp only [tupleUses, Finset.mem_image, Finset.mem_univ, true_and] at hg ⊢
      obtain ⟨i, hi⟩ := hg.2
      exact ⟨e.symm i, by simpa [E] using hi⟩
  · intro a ha b hb hab
    exact E.injective hab
  · intro h hh
    refine ⟨E.symm h, ?_, E.apply_symm_apply h⟩
    rw [Finset.mem_filter] at hh ⊢
    refine ⟨?_, ?_⟩
    · rw [FiniteDefect.mem_familyTuples] at hh ⊢
      intro i
      simpa [E] using hh.1 (e.symm i)
    · simp only [tupleUses, Finset.mem_image, Finset.mem_univ, true_and] at hh ⊢
      obtain ⟨k, hk⟩ := hh.2
      exact ⟨e k, by simpa [E] using hk⟩
  · intro g hg
    have hc : FiniteDefect.commonNeighbors G g T =
        FiniteDefect.commonNeighbors G (E g) T := by
      ext z
      simp only [FiniteDefect.commonNeighbors, Defect.mem_commonNeighbors]
      constructor
      · rintro ⟨hz, hall⟩
        exact ⟨hz, fun i => hall (e i)⟩
      · rintro ⟨hz, hall⟩
        exact ⟨hz, fun i => by simpa [E] using hall (e.symm i)⟩
    unfold FiniteDefect.defectPower FiniteDefect.defect
    simp only [hc]

/-! ## Diagonal deletion -/

abbrev eraseCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι) :=
  {i : ι // i ≠ b}

def restrictCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι)
    (g : ι → V) : eraseCoord b → V := fun i => g i.1

omit [DecidableEq V] [Fintype V] in
@[simp] theorem restrictCoord_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι)
    (g : ι → V) (i : eraseCoord b) : restrictCoord b g i = g i.1 := rfl

omit [DecidableEq V] [Fintype V] in
theorem restrictCoord_injective_on_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) :
    Set.InjOn (restrictCoord (V := V) b)
      {g : ι → V | g a = g b} := by
  intro g hg h hh heq
  funext i
  by_cases hib : i = b
  · subst i
    rw [← hg, ← hh]
    simpa using congrFun heq ⟨a, hab⟩
  · simpa using congrFun heq ⟨i, hib⟩

omit [DecidableEq V] [Fintype V] in
theorem commonNeighbors_restrictCoord_of_eq
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (g : ι → V) (hgab : g a = g b)
    (T : Finset V) :
    FiniteDefect.commonNeighbors G g T =
      FiniteDefect.commonNeighbors G (restrictCoord b g) T := by
  ext v
  simp only [FiniteDefect.commonNeighbors, Defect.mem_commonNeighbors]
  constructor
  · rintro ⟨hv, hall⟩
    exact ⟨hv, fun i => hall i⟩
  · rintro ⟨hv, hall⟩
    refine ⟨hv, fun i => ?_⟩
    by_cases hib : i = b
    · subst i
      rw [← hgab]
      exact hall ⟨a, hab⟩
    · exact hall ⟨i, hib⟩

omit [DecidableEq V] in
theorem defectPower_restrictCoord_of_eq
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (g : ι → V) (hgab : g a = g b)
    (θ s : ℕ) (T : Finset V) :
    FiniteDefect.defectPower G θ g T s =
      FiniteDefect.defectPower G θ (restrictCoord b g) T s := by
  have hc := commonNeighbors_restrictCoord_of_eq G hab g hgab T
  unfold FiniteDefect.defectPower FiniteDefect.defect
  simp only [hc]

/-- The raw weight of tuples with one specified repeated pair is controlled
by the moment in one fewer dimension. -/
theorem diagonalRaw_le
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (θ s : ℕ) (U T : Finset V) :
    ∑ g ∈ (FiniteDefect.familyTuples (fun _ : ι => U)).filter
        (fun g => g a = g b),
        FiniteDefect.defectPower G θ g T s ≤
      HostTools.rawFamilyMoment G θ s (fun _ : eraseCoord b => U) T := by
  let S := (FiniteDefect.familyTuples (fun _ : ι => U)).filter
    (fun g => g a = g b)
  let R := FiniteDefect.familyTuples (fun _ : eraseCoord b => U)
  let f : (ι → V) → (eraseCoord b → V) := restrictCoord b
  have hfmem : ∀ g ∈ S, f g ∈ R := by
    intro g hg
    dsimp [R, f]
    rw [FiniteDefect.mem_familyTuples]
    intro i
    have htuple := (Finset.mem_filter.mp hg).1
    rw [FiniteDefect.mem_familyTuples] at htuple
    exact htuple i
  have hfinj : (S : Set (ι → V)).InjOn f := by
    intro g hg h hh heq
    exact restrictCoord_injective_on_diagonal hab
      (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hh).2 heq
  calc
    ∑ g ∈ (FiniteDefect.familyTuples (fun _ : ι => U)).filter
          (fun g => g a = g b), FiniteDefect.defectPower G θ g T s =
        ∑ z ∈ S.image f, FiniteDefect.defectPower G θ z T s := by
      rw [Finset.sum_image hfinj]
      apply Finset.sum_congr rfl
      intro g hg
      exact defectPower_restrictCoord_of_eq G hab g
        (Finset.mem_filter.mp hg).2 θ s T
    _ ≤ ∑ z ∈ R, FiniteDefect.defectPower G θ z T s := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨g, hg, rfl⟩ := hz
        exact hfmem g hg
      · intro z hz hnot
        exact FiniteDefect.defectPower_nonneg G θ z T s
    _ = HostTools.rawFamilyMoment G θ s (fun _ : eraseCoord b => U) T := rfl

end
end Pruning
/-! ### Upstream module `ErdosProblems/Erdos163/PartitionConcentration.lean` -/

/-!
# Concentration of unnormalised defect sums under random bucketing

The random variable here is Lee's property (P2): sum the old defect weight
of every base tuple whose coordinates receive their prescribed labels.  We
keep repeated tuples in the statistic.  Injective tuples have exactly the
product probability; the total repeated-tuple weight is isolated as an
explicit diagonal error.
-/

namespace PartitionConcentration

attribute [local instance] Classical.propDecidable

noncomputable section

variable {P : Type u} [Fintype P] [DecidableEq P]

/-- Unnormalised weight selected by a random labelling. -/
def rawStatistic {N : ℕ} {ι : Type v} [Fintype ι]
    (S : Finset (ι → Fin N)) (prescribed : ι → P)
    (weight : (ι → Fin N) → ℝ) (label : Fin N → Option P) : ℝ :=
  ∑ g ∈ S, if HostPartition.cylinder g prescribed label then weight g else 0

/-- Total tuple weight incident with one host vertex. -/
def incident {N : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Fin N)) (weight : (ι → Fin N) → ℝ)
    (a : Fin N) : ℝ :=
  ∑ g ∈ S.filter (fun g => Pruning.tupleUses g a), weight g

theorem incident_familyTuples_eq_zero_of_not_mem
    {N : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]
    (base : ι → Finset (Fin N)) (weight : (ι → Fin N) → ℝ)
    (a : Fin N) (ha : ∀ i, a ∉ base i) :
    incident (FiniteDefect.familyTuples base) weight a = 0 := by
  unfold incident
  apply Finset.sum_eq_zero
  intro g hg
  exfalso
  rw [Finset.mem_filter] at hg
  obtain ⟨i, -, hgi⟩ := Finset.mem_image.mp hg.2
  rw [FiniteDefect.mem_familyTuples] at hg
  exact ha i (hgi ▸ hg.1 i)

/-- Coordinate sets obtained by retaining the prescribed label. -/
def selectedCoordinates {N : ℕ} {ι : Type v}
    (base : ι → Finset (Fin N)) (prescribed : ι → P)
    (label : Fin N → Option P) : ι → Finset (Fin N) := fun i =>
  (base i).filter fun a => label a = some (prescribed i)

omit [DecidableEq P] in
theorem weightedMean_indicator_eq_eventMass
    {N : ℕ} (q : P → ℝ) (E : Set (Fin N → Option P)) :
    Erdos136.McDiarmid.weightedMean (fun _ : Fin N => HostPartition.labelWeight q)
        (fun x => if x ∈ E then 1 else 0) =
      Erdos136.McDiarmid.eventMass (fun _ : Fin N => HostPartition.labelWeight q) E := by
  unfold Erdos136.McDiarmid.weightedMean Erdos136.McDiarmid.eventMass
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hE : x ∈ E <;> simp [hE]

omit [DecidableEq P] in
theorem weightedMean_indicator_le_one
    {N : ℕ} (q : P → ℝ) (E : Set (Fin N → Option P))
    (hq : ∀ p, 0 ≤ q p) (hqsum : ∑ p, q p ≤ 1) :
    Erdos136.McDiarmid.weightedMean
      (fun _ : Fin N => HostPartition.labelWeight q)
      (fun x => if x ∈ E then 1 else 0) ≤ 1 := by
  rw [weightedMean_indicator_eq_eventMass]
  exact Erdos136.McDiarmid.eventMass_le_one _
    (fun _ => HostPartition.labelWeight_nonneg q hq hqsum)
    (fun _ => HostPartition.labelWeight_sum_one q) E

omit [DecidableEq P] in
theorem weightedMean_rawStatistic_eq_sum
    {N : ℕ} {ι : Type v} [Fintype ι]
    (q : P → ℝ) (S : Finset (ι → Fin N)) (prescribed : ι → P)
    (weight : (ι → Fin N) → ℝ) :
    Erdos136.McDiarmid.weightedMean
        (fun _ : Fin N => HostPartition.labelWeight q)
        (rawStatistic S prescribed weight) =
      ∑ g ∈ S,
        Erdos136.McDiarmid.weightedMean
          (fun _ : Fin N => HostPartition.labelWeight q)
          (fun x => if HostPartition.cylinder g prescribed x then 1 else 0) * weight g := by
  unfold rawStatistic Erdos136.McDiarmid.weightedMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hc : HostPartition.cylinder g prescribed x <;> simp [hc]

omit [DecidableEq P] in
/-- The mean is a product-probability main term plus the entire diagonal
weight.  No estimate for the diagonal has yet been inserted. -/
theorem weightedMean_rawStatistic_le
    {N : ℕ} {ι : Type v} [Fintype ι]
    (q : P → ℝ) (S : Finset (ι → Fin N)) (prescribed : ι → P)
    (weight : (ι → Fin N) → ℝ)
    (hq : ∀ p, 0 ≤ q p) (hqsum : ∑ p, q p ≤ 1)
    (hweight : ∀ g ∈ S, 0 ≤ weight g) :
    Erdos136.McDiarmid.weightedMean
        (fun _ : Fin N => HostPartition.labelWeight q)
        (rawStatistic S prescribed weight) ≤
      (∏ i, q (prescribed i)) *
          (∑ g ∈ S.filter (fun g => Function.Injective g), weight g) +
        ∑ g ∈ S.filter (fun g => ¬Function.Injective g), weight g := by
  rw [weightedMean_rawStatistic_eq_sum]
  calc
    (∑ g ∈ S,
        Erdos136.McDiarmid.weightedMean
          (fun _ : Fin N => HostPartition.labelWeight q)
          (fun x => if HostPartition.cylinder g prescribed x then 1 else 0) * weight g) =
        (∑ g ∈ S.filter (fun g => Function.Injective g),
          Erdos136.McDiarmid.weightedMean
            (fun _ : Fin N => HostPartition.labelWeight q)
            (fun x => if HostPartition.cylinder g prescribed x then 1 else 0) * weight g) +
        ∑ g ∈ S.filter (fun g => ¬Function.Injective g),
          Erdos136.McDiarmid.weightedMean
            (fun _ : Fin N => HostPartition.labelWeight q)
            (fun x => if HostPartition.cylinder g prescribed x then 1 else 0) * weight g := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun g => Function.Injective g)]
    _ ≤ (∑ g ∈ S.filter (fun g => Function.Injective g),
          (∏ i, q (prescribed i)) * weight g) +
        ∑ g ∈ S.filter (fun g => ¬Function.Injective g), weight g := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro g hg
        have hginj := (Finset.mem_filter.mp hg).2
        rw [HostPartition.weightedMean_cylinder_of_injective q g prescribed hginj]
      · apply Finset.sum_le_sum
        intro g hg
        apply mul_le_of_le_one_left (hweight g (Finset.mem_filter.mp hg).1)
        exact weightedMean_indicator_le_one q
          {x | HostPartition.cylinder g prescribed x} hq hqsum
    _ = (∏ i, q (prescribed i)) *
          (∑ g ∈ S.filter (fun g => Function.Injective g), weight g) +
        ∑ g ∈ S.filter (fun g => ¬Function.Injective g), weight g := by
      rw [Finset.mul_sum]

omit [DecidableEq P] [Fintype P] in
theorem cylinder_congr_of_not_uses
    {N : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : ι → Fin N) (prescribed : ι → P) (a : Fin N)
    (x y : Fin N → Option P) (hxy : ∀ j, j ≠ a → x j = y j)
    (ha : ¬Pruning.tupleUses g a) :
    HostPartition.cylinder g prescribed x ↔
      HostPartition.cylinder g prescribed y := by
  constructor <;> intro h i
  · rw [← h i]
    exact (hxy (g i) fun hia => ha <|
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hia⟩).symm
  · rw [← h i]
    exact hxy (g i) fun hia => ha <|
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hia⟩

omit [DecidableEq P] [Fintype P] in
/-- Changing one host label changes the raw statistic by at most the total
weight of tuples incident with that host vertex. -/
theorem rawStatistic_oscillation
    {N : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Fin N)) (prescribed : ι → P)
    (weight : (ι → Fin N) → ℝ) (hweight : ∀ g ∈ S, 0 ≤ weight g)
    (a : Fin N) (x y : Fin N → Option P)
    (hxy : ∀ j, j ≠ a → x j = y j) :
    |rawStatistic S prescribed weight x - rawStatistic S prescribed weight y| ≤
      incident S weight a := by
  unfold rawStatistic incident
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  calc
    |∑ g ∈ S,
        ((if HostPartition.cylinder g prescribed x then weight g else 0) -
          if HostPartition.cylinder g prescribed y then weight g else 0)| ≤
        ∑ g ∈ S,
          |(if HostPartition.cylinder g prescribed x then weight g else 0) -
            if HostPartition.cylinder g prescribed y then weight g else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ S,
        if Pruning.tupleUses g a then weight g else 0 := by
      apply Finset.sum_le_sum
      intro g hg
      by_cases huse : Pruning.tupleUses g a
      · simp only [huse, if_true]
        by_cases hx : HostPartition.cylinder g prescribed x <;>
          by_cases hy : HostPartition.cylinder g prescribed y <;>
            simp [hx, hy, abs_of_nonneg (hweight g hg), hweight g hg]
      · have hc := cylinder_congr_of_not_uses g prescribed a x y hxy huse
        by_cases hx : HostPartition.cylinder g prescribed x
        · have hy := hc.mp hx
          simp [huse, hx, hy]
        · have hy : ¬HostPartition.cylinder g prescribed y := fun h => hx (hc.mpr h)
          simp [huse, hx, hy]
    _ = ∑ g ∈ S,
        if Pruning.tupleUses g a then weight g else 0 := rfl

/-! ## Simultaneous P1/P2 selection -/

/-- The simultaneous P1/P2 selection with Lee's third event as well: every
selected bucket also has an upper cardinality bound.  The extra statistic is
the bucket cardinality itself, whose bounded-difference constants are the
indicators of the corresponding base set. -/
theorem exists_labeling_good_with_raw_and_size
    {N : ℕ} {J X : Type*} [Fintype X] [DecidableEq J]
    (coord : X → Type*) [∀ a, Fintype (coord a)] [∀ a, DecidableEq (coord a)]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : J → Finset (Fin N)) (color : P → J) (rootPart : X → P)
    (coordPart : ∀ a, coord a → P)
    (base : ∀ a, coord a → Finset (Fin N))
    (weight : ∀ a, (coord a → Fin N) → ℝ)
    (q : P → ℝ) (bound : X → Fin N → ℝ)
    (rawTail : X → ℝ) (sizeTail : P → ℝ)
    (hq : ∀ p, 0 ≤ q p) (hqsum : ∑ p, q p ≤ 1)
    (hweight : ∀ a g, g ∈ FiniteDefect.familyTuples (base a) →
      0 ≤ weight a g)
    (hbound : ∀ a i, 0 ≤ bound a i)
    (hincident : ∀ a i,
      incident (FiniteDefect.familyTuples (base a)) (weight a) i ≤ bound a i)
    (hrawTail : ∀ a, 0 ≤ rawTail a)
    (hsizeTail : ∀ p, 0 ≤ sizeTail p)
    (hfail :
      let active : HostPartition.SamplingTest (P := P) X coord base → Fin N → Prop
        | Sum.inl p => fun v => v ∈ A (color p)
        | Sum.inr z => fun v => v ∈
            FiniteDefect.commonNeighbors G z.2.1 (A (color (rootPart z.1)))
      let which : HostPartition.SamplingTest (P := P) X coord base → P
        | Sum.inl p => p
        | Sum.inr z => rootPart z.1
      (∑ k, Real.exp
        (-2 * (q (which k) * ((Finset.univ.filter (active k)).card : ℝ) / 2) ^ 2 /
          ((Finset.univ.filter (active k)).card : ℝ))) +
      (∑ p : P, Real.exp
        (-2 * (sizeTail p) ^ 2 / (N : ℝ))) +
      ∑ a : X, Real.exp
        (-2 * (rawTail a) ^ 2 / ∑ i : Fin N, (bound a i) ^ 2) < 1) :
    ∃ label : Fin N → Option P,
      (∀ p, q p * ((A (color p)).card : ℝ) / 2 <
        ((HostPartition.bucket A color label p).card : ℝ)) ∧
      (∀ a (g : coord a → Fin N),
        g ∈ FiniteDefect.familyTuples (base a) →
        q (rootPart a) *
            ((FiniteDefect.commonNeighbors G g
              (A (color (rootPart a)))).card : ℝ) / 2 <
          ((FiniteDefect.commonNeighbors G g
            (HostPartition.bucket A color label (rootPart a))).card : ℝ)) ∧
      (∀ p, ((HostPartition.bucket A color label p).card : ℝ) <
        q p * ((A (color p)).card : ℝ) + sizeTail p) ∧
      ∀ a,
        rawStatistic (FiniteDefect.familyTuples (base a))
            (coordPart a) (weight a) label <
          Erdos136.McDiarmid.weightedMean
            (fun _ : Fin N => HostPartition.labelWeight q)
            (rawStatistic (FiniteDefect.familyTuples (base a))
              (coordPart a) (weight a)) + rawTail a := by
  let active : HostPartition.SamplingTest (P := P) X coord base → Fin N → Prop
    | Sum.inl p => fun v => v ∈ A (color p)
    | Sum.inr z => fun v => v ∈
        FiniteDefect.commonNeighbors G z.2.1 (A (color (rootPart z.1)))
  let which : HostPartition.SamplingTest (P := P) X coord base → P
    | Sum.inl p => p
    | Sum.inr z => rootPart z.1
  let upperStat : Sum P X → (Fin N → Option P) → ℝ
    | Sum.inl p => HostPartition.sampleCount (fun v => v ∈ A (color p)) p
    | Sum.inr a => rawStatistic (FiniteDefect.familyTuples (base a))
        (coordPart a) (weight a)
  let upperBound : Sum P X → Fin N → ℝ
    | Sum.inl _ => fun _ => 1
    | Sum.inr a => bound a
  let upperTail : Sum P X → ℝ
    | Sum.inl p => sizeTail p
    | Sum.inr a => rawTail a
  have hupperBound : ∀ l i, 0 ≤ upperBound l i := by
    intro l i
    cases l with
    | inl p => norm_num [upperBound]
    | inr a => exact hbound a i
  have hupperOsc : ∀ l i (x y : Fin N → Option P),
      (∀ j, j ≠ i → x j = y j) →
        |upperStat l x - upperStat l y| ≤ upperBound l i := by
    intro l i x y hxy
    cases l with
    | inl p =>
        exact (HostPartition.sampleCount_oscillation
          (fun v => v ∈ A (color p)) p i x y hxy).trans (by
            simp only [upperBound]
            split <;> norm_num)
    | inr a =>
        exact (rawStatistic_oscillation _ _ _ (hweight a) i x y hxy).trans
          (hincident a i)
  have hupperTail : ∀ l, 0 ≤ upperTail l := by
    intro l
    cases l with
    | inl p => exact hsizeTail p
    | inr a => exact hrawTail a
  have hfail' :
      (∑ k : HostPartition.SamplingTest (P := P) X coord base, Real.exp
        (-2 * (q (which k) * ((Finset.univ.filter (active k)).card : ℝ) / 2) ^ 2 /
          ((Finset.univ.filter (active k)).card : ℝ))) +
      ∑ l : Sum P X, Real.exp
        (-2 * (upperTail l) ^ 2 / ∑ i : Fin N, (upperBound l i) ^ 2) < 1 := by
    have hupsum :
        (∑ l : Sum P X, Real.exp
          (-2 * (upperTail l) ^ 2 / ∑ i : Fin N, (upperBound l i) ^ 2)) =
        (∑ p : P, Real.exp
          (-2 * (sizeTail p) ^ 2 / (N : ℝ))) +
        ∑ a : X, Real.exp
          (-2 * (rawTail a) ^ 2 / ∑ i : Fin N, (bound a i) ^ 2) := by
      rw [Fintype.sum_sum_type]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      simp only [upperTail, upperBound]
      simp
    rw [hupsum]
    simpa only [active, which, add_assoc] using hfail
  obtain ⟨label, hlower, hupper⟩ :=
    HostPartition.exists_assignment_lower_and_upper q active which upperStat
      upperBound upperTail hq hqsum hupperBound hupperOsc hupperTail hfail'
  refine ⟨label, ?_, ?_, ?_, ?_⟩
  · intro p
    have hp := hlower (Sum.inl p)
    simpa [active, which, HostPartition.sampleCount_mem_eq_card] using hp
  · intro a g hg
    let z : Σ a : X, {g // g ∈ FiniteDefect.familyTuples (base a)} :=
      ⟨a, ⟨g, hg⟩⟩
    have hz := hlower (Sum.inr z)
    simpa [active, which, z, HostPartition.sampleCount_common_eq_card] using hz
  · intro p
    have hp := hupper (Sum.inl p)
    rw [HostPartition.weightedMean_sampleCount] at hp
    simpa [upperStat, upperTail, HostPartition.sampleCount_mem_eq_card] using hp
  · intro a
    exact hupper (Sum.inr a)

/-! ## Union bound for repeated coordinates -/

theorem noninjective_weight_le_pair_sum
    {N : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Fin N)) (weight : (ι → Fin N) → ℝ)
    (hweight : ∀ g ∈ S, 0 ≤ weight g) :
    (∑ g ∈ S.filter (fun g => ¬Function.Injective g), weight g) ≤
      ∑ a : ι, ∑ b : ι,
        if a ≠ b then
          ∑ g ∈ S.filter (fun g => g a = g b), weight g
        else 0 := by
  let collisionWeight : (ι → Fin N) → ι → ι → ℝ := fun g a b =>
    if a ≠ b ∧ g a = g b then weight g else 0
  have hcollision_nonneg : ∀ g ∈ S, ∀ a b,
      0 ≤ collisionWeight g a b := by
    intro g hg a b
    dsimp [collisionWeight]
    split
    · exact hweight g hg
    · exact le_rfl
  have hpoint : ∀ g ∈ S.filter (fun g => ¬Function.Injective g),
      weight g ≤ ∑ a : ι, ∑ b : ι, collisionWeight g a b := by
    intro g hg
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp
      (Finset.mem_filter.mp hg).2
    have hterm : collisionWeight g a b = weight g := by
      simp [collisionWeight, hne, hab]
    calc
      weight g = collisionWeight g a b := hterm.symm
      _ ≤ ∑ z : ι, collisionWeight g a z := by
        exact Finset.single_le_sum
          (fun z hz => hcollision_nonneg g (Finset.mem_filter.mp hg).1 a z)
          (Finset.mem_univ b)
      _ ≤ ∑ y : ι, ∑ z : ι, collisionWeight g y z := by
        exact Finset.single_le_sum
          (fun y hy => Finset.sum_nonneg fun z hz =>
            hcollision_nonneg g (Finset.mem_filter.mp hg).1 y z)
          (Finset.mem_univ a)
  calc
    (∑ g ∈ S.filter (fun g => ¬Function.Injective g), weight g) ≤
        ∑ g ∈ S.filter (fun g => ¬Function.Injective g),
          ∑ a : ι, ∑ b : ι, collisionWeight g a b := by
      exact Finset.sum_le_sum fun g hg => hpoint g hg
    _ = ∑ a : ι, ∑ b : ι,
        ∑ g ∈ S.filter (fun g => ¬Function.Injective g),
          collisionWeight g a b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ ≤ ∑ a : ι, ∑ b : ι, ∑ g ∈ S, collisionWeight g a b := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro g hg hnot
      exact hcollision_nonneg g hg a b
    _ = ∑ a : ι, ∑ b : ι,
        if a ≠ b then
          ∑ g ∈ S.filter (fun g => g a = g b), weight g
        else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hab : a = b
      · subst b
        simp [collisionWeight]
      · simp [collisionWeight, hab, Finset.sum_filter]

theorem noninjective_weight_le_card_sq_mul
    {N : ℕ} {ι : Type v} [Fintype ι]
    (S : Finset (ι → Fin N)) (weight : (ι → Fin N) → ℝ)
    (hweight : ∀ g ∈ S, 0 ≤ weight g) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hdiag : ∀ a b : ι, a ≠ b →
      (∑ g ∈ S.filter (fun g => g a = g b), weight g) ≤ Δ) :
    (∑ g ∈ S.filter (fun g => ¬Function.Injective g), weight g) ≤
      (Fintype.card ι : ℝ) ^ 2 * Δ := by
  calc
    (∑ g ∈ S.filter (fun g => ¬Function.Injective g), weight g) ≤
        ∑ a : ι, ∑ b : ι,
          if a ≠ b then
            ∑ g ∈ S.filter (fun g => g a = g b), weight g
          else 0 := noninjective_weight_le_pair_sum S weight hweight
    _ ≤ ∑ _a : ι, ∑ _b : ι, Δ := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      by_cases hab : a = b
      · simp [hab, hΔ]
      · simpa [hab] using hdiag a b hab
    _ = (Fintype.card ι : ℝ) ^ 2 * Δ := by
      simp [pow_two]
      ring

omit [DecidableEq P] in
/-- A convenient dominated form of the P2 mean estimate.  The selected
coordinate family `S` may be a restriction of a larger family `S₀`; both
its total weight and every specified diagonal are estimated in `S₀`. -/
theorem weightedMean_rawStatistic_le_of_domination
    {N : ℕ} {ι : Type v} [Fintype ι]
    (q : P → ℝ) (S S₀ : Finset (ι → Fin N)) (prescribed : ι → P)
    (weight weight₀ : (ι → Fin N) → ℝ) (R Δ : ℝ)
    (hq : ∀ p, 0 ≤ q p) (hqsum : ∑ p, q p ≤ 1)
    (hweight : ∀ g ∈ S, 0 ≤ weight g)
    (hweight₀ : ∀ g ∈ S₀, 0 ≤ weight₀ g)
    (hsub : S ⊆ S₀) (hdom : ∀ g ∈ S, weight g ≤ weight₀ g)
    (hraw : (∑ g ∈ S₀, weight₀ g) ≤ R)
    (hΔ : 0 ≤ Δ)
    (hdiag : ∀ a b : ι, a ≠ b →
      (∑ g ∈ S₀.filter (fun g => g a = g b), weight₀ g) ≤ Δ) :
    Erdos136.McDiarmid.weightedMean
        (fun _ : Fin N => HostPartition.labelWeight q)
        (rawStatistic S prescribed weight) ≤
      (∏ i, q (prescribed i)) * R + (Fintype.card ι : ℝ) ^ 2 * Δ := by
  have hqprod : 0 ≤ ∏ i, q (prescribed i) :=
    Finset.prod_nonneg fun i hi => hq (prescribed i)
  have hsum : (∑ g ∈ S.filter (fun g => Function.Injective g), weight g) ≤ R := by
    calc
      (∑ g ∈ S.filter (fun g => Function.Injective g), weight g) ≤
          ∑ g ∈ S, weight g := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro g hg hnot
        exact hweight g hg
      _ ≤ ∑ g ∈ S, weight₀ g :=
        Finset.sum_le_sum fun g hg => hdom g hg
      _ ≤ ∑ g ∈ S₀, weight₀ g := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro g hg hnot
        exact hweight₀ g hg
      _ ≤ R := hraw
  have hdiagS : ∀ a b : ι, a ≠ b →
      (∑ g ∈ S.filter (fun g => g a = g b), weight g) ≤ Δ := by
    intro a b hab
    calc
      (∑ g ∈ S.filter (fun g => g a = g b), weight g) ≤
          ∑ g ∈ S.filter (fun g => g a = g b), weight₀ g := by
        apply Finset.sum_le_sum
        intro g hg
        exact hdom g (Finset.mem_filter.mp hg).1
      _ ≤ ∑ g ∈ S₀.filter (fun g => g a = g b), weight₀ g := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro g hg
          exact Finset.mem_filter.mpr
            ⟨hsub (Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2⟩
        · intro g hg hnot
          exact hweight₀ g (Finset.mem_filter.mp hg).1
      _ ≤ Δ := hdiag a b hab
  calc
    Erdos136.McDiarmid.weightedMean
        (fun _ : Fin N => HostPartition.labelWeight q)
        (rawStatistic S prescribed weight) ≤
      (∏ i, q (prescribed i)) *
          (∑ g ∈ S.filter (fun g => Function.Injective g), weight g) +
        ∑ g ∈ S.filter (fun g => ¬Function.Injective g), weight g :=
      weightedMean_rawStatistic_le q S prescribed weight hq hqsum hweight
    _ ≤ (∏ i, q (prescribed i)) * R +
        (Fintype.card ι : ℝ) ^ 2 * Δ :=
      add_le_add (mul_le_mul_of_nonneg_left hsum hqprod)
        (noninjective_weight_le_card_sq_mul S weight hweight Δ hΔ hdiagS)

end
end PartitionConcentration
/-! ### Upstream module `ErdosProblems/Erdos163/AdaptiveProcess.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite adaptive sequential averages

Lee's random-greedy algorithm chooses the next target vertex from the current
state (within a target part it chooses a vertex of maximum realized defect).
The fixed-list process is useful for several projections, but the main
embedding theorem needs this state-dependent version.
-/

open scoped BigOperators
namespace AdaptiveProcess

variable {β : Type u} {σ : Type v}

inductive StateRun (choices : σ → Finset β) (step : σ → β → σ) :
    ℕ → σ → σ → Prop
  | nil (state) : StateRun choices step 0 state state
  | cons {fuel : ℕ} {state final : σ} {z : β}
      (hz : z ∈ choices state)
      (hrest : StateRun choices step fuel (step state z) final) :
      StateRun choices step (fuel + 1) state final

noncomputable def average (choices : σ → Finset β) (step : σ → β → σ) :
    ℕ → σ → (σ → ℝ) → ℝ
  | 0, state, payoff => payoff state
  | fuel + 1, state, payoff =>
      𝔼 z ∈ choices state, average choices step fuel (step state z) payoff

@[simp] theorem average_zero (choices : σ → Finset β) (step : σ → β → σ)
    (state : σ) (payoff : σ → ℝ) :
    average choices step 0 state payoff = payoff state := rfl

@[simp] theorem average_succ (choices : σ → Finset β) (step : σ → β → σ)
    (fuel : ℕ) (state : σ) (payoff : σ → ℝ) :
    average choices step (fuel + 1) state payoff =
      𝔼 z ∈ choices state, average choices step fuel (step state z) payoff := rfl

theorem exists_stateRun_le_average (choices : σ → Finset β)
    (step : σ → β → σ) (hne : ∀ state, (choices state).Nonempty)
    (fuel : ℕ) (state : σ) (payoff : σ → ℝ) :
    ∃ final, StateRun choices step fuel state final ∧
      payoff final ≤ average choices step fuel state payoff := by
  induction fuel generalizing state with
  | zero => exact ⟨state, .nil state, le_rfl⟩
  | succ fuel ih =>
      obtain ⟨z, hz, hzavg⟩ := Finset.exists_le_of_expect_le (hne state)
        (le_rfl : (𝔼 z ∈ choices state,
          average choices step fuel (step state z) payoff) ≤ _)
      obtain ⟨final, hrun, hfinal⟩ := ih (step state z)
      exact ⟨final, .cons hz hrun, hfinal.trans hzavg⟩

theorem average_nonneg (choices : σ → Finset β) (step : σ → β → σ)
    (fuel : ℕ) (state : σ) {payoff : σ → ℝ}
    (h : ∀ final, StateRun choices step fuel state final → 0 ≤ payoff final) :
    0 ≤ average choices step fuel state payoff := by
  induction fuel generalizing state with
  | zero => exact h state (.nil state)
  | succ fuel ih =>
      unfold average Finset.expect
      apply mul_nonneg
      · positivity
      · exact Finset.sum_nonneg fun z hz => ih (step state z)
          (fun final hrun => h final (.cons hz hrun))

theorem average_mono (choices : σ → Finset β) (step : σ → β → σ)
    (fuel : ℕ) (state : σ) {payoff payoff' : σ → ℝ}
    (h : ∀ final, StateRun choices step fuel state final →
      payoff final ≤ payoff' final) :
    average choices step fuel state payoff ≤
      average choices step fuel state payoff' := by
  induction fuel generalizing state with
  | zero => exact h state (.nil state)
  | succ fuel ih =>
      apply Finset.expect_le_expect
      intro z hz
      exact ih (step state z) fun final hrun => h final (.cons hz hrun)

theorem average_congr (choices : σ → Finset β) (step : σ → β → σ)
    (fuel : ℕ) (state : σ) {payoff payoff' : σ → ℝ}
    (h : ∀ final, StateRun choices step fuel state final →
      payoff final = payoff' final) :
    average choices step fuel state payoff =
      average choices step fuel state payoff' := by
  apply le_antisymm
  · exact average_mono choices step fuel state fun final hrun => (h final hrun).le
  · exact average_mono choices step fuel state fun final hrun => (h final hrun).ge

theorem average_sum {κ : Type*}
    (choices : σ → Finset β) (step : σ → β → σ)
    (fuel : ℕ) (state : σ) (S : Finset κ) (payoff : κ → σ → ℝ) :
    average choices step fuel state (fun final => ∑ i ∈ S, payoff i final) =
      ∑ i ∈ S, average choices step fuel state (payoff i) := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      simp only [average_succ]
      simp_rw [ih]
      rw [Finset.expect_sum_comm]

theorem average_const_mul (choices : σ → Finset β) (step : σ → β → σ)
    (fuel : ℕ) (state : σ) (c : ℝ) (payoff : σ → ℝ) :
    average choices step fuel state (fun final => c * payoff final) =
      c * average choices step fuel state payoff := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      simp only [average_succ]
      simp_rw [ih]
      simp only [Finset.expect_eq_sum_div_card, ← Finset.mul_sum]
      ring

noncomputable def weightedAverage (choices : σ → Finset β)
    (step : σ → β → σ) (weight : σ → ℝ) :
    ℕ → σ → (σ → ℝ) → ℝ
  | 0, state, payoff => payoff state
  | fuel + 1, state, payoff =>
      𝔼 z ∈ choices state,
        weight state * weightedAverage choices step weight fuel (step state z) payoff

@[simp] theorem weightedAverage_zero (choices : σ → Finset β)
    (step : σ → β → σ) (weight : σ → ℝ)
    (state : σ) (payoff : σ → ℝ) :
    weightedAverage choices step weight 0 state payoff = payoff state := rfl

@[simp] theorem weightedAverage_succ (choices : σ → Finset β)
    (step : σ → β → σ) (weight : σ → ℝ)
    (fuel : ℕ) (state : σ) (payoff : σ → ℝ) :
    weightedAverage choices step weight (fuel + 1) state payoff =
      𝔼 z ∈ choices state,
        weight state * weightedAverage choices step weight fuel (step state z) payoff := rfl

theorem weightedAverage_nonneg (choices : σ → Finset β)
    (step : σ → β → σ) (weight : σ → ℝ)
    (hweight : ∀ state, 0 ≤ weight state)
    (fuel : ℕ) (state : σ) {payoff : σ → ℝ}
    (hpayoff : ∀ final, 0 ≤ payoff final) :
    0 ≤ weightedAverage choices step weight fuel state payoff := by
  induction fuel generalizing state with
  | zero => exact hpayoff state
  | succ fuel ih =>
      unfold weightedAverage Finset.expect
      apply mul_nonneg
      · positivity
      · exact Finset.sum_nonneg fun z _ =>
          mul_nonneg (hweight state) (ih (step state z))

/-- Finite change of measure with a state-dependent schedule. -/
theorem average_le_weightedAverage
    (oldChoices newChoices : σ → Finset β) (step : σ → β → σ)
    (weight : σ → ℝ)
    (hold : ∀ state, (oldChoices state).Nonempty)
    (_hnew : ∀ state, (newChoices state).Nonempty)
    (hsub : ∀ state, oldChoices state ⊆ newChoices state)
    (hratio : ∀ state,
      ((newChoices state).card : ℝ) / (oldChoices state).card ≤ weight state)
    (hweight : ∀ state, 0 ≤ weight state)
    (fuel : ℕ) (state : σ) (payoff : σ → ℝ)
    (hpayoff : ∀ final, 0 ≤ payoff final) :
    average oldChoices step fuel state payoff ≤
      weightedAverage newChoices step weight fuel state payoff := by
  induction fuel generalizing state with
  | zero => exact le_rfl
  | succ fuel ih =>
      rw [average_succ, weightedAverage_succ]
      let tail : β → ℝ := fun z =>
        weightedAverage newChoices step weight fuel (step state z) payoff
      calc
        (𝔼 z ∈ oldChoices state,
            average oldChoices step fuel (step state z) payoff) ≤
            𝔼 z ∈ oldChoices state, tail z := by
              apply Finset.expect_le_expect
              intro z hz
              exact ih (step state z)
        _ ≤ (((newChoices state).card : ℝ) / (oldChoices state).card) *
              (𝔼 z ∈ newChoices state, tail z) :=
          Process.expect_subset_le_card_ratio (hold state) (hsub state) tail
            (fun z _ => weightedAverage_nonneg newChoices step weight
              hweight fuel (step state z) hpayoff)
        _ ≤ weight state * (𝔼 z ∈ newChoices state, tail z) := by
          exact mul_le_mul_of_nonneg_right (hratio state)
            (Finset.expect_nonneg fun z _ =>
              weightedAverage_nonneg newChoices step weight hweight fuel
                (step state z) hpayoff)
        _ = 𝔼 z ∈ newChoices state, weight state * tail z := by
          simp only [Finset.expect_eq_sum_div_card]
          rw [← Finset.mul_sum]
          ring

theorem average_add (choices : σ → Finset β) (step : σ → β → σ)
    (fuel : ℕ) (state : σ) (payoff payoff' : σ → ℝ) :
    average choices step fuel state (fun final => payoff final + payoff' final) =
      average choices step fuel state payoff +
        average choices step fuel state payoff' := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      simp only [average_succ]
      simp_rw [ih]
      rw [Finset.expect_add_distrib]

theorem average_div (choices : σ → Finset β) (step : σ → β → σ)
    (fuel : ℕ) (state : σ) (payoff : σ → ℝ) (c : ℝ) :
    average choices step fuel state (fun final => payoff final / c) =
      average choices step fuel state payoff / c := by
  change average choices step fuel state (fun final => payoff final * c⁻¹) =
    average choices step fuel state payoff * c⁻¹
  simpa [mul_comm] using
    average_const_mul choices step fuel state c⁻¹ payoff

end AdaptiveProcess
end

/-! ### Upstream module `ErdosProblems/Erdos163/AdaptiveGreedy.lean` -/

/-!
# Lee's adaptive random-greedy schedule

The target colour classes are processed from the greatest class downwards.
Inside the current class, the next vertex is one of maximum realized defect.
This is the schedule used in Lee's Lemma 4.3.
-/

namespace AdaptiveGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β]
  [DecidableEq ι] [LinearOrder ι]

/-! ## The numerical estimate in Lee's deterministic criterion -/

omit [DecidableEq β] in
/-- If `j` positive target vertices all contribute at least the current
defect and their total contribution is at most `θ / 2`, then the current
common neighborhood has at least `2j` vertices.  The separate hypothesis
`2j ≤ θ` is exactly the zero-defect case. -/
theorem two_mul_le_commonNeighbors_card_of_mul_defect_le
    (G : SimpleGraph β) [DecidableRel G.Adj]
    {κ : Type*} [Fintype κ] (q : κ → β) (T : Finset β)
    {θ j : ℕ} (hθ : 0 < θ) (hj : 0 < j) (hθj : 2 * j ≤ θ)
    (hbound : (j : ℝ) * FiniteDefect.defect G θ q T ≤ (θ : ℝ) / 2) :
    2 * j ≤ (FiniteDefect.commonNeighbors G q T).card := by
  let m := (FiniteDefect.commonNeighbors G q T).card
  by_cases hlarge : θ ≤ m
  · exact hθj.trans hlarge
  have hsmall : m < θ := Nat.lt_of_not_ge hlarge
  by_cases hm : m = 0
  · have hempty : FiniteDefect.commonNeighbors G q T = ∅ :=
      Finset.card_eq_zero.mp hm
    rw [FiniteDefect.defect_eq_sentinel_of_empty G hθ hempty] at hbound
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
    have hcardR : (1 : ℝ) ≤ Fintype.card β + 1 := by norm_num
    have hlower : (θ : ℝ) ≤
        (j : ℝ) * ((θ : ℝ) * (Fintype.card β + 1)) := by
      calc
        (θ : ℝ) = 1 * ((θ : ℝ) * 1) := by ring
        _ ≤ (j : ℝ) * ((θ : ℝ) * (Fintype.card β + 1)) := by
          gcongr
    linarith
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
    rw [FiniteDefect.defect_eq_div_of_pos_card_lt G (by simpa [m] using hmpos)
      (by simpa [m] using hsmall)] at hbound
    have hdiv : ((j : ℝ) * (θ : ℝ)) / (m : ℝ) ≤ (θ : ℝ) / 2 := by
      simpa [mul_div_assoc] using hbound
    have hmul : (j : ℝ) * (θ : ℝ) ≤ ((θ : ℝ) / 2) * m :=
      (div_le_iff₀ hmR).mp hdiv
    have hreal : (2 : ℝ) * j ≤ m := by
      nlinarith
    exact_mod_cast hreal

/-- The random-greedy data together with the vertices not yet exposed. -/
structure State (α : Type u) (β : Type v) where
  core : RandomGreedy.State α β
  remaining : Finset α

def initialState : State α β where
  core := RandomGreedy.initialState
  remaining := Finset.univ

noncomputable def currentDefect (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (default : β) (state : State α β) (x : α) : ℝ :=
  FiniteDefect.defect G (threshold (part x))
    (fun y : RandomGreedy.forwardNeighbors H x =>
      RandomGreedy.value default state.core y) (host (part x))

/-- The priority key first maximizes the target part, then the realized
defect, and finally uses the fixed target order only to break ties. -/
noncomputable def priorityKey (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (default : β) (state : State α β) (x : α) :
    Lex (ι × Lex (ℝ × α)) :=
  toLex (part x,
    toLex (currentDefect G H host part threshold default state x, x))

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder ι] in
theorem priorityKey_injective (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (default : β) (state : State α β) :
    Function.Injective (priorityKey G H host part threshold default state) := by
  intro x y h
  exact congrArg (fun p : Lex (ι × Lex (ℝ × α)) => (ofLex (ofLex p).2).2) h

/-- The next target vertex.  The fallback is used only after `remaining` is
empty; all actual runs stop at that point. -/
noncomputable def next (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) : α := by
  let key := priorityKey G H host part threshold default state
  let subkey : state.remaining → Lex (ι × Lex (ℝ × α)) := fun x => key x
  let ord : LinearOrder state.remaining := LinearOrder.lift' subkey
    ((priorityKey_injective G H host part threshold default state).comp
      Subtype.val_injective)
  exact if h : state.remaining.Nonempty then
    (@Finset.max' state.remaining ord state.remaining.attach (by simpa using h) :
      state.remaining)
  else defaultTarget

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] in
theorem next_mem (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β)
    (hne : state.remaining.Nonempty) :
    next G H host part threshold defaultTarget default state ∈ state.remaining := by
  simp [next, hne]

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] in
/-- The selected vertex lies in a greatest target part among those still
unexposed. -/
theorem part_le_part_next (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β)
    (hne : state.remaining.Nonempty) {y : α} (hy : y ∈ state.remaining) :
    part y ≤ part (next G H host part threshold defaultTarget default state) := by
  let key := priorityKey G H host part threshold default state
  let subkey : state.remaining → Lex (ι × Lex (ℝ × α)) := fun x => key x
  let ord : LinearOrder state.remaining := LinearOrder.lift' subkey
    ((priorityKey_injective G H host part threshold default state).comp
      Subtype.val_injective)
  let yy : state.remaining := ⟨y, hy⟩
  have hmax : @LE.le state.remaining ord.toLE yy
      (@Finset.max' state.remaining ord state.remaining.attach (by simpa using hne)) :=
    @Finset.le_max' state.remaining ord state.remaining.attach yy (by simp [yy])
  change key (yy : α) ≤ key
    (↑(@Finset.max' state.remaining ord state.remaining.attach (by simpa using hne)) : α)
      at hmax
  have hkey : key y ≤
      key (next G H host part threshold defaultTarget default state) := by
    simpa [next, hne, key, subkey, yy] using hmax
  by_contra hnot
  have hlt : part (next G H host part threshold defaultTarget default state) < part y :=
    lt_of_not_ge hnot
  have hkeylt :
      key (next G H host part threshold defaultTarget default state) < key y := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact Or.inl hlt
  exact (not_lt_of_ge hkey) hkeylt

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] in
/-- Within the greatest remaining target part, the selected vertex has
maximum realized defect. -/
theorem currentDefect_le_next (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β)
    (hne : state.remaining.Nonempty) {y : α} (hy : y ∈ state.remaining)
    (hpart : part y =
      part (next G H host part threshold defaultTarget default state)) :
    currentDefect G H host part threshold default state y ≤
      currentDefect G H host part threshold default state
        (next G H host part threshold defaultTarget default state) := by
  let key := priorityKey G H host part threshold default state
  let subkey : state.remaining → Lex (ι × Lex (ℝ × α)) := fun x => key x
  let ord : LinearOrder state.remaining := LinearOrder.lift' subkey
    ((priorityKey_injective G H host part threshold default state).comp
      Subtype.val_injective)
  let yy : state.remaining := ⟨y, hy⟩
  have hmax : @LE.le state.remaining ord.toLE yy
      (@Finset.max' state.remaining ord state.remaining.attach (by simpa using hne)) :=
    @Finset.le_max' state.remaining ord state.remaining.attach yy (by simp [yy])
  change key (yy : α) ≤ key
    (↑(@Finset.max' state.remaining ord state.remaining.attach (by simpa using hne)) : α)
      at hmax
  have hkey : key y ≤
      key (next G H host part threshold defaultTarget default state) := by
    simpa [next, hne, key, subkey, yy] using hmax
  by_contra hnot
  have hlt : currentDefect G H host part threshold default state
      (next G H host part threshold defaultTarget default state) <
      currentDefect G H host part threshold default state y := lt_of_not_ge hnot
  have hkeylt :
      key (next G H host part threshold defaultTarget default state) < key y := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    right
    refine ⟨hpart.symm, ?_⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact Or.inl hlt
  exact (not_lt_of_ge hkey) hkeylt

/-! ## The injective branch -/

omit [DecidableEq α] [Fintype β] [LinearOrder ι] in
/-- If the full common neighborhood is nonempty and at least twice as large
as the already used set, Lee's three-branch rule is exactly the unused
common-neighborhood branch. -/
theorem choices_eq_unused_of_two_used_le
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (default : β)
    (state : RandomGreedy.State α β) (x : α)
    (hne : (RandomGreedy.fullCandidates G H host part default state x).Nonempty)
    (hused : 2 * (RandomGreedy.usedInPart part default state x).card ≤
      (RandomGreedy.fullCandidates G H host part default state x).card) :
    RandomGreedy.choices G H host part default state x =
      RandomGreedy.unusedCandidates G H host part default state x := by
  classical
  let N := RandomGreedy.fullCandidates G H host part default state x
  let U := RandomGreedy.usedInPart part default state x
  let L := RandomGreedy.unusedCandidates G H host part default state x
  have hNne : N ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (by simpa [N] using hne)
  have hNLU : N.card ≤ L.card + U.card := by
    simpa [L, RandomGreedy.unusedCandidates, N, U] using
      (Finset.card_le_card_sdiff_add_card (s := N) (t := U))
  have hnotSmall : ¬2 * L.card < N.card := by
    intro hsmall
    have hused' : 2 * U.card ≤ N.card := by simpa [N, U] using hused
    omega
  unfold RandomGreedy.choices
  dsimp
  simp [N, L, hNne, hnotSmall]

/-- Update at an explicitly specified target vertex. -/
noncomputable def stepAt (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β) (x : α)
    (state : State α β) (z : β) : State α β :=
  { core := RandomGreedy.step G H host part (threshold ∘ part)
      momentExponent default x state.core z
    remaining := state.remaining.erase x }

/-- One adaptive transition: apply the old three-branch update at the
state-selected target and erase that target from the remaining set. -/
noncomputable def step (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (state : State α β) (z : β) : State α β :=
  stepAt G H host part threshold momentExponent default
    (next G H host part threshold defaultTarget default state) state z

noncomputable def choices (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) : Finset β :=
  RandomGreedy.choices G H host part default state.core
    (next G H host part threshold defaultTarget default state)

/-! ## Partial-embedding invariant -/

/-- Precisely the complement of `remaining` has been embedded, with all
already forced edges preserved. -/
structure GoodState (G : SimpleGraph β) (H : SimpleGraph α)
    (host : ι → Finset β) (part : α → ι) (default : β)
    (state : State α β) : Prop where
  assigned_iff : ∀ x, RandomGreedy.assigned state.core x ↔ x ∉ state.remaining
  in_host : ∀ x, RandomGreedy.assigned state.core x →
    RandomGreedy.value default state.core x ∈ host (part x)
  injective : ∀ ⦃x y⦄, RandomGreedy.assigned state.core x →
    RandomGreedy.assigned state.core y →
    RandomGreedy.value default state.core x =
      RandomGreedy.value default state.core y → x = y
  map_adj : ∀ ⦃x y⦄, RandomGreedy.assigned state.core x →
    RandomGreedy.assigned state.core y → H.Adj x y →
    G.Adj (RandomGreedy.value default state.core x)
      (RandomGreedy.value default state.core y)
  before_remaining : ∀ ⦃x y⦄, x ∈ state.remaining →
    RandomGreedy.assigned state.core y → H.Adj x y → x < y
  parts_ordered : ∀ ⦃x y⦄, x ∈ state.remaining →
    RandomGreedy.assigned state.core y → part x ≤ part y

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] [Fintype β] in
theorem goodState_initial (G : SimpleGraph β) (H : SimpleGraph α)
    (host : ι → Finset β) (part : α → ι) (default : β) :
    GoodState G H host part default (initialState : State α β) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState]
  · intro x hx
    simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hx
  · intro x y hx
    simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hx
  · intro x y hx
    simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hx
  · intro x y hx hy
    simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hy
  · intro x y hx hy
    simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hy

theorem goodState_stepAt
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β)
    (hhost : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (_hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    {state : State α β} {x : α} (hx : x ∈ state.remaining) {z : β}
    (hmaxpart : ∀ ⦃a⦄, a ∈ state.remaining → part a ≤ part x)
    (hbelow : ∀ ⦃a⦄, a ∈ state.remaining.erase x → H.Adj a x → a < x)
    (hgood : GoodState G H host part default state)
    (hz : z ∈ RandomGreedy.unusedCandidates G H host part default state.core x) :
    GoodState G H host part default
      (stepAt G H host part threshold momentExponent default x state z) := by
  let state' := stepAt G H host part threshold momentExponent default x state z
  have hzfull : z ∈ RandomGreedy.fullCandidates G H host part default state.core x :=
    (Finset.mem_sdiff.mp hz).1
  have hzhost : z ∈ host (part x) :=
    Defect.commonNeighbors_subset_target G _ _ hzfull
  have hnew_old_ne : ∀ ⦃y⦄, RandomGreedy.assigned state.core y →
      z ≠ RandomGreedy.value default state.core y := by
    intro y hy
    by_cases hpx : part y = part x
    · exact fun heq => (Finset.mem_sdiff.mp hz).2
        (heq ▸ RandomGreedy.mem_usedInPart_of_assigned part default state.core hy hpx)
    · have hyhost := hgood.in_host y hy
      intro heq
      rw [heq] at hzhost
      exact Finset.disjoint_left.mp (hhost hpx) hyhost hzhost
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hyx : y = x
    · subst y
      simp [stepAt, RandomGreedy.assigned, RandomGreedy.step, hx]
    · change RandomGreedy.assigned
        (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
          default x state.core z) y ↔ y ∉ state.remaining.erase x
      rw [RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
        momentExponent default state.core hyx z]
      rw [hgood.assigned_iff]
      simp [hyx]
  · intro y hy
    by_cases hyx : y = x
    · subst y
      simpa [state', stepAt] using hzhost
    · change RandomGreedy.value default
        (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
          default x state.core z) y ∈ host (part y)
      rw [RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
        momentExponent default state.core hyx z]
      exact hgood.in_host y
        ((RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hyx z).mp hy)
  · intro a b ha hb hab
    by_cases hax : a = x
    · subst a
      by_cases hbx : b = x
      · exact hbx.symm
      · exfalso
        have hbOld := (RandomGreedy.assigned_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hbx z).mp hb
        have hvb := RandomGreedy.value_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hbx z
        exact hnew_old_ne hbOld (by simpa [state', stepAt, hvb] using hab)
    · by_cases hbx : b = x
      · subst b
        exfalso
        have haOld := (RandomGreedy.assigned_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hax z).mp ha
        have hva := RandomGreedy.value_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hax z
        exact hnew_old_ne haOld (by simpa [state', stepAt, hva] using hab.symm)
      · have haOld := (RandomGreedy.assigned_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hax z).mp ha
        have hbOld := (RandomGreedy.assigned_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hbx z).mp hb
        apply hgood.injective haOld hbOld
        simpa [state', stepAt,
          RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
            momentExponent default state.core hax z,
          RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
            momentExponent default state.core hbx z] using hab
  · intro a b ha hb hab
    by_cases hax : a = x
    · subst a
      have hbx : b ≠ x := fun h => H.irrefl (h ▸ hab)
      have hbOld := (RandomGreedy.assigned_step_of_ne G H host part
        (threshold ∘ part) momentExponent default state.core hbx z).mp hb
      have hxb : x < b := hgood.before_remaining hx hbOld hab
      have hbforward : b ∈ RandomGreedy.forwardNeighbors H x := by
        simp [RandomGreedy.forwardNeighbors, hab, hxb]
      have hadj : G.Adj z (RandomGreedy.value default state.core b) :=
        (((Defect.mem_commonNeighbors G _ _ z).mp hzfull).2
          ⟨b, hbforward⟩).symm
      simpa [state', stepAt,
        RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hbx z] using hadj
    · by_cases hbx : b = x
      · subst b
        have haOld := (RandomGreedy.assigned_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hax z).mp ha
        have hxa : x < a := hgood.before_remaining hx haOld hab.symm
        have haforward : a ∈ RandomGreedy.forwardNeighbors H x := by
          simp [RandomGreedy.forwardNeighbors, hab.symm, hxa]
        have hadj : G.Adj z (RandomGreedy.value default state.core a) :=
          (((Defect.mem_commonNeighbors G _ _ z).mp hzfull).2
            ⟨a, haforward⟩).symm
        simpa [state', stepAt,
          RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
            momentExponent default state.core hax z] using hadj.symm
      · have haOld := (RandomGreedy.assigned_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hax z).mp ha
        have hbOld := (RandomGreedy.assigned_step_of_ne G H host part
          (threshold ∘ part) momentExponent default state.core hbx z).mp hb
        simpa [state', stepAt,
          RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
            momentExponent default state.core hax z,
          RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
            momentExponent default state.core hbx z] using
          hgood.map_adj haOld hbOld hab
  · intro a b ha hb hab
    by_cases hbx : b = x
    · subst b
      exact hbelow ha hab
    · exact hgood.before_remaining (Finset.mem_erase.mp ha).2
        ((RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hbx z).mp hb) hab
  · intro a b ha hb
    by_cases hbx : b = x
    · subst b
      exact hmaxpart (Finset.mem_erase.mp ha).2
    · exact hgood.parts_ordered (Finset.mem_erase.mp ha).2
        ((RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hbx z).mp hb)

theorem goodState_step
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hhost : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    {state : State α β} (hne : state.remaining.Nonempty) {z : β}
    (hgood : GoodState G H host part default state)
    (hz : z ∈ RandomGreedy.unusedCandidates G H host part default state.core
      (next G H host part threshold defaultTarget default state)) :
    GoodState G H host part default
      (step G H host part threshold momentExponent defaultTarget default state z) := by
  let x := next G H host part threshold defaultTarget default state
  have hx : x ∈ state.remaining := by
    exact next_mem G H host part threshold defaultTarget default state hne
  have hbelow : ∀ ⦃a⦄, a ∈ state.remaining.erase x → H.Adj a x → a < x := by
    intro a ha hax
    have hle : part a ≤ part x := by
      exact part_le_part_next G H host part threshold defaultTarget default state
        hne (Finset.mem_erase.mp ha).2
    have hnepart : part a ≠ part x := hpart hax
    have hlt : part a < part x := lt_of_le_of_ne hle hnepart
    exact (horder hax).2 hlt
  have hmaxpart : ∀ ⦃a⦄, a ∈ state.remaining → part a ≤ part x := by
    intro a ha
    exact part_le_part_next G H host part threshold defaultTarget default state hne ha
  exact goodState_stepAt G H host part threshold momentExponent default hhost hpart
    hx hmaxpart hbelow hgood hz

/-! ## Maximum-defect order inside a target part -/

omit [DecidableEq β] [DecidableEq ι] [LinearOrder ι] in
theorem currentDefect_stepAt_of_same_part
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β)
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (state : State α β) {x y : α} (hxy : part x = part y) (z : β) :
    currentDefect G H host part threshold default
        (stepAt G H host part threshold momentExponent default y state z) x =
      currentDefect G H host part threshold default state x := by
  unfold currentDefect
  apply congrArg (fun q =>
    FiniteDefect.defect G (threshold (part x)) q (host (part x)))
  funext a
  apply RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
    momentExponent default state.core
  intro ha
  have hadj : H.Adj x (a : α) :=
    (Finset.mem_filter.mp a.property).2.1
  have hnepart := hpart hadj
  apply hnepart
  simpa [ha] using hxy

structure DefectsOrdered (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (default : β) (state : State α β) : Prop where
  ordered : ∀ ⦃y x⦄, RandomGreedy.assigned state.core y →
    x ∈ state.remaining → part y = part x →
    currentDefect G H host part threshold default state x ≤ state.core.defectSeen y

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder ι] in
theorem defectsOrdered_initial
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (default : β) :
    DefectsOrdered G H host part threshold default (initialState : State α β) := by
  constructor
  intro y x hy
  simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hy

omit [DecidableEq β] [DecidableEq ι] in
theorem defectsOrdered_step
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    {state : State α β} (hne : state.remaining.Nonempty) (z : β)
    (hgood : GoodState G H host part default state)
    (hordered : DefectsOrdered G H host part threshold default state) :
    DefectsOrdered G H host part threshold default
      (step G H host part threshold momentExponent defaultTarget default state z) := by
  let x := next G H host part threshold defaultTarget default state
  have hx : x ∈ state.remaining :=
    next_mem G H host part threshold defaultTarget default state hne
  constructor
  intro y a hy ha hya
  have haOld : a ∈ state.remaining := (Finset.mem_erase.mp ha).2
  by_cases hyx : y = x
  · subst y
    have hax : part a = part x := hya.symm
    have hmax := currentDefect_le_next G H host part threshold defaultTarget default
      state hne haOld hax
    change currentDefect G H host part threshold default
        (stepAt G H host part threshold momentExponent default x state z) a ≤
      (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
        default x state.core z).defectSeen x
    rw [currentDefect_stepAt_of_same_part G H host part threshold
      momentExponent default hpart state hax z]
    simpa [RandomGreedy.step, currentDefect] using hmax
  · have hyOld : RandomGreedy.assigned state.core y :=
      (RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
        momentExponent default state.core hyx z).mp hy
    have hxb : part x ≤ part y := hgood.parts_ordered hx hyOld
    have haxle : part a ≤ part x :=
      part_le_part_next G H host part threshold defaultTarget default state hne haOld
    have hsame : part a = part x := by
      apply le_antisymm haxle
      simpa [hya] using hxb
    have hold := hordered.ordered hyOld haOld hya
    change currentDefect G H host part threshold default
        (stepAt G H host part threshold momentExponent default x state z) a ≤
      (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
        default x state.core z).defectSeen y
    rw [currentDefect_stepAt_of_same_part G H host part threshold
      momentExponent default hpart state hsame z]
    simpa [RandomGreedy.step, hyx] using hold

/-! ## Lee's `j · ω` estimate -/

noncomputable def assignedInPart (part : α → ι) (state : State α β)
    (x : α) : Finset α := by
  classical
  exact Finset.univ.filter fun y =>
    RandomGreedy.assigned state.core y ∧ part y = part x

omit [DecidableEq α] [DecidableEq β] [Fintype β] [LinearOrder α] [LinearOrder ι] in
@[simp] theorem mem_assignedInPart (part : α → ι) (state : State α β)
    (x y : α) :
    y ∈ assignedInPart part state x ↔
      RandomGreedy.assigned state.core y ∧ part y = part x := by
  classical
  simp [assignedInPart]

omit [DecidableEq α] [Fintype β] [LinearOrder α] [LinearOrder ι] in
theorem usedInPart_card_le_assignedInPart_card
    (part : α → ι) (default : β) (state : State α β) (x : α) :
    (RandomGreedy.usedInPart part default state.core x).card ≤
      (assignedInPart part state x).card := by
  classical
  calc
    (RandomGreedy.usedInPart part default state.core x).card ≤
        (Finset.univ.filter fun y =>
          (state.core.image y).isSome ∧ part y = part x).card := by
      exact Finset.card_image_le
    _ = (assignedInPart part state x).card := by
      apply congrArg Finset.card
      ext y
      rw [mem_assignedInPart]
      simp [RandomGreedy.assigned]

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem assignedInPart_card_add_one_le_partVertices_card
    (G : SimpleGraph β) (H : SimpleGraph α)
    (host : ι → Finset β) (part : α → ι) (default : β)
    {state : State α β} {x : α} (hx : x ∈ state.remaining)
    (hgood : GoodState G H host part default state) :
    (assignedInPart part state x).card + 1 ≤
      (RandomGreedy.partVertices part x).card := by
  classical
  have hxnot : x ∉ assignedInPart part state x := by
    intro hxin
    have hassigned : RandomGreedy.assigned state.core x :=
      (mem_assignedInPart part state x x).mp hxin |>.1
    exact (hgood.assigned_iff x).mp hassigned hx
  rw [← Finset.card_insert_of_notMem hxnot]
  apply Finset.card_le_card
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · simp [RandomGreedy.partVertices]
  · have hypart := (mem_assignedInPart part state x y).mp hy |>.2
    simp [RandomGreedy.partVertices, hypart]

noncomputable def realizedDefect
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (default : β) (state : State α β) (x : α) : ℝ :=
  @ite ℝ (RandomGreedy.assigned state.core x)
    (Classical.propDecidable (RandomGreedy.assigned state.core x))
    (state.core.defectSeen x)
    (currentDefect G H host part threshold default state x)

noncomputable def partDefectMass
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (default : β) (state : State α β) (i : ι) (s : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter fun x => part x = i,
    realizedDefect G H host part threshold default state x ^ s

omit [DecidableEq α] [DecidableEq β] in
theorem mul_currentDefect_le_partDefectMass
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (default : β) {state : State α β} {x : α} {s : ℕ}
    (hs : 0 < s) (hx : x ∈ state.remaining)
    (hgood : GoodState G H host part default state)
    (hordered : DefectsOrdered G H host part threshold default state) :
    ((assignedInPart part state x).card + 1 : ℕ) *
        currentDefect G H host part threshold default state x ≤
      partDefectMass G H host part threshold default state (part x) s := by
  classical
  let P := assignedInPart part state x
  let S := insert x P
  let w := currentDefect G H host part threshold default state x
  let f := fun y =>
    realizedDefect G H host part threshold default state y ^ s
  have hw0 : 0 ≤ w := by
    exact FiniteDefect.defect_nonneg G _ _ _
  have hxnotP : x ∉ P := by
    intro hxin
    have hassigned : RandomGreedy.assigned state.core x :=
      ((mem_assignedInPart part state x x).mp (by simpa [P] using hxin)).1
    exact (hgood.assigned_iff x).mp hassigned hx
  have hSsub : S ⊆ Finset.univ.filter fun y => part y = part x := by
    intro y hy
    simp only [S, Finset.mem_insert] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with hyx | hyP
    · subst y
      rfl
    · exact ((mem_assignedInPart part state x y).mp (by simpa [P] using hyP)).2
  have hterm : ∀ y ∈ S, w ≤ f y := by
    intro y hy
    simp only [S, Finset.mem_insert] at hy
    rcases hy with hyx | hyP
    · subst y
      have hxunassigned : ¬RandomGreedy.assigned state.core x := by
        intro hassigned
        exact (hgood.assigned_iff x).mp hassigned hx
      simp only [f, realizedDefect, if_neg hxunassigned, w]
      by_cases hw : currentDefect G H host part threshold default state x = 0
      · simp [hw]
      · have hw1 : 1 ≤ currentDefect G H host part threshold default state x := by
          exact FiniteDefect.one_le_defect_of_ne_zero G hw
        have hp := pow_le_pow_right₀ hw1
          (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hs))
        simpa using hp
    · have hyP' : y ∈ assignedInPart part state x := by
        simpa [P] using hyP
      have hyassigned : RandomGreedy.assigned state.core y :=
        ((mem_assignedInPart part state x y).mp hyP').1
      have hypart : part y = part x :=
        ((mem_assignedInPart part state x y).mp hyP').2
      have hle : w ≤ state.core.defectSeen y :=
        hordered.ordered hyassigned hx hypart
      have hy0 : 0 ≤ state.core.defectSeen y := hw0.trans hle
      simp only [f, realizedDefect, if_pos hyassigned]
      by_cases hw : w = 0
      · simpa [hw] using pow_nonneg hy0 s
      · have hw1 : 1 ≤ w := by
          exact FiniteDefect.one_le_defect_of_ne_zero G hw
        have hy1 : 1 ≤ state.core.defectSeen y := hw1.trans hle
        have hp := pow_le_pow_right₀ hy1
          (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hs))
        exact hle.trans (by simpa using hp)
  have hnonneg : ∀ y ∈ (Finset.univ.filter fun y => part y = part x),
      y ∉ S → 0 ≤ f y := by
    intro y hy hnot
    by_cases hyassigned : RandomGreedy.assigned state.core y
    · have hypart : part y = part x := (Finset.mem_filter.mp hy).2
      have hle : w ≤ state.core.defectSeen y :=
        hordered.ordered hyassigned hx hypart
      simpa [f, realizedDefect, hyassigned] using pow_nonneg (hw0.trans hle) s
    · simp only [f, realizedDefect, if_neg hyassigned]
      exact pow_nonneg (FiniteDefect.defect_nonneg G _ _ _) s
  calc
    ((P.card + 1 : ℕ) : ℝ) * w = ∑ _y ∈ S, w := by
      simp [S, hxnotP]
    _ ≤ ∑ y ∈ S, f y := Finset.sum_le_sum fun y hy => hterm y hy
    _ ≤ ∑ y ∈ (Finset.univ.filter fun y => part y = part x), f y :=
      Finset.sum_le_sum_of_subset_of_nonneg hSsub hnonneg
    _ = partDefectMass G H host part threshold default state (part x) s := by
      rfl

omit [DecidableEq α] in
/-- Local form of Lee's deterministic success criterion. -/
theorem choices_eq_unused_of_partDefectMass_le
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hthreshold : ∀ i, 0 < threshold i)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    {state : State α β} (hne : state.remaining.Nonempty)
    (hgood : GoodState G H host part default state)
    (hordered : DefectsOrdered G H host part threshold default state)
    (hmass : partDefectMass G H host part threshold default state
      (part (next G H host part threshold defaultTarget default state)) momentExponent ≤
        (threshold (part (next G H host part threshold defaultTarget default state)) : ℝ) / 2)
    (hexponent : 0 < momentExponent) :
    choices G H host part threshold defaultTarget default state =
      RandomGreedy.unusedCandidates G H host part default state.core
        (next G H host part threshold defaultTarget default state) := by
  let x := next G H host part threshold defaultTarget default state
  let P := assignedInPart part state x
  let j := P.card + 1
  have hx : x ∈ state.remaining :=
    next_mem G H host part threshold defaultTarget default state hne
  have hj : 0 < j := by simp [j]
  have hjle : j ≤ (RandomGreedy.partVertices part x).card := by
    simpa [j, P] using
      assignedInPart_card_add_one_le_partVertices_card G H host part default hx hgood
  have hθj : 2 * j ≤ threshold (part x) := by
    exact (Nat.mul_le_mul_left 2 hjle).trans (hpartSize x)
  have hmul : (j : ℝ) *
      currentDefect G H host part threshold default state x ≤
        (threshold (part x) : ℝ) / 2 := by
    exact (mul_currentDefect_le_partDefectMass G H host part threshold default
      hexponent hx hgood hordered).trans (by simpa [x] using hmass)
  let q : RandomGreedy.forwardNeighbors H x → β := fun y =>
    RandomGreedy.value default state.core y
  have hcard : 2 * j ≤
      (RandomGreedy.fullCandidates G H host part default state.core x).card := by
    have h := two_mul_le_commonNeighbors_card_of_mul_defect_le G q (host (part x))
      (hthreshold (part x)) hj hθj
    apply h
    simpa [currentDefect, q] using hmul
  have hfullNonempty :
      (RandomGreedy.fullCandidates G H host part default state.core x).Nonempty := by
    apply Finset.card_pos.mp
    omega
  have husedCard :
      (RandomGreedy.usedInPart part default state.core x).card ≤ P.card := by
    simpa [P] using usedInPart_card_le_assignedInPart_card part default state x
  have htwiceUsed :
      2 * (RandomGreedy.usedInPart part default state.core x).card ≤
        (RandomGreedy.fullCandidates G H host part default state.core x).card := by
    omega
  exact choices_eq_unused_of_two_used_le G H host part default state.core x
    hfullNonempty htwiceUsed

end AdaptiveGreedy
/-! ### Upstream module `ErdosProblems/Erdos163/AdaptiveEmbedding.lean` -/

/-!
# Deterministic correctness of Lee's adaptive schedule

This file iterates the local maximum-defect estimate.  A successful run uses
an unused common neighbor at every transition; after exactly `|V(H)|`
transitions its recorded map is an ordinary (not induced) graph embedding.
-/

namespace AdaptiveGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β]
  [DecidableEq ι] [LinearOrder ι]

inductive SuccessfulRun
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β) :
    ℕ → State α β → State α β → Prop
  | nil (state) : SuccessfulRun G H host part threshold momentExponent
      defaultTarget default 0 state state
  | cons {fuel : ℕ} {state final : State α β} {z : β}
      (hne : state.remaining.Nonempty)
      (hz : z ∈ RandomGreedy.unusedCandidates G H host part default state.core
        (next G H host part threshold defaultTarget default state))
      (hrest : SuccessfulRun G H host part threshold momentExponent
        defaultTarget default fuel
        (step G H host part threshold momentExponent defaultTarget default state z) final) :
      SuccessfulRun G H host part threshold momentExponent
        defaultTarget default (fuel + 1) state final

theorem SuccessfulRun.remaining_card
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {fuel : ℕ} {state final : State α β}
    (hrun : SuccessfulRun G H host part threshold momentExponent
      defaultTarget default fuel state final) :
    final.remaining.card + fuel = state.remaining.card := by
  induction hrun with
  | nil state => simp
  | @cons fuel state final z hne hz hrest ih =>
      have hx := next_mem G H host part threshold defaultTarget default state hne
      have hcard :
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card + 1 = state.remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hx⟩)
      calc
        final.remaining.card + (fuel + 1) =
            (final.remaining.card + fuel) + 1 := by simp [Nat.add_assoc]
        _ = (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card + 1 := by rw [ih]
        _ = state.remaining.card := hcard

theorem SuccessfulRun.good_final
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hhost : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    {fuel : ℕ} {state final : State α β}
    (hrun : SuccessfulRun G H host part threshold momentExponent
      defaultTarget default fuel state final)
    (hgood : GoodState G H host part default state)
    (hordered : DefectsOrdered G H host part threshold default state) :
    GoodState G H host part default final ∧
      DefectsOrdered G H host part threshold default final := by
  induction hrun with
  | nil state => exact ⟨hgood, hordered⟩
  | @cons fuel state final z hne hz hrest ih =>
      exact ih
        (goodState_step G H host part threshold momentExponent defaultTarget default
          hhost hpart horder hne hgood hz)
        (defectsOrdered_step G H host part threshold momentExponent defaultTarget
          default hpart hne z hgood hordered)

theorem SuccessfulRun.hasCopy
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hhost : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    {final : State α β}
    (hrun : SuccessfulRun G H host part threshold momentExponent
      defaultTarget default (Fintype.card α) initialState final) :
    HasCopy H G := by
  have hcard := hrun.remaining_card G H host part threshold momentExponent
    defaultTarget default
  have hempty : final.remaining = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa [initialState] using hcard
  have hfinal := hrun.good_final G H host part threshold momentExponent
    defaultTarget default hhost hpart horder
    (goodState_initial G H host part default)
    (defectsOrdered_initial G H host part threshold default)
  refine ⟨{
    toFun := RandomGreedy.value default final.core
    injective' := ?_
    map_adj' := ?_
  }⟩
  · intro x y hxy
    exact hfinal.1.injective
      ((hfinal.1.assigned_iff x).2 (by simp [hempty]))
      ((hfinal.1.assigned_iff y).2 (by simp [hempty])) hxy
  · intro x y hxy
    exact hfinal.1.map_adj
      ((hfinal.1.assigned_iff x).2 (by simp [hempty]))
      ((hfinal.1.assigned_iff y).2 (by simp [hempty])) hxy

/-- A literal run of the random rule for which Lee's class-moment condition
holds at every nonterminal state. -/
inductive MassControlledRun
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β) :
    ℕ → State α β → State α β → Prop
  | nil (state) : MassControlledRun G H host part threshold momentExponent
      defaultTarget default 0 state state
  | cons {fuel : ℕ} {state final : State α β} {z : β}
      (hne : state.remaining.Nonempty)
      (hmass : partDefectMass G H host part threshold default state
        (part (next G H host part threshold defaultTarget default state)) momentExponent ≤
          (threshold (part
            (next G H host part threshold defaultTarget default state)) : ℝ) / 2)
      (hz : z ∈ choices G H host part threshold defaultTarget default state)
      (hrest : MassControlledRun G H host part threshold momentExponent
        defaultTarget default fuel
        (step G H host part threshold momentExponent defaultTarget default state z) final) :
      MassControlledRun G H host part threshold momentExponent
        defaultTarget default (fuel + 1) state final

theorem MassControlledRun.toSuccessful
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hhost : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (hthreshold : ∀ i, 0 < threshold i)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    (hexponent : 0 < momentExponent)
    {fuel : ℕ} {state final : State α β}
    (hrun : MassControlledRun G H host part threshold momentExponent
      defaultTarget default fuel state final)
    (hgood : GoodState G H host part default state)
    (hordered : DefectsOrdered G H host part threshold default state) :
    SuccessfulRun G H host part threshold momentExponent
      defaultTarget default fuel state final := by
  induction hrun with
  | nil state => exact .nil state
  | @cons fuel state final z hne hmass hz hrest ih =>
      have hchoices := choices_eq_unused_of_partDefectMass_le G H host part
        threshold momentExponent defaultTarget default hthreshold hpartSize hne
        hgood hordered hmass hexponent
      have hzunused : z ∈ RandomGreedy.unusedCandidates G H host part default
          state.core (next G H host part threshold defaultTarget default state) := by
        simpa [hchoices] using hz
      exact .cons hne hzunused
        (ih
          (goodState_step G H host part threshold momentExponent defaultTarget default
            hhost hpart horder hne hgood hzunused)
          (defectsOrdered_step G H host part threshold momentExponent defaultTarget
            default hpart hne z hgood hordered))

theorem MassControlledRun.hasCopy
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hhost : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (hthreshold : ∀ i, 0 < threshold i)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    (hexponent : 0 < momentExponent)
    {final : State α β}
    (hrun : MassControlledRun G H host part threshold momentExponent
      defaultTarget default (Fintype.card α) initialState final) :
    HasCopy H G := by
  exact (hrun.toSuccessful G H host part threshold momentExponent defaultTarget
    default hhost hpart horder hthreshold hpartSize hexponent
    (goodState_initial G H host part default)
    (defectsOrdered_initial G H host part threshold default)).hasCopy
      G H host part threshold momentExponent defaultTarget default hhost hpart horder

/-! ## Relating a visited class moment to the terminal realization -/

/-- The scheduling facts which hold for every run, including histories which
use one of the two failure branches. -/
structure ScheduleState (part : α → ι) (state : State α β) : Prop where
  assigned_iff : ∀ x, RandomGreedy.assigned state.core x ↔ x ∉ state.remaining
  parts_ordered : ∀ ⦃x y⦄, x ∈ state.remaining →
    RandomGreedy.assigned state.core y → part x ≤ part y

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] [Fintype β] [LinearOrder α] in
theorem scheduleState_initial (part : α → ι) :
    ScheduleState part (initialState : State α β) := by
  constructor
  · intro x
    simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState]
  · intro x y hx hy
    simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hy

omit [DecidableEq β] [DecidableEq ι] in
theorem scheduleState_step
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {state : State α β} (hne : state.remaining.Nonempty) (z : β)
    (hschedule : ScheduleState part state) :
    ScheduleState part
      (step G H host part threshold momentExponent defaultTarget default state z) := by
  let x := next G H host part threshold defaultTarget default state
  have hx := next_mem G H host part threshold defaultTarget default state hne
  constructor
  · intro y
    by_cases hyx : y = x
    · subst y
      change RandomGreedy.assigned
          (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
            default x state.core z) x ↔ x ∉ state.remaining.erase x
      simp
    · change RandomGreedy.assigned
        (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
          default x state.core z) y ↔ y ∉ state.remaining.erase x
      rw [RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
        momentExponent default state.core hyx z]
      rw [hschedule.assigned_iff]
      simp [hyx]
  · intro a b ha hb
    by_cases hbx : b = x
    · subst b
      exact part_le_part_next G H host part threshold defaultTarget default state hne
        (Finset.mem_erase.mp ha).2
    · exact hschedule.parts_ordered (Finset.mem_erase.mp ha).2
        ((RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hbx z).mp hb)

omit [DecidableEq β] in
theorem partDefectMass_stepAt_same_part
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent s : ℕ) (default : β)
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    {state : State α β} {x : α} (hx : x ∈ state.remaining) (z : β)
    (hschedule : ScheduleState part state) :
    partDefectMass G H host part threshold default
        (stepAt G H host part threshold momentExponent default x state z) (part x) s =
      partDefectMass G H host part threshold default state (part x) s := by
  classical
  unfold partDefectMass
  apply Finset.sum_congr rfl
  intro y hy
  have hypart : part y = part x := (Finset.mem_filter.mp hy).2
  by_cases hyx : y = x
  · subst y
    have hxunassigned : ¬ RandomGreedy.assigned state.core x := by
      intro hassigned
      exact ((hschedule.assigned_iff x).mp hassigned) hx
    have hxassigned' : RandomGreedy.assigned
        (stepAt G H host part threshold momentExponent default x state z).core x := by
      exact RandomGreedy.assigned_step_self G H host part (threshold ∘ part)
        momentExponent default state.core x z
    simp only [realizedDefect, if_pos hxassigned', if_neg hxunassigned]
    simp [stepAt, RandomGreedy.step, currentDefect]
  · have hstable := currentDefect_stepAt_of_same_part G H host part threshold
      momentExponent default hpart state hypart z
    have hassigned_iff : RandomGreedy.assigned
          (stepAt G H host part threshold momentExponent default x state z).core y ↔
        RandomGreedy.assigned state.core y := by
      exact RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
        momentExponent default state.core hyx z
    by_cases hyassigned : RandomGreedy.assigned state.core y
    · have hyassigned' := hassigned_iff.mpr hyassigned
      simp only [realizedDefect, if_pos hyassigned', if_pos hyassigned]
      simp [stepAt, RandomGreedy.step, hyx]
    · have hyassigned' : ¬ RandomGreedy.assigned
          (stepAt G H host part threshold momentExponent default x state z).core y :=
        fun h => hyassigned (hassigned_iff.mp h)
      simp only [realizedDefect, if_neg hyassigned', if_neg hyassigned]
      exact congrArg (fun t : ℝ => t ^ s) hstable

omit [DecidableEq β] in
theorem partDefectMass_stepAt_of_part_assigned
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent s : ℕ) (default : β)
    {state : State α β} {x : α} (i : ι) (z : β)
    (hx : x ∈ state.remaining)
    (hschedule : ScheduleState part state)
    (hall : ∀ y, part y = i → RandomGreedy.assigned state.core y) :
    partDefectMass G H host part threshold default
        (stepAt G H host part threshold momentExponent default x state z) i s =
      partDefectMass G H host part threshold default state i s := by
  classical
  unfold partDefectMass
  apply Finset.sum_congr rfl
  intro y hy
  have hypart : part y = i := (Finset.mem_filter.mp hy).2
  have hyassigned := hall y hypart
  have hyx : y ≠ x := by
    intro heq
    subst y
    exact ((hschedule.assigned_iff x).mp hyassigned) hx
  have hassigned_iff : RandomGreedy.assigned
        (stepAt G H host part threshold momentExponent default x state z).core y ↔
      RandomGreedy.assigned state.core y := by
    exact RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
      momentExponent default state.core hyx z
  have hyassigned' := hassigned_iff.mpr hyassigned
  simp only [realizedDefect, if_pos hyassigned', if_pos hyassigned]
  simp [stepAt, RandomGreedy.step, hyx]

/-- Once a target part becomes the greatest remaining part, its realized
defect mass no longer changes during the rest of a run.  While that part is
active this is `partDefectMass_stepAt_same_part`; after the schedule moves to
a smaller part, every vertex of the old part is already assigned. -/
theorem partDefectMass_final_eq_of_stateRun
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent s : ℕ) (defaultTarget : α) (default : β)
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    {fuel : ℕ} {state final : State α β} {i : ι}
    (hrun : AdaptiveProcess.StateRun
      (choices G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      fuel state final)
    (hschedule : ScheduleState part state)
    (hparts : ∀ ⦃y⦄, y ∈ state.remaining → part y ≤ i)
    (hfuel : fuel ≤ state.remaining.card) :
    partDefectMass G H host part threshold default final i s =
      partDefectMass G H host part threshold default state i s := by
  induction hrun with
  | nil state => rfl
  | @cons fuel state final z hz hrest ih =>
      have hcardpos : 0 < state.remaining.card := by omega
      have hne : state.remaining.Nonempty := Finset.card_pos.mp hcardpos
      let x := next G H host part threshold defaultTarget default state
      have hx : x ∈ state.remaining :=
        next_mem G H host part threshold defaultTarget default state hne
      have hxi : part x ≤ i := hparts hx
      have hstepMass :
          partDefectMass G H host part threshold default
              (step G H host part threshold momentExponent defaultTarget default
                state z) i s =
            partDefectMass G H host part threshold default state i s := by
        by_cases hxiEq : part x = i
        · subst i
          simpa [step, x] using
            partDefectMass_stepAt_same_part G H host part threshold
              momentExponent s default hpart hx z hschedule
        · have hxilt : part x < i := lt_of_le_of_ne hxi hxiEq
          have hall : ∀ y, part y = i →
              RandomGreedy.assigned state.core y := by
            intro y hyi
            by_contra hyassigned
            have hyrem : y ∈ state.remaining := by
              by_contra hynot
              exact hyassigned ((hschedule.assigned_iff y).2 hynot)
            have hiyx : i ≤ part x := by
              simpa [hyi, x] using
                part_le_part_next G H host part threshold defaultTarget default
                  state hne hyrem
            exact (not_le_of_gt hxilt) hiyx
          simpa [step, x] using
            partDefectMass_stepAt_of_part_assigned G H host part threshold
              momentExponent s default i z hx hschedule hall
      have hschedule' : ScheduleState part
          (step G H host part threshold momentExponent defaultTarget default
            state z) :=
        scheduleState_step G H host part threshold momentExponent defaultTarget
          default hne z hschedule
      have hparts' : ∀ ⦃y⦄,
          y ∈ (step G H host part threshold momentExponent defaultTarget default
            state z).remaining → part y ≤ i := by
        intro y hy
        exact hparts (Finset.mem_erase.mp (by simpa [step, stepAt, x] using hy)).2
      have hfuel' : fuel ≤
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      exact (ih hschedule' hparts' hfuel').trans hstepMass

/-- A full random run whose terminal mass is small in every target part is a
mass-controlled run: the preceding trace lemma transports the terminal bound
back to the unique time at which each part is active. -/
theorem stateRun_to_massControlled
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    {fuel : ℕ} {state final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (choices G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      fuel state final)
    (hschedule : ScheduleState part state)
    (hfuel : fuel ≤ state.remaining.card)
    (hfinal : ∀ i, partDefectMass G H host part threshold default final i
      momentExponent ≤ (threshold i : ℝ) / 2) :
    MassControlledRun G H host part threshold momentExponent defaultTarget
      default fuel state final := by
  induction hrun with
  | nil state => exact .nil state
  | @cons fuel state final z hz hrest ih =>
      have hcardpos : 0 < state.remaining.card := by omega
      have hne : state.remaining.Nonempty := Finset.card_pos.mp hcardpos
      let x := next G H host part threshold defaultTarget default state
      have hx : x ∈ state.remaining :=
        next_mem G H host part threshold defaultTarget default state hne
      have hparts : ∀ ⦃y⦄, y ∈ state.remaining → part y ≤ part x := by
        intro y hy
        simpa [x] using
          part_le_part_next G H host part threshold defaultTarget default state
            hne hy
      have htrace := partDefectMass_final_eq_of_stateRun G H host part threshold
        momentExponent momentExponent defaultTarget default hpart
        (.cons hz hrest) hschedule hparts hfuel
      have hmass : partDefectMass G H host part threshold default state
          (part x) momentExponent ≤ (threshold (part x) : ℝ) / 2 := by
        rw [← htrace]
        exact hfinal (part x)
      have hschedule' : ScheduleState part
          (step G H host part threshold momentExponent defaultTarget default
            state z) :=
        scheduleState_step G H host part threshold momentExponent defaultTarget
          default hne z hschedule
      have hfuel' : fuel ≤
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      exact .cons hne (by simpa [x] using hmass) hz
        (ih hschedule' hfuel' hfinal)

/-- Terminal form of Lee's deterministic embedding criterion. -/
theorem hasCopy_of_stateRun_and_terminal_masses
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hhost : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (hthreshold : ∀ i, 0 < threshold i)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    (hexponent : 0 < momentExponent)
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (choices G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final)
    (hfinal : ∀ i, partDefectMass G H host part threshold default final i
      momentExponent ≤ (threshold i : ℝ) / 2) :
    HasCopy H G := by
  have hcontrolled := stateRun_to_massControlled G H host part threshold
    momentExponent defaultTarget default hpart hrun
    (scheduleState_initial part) (by simp [initialState]) hfinal
  exact hcontrolled.hasCopy G H host part threshold momentExponent
    defaultTarget default hhost hpart horder hthreshold hpartSize hexponent

end AdaptiveGreedy
/-! ### Upstream module `ErdosProblems/Erdos163/AdaptiveAverage.lean` -/

/-!
# Averaging Lee's terminal class criterion

This file converts a weighted bound for the expected recorded defects into a
single run satisfying the deterministic terminal-mass criterion.  Summing
with weight `2 / θ_i` is the step which retains Lee's decisive factor
`|W_i| / θ_i` rather than losing a factor equal to the whole target order.
-/

namespace AdaptiveGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β]
  [DecidableEq ι] [LinearOrder ι]

noncomputable def average
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (payoff : State α β → ℝ) : ℝ :=
  AdaptiveProcess.average
    (choices G H host part threshold defaultTarget default)
    (step G H host part threshold momentExponent defaultTarget default)
    (Fintype.card α) initialState payoff

omit [DecidableEq α] in
theorem choices_nonempty
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) :
    (choices G H host part threshold defaultTarget default state).Nonempty := by
  exact RandomGreedy.choices_nonempty G H host hhost part default state.core
    (next G H host part threshold defaultTarget default state)

omit [DecidableEq β] [DecidableEq ι] in
theorem stateRun_remaining_card
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (runChoices : State α β → Finset β)
    {fuel : ℕ} {state final : State α β}
    (hrun : AdaptiveProcess.StateRun
      runChoices
      (step G H host part threshold momentExponent defaultTarget default)
      fuel state final)
    (hfuel : fuel ≤ state.remaining.card) :
    final.remaining.card + fuel = state.remaining.card := by
  induction hrun with
  | nil state => simp
  | @cons fuel state final z hz hrest ih =>
      have hcardpos : 0 < state.remaining.card := by omega
      have hne : state.remaining.Nonempty := Finset.card_pos.mp hcardpos
      have hx := next_mem G H host part threshold defaultTarget default state hne
      have hfuel' : fuel ≤
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      have hcard :
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card + 1 = state.remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      calc
        final.remaining.card + (fuel + 1) =
            (final.remaining.card + fuel) + 1 := by omega
        _ = (step G H host part threshold momentExponent defaultTarget default
              state z).remaining.card + 1 := by rw [ih hfuel']
        _ = state.remaining.card := hcard

omit [DecidableEq β] [DecidableEq ι] in
theorem stateRun_schedule_final
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (runChoices : State α β → Finset β)
    {fuel : ℕ} {state final : State α β}
    (hrun : AdaptiveProcess.StateRun
      runChoices
      (step G H host part threshold momentExponent defaultTarget default)
      fuel state final)
    (hschedule : ScheduleState part state)
    (hfuel : fuel ≤ state.remaining.card) :
    ScheduleState part final := by
  induction hrun with
  | nil state => exact hschedule
  | @cons fuel state final z hz hrest ih =>
      have hcardpos : 0 < state.remaining.card := by omega
      have hne : state.remaining.Nonempty := Finset.card_pos.mp hcardpos
      have hx := next_mem G H host part threshold defaultTarget default state hne
      have hfuel' : fuel ≤
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      exact ih
        (scheduleState_step G H host part threshold momentExponent defaultTarget
          default hne z hschedule) hfuel'

/-! ## Recorded defects for an adaptive exposure order -/

structure RecordedDefects (momentExponent : ℕ) (state : State α β) : Prop where
  recorded : ∀ x, RandomGreedy.assigned state.core x →
    state.core.observed x =
      if state.core.defectSeen x = 0 then 0
      else state.core.defectSeen x ^ momentExponent
  defect_zero_or_one_le : ∀ x, RandomGreedy.assigned state.core x →
    state.core.defectSeen x = 0 ∨ 1 ≤ state.core.defectSeen x

omit [DecidableEq α] [DecidableEq β] [Fintype β] [LinearOrder α] in
theorem recordedDefects_initial (momentExponent : ℕ) :
    RecordedDefects momentExponent (initialState : State α β) := by
  constructor <;> intro x hx
  · simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hx
  · simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hx

omit [DecidableEq β] [DecidableEq ι] [LinearOrder ι] in
theorem recordedDefects_stepAt
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β) (x : α)
    {state : State α β} (z : β)
    (hstate : RecordedDefects momentExponent state) :
    RecordedDefects momentExponent
      (stepAt G H host part threshold momentExponent default x state z) := by
  constructor
  · intro y hy
    by_cases hyx : y = x
    · subst y
      simp [stepAt, RandomGreedy.step, FiniteDefect.defectPower]
    · have hyold : RandomGreedy.assigned state.core y :=
        (RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hyx z).mp hy
      simpa [stepAt, RandomGreedy.step, hyx] using hstate.recorded y hyold
  · intro y hy
    by_cases hyx : y = x
    · subst y
      simp only [stepAt, RandomGreedy.step, Function.update_self]
      by_cases hz : FiniteDefect.defect G (threshold (part x))
          (fun y : RandomGreedy.forwardNeighbors H x =>
            RandomGreedy.value default state.core y) (host (part x)) = 0
      · exact Or.inl hz
      · exact Or.inr (FiniteDefect.one_le_defect_of_ne_zero G hz)
    · have hyold : RandomGreedy.assigned state.core y :=
        (RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hyx z).mp hy
      simpa [stepAt, RandomGreedy.step, hyx] using
        hstate.defect_zero_or_one_le y hyold

omit [DecidableEq β] [DecidableEq ι] in
theorem stateRun_recordedDefects_final
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (runChoices : State α β → Finset β)
    {fuel : ℕ} {state final : State α β}
    (hrun : AdaptiveProcess.StateRun
      runChoices
      (step G H host part threshold momentExponent defaultTarget default)
      fuel state final)
    (hstate : RecordedDefects momentExponent state) :
    RecordedDefects momentExponent final := by
  induction hrun with
  | nil state => exact hstate
  | @cons fuel state final z hz hrest ih =>
      exact ih (recordedDefects_stepAt G H host part threshold momentExponent
        default (next G H host part threshold defaultTarget default state) z hstate)

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] [LinearOrder α] in
theorem final_observed_nonneg
    (momentExponent : ℕ) {state : State α β}
    (hrecorded : RecordedDefects momentExponent state) {x : α}
    (hx : RandomGreedy.assigned state.core x) :
    0 ≤ state.core.observed x := by
  rw [hrecorded.recorded x hx]
  split_ifs with hz
  · exact le_rfl
  · exact pow_nonneg
      ((hrecorded.defect_zero_or_one_le x hx).resolve_left hz |>.trans' zero_le_one) _

omit [DecidableEq α] [DecidableEq β] in
theorem partDefectMass_eq_sum_observed_of_complete
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β) (hexponent : 0 < momentExponent)
    {state : State α β} (hschedule : ScheduleState part state)
    (hempty : state.remaining = ∅)
    (hrecorded : RecordedDefects momentExponent state) (i : ι) :
    partDefectMass G H host part threshold default state i momentExponent =
      ∑ x ∈ Finset.univ.filter fun x => part x = i, state.core.observed x := by
  unfold partDefectMass
  apply Finset.sum_congr rfl
  intro x hx
  have hxassigned : RandomGreedy.assigned state.core x :=
    (hschedule.assigned_iff x).2 (by simp [hempty])
  simp only [realizedDefect, if_pos hxassigned]
  rw [hrecorded.recorded x hxassigned]
  by_cases hz : state.core.defectSeen x = 0
  · simp [hz, Nat.ne_of_gt hexponent]
  · simp [hz]

/-! ## Selection of a run -/

theorem hasCopy_of_weighted_average_observed_lt_one
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (hhostNonempty : ∀ i, (host i).Nonempty)
    (hhostDisjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (hthreshold : ∀ i, 0 < threshold i)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    (hexponent : 0 < momentExponent)
    (htotal :
      ∑ x : α, (2 / (threshold (part x) : ℝ)) *
          average G H host part threshold momentExponent defaultTarget default
            (fun final => final.core.observed x) < 1) :
    HasCopy H G := by
  let payoff : State α β → ℝ := fun final =>
    ∑ x : α, (2 / (threshold (part x) : ℝ)) * final.core.observed x
  have havg : average G H host part threshold momentExponent defaultTarget
      default payoff =
      ∑ x : α, (2 / (threshold (part x) : ℝ)) *
        average G H host part threshold momentExponent defaultTarget default
          (fun final => final.core.observed x) := by
    unfold average payoff
    rw [AdaptiveProcess.average_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact AdaptiveProcess.average_const_mul _ _ _ _ _ _
  obtain ⟨final, hrun, hpayoff⟩ :=
    AdaptiveProcess.exists_stateRun_le_average
      (choices G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (choices_nonempty G H host hhostNonempty part threshold defaultTarget default)
      (Fintype.card α) initialState payoff
  have hpayoff_lt : payoff final < 1 := by
    change payoff final ≤
      average G H host part threshold momentExponent defaultTarget default payoff
      at hpayoff
    have havg_lt :
        average G H host part threshold momentExponent defaultTarget default payoff < 1 := by
      rw [havg]
      exact htotal
    exact hpayoff.trans_lt havg_lt
  have hfuel : Fintype.card α ≤
      (initialState : State α β).remaining.card := by simp [initialState]
  have hcard := stateRun_remaining_card G H host part threshold momentExponent
    defaultTarget default
      (choices G H host part threshold defaultTarget default) hrun hfuel
  have hempty : final.remaining = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa [initialState] using hcard
  have hschedule := stateRun_schedule_final G H host part threshold momentExponent
    defaultTarget default
      (choices G H host part threshold defaultTarget default) hrun
      (scheduleState_initial part) hfuel
  have hrecorded := stateRun_recordedDefects_final G H host part threshold
    momentExponent defaultTarget default
      (choices G H host part threshold defaultTarget default) hrun
      (recordedDefects_initial momentExponent)
  apply hasCopy_of_stateRun_and_terminal_masses G H host part threshold
    momentExponent defaultTarget default hhostDisjoint hpart horder hthreshold
    hpartSize hexponent hrun
  intro i
  have hmass := partDefectMass_eq_sum_observed_of_complete G H host part
    threshold momentExponent default hexponent hschedule hempty hrecorded i
  have hpartPayoff :
      (2 / (threshold i : ℝ)) *
          partDefectMass G H host part threshold default final i momentExponent ≤
        payoff final := by
    rw [hmass]
    rw [Finset.mul_sum]
    dsimp [payoff]
    calc
      (∑ x ∈ Finset.univ.filter fun x => part x = i,
          2 / (threshold i : ℝ) * final.core.observed x) =
        ∑ x ∈ Finset.univ.filter fun x => part x = i,
          2 / (threshold (part x) : ℝ) * final.core.observed x := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [(Finset.mem_filter.mp hx).2]
      _ ≤ ∑ x ∈ (Finset.univ : Finset α),
          2 / (threshold (part x) : ℝ) * final.core.observed x := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.filter_subset _ _
            · intro x hx hxi
              have hθ0 : (0 : ℝ) ≤ threshold (part x) := by positivity
              exact mul_nonneg (div_nonneg (by norm_num) hθ0)
                (final_observed_nonneg momentExponent hrecorded
                  ((hschedule.assigned_iff x).2 (by simp [hempty])))
  have hweighted_lt :
      (2 / (threshold i : ℝ)) *
          partDefectMass G H host part threshold default final i momentExponent < 1 :=
    hpartPayoff.trans_lt hpayoff_lt
  have hθ : (0 : ℝ) < threshold i := by exact_mod_cast hthreshold i
  have hmass0 : 0 ≤
      partDefectMass G H host part threshold default final i momentExponent := by
    rw [hmass]
    exact Finset.sum_nonneg fun x hx =>
      final_observed_nonneg momentExponent hrecorded
        ((hschedule.assigned_iff x).2 (by simp [hempty]))
  have hscaled :
      (2 / (threshold i : ℝ) *
          partDefectMass G H host part threshold default final i momentExponent) *
          threshold i < 1 * threshold i :=
    mul_lt_mul_of_pos_right hweighted_lt hθ
  have hcancel :
      (2 / (threshold i : ℝ) *
        partDefectMass G H host part threshold default final i momentExponent) *
          threshold i =
        2 * partDefectMass G H host part threshold default final i momentExponent := by
    field_simp
  rw [hcancel, one_mul] at hscaled
  nlinarith

end AdaptiveGreedy
/-! ### Upstream module `ErdosProblems/Erdos163/AdaptiveNeutralization.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Change of measure for the adaptive greedy schedule

Neutralizing a target vertex replaces its three-branch candidate set by its
whole host part.  The next target may depend on the current state, so this
file uses `AdaptiveProcess.average_le_weightedAverage` and proves that its
state weights are exactly the recorded product of local likelihood costs.
-/

open _root_.Finset

namespace AdaptiveGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β]
  [DecidableEq ι] [LinearOrder ι]

noncomputable def maskedChoices (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) : Finset β :=
  let x := next G H host part threshold defaultTarget default state
  if x ∈ I then host (part x)
  else choices G H host part threshold defaultTarget default state

noncomputable def neutralAverage (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (payoff : State α β → ℝ) : ℝ :=
  AdaptiveProcess.average
    (maskedChoices I G H host part threshold defaultTarget default)
    (step G H host part threshold momentExponent defaultTarget default)
    (Fintype.card α) initialState payoff

def changeSet (I₁ I₂ : Finset α) : Finset α := I₂ \ I₁

noncomputable def changeWeight (I₁ I₂ : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) : ℝ :=
  let x := next G H host part threshold defaultTarget default state
  if x ∈ changeSet I₁ I₂ then
    RandomGreedy.localCost G H host part default state.core x
  else 1

theorem maskedChoices_nonempty (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) :
    (maskedChoices I G H host part threshold defaultTarget default state).Nonempty := by
  unfold maskedChoices
  dsimp
  split_ifs
  · exact hhost _
  · exact choices_nonempty G H host hhost part threshold defaultTarget default state

theorem maskedChoices_mono {I₁ I₂ : Finset α} (hI : I₁ ⊆ I₂)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) :
    maskedChoices I₁ G H host part threshold defaultTarget default state ⊆
      maskedChoices I₂ G H host part threshold defaultTarget default state := by
  let x := next G H host part threshold defaultTarget default state
  by_cases hx₁ : x ∈ I₁
  · have hx₂ := hI hx₁
    simp [maskedChoices, x, hx₁, hx₂]
  · by_cases hx₂ : x ∈ I₂
    · simpa [maskedChoices, choices, x, hx₁, hx₂] using
        RandomGreedy.choices_subset_host G H host part default state.core x
    · simp [maskedChoices, x, hx₁, hx₂]

theorem maskedChoices_ratio_le_weight {I₁ I₂ : Finset α} (hI : I₁ ⊆ I₂)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) :
    ((maskedChoices I₂ G H host part threshold defaultTarget default state).card : ℝ) /
        (maskedChoices I₁ G H host part threshold defaultTarget default state).card ≤
      changeWeight I₁ I₂ G H host part threshold defaultTarget default state := by
  let x := next G H host part threshold defaultTarget default state
  by_cases hx₁ : x ∈ I₁
  · have hx₂ := hI hx₁
    have hcard : ((host (part x)).card : ℝ) ≠ 0 := by
      exact_mod_cast (hhost (part x)).card_ne_zero
    simp [maskedChoices, changeWeight, changeSet, x, hx₁, hx₂, hcard]
  · by_cases hx₂ : x ∈ I₂
    · simp only [maskedChoices, x, hx₁, hx₂, if_false, if_true]
      rw [changeWeight, if_pos (by simp [changeSet, x, hx₁, hx₂])]
      simpa [choices] using
        RandomGreedy.host_card_div_choices_card_le_cost G H host hhost part
          default state.core x
    · have hne := choices_nonempty G H host hhost part threshold defaultTarget
        default state
      have hcard :
          ((choices G H host part threshold defaultTarget default state).card : ℝ) ≠ 0 := by
        exact_mod_cast hne.card_ne_zero
      simp [maskedChoices, changeWeight, changeSet, x, hx₁, hx₂, hcard]

omit [DecidableEq β] [DecidableEq ι] in
theorem changeWeight_nonneg (I₁ I₂ : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) (state : State α β) :
    0 ≤ changeWeight I₁ I₂ G H host part threshold defaultTarget default state := by
  unfold changeWeight
  dsimp
  split_ifs
  · exact RandomGreedy.localCost_nonneg G H host part default state.core _
  · norm_num

theorem neutralAverage_le_weighted {I₁ I₂ : Finset α} (hI : I₁ ⊆ I₂)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ) (momentExponent : ℕ)
    (defaultTarget : α) (default : β) (payoff : State α β → ℝ)
    (hpayoff : ∀ state, 0 ≤ payoff state) :
    neutralAverage I₁ G H host part threshold momentExponent defaultTarget
        default payoff ≤
      AdaptiveProcess.weightedAverage
        (maskedChoices I₂ G H host part threshold defaultTarget default)
        (step G H host part threshold momentExponent defaultTarget default)
        (changeWeight I₁ I₂ G H host part threshold defaultTarget default)
        (Fintype.card α) initialState payoff := by
  apply AdaptiveProcess.average_le_weightedAverage
  · exact fun state => maskedChoices_nonempty I₁ G H host hhost part threshold
      defaultTarget default state
  · exact fun state => maskedChoices_nonempty I₂ G H host hhost part threshold
      defaultTarget default state
  · exact fun state => maskedChoices_mono hI G H host part threshold
      defaultTarget default state
  · exact fun state => maskedChoices_ratio_le_weight hI G H host hhost part
      threshold defaultTarget default state
  · exact fun state => changeWeight_nonneg I₁ I₂ G H host part threshold
      defaultTarget default state
  · exact hpayoff

noncomputable def costProduct (J remaining : Finset α)
    (state : State α β) : ℝ :=
  ∏ x ∈ J.filter (· ∈ remaining), state.core.costSeen x

theorem stateRun_costSeen_eq_of_not_mem (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {fuel : ℕ} {state final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      fuel state final)
    (hfuel : fuel ≤ state.remaining.card)
    {a : α} (ha : a ∉ state.remaining) :
    final.core.costSeen a = state.core.costSeen a := by
  induction hrun with
  | nil state => rfl
  | @cons fuel state final z hz hrest ih =>
      have hcardpos : 0 < state.remaining.card := by omega
      have hne : state.remaining.Nonempty := Finset.card_pos.mp hcardpos
      let x := next G H host part threshold defaultTarget default state
      have hx : x ∈ state.remaining :=
        next_mem G H host part threshold defaultTarget default state hne
      have hax : a ≠ x := fun h => ha (h ▸ hx)
      have hfuel' : fuel ≤
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      rw [ih hfuel' (by simpa [step, stepAt, x, hax] using ha)]
      simp [step, stepAt, RandomGreedy.step, x, hax]

omit [DecidableEq β] [Fintype α] [Fintype β] [LinearOrder α] in
theorem costProduct_erase_of_mem (J remaining : Finset α) {x : α}
    (hxJ : x ∈ J) (hxrem : x ∈ remaining) (state : State α β) :
    costProduct J remaining state =
      state.core.costSeen x * costProduct J (remaining.erase x) state := by
  classical
  unfold costProduct
  have hfilter : J.filter (· ∈ remaining) =
      insert x (J.filter (· ∈ remaining.erase x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hyJ, hyrem⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyJ, hyx, hyrem⟩
    · rintro (rfl | ⟨hyJ, hyx, hyrem⟩)
      · exact ⟨hxJ, hxrem⟩
      · exact ⟨hyJ, hyrem⟩
  rw [hfilter, Finset.prod_insert]
  simp

omit [DecidableEq β] [Fintype α] [Fintype β] [LinearOrder α] in
theorem costProduct_erase_of_not_mem (J remaining : Finset α) {x : α}
    (hxJ : x ∉ J) (state : State α β) :
    costProduct J remaining state = costProduct J (remaining.erase x) state := by
  classical
  unfold costProduct
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hyJ, hyrem⟩
    exact ⟨hyJ, fun hyx => hxJ (hyx ▸ hyJ), hyrem⟩
  · rintro ⟨hyJ, hyx, hyrem⟩
    exact ⟨hyJ, hyrem⟩

/-- The adaptive weighted average is the ordinary neutralized average with
the product of all newly inserted local costs. -/
theorem weightedAverage_eq_costProduct (I₁ I₂ : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {fuel : ℕ} (state : State α β) (hfuel : fuel = state.remaining.card)
    (payoff : State α β → ℝ) :
    AdaptiveProcess.weightedAverage
        (maskedChoices I₂ G H host part threshold defaultTarget default)
        (step G H host part threshold momentExponent defaultTarget default)
        (changeWeight I₁ I₂ G H host part threshold defaultTarget default)
        fuel state payoff =
      AdaptiveProcess.average
        (maskedChoices I₂ G H host part threshold defaultTarget default)
        (step G H host part threshold momentExponent defaultTarget default)
        fuel state
        (fun final => payoff final *
          costProduct (changeSet I₁ I₂) state.remaining final) := by
  induction fuel generalizing state with
  | zero =>
      have hempty : state.remaining = ∅ := Finset.card_eq_zero.mp hfuel.symm
      simp [costProduct, hempty]
  | succ fuel ih =>
      have hcardpos : 0 < state.remaining.card := by omega
      have hne : state.remaining.Nonempty := Finset.card_pos.mp hcardpos
      let x := next G H host part threshold defaultTarget default state
      have hx : x ∈ state.remaining :=
        next_mem G H host part threshold defaultTarget default state hne
      have hcard : fuel =
          (step G H host part threshold momentExponent defaultTarget default
            state (default : β)).remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      rw [AdaptiveProcess.weightedAverage_succ, AdaptiveProcess.average_succ]
      apply Finset.expect_congr rfl
      intro z hz
      have hcardz : fuel =
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card := by simpa [step, stepAt] using hcard
      rw [ih _ hcardz]
      have hremaining :
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining = state.remaining.erase x := rfl
      by_cases hxJ : x ∈ changeSet I₁ I₂
      · rw [changeWeight, if_pos (by simpa [x] using hxJ)]
        rw [← AdaptiveProcess.average_const_mul]
        apply AdaptiveProcess.average_congr
        intro final hrun
        have hcost : final.core.costSeen x =
            RandomGreedy.localCost G H host part default state.core x := by
          rw [stateRun_costSeen_eq_of_not_mem I₂ G H host part threshold
            momentExponent defaultTarget default hrun hcardz.le]
          · simp [step, stepAt, RandomGreedy.step, x]
          · simp [step, stepAt, x]
        rw [hremaining]
        rw [costProduct_erase_of_mem (changeSet I₁ I₂) state.remaining hxJ hx final]
        rw [hcost]
        ring
      · rw [changeWeight, if_neg (by simpa [x] using hxJ)]
        simp only [one_mul]
        apply AdaptiveProcess.average_congr
        intro final hrun
        rw [hremaining]
        rw [costProduct_erase_of_not_mem (changeSet I₁ I₂) state.remaining hxJ final]

theorem neutralAverage_le_costProduct {I₁ I₂ : Finset α} (hI : I₁ ⊆ I₂)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ) (momentExponent : ℕ)
    (defaultTarget : α) (default : β) (payoff : State α β → ℝ)
    (hpayoff : ∀ state, 0 ≤ payoff state) :
    neutralAverage I₁ G H host part threshold momentExponent defaultTarget
        default payoff ≤
      neutralAverage I₂ G H host part threshold momentExponent defaultTarget
        default (fun final => payoff final *
          costProduct (changeSet I₁ I₂) Finset.univ final) := by
  refine (neutralAverage_le_weighted hI G H host hhost part threshold
    momentExponent defaultTarget default payoff hpayoff).trans_eq ?_
  have hcard : Fintype.card α =
      (initialState : State α β).remaining.card := by simp [initialState]
  simpa [neutralAverage, initialState] using
    weightedAverage_eq_costProduct I₁ I₂ G H host part threshold
      momentExponent defaultTarget default (initialState : State α β) hcard payoff

end AdaptiveGreedy
end

/-! ### Upstream module `ErdosProblems/Erdos163/AdaptivePropagation.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Defect-moment propagation for the adaptive schedule

The analytic product estimate is independent of the exposure order.  This
file supplies the adaptive analogues of the recorded-cost invariants and
lifts the same branching estimate through `AdaptiveProcess.average`.
-/

open _root_.Finset

namespace AdaptiveGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β]
  [DecidableEq ι] [LinearOrder ι]

structure CostBoundState (C : ℝ) (state : State α β) : Prop where
  cost_nonneg : ∀ x, RandomGreedy.assigned state.core x →
    0 ≤ state.core.costSeen x
  cost_le : ∀ x, RandomGreedy.assigned state.core x →
    state.core.costSeen x ≤ C * max 1 (state.core.defectSeen x)

omit [DecidableEq α] [DecidableEq β] [Fintype β] [LinearOrder α] in
theorem costBoundState_initial (C : ℝ) :
    CostBoundState C (initialState : State α β) := by
  constructor <;> intro x hx
  · simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hx
  · simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hx

omit [DecidableEq β] [DecidableEq ι] [LinearOrder ι] in
theorem costBoundState_stepAt
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β) {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    (x : α) {state : State α β} (z : β)
    (hstate : CostBoundState (2 * γ) state) :
    CostBoundState (2 * γ)
      (stepAt G H host part threshold momentExponent default x state z) := by
  constructor
  · intro y hy
    by_cases hyx : y = x
    · subst y
      simpa [stepAt, RandomGreedy.step] using
        RandomGreedy.localCost_nonneg G H host part default state.core x
    · have hyold : RandomGreedy.assigned state.core y :=
        (RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hyx z).mp hy
      simpa [stepAt, RandomGreedy.step, hyx] using hstate.cost_nonneg y hyold
  · intro y hy
    by_cases hyx : y = x
    · subst y
      simpa [stepAt, RandomGreedy.step] using
        RandomGreedy.localCost_le_defect G H host part (threshold ∘ part)
          default state.core x hγ (hsize x)
    · have hyold : RandomGreedy.assigned state.core y :=
        (RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
          momentExponent default state.core hyx z).mp hy
      simpa [stepAt, RandomGreedy.step, hyx] using hstate.cost_le y hyold

theorem stateRun_costBound_final (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    {fuel : ℕ} {state final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      fuel state final)
    (hstate : CostBoundState (2 * γ) state) :
    CostBoundState (2 * γ) final := by
  induction hrun with
  | nil state => exact hstate
  | @cons fuel state final z hz hrest ih =>
      exact ih (costBoundState_stepAt G H host part threshold momentExponent
        default hγ hsize
        (next G H host part threshold defaultTarget default state) z hstate)

theorem fullRun_assigned (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final) :
    ∀ x, RandomGreedy.assigned final.core x := by
  have hfuel : Fintype.card α ≤
      (initialState : State α β).remaining.card := by simp [initialState]
  have hcard := stateRun_remaining_card G H host part threshold momentExponent
    defaultTarget default
      (maskedChoices I G H host part threshold defaultTarget default) hrun hfuel
  have hempty : final.remaining = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa [initialState] using hcard
  have hschedule := stateRun_schedule_final G H host part threshold momentExponent
    defaultTarget default
      (maskedChoices I G H host part threshold defaultTarget default) hrun
      (scheduleState_initial part) hfuel
  intro x
  exact (hschedule.assigned_iff x).2 (by simp [hempty])

theorem final_cost_bounds (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final) :
    ∀ x, 0 ≤ final.core.costSeen x ∧
      final.core.costSeen x ≤ (2 * γ) * max 1 (final.core.defectSeen x) := by
  have hb := stateRun_costBound_final I G H host part threshold momentExponent
    defaultTarget default hγ hsize hrun (costBoundState_initial (2 * γ))
  have ha := fullRun_assigned I G H host part threshold momentExponent
    defaultTarget default hrun
  intro x
  exact ⟨hb.cost_nonneg x (ha x), hb.cost_le x (ha x)⟩

theorem costProduct_univ_le (I J : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final) :
    costProduct J Finset.univ final ≤
      (2 * γ) ^ J.card * ∏ x ∈ J, max 1 (final.core.defectSeen x) := by
  have hb := final_cost_bounds I G H host part threshold momentExponent
    defaultTarget default hγ hsize hrun
  have hfilter : J.filter (· ∈ (Finset.univ : Finset α)) = J := by simp
  unfold costProduct
  rw [hfilter]
  calc
    (∏ x ∈ J, final.core.costSeen x) ≤
        ∏ x ∈ J, ((2 * γ) * max 1 (final.core.defectSeen x)) := by
      apply Finset.prod_le_prod
      · intro x hx
        exact (hb x).1
      · intro x hx
        exact (hb x).2
    _ = (2 * γ) ^ J.card *
        ∏ x ∈ J, max 1 (final.core.defectSeen x) := by
      rw [Finset.prod_mul_distrib]
      simp

theorem final_recorded (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final) :
    RecordedDefects momentExponent final :=
  stateRun_recordedDefects_final G H host part threshold momentExponent
    defaultTarget default
      (maskedChoices I G H host part threshold defaultTarget default) hrun
      (recordedDefects_initial momentExponent)

theorem final_observed_zero_or_one_le (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final) (x : α) :
    final.core.observed x = 0 ∨ 1 ≤ final.core.observed x := by
  have hr := final_recorded I G H host part threshold momentExponent
    defaultTarget default hrun
  have ha := fullRun_assigned I G H host part threshold momentExponent
    defaultTarget default hrun x
  rw [hr.recorded x ha]
  by_cases hz : final.core.defectSeen x = 0
  · simp [hz]
  · rw [if_neg hz]
    right
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      ((hr.defect_zero_or_one_le x ha).resolve_left hz) momentExponent

theorem final_observed_nonneg_run (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final) (x : α) :
    0 ≤ final.core.observed x := by
  exact final_observed_nonneg momentExponent
    (final_recorded I G H host part threshold momentExponent defaultTarget
      default hrun)
    (fullRun_assigned I G H host part threshold momentExponent defaultTarget
      default hrun x)

theorem final_defect_pow_le_observed (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final)
    {t : ℕ} (ht : 0 < t) (hts : t ≤ momentExponent) (x : α) :
    final.core.defectSeen x ^ t ≤ final.core.observed x := by
  have hr := final_recorded I G H host part threshold momentExponent
    defaultTarget default hrun
  have ha := fullRun_assigned I G H host part threshold momentExponent
    defaultTarget default hrun x
  rw [hr.recorded x ha]
  by_cases hz : final.core.defectSeen x = 0
  · simp [hz, Nat.ne_of_gt ht]
  · rw [if_neg hz]
    exact pow_le_pow_right₀
      ((hr.defect_zero_or_one_le x ha).resolve_left hz) hts

/-! ## One neutralization branch -/

theorem changeSet_union_forward (I : Finset α)
    (H : SimpleGraph α) [DecidableRel H.Adj] (x : α) :
    changeSet I (I ∪ RandomGreedy.forwardNeighbors H x) =
      RandomGreedy.forwardNeighbors H x \ I := by
  ext y
  simp only [changeSet, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hyI | hyF, hyNotI⟩
    · exact (hyNotI hyI).elim
    · exact ⟨hyF, hyNotI⟩
  · rintro ⟨hyF, hyNotI⟩
    exact ⟨Or.inr hyF, hyNotI⟩

theorem neutralAverage_observed_le_branch
    (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    (D : ℕ) (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (x : α)
    (hJ : (RandomGreedy.forwardNeighbors H x \ I).Nonempty) :
    neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => final.core.observed x) ≤
      RandomGreedy.branchCoefficient (2 * γ)
          (RandomGreedy.forwardNeighbors H x \ I).card *
        neutralAverage (I ∪ RandomGreedy.forwardNeighbors H x) G H host part
          threshold (2 * D) defaultTarget default
          (fun final => (final.core.observed x) ^ 2) +
        (∑ y ∈ RandomGreedy.forwardNeighbors H x \ I,
          neutralAverage (I ∪ RandomGreedy.forwardNeighbors H x) G H host part
            threshold (2 * D) defaultTarget default
            (fun final => final.core.observed y)) /
          (2 * ((RandomGreedy.forwardNeighbors H x \ I).card : ℝ) ^ 2) := by
  let J := RandomGreedy.forwardNeighbors H x \ I
  let I' := I ∪ RandomGreedy.forwardNeighbors H x
  let C : ℝ := 2 * γ
  let A : ℝ := RandomGreedy.branchCoefficient C J.card
  have hII' : I ⊆ I' := Finset.subset_union_left
  have hchange : changeSet I I' = J := changeSet_union_forward I H x
  have hnonnegI :
      neutralAverage I G H host part threshold (2 * D) defaultTarget default
          (fun final => final.core.observed x) =
        neutralAverage I G H host part threshold (2 * D) defaultTarget default
          (fun final => max 0 (final.core.observed x)) := by
    unfold neutralAverage
    apply AdaptiveProcess.average_congr
    intro final hrun
    have hobs := final_observed_nonneg_run I G H host part threshold (2 * D)
      defaultTarget default hrun x
    exact (max_eq_right hobs).symm
  rw [hnonnegI]
  calc
    neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => max 0 (final.core.observed x)) ≤
      neutralAverage I' G H host part threshold (2 * D) defaultTarget default
        (fun final => max 0 (final.core.observed x) *
          costProduct J Finset.univ final) := by
      simpa [hchange] using
        neutralAverage_le_costProduct hII' G H host hhost part threshold
          (2 * D) defaultTarget default
          (fun final => max 0 (final.core.observed x))
          (fun final => le_max_left _ _)
    _ ≤ neutralAverage I' G H host part threshold (2 * D) defaultTarget default
        (fun final =>
          A * (final.core.observed x) ^ 2 +
            (∑ y ∈ J, final.core.observed y) / (2 * (J.card : ℝ) ^ 2)) := by
      unfold neutralAverage
      apply AdaptiveProcess.average_mono
      intro final hrun
      have hobs0 := final_observed_nonneg_run I' G H host part threshold (2 * D)
        defaultTarget default hrun x
      have hcost := costProduct_univ_le I' J G H host part threshold (2 * D)
        defaultTarget default hγ hsize hrun
      have hmul :
          max 0 (final.core.observed x) * costProduct J Finset.univ final ≤
            C ^ J.card * final.core.observed x *
              ∏ y ∈ J, max 1 (final.core.defectSeen y) := by
        rw [max_eq_right hobs0]
        calc
          final.core.observed x * costProduct J Finset.univ final ≤
              final.core.observed x *
                ((2 * γ) ^ J.card *
                  ∏ y ∈ J, max 1 (final.core.defectSeen y)) :=
            mul_le_mul_of_nonneg_left hcost hobs0
          _ = C ^ J.card * final.core.observed x *
                ∏ y ∈ J, max 1 (final.core.defectSeen y) := by
            simp only [C]
            ring
      have hJcard : J.card ≤ D :=
        (Finset.card_le_card Finset.sdiff_subset).trans (hforward x)
      have htwoJ : 2 * J.card ≤ 2 * D := Nat.mul_le_mul_left 2 hJcard
      have hJpos : 0 < 2 * J.card := Nat.mul_pos (by norm_num) hJ.card_pos
      have hroot := RandomGreedy.root_mul_product_le_root_sq_add_children hJ
        (fun y => final.core.defectSeen y) (fun y => final.core.observed y) C
        (final.core.observed x)
        (final_observed_zero_or_one_le I' G H host part threshold (2 * D)
          defaultTarget default hrun x)
        (fun y hy => final_observed_nonneg_run I' G H host part threshold (2 * D)
          defaultTarget default hrun y)
        (fun y hy => final_defect_pow_le_observed I' G H host part threshold
          (2 * D) defaultTarget default hrun hJpos htwoJ y)
      exact hmul.trans (by simpa [A, C, RandomGreedy.branchCoefficient] using hroot)
    _ = A * neutralAverage I' G H host part threshold (2 * D) defaultTarget
          default (fun final => (final.core.observed x) ^ 2) +
        (∑ y ∈ J, neutralAverage I' G H host part threshold (2 * D)
          defaultTarget default (fun final => final.core.observed y)) /
          (2 * (J.card : ℝ) ^ 2) := by
      unfold neutralAverage
      rw [AdaptiveProcess.average_add]
      rw [AdaptiveProcess.average_const_mul]
      rw [AdaptiveProcess.average_div]
      rw [AdaptiveProcess.average_sum]
    _ = _ := rfl

/-! ## Propagation on the forward-neighbor DAG -/

theorem neutralAverage_observed_le_of_terminal
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    (D : ℕ) (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (μ A : ℝ) (hμ : 0 ≤ μ) (hA : 1 / 2 ≤ A)
    (hcoefficient : ∀ q : ℕ, q ≤ D →
      RandomGreedy.branchCoefficient (2 * γ) q ≤ A)
    (hterminal : ∀ (I : Finset α) (x : α),
      RandomGreedy.forwardNeighbors H x ⊆ I →
      neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => (final.core.observed x) ^ 2) ≤ μ) :
    ∀ (I : Finset α) (x : α),
      neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => final.core.observed x) ≤ 2 * A * μ := by
  let B : ℝ := 2 * A * μ
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let P : ℕ → Prop := fun k =>
    ∀ x : α, RandomGreedy.higherCount x = k → ∀ I : Finset α,
      neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => final.core.observed x) ≤ B
  have hP : ∀ k, P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hxrank I
      let J := RandomGreedy.forwardNeighbors H x \ I
      by_cases hJ : J.Nonempty
      · let I' := I ∪ RandomGreedy.forwardNeighbors H x
        have hstep := neutralAverage_observed_le_branch I G H host hhost part
          threshold defaultTarget default hγ hsize D hforward x hJ
        have hroot : neutralAverage I' G H host part threshold (2 * D)
            defaultTarget default (fun final => (final.core.observed x) ^ 2) ≤ μ := by
          apply hterminal
          exact Finset.subset_union_right
        have hroot0 : 0 ≤ neutralAverage I' G H host part threshold (2 * D)
            defaultTarget default (fun final => (final.core.observed x) ^ 2) := by
          unfold neutralAverage
          apply AdaptiveProcess.average_nonneg
          intro final hrun
          exact sq_nonneg _
        have hJcard : J.card ≤ D :=
          (Finset.card_le_card Finset.sdiff_subset).trans (hforward x)
        have hcoeff := hcoefficient J.card hJcard
        have hcoeff0 : 0 ≤ RandomGreedy.branchCoefficient (2 * γ) J.card := by
          unfold RandomGreedy.branchCoefficient
          positivity
        have hrootTerm :
            RandomGreedy.branchCoefficient (2 * γ) J.card *
                neutralAverage I' G H host part threshold (2 * D) defaultTarget
                  default (fun final => (final.core.observed x) ^ 2) ≤ A * μ :=
          mul_le_mul hcoeff hroot hroot0 hA0
        have hchildren :
            ∑ y ∈ J, neutralAverage I' G H host part threshold (2 * D)
                defaultTarget default (fun final => final.core.observed y) ≤
              (J.card : ℝ) * B := by
          calc
            _ ≤ ∑ _y ∈ J, B := by
              apply Finset.sum_le_sum
              intro y hy
              have hyForward : y ∈ RandomGreedy.forwardNeighbors H x :=
                (Finset.mem_sdiff.mp hy).1
              have hxy : x < y := (Finset.mem_filter.mp hyForward).2.2
              have hyrank : RandomGreedy.higherCount y < k := by
                rw [← hxrank]
                exact RandomGreedy.higherCount_lt_of_lt hxy
              exact ih (RandomGreedy.higherCount y) hyrank y rfl I'
            _ = (J.card : ℝ) * B := by simp
        have hdenom : 0 < (2 * (J.card : ℝ) ^ 2) := by
          have : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
          positivity
        have hquotient :
            (∑ y ∈ J, neutralAverage I' G H host part threshold (2 * D)
              defaultTarget default (fun final => final.core.observed y)) /
                (2 * (J.card : ℝ) ^ 2) ≤ B / 2 := by
          calc
            _ ≤ ((J.card : ℝ) * B) / (2 * (J.card : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hchildren hdenom.le
            _ = B / (2 * (J.card : ℝ)) := by
              have hcardne : (J.card : ℝ) ≠ 0 := by
                exact_mod_cast hJ.card_ne_zero
              field_simp
            _ ≤ B / 2 := by
              apply div_le_div_of_nonneg_left hB0 (by norm_num)
              have hqone : (1 : ℝ) ≤ J.card := by exact_mod_cast hJ.card_pos
              nlinarith
        calc
          neutralAverage I G H host part threshold (2 * D) defaultTarget default
              (fun final => final.core.observed x) ≤
              RandomGreedy.branchCoefficient (2 * γ) J.card *
                neutralAverage I' G H host part threshold (2 * D) defaultTarget
                  default (fun final => (final.core.observed x) ^ 2) +
                (∑ y ∈ J, neutralAverage I' G H host part threshold (2 * D)
                  defaultTarget default (fun final => final.core.observed y)) /
                    (2 * (J.card : ℝ) ^ 2) := by simpa [J, I'] using hstep
          _ ≤ A * μ + B / 2 := add_le_add hrootTerm hquotient
          _ = B := by simp [B]; ring
      · have hsubset : RandomGreedy.forwardNeighbors H x ⊆ I :=
          Finset.sdiff_eq_empty_iff_subset.mp
            (Finset.not_nonempty_iff_eq_empty.mp hJ)
        have hlinear : neutralAverage I G H host part threshold (2 * D)
            defaultTarget default (fun final => final.core.observed x) ≤
          neutralAverage I G H host part threshold (2 * D) defaultTarget default
            (fun final => (final.core.observed x) ^ 2) := by
          unfold neutralAverage
          apply AdaptiveProcess.average_mono
          intro final hrun
          rcases final_observed_zero_or_one_le I G H host part threshold (2 * D)
            defaultTarget default hrun x with hzero | hone
          · simp [hzero]
          · nlinarith [sq_nonneg (final.core.observed x)]
        calc
          neutralAverage I G H host part threshold (2 * D) defaultTarget default
              (fun final => final.core.observed x) ≤
            neutralAverage I G H host part threshold (2 * D) defaultTarget default
              (fun final => (final.core.observed x) ^ 2) := hlinear
          _ ≤ μ := hterminal I x hsubset
          _ ≤ B := by dsimp [B]; nlinarith
  intro I x
  exact hP (RandomGreedy.higherCount x) x rfl I

theorem average_observed_le_of_terminal
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β) {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    (D : ℕ) (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (μ A : ℝ) (hμ : 0 ≤ μ) (hA : 1 / 2 ≤ A)
    (hcoefficient : ∀ q : ℕ, q ≤ D →
      RandomGreedy.branchCoefficient (2 * γ) q ≤ A)
    (hterminal : ∀ (I : Finset α) (x : α),
      RandomGreedy.forwardNeighbors H x ⊆ I →
      neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => (final.core.observed x) ^ 2) ≤ μ) (x : α) :
    average G H host part threshold (2 * D) defaultTarget default
        (fun final => final.core.observed x) ≤ 2 * A * μ := by
  have h := neutralAverage_observed_le_of_terminal G H host hhost part threshold
    defaultTarget default hγ hsize D hforward μ A hμ hA hcoefficient hterminal
      (∅ : Finset α) x
  have hempty : maskedChoices (∅ : Finset α) G H host part threshold
      defaultTarget default = choices G H host part threshold defaultTarget default := by
    funext state
    simp [maskedChoices]
  unfold neutralAverage at h
  unfold average
  rw [hempty] at h
  exact h

/-- Adaptive random-greedy theorem with the terminal square moments left as
the host-side input. -/
theorem hasCopy_of_terminal_moments
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β)
    (hhostNonempty : ∀ i, (host i).Nonempty)
    (hhostDisjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (hthreshold : ∀ i, 0 < threshold i)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    (D : ℕ) (hD : 0 < D)
    (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hterminal : ∀ (I : Finset α) (x : α),
      RandomGreedy.forwardNeighbors H x ⊆ I →
      neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => (final.core.observed x) ^ 2) ≤ μ)
    (htotal :
      ∑ x : α, (2 / (threshold (part x) : ℝ)) *
        (2 * RandomGreedy.branchCoefficient (2 * γ) D * μ) < 1) :
    HasCopy H G := by
  let A := RandomGreedy.branchCoefficient (2 * γ) D
  have hC : (1 : ℝ) ≤ 2 * γ := by linarith
  have hA : (1 / 2 : ℝ) ≤ A := by
    dsimp [A, RandomGreedy.branchCoefficient]
    nlinarith [sq_nonneg ((D : ℝ) * (2 * γ) ^ D)]
  have hcoeff : ∀ q : ℕ, q ≤ D →
      RandomGreedy.branchCoefficient (2 * γ) q ≤ A := by
    intro q hq
    exact RandomGreedy.branchCoefficient_mono hC hq
  apply hasCopy_of_weighted_average_observed_lt_one G H host part threshold
    (2 * D) defaultTarget default hhostNonempty hhostDisjoint hpart horder
    hthreshold hpartSize (Nat.mul_pos (by norm_num) hD)
  calc
    ∑ x : α, (2 / (threshold (part x) : ℝ)) *
        average G H host part threshold (2 * D) defaultTarget default
          (fun final => final.core.observed x) ≤
      ∑ x : α, (2 / (threshold (part x) : ℝ)) * (2 * A * μ) := by
        apply Finset.sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left
        · exact average_observed_le_of_terminal G H host hhostNonempty part
            threshold defaultTarget default hγ hsize D hforward μ A hμ hA hcoeff
              hterminal x
        · exact div_nonneg (by norm_num) (by positivity)
    _ < 1 := by simpa [A] using htotal

end AdaptiveGreedy
end

/-! ### Upstream module `ErdosProblems/Erdos163/AdaptiveTerminal.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Terminal moments for the adaptive schedule

An adaptive, history-dependent permutation of independent coordinates still
has the product distribution, provided the next coordinate is chosen before
its fresh value is sampled.  We prove that finite statement directly and use
it to identify Lee's neutralized terminal square moment with
`FiniteDefect.familyMoment`.
-/

open scoped BigOperators
namespace AdaptiveGreedy

variable {α : Type u} {β : Type v} {ι : Type w}
  [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype β] [DecidableEq β]
  [DecidableEq ι] [LinearOrder ι]

omit [DecidableEq β] [DecidableEq ι] [LinearOrder ι] in
theorem value_step_eq_update
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β) (x : α)
    (state : State α β) (z : β) :
    RandomGreedy.value default
        (stepAt G H host part threshold momentExponent default x state z).core =
      Function.update (RandomGreedy.value default state.core) x z := by
  funext y
  by_cases hyx : y = x
  · subst y
    simp [stepAt]
  · have h := RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
      momentExponent default state.core hyx z
    simpa [stepAt, Function.update, hyx] using h

def relevantOrder (S remaining : Finset α) : List α :=
  RandomGreedy.order.filter fun x => x ∈ S ∧ x ∈ remaining

theorem relevantOrder_nodup (S remaining : Finset α) :
    (relevantOrder S remaining).Nodup :=
  RandomGreedy.order_nodup.filter _

/-- Projection of a state-dependent exposure process onto coordinates whose
transitions have been neutralized. -/
theorem adaptiveAverage_eq_coordinateAverage
    (I S : Finset α) (hSI : S ⊆ I)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    {fuel : ℕ} (state : State α β) (hfuel : fuel = state.remaining.card)
    (payoff : (α → β) → ℝ)
    (hpayoff : ∀ f g, (∀ y ∈ S, f y = g y) → payoff f = payoff g) :
    AdaptiveProcess.average
        (maskedChoices I G H host part threshold defaultTarget default)
        (step G H host part threshold momentExponent defaultTarget default)
        fuel state (fun final => payoff (RandomGreedy.value default final.core)) =
      Process.coordinateAverage (fun y => host (part y))
        (relevantOrder S state.remaining)
        (RandomGreedy.value default state.core) payoff := by
  induction fuel generalizing state with
  | zero =>
      have hempty : state.remaining = ∅ := Finset.card_eq_zero.mp hfuel.symm
      simp [relevantOrder, hempty]
  | succ fuel ih =>
      have hcardpos : 0 < state.remaining.card := by omega
      have hne : state.remaining.Nonempty := Finset.card_pos.mp hcardpos
      let x := next G H host part threshold defaultTarget default state
      have hx : x ∈ state.remaining :=
        next_mem G H host part threshold defaultTarget default state hne
      let state' : β → State α β := fun z =>
        step G H host part threshold momentExponent defaultTarget default state z
      have hcard : ∀ z, fuel = (state' z).remaining.card := by
        intro z
        simp only [state', step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      rw [AdaptiveProcess.average_succ]
      by_cases hxS : x ∈ S
      · have hxI : x ∈ I := hSI hxS
        have hchoices :
            maskedChoices I G H host part threshold defaultTarget default state =
              host (part x) := by simp [maskedChoices, x, hxI]
        have hxnot : x ∉ relevantOrder S (state.remaining.erase x) := by
          simp [relevantOrder]
        have hmem : ∀ y : α,
            y ∈ relevantOrder S state.remaining ↔
              y ∈ x :: relevantOrder S (state.remaining.erase x) := by
          intro y
          by_cases hyx : y = x
          · subst y
            have hxorder : x ∈ (RandomGreedy.order : List α) :=
              RandomGreedy.order_mem x
            simp [relevantOrder, hxorder, hxS, hx]
          · simp [relevantOrder, hyx]
        have hperm :
            Process.coordinateAverage (fun y => host (part y))
                (relevantOrder S state.remaining)
                (RandomGreedy.value default state.core) payoff =
              Process.coordinateAverage (fun y => host (part y))
                (x :: relevantOrder S (state.remaining.erase x))
                (RandomGreedy.value default state.core) payoff := by
          apply Process.coordinateAverage_eq_of_nodup_same_mem
          · exact relevantOrder_nodup S state.remaining
          · exact List.nodup_cons.mpr
              ⟨hxnot, relevantOrder_nodup S (state.remaining.erase x)⟩
          · exact hmem
        rw [hperm, Process.coordinateAverage_cons, hchoices]
        apply Finset.expect_congr rfl
        intro z hz
        rw [ih (state' z) (hcard z)]
        have hremaining : (state' z).remaining = state.remaining.erase x := rfl
        rw [hremaining]
        have hvalue : RandomGreedy.value default (state' z).core =
            Function.update (RandomGreedy.value default state.core) x z := by
          exact value_step_eq_update G H host part threshold momentExponent
            default x state z
        rw [hvalue]
      · have horder : relevantOrder S state.remaining =
            relevantOrder S (state.remaining.erase x) := by
          unfold relevantOrder
          apply List.filter_congr
          intro y hy
          by_cases hyS : y ∈ S
          · have hyx : y ≠ x := fun h => hxS (h ▸ hyS)
            simp [hyS, hyx]
          · simp [hyS]
        rw [horder]
        have hneChoices := maskedChoices_nonempty I G H host hhost part threshold
          defaultTarget default state
        calc
          (𝔼 z ∈ maskedChoices I G H host part threshold defaultTarget default state,
              AdaptiveProcess.average
                (maskedChoices I G H host part threshold defaultTarget default)
                (step G H host part threshold momentExponent defaultTarget default)
                fuel (state' z)
                (fun final => payoff (RandomGreedy.value default final.core))) =
              𝔼 z ∈ maskedChoices I G H host part threshold defaultTarget default state,
                Process.coordinateAverage (fun y => host (part y))
                  (relevantOrder S (state.remaining.erase x))
                  (RandomGreedy.value default (state' z).core) payoff := by
            apply Finset.expect_congr rfl
            intro z hz
            simpa [show (state' z).remaining = state.remaining.erase x from rfl] using
              ih (state' z) (hcard z)
          _ = 𝔼 _z ∈ maskedChoices I G H host part threshold defaultTarget default state,
                Process.coordinateAverage (fun y => host (part y))
                  (relevantOrder S (state.remaining.erase x))
                  (RandomGreedy.value default state.core) payoff := by
            apply Finset.expect_congr rfl
            intro z hz
            apply Process.fixedAverage_congr_on (fun y => host (part y)) S
            · intro y hyS hyorder
              have hyx : y ≠ x := fun h => hxS (h ▸ hyS)
              have hv := congrFun
                (value_step_eq_update G H host part threshold momentExponent
                  default x state z) y
              simpa [state', step, x, Function.update, hyx] using hv
            · exact hpayoff
          _ = Process.coordinateAverage (fun y => host (part y))
                (relevantOrder S (state.remaining.erase x))
                (RandomGreedy.value default state.core) payoff :=
            Finset.expect_const hneChoices _

/-! ## The recorded observation is a terminal function of higher values -/

structure ObservationState
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β) (state : State α β) : Prop where
  formula : ∀ x, RandomGreedy.assigned state.core x →
    state.core.observed x =
      FiniteDefect.defectPower G (threshold (part x))
        (fun y : RandomGreedy.forwardNeighbors H x =>
          RandomGreedy.value default state.core y)
        (host (part x)) momentExponent

omit [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder ι] in
theorem observationState_initial
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (default : β) :
    ObservationState G H host part threshold momentExponent default
      (initialState : State α β) := by
  constructor
  intro x hx
  simp [RandomGreedy.assigned, initialState, RandomGreedy.initialState] at hx

omit [DecidableEq β] [DecidableEq ι] in
theorem observationState_step
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    {state : State α β} (hne : state.remaining.Nonempty) (z : β)
    (hschedule : ScheduleState part state)
    (hstate : ObservationState G H host part threshold momentExponent default state) :
    ObservationState G H host part threshold momentExponent default
      (step G H host part threshold momentExponent defaultTarget default state z) := by
  let x := next G H host part threshold defaultTarget default state
  have hx : x ∈ state.remaining :=
    next_mem G H host part threshold defaultTarget default state hne
  constructor
  intro a ha
  by_cases hax : a = x
  · subst a
    change
      (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
        default x state.core z).observed x =
      FiniteDefect.defectPower G (threshold (part x))
        (fun y : RandomGreedy.forwardNeighbors H x =>
          RandomGreedy.value default
            (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
              default x state.core z) y)
        (host (part x)) momentExponent
    rw [show
      (RandomGreedy.step G H host part (threshold ∘ part) momentExponent
        default x state.core z).observed x =
        FiniteDefect.defectPower G (threshold (part x))
          (fun y : RandomGreedy.forwardNeighbors H x =>
            RandomGreedy.value default state.core y)
          (host (part x)) momentExponent by simp [RandomGreedy.step]]
    congr 1
    funext y
    have hyprop : H.Adj x (y : α) ∧ x < (y : α) := by
      simpa [RandomGreedy.forwardNeighbors] using y.property
    exact (RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
      momentExponent default state.core (H.ne_of_adj hyprop.1).symm z).symm
  · have haold : RandomGreedy.assigned state.core a :=
      (RandomGreedy.assigned_step_of_ne G H host part (threshold ∘ part)
        momentExponent default state.core hax z).mp ha
    rw [show (step G H host part threshold momentExponent defaultTarget default
        state z).core.observed a = state.core.observed a by
          simp [step, stepAt, RandomGreedy.step, x, hax]]
    rw [hstate.formula a haold]
    congr 1
    funext y
    symm
    apply RandomGreedy.value_step_of_ne G H host part (threshold ∘ part)
      momentExponent default state.core
    intro hyx
    have hyprop : H.Adj a (y : α) ∧ a < (y : α) := by
      simpa [RandomGreedy.forwardNeighbors] using y.property
    have haxAdj : H.Adj a x := by simpa [hyx] using hyprop.1
    have hpartlt : part a < part x := (horder haxAdj).1 (by
      simpa [hyx] using hyprop.2)
    have hpartle : part x ≤ part a := hschedule.parts_ordered hx haold
    exact (not_lt_of_ge hpartle) hpartlt

theorem stateRun_observation_final (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    {fuel : ℕ} {state final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      fuel state final)
    (hschedule : ScheduleState part state)
    (hstate : ObservationState G H host part threshold momentExponent default state)
    (hfuel : fuel ≤ state.remaining.card) :
    ObservationState G H host part threshold momentExponent default final := by
  induction hrun with
  | nil state => exact hstate
  | @cons fuel state final z hz hrest ih =>
      have hcardpos : 0 < state.remaining.card := by omega
      have hne : state.remaining.Nonempty := Finset.card_pos.mp hcardpos
      have hx := next_mem G H host part threshold defaultTarget default state hne
      have hfuel' : fuel ≤
          (step G H host part threshold momentExponent defaultTarget default
            state z).remaining.card := by
        simp only [step, stepAt]
        rw [Finset.card_erase_of_mem hx]
        omega
      exact ih
        (scheduleState_step G H host part threshold momentExponent defaultTarget
          default hne z hschedule)
        (observationState_step G H host part threshold momentExponent defaultTarget
          default horder hne z hschedule hstate) hfuel'

theorem final_observed_formula (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (momentExponent : ℕ) (defaultTarget : α) (default : β)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    {final : State α β}
    (hrun : AdaptiveProcess.StateRun
      (maskedChoices I G H host part threshold defaultTarget default)
      (step G H host part threshold momentExponent defaultTarget default)
      (Fintype.card α) initialState final) (x : α) :
    final.core.observed x =
      FiniteDefect.defectPower G (threshold (part x))
        (fun y : RandomGreedy.forwardNeighbors H x =>
          RandomGreedy.value default final.core y)
        (host (part x)) momentExponent := by
  have hfuel : Fintype.card α ≤
      (initialState : State α β).remaining.card := by simp [initialState]
  have hobs := stateRun_observation_final I G H host part threshold momentExponent
    defaultTarget default horder hrun (scheduleState_initial part)
      (observationState_initial G H host part threshold momentExponent default) hfuel
  exact hobs.formula x
    (fullRun_assigned I G H host part threshold momentExponent defaultTarget
      default hrun x)

theorem terminalNeutralAverage_eq_familyMoment (I : Finset α)
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (hhost : ∀ i, (host i).Nonempty)
    (part : α → ι) (threshold : ι → ℕ)
    (D : ℕ) (defaultTarget : α) (default : β)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (x : α) (hneutral : RandomGreedy.forwardNeighbors H x ⊆ I) :
    neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => (final.core.observed x) ^ 2) =
      FiniteDefect.familyMoment G (threshold (part x)) (4 * D)
        (fun y : RandomGreedy.forwardNeighbors H x => host (part y))
        (host (part x)) := by
  let S := RandomGreedy.forwardNeighbors H x
  let A : α → Finset β := fun y => host (part y)
  let payoff : (α → β) → ℝ := fun f =>
    FiniteDefect.defectPower G (threshold (part x))
      (fun y : S => f y) (host (part x)) (4 * D)
  have hpayoff : ∀ f g : α → β,
      (∀ y ∈ S, f y = g y) → payoff f = payoff g := by
    intro f g hfg
    unfold payoff
    congr 1
    funext y
    exact hfg y y.property
  calc
    neutralAverage I G H host part threshold (2 * D) defaultTarget default
        (fun final => (final.core.observed x) ^ 2) =
      AdaptiveProcess.average
        (maskedChoices I G H host part threshold defaultTarget default)
        (step G H host part threshold (2 * D) defaultTarget default)
        (Fintype.card α) initialState
        (fun final => payoff (RandomGreedy.value default final.core)) := by
          unfold neutralAverage
          apply AdaptiveProcess.average_congr
          intro final hrun
          rw [final_observed_formula I G H host part threshold (2 * D)
            defaultTarget default horder hrun x]
          exact RandomGreedy.defectPower_sq G (threshold (part x)) D _ _
    _ = Process.coordinateAverage A
        (relevantOrder S (initialState : State α β).remaining)
        (RandomGreedy.value default (initialState : State α β).core) payoff := by
          exact adaptiveAverage_eq_coordinateAverage I S hneutral G H host hhost
            part threshold (2 * D) defaultTarget default (initialState : State α β)
            (by simp [initialState]) payoff hpayoff
    _ = Process.coordinateAverage A (RandomGreedy.order.filter (· ∈ S))
        (fun _ => default) payoff := by
          simp only [relevantOrder, initialState, Finset.mem_univ, and_true]
          apply Process.fixedAverage_congr_on A S
          · intro y hyS hyorder
            simp [RandomGreedy.value, RandomGreedy.initialState]
          · exact hpayoff
    _ = 𝔼 g ∈ FiniteDefect.familyTuples (fun y : S => A y),
          payoff (fun a => if ha : a ∈ S then g ⟨a, ha⟩ else default) := by
            apply Process.coordinateAverage_eq_familyAverage_on
            · exact RandomGreedy.order_nodup.filter _
            · intro a
              simp [RandomGreedy.order_mem]
    _ = FiniteDefect.familyMoment G (threshold (part x)) (4 * D)
        (fun y : S => host (part y)) (host (part x)) := by
          unfold FiniteDefect.familyMoment payoff A
          apply Finset.expect_congr rfl
          intro g hg
          congr 1
          funext y
          simp [y.property]

omit [DecidableEq β] in
/-- Complete adaptive embedding theorem from literal host-part defect
moments. -/
theorem hasCopy_of_family_moments
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (H : SimpleGraph α) [DecidableRel H.Adj]
    (host : ι → Finset β) (part : α → ι) (threshold : ι → ℕ)
    (defaultTarget : α) (default : β)
    (hhostNonempty : ∀ i, (host i).Nonempty)
    (hhostDisjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (host i) (host j))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (hthreshold : ∀ i, 0 < threshold i)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    {γ : ℝ} (hγ : 1 ≤ γ)
    (hsize : ∀ x, ((host (part x)).card : ℝ) ≤ γ * threshold (part x))
    (D : ℕ) (hD : 0 < D)
    (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hmoment : ∀ x,
      FiniteDefect.familyMoment G (threshold (part x)) (4 * D)
        (fun y : RandomGreedy.forwardNeighbors H x => host (part y))
        (host (part x)) ≤ μ)
    (htotal :
      ∑ x : α, (2 / (threshold (part x) : ℝ)) *
        (2 * RandomGreedy.branchCoefficient (2 * γ) D * μ) < 1) :
    HasCopy H G := by
  classical
  apply hasCopy_of_terminal_moments G H host part threshold defaultTarget default
    hhostNonempty hhostDisjoint hpart horder hthreshold hpartSize hγ hsize D
    hD hforward μ hμ
  · intro I x hneutral
    rw [terminalNeutralAverage_eq_familyMoment I G H host hhostNonempty part
      threshold D defaultTarget default horder x hneutral]
    exact hmoment x
  · exact htotal

end AdaptiveGreedy
end

/-! ### Upstream module `ErdosProblems/Erdos163/ConcentratedEmbedding.lean` -/

/-!
# Target embedding from concentrated raw defect sums

This is the P1/P2 host-partition reduction in Lee's proof.  P1 retains
bucket sizes and common neighbourhoods.  P2 bounds the unnormalised defect
sum, so the product of label probabilities cancels against the product of
the selected bucket sizes.
-/

namespace ConcentratedEmbedding

attribute [local instance] Classical.propDecidable

noncomputable section

variable {X : Type u} {P : Type v}
  [Fintype X] [DecidableEq X] [LinearOrder X]
  [Fintype P] [DecidableEq P] [LinearOrder P]

theorem hasCopy_of_concentrated_parameters
    {N r τ D : ℕ} {γ μ : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (part : X → P) (color : P → Fin r) (threshold : P → ℕ)
    (A : Fin r → Finset (Fin N)) (q : P → ℝ)
    (bound : X → Fin N → ℝ) (tail meanBound : X → ℝ)
    (sizeTail : P → ℝ)
    (defaultTarget : X) (defaultHost : Fin N)
    (hD : 0 < D) (hτ : 0 < τ)
    (hAcard : ∀ j, τ ≤ (A j).card)
    (hcommonPos : ∀ x (g : RandomGreedy.forwardNeighbors H x → Fin N),
      g ∈ FiniteDefect.familyTuples
          (fun y : RandomGreedy.forwardNeighbors H x => A (color (part y))) →
        0 < (FiniteDefect.commonNeighbors G g (A (color (part x)))).card)
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (hthreshold : ∀ p, 0 < threshold p)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (hqpos : ∀ p, 0 < q p) (hqsum : ∑ p, q p ≤ 1)
    (hthresholdSample : ∀ p,
      (threshold p : ℝ) ≤ q p * τ / 2)
    (hbound : ∀ x i, 0 ≤ bound x i)
    (hincident : ∀ x i,
      PartitionConcentration.incident
        (FiniteDefect.familyTuples
          (fun y : RandomGreedy.forwardNeighbors H x => A (color (part y))))
        (fun g => FiniteDefect.defectPower G τ g (A (color (part x))) (4 * D)) i ≤
      bound x i)
    (htail : ∀ x, 0 ≤ tail x)
    (hmean : ∀ x,
      Erdos136.McDiarmid.weightedMean
        (fun _ : Fin N => HostPartition.labelWeight q)
        (PartitionConcentration.rawStatistic
          (FiniteDefect.familyTuples
            (fun y : RandomGreedy.forwardNeighbors H x => A (color (part y))))
          (fun y => part y)
          (fun g => FiniteDefect.defectPower G τ g
            (A (color (part x))) (4 * D))) ≤ meanBound x)
    (hμ : 0 ≤ μ)
    (hnormalized : ∀ x,
      meanBound x + tail x ≤ μ *
        ∏ y : RandomGreedy.forwardNeighbors H x,
          (q (part y) * ((A (color (part y))).card : ℝ) / 2))
    (hγ : 1 ≤ γ)
    (hsizeTail : ∀ p, 0 ≤ sizeTail p)
    (hsize : ∀ p,
      q p * ((A (color p)).card : ℝ) + sizeTail p ≤
        γ * threshold p)
    (htotal :
      ∑ x : X, (2 / (threshold (part x) : ℝ)) *
        (2 * RandomGreedy.branchCoefficient (2 * γ) D * μ) < 1)
    (hfail :
      let coord : X → Type u := fun x : X =>
        ↑(RandomGreedy.forwardNeighbors H x)
      let base := fun x : X =>
        fun y : RandomGreedy.forwardNeighbors H x => A (color (part y))
      let active : HostPartition.SamplingTest (P := P) X coord base →
          Fin N → Prop
        | Sum.inl p => fun v => v ∈ A (color p)
        | Sum.inr z => fun v => v ∈
            FiniteDefect.commonNeighbors G z.2.1 (A (color (part z.1)))
      let which : HostPartition.SamplingTest (P := P) X coord base → P
        | Sum.inl p => p
        | Sum.inr z => part z.1
      (∑ k, Real.exp
        (-2 * (q (which k) * ((Finset.univ.filter (active k)).card : ℝ) / 2) ^ 2 /
          ((Finset.univ.filter (active k)).card : ℝ))) +
      (∑ p : P, Real.exp
        (-2 * (sizeTail p) ^ 2 / (N : ℝ))) +
      ∑ x : X, Real.exp
        (-2 * (tail x) ^ 2 / ∑ i : Fin N, (bound x i) ^ 2) < 1) :
    HasCopy H G := by
  let coord : X → Type u := fun x : X =>
    ↑(RandomGreedy.forwardNeighbors H x)
  let base := fun x : X =>
    fun y : RandomGreedy.forwardNeighbors H x => A (color (part y))
  let oldWeight : ∀ x, (coord x → Fin N) → ℝ := fun x g =>
    FiniteDefect.defectPower G τ g (A (color (part x))) (4 * D)
  obtain ⟨label, hlower, hcommon, hsizeUpper, hrawUpper⟩ :=
    PartitionConcentration.exists_labeling_good_with_raw_and_size
      (P := P) coord G A color part (fun x y => part y) base oldWeight
      q bound tail sizeTail (fun p => (hqpos p).le) hqsum
      (fun x g hg => FiniteDefect.defectPower_nonneg G τ g
        (A (color (part x))) (4 * D))
      hbound (by simpa [coord, base, oldWeight] using hincident) htail
      hsizeTail
      (by simpa [coord, base] using hfail)
  let host : P → Finset (Fin N) := HostPartition.bucket A color label
  have hhostNonempty : ∀ p, (host p).Nonempty := by
    intro p
    have hApos : (0 : ℝ) < (A (color p)).card := by
      exact_mod_cast hτ.trans_le (hAcard (color p))
    have hlhs : 0 < q p * ((A (color p)).card : ℝ) / 2 :=
      div_pos (mul_pos (hqpos p) hApos) (by norm_num)
    have hcardR : (0 : ℝ) < (host p).card := hlhs.trans (hlower p)
    exact Finset.card_pos.mp (by exact_mod_cast hcardR)
  have hhostDisjoint : ∀ ⦃p p'⦄, p ≠ p' → Disjoint (host p) (host p') := by
    intro p p' hpp'
    exact HostPartition.bucket_disjoint A color label hpp'
  have hhostSize : ∀ x, ((host (part x)).card : ℝ) ≤
      γ * threshold (part x) := by
    intro x
    exact (hsizeUpper (part x)).le.trans (hsize (part x))
  have hmoment : ∀ x,
      FiniteDefect.familyMoment G (threshold (part x)) (4 * D)
        (fun y : RandomGreedy.forwardNeighbors H x => host (part y))
        (host (part x)) ≤ μ := by
    intro x
    let I := RandomGreedy.forwardNeighbors H x
    let selected : I → Finset (Fin N) := fun y => host (part y)
    let S := FiniteDefect.familyTuples (base x)
    have hselected_eq : selected =
        PartitionConcentration.selectedCoordinates (base x)
          (fun y : I => part y) label := by
      funext y
      rfl
    have hnewOld : ∀ g ∈ FiniteDefect.familyTuples selected,
        FiniteDefect.defectPower G (threshold (part x)) g
            (host (part x)) (4 * D) ≤ oldWeight x g := by
      intro g hg
      have hgbase : g ∈ FiniteDefect.familyTuples (base x) := by
        rw [FiniteDefect.mem_familyTuples] at hg ⊢
        intro y
        exact HostPartition.bucket_subset A color label (part y) (hg y)
      exact HostPartition.defectPower_restrict_le_of_proportional G g
        (A (color (part x))) (host (part x)) (q (part x))
        (hqpos (part x)) (hcommonPos x g hgbase)
        (hthresholdSample (part x)) (hcommon x g hgbase)
    have hrawSelected : HostTools.rawFamilyMoment G (threshold (part x)) (4 * D)
          selected (host (part x)) ≤
        PartitionConcentration.rawStatistic S (fun y : I => part y)
          (oldWeight x) label := by
      unfold HostTools.rawFamilyMoment PartitionConcentration.rawStatistic
      have hsub : FiniteDefect.familyTuples selected ⊆ S := by
        intro g hg
        rw [FiniteDefect.mem_familyTuples] at hg ⊢
        intro y
        exact HostPartition.bucket_subset A color label (part y) (hg y)
      calc
        (∑ g ∈ FiniteDefect.familyTuples selected,
            FiniteDefect.defectPower G (threshold (part x)) g
              (host (part x)) (4 * D)) ≤
          ∑ g ∈ FiniteDefect.familyTuples selected, oldWeight x g := by
            exact Finset.sum_le_sum fun g hg => hnewOld g hg
        _ = ∑ g ∈ FiniteDefect.familyTuples selected,
            (if HostPartition.cylinder g (fun y : I => part y) label then
              oldWeight x g else 0) := by
          apply Finset.sum_congr rfl
          intro g hg
          rw [if_pos]
          intro y
          rw [FiniteDefect.mem_familyTuples] at hg
          have hy := hg y
          exact (Finset.mem_filter.mp hy).2
        _ ≤ ∑ g ∈ S,
            (if HostPartition.cylinder g (fun y : I => part y) label then
              oldWeight x g else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro g hg hnot
          split
          · exact FiniteDefect.defectPower_nonneg G τ g
              (A (color (part x))) (4 * D)
          · exact le_rfl
    have hactual : PartitionConcentration.rawStatistic S
        (fun y : I => part y) (oldWeight x) label < meanBound x + tail x := by
      exact (hrawUpper x).trans_le (add_le_add (hmean x) le_rfl)
    have hprod :
        (∏ y : I, q (part y) * ((A (color (part y))).card : ℝ) / 2) ≤
          ∏ y : I, ((host (part y)).card : ℝ) := by
      apply Finset.prod_le_prod
      · intro y hy
        exact div_nonneg (mul_nonneg (hqpos (part y)).le (by positivity))
          (by norm_num)
      · intro y hy
        exact (hlower (part y)).le
    have hrawLt : HostTools.rawFamilyMoment G (threshold (part x)) (4 * D)
          selected (host (part x)) <
        μ * ∏ y : I, ((host (part y)).card : ℝ) := by
      calc
        HostTools.rawFamilyMoment G (threshold (part x)) (4 * D)
            selected (host (part x)) ≤
          PartitionConcentration.rawStatistic S (fun y : I => part y)
            (oldWeight x) label := hrawSelected
        _ < meanBound x + tail x := hactual
        _ ≤ μ * (∏ y : I,
            q (part y) * ((A (color (part y))).card : ℝ) / 2) :=
          hnormalized x
        _ ≤ μ * ∏ y : I, ((host (part y)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hprod hμ
    have hcardEq : (FiniteDefect.familyTuples selected).card =
        ∏ y : I, (host (part y)).card := by
      simp [selected, FiniteDefect.card_familyTuples]
    have hcardPos : (0 : ℝ) < (FiniteDefect.familyTuples selected).card := by
      exact_mod_cast Finset.card_pos.mpr <| by
        rw [FiniteDefect.familyTuples]
        exact Fintype.piFinset_nonempty.mpr fun y => hhostNonempty (part y)
    have hcardEqR : ((FiniteDefect.familyTuples selected).card : ℝ) =
        ∏ y : I, ((host (part y)).card : ℝ) := by
      exact_mod_cast hcardEq
    rw [HostTools.rawFamilyMoment_eq_card_mul_moment] at hrawLt
    rw [← hcardEqR] at hrawLt
    have hmomentSelected : FiniteDefect.familyMoment G (threshold (part x)) (4 * D)
        selected (host (part x)) ≤ μ := by
      nlinarith
    simpa [selected] using hmomentSelected
  apply AdaptiveGreedy.hasCopy_of_family_moments G H host part threshold
    defaultTarget defaultHost hhostNonempty hhostDisjoint hpart horder hthreshold
    hpartSize hγ hhostSize D hD hforward μ hμ hmoment htotal

end
end ConcentratedEmbedding
/-! ### Upstream module `ErdosProblems/Erdos163/PreparedHost.lean` -/

/-!
# Quantitative consequences of an all-direction host moment

These lemmas connect the all-direction moment furnished by the two DRC
iterations with the total-weight, diagonal, and influence inputs of the
concentrated partition theorem.
-/

namespace PreparedHost

attribute [local instance] Classical.propDecidable

noncomputable section

theorem card_eraseCoord {ι : Type u} [Fintype ι] [DecidableEq ι] (b : ι) :
    Fintype.card (Pruning.eraseCoord b) = Fintype.card ι - 1 := by
  simp [Pruning.eraseCoord]

/-- A dimension-`D` constant-coordinate moment controls the raw sum in any
smaller finite dimension. -/
theorem raw_const_le_card_pow_mul
    {N D θ s : ℕ} {ε : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (U T : Finset (Fin N)) (hU : U.Nonempty)
    (hdim : Fintype.card ι ≤ D) (hε : 0 ≤ ε)
    (hmoment : FiniteDefect.moment G θ s (fun _ : Fin D => U) T ≤ ε) :
    HostTools.rawFamilyMoment G θ s (fun _ : ι => U) T ≤
      (N : ℝ) ^ Fintype.card ι * ε := by
  have hmomentι : FiniteDefect.familyMoment G θ s (fun _ : ι => U) T ≤ ε := by
    rw [HostPartition.familyMoment_const_eq_moment_card]
    exact (HostTools.moment_mono_dimension G hU T θ s hdim).trans hmoment
  have hcardNat : (FiniteDefect.familyTuples (fun _ : ι => U)).card ≤
      N ^ Fintype.card ι := by
    rw [FiniteDefect.card_familyTuples]
    simp only [Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_left (by simpa using Finset.card_le_univ U) _
  have hcardReal : ((FiniteDefect.familyTuples (fun _ : ι => U)).card : ℝ) ≤
      (N : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hcardNat
  rw [HostTools.rawFamilyMoment_eq_card_mul_moment]
  calc
    ((FiniteDefect.familyTuples (fun _ : ι => U)).card : ℝ) *
        FiniteDefect.familyMoment G θ s (fun _ : ι => U) T ≤
      ((FiniteDefect.familyTuples (fun _ : ι => U)).card : ℝ) * ε :=
        mul_le_mul_of_nonneg_left hmomentι (by positivity)
    _ ≤ (N : ℝ) ^ Fintype.card ι * ε :=
      mul_le_mul_of_nonneg_right hcardReal hε

/-- The one-coordinate-deleted raw sum has the expected `N^(k-1)` scale. -/
theorem raw_eraseCoord_le
    {N D θ s : ℕ} {ε : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (U T : Finset (Fin N)) (hU : U.Nonempty)
    (hdim : Fintype.card ι ≤ D) (hε : 0 ≤ ε)
    (hmoment : FiniteDefect.moment G θ s (fun _ : Fin D => U) T ≤ ε)
    (b : ι) :
    HostTools.rawFamilyMoment G θ s
        (fun _ : Pruning.eraseCoord b => U) T ≤
      (N : ℝ) ^ (Fintype.card ι - 1) * ε := by
  have heraseDim : Fintype.card (Pruning.eraseCoord b) ≤ D := by
    rw [card_eraseCoord]
    omega
  simpa [card_eraseCoord] using
    (raw_const_le_card_pow_mul G U T hU heraseDim hε hmoment)

/-- Restricting tuple coordinates and decreasing their weights can only
decrease the incident weight at every host vertex. -/
theorem incident_le_of_domination
    {N θ s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (base : ι → Finset (Fin N)) (U T : Finset (Fin N))
    (weight : (ι → Fin N) → ℝ)
    (hbase : ∀ i, base i ⊆ U)
    (hweight : ∀ g ∈ FiniteDefect.familyTuples base,
      0 ≤ weight g ∧ weight g ≤ FiniteDefect.defectPower G θ g T s)
    (v : Fin N) :
    PartitionConcentration.incident (FiniteDefect.familyTuples base) weight v ≤
      Pruning.incidentWeight (G := G) (ι := ι) θ s U T v := by
  unfold PartitionConcentration.incident Pruning.incidentWeight
  have hsub : (FiniteDefect.familyTuples base).filter
      (fun g => Pruning.tupleUses g v) ⊆
      (FiniteDefect.familyTuples (fun _ : ι => U)).filter
        (fun g => Pruning.tupleUses g v) := by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨?_, hg.2⟩
    rw [FiniteDefect.mem_familyTuples] at hg ⊢
    intro i
    exact hbase i (hg.1 i)
  calc
    (∑ g ∈ (FiniteDefect.familyTuples base).filter
        (fun g => Pruning.tupleUses g v), weight g) ≤
      ∑ g ∈ (FiniteDefect.familyTuples base).filter
        (fun g => Pruning.tupleUses g v),
        FiniteDefect.defectPower G θ g T s := by
      apply Finset.sum_le_sum
      intro g hg
      exact (hweight g (Finset.mem_filter.mp hg).1).2
    _ ≤ ∑ g ∈ (FiniteDefect.familyTuples (fun _ : ι => U)).filter
        (fun g => Pruning.tupleUses g v),
        FiniteDefect.defectPower G θ g T s := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro g hg hnot
      exact FiniteDefect.defectPower_nonneg G θ g T s

/-- All-direction moment bound, including the precise repeated-coordinate
error, for a restricted coordinate product and dominated defect weights. -/
theorem weightedMean_raw_le_of_all_direction
    {P : Type*} [Fintype P]
    {N D θ s : ℕ} {ε : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (q : P → ℝ) (prescribed : ι → P)
    (base : ι → Finset (Fin N)) (U T : Finset (Fin N))
    (weight : (ι → Fin N) → ℝ)
    (hU : U.Nonempty) (hdim : Fintype.card ι ≤ D)
    (hq : ∀ p, 0 ≤ q p) (hqsum : ∑ p, q p ≤ 1)
    (hε : 0 ≤ ε)
    (hbase : ∀ i, base i ⊆ U)
    (hweight : ∀ g ∈ FiniteDefect.familyTuples base,
      0 ≤ weight g ∧ weight g ≤ FiniteDefect.defectPower G θ g T s)
    (hmoment : FiniteDefect.moment G θ s (fun _ : Fin D => U) T ≤ ε) :
    Erdos136.McDiarmid.weightedMean
        (fun _ : Fin N => HostPartition.labelWeight q)
        (PartitionConcentration.rawStatistic
          (FiniteDefect.familyTuples base) prescribed weight) ≤
      (∏ i, q (prescribed i)) *
          ((N : ℝ) ^ Fintype.card ι * ε) +
        (Fintype.card ι : ℝ) ^ 2 *
          ((N : ℝ) ^ (Fintype.card ι - 1) * ε) := by
  let S := FiniteDefect.familyTuples base
  let S₀ := FiniteDefect.familyTuples (fun _ : ι => U)
  let weight₀ : (ι → Fin N) → ℝ := fun g =>
    FiniteDefect.defectPower G θ g T s
  have hsub : S ⊆ S₀ := by
    intro g hg
    rw [FiniteDefect.mem_familyTuples] at hg ⊢
    exact fun i => hbase i (hg i)
  have hraw : (∑ g ∈ S₀, weight₀ g) ≤
      (N : ℝ) ^ Fintype.card ι * ε := by
    exact raw_const_le_card_pow_mul G U T hU hdim hε hmoment
  have hdiag : ∀ a b : ι, a ≠ b →
      (∑ g ∈ S₀.filter (fun g => g a = g b), weight₀ g) ≤
        (N : ℝ) ^ (Fintype.card ι - 1) * ε := by
    intro a b hab
    exact (Pruning.diagonalRaw_le G hab θ s U T).trans
      (raw_eraseCoord_le G U T hU hdim hε hmoment b)
  exact PartitionConcentration.weightedMean_rawStatistic_le_of_domination
    q S S₀ prescribed weight weight₀
    ((N : ℝ) ^ Fintype.card ι * ε)
    ((N : ℝ) ^ (Fintype.card ι - 1) * ε)
    hq hqsum (fun g hg => (hweight g hg).1)
    (fun g hg => FiniteDefect.defectPower_nonneg G θ g T s)
    hsub (fun g hg => (hweight g hg).2) hraw (by positivity) hdiag

/-! ## Uniform common-neighbour lower bound from a high moment -/

theorem commonNeighbors_card_gt_of_familyMoment
    {N θ s M : ℕ} {ε : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset (Fin N)) (T : Finset (Fin N))
    (hM : 0 < M) (hMθ : M < θ) (_hε : 0 ≤ ε)
    (hmoment : FiniteDefect.familyMoment G θ s A T ≤ ε)
    (hsmall : ((FiniteDefect.familyTuples A).card : ℝ) * ε <
      ((θ : ℝ) / M) ^ s)
    (g : ι → Fin N) (hg : g ∈ FiniteDefect.familyTuples A) :
    M < (FiniteDefect.commonNeighbors G g T).card := by
  let m := (FiniteDefect.commonNeighbors G g T).card
  have hraw : HostTools.rawFamilyMoment G θ s A T ≤
      ((FiniteDefect.familyTuples A).card : ℝ) * ε := by
    rw [HostTools.rawFamilyMoment_eq_card_mul_moment]
    exact mul_le_mul_of_nonneg_left hmoment (by positivity)
  have hsingle : FiniteDefect.defectPower G θ g T s ≤
      HostTools.rawFamilyMoment G θ s A T := by
    unfold HostTools.rawFamilyMoment
    exact Finset.single_le_sum
      (fun z hz => FiniteDefect.defectPower_nonneg G θ z T s) hg
  by_contra hnot
  have hmM : m ≤ M := Nat.le_of_not_gt hnot
  have hmθ : m < θ := hmM.trans_lt hMθ
  have hθNat : 0 < θ := by omega
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθNat
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hdefLower : (θ : ℝ) / M ≤ FiniteDefect.defect G θ g T := by
    by_cases hm0 : m = 0
    · have hempty : FiniteDefect.commonNeighbors G g T = ∅ :=
        Finset.card_eq_zero.mp hm0
      rw [FiniteDefect.defect_eq_sentinel_of_empty G hθNat hempty]
      have hdivθ : (θ : ℝ) / M ≤ θ := by
        exact div_le_self hθR.le (by exact_mod_cast hM)
      exact hdivθ.trans (le_mul_of_one_le_right hθR.le (by norm_num))
    · have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      rw [FiniteDefect.defect_eq_div_of_pos_card_lt G
        (Nat.pos_of_ne_zero hm0) hmθ]
      exact div_le_div_of_nonneg_left hθR.le hmR
        (by exact_mod_cast hmM)
  have hdefPos : 0 < FiniteDefect.defect G θ g T :=
    (div_pos hθR hMR).trans_le hdefLower
  have hpower : ((θ : ℝ) / M) ^ s ≤
      FiniteDefect.defectPower G θ g T s := by
    unfold FiniteDefect.defectPower
    rw [if_neg hdefPos.ne']
    exact pow_le_pow_left₀ (by positivity) hdefLower s
  exact (not_lt_of_ge (hpower.trans (hsingle.trans hraw))) hsmall

/-- An all-direction dimension-`D` moment supplies the uniform common-
neighbour lower bound in every smaller restricted product. -/
theorem commonNeighbors_card_gt_of_all_direction
    {N D θ s M : ℕ} {ε : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (base : ι → Finset (Fin N)) (U T : Finset (Fin N))
    (hN : 1 ≤ N) (hU : U.Nonempty) (hdim : Fintype.card ι ≤ D)
    (hbase : ∀ i, base i ⊆ U)
    (hM : 0 < M) (hMθ : M < θ) (hε : 0 ≤ ε)
    (hmoment : FiniteDefect.moment G θ s (fun _ : Fin D => U) T ≤ ε)
    (hsmall : (N : ℝ) ^ D * ε < ((θ : ℝ) / M) ^ s)
    (g : ι → Fin N) (hg : g ∈ FiniteDefect.familyTuples base) :
    M < (FiniteDefect.commonNeighbors G g T).card := by
  have hmomentι : FiniteDefect.familyMoment G θ s (fun _ : ι => U) T ≤ ε := by
    rw [HostPartition.familyMoment_const_eq_moment_card]
    exact (HostTools.moment_mono_dimension G hU T θ s hdim).trans hmoment
  have hcardNat : (FiniteDefect.familyTuples (fun _ : ι => U)).card ≤
      N ^ Fintype.card ι := by
    rw [FiniteDefect.card_familyTuples]
    simp only [Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_left (by simpa using Finset.card_le_univ U) _
  have hpowNat : N ^ Fintype.card ι ≤ N ^ D :=
    Nat.pow_le_pow_right hN hdim
  have hcardReal :
      ((FiniteDefect.familyTuples (fun _ : ι => U)).card : ℝ) ≤ (N : ℝ) ^ D := by
    exact_mod_cast hcardNat.trans hpowNat
  have hsmallι :
      ((FiniteDefect.familyTuples (fun _ : ι => U)).card : ℝ) * ε <
        ((θ : ℝ) / M) ^ s :=
    (mul_le_mul_of_nonneg_right hcardReal hε).trans_lt hsmall
  have hgU : g ∈ FiniteDefect.familyTuples (fun _ : ι => U) := by
    rw [FiniteDefect.mem_familyTuples] at hg ⊢
    exact fun i => hbase i (hg i)
  exact commonNeighbors_card_gt_of_familyMoment G (fun _ : ι => U) T
    hM hMθ hε hmomentι hsmallι g hgU

end
end PreparedHost
/-! ### Upstream module `ErdosProblems/Erdos163/PrunedHost.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Deleting high-influence host vertices

For each target direction we mark vertices incident with too much old defect
weight.  Deleting the union of all marked sets gives bounded differences
simultaneously in every direction.  A separate common-neighbour lower bound
shows that this deletion loses less than half of every relevant common
neighbourhood.
-/

open _root_.Finset

namespace PrunedHost

attribute [local instance] Classical.propDecidable

noncomputable section

/-! ## Simultaneous pruning in every tuple dimension -/

def badForLevel {N r D θ s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ)
    (k : Fin (D + 1)) (j : Fin r) : Finset (Fin N) :=
  Pruning.badVertices (G := G) (ι := Fin k.1) θ s
    (HostDirections.unionExcept A j) (A j) (Λ k.1)

def allBadLevels {N r D θ s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) : Finset (Fin N) :=
  Finset.univ.biUnion fun k : Fin (D + 1) =>
    Finset.univ.biUnion fun j : Fin r =>
      badForLevel (D := D) (θ := θ) (s := s) G A Λ k j

def prunedLevels {N r D θ s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ)
    (j : Fin r) : Finset (Fin N) :=
  A j \ allBadLevels (D := D) (θ := θ) (s := s) G A Λ

theorem prunedLevels_subset {N r D θ s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) (j : Fin r) :
    prunedLevels (D := D) (θ := θ) (s := s) G A Λ j ⊆ A j :=
  Finset.sdiff_subset

theorem allBadLevels_card_le_sum
    {N r D θ s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) :
    (allBadLevels (D := D) (θ := θ) (s := s) G A Λ).card ≤
      ∑ k : Fin (D + 1), ∑ j : Fin r,
        (badForLevel (D := D) (θ := θ) (s := s) G A Λ k j).card := by
  unfold allBadLevels
  exact (Finset.card_biUnion_le.trans <|
    Finset.sum_le_sum fun k _ => Finset.card_biUnion_le)

theorem allBadLevels_card_le_of_each
    {N r D θ s R₀ : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ)
    (hbad : ∀ k : Fin (D + 1), ∀ j : Fin r,
      (badForLevel (D := D) (θ := θ) (s := s) G A Λ k j).card ≤ R₀) :
    (allBadLevels (D := D) (θ := θ) (s := s) G A Λ).card ≤
      (D + 1) * r * R₀ := by
  calc
    (allBadLevels (D := D) (θ := θ) (s := s) G A Λ).card ≤
        ∑ k : Fin (D + 1), ∑ j : Fin r,
          (badForLevel (D := D) (θ := θ) (s := s) G A Λ k j).card :=
      allBadLevels_card_le_sum G A Λ
    _ ≤ ∑ _k : Fin (D + 1), ∑ _j : Fin r, R₀ := by
      exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hbad k j
    _ = (D + 1) * r * R₀ := by simp [Nat.mul_assoc]

/-- A single numerical cutoff inequality at each tuple dimension bounds the
whole deleted set. -/
theorem allBadLevels_card_le
    {N r D θ s R₀ : ℕ} {ε : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ)
    (hU : ∀ j, (HostDirections.unionExcept A j).Nonempty)
    (hε : 0 ≤ ε) (hΛ : ∀ k, k ≤ D → 0 ≤ Λ k)
    (hmoment : ∀ j, FiniteDefect.moment G θ s
      (fun _ : Fin D => HostDirections.unionExcept A j) (A j) ≤ ε)
    (hcut : ∀ k, k ≤ D →
      (k : ℝ) * ((N : ℝ) ^ k * ε) < ((R₀ + 1 : ℕ) : ℝ) * Λ k) :
    (allBadLevels (D := D) (θ := θ) (s := s) G A Λ).card ≤
      (D + 1) * r * R₀ := by
  apply allBadLevels_card_le_of_each G A Λ
  intro k j
  have hraw := PreparedHost.raw_const_le_card_pow_mul
    (ι := Fin k.1) G (HostDirections.unionExcept A j) (A j) (hU j)
      (by rw [Fintype.card_fin]; omega) hε (hmoment j)
  have hb := Pruning.badVertices_mul_le
    (G := G) (ι := Fin k.1) θ s (HostDirections.unionExcept A j) (A j)
      (Λ k.1) (hΛ k.1 (by omega))
  change ((badForLevel (D := D) (θ := θ) (s := s) G A Λ k j).card : ℝ) *
      Λ k.1 ≤ _ at hb
  have hbound : ((badForLevel (D := D) (θ := θ) (s := s) G A Λ k j).card : ℝ) *
      Λ k.1 ≤ (k.1 : ℝ) * ((N : ℝ) ^ k.1 * ε) := by
    exact hb.trans (by
      simpa using mul_le_mul_of_nonneg_left hraw (by positivity : (0 : ℝ) ≤ k.1))
  by_contra hnot
  have hsucc : R₀ + 1 ≤
      (badForLevel (D := D) (θ := θ) (s := s) G A Λ k j).card := by omega
  have hsuccR : (((R₀ + 1 : ℕ) : ℝ)) ≤
      ((badForLevel (D := D) (θ := θ) (s := s) G A Λ k j).card : ℝ) := by
    exact_mod_cast hsucc
  have hmul := mul_le_mul_of_nonneg_right hsuccR (hΛ k.1 (by omega))
  exact (not_lt_of_ge (hmul.trans hbound)) (hcut k.1 (by omega))

theorem prunedLevels_card_add_bad_ge
    {N r D θ s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) (j : Fin r) :
    (A j).card ≤
      (prunedLevels (D := D) (θ := θ) (s := s) G A Λ j).card +
        (allBadLevels (D := D) (θ := θ) (s := s) G A Λ).card := by
  exact Finset.card_le_card_sdiff_add_card

theorem incidentWeight_lt_of_mem_prunedLevels
    {N r D θ s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hdim : Fintype.card ι ≤ D) (j k : Fin r) {v : Fin N}
    (hv : v ∈ prunedLevels (D := D) (θ := θ) (s := s) G A Λ k) :
    Pruning.incidentWeight (G := G) (ι := ι) θ s
        (HostDirections.unionExcept A j) (A j) v < Λ (Fintype.card ι) := by
  let m : Fin (D + 1) := ⟨Fintype.card ι, by omega⟩
  have hnot : v ∉ badForLevel (D := D) (θ := θ) (s := s) G A Λ m j := by
    intro hvbad
    apply (Finset.mem_sdiff.mp hv).2
    simpa only [allBadLevels] using
      (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hvbad⟩⟩)
  simp only [badForLevel, Pruning.badVertices, Finset.mem_filter,
    Finset.mem_univ, true_and, not_le] at hnot
  rw [Pruning.incidentWeight_eq_fin_card]
  exact hnot

theorem commonNeighbors_prunedLevels_eq_sdiff
    {N r D θ s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) (j : Fin r)
    {ι : Type*} [Fintype ι] (g : ι → Fin N) :
    FiniteDefect.commonNeighbors G g
        (prunedLevels (D := D) (θ := θ) (s := s) G A Λ j) =
      FiniteDefect.commonNeighbors G g (A j) \
        allBadLevels (D := D) (θ := θ) (s := s) G A Λ := by
  ext v
  simp [FiniteDefect.commonNeighbors, Defect.commonNeighbors, prunedLevels,
    and_assoc, and_left_comm, and_comm]

theorem half_commonNeighbors_lt_prunedLevels
    {N r D θ s R : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) (j : Fin r)
    {ι : Type*} [Fintype ι] (g : ι → Fin N)
    (hbad : (allBadLevels (D := D) (θ := θ) (s := s) G A Λ).card ≤ R)
    (hlarge : 2 * R < (FiniteDefect.commonNeighbors G g (A j)).card) :
    ((FiniteDefect.commonNeighbors G g (A j)).card : ℝ) / 2 <
      ((FiniteDefect.commonNeighbors G g
        (prunedLevels (D := D) (θ := θ) (s := s) G A Λ j)).card : ℝ) := by
  let C := FiniteDefect.commonNeighbors G g (A j)
  let Z := allBadLevels (D := D) (θ := θ) (s := s) G A Λ
  have hlower : C.card - Z.card ≤ (C \ Z).card := Finset.le_card_sdiff Z C
  have hbad' : Z.card ≤ R := hbad
  have hlarge' : 2 * R < C.card := hlarge
  have htwice : C.card < 2 * (C \ Z).card := by omega
  rw [commonNeighbors_prunedLevels_eq_sdiff]
  have htwiceR : (C.card : ℝ) < 2 * ((C \ Z).card : ℝ) := by
    exact_mod_cast htwice
  nlinarith

theorem commonNeighbors_prunedLevels_pos
    {N r D θ s R : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) (j : Fin r)
    {ι : Type*} [Fintype ι] (g : ι → Fin N)
    (hbad : (allBadLevels (D := D) (θ := θ) (s := s) G A Λ).card ≤ R)
    (hlarge : 2 * R < (FiniteDefect.commonNeighbors G g (A j)).card) :
    0 < (FiniteDefect.commonNeighbors G g
      (prunedLevels (D := D) (θ := θ) (s := s) G A Λ j)).card := by
  have hhalf := half_commonNeighbors_lt_prunedLevels G A Λ j g hbad hlarge
  exact_mod_cast (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤
    ((FiniteDefect.commonNeighbors G g (A j)).card : ℝ) / 2) hhalf)

theorem defectPower_prunedLevels_le
    {N r D θ θ' s R : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) (j : Fin r)
    {ι : Type*} [Fintype ι] (g : ι → Fin N)
    (hθ : (θ' : ℝ) ≤ (θ : ℝ) / 2)
    (hbad : (allBadLevels (D := D) (θ := θ) (s := s) G A Λ).card ≤ R)
    (hlarge : 2 * R < (FiniteDefect.commonNeighbors G g (A j)).card) :
    FiniteDefect.defectPower G θ' g
        (prunedLevels (D := D) (θ := θ) (s := s) G A Λ j) s ≤
      FiniteDefect.defectPower G θ g (A j) s := by
  exact HostPartition.defectPower_restrict_le_of_proportional G g
    (A j) (prunedLevels (D := D) (θ := θ) (s := s) G A Λ j) 1
    (by norm_num) (by omega) (by simpa using hθ)
    (by simpa using half_commonNeighbors_lt_prunedLevels G A Λ j g hbad hlarge)

end
end PrunedHost
end

/-! ### Upstream module `ErdosProblems/Erdos163/PrunedEmbedding.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# From an all-direction moment through pruning to concentrated embedding

This file packages the deterministic part of Lee's Lemmas 6.2 and 5.3.
The only hypotheses left to the final numerical assembly are explicit
cardinality, moment, cutoff, and finite union-bound inequalities.
-/

open _root_.Finset

namespace PrunedEmbedding

noncomputable section

variable {X : Type u} {P : Type v}
  [Fintype X] [DecidableEq X] [LinearOrder X]
  [Fintype P] [DecidableEq P] [LinearOrder P]

def failureSum
    {N r : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (part : X → P) (color : P → Fin r)
    (B : Fin r → Finset (Fin N)) (q sizeTail : P → ℝ)
    (Λ : ℕ → ℝ) (tail : X → ℝ) : ℝ :=
  let coord : X → Type u := fun x : X =>
    ↑(RandomGreedy.forwardNeighbors H x)
  let base := fun x : X =>
    fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))
  let activeCard : HostPartition.SamplingTest (P := P) X coord base → ℕ
    | Sum.inl p => (B (color p)).card
    | Sum.inr z =>
        (FiniteDefect.commonNeighbors G z.2.1
          (B (color (part z.1)))).card
  let which : HostPartition.SamplingTest (P := P) X coord base → P
    | Sum.inl p => p
    | Sum.inr z => part z.1
  (∑ k, Real.exp
    (-2 * (q (which k) * (activeCard k : ℝ) / 2) ^ 2 /
      (activeCard k : ℝ))) +
  (∑ p : P, Real.exp (-2 * (sizeTail p) ^ 2 / (N : ℝ))) +
  ∑ x : X, Real.exp
    (-2 * (tail x) ^ 2 /
      ∑ _i : Fin N,
        (Λ (Fintype.card (RandomGreedy.forwardNeighbors H x))) ^ 2)

theorem hasCopy_of_pruned_all_direction_parameters
    {N r oldθ τ D R M : ℕ} {ε γ μ : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (part : X → P) (color : P → Fin r) (threshold : P → ℕ)
    (A : Fin r → Finset (Fin N)) (q : P → ℝ) (Λ : ℕ → ℝ)
    (tail meanBound : X → ℝ) (sizeTail : P → ℝ)
    (defaultTarget : X) (defaultHost : Fin N)
    (hr : 2 ≤ r) (hD : 0 < D) (holdθ : 0 < oldθ)
    (hτ : 0 < τ) (hτold : (τ : ℝ) ≤ (oldθ : ℝ) / 2)
    (hAcard : ∀ j, oldθ ≤ (A j).card)
    (hbad : (PrunedHost.allBadLevels (D := D) (θ := oldθ)
      (s := 4 * D) G A Λ).card ≤ R)
    (hτR : τ + R ≤ oldθ)
    (hAmoment : ∀ j,
      FiniteDefect.moment G oldθ (4 * D)
        (fun _ : Fin D => HostDirections.unionExcept A j) (A j) ≤ ε)
    (hε : 0 ≤ ε)
    (hN : 1 ≤ N) (hM : 0 < M) (hMold : M < oldθ) (hRM : 2 * R < M)
    (hcommonNumeric : (N : ℝ) ^ D * ε <
      ((oldθ : ℝ) / M) ^ (4 * D))
    (hpart : ∀ ⦃a b⦄, H.Adj a b → part a ≠ part b)
    (horder : ∀ ⦃a b⦄, H.Adj a b → (a < b ↔ part a < part b))
    (hcolor : ∀ ⦃a b⦄, H.Adj a b → color (part a) ≠ color (part b))
    (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (hthreshold : ∀ p, 0 < threshold p)
    (hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x))
    (hqpos : ∀ p, 0 < q p) (hqsum : ∑ p, q p ≤ 1)
    (hthresholdSample : ∀ p,
      (threshold p : ℝ) ≤ q p * τ / 2)
    (hΛ : ∀ k, k ≤ D → 0 < Λ k)
    (hmeanNumeric : ∀ x,
      (∏ y : RandomGreedy.forwardNeighbors H x, q (part y)) *
          ((N : ℝ) ^ Fintype.card (RandomGreedy.forwardNeighbors H x) * ε) +
        (Fintype.card (RandomGreedy.forwardNeighbors H x) : ℝ) ^ 2 *
          ((N : ℝ) ^
            (Fintype.card (RandomGreedy.forwardNeighbors H x) - 1) * ε) ≤
        meanBound x)
    (htail : ∀ x, 0 ≤ tail x)
    (hμ : 0 ≤ μ)
    (hnormalized : ∀ x,
      meanBound x + tail x ≤ μ *
        ∏ y : RandomGreedy.forwardNeighbors H x,
          (q (part y) *
            ((PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
              G A Λ (color (part y))).card : ℝ) / 2))
    (hγ : 1 ≤ γ)
    (hsizeTail : ∀ p, 0 ≤ sizeTail p)
    (hsize : ∀ p,
      q p * ((PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
          G A Λ (color p)).card : ℝ) + sizeTail p ≤
        γ * threshold p)
    (htotal :
      ∑ x : X, (2 / (threshold (part x) : ℝ)) *
        (2 * RandomGreedy.branchCoefficient (2 * γ) D * μ) < 1)
    (hfail : failureSum G H part color
      (fun j => PrunedHost.prunedLevels
        (D := D) (θ := oldθ) (s := 4 * D) G A Λ j)
      q sizeTail Λ tail < 1) :
    HasCopy H G := by
  let B : Fin r → Finset (Fin N) := fun j =>
    PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D) G A Λ j
  have hBcard : ∀ j, τ ≤ (B j).card := by
    intro j
    have hsum := PrunedHost.prunedLevels_card_add_bad_ge
      (D := D) (θ := oldθ) (s := 4 * D) G A Λ j
    have hAj := hAcard j
    dsimp [B]
    omega
  have hU : ∀ j, (HostDirections.unionExcept A j).Nonempty := by
    intro j
    classical
    by_cases hj0 : j.1 = 0
    · let k : Fin r := ⟨1, hr⟩
      have hkj : k ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp [k, hj0] at hv
      have hk : (A k).Nonempty :=
        Finset.card_pos.mp (holdθ.trans_le (hAcard k))
      exact hk.mono (HostDirections.subset_unionExcept A hkj)
    · let k : Fin r := ⟨0, by omega⟩
      have hkj : k ≠ j := by
        intro h
        apply hj0
        exact (congrArg Fin.val h).symm
      have hk : (A k).Nonempty :=
        Finset.card_pos.mp (holdθ.trans_le (hAcard k))
      exact hk.mono (HostDirections.subset_unionExcept A hkj)
  have hbaseSubset : ∀ x (y : RandomGreedy.forwardNeighbors H x),
      B (color (part y)) ⊆ HostDirections.unionExcept A (color (part x)) := by
    intro x y
    have hyAdj : H.Adj x y := (Finset.mem_filter.mp y.property).2.1
    exact (PrunedHost.prunedLevels_subset
      (D := D) (θ := oldθ) (s := 4 * D) G A Λ (color (part y))).trans
      (HostDirections.subset_unionExcept A (hcolor hyAdj).symm)
  have hlarge : ∀ x (g : RandomGreedy.forwardNeighbors H x → Fin N),
      g ∈ FiniteDefect.familyTuples
        (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))) →
      2 * R < (FiniteDefect.commonNeighbors G g
        (A (color (part x)))).card := by
    intro x g hg
    apply hRM.trans
    have hdim : Fintype.card (RandomGreedy.forwardNeighbors H x) ≤ D := by
      simpa only [Fintype.card_coe] using hforward x
    exact PreparedHost.commonNeighbors_card_gt_of_all_direction G
      (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y)))
      (HostDirections.unionExcept A (color (part x))) (A (color (part x)))
      hN (hU (color (part x))) hdim (fun y => hbaseSubset x y)
      hM hMold hε (hAmoment (color (part x))) hcommonNumeric g hg
  have hdom : ∀ x (g : RandomGreedy.forwardNeighbors H x → Fin N),
      g ∈ FiniteDefect.familyTuples
        (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))) →
      FiniteDefect.defectPower G τ g (B (color (part x))) (4 * D) ≤
        FiniteDefect.defectPower G oldθ g (A (color (part x))) (4 * D) := by
    intro x g hg
    exact PrunedHost.defectPower_prunedLevels_le G A Λ (color (part x)) g
      hτold hbad (hlarge x g hg)
  have hcommonPos : ∀ x (g : RandomGreedy.forwardNeighbors H x → Fin N),
      g ∈ FiniteDefect.familyTuples
        (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))) →
        0 < (FiniteDefect.commonNeighbors G g (B (color (part x)))).card := by
    intro x g hg
    exact PrunedHost.commonNeighbors_prunedLevels_pos G A Λ (color (part x)) g
      hbad (hlarge x g hg)
  let cutoff : X → Fin N → ℝ := fun x _ =>
    Λ (Fintype.card (RandomGreedy.forwardNeighbors H x))
  have hcutoff : ∀ x i, 0 ≤ cutoff x i := by
    intro x i
    apply (hΛ _ ?_).le
    simpa only [Fintype.card_coe] using hforward x
  have hincident : ∀ x i,
      PartitionConcentration.incident
        (FiniteDefect.familyTuples
          (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))))
        (fun g => FiniteDefect.defectPower G τ g
          (B (color (part x))) (4 * D)) i ≤ cutoff x i := by
    intro x i
    let I := RandomGreedy.forwardNeighbors H x
    let base : I → Finset (Fin N) := fun y => B (color (part y))
    let weight : (I → Fin N) → ℝ := fun g =>
      FiniteDefect.defectPower G τ g (B (color (part x))) (4 * D)
    have hdim : Fintype.card I ≤ D := by
      simpa only [I, Fintype.card_coe] using hforward x
    by_cases hi : ∃ y : I, i ∈ base y
    · obtain ⟨y, hiy⟩ := hi
      have hle := PreparedHost.incident_le_of_domination G base
        (HostDirections.unionExcept A (color (part x))) (A (color (part x)))
        weight (fun z => hbaseSubset x z)
        (fun g hg => ⟨FiniteDefect.defectPower_nonneg G τ g
          (B (color (part x))) (4 * D), hdom x g hg⟩) i
      have hlt := PrunedHost.incidentWeight_lt_of_mem_prunedLevels
        (D := D) (θ := oldθ) (s := 4 * D) G A Λ
        hdim (color (part x)) (color (part y)) hiy
      exact hle.trans hlt.le
    · have hz := PartitionConcentration.incident_familyTuples_eq_zero_of_not_mem
        base weight i (by simpa only [not_exists] using hi)
      change PartitionConcentration.incident
        (FiniteDefect.familyTuples base) weight i ≤ cutoff x i
      rw [hz]
      exact hcutoff x i
  have hmean : ∀ x,
      Erdos136.McDiarmid.weightedMean
        (fun _ : Fin N => HostPartition.labelWeight q)
        (PartitionConcentration.rawStatistic
          (FiniteDefect.familyTuples
            (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))))
          (fun y => part y)
          (fun g => FiniteDefect.defectPower G τ g
            (B (color (part x))) (4 * D))) ≤ meanBound x := by
    intro x
    let I := RandomGreedy.forwardNeighbors H x
    let base : I → Finset (Fin N) := fun y => B (color (part y))
    let weight : (I → Fin N) → ℝ := fun g =>
      FiniteDefect.defectPower G τ g (B (color (part x))) (4 * D)
    have hdim : Fintype.card I ≤ D := by
      simpa only [I, Fintype.card_coe] using hforward x
    have hraw := PreparedHost.weightedMean_raw_le_of_all_direction
      (P := P) G q (fun y : I => part y) base
      (HostDirections.unionExcept A (color (part x))) (A (color (part x)))
      weight (hU (color (part x))) hdim (fun p => (hqpos p).le)
      hqsum hε (fun y => hbaseSubset x y)
      (fun g hg => ⟨FiniteDefect.defectPower_nonneg G τ g
        (B (color (part x))) (4 * D), hdom x g hg⟩)
      (hAmoment (color (part x)))
    exact hraw.trans (by simpa [I] using hmeanNumeric x)
  apply ConcentratedEmbedding.hasCopy_of_concentrated_parameters
    G H part color threshold B q cutoff tail meanBound sizeTail
    defaultTarget defaultHost hD hτ hBcard hcommonPos hpart horder hthreshold
    hpartSize hforward hqpos hqsum hthresholdSample hcutoff hincident htail
    hmean hμ hnormalized hγ hsizeTail hsize htotal
  simpa [failureSum, B, cutoff] using hfail

end
end PrunedEmbedding
end

/-! ### Upstream module `ErdosProblems/Erdos163/FinalTools.lean` -/

/-!
# Numerical tools for the final assembly

The scale is the least positive integer whose eighth power covers the target
order.  This makes every fractional exponent in the paper an ordinary
natural power while losing only the fixed factor `256`.
-/

namespace FinalTools

noncomputable def scale (n : ℕ) : ℕ :=
  Nat.find (show ∃ a : ℕ, 0 < a ∧ n ≤ a ^ 8 from
    ⟨n + 1, by omega, by
      have h : n ≤ n + 1 := by omega
      exact h.trans (Nat.le_pow (by omega : 0 < 8))⟩)

theorem scale_spec (n : ℕ) : 0 < scale n ∧ n ≤ (scale n) ^ 8 := by
  exact Nat.find_spec (show ∃ a : ℕ, 0 < a ∧ n ≤ a ^ 8 from
    ⟨n + 1, by omega, by
      have h : n ≤ n + 1 := by omega
      exact h.trans (Nat.le_pow (by omega : 0 < 8))⟩)

theorem scale_pos (n : ℕ) : 0 < scale n := (scale_spec n).1

theorem le_scale_pow (n : ℕ) : n ≤ (scale n) ^ 8 := (scale_spec n).2

theorem pred_scale_pow_lt {n : ℕ} (hn : 0 < n) :
    (scale n - 1) ^ 8 < n := by
  have hpos : 0 < scale n := scale_pos n
  by_contra hnot
  have hle : n ≤ (scale n - 1) ^ 8 := Nat.le_of_not_gt hnot
  have hpredPos : 0 < scale n - 1 ∨ scale n = 1 := by omega
  rcases hpredPos with hp | heq
  · have hmin := Nat.find_min'
      (show ∃ a : ℕ, 0 < a ∧ n ≤ a ^ 8 from
        ⟨n + 1, by omega, by
          have h : n ≤ n + 1 := by omega
          exact h.trans (Nat.le_pow (by omega : 0 < 8))⟩)
      ⟨hp, hle⟩
    change scale n ≤ scale n - 1 at hmin
    omega
  · simp [heq] at hle
    omega

theorem scale_pow_le {n : ℕ} (hn : 0 < n) :
    (scale n) ^ 8 ≤ 256 * n := by
  have hpos := scale_pos n
  have hpred := pred_scale_pow_lt hn
  by_cases hscale : scale n = 1
  · rw [hscale]
    norm_num
    omega
  · have htwo : scale n ≤ 2 * (scale n - 1) := by omega
    have hp := Nat.pow_le_pow_left htwo 8
    calc
      scale n ^ 8 ≤ (2 * (scale n - 1)) ^ 8 := hp
      _ = 256 * (scale n - 1) ^ 8 := by ring
      _ ≤ 256 * n := Nat.mul_le_mul_left 256 hpred.le

theorem scale_ge_of_pow_lt {a n : ℕ} (h : a ^ 8 < n) : a < scale n := by
  by_contra hnot
  have hs : scale n ≤ a := Nat.le_of_not_gt hnot
  have hp := Nat.pow_le_pow_left hs 8
  exact (not_lt_of_ge ((le_scale_pow n).trans hp)) h

/-- An occupied target part at layer `i` satisfies `2^i ≤ n`. -/
theorem pow_layer_le_order
    {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (p : TargetParts.OccupiedPart layer c) :
    2 ^ TargetParts.layerOf p ≤ n := by
  obtain ⟨x, hx⟩ := p.property
  have hp : TargetParts.part layer c x = p := Subtype.ext hx
  rw [← hp, TargetParts.layerOf_part]
  have hz := TargetParts.pow_mul_partVertices_card_le
    H hd hdeg layer c hlayer x
  have hcard : 1 ≤ (RandomGreedy.partVertices
      (TargetParts.part layer c) x).card := by
    rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    exact ⟨x, by simp [RandomGreedy.partVertices]⟩
  calc
    2 ^ (layer x).1 = 2 ^ (layer x).1 * 1 := by simp
    _ ≤ 2 ^ (layer x).1 *
        (RandomGreedy.partVertices (TargetParts.part layer c) x).card :=
      Nat.mul_le_mul_left _ hcard
    _ ≤ n := hz

/-- With block length at least `16`, the square of the reciprocal geometric
factor of every occupied part is bounded by the eighth-root scale. -/
theorem sq_blockPow_le_scale
    {n d L : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (hL : 16 ≤ L) (p : TargetParts.OccupiedPart layer c) :
    (2 ^ (TargetParts.layerOf p / L)) ^ 2 ≤ scale n := by
  let b := TargetParts.layerOf p / L
  have hLb : L * b ≤ TargetParts.layerOf p := by
    exact Nat.mul_div_le _ _
  have h16b : 16 * b ≤ TargetParts.layerOf p :=
    (Nat.mul_le_mul_right b hL).trans (by simpa [Nat.mul_comm] using hLb)
  have hp16 : (2 ^ b) ^ 16 ≤ 2 ^ TargetParts.layerOf p := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by simpa [mul_comm] using h16b)
  have hpn : (2 ^ b) ^ 16 ≤ n :=
    hp16.trans (pow_layer_le_order H hd hdeg layer c hlayer p)
  by_contra hnot
  have hlt : scale n < (2 ^ b) ^ 2 := Nat.lt_of_not_ge hnot
  have hp8 := Nat.pow_le_pow_left hlt.le 8
  have hscaleN := le_scale_pow n
  have : scale n ^ 8 < (2 ^ b) ^ 16 := by
    calc
      scale n ^ 8 < ((2 ^ b) ^ 2) ^ 8 :=
        Nat.pow_lt_pow_left hlt (by omega)
      _ = (2 ^ b) ^ 16 := by ring
  omega

theorem mass_sq_mul_scale_ge
    {n d L Q : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (hL : 16 ≤ L) (hQ : 0 < Q)
    (p : TargetParts.OccupiedPart layer c) :
    (1 : ℝ) ≤ (Q : ℝ) ^ 2 * scale n * (TargetWeights.mass L Q p) ^ 2 := by
  have hb := sq_blockPow_le_scale H hd hdeg layer c hlayer hL p
  let B : ℝ := (2 : ℝ) ^ (TargetParts.layerOf p / L)
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hbR : B ^ 2 ≤ (scale n : ℝ) := by
    dsimp [B]
    exact_mod_cast hb
  calc
    (1 : ℝ) ≤ (scale n : ℝ) / B ^ 2 :=
      (le_div_iff₀ (pow_pos hBpos 2)).2 (by simpa using hbR)
    _ = (Q : ℝ) ^ 2 * scale n * (TargetWeights.mass L Q p) ^ 2 := by
      unfold TargetWeights.mass
      dsimp [B]
      field_simp

/-- Collective form of the block estimate.  The crucial point is that the
block length is `16D`: for at most `D` coordinates, the whole reciprocal
mass loses only one square-root-scale factor, not one such factor per
coordinate. -/
theorem prod_mass_sq_mul_scale_ge
    {I : Type*} [Fintype I] {n d L Q D : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (hD : 0 < D) (hcard : Fintype.card I ≤ D) (hL : 16 * D ≤ L)
    (hQ : 0 < Q) (p : I → TargetParts.OccupiedPart layer c) :
    (1 : ℝ) ≤ (Q : ℝ) ^ (2 * D) * scale n *
      (∏ i, TargetWeights.mass L Q (p i)) ^ 2 := by
  by_cases hI : IsEmpty I
  · let : IsEmpty I := hI
    have huniv : (Finset.univ : Finset I) = ∅ := by
      ext i
      exact isEmptyElim i
    change (1 : ℝ) ≤ (Q : ℝ) ^ (2 * D) * scale n *
      (∏ i ∈ (Finset.univ : Finset I), TargetWeights.mass L Q (p i)) ^ 2
    rw [huniv]
    simp only [Finset.prod_empty, one_pow, mul_one]
    have hp : 1 ≤ Q ^ (2 * D) * scale n := by
      have : 0 < Q ^ (2 * D) * scale n :=
        Nat.mul_pos (pow_pos hQ _) (scale_pos n)
      omega
    exact_mod_cast hp
  · have : Nonempty I := not_isEmpty_iff.mp hI
    have hn : 0 < n := by
      obtain ⟨i⟩ := ‹Nonempty I›
      obtain ⟨x, -⟩ := (p i).property
      exact x.pos
    let b : I → ℕ := fun i => TargetParts.layerOf (p i) / L
    let X : ℕ := ∏ i, 2 ^ b i
    have honeX : 1 ≤ X := by
      apply Finset.one_le_prod
      intro i hi
      exact one_le_pow₀ (by omega)
    have honeN : 1 ≤ n := hn
    have hterm : ∀ i, (2 ^ b i) ^ L ≤ n := by
      intro i
      have hmul : L * b i ≤ TargetParts.layerOf (p i) := by
        dsimp [b]
        exact Nat.mul_div_le _ _
      calc
        (2 ^ b i) ^ L = 2 ^ (b i * L) := by rw [pow_mul]
        _ ≤ 2 ^ TargetParts.layerOf (p i) :=
          Nat.pow_le_pow_right (by omega) (by simpa [mul_comm] using hmul)
        _ ≤ n := pow_layer_le_order H hd hdeg layer c hlayer (p i)
    have hXL : X ^ L ≤ n ^ Fintype.card I := by
      calc
        X ^ L = ∏ i, (2 ^ b i) ^ L := by simp [X, Finset.prod_pow]
        _ ≤ ∏ _i : I, n := Finset.prod_le_prod (fun _ _ => by omega)
          (fun i hi => hterm i)
        _ = n ^ Fintype.card I := by simp
    have hX16D : X ^ (16 * D) ≤ X ^ L :=
      Nat.pow_le_pow_right honeX hL
    have hncard : n ^ Fintype.card I ≤ n ^ D :=
      Nat.pow_le_pow_right honeN hcard
    have hX16 : X ^ 16 ≤ n := by
      apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hD)).1
      calc
        (X ^ 16) ^ D = X ^ (16 * D) := by rw [pow_mul]
        _ ≤ X ^ L := hX16D
        _ ≤ n ^ Fintype.card I := hXL
        _ ≤ n ^ D := hncard
    have hXsq : X ^ 2 ≤ scale n := by
      apply (Nat.pow_le_pow_iff_left (by omega : 8 ≠ 0)).1
      calc
        (X ^ 2) ^ 8 = X ^ 16 := by ring
        _ ≤ n := hX16
        _ ≤ scale n ^ 8 := le_scale_pow n
    have hQpow : Q ^ (2 * Fintype.card I) ≤ Q ^ (2 * D) := by
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hcard)
    have hdenNat : (Q ^ Fintype.card I * X) ^ 2 ≤
        Q ^ (2 * D) * scale n := by
      calc
        (Q ^ Fintype.card I * X) ^ 2 =
            Q ^ (2 * Fintype.card I) * X ^ 2 := by ring
        _ ≤ Q ^ (2 * D) * scale n := Nat.mul_le_mul hQpow hXsq
    have hmass : (∏ i, TargetWeights.mass L Q (p i)) =
        1 / ((Q : ℝ) ^ Fintype.card I * (X : ℝ)) := by
      simp_rw [TargetWeights.mass, one_div]
      change (∏ i ∈ (Finset.univ : Finset I),
        ((Q : ℝ) * 2 ^ (TargetParts.layerOf (p i) / L))⁻¹) = _
      rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib,
        Finset.prod_const]
      simp only [Finset.card_univ]
      congr 1
      congr 1
      exact_mod_cast (rfl : (∏ i, 2 ^ b i) = X)
    rw [hmass]
    have hdenPos : (0 : ℝ) < (Q : ℝ) ^ Fintype.card I * X := by
      positivity
    have hdenR : (((Q : ℝ) ^ Fintype.card I * X) ^ 2) ≤
        (Q : ℝ) ^ (2 * D) * scale n := by
      exact_mod_cast hdenNat
    rw [div_pow]
    have : (1 : ℝ) ≤
        ((Q : ℝ) ^ (2 * D) * scale n) /
          (((Q : ℝ) ^ Fintype.card I * X) ^ 2) :=
      (le_div_iff₀ (pow_pos hdenPos 2)).2 (by simpa using hdenR)
    convert this using 1; field_simp

/-- Exponential decay beats any fixed polynomial along natural numbers. -/
theorem eventually_const_mul_pow_mul_exp_neg_lt
    (K : ℝ) (p : ℕ) {c δ : ℝ} (_hK : 0 ≤ K) (hc : 0 < c)
    (hδ : 0 < δ) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      K * (a : ℝ) ^ p * Real.exp (-c * a) < δ := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (p : ℝ) c hc
  have htNat := ht.comp tendsto_natCast_atTop_atTop
  have hevent : (∀ᶠ a : ℕ in Filter.atTop,
      K * (a : ℝ) ^ p * Real.exp (-c * a) < δ) := by
    have hconst : Filter.Tendsto (fun _ : ℕ => K) Filter.atTop (nhds K) :=
      tendsto_const_nhds
    have hmul := hconst.mul htNat
    have hzero : K * 0 < δ := by simpa using hδ
    have := hmul.eventually (gt_mem_nhds hzero)
    filter_upwards [this] with a ha
    simpa [Real.rpow_natCast, mul_assoc] using ha
  exact Filter.eventually_atTop.1 hevent

theorem sum_exp_neg_le_card_mul {K : Type*} [Fintype K]
    (f : K → ℝ) (E : ℝ) (h : ∀ k, E ≤ f k) :
    ∑ k, Real.exp (-f k) ≤ Fintype.card K * Real.exp (-E) := by
  calc
    ∑ k, Real.exp (-f k) ≤ ∑ _k : K, Real.exp (-E) := by
      exact Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr (neg_le_neg (h k))
    _ = Fintype.card K * Real.exp (-E) := by simp

theorem card_samplingTest_le
    {N D : ℕ} {P X : Type*} [Fintype P] [Fintype X]
    (coord : X → Type*) [∀ x, Fintype (coord x)]
    [∀ x, DecidableEq (coord x)]
    (base : ∀ x, coord x → Finset (Fin N)) (hN : 1 ≤ N)
    (hcoord : ∀ x, Fintype.card (coord x) ≤ D) :
    Fintype.card (HostPartition.SamplingTest (P := P) X coord base) ≤
      Fintype.card P + Fintype.card X * N ^ D := by
  have hfamily : ∀ x,
      (FiniteDefect.familyTuples (base x)).card ≤ N ^ D := by
    intro x
    rw [FiniteDefect.card_familyTuples]
    calc
      ∏ i, (base x i).card ≤ ∏ _i : coord x, N := by
        exact Finset.prod_le_prod (fun _ _ => by omega) fun i _ =>
          by simpa using Finset.card_le_univ (base x i)
      _ = N ^ Fintype.card (coord x) := by simp
      _ ≤ N ^ D := Nat.pow_le_pow_right hN (hcoord x)
  rw [Fintype.card_sum, Fintype.card_sigma]
  gcongr
  calc
    ∑ x : X, Fintype.card {g // g ∈ FiniteDefect.familyTuples (base x)} ≤
        ∑ _x : X, N ^ D := by
      apply Finset.sum_le_sum
      intro x hx
      simpa only [Fintype.card_coe] using hfamily x
    _ = Fintype.card X * N ^ D := by simp

theorem main_term_le
    {D k C T a : ℕ} {ε μ : ℝ}
    (hk : k ≤ D) (hC : 1 ≤ C) (hT : 2 ≤ T) (ha : 0 < a)
    (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (hsmall : 4 * ε * (C : ℝ) ^ D ≤ μ) :
    (((C * a ^ 8 : ℕ) : ℝ) ^ k * ε) ≤
      μ / 4 * ((((T * a ^ 8 : ℕ) : ℝ) / 2) ^ k) := by
  have hCpow : (C : ℝ) ^ k ≤ (C : ℝ) ^ D := by
    exact_mod_cast Nat.pow_le_pow_right hC hk
  have hsmall' : ε * (C : ℝ) ^ D ≤ μ / 4 := by linarith
  have hcoef : (1 : ℝ) ≤ (T : ℝ) / 2 := by
    exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast hT)
  have hbase : (a : ℝ) ^ 8 ≤ ((T * a ^ 8 : ℕ) : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    push_cast
    have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hTR
      (show (0 : ℝ) ≤ (a : ℝ) ^ 8 by positivity)
  have hbasepow : (a : ℝ) ^ (8 * k) ≤
      (((T * a ^ 8 : ℕ) : ℝ) / 2) ^ k := by
    calc
      (a : ℝ) ^ (8 * k) = (a ^ 8) ^ k := by rw [pow_mul]
      _ ≤ (((T * a ^ 8 : ℕ) : ℝ) / 2) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
  calc
    (((C * a ^ 8 : ℕ) : ℝ) ^ k * ε) =
        (ε * (C : ℝ) ^ k) * a ^ (8 * k) := by
      push_cast
      rw [mul_pow, ← pow_mul]
      ring
    _ ≤ (ε * (C : ℝ) ^ D) * a ^ (8 * k) := by
      gcongr
    _ ≤ (μ / 4) * a ^ (8 * k) := by gcongr
    _ ≤ μ / 4 * ((((T * a ^ 8 : ℕ) : ℝ) / 2) ^ k) := by
      exact mul_le_mul_of_nonneg_left hbasepow (div_nonneg hμ (by norm_num))

theorem diagonal_term_le
    {D k C T Q a : ℕ} {ε μ qprod : ℝ}
    (hk0 : 0 < k) (hk : k ≤ D) (hC : 1 ≤ C) (hT : 2 ≤ T)
    (hQ : 0 < Q) (ha : 0 < a) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hμ : 0 < μ) (hq : 0 < qprod)
    (hmass : (1 : ℝ) ≤ (Q : ℝ) ^ (2 * D) * a * qprod ^ 2)
    (hK : 16 * (D : ℝ) ^ 4 * (C : ℝ) ^ (2 * D) *
        (Q : ℝ) ^ (2 * D) / μ ^ 2 ≤ (a : ℝ) ^ 15) :
    (k : ℝ) ^ 2 *
        ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) ≤
      μ / 4 * qprod * ((((T * a ^ 8 : ℕ) : ℝ) / 2) ^ k) := by
  let U : ℝ := (D : ℝ) ^ 2 * (C : ℝ) ^ D *
    (a : ℝ) ^ (8 * (k - 1))
  let V : ℝ := μ / 4 * qprod * (a : ℝ) ^ (8 * k)
  have hD0 : 0 < D := hk0.trans_le hk
  have hDsq : (k : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 2
  have hCpow : (C : ℝ) ^ (k - 1) ≤ (C : ℝ) ^ D := by
    exact_mod_cast Nat.pow_le_pow_right hC (by omega : k - 1 ≤ D)
  have hdiagU : (k : ℝ) ^ 2 *
      ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) ≤ U := by
    calc
      (k : ℝ) ^ 2 * ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) =
          ((k : ℝ) ^ 2 * (C : ℝ) ^ (k - 1) * ε) *
            a ^ (8 * (k - 1)) := by
        push_cast
        rw [mul_pow, ← pow_mul]
        ring
      _ ≤ (((D : ℝ) ^ 2 * (C : ℝ) ^ D) * 1) *
          a ^ (8 * (k - 1)) := by gcongr
      _ = U := by simp [U]
  have hbase : (a : ℝ) ^ 8 ≤ ((T * a ^ 8 : ℕ) : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    push_cast
    have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hTR
      (show (0 : ℝ) ≤ (a : ℝ) ^ 8 by positivity)
  have hbasepow : (a : ℝ) ^ (8 * k) ≤
      (((T * a ^ 8 : ℕ) : ℝ) / 2) ^ k := by
    calc
      (a : ℝ) ^ (8 * k) = (a ^ 8) ^ k := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase k
  have hK' : 16 * (D : ℝ) ^ 4 * (C : ℝ) ^ (2 * D) *
      (Q : ℝ) ^ (2 * D) ≤ (a : ℝ) ^ 15 * μ ^ 2 := by
    exact (div_le_iff₀ (sq_pos_of_pos hμ)).1 hK
  let S : ℝ := (a : ℝ) ^ (16 * (k - 1) + 1)
  have hKS := mul_le_mul_of_nonneg_right hK' (show 0 ≤ S by positivity)
  have hcore : 16 * (Q : ℝ) ^ (2 * D) * a * U ^ 2 ≤
      μ ^ 2 * (a : ℝ) ^ (16 * k) := by
    calc
      16 * (Q : ℝ) ^ (2 * D) * a * U ^ 2 =
          (16 * (D : ℝ) ^ 4 * (C : ℝ) ^ (2 * D) *
            (Q : ℝ) ^ (2 * D)) * S := by
        dsimp [U, S]
        rw [show ((D : ℝ) ^ 2 * C ^ D * a ^ (8 * (k - 1))) ^ 2 =
            D ^ 4 * C ^ (2 * D) * a ^ (16 * (k - 1)) by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          ring]
        simp only [pow_succ]
        ring
      _ ≤ ((a : ℝ) ^ 15 * μ ^ 2) * S := hKS
      _ = μ ^ 2 * (a : ℝ) ^ (16 * k) := by
        dsimp [S]
        rw [show (a : ℝ) ^ 15 * μ ^ 2 * a ^ (16 * (k - 1) + 1) =
            μ ^ 2 * (a ^ 15 * a ^ (16 * (k - 1) + 1)) by ring,
          ← pow_add]
        have hexp : 15 + (16 * (k - 1) + 1) = 16 * k := by omega
        rw [hexp]
  have hQA : 0 < (Q : ℝ) ^ (2 * D) * a := by positivity
  have hbig :
      ((Q : ℝ) ^ (2 * D) * a) * (16 * U ^ 2) ≤
        ((Q : ℝ) ^ (2 * D) * a) *
          (μ ^ 2 * (a : ℝ) ^ (16 * k) * qprod ^ 2) := by
    calc
      ((Q : ℝ) ^ (2 * D) * a) * (16 * U ^ 2) =
          16 * (Q : ℝ) ^ (2 * D) * a * U ^ 2 := by ring
      _ ≤ μ ^ 2 * (a : ℝ) ^ (16 * k) := hcore
      _ ≤ μ ^ 2 * (a : ℝ) ^ (16 * k) *
          ((Q : ℝ) ^ (2 * D) * a * qprod ^ 2) := by
        exact le_mul_of_one_le_right (by positivity) hmass
      _ = ((Q : ℝ) ^ (2 * D) * a) *
          (μ ^ 2 * (a : ℝ) ^ (16 * k) * qprod ^ 2) := by ring
  have hcancel : 16 * U ^ 2 ≤
      μ ^ 2 * (a : ℝ) ^ (16 * k) * qprod ^ 2 :=
    (mul_le_mul_iff_of_pos_left hQA).mp hbig
  have hUVsq : U ^ 2 ≤ V ^ 2 := by
    have haPow : (a : ℝ) ^ (16 * k) = ((a : ℝ) ^ (8 * k)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    dsimp [V]
    rw [haPow] at hcancel
    nlinarith [hcancel]
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hUV : U ≤ V := by nlinarith
  calc
    (k : ℝ) ^ 2 * ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) ≤ U := hdiagU
    _ ≤ V := hUV
    _ ≤ μ / 4 * qprod * ((((T * a ^ 8 : ℕ) : ℝ) / 2) ^ k) := by
      exact mul_le_mul_of_nonneg_left hbasepow
        (mul_nonneg (div_nonneg hμ.le (by norm_num)) hq.le)

/-- The two all-direction moment contributions, together with half of the
available product budget, fit inside the product budget after pruning. -/
theorem normalized_estimate
    {I : Type*} [Fintype I]
    {D C T Q a N τ : ℕ} {ε μ : ℝ}
    (q : I → ℝ) (B : I → ℕ)
    (hk : Fintype.card I ≤ D) (hC : 1 ≤ C) (hT : 2 ≤ T)
    (hQ : 0 < Q) (ha : 0 < a) (hN : N = C * a ^ 8)
    (hτ : τ = T * a ^ 8) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hμ : 0 < μ) (hq : ∀ i, 0 < q i) (hB : ∀ i, τ ≤ B i)
    (hmainSmall : 4 * ε * (C : ℝ) ^ D ≤ μ)
    (hmass : (1 : ℝ) ≤ (Q : ℝ) ^ (2 * D) * a * (∏ i, q i) ^ 2)
    (hdiag : 16 * (D : ℝ) ^ 4 * (C : ℝ) ^ (2 * D) *
      (Q : ℝ) ^ (2 * D) / μ ^ 2 ≤ (a : ℝ) ^ 15) :
    (∏ i, q i) * ((N : ℝ) ^ Fintype.card I * ε) +
        (Fintype.card I : ℝ) ^ 2 *
          ((N : ℝ) ^ (Fintype.card I - 1) * ε) +
      μ / 2 * ∏ i, q i * (τ : ℝ) / 2 ≤
        μ * ∏ i, q i * (B i : ℝ) / 2 := by
  subst N
  subst τ
  let k := Fintype.card I
  let qprod : ℝ := ∏ i, q i
  let minProd : ℝ := ∏ i, q i * ((T * a ^ 8 : ℕ) : ℝ) / 2
  let actualProd : ℝ := ∏ i, q i * (B i : ℝ) / 2
  have hqprod : 0 < qprod := by
    dsimp [qprod]
    exact Finset.prod_pos fun i _ => hq i
  have hminEq : minProd = qprod *
      (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) := by
    dsimp [minProd, qprod, k]
    simp_rw [show ∀ i : I,
      q i * ((T * a ^ 8 : ℕ) : ℝ) / 2 =
        q i * ((((T * a ^ 8 : ℕ) : ℝ) / 2)) by
        intro i
        ring]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ]
  have hactual : minProd ≤ actualProd := by
    dsimp [minProd, actualProd]
    apply Finset.prod_le_prod
    · intro i hi
      exact div_nonneg (mul_nonneg (hq i).le (by positivity)) (by norm_num)
    · intro i hi
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB i) (hq i).le
  have hmain : (((C * a ^ 8 : ℕ) : ℝ) ^ k * ε) ≤
      μ / 4 * (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) :=
    main_term_le hk hC hT ha hε hμ.le hmainSmall
  have hcollision : (k : ℝ) ^ 2 *
      ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) ≤
      μ / 4 * qprod *
        (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) := by
    by_cases hk0 : k = 0
    · have hzero : (k : ℝ) ^ 2 = 0 := by rw [hk0]; norm_num
      have hone : (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) = 1 := by
        rw [hk0]
        simp
      rw [hzero, zero_mul, hone, mul_one]
      exact mul_nonneg (div_nonneg hμ.le (by norm_num)) hqprod.le
    · exact diagonal_term_le (Nat.pos_of_ne_zero hk0) hk hC hT hQ ha hε hε1
        hμ hqprod hmass hdiag
  have hmeanHalf : qprod *
        (((C * a ^ 8 : ℕ) : ℝ) ^ k * ε) +
      (k : ℝ) ^ 2 *
        ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) ≤
      μ / 2 * minProd := by
    rw [hminEq]
    calc
      qprod * (((C * a ^ 8 : ℕ) : ℝ) ^ k * ε) +
          (k : ℝ) ^ 2 *
            ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) ≤
          qprod * (μ / 4 * (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k)) +
            μ / 4 * qprod *
              (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) :=
        add_le_add (mul_le_mul_of_nonneg_left hmain hqprod.le) hcollision
      _ = μ / 2 * (qprod *
          (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k)) := by ring
  change qprod * (((C * a ^ 8 : ℕ) : ℝ) ^ k * ε) +
      (k : ℝ) ^ 2 * ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) +
      μ / 2 * minProd ≤ μ * actualProd
  calc
    qprod * (((C * a ^ 8 : ℕ) : ℝ) ^ k * ε) +
        (k : ℝ) ^ 2 * ((((C * a ^ 8 : ℕ) : ℝ) ^ (k - 1)) * ε) +
        μ / 2 * minProd ≤
        μ / 2 * minProd + μ / 2 * minProd := add_le_add hmeanHalf le_rfl
    _ = μ * minProd := by ring
    _ ≤ μ * actualProd := mul_le_mul_of_nonneg_left hactual hμ.le

theorem active_exp_ge {Q a A : ℕ} {q : ℝ}
    (hQ : 0 < Q) (ha : 0 < a) (hq : 0 < q)
    (hmass : (1 : ℝ) ≤ (Q : ℝ) ^ 2 * a * q ^ 2)
    (hA : (a : ℝ) ^ 6 / 2 ≤ (A : ℝ)) :
    (1 / (4 * (Q : ℝ) ^ 2)) * a ≤
      2 * (q * (A : ℝ) / 2) ^ 2 / (A : ℝ) := by
  have hApos : (0 : ℝ) < A := by
    have : (0 : ℝ) < (a : ℝ) ^ 6 / 2 := by positivity
    linarith
  have hmass' : (1 : ℝ) / ((Q : ℝ) ^ 2 * a) ≤ q ^ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) ^ 2 * a)).2
    calc
      (1 : ℝ) ≤ (Q : ℝ) ^ 2 * a * q ^ 2 := hmass
      _ = q ^ 2 * ((Q : ℝ) ^ 2 * a) := by ring
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
  have ha6 : (a : ℝ) ≤ (a : ℝ) ^ 6 := by
    simpa using (by exact_mod_cast
      (Nat.pow_le_pow_right (show 1 ≤ a from ha) (by omega : 1 ≤ 6)) :
        (a : ℝ) ^ 1 ≤ (a : ℝ) ^ 6)
  rw [show 2 * (q * (A : ℝ) / 2) ^ 2 / (A : ℝ) = q ^ 2 * A / 2 by
    field_simp]
  calc
    (1 / (4 * (Q : ℝ) ^ 2)) * a ≤
        (1 / ((Q : ℝ) ^ 2 * a)) * ((a : ℝ) ^ 6 / 2) / 2 := by
      field_simp
      nlinarith [sq_nonneg ((a : ℝ) ^ 2 - 1)]
    _ ≤ q ^ 2 * ((a : ℝ) ^ 6 / 2) / 2 := by gcongr
    _ ≤ q ^ 2 * A / 2 := by gcongr

theorem size_exp_ge {Q a N : ℕ} {q : ℝ}
    (hQ : 0 < Q) (ha : 0 < a) (hq : 0 < q)
    (hmass : (1 : ℝ) ≤ (Q : ℝ) ^ 2 * a * q ^ 2)
    (hN : (a : ℝ) ^ 8 ≤ (N : ℝ)) :
    (1 / (4 * (Q : ℝ) ^ 2)) * a ≤
      2 * (q * (N : ℝ)) ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) < (a : ℝ) ^ 8 := by positivity
    linarith
  have hmass' : (1 : ℝ) / ((Q : ℝ) ^ 2 * a) ≤ q ^ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) ^ 2 * a)).2
    calc
      (1 : ℝ) ≤ (Q : ℝ) ^ 2 * a * q ^ 2 := hmass
      _ = q ^ 2 * ((Q : ℝ) ^ 2 * a) := by ring
  have ha8 : (a : ℝ) ≤ (a : ℝ) ^ 8 := by
    simpa using (by exact_mod_cast
      (Nat.pow_le_pow_right (show 1 ≤ a from ha) (by omega : 1 ≤ 8)) :
        (a : ℝ) ^ 1 ≤ (a : ℝ) ^ 8)
  rw [show 2 * (q * (N : ℝ)) ^ 2 / (N : ℝ) = 2 * q ^ 2 * N by
    field_simp]
  have ha2 : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 8 :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ a from ha)) (by omega)
  have ha6one : (1 : ℝ) ≤ (a : ℝ) ^ 6 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ a from ha))
  calc
    (1 / (4 * (Q : ℝ) ^ 2)) * a ≤
        2 * (1 / ((Q : ℝ) ^ 2 * a)) * (a : ℝ) ^ 8 := by
      field_simp
      nlinarith
    _ ≤ 2 * q ^ 2 * (a : ℝ) ^ 8 := by gcongr
    _ ≤ 2 * q ^ 2 * N := by gcongr

theorem tail_exp_ge
    {D k C T Q a lam : ℕ} {μ qprod : ℝ}
    (hk : k ≤ D) (hC : 0 < C) (hT : 2 ≤ T) (hQ : 0 < Q)
    (ha : 0 < a) (hlam : 0 < lam) (hμ : 0 < μ) (_hq : 0 < qprod)
    (hmass : (1 : ℝ) ≤ (Q : ℝ) ^ (2 * D) * a * qprod ^ 2) :
    (μ ^ 2 / (2 * (C : ℝ) * (Q : ℝ) ^ (2 * D) *
        ((lam : ℝ) ^ 2 + 1))) * a ≤
      2 * (μ / 2 * qprod *
        (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k)) ^ 2 /
        (((C * a ^ 8 : ℕ) : ℝ) *
          (if k = 0 then ((a : ℝ)⁻¹ ^ 8)
            else (lam : ℝ) * a ^ (8 * k - 5)) ^ 2) := by
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hlampos : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hmass' : (1 : ℝ) / ((Q : ℝ) ^ (2 * D) * a) ≤ qprod ^ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) ^ (2 * D) * a)).2
    calc
      (1 : ℝ) ≤ (Q : ℝ) ^ (2 * D) * a * qprod ^ 2 := hmass
      _ = qprod ^ 2 * ((Q : ℝ) ^ (2 * D) * a) := by ring
  have hbase : (a : ℝ) ^ 8 ≤ ((T * a ^ 8 : ℕ) : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    push_cast
    have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hTR
      (show (0 : ℝ) ≤ (a : ℝ) ^ 8 by positivity)
  have hbasepow : (a : ℝ) ^ (8 * k) ≤
      (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) := by
    calc
      (a : ℝ) ^ (8 * k) = (a ^ 8) ^ k := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase k
  by_cases hk0 : k = 0
  · subst k
    simp only [if_pos, pow_zero, mul_one]
    have ha8_14 : (a : ℝ) ^ 8 ≤ (a : ℝ) ^ 14 :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ a from ha)) (by omega)
    have hlamSq : (1 : ℝ) ≤ (lam : ℝ) ^ 2 + 1 := by
      nlinarith [sq_nonneg (lam : ℝ)]
    have hcross : (C : ℝ) * a ^ 8 ≤
        C * Q ^ (2 * D) * (lam ^ 2 + 1) * a ^ 15 * qprod ^ 2 := by
      calc
        (C : ℝ) * a ^ 8 ≤ C * a ^ 14 :=
          mul_le_mul_of_nonneg_left ha8_14 hCpos.le
        _ = C * 1 * a ^ 14 * 1 := by ring
        _ ≤ C * (lam ^ 2 + 1) * a ^ 14 *
            (Q ^ (2 * D) * a * qprod ^ 2) := by gcongr
        _ = C * Q ^ (2 * D) * (lam ^ 2 + 1) * a ^ 15 * qprod ^ 2 := by
          ring
    field_simp
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcross
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    rw [if_neg hk0]
    have hlamSq : (lam : ℝ) ^ 2 ≤ (lam : ℝ) ^ 2 + 1 := by linarith
    have hpowRel : (a : ℝ) ^ (16 * k) =
        (a : ℝ) ^ 2 * (a : ℝ) ^ (2 * (8 * k - 5) + 8) := by
      rw [← pow_add]
      congr 1
      omega
    have hbaseSq : (a : ℝ) ^ (16 * k) ≤
        (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) ^ 2 := by
      calc
        (a : ℝ) ^ (16 * k) = (a ^ (8 * k)) ^ 2 := by
          rw [← pow_mul]
          congr 1
          omega
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hbasepow 2
    have hcombined : (a : ℝ) ^ (16 * k) ≤
        (Q ^ (2 * D) * a * qprod ^ 2) *
          (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) ^ 2 := by
      calc
        (a : ℝ) ^ (16 * k) ≤
            (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) ^ 2 := hbaseSq
        _ = 1 * (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) ^ 2 := by ring
        _ ≤ (Q ^ (2 * D) * a * qprod ^ 2) *
            (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) ^ 2 := by gcongr
    have hcombined' : (a : ℝ) ^ (16 * k) ≤
        (Q ^ (2 * D) * a * qprod ^ 2) *
          ((((T : ℝ) * a ^ 8 / 2) ^ k) ^ 2) := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcombined
    have hcut : (a : ℝ) ^ 10 * (a ^ (8 * k - 5)) ^ 2 = a ^ (16 * k) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hcrossMul : (a : ℝ) *
        (lam ^ 2 * a * ((C * a ^ 8 : ℕ) : ℝ) * (a ^ (8 * k - 5)) ^ 2) ≤
        a * (C * Q ^ (2 * D) * (lam ^ 2 + 1) * qprod ^ 2 *
          (((((T * a ^ 8 : ℕ) : ℝ) / 2)) ^ k) ^ 2) := by
      push_cast
      calc
        (a : ℝ) * (lam ^ 2 * a * (C * a ^ 8) *
            (a ^ (8 * k - 5)) ^ 2) = C * lam ^ 2 * a ^ (16 * k) := by
          rw [show (a : ℝ) * (lam ^ 2 * a * (C * a ^ 8) *
              (a ^ (8 * k - 5)) ^ 2) =
              C * lam ^ 2 * (a ^ 10 * (a ^ (8 * k - 5)) ^ 2) by ring,
            hcut]
        _ ≤ C * (lam ^ 2 + 1) *
            ((Q ^ (2 * D) * a * qprod ^ 2) *
              ((((T : ℝ) * a ^ 8 / 2) ^ k) ^ 2)) := by gcongr
        _ = a * (C * Q ^ (2 * D) * (lam ^ 2 + 1) * qprod ^ 2 *
            ((((T : ℝ) * a ^ 8 / 2) ^ k) ^ 2)) := by ring
    have hcross := (mul_le_mul_iff_of_pos_left hapos).mp hcrossMul
    field_simp
    exact hcross

theorem three_exp_sums_lt_one
    {K P X : Type*} [Fintype K] [Fintype P] [Fintype X]
    (fK : K → ℝ) (fP : P → ℝ) (fX : X → ℝ)
    {a pow : ℕ} {c1 c3 A1 A2 A3 : ℝ}
    (hK : (Fintype.card K : ℝ) ≤ A1 * (a : ℝ) ^ pow)
    (hP : (Fintype.card P : ℝ) ≤ A2 * (a : ℝ) ^ pow)
    (hX : (Fintype.card X : ℝ) ≤ A3 * (a : ℝ) ^ pow)
    (hfK : ∀ k, c1 * a ≤ fK k)
    (hfP : ∀ p, c1 * a ≤ fP p)
    (hfX : ∀ x, c3 * a ≤ fX x)
    (ha1 : A1 * (a : ℝ) ^ pow * Real.exp (-c1 * a) < 1 / 3)
    (ha2 : A2 * (a : ℝ) ^ pow * Real.exp (-c1 * a) < 1 / 3)
    (ha3 : A3 * (a : ℝ) ^ pow * Real.exp (-c3 * a) < 1 / 3) :
    (∑ k, Real.exp (-fK k)) +
        (∑ p, Real.exp (-fP p)) +
      ∑ x, Real.exp (-fX x) < 1 := by
  have hsumK : ∑ k, Real.exp (-fK k) < 1 / 3 := by
    calc
      ∑ k, Real.exp (-fK k) ≤
          Fintype.card K * Real.exp (-(c1 * a)) :=
        sum_exp_neg_le_card_mul fK (c1 * a) hfK
      _ ≤ A1 * (a : ℝ) ^ pow * Real.exp (-(c1 * a)) := by
        exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
      _ < 1 / 3 := by simpa only [neg_mul] using ha1
  have hsumP : ∑ p, Real.exp (-fP p) < 1 / 3 := by
    calc
      ∑ p, Real.exp (-fP p) ≤
          Fintype.card P * Real.exp (-(c1 * a)) :=
        sum_exp_neg_le_card_mul fP (c1 * a) hfP
      _ ≤ A2 * (a : ℝ) ^ pow * Real.exp (-(c1 * a)) := by
        exact mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
      _ < 1 / 3 := by simpa only [neg_mul] using ha2
  have hsumX : ∑ x, Real.exp (-fX x) < 1 / 3 := by
    calc
      ∑ x, Real.exp (-fX x) ≤
          Fintype.card X * Real.exp (-(c3 * a)) :=
        sum_exp_neg_le_card_mul fX (c3 * a) hfX
      _ ≤ A3 * (a : ℝ) ^ pow * Real.exp (-(c3 * a)) := by
        exact mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le
      _ < 1 / 3 := by simpa only [neg_mul] using ha3
  linarith

end FinalTools
/-! ### Upstream module `ErdosProblems/Erdos163/FailureEstimate.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The finite failure estimate

This file isolates the deterministic lower bound for every active host set.
Keeping this pruning argument as a separate theorem also keeps the final
quantitative assembly within Lean's ordinary elaboration budget.
-/

open _root_.Finset

namespace FailureEstimate

noncomputable section

theorem activeCard_lower_bound
    {X : Type u} {P : Type v}
    [Fintype X] [DecidableEq X] [LinearOrder X]
    {N r D oldθ τ R M a : ℕ} {ε : ℝ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : SimpleGraph X) [DecidableRel H.Adj]
    (part : X → P) (color : P → Fin r)
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ)
    (hr : 2 ≤ r) (hN : 1 ≤ N) (holdθ : 0 < oldθ)
    (hAcard : ∀ j, oldθ ≤ (A j).card)
    (hbad : (PrunedHost.allBadLevels (D := D) (θ := oldθ)
      (s := 4 * D) G A Λ).card ≤ R)
    (hM : 0 < M) (hMold : M < oldθ) (hRM : 2 * R < M)
    (hε : 0 ≤ ε)
    (hmoment : ∀ j, FiniteDefect.moment G oldθ (4 * D)
      (fun _ : Fin D => HostDirections.unionExcept A j) (A j) ≤ ε)
    (hcommonNumeric : (N : ℝ) ^ D * ε <
      ((oldθ : ℝ) / M) ^ (4 * D))
    (hcolor : ∀ ⦃x y⦄, H.Adj x y → color (part x) ≠ color (part y))
    (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (hBcard : ∀ j, τ ≤
      (PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
        G A Λ j).card)
    (ha6M : a ^ 6 ≤ M) (ha6τ : a ^ 6 ≤ τ) :
    let B : Fin r → Finset (Fin N) := fun j =>
      PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D) G A Λ j
    let coord : X → Type u := fun x => ↑(RandomGreedy.forwardNeighbors H x)
    let base := fun x : X =>
      fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))
    let K := HostPartition.SamplingTest (P := P) X coord base
    let activeCard : K → ℕ
      | Sum.inl p => (B (color p)).card
      | Sum.inr z =>
          (FiniteDefect.commonNeighbors G z.2.1
            (B (color (part z.1)))).card
    ∀ z : K, (a : ℝ) ^ 6 / 2 ≤ (activeCard z : ℝ) := by
  dsimp only
  let B : Fin r → Finset (Fin N) := fun j =>
    PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D) G A Λ j
  have hU : ∀ j, (HostDirections.unionExcept A j).Nonempty := by
    intro j
    by_cases hj0 : j.1 = 0
    · let k : Fin r := ⟨1, hr⟩
      have hkj : k ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp [k, hj0] at hv
      have hk : (A k).Nonempty :=
        Finset.card_pos.mp (holdθ.trans_le (hAcard k))
      exact hk.mono (HostDirections.subset_unionExcept A hkj)
    · let k : Fin r := ⟨0, by omega⟩
      have hkj : k ≠ j := by
        intro h
        apply hj0
        exact (congrArg Fin.val h).symm
      have hk : (A k).Nonempty :=
        Finset.card_pos.mp (holdθ.trans_le (hAcard k))
      exact hk.mono (HostDirections.subset_unionExcept A hkj)
  have hbaseSubset : ∀ x (y : RandomGreedy.forwardNeighbors H x),
      B (color (part y)) ⊆ HostDirections.unionExcept A (color (part x)) := by
    intro x y
    have hyAdj : H.Adj x y := (Finset.mem_filter.mp y.property).2.1
    exact (PrunedHost.prunedLevels_subset
      (D := D) (θ := oldθ) (s := 4 * D) G A Λ (color (part y))).trans
      (HostDirections.subset_unionExcept A (hcolor hyAdj).symm)
  have hcommonM : ∀ x (g : RandomGreedy.forwardNeighbors H x → Fin N),
      g ∈ FiniteDefect.familyTuples
        (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))) →
      M < (FiniteDefect.commonNeighbors G g
        (A (color (part x)))).card := by
    intro x g hg
    have hdim : Fintype.card (RandomGreedy.forwardNeighbors H x) ≤ D := by
      simpa only [Fintype.card_coe] using hforward x
    exact PreparedHost.commonNeighbors_card_gt_of_all_direction G
      (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y)))
      (HostDirections.unionExcept A (color (part x))) (A (color (part x)))
      hN (hU (color (part x))) hdim (fun y => hbaseSubset x y)
      hM hMold hε (hmoment (color (part x))) hcommonNumeric g hg
  have hlarge : ∀ x (g : RandomGreedy.forwardNeighbors H x → Fin N),
      g ∈ FiniteDefect.familyTuples
        (fun y : RandomGreedy.forwardNeighbors H x => B (color (part y))) →
      2 * R < (FiniteDefect.commonNeighbors G g
        (A (color (part x)))).card := by
    intro x g hg
    exact hRM.trans (hcommonM x g hg)
  intro z
  rcases z with p | z
  · have hτB : τ ≤ (B (color p)).card := by
      simpa only [B] using hBcard (color p)
    change (a : ℝ) ^ 6 / 2 ≤ ((B (color p)).card : ℝ)
    have haτcast : (a : ℝ) ^ 6 ≤ (τ : ℝ) := by exact_mod_cast ha6τ
    have hτBcast : (τ : ℝ) ≤ ((B (color p)).card : ℝ) := by
      exact_mod_cast hτB
    linarith
  · have hhalf := PrunedHost.half_commonNeighbors_lt_prunedLevels
        (D := D) (θ := oldθ) (s := 4 * D) G A Λ
        (color (part z.1)) z.2.1 hbad (hlarge z.1 z.2.1 z.2.2)
    have hMcommon := hcommonM z.1 z.2.1 z.2.2
    change (a : ℝ) ^ 6 / 2 ≤
      ((FiniteDefect.commonNeighbors G z.2.1
        (B (color (part z.1)))).card : ℝ)
    have haMcast : (a : ℝ) ^ 6 ≤ (M : ℝ) := by exact_mod_cast ha6M
    have hMcast : (M : ℝ) <
        ((FiniteDefect.commonNeighbors G z.2.1
          (A (color (part z.1)))).card : ℝ) := by
      exact_mod_cast hMcommon
    have hhalf' :
        ((FiniteDefect.commonNeighbors G z.2.1
          (A (color (part z.1)))).card : ℝ) / 2 <
        ((FiniteDefect.commonNeighbors G z.2.1
          (B (color (part z.1)))).card : ℝ) := by
      simpa only [B] using hhalf
    linarith

/-- The three McDiarmid tails in the final application have total mass below
one.  This statement packages the target-part count, the active-set lower
bound, and the two mass estimates at the exact polynomial scale used in the
large-order theorem. -/
theorem target_failureSum_lt_one
    {n d N r D L Q T oldθ τ R M a C lam : ℕ} {ε μ : ℝ}
    (H : SimpleGraph (Fin n)) [LinearOrder (Fin n)] [DecidableRel H.Adj]
    (hd : 1 ≤ d) (hdeg : IsDegenerateAtMost H d)
    (layer : Fin n → Fin (n + 1)) (c : Fin n → Fin (d + 1))
    (hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (color : TargetParts.OccupiedPart layer c → Fin r)
    (A : Fin r → Finset (Fin N)) (Λ : ℕ → ℝ) (tail : Fin n → ℝ)
    (hr : 2 ≤ r) (hD : 0 < D) (hL16 : 16 ≤ L)
    (hL16D : 16 * D ≤ L) (hQ : 0 < Q) (hT : 2 ≤ T)
    (hC : 0 < C) (ha : 0 < a) (haScale : a = FinalTools.scale n)
    (hlam : 0 < lam) (hμ : 0 < μ)
    (hNdef : N = C * a ^ 8) (hτdef : τ = T * a ^ 8)
    (hΛdef : ∀ k, Λ k = if k = 0 then (a : ℝ)⁻¹ ^ 8
      else (lam : ℝ) * a ^ (8 * k - 5))
    (htailDef : ∀ x, tail x = μ / 2 *
      ∏ y : RandomGreedy.forwardNeighbors H x,
        (TargetWeights.mass L Q (TargetParts.part layer c y) * (τ : ℝ) / 2))
    (hnA : n ≤ a ^ 8) (hNpos : 1 ≤ N) (holdθ : 0 < oldθ)
    (hAcard : ∀ j, oldθ ≤ (A j).card)
    (hbad : (PrunedHost.allBadLevels (D := D) (θ := oldθ)
      (s := 4 * D) G A Λ).card ≤ R)
    (hM : 0 < M) (hMold : M < oldθ) (hRM : 2 * R < M)
    (hε : 0 ≤ ε)
    (hmoment : ∀ j, FiniteDefect.moment G oldθ (4 * D)
      (fun _ : Fin D => HostDirections.unionExcept A j) (A j) ≤ ε)
    (hcommonNumeric : (N : ℝ) ^ D * ε <
      ((oldθ : ℝ) / M) ^ (4 * D))
    (hcolor : ∀ ⦃x y⦄, H.Adj x y →
      color (TargetParts.part layer c x) ≠ color (TargetParts.part layer c y))
    (hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D)
    (hBcard : ∀ j, τ ≤
      (PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
        G A Λ j).card)
    (ha6M : a ^ 6 ≤ M) (ha6τ : a ^ 6 ≤ τ)
    (ha1 : (2 * (r : ℝ) + (C : ℝ) ^ D) *
      (a : ℝ) ^ (8 * D + 8) *
        Real.exp (-(1 / (4 * (Q : ℝ) ^ 2)) * a) < 1 / 3)
    (ha2 : 2 * (r : ℝ) * (a : ℝ) ^ (8 * D + 8) *
      Real.exp (-(1 / (4 * (Q : ℝ) ^ 2)) * a) < 1 / 3)
    (ha3 : 1 * (a : ℝ) ^ (8 * D + 8) *
      Real.exp (-(μ ^ 2 / (2 * (C : ℝ) * (Q : ℝ) ^ (2 * D) *
        ((lam : ℝ) ^ 2 + 1))) * a) < 1 / 3) :
    PrunedEmbedding.failureSum G H (TargetParts.part layer c) color
      (fun j => PrunedHost.prunedLevels
        (D := D) (θ := oldθ) (s := 4 * D) G A Λ j)
      (TargetWeights.mass L Q)
      (fun p => TargetWeights.mass L Q p * N) Λ tail < 1 := by
  classical
  let part : Fin n → TargetParts.OccupiedPart layer c :=
    TargetParts.part layer c
  let q : TargetParts.OccupiedPart layer c → ℝ := TargetWeights.mass L Q
  let B : Fin r → Finset (Fin N) := fun j =>
    PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D) G A Λ j
  let coord : Fin n → Type := fun x => ↑(RandomGreedy.forwardNeighbors H x)
  let base : ∀ x, coord x → Finset (Fin N) := fun x y => B (color (part y))
  let P := TargetParts.OccupiedPart layer c
  let K := HostPartition.SamplingTest (P := P) (Fin n) coord base
  let activeCard : K → ℕ
    | Sum.inl p => (B (color p)).card
    | Sum.inr z =>
        (FiniteDefect.commonNeighbors G z.2.1
          (B (color (part z.1)))).card
  let which : K → P
    | Sum.inl p => p
    | Sum.inr z => part z.1
  let powE := 8 * D + 8
  let c1 : ℝ := 1 / (4 * Q ^ 2)
  let c3 : ℝ := μ ^ 2 /
    (2 * C * Q ^ (2 * D) * (lam ^ 2 + 1))
  have hpartSurj : Function.Surjective part := by
    intro p
    obtain ⟨x, hx⟩ := p.property
    refine ⟨x, Subtype.ext ?_⟩
    exact hx
  have hPcardRaw : Fintype.card P ≤ n := by
    simpa [P] using Fintype.card_le_of_surjective part hpartSurj
  have haPowMono : a ^ 8 ≤ a ^ powE := by
    exact Nat.pow_le_pow_right (show 1 ≤ a from ha) (by dsimp [powE]; omega)
  have hPcardNat : Fintype.card P ≤ 2 * r * a ^ powE := by
    calc
      Fintype.card P ≤ n := hPcardRaw
      _ ≤ a ^ 8 := hnA
      _ ≤ a ^ powE := haPowMono
      _ ≤ 2 * r * a ^ powE := Nat.le_mul_of_pos_left _ (by omega)
  have hXcardNat : n ≤ a ^ powE := hnA.trans haPowMono
  have hcoord : ∀ x, Fintype.card (coord x) ≤ D := by
    intro x
    simpa only [coord, Fintype.card_coe] using hforward x
  have hKraw : Fintype.card K ≤ Fintype.card P + n * N ^ D := by
    dsimp [K]
    simpa [P] using FinalTools.card_samplingTest_le (P := P)
      coord base hNpos hcoord
  have hND : N ^ D = C ^ D * a ^ (8 * D) := by
    rw [hNdef, mul_pow, ← pow_mul]
  have hnND : n * N ^ D ≤ C ^ D * a ^ powE := by
    calc
      n * N ^ D ≤ a ^ 8 * N ^ D := Nat.mul_le_mul_right _ hnA
      _ = a ^ 8 * (C ^ D * a ^ (8 * D)) := by rw [hND]
      _ = C ^ D * a ^ powE := by
        dsimp [powE]
        rw [show 8 * D + 8 = 8 + 8 * D by omega, pow_add]
        ring
  have hKcardNat : Fintype.card K ≤ (2 * r + C ^ D) * a ^ powE := by
    calc
      Fintype.card K ≤ Fintype.card P + n * N ^ D := hKraw
      _ ≤ 2 * r * a ^ powE + C ^ D * a ^ powE :=
        Nat.add_le_add hPcardNat hnND
      _ = (2 * r + C ^ D) * a ^ powE := by ring
  have hactive : ∀ z : K, (a : ℝ) ^ 6 / 2 ≤ (activeCard z : ℝ) := by
    have hz := activeCard_lower_bound
      (X := Fin n) (P := P) (N := N) (r := r) (D := D)
      (oldθ := oldθ) (τ := τ) (R := R) (M := M) (a := a)
      G H part color A Λ hr hNpos holdθ hAcard hbad hM hMold hRM
      hε hmoment hcommonNumeric hcolor hforward hBcard ha6M ha6τ
    intro z
    convert hz z using 1
    cases z <;> simp [activeCard, B]
  have hmassPart : ∀ p : P,
      (1 : ℝ) ≤ (Q : ℝ) ^ 2 * a * (q p) ^ 2 := by
    intro p
    have hm := FinalTools.mass_sq_mul_scale_ge
      H hd hdeg layer c hlayer hL16 hQ p
    rw [← haScale] at hm
    simpa only [q] using hm
  have hKexp : ∀ z : K, c1 * a ≤
      2 * (q (which z) * (activeCard z : ℝ) / 2) ^ 2 /
        (activeCard z : ℝ) := by
    intro z
    have hz := FinalTools.active_exp_ge hQ ha
      (TargetWeights.mass_pos hQ (which z))
      (hmassPart (which z)) (hactive z)
    simpa only [c1] using hz
  have hNscaleNat : a ^ 8 ≤ N := by
    rw [hNdef]
    exact Nat.le_mul_of_pos_left _ hC
  have hNscale : (a : ℝ) ^ 8 ≤ (N : ℝ) := by exact_mod_cast hNscaleNat
  have hPexp : ∀ p : P, c1 * a ≤
      2 * (q p * (N : ℝ)) ^ 2 / (N : ℝ) := by
    intro p
    have hp := FinalTools.size_exp_ge hQ ha
      (TargetWeights.mass_pos hQ p) (hmassPart p) hNscale
    simpa only [c1] using hp
  have hXexp : ∀ x : Fin n, c3 * a ≤
      2 * (tail x) ^ 2 /
        ∑ _i : Fin N,
          (Λ (Fintype.card (RandomGreedy.forwardNeighbors H x))) ^ 2 := by
    intro x
    let I := RandomGreedy.forwardNeighbors H x
    let k := Fintype.card I
    let qprod : ℝ := ∏ y : I, q (part y)
    have hk : k ≤ D := by
      simpa only [k, I, Fintype.card_coe] using hforward x
    have hqprod : 0 < qprod := by
      dsimp [qprod]
      exact Finset.prod_pos fun y _ => TargetWeights.mass_pos hQ (part y)
    have hmass : (1 : ℝ) ≤ (Q : ℝ) ^ (2 * D) * a * qprod ^ 2 := by
      have hm := FinalTools.prod_mass_sq_mul_scale_ge
        (I := I) H hd hdeg layer c hlayer hD hk hL16D hQ
          (fun y : I => part y)
      rw [← haScale] at hm
      simpa only [qprod, q] using hm
    have htailEq : tail x = μ / 2 * qprod * ((τ : ℝ) / 2) ^ k := by
      rw [htailDef x]
      dsimp [qprod, q, part, k, I]
      simp_rw [show ∀ y : RandomGreedy.forwardNeighbors H x,
        TargetWeights.mass L Q (TargetParts.part layer c y) * (τ : ℝ) / 2 =
          TargetWeights.mass L Q (TargetParts.part layer c y) * ((τ : ℝ) / 2) by
            intro y
            ring]
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Fintype.card_coe, Finset.card_attach]
      ring
    have hdenEq : (∑ _i : Fin N, (Λ k) ^ 2) =
        (N : ℝ) * (Λ k) ^ 2 := by simp
    have ht := FinalTools.tail_exp_ge hk hC hT hQ ha hlam hμ hqprod hmass
    change c3 * (a : ℝ) ≤ 2 * (tail x) ^ 2 / ∑ _i : Fin N, (Λ k) ^ 2
    rw [htailEq, hdenEq, hΛdef k]
    simpa only [c3, hNdef, hτdef] using ht
  have hKcardReal : (Fintype.card K : ℝ) ≤
      (2 * (r : ℝ) + (C : ℝ) ^ D) * (a : ℝ) ^ powE := by
    exact_mod_cast hKcardNat
  have hPcardReal : (Fintype.card P : ℝ) ≤
      2 * (r : ℝ) * (a : ℝ) ^ powE := by
    exact_mod_cast hPcardNat
  have hXcardReal : (Fintype.card (Fin n) : ℝ) ≤
      1 * (a : ℝ) ^ powE := by
    norm_num
    exact_mod_cast hXcardNat
  have hthree := FinalTools.three_exp_sums_lt_one
    (K := K) (P := P) (X := Fin n)
    (fun z => 2 * (q (which z) * (activeCard z : ℝ) / 2) ^ 2 /
      (activeCard z : ℝ))
    (fun p => 2 * (q p * (N : ℝ)) ^ 2 / (N : ℝ))
    (fun x => 2 * (tail x) ^ 2 /
      ∑ _i : Fin N,
        (Λ (Fintype.card (RandomGreedy.forwardNeighbors H x))) ^ 2)
    (a := a) (pow := powE) (c1 := c1) (c3 := c3)
    (A1 := 2 * (r : ℝ) + (C : ℝ) ^ D) (A2 := 2 * (r : ℝ)) (A3 := 1)
    hKcardReal hPcardReal hXcardReal hKexp hPexp hXexp
    (by simpa only [powE, c1] using ha1)
    (by simpa only [powE, c1] using ha2)
    (by simpa only [powE, c3] using ha3)
  simpa [PrunedEmbedding.failureSum, B, coord, base, K, activeCard,
    which, P, part, q, neg_div, neg_mul] using hthree

end
end FailureEstimate
end

/-! ### Upstream module `ErdosProblems/Erdos163/Conclusion.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 163: passage from Lee's large-order theorem to all orders

The deep argument naturally gives a linear bound only above a threshold.
This file proves, with no asymptotic notation, that finite Ramsey theory
absorbs all smaller target orders into the same constant.
-/

open _root_.Finset

/-- Qualitative form of the large-order conclusion supplied by Lee's proof. -/
def LargeOrderDegenerateRamsey : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ C n₀ : ℕ, 1 ≤ C ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ H : SimpleGraph (Fin n),
        IsDegenerateAtMost H d → RamseyFor H (C * n)

theorem ramseyFor_zero (H : SimpleGraph (Fin 0)) : RamseyFor H 0 := by
  intro G
  left
  exact ⟨{
    toFun := id
    injective' := Function.injective_id
    map_adj' := fun {x _} _ => Fin.elim0 x
  }⟩

/-- The finite exceptional orders can be absorbed into one multiplicative constant. -/
theorem erdos_163_of_large_order (hlarge : LargeOrderDegenerateRamsey) :
    ∀ d : ℕ, 1 ≤ d →
      ∃ C : ℕ, 1 ≤ C ∧
        ∀ n : ℕ, ∀ H : SimpleGraph (Fin n),
          IsDegenerateAtMost H d → RamseyFor H (C * n) := by
  intro d hd
  obtain ⟨C₀, n₀, hC₀, hlarge_d⟩ := hlarge d hd
  let S : ℕ := (range n₀).sup fun n => Ramsey.ramseyNumber n n
  let C := max C₀ S
  refine ⟨C, hC₀.trans (le_max_left _ _), ?_⟩
  intro n H hdeg
  by_cases hnlarge : n₀ ≤ n
  · have hC₀C : C₀ ≤ C := le_max_left _ _
    have hbase := hlarge_d n hnlarge H hdeg
    intro G
    let f : Fin (C₀ * n) ↪ Fin (C * n) :=
      Fin.castLEEmb (Nat.mul_le_mul_right n hC₀C)
    rcases hbase (G.comap f) with hred | hblue
    · left
      rcases hred with ⟨e⟩
      exact ⟨{
        toFun := f ∘ e
        injective' := f.injective.comp e.injective'
        map_adj' := fun {_ _} h => by
          exact e.map_adj' h
      }⟩
    · right
      rcases hblue with ⟨e⟩
      exact ⟨{
        toFun := f ∘ e
        injective' := f.injective.comp e.injective'
        map_adj' := fun {_ _} h => by
          simpa [SimpleGraph.compl_adj] using e.map_adj' h
      }⟩
  · have hnsmall : n < n₀ := Nat.lt_of_not_ge hnlarge
    by_cases hnzero : n = 0
    · subst n
      simpa using ramseyFor_zero H
    · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hnzero
      have hRS : Ramsey.ramseyNumber n n ≤ S := by
        exact Finset.le_sup (f := fun m => Ramsey.ramseyNumber m m)
          (Finset.mem_range.mpr hnsmall)
      have hSC : S ≤ C := le_max_right _ _
      have hCn : C ≤ C * n := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left C hnpos
      have hRN : Ramsey.ramseyNumber n n ≤ C * n := hRS.trans (hSC.trans hCn)
      exact ramseyFor_of_ramseyProperty H
        (Ramsey.ramseyProperty_mono_vertices hRN (Ramsey.ramseyNumber_spec n n))

end

/-! ### Upstream module `ErdosProblems/Erdos163/LargeOrder.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The large-order Burr--Erdős theorem

This is the final quantitative assembly.  The eighth-root scale converts all
fractional powers in Lee's argument to natural powers.  The only use of
limits is the elementary fact that a fixed polynomial times `exp (-c a)`
tends to zero.
-/

open _root_.Finset

noncomputable section

structure HostNumericalPackage (r D Q L T : ℕ) where
  C : ℕ
  ε : ℝ
  hC : 0 < C
  hTC : 2 * T ≤ C
  hε : 0 < ε
  hεsmall : ε ≤ (1 : ℝ)⁻¹
  hεC : ε * (C : ℝ) ^ D ≤ ((2 * T : ℕ) : ℝ) ^ D * (1 : ℝ)⁻¹
  hstrong : ε * (C : ℝ) ^ (6 * D + 10) ≤ 1
  hhost : ∀ (m : ℕ), 0 < m →
    ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = C * m →
      ∀ (G : SimpleGraph α) [DecidableRel G.Adj],
        ∃ c A,
          (∀ j : Fin r, 2 * T * m ≤ (A j).card) ∧
          ∀ j : Fin r, FiniteDefect.moment (HostNested.colorGraph G c)
            (2 * T * m) (4 * D) (fun _ : Fin D => HostDirections.unionExcept A j)
              (A j) ≤ ε
  hC1 : 1 ≤ C
  hCtwo : 2 ≤ C
  hLC : L ≤ C
  hQC : Q ≤ C
  hDC : D ≤ C
  h256C : 256 ≤ C
  hγ : (1 : ℝ) ≤ 16 * (C + 1)
  hBcoef : 0 < 2 * RandomGreedy.branchCoefficient (2 * (16 * (C + 1))) D
  hμ : 0 < 1 / (64 * Q * L *
    (2 * RandomGreedy.branchCoefficient (2 * (16 * (C + 1))) D))
  hBbound : 2 * RandomGreedy.branchCoefficient (2 * (16 * (C + 1))) D ≤
    (C : ℝ) ^ (4 * D + 3)
  hdenBound : (256 : ℝ) * Q * L *
    (2 * RandomGreedy.branchCoefficient (2 * (16 * (C + 1))) D) ≤
      (C : ℝ) ^ (4 * D + 6)
  hmainSmall : 4 * ε * (C : ℝ) ^ D ≤
    1 / (64 * Q * L *
      (2 * RandomGreedy.branchCoefficient (2 * (16 * (C + 1))) D))

theorem exists_hostNumericalPackage (d : ℕ) (hd : 1 ≤ d) :
    Nonempty (HostNumericalPackage (d + 1) (4 * d)
      (8 * (d + 1) * (16 * (4 * d))) (16 * (4 * d))
      (8 * (8 * (d + 1) * (16 * (4 * d))))) := by
  let D := 4 * d
  let r := d + 1
  let L := 16 * D
  let Q := 8 * r * L
  let T := 8 * Q
  have hD : 0 < D := by dsimp [D]; omega
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨C, ε, hC, hTC, hε, hεsmall, hεC, hstrong, hhost⟩ :=
    HostDirectionLinear.exists_all_directions_linear
      r D (4 * D) (2 * T) 1 hr hD (by positivity) (by omega)
  let γ : ℝ := 16 * (C + 1)
  let Bcoef : ℝ := 2 * RandomGreedy.branchCoefficient (2 * γ) D
  let μ : ℝ := 1 / (64 * Q * L * Bcoef)
  have hC1 : 1 ≤ C := hC
  have hCtwo : 2 ≤ C := by
    have hQT : 2 ≤ 2 * T := by omega
    exact hQT.trans hTC
  have hLC : L ≤ C := by
    exact (by dsimp [T, Q]; nlinarith : L ≤ 2 * T).trans hTC
  have hQC : Q ≤ C := by
    exact (by dsimp [T]; omega : Q ≤ 2 * T).trans hTC
  have hDC : D ≤ C := by
    exact (by dsimp [L]; omega : D ≤ L).trans hLC
  have h256C : 256 ≤ C := by
    have : 256 ≤ 2 * T := by
      dsimp [T, Q, r, L, D]
      nlinarith
    exact this.trans hTC
  have hγ : 1 ≤ γ := by
    dsimp [γ]
    have : (0 : ℝ) ≤ C := by positivity
    nlinarith
  have hBcoef : 0 < Bcoef := by
    dsimp [Bcoef, RandomGreedy.branchCoefficient]
    positivity
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hBbound : Bcoef ≤ (C : ℝ) ^ (4 * D + 3) := by
    have h2γ : 2 * γ ≤ (C : ℝ) ^ 2 := by
      dsimp [γ]
      have h64 : (64 : ℝ) ≤ C := by exact_mod_cast h256C.trans' (by omega)
      have hC0 : (0 : ℝ) ≤ C := by positivity
      nlinarith
    have hpow : (2 * γ) ^ D ≤ (C : ℝ) ^ (2 * D) := by
      calc
        (2 * γ) ^ D ≤ ((C : ℝ) ^ 2) ^ D :=
          pow_le_pow_left₀ (by positivity) h2γ D
        _ = (C : ℝ) ^ (2 * D) := by rw [← pow_mul]
    have hmul : (D : ℝ) * (2 * γ) ^ D ≤ (C : ℝ) ^ (2 * D + 1) := by
      calc
        (D : ℝ) * (2 * γ) ^ D ≤ C * C ^ (2 * D) := by
          exact mul_le_mul (by exact_mod_cast hDC) hpow (by positivity) (by positivity)
        _ = (C : ℝ) ^ (2 * D + 1) := by rw [pow_succ]; ring
    have hsq : ((D : ℝ) * (2 * γ) ^ D) ^ 2 ≤
        (C : ℝ) ^ (4 * D + 2) := by
      calc
        ((D : ℝ) * (2 * γ) ^ D) ^ 2 ≤
            ((C : ℝ) ^ (2 * D + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmul 2
        _ = (C : ℝ) ^ (4 * D + 2) := by rw [← pow_mul]; congr 1; omega
    have hBeq : Bcoef = ((D : ℝ) * (2 * γ) ^ D) ^ 2 + 1 := by
      dsimp [Bcoef, RandomGreedy.branchCoefficient]
      ring
    have hpowOne : (1 : ℝ) ≤ C ^ (4 * D + 2) := one_le_pow₀ (by exact_mod_cast hC1)
    rw [hBeq]
    calc
      ((D : ℝ) * (2 * γ) ^ D) ^ 2 + 1 ≤
          2 * C ^ (4 * D + 2) := by linarith
      _ ≤ C * C ^ (4 * D + 2) := by gcongr; exact_mod_cast hCtwo
      _ = C ^ (4 * D + 3) := by rw [pow_succ]; ring
  have hdenBound : (256 : ℝ) * Q * L * Bcoef ≤
      (C : ℝ) ^ (4 * D + 6) := by
    calc
      (256 : ℝ) * Q * L * Bcoef ≤
          C * C * C * C ^ (4 * D + 3) := by
        gcongr; exact_mod_cast (show 256 ≤ C from h256C)
      _ = C ^ (4 * D + 6) := by
        rw [show 4 * D + 6 = (4 * D + 3) + 3 by omega, pow_add]
        ring
  have hmainSmall : 4 * ε * (C : ℝ) ^ D ≤ μ := by
    have hCpowMono : (C : ℝ) ^ (5 * D + 6) ≤ C ^ (6 * D + 10) :=
      pow_le_pow_right₀ (by exact_mod_cast hC1) (by omega)
    have hprod : 4 * ε * C ^ D * (64 * Q * L * Bcoef) ≤ 1 := by
      calc
        4 * ε * C ^ D * (64 * Q * L * Bcoef) =
            ε * C ^ D * (256 * Q * L * Bcoef) := by ring
        _ ≤ ε * C ^ D * C ^ (4 * D + 6) := by gcongr
        _ = ε * C ^ (5 * D + 6) := by
          rw [show 5 * D + 6 = D + (4 * D + 6) by omega, pow_add]
          ring
        _ ≤ ε * C ^ (6 * D + 10) := by gcongr
        _ ≤ 1 := hstrong
    dsimp [μ]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * Q * L * Bcoef)).2
      (by simpa [mul_assoc] using hprod)
  change Nonempty (HostNumericalPackage r D Q L T)
  have hεsmall' : ε ≤ (1 : ℝ)⁻¹ := by
    simpa only [Nat.cast_one] using hεsmall
  have hεC' : ε * (C : ℝ) ^ D ≤
      ((2 * T : ℕ) : ℝ) ^ D * (1 : ℝ)⁻¹ := by
    simpa only [Nat.cast_one] using hεC
  exact ⟨⟨C, ε, hC, hTC, hε, hεsmall', hεC', hstrong, hhost,
    hC1, hCtwo, hLC, hQC, hDC, h256C, hγ, hBcoef, hμ, hBbound,
    hdenBound, hmainSmall⟩⟩

theorem largeOrderDegenerateRamsey : LargeOrderDegenerateRamsey := by
  intro d hd
  let D := 4 * d
  let r := d + 1
  let L := 16 * D
  let Q := 8 * r * L
  let T := 8 * Q
  have hD : 0 < D := by dsimp [D]; omega
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hL16 : 16 * D ≤ L := by rfl
  have hL : 2 ≤ L := by dsimp [L, D]; omega
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let hp := (exists_hostNumericalPackage d hd).some
  change HostNumericalPackage r D Q L T at hp
  rcases hp with ⟨C, ε, hC, hTC, hε, hεsmall, hεC, hstrong, hhost,
    hC1, hCtwo, hLC, hQC, hDC, h256C, hγ, hBcoef, hμ, hBbound,
    hdenBound, hmainSmall⟩
  let γ : ℝ := 16 * (C + 1)
  let Bcoef : ℝ := 2 * RandomGreedy.branchCoefficient (2 * γ) D
  let μ : ℝ := 1 / (64 * Q * L * Bcoef)
  let Rcoef := (D + 1) * r
  let lam := D * C ^ D + 1
  let c₁ : ℝ := 1 / (4 * Q ^ 2)
  let c₃ : ℝ := μ ^ 2 / (2 * C * Q ^ (2 * D) * (lam ^ 2 + 1))
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  let polyK : ℝ := 2 * r + C ^ D
  obtain ⟨a₁, ha₁⟩ := FinalTools.eventually_const_mul_pow_mul_exp_neg_lt
    polyK (8 * D + 8) (by dsimp [polyK]; positivity) hc₁ (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨a₂, ha₂⟩ := FinalTools.eventually_const_mul_pow_mul_exp_neg_lt
    (2 * r) (8 * D + 8) (by positivity) hc₁ (by norm_num : (0 : ℝ) < 1 / 3)
  obtain ⟨a₃, ha₃⟩ := FinalTools.eventually_const_mul_pow_mul_exp_neg_lt
    1 (8 * D + 8) (by norm_num) hc₃ (by norm_num : (0 : ℝ) < 1 / 3)
  let diagK : ℝ :=
    16 * D ^ 4 * C ^ (2 * D) * Q ^ (2 * D) * 2 ^ (2 * D) / μ ^ 2
  let a₄ := Nat.ceil diagK + 1
  let abase := max (2 * Rcoef + 1) (max C (max lam a₄))
  let a₀ := max abase (max a₁ (max a₂ a₃))
  let n₀ := a₀ ^ 8 + 1
  refine ⟨256 * C, n₀, by omega, ?_⟩
  intro n hn H hdeg
  have hnpos : 0 < n := by dsimp [n₀] at hn; omega
  let a := FinalTools.scale n
  have ha : a₀ ≤ a := by
    have hpow : a₀ ^ 8 < n := by dsimp [n₀] at hn; omega
    exact (FinalTools.scale_ge_of_pow_lt hpow).le
  have habase : abase ≤ a := (le_max_left _ _).trans ha
  have ha₁' : a₁ ≤ a := (le_max_left _ _).trans (le_max_right _ _ |>.trans ha)
  have ha₂' : a₂ ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _ |>.trans ha))
  have ha₃' : a₃ ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _ |>.trans ha))
  have hRcoefA : 2 * Rcoef < a := by
    have := (le_max_left (2 * Rcoef + 1) (max C (max lam a₄))).trans habase
    omega
  have hCa : C ≤ a :=
    (le_max_left C (max lam a₄)).trans
      ((le_max_right (2 * Rcoef + 1) _).trans habase)
  have hlama : lam ≤ a :=
    (le_max_left lam a₄).trans ((le_max_right C _).trans
      ((le_max_right (2 * Rcoef + 1) _).trans habase))
  have ha₄a : a₄ ≤ a :=
    (le_max_right lam a₄).trans ((le_max_right C _).trans
      ((le_max_right (2 * Rcoef + 1) _).trans habase))
  have hapos : 0 < a := FinalTools.scale_pos n
  have hnA : n ≤ a ^ 8 := FinalTools.le_scale_pow n
  have hAlinear : a ^ 8 ≤ 256 * n := FinalTools.scale_pow_le hnpos
  let N := C * a ^ 8
  let oldθ := 2 * T * a ^ 8
  let τ := T * a ^ 8
  have hmpos : 0 < a ^ 8 := pow_pos hapos 8
  let f : Fin N ↪ Fin (256 * C * n) :=
    Fin.castLEEmb (by dsimp [N]; nlinarith [Nat.mul_le_mul_left C hAlinear])
  intro Gbig
  let : DecidableRel Gbig.Adj := Classical.decRel _
  let G : SimpleGraph (Fin N) := Gbig.comap f
  let : DecidableRel G.Adj := fun x y => inferInstance
  have hNcard : Fintype.card (Fin N) = C * a ^ 8 := by simp [N]
  obtain ⟨hostColor, A, hAcard, hAmoment⟩ :=
    hhost (a ^ 8) hmpos (Fin N) hNcard G
  have hAcard' : ∀ j, oldθ ≤ (A j).card := by simpa [oldθ] using hAcard
  have hAmoment' : ∀ j, FiniteDefect.moment
      (HostNested.colorGraph G hostColor) oldθ (4 * D)
      (fun _ : Fin D => HostDirections.unionExcept A j) (A j) ≤ ε := by
    simpa [oldθ] using hAmoment
  let Gc := HostNested.colorGraph G hostColor
  let : DecidableRel Gc.Adj := HostNested.colorGraph_decidableAdj G hostColor
  -- The remaining hypotheses are target-dependent but all numerical bounds
  -- are uniform in `H` and `n`.
  classical
  let layer : Fin n → Fin (n + 1) := fun x =>
    ⟨Decomposition.layerIndex H d x, by
      have hx := Decomposition.layerIndex_le_card H hd hdeg x
      simpa using Nat.lt_succ_of_le hx⟩
  have hlayer : ∀ x, (layer x).1 = Decomposition.layerIndex H d x := fun _ => rfl
  let col : H.Coloring (Fin (d + 1)) := (colorable_succ H d hdeg).some
  let c : Fin n → Fin (d + 1) := col
  have hcproper : ∀ x y, H.Adj x y → c x ≠ c y := by
    intro x y hxy
    exact col.map_rel hxy
  let P := TargetParts.OccupiedPart layer c
  let part : Fin n → P := TargetParts.part layer c
  let color : P → Fin r := fun p =>
    ⟨(TargetParts.colorOf p).1, by simpa [r] using (TargetParts.colorOf p).2⟩
  let q : P → ℝ := TargetWeights.mass L Q
  let threshold : P → ℕ := TargetWeights.threshold L Q τ
  let := TargetParts.vertexOrder layer c
  let R₀ := a ^ 5
  let R := Rcoef * R₀
  let M := a ^ 6
  let Λ : ℕ → ℝ := fun k => if k = 0 then (a : ℝ)⁻¹ ^ 8
    else (lam : ℝ) * a ^ (8 * k - 5)
  let meanBound : Fin n → ℝ := fun x =>
    let k := Fintype.card (RandomGreedy.forwardNeighbors H x)
    (∏ y : RandomGreedy.forwardNeighbors H x, q (part y)) *
        ((N : ℝ) ^ k * ε) +
      (k : ℝ) ^ 2 * ((N : ℝ) ^ (k - 1) * ε)
  let tail : Fin n → ℝ := fun x =>
    μ / 2 * ∏ y : RandomGreedy.forwardNeighbors H x,
      (q (part y) * (τ : ℝ) / 2)
  let sizeTail : P → ℝ := fun p => q p * N
  have hbad : (PrunedHost.allBadLevels (D := D) (θ := oldθ)
      (s := 4 * D) Gc A Λ).card ≤ R := by
    have hb0 : (PrunedHost.allBadLevels (D := D) (θ := oldθ)
        (s := 4 * D) Gc A Λ).card ≤ (D + 1) * r * R₀ := by
      apply PrunedHost.allBadLevels_card_le Gc A Λ
      · intro j
        by_cases hj : j.1 = 0
        · let k : Fin r := ⟨1, hr⟩
          exact (Finset.card_pos.mp ((by positivity : 0 < oldθ).trans_le (hAcard' k))).mono
            (HostDirections.subset_unionExcept A (by
              intro h
              simpa [k, hj] using congrArg Fin.val h))
        · let k : Fin r := ⟨0, by omega⟩
          exact (Finset.card_pos.mp ((by positivity : 0 < oldθ).trans_le (hAcard' k))).mono
            (HostDirections.subset_unionExcept A (by
              intro h
              apply hj
              exact (congrArg Fin.val h).symm))
      · exact hε.le
      · intro k hk
        dsimp [Λ]
        split_ifs <;> positivity
      · exact hAmoment'
      · intro k hk
        by_cases hk0 : k = 0
        · subst k
          simp only [CharP.cast_eq_zero, pow_zero, one_mul, zero_mul, Nat.cast_add, Nat.cast_one]
          positivity
        · rw [show Λ k = (lam : ℝ) * a ^ (8 * k - 5) by simp [Λ, hk0]]
          have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          have hkD : k ≤ D := hk
          have hCk : C ^ k ≤ C ^ D := Nat.pow_le_pow_right hC1 hkD
          have hcoeff : (k : ℝ) * (C : ℝ) ^ k * ε < lam := by
            have hεone : ε ≤ 1 := hεsmall.trans (by norm_num)
            have hnat : k * C ^ k ≤ D * C ^ D := Nat.mul_le_mul hkD hCk
            have hlt : (k : ℝ) * C ^ k * ε < D * C ^ D + 1 := by
              calc
                (k : ℝ) * C ^ k * ε ≤ k * C ^ k * 1 := by gcongr
                _ ≤ D * C ^ D := by simpa using (by exact_mod_cast hnat :
                  (k : ℝ) * C ^ k ≤ D * C ^ D)
                _ < D * C ^ D + 1 := by linarith
            simpa [lam] using hlt
          dsimp [N, R₀]
          push_cast
          have hsplit : (a : ℝ) ^ (8 * k) = a ^ 5 * a ^ (8 * k - 5) := by
            rw [← pow_add]
            congr 1
            omega
          calc
            (k : ℝ) * (((C : ℝ) * a ^ 8) ^ k * ε) =
                ((k : ℝ) * C ^ k * ε) * a ^ (8 * k) := by
              rw [mul_pow, ← pow_mul]
              ring
            _ < (lam : ℝ) * a ^ (8 * k) :=
              mul_lt_mul_of_pos_right hcoeff (by positivity)
            _ = (lam : ℝ) * (a ^ 5 * a ^ (8 * k - 5)) := by rw [hsplit]
            _ ≤ (a ^ 5 + 1) * ((lam : ℝ) * a ^ (8 * k - 5)) := by
              have hz : (0 : ℝ) ≤ (lam : ℝ) * a ^ (8 * k - 5) := by positivity
              nlinarith
    simpa [R, Rcoef, R₀, Nat.mul_assoc] using hb0
  have holdθ : 0 < oldθ := by dsimp [oldθ]; positivity
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  have hτold : (τ : ℝ) ≤ (oldθ : ℝ) / 2 := by
    dsimp [τ, oldθ]
    push_cast
    ring_nf
    exact le_rfl
  have hRleτ : R ≤ τ := by
    have hRa : Rcoef ≤ a := by omega
    calc
      R = Rcoef * a ^ 5 := by rfl
      _ ≤ a * a ^ 5 := Nat.mul_le_mul_right _ hRa
      _ = a ^ 6 := by ring
      _ ≤ T * a ^ 8 := by
        have ha1 : 1 ≤ a := hapos
        have hp : a ^ 6 ≤ a ^ 8 := Nat.pow_le_pow_right ha1 (by omega)
        exact hp.trans (Nat.le_mul_of_pos_left _ hT)
      _ = τ := rfl
  have hτR : τ + R ≤ oldθ := by
    have : τ + R ≤ τ + τ := Nat.add_le_add_left hRleτ τ
    calc
      τ + R ≤ τ + τ := this
      _ = oldθ := by simp [τ, oldθ, two_mul, Nat.mul_assoc]
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMold : M < oldθ := by
    have ha1 : 1 ≤ a := hapos
    have hp : a ^ 6 ≤ a ^ 8 := Nat.pow_le_pow_right ha1 (by omega)
    have hfac : 1 < 2 * T := by omega
    have hstrict : a ^ 8 < (2 * T) * a ^ 8 := by
      simpa using Nat.mul_lt_mul_of_pos_right hfac hmpos
    have hpM : M ≤ a ^ 8 := by simpa [M] using hp
    have hstrictOld : a ^ 8 < oldθ := by simpa [oldθ] using hstrict
    exact hpM.trans_lt hstrictOld
  have hRM : 2 * R < M := by
    dsimp [R, Rcoef, R₀, M]
    calc
      2 * (Rcoef * a ^ 5) = (2 * Rcoef) * a ^ 5 := by ring
      _ < a * a ^ 5 := Nat.mul_lt_mul_of_pos_right hRcoefA (pow_pos hapos 5)
      _ = a ^ 6 := by ring
  have hNpos : 1 ≤ N := by
    have : 0 < N := by dsimp [N]; exact Nat.mul_pos hC hmpos
    omega
  have hcommonNumeric : (N : ℝ) ^ D * ε <
      ((oldθ : ℝ) / M) ^ (4 * D) := by
    have hbase : ((2 * T : ℕ) : ℝ) ^ D < ((2 * T : ℕ) : ℝ) ^ (4 * D) := by
      apply pow_lt_pow_right₀ (by exact_mod_cast (show 1 < 2 * T by omega))
      omega
    have ha8D : (0 : ℝ) < (a : ℝ) ^ (8 * D) := by positivity
    have hlhs : (N : ℝ) ^ D * ε ≤
        ((2 * T : ℕ) : ℝ) ^ D * a ^ (8 * D) := by
      calc
        (N : ℝ) ^ D * ε = (ε * C ^ D) * a ^ (8 * D) := by
          dsimp [N]
          push_cast
          rw [mul_pow, ← pow_mul]
          ring
        _ ≤ ((2 * T : ℕ) : ℝ) ^ D * a ^ (8 * D) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [Nat.cast_one, inv_one, mul_one] using hεC
    have hstrict : ((2 * T : ℕ) : ℝ) ^ D * a ^ (8 * D) <
        ((2 * T : ℕ) : ℝ) ^ (4 * D) * a ^ (8 * D) :=
      mul_lt_mul_of_pos_right hbase ha8D
    calc
      (N : ℝ) ^ D * ε ≤ _ := hlhs
      _ < ((2 * T : ℕ) : ℝ) ^ (4 * D) * a ^ (8 * D) := hstrict
      _ = ((oldθ : ℝ) / M) ^ (4 * D) := by
        dsimp [oldθ, M]
        push_cast
        have haR : (a : ℝ) ≠ 0 := by positivity
        have hratio : (2 * (T : ℝ) * a ^ 8) / a ^ 6 =
            2 * T * a ^ 2 := by
          field_simp
        rw [hratio]
        calc
          (2 * (T : ℝ)) ^ (4 * D) * a ^ (8 * D) =
              (2 * T) ^ (4 * D) * (a ^ 2) ^ (4 * D) := by
            congr 1
            rw [← pow_mul]
            congr 1
            omega
          _ = ((2 * T) * a ^ 2) ^ (4 * D) :=
            (mul_pow (2 * (T : ℝ)) (a ^ 2) (4 * D)).symm
  have hpart : ∀ x y, H.Adj x y → part x ≠ part y := by
    intro x y hxy
    exact TargetParts.part_ne_of_color_ne layer c (hcproper x y hxy)
  have horder : ∀ x y, H.Adj x y →
      (@LT.lt (Fin n) (TargetParts.vertexOrder layer c).toLT x y ↔
        part x < part y) := by
    intro x y hxy
    simpa [part] using TargetParts.vertex_lt_iff_part_lt_of_ne layer c
      (TargetParts.part_ne_of_color_ne layer c (hcproper x y hxy))
  have hcolor : ∀ x y, H.Adj x y → color (part x) ≠ color (part y) := by
    intro x y hxy heq
    have hv := congrArg Fin.val heq
    apply hcproper x y hxy
    apply Fin.ext
    simpa [color, part, c] using hv
  have hforward : ∀ x, (RandomGreedy.forwardNeighbors H x).card ≤ D := by
    intro x
    simpa [D] using TargetParts.forwardNeighbors_card_le
      H hd hdeg layer c hcproper hlayer x
  have hτlarge : 8 * Q * n ≤ τ := by
    change 8 * Q * n ≤ 8 * Q * a ^ 8
    exact Nat.mul_le_mul_left (8 * Q) hnA
  have hthreshold : ∀ p, 0 < threshold p := by
    intro p
    exact TargetWeights.threshold_pos H hd hdeg layer c hlayer
      (by omega : 0 < L) hQ hτlarge p
  have hpartSize : ∀ x, 2 * (RandomGreedy.partVertices part x).card ≤
      threshold (part x) := by
    intro x
    exact TargetWeights.twice_partVertices_le_threshold H hd hdeg layer c hlayer
      (by omega : 0 < L) hQ hτlarge x
  have hqpos : ∀ p, 0 < q p := fun p => TargetWeights.mass_pos hQ p
  have hqsum : ∑ p, q p ≤ 1 := by
    have hs := TargetWeights.sum_mass_le (by omega : 0 < L) layer c (Q := Q)
    have hnat : (d + 1) * (2 * L) ≤ 8 * (d + 1) * L := by
      calc
        (d + 1) * (2 * L) = 2 * ((d + 1) * L) := by ring
        _ ≤ 8 * ((d + 1) * L) := Nat.mul_le_mul_right _ (by omega)
        _ = 8 * (d + 1) * L := by ring
    calc
      ∑ p, q p ≤ ((d + 1 : ℕ) : ℝ) * (2 * L : ℕ) / Q := hs
      _ ≤ 1 := by
        have hden : (0 : ℝ) < Q := by positivity
        apply (div_le_one hden).2
        dsimp [Q, r]
        exact_mod_cast hnat
  have hthresholdSample : ∀ p, (threshold p : ℝ) ≤ q p * τ / 2 := by
    intro p
    calc
      (threshold p : ℝ) ≤ q p * τ / 4 :=
        TargetWeights.threshold_le_mass_mul layer c p
      _ ≤ q p * τ / 2 := by
        have hprod : 0 ≤ q p * (τ : ℝ) := mul_nonneg (hqpos p).le (by positivity)
        linarith
  have hΛpos : ∀ k, k ≤ D → 0 < Λ k := by
    intro k hk
    dsimp [Λ]
    split_ifs <;> positivity
  have hmeanNumeric : ∀ x,
      (∏ y : RandomGreedy.forwardNeighbors H x, q (part y)) *
          ((N : ℝ) ^ Fintype.card (RandomGreedy.forwardNeighbors H x) * ε) +
        (Fintype.card (RandomGreedy.forwardNeighbors H x) : ℝ) ^ 2 *
          ((N : ℝ) ^
            (Fintype.card (RandomGreedy.forwardNeighbors H x) - 1) * ε) ≤
        meanBound x := by
    intro x
    rfl
  have htail : ∀ x, 0 ≤ tail x := by
    intro x
    have hp : 0 ≤ ∏ y : RandomGreedy.forwardNeighbors H x,
        (q (part y) * (τ : ℝ) / 2) := by
      apply Finset.prod_nonneg
      intro y hy
      exact div_nonneg (mul_nonneg (hqpos (part y)).le (by positivity)) (by norm_num)
    dsimp [tail]
    exact mul_nonneg (div_nonneg hμ.le (by norm_num)) hp
  have hsizeTail : ∀ p, 0 ≤ sizeTail p := by
    intro p
    dsimp [sizeTail]
    exact mul_nonneg (hqpos p).le (by positivity)
  have hsize : ∀ p,
      q p * ((PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
          Gc A Λ (color p)).card : ℝ) + sizeTail p ≤
        γ * threshold p := by
    intro p
    have hBnat : (PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
        Gc A Λ (color p)).card ≤ N := by
      have hs := Finset.card_le_card (Finset.subset_univ
        (PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
          Gc A Λ (color p)))
      simpa using hs
    have hB : ((PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
        Gc A Λ (color p)).card : ℝ) ≤ N := by exact_mod_cast hBnat
    have hlower := TargetWeights.mass_mul_div_eight_le_threshold
      H hd hdeg layer c hlayer (by omega : 0 < L) hQ hτlarge p
    have hNτ : (N : ℝ) ≤ (C + 1 : ℕ) * (τ : ℝ) := by
      have hcoef : C ≤ (C + 1) * T := by
        calc
          C ≤ C + 1 := by omega
          _ ≤ T * (C + 1) := Nat.le_mul_of_pos_left _ hT
          _ = (C + 1) * T := by ac_rfl
      have hnat : N ≤ (C + 1) * τ := by
        dsimp [N, τ]
        calc
          C * a ^ 8 ≤ ((C + 1) * T) * a ^ 8 := Nat.mul_le_mul_right _ hcoef
          _ = (C + 1) * (T * a ^ 8) := by ring
      exact_mod_cast hnat
    dsimp [sizeTail, q, γ]
    have hq0 : (0 : ℝ) ≤ TargetWeights.mass L Q p :=
      (TargetWeights.mass_pos (L := L) hQ p).le
    calc
      TargetWeights.mass L Q p *
          ((PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
            Gc A Λ (color p)).card : ℝ) + TargetWeights.mass L Q p * N ≤
          2 * (TargetWeights.mass L Q p * N) := by
        calc
          TargetWeights.mass L Q p *
              ((PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
                Gc A Λ (color p)).card : ℝ) + TargetWeights.mass L Q p * N ≤
              TargetWeights.mass L Q p * N + TargetWeights.mass L Q p * N :=
            add_le_add (mul_le_mul_of_nonneg_left hB hq0) le_rfl
          _ = 2 * (TargetWeights.mass L Q p * N) := by ring
      _ ≤ 2 * (TargetWeights.mass L Q p * ((C + 1 : ℕ) * (τ : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hNτ hq0) (by norm_num)
      _ ≤ 16 * ((C : ℝ) + 1) * threshold p := by
        have hmul := mul_le_mul_of_nonneg_left hlower
          (show (0 : ℝ) ≤ 16 * ((C : ℝ) + 1) by positivity)
        calc
          2 * (TargetWeights.mass L Q p * ((C + 1 : ℕ) * (τ : ℝ))) =
              16 * ((C : ℝ) + 1) *
                (TargetWeights.mass L Q p * (τ : ℝ) / 8) := by
            push_cast
            ring
          _ ≤ 16 * ((C : ℝ) + 1) * threshold p := hmul
  have htotal :
      ∑ x : Fin n, (2 / (threshold (part x) : ℝ)) *
        (2 * RandomGreedy.branchCoefficient (2 * γ) D * μ) < 1 := by
    have hsum := TargetWeights.sum_two_div_threshold_le H hd hdeg layer c hlayer
      hL hQ hτlarge
    have hfactor : 2 * RandomGreedy.branchCoefficient (2 * γ) D * μ =
        1 / (64 * Q * L) := by
      dsimp [μ, Bcoef]
      have hbpos : 0 < RandomGreedy.branchCoefficient (2 * γ) D := by
        have hb2 : 0 < 2 * RandomGreedy.branchCoefficient (2 * γ) D := by
          simpa [Bcoef, γ] using hBcoef
        linarith
      have hb : RandomGreedy.branchCoefficient (2 * γ) D ≠ 0 := ne_of_gt hbpos
      field_simp [hb]
    rw [hfactor, ← Finset.sum_mul]
    calc
      (∑ x : Fin n, 2 / (threshold (part x) : ℝ)) * (1 / (64 * Q * L)) ≤
          ((32 : ℝ) * Q * L * n / τ) * (1 / (64 * Q * L)) := by gcongr
      _ ≤ (1 : ℝ) / (2 * T) := by
        have hQL : (0 : ℝ) < (Q : ℝ) * L := by positivity
        have hτR : (0 : ℝ) < τ := by positivity
        have heq : ((32 : ℝ) * Q * L * n / τ) * (1 / (64 * Q * L)) =
            (n : ℝ) / (2 * τ) := by
          field_simp
          ring
        rw [heq]
        have hdenLeft : (0 : ℝ) < 2 * τ := by positivity
        have hdenRight : (0 : ℝ) < 2 * T := by positivity
        apply (div_le_div_iff₀ hdenLeft hdenRight).2
        have hcross : n * T ≤ τ := by
          change n * T ≤ T * a ^ 8
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left T hnA
        have hcross2 : n * (2 * T) ≤ 1 * (2 * τ) := by
          calc
            n * (2 * T) = 2 * (n * T) := by ring
            _ ≤ 2 * τ := Nat.mul_le_mul_left 2 hcross
            _ = 1 * (2 * τ) := by ring
        exact_mod_cast hcross2
      _ < 1 := by
        have : (1 : ℝ) < 2 * T := by exact_mod_cast (show 1 < 2 * T by omega)
        exact (div_lt_one (by positivity)).2 this
  have hBcard : ∀ j, τ ≤
      (PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
        Gc A Λ j).card := by
    intro j
    have hsum := PrunedHost.prunedLevels_card_add_bad_ge
      (D := D) (θ := oldθ) (s := 4 * D) Gc A Λ j
    have hAj := hAcard' j
    omega
  have hdiagReserve : 16 * (D : ℝ) ^ 4 * (C : ℝ) ^ (2 * D) *
      (Q : ℝ) ^ (2 * D) / μ ^ 2 ≤ (a : ℝ) ^ 15 := by
    have hceil : diagK ≤ (Nat.ceil diagK : ℝ) := Nat.le_ceil diagK
    have hceilNat : Nat.ceil diagK ≤ a := by
      have : Nat.ceil diagK + 1 ≤ a := by simpa [a₄] using ha₄a
      omega
    have hdiagA : diagK ≤ (a : ℝ) :=
      hceil.trans (by exact_mod_cast hceilNat)
    have htwoPow : (1 : ℝ) ≤ 2 ^ (2 * D) := one_le_pow₀ (by norm_num)
    have hbase0 : 0 ≤ 16 * (D : ℝ) ^ 4 * (C : ℝ) ^ (2 * D) *
        (Q : ℝ) ^ (2 * D) / μ ^ 2 := by positivity
    have hbaseDiag : 16 * (D : ℝ) ^ 4 * (C : ℝ) ^ (2 * D) *
        (Q : ℝ) ^ (2 * D) / μ ^ 2 ≤ diagK := by
      calc
        16 * (D : ℝ) ^ 4 * (C : ℝ) ^ (2 * D) *
            (Q : ℝ) ^ (2 * D) / μ ^ 2 =
            (16 * D ^ 4 * C ^ (2 * D) * Q ^ (2 * D) / μ ^ 2) * 1 := by ring
        _ ≤ (16 * D ^ 4 * C ^ (2 * D) * Q ^ (2 * D) / μ ^ 2) *
            2 ^ (2 * D) := mul_le_mul_of_nonneg_left htwoPow hbase0
        _ = diagK := by dsimp [diagK]; ring
    have haPow : (a : ℝ) ≤ (a : ℝ) ^ 15 := by
      exact_mod_cast (Nat.le_pow (by omega : 0 < 15))
    exact hbaseDiag.trans (hdiagA.trans haPow)
  have hnormalized : ∀ x,
      meanBound x + tail x ≤ μ *
        ∏ y : RandomGreedy.forwardNeighbors H x,
          (q (part y) *
            ((PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
              Gc A Λ (color (part y))).card : ℝ) / 2) := by
    intro x
    let I := RandomGreedy.forwardNeighbors H x
    have hk : Fintype.card I ≤ D := by
      simpa only [I, Fintype.card_coe] using hforward x
    have hmass : (1 : ℝ) ≤ (Q : ℝ) ^ (2 * D) * a *
        (∏ y : I, q (part y)) ^ 2 := by
      have hm := FinalTools.prod_mass_sq_mul_scale_ge
        (I := I) H hd hdeg layer c hlayer hD hk hL16 hQ
          (fun y : I => part y)
      simpa only [q, a] using hm
    have hε1 : ε ≤ 1 := by simpa only [Nat.cast_one, inv_one] using hεsmall
    have hn := FinalTools.normalized_estimate
      (I := I) (D := D) (C := C) (T := T) (Q := Q) (a := a)
      (N := N) (τ := τ) (ε := ε) (μ := μ)
      (fun y : I => q (part y))
      (fun y : I =>
        (PrunedHost.prunedLevels (D := D) (θ := oldθ) (s := 4 * D)
          Gc A Λ (color (part y))).card)
      hk hC1 (show 2 ≤ T by omega) hQ hapos rfl rfl hε.le hε1 hμ
      (fun y => hqpos (part y)) (fun y => hBcard (color (part y)))
      hmainSmall hmass hdiagReserve
    simpa only [meanBound, tail, I] using hn
  have hfail : PrunedEmbedding.failureSum Gc H part color
      (fun j => PrunedHost.prunedLevels
        (D := D) (θ := oldθ) (s := 4 * D) Gc A Λ j)
      q sizeTail Λ tail < 1 := by
    have hf := FailureEstimate.target_failureSum_lt_one
      (n := n) (d := d) (N := N) (r := r) (D := D) (L := L)
      (Q := Q) (T := T) (oldθ := oldθ) (τ := τ) (R := R) (M := M)
      (a := a) (C := C) (lam := lam) (ε := ε) (μ := μ)
      H hd hdeg layer c hlayer Gc color A Λ tail hr hD
      (show 16 ≤ L by dsimp [L, D]; omega) hL16 hQ
      (show 2 ≤ T by omega) hC hapos rfl
      (show 0 < lam by dsimp [lam]; omega) hμ rfl rfl
      (fun _ => rfl) (fun _ => rfl) hnA hNpos holdθ hAcard' hbad
      hMpos hMold hRM hε.le hAmoment' hcommonNumeric
      (fun {_ _} hxy => hcolor _ _ hxy) hforward hBcard
      (by dsimp [M]; exact le_rfl)
      (by
        dsimp [τ]
        exact (Nat.pow_le_pow_right (show 1 ≤ a from hapos) (by omega)).trans
          (Nat.le_mul_of_pos_left _ hT))
      (by simpa only [polyK, c₁] using ha₁ a ha₁')
      (by simpa only [c₁] using ha₂ a ha₂')
      (by simpa only [c₃] using ha₃ a ha₃')
    simpa only [part, q, sizeTail] using hf
  have hcopy : HasCopy H Gc :=
    PrunedEmbedding.hasCopy_of_pruned_all_direction_parameters
      Gc H part color threshold A q Λ tail meanBound sizeTail
      ⟨0, hnpos⟩ ⟨0, by simpa [N] using Nat.mul_pos hC hmpos⟩
      hr hD holdθ hτpos hτold hAcard' hbad hτR hAmoment' hε.le
      hNpos hMpos hMold hRM hcommonNumeric hpart horder hcolor hforward
      hthreshold hpartSize hqpos hqsum hthresholdSample hΛpos hmeanNumeric
      htail hμ.le hnormalized hγ hsizeTail hsize htotal hfail
  have hlift : HasCopy H (HostNested.colorGraph Gbig hostColor) := by
    rcases hcopy with ⟨e⟩
    refine ⟨{
      toFun := fun x => f (e x)
      injective' := f.injective.comp e.injective'
      map_adj' := ?_ }⟩
    intro x y hxy
    have he := e.map_adj' hxy
    cases hostColor <;> simpa [Gc, G, HostNested.colorGraph,
      SimpleGraph.comap_adj, SimpleGraph.compl_adj] using he
  cases hostColor with
  | false => exact Or.inl (by simpa using hlift)
  | true => exact Or.inr (by simpa using hlift)

end

end

/-! ### Upstream module `ErdosProblems/Erdos163.lean` -/

/-!
# Erdős Problem 163: the Burr--Erdős conjecture

Choongbum Lee proved that, for each fixed `d`, the Ramsey number of every
`d`-degenerate graph is linear in its number of vertices.  Here degeneracy is
stated in the equivalent induced-subgraph form: every nonempty vertex set
contains a vertex of induced degree at most `d`.

The quantitative large-order argument is formalized in
`ErdosProblems.Erdos163.LargeOrder`; the finitely many smaller target orders
are absorbed into the constant in `ErdosProblems.Erdos163.Conclusion`.
-/

/-- Erdős Problem 163 (the Burr--Erdős conjecture), resolved by Lee: for every
`d ≥ 1` there is a constant depending only on `d` such that every
`d`-degenerate graph on `n` vertices has Ramsey number at most `C * n`. -/
theorem erdos_163 :
    ∀ d : ℕ, 1 ≤ d →
      ∃ C : ℕ, 1 ≤ C ∧
        ∀ n : ℕ, ∀ H : SimpleGraph (Fin n),
          IsDegenerateAtMost H d → RamseyFor H (C * n) :=
  erdos_163_of_large_order largeOrderDegenerateRamsey

#print axioms erdos_163
-- 'Erdos163.erdos_163' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos163
