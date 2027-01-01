import Mathlib

namespace Erdos1198

/-
# Erdős Problem 1198

If $\mathbb{N}$ is $2$-coloured then must there exist an infinite set $A=\{a_1<a_2<\cdots\}$ such
that all expressions of the shape
\[\sum_{S_j}\prod_{i\in S_j}a_i,\]
for disjoint $S_1,\ldots,S_k$ (excluding the trivial expressions $a_i$) are the same colour?

The answer is **no**, as Smith proved. `erdos_1198` proves it.

Formalised by Alp Albayrak in `alpalbayrak91-boop/erdos1198-smith-palomar` (`Solution.lean`, a
single module). It is reproduced here with the `module` and `public` keywords removed. Upstream uses
Lean 4.37.0-rc1; the proof is compiled here with Lean 4.37.0. Some Mathlib definitions, such as the
real operations and integrals, which the module system hides upstream, are made irreducible at the
top. No mathematical content is changed.

Declarations that `erdos_1198` does not depend on have been removed.
-/
-- Lean's module system hides Mathlib's private definitions of the operations on `ℝ` from upstream's
-- files. This file is not a module, so they are made irreducible instead.
open private Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf from Mathlib.Basic.Real.Basic
attribute [local irreducible] Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf
-- The same holds for these, which Mathlib declared irreducible before it used the module system.
attribute [local irreducible] nhds tprod finsum finprod tangentConeAt fderiv fderivWithin
  Asymptotics.IsBigO Asymptotics.IsBigOWith Asymptotics.IsLittleO Complex.exp NormedSpace.exp
  Polynomial.eval₂ LinearMap.det Module.rank Module.Basis.addHaar stdOrthonormalBasis
  Metric.hausdorffEDist StieltjesFunction.measure MeasureTheory.integral MeasureTheory.L1.integral
  MeasureTheory.lintegral MeasureTheory.toMeasurable MeasureTheory.condExp MeasureTheory.condLExp
  MeasureTheory.Measure.map MeasureTheory.Measure.pi MeasureTheory.Measure.prod
  MeasureTheory.Measure.rnDeriv MeasureTheory.Measure.singularPart
  ProbabilityTheory.Kernel.compProd ProbabilityTheory.Kernel.parallelComp

/-! ### Upstream module `Solution.lean` -/

section

/-
Proof of `Erdos1198.erdos_1198` (statement copied verbatim from
`FormalConjectures/ErdosProblems/1198.lean` in google-deepmind/formal-conjectures).

An explicit 2-colouring `erdos1198Coloring : ℕ → Fin 2` is constructed, following the
ultrafilter treatment of G. L. Smith's 1995 theorem for m = 2 in Chapter 17 of Hindman and
Strauss, *Algebra in the Stone–Čech Compactification*, and it is shown that no strictly
increasing positive sequence has all non-trivial sums of products monochromatic under it.
The variant `erdos_1198.variants.hindman` (Hindman's theorem) is not proved here.
-/

open _root_.Finset

/-- Ultrafilter addition on `ℕ`: `A ∈ uadd p q ↔ {x | {y | x + y ∈ A} ∈ q} ∈ p`. -/
noncomputable def uadd (p q : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind fun x => q.map fun y => x + y

/-- Ultrafilter multiplication on `ℕ`: `A ∈ umul p q ↔ {x | {y | x * y ∈ A} ∈ q} ∈ p`. -/
noncomputable def umul (p q : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind fun x => q.map fun y => x * y

lemma mem_uadd {p q : Ultrafilter ℕ} {A : Set ℕ} :
    A ∈ uadd p q ↔ {x : ℕ | {y : ℕ | x + y ∈ A} ∈ q} ∈ p := by
  rfl

lemma mem_umul {p q : Ultrafilter ℕ} {A : Set ℕ} :
    A ∈ umul p q ↔ {x : ℕ | {y : ℕ | x * y ∈ A} ∈ q} ∈ p := by
  rfl

lemma umul_assoc (p q r : Ultrafilter ℕ) : umul (umul p q) r = umul p (umul q r) := by
  ext A
  simp only [mem_umul, Set.mem_ofPred_eq, mul_assoc]

/-- Ultrafilter limit `W.bind id` on `Ultrafilter ℕ`. -/
noncomputable def uJoin (W : Ultrafilter (Ultrafilter ℕ)) : Ultrafilter ℕ :=
  W.bind id

lemma mem_uJoin {W : Ultrafilter (Ultrafilter ℕ)} {A : Set ℕ} :
    A ∈ uJoin W ↔ {p : Ultrafilter ℕ | A ∈ p} ∈ W := by
  rfl

/-- A set of ultrafilters on `ℕ` is closed if it is closed under ultrafilter limits `uJoin`. -/
def IsUClosed (S : Set (Ultrafilter ℕ)) : Prop :=
  ∀ W : Ultrafilter (Ultrafilter ℕ), S ∈ W → uJoin W ∈ S

lemma isUClosed_basic (A : Set ℕ) : IsUClosed {p : Ultrafilter ℕ | A ∈ p} := by
  intro W hW
  exact hW

lemma isUClosed_iInter {ι : Type*} {S : ι → Set (Ultrafilter ℕ)} (hS : ∀ i, IsUClosed (S i)) :
    IsUClosed (⋂ i, S i) := by
  intro W hW
  rw [Set.mem_iInter]
  intro i
  apply hS i W
  exact W.sets_of_superset hW (Set.iInter_subset S i)

lemma isUClosed_sInter {𝒞 : Set (Set (Ultrafilter ℕ))} (h𝒞 : ∀ S ∈ 𝒞, IsUClosed S) :
    IsUClosed (⋂₀ 𝒞) := by
  intro W hW S hS
  exact h𝒞 S hS W (W.sets_of_superset hW (Set.sInter_subset_of_mem hS))

lemma umul_uJoin (W : Ultrafilter (Ultrafilter ℕ)) (q : Ultrafilter ℕ) :
    umul (uJoin W) q = uJoin (W.map (fun p => umul p q)) := by
  ext A
  simp only [mem_umul, mem_uJoin, Ultrafilter.mem_map]
  rfl

/-- Pullback of an ultrafilter along a map `f` from a set `S` whose image lies in `W`. -/
lemma exists_ultrafilter_map_eq {α β : Type*} (f : α → β) (S : Set α) (W : Ultrafilter β)
    (hS : f '' S ∈ W) : ∃ V : Ultrafilter α, S ∈ V ∧ V.map f = W := by
  let F : Filter α := Filter.comap f (W : Filter β) ⊓ Filter.principal S
  have hF : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    rcases hU with ⟨B, hB, hBU⟩
    have hBW : B ∩ f '' S ∈ W := Filter.inter_mem hB hS
    obtain ⟨y, hyB, x, hxS, rfl⟩ := W.nonempty_of_mem hBW
    exact ⟨x, hBU hyB, hxS⟩
  obtain ⟨V, hV⟩ := @Ultrafilter.exists_le α F hF
  refine ⟨V, ?_, ?_⟩
  · exact hV (Filter.mem_inf_of_right (Filter.mem_principal_self S))
  · ext B
    constructor
    · intro hB
      by_contra hBn
      have hBc : Bᶜ ∈ W := Ultrafilter.compl_mem_iff_notMem.mpr hBn
      have h1 : f ⁻¹' Bᶜ ∈ V := hV (Filter.mem_inf_of_left (Filter.mem_comap.mpr ⟨Bᶜ, hBc, le_rfl⟩))
      have h2 : f ⁻¹' B ∈ V := hB
      exact V.empty_notMem (V.sets_of_superset (Filter.inter_mem h1 h2) (by simp))
    · intro hB
      exact hV (Filter.mem_inf_of_left (Filter.mem_comap.mpr ⟨B, hB, le_rfl⟩))

lemma isUClosed_image_umul_right {S : Set (Ultrafilter ℕ)} (hS : IsUClosed S) (q : Ultrafilter ℕ) :
    IsUClosed ((fun p => umul p q) '' S) := by
  intro W hW
  obtain ⟨V, hVS, hVmap⟩ := exists_ultrafilter_map_eq (fun p => umul p q) S W hW
  rw [← hVmap, ← umul_uJoin]
  exact ⟨uJoin V, hS V hVS, rfl⟩

lemma isUClosed_inter_eq_umul {S : Set (Ultrafilter ℕ)} (hS : IsUClosed S)
    (q r : Ultrafilter ℕ) : IsUClosed {p ∈ S | umul p q = r} := by
  intro W hW
  refine ⟨hS W (W.sets_of_superset hW (fun _ h => h.1)), ?_⟩
  rw [umul_uJoin]
  have hmap : W.map (fun p => umul p q) = pure r := by
    ext B
    simp only [Ultrafilter.mem_map, Ultrafilter.mem_pure]
    constructor
    · intro hB
      have h1 : {p ∈ S | umul p q = r} ∩ (fun p => umul p q) ⁻¹' B ∈ W :=
        Filter.inter_mem hW hB
      obtain ⟨p, ⟨_, hpr⟩, hpB⟩ := W.nonempty_of_mem h1
      simpa [hpr] using hpB
    · intro hrB
      exact W.sets_of_superset hW (fun p hp => by simp [Set.mem_preimage, hp.2, hrB])
  rw [hmap]
  ext A
  simp [mem_uJoin, Ultrafilter.mem_pure]

/-- Compactness of `Ultrafilter ℕ` for chains of nonempty closed sets. -/
lemma nonempty_sInter_of_chain {𝒞 : Set (Set (Ultrafilter ℕ))} (h𝒞ne : 𝒞.Nonempty)
    (hchain : IsChain (· ⊆ ·) 𝒞)
    (hne : ∀ S ∈ 𝒞, S.Nonempty) (hcl : ∀ S ∈ 𝒞, IsUClosed S) :
    (⋂₀ 𝒞).Nonempty := by
  let F : Filter (Ultrafilter ℕ) := Filter.generate 𝒞
  have hF : F.NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t ht hfin
    by_cases hte : t.Nonempty
    · have hchain_t : IsChain (· ⊆ ·) t := hchain.mono ht
      have hsub : ∃ S ∈ t, ∀ T ∈ t, S ⊆ T := by
        induction t, hfin using Set.Finite.induction_on with
        | empty => exact absurd hte Set.not_nonempty_empty
        | @insert a s has hs ih =>
          by_cases hse : s.Nonempty
          · obtain ⟨S, hSs, hSmin⟩ := ih (fun x hx => ht (Set.mem_insert_of_mem a hx)) hse
              (hchain_t.mono (Set.subset_insert a s))
            rcases hchain_t.total (Set.mem_insert a s) (Set.mem_insert_of_mem a hSs) with h | h
            · exact ⟨a, Set.mem_insert a s, fun T hT => by
                rcases Set.mem_insert_iff.mp hT with rfl | hTs
                · exact le_rfl
                · exact h.trans (hSmin T hTs)⟩
            · exact ⟨S, Set.mem_insert_of_mem a hSs, fun T hT => by
                rcases Set.mem_insert_iff.mp hT with rfl | hTs
                · exact h
                · exact hSmin T hTs⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hse
            subst hse
            exact ⟨a, Set.mem_insert a ∅, fun T hT => by
              rcases Set.mem_insert_iff.mp hT with rfl | hTe
              · exact le_rfl
              · exact absurd hTe (Set.notMem_empty T)⟩
      obtain ⟨S, hSt, hSmin⟩ := hsub
      obtain ⟨p, hp⟩ := hne S (ht hSt)
      exact ⟨p, fun T hT => hSmin T hT hp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hte
      subst hte
      obtain ⟨S, hS⟩ := h𝒞ne
      obtain ⟨p, _⟩ := hne S hS
      exact ⟨p, by simp⟩
  obtain ⟨W, hW⟩ := @Ultrafilter.exists_le (Ultrafilter ℕ) F hF
  refine ⟨uJoin W, fun S hS => ?_⟩
  exact hcl S hS W (hW (Filter.mem_generate_of_mem hS))

/-- Ellis's Lemma: every nonempty closed subsemigroup of `(Ultrafilter ℕ, umul)` contains an idempotent. -/
lemma ellis_idempotent {T : Set (Ultrafilter ℕ)} (hTne : T.Nonempty) (hTcl : IsUClosed T)
    (hTmul : ∀ p ∈ T, ∀ q ∈ T, umul p q ∈ T) :
    ∃ p ∈ T, umul p p = p := by
  let 𝒮 : Set (Set (Ultrafilter ℕ)) :=
    {S | S ⊆ T ∧ S.Nonempty ∧ IsUClosed S ∧ ∀ p ∈ S, ∀ q ∈ S, umul p q ∈ S}
  have hTmem : T ∈ 𝒮 := ⟨le_rfl, hTne, hTcl, hTmul⟩
  have hZorn : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ 𝒮, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hchain hce
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    · obtain ⟨S, hS⟩ := hce
      exact (Set.sInter_subset_of_mem hS).trans (hc hS).1
    · exact nonempty_sInter_of_chain hce hchain (fun S hS => (hc hS).2.1) (fun S hS => (hc hS).2.2.1)
    · exact isUClosed_sInter (fun S hS => (hc hS).2.2.1)
    · intro p hp q hq S hS
      exact (hc hS).2.2.2 p (hp S hS) q (hq S hS)
  obtain ⟨M, _, hMmem, hMmin⟩ := zorn_superset_nonempty 𝒮 hZorn T hTmem
  obtain ⟨p, hpM⟩ := hMmem.2.1
  let Mp : Set (Ultrafilter ℕ) := (fun q => umul q p) '' M
  have hMp_sub : Mp ⊆ M := by
    rintro _ ⟨q, hqM, rfl⟩
    exact hMmem.2.2.2 q hqM p hpM
  have hMp_mem : Mp ∈ 𝒮 := by
    refine ⟨hMp_sub.trans hMmem.1, ⟨umul p p, p, hpM, rfl⟩,
      isUClosed_image_umul_right hMmem.2.2.1 p, ?_⟩
    rintro _ ⟨q1, hq1, rfl⟩ _ ⟨q2, hq2, rfl⟩
    refine ⟨umul (umul q1 p) q2, hMmem.2.2.2 _ (hMmem.2.2.2 q1 hq1 p hpM) q2 hq2, ?_⟩
    dsimp only
    rw [umul_assoc]
  have hMp_eq : Mp = M := Set.Subset.antisymm hMp_sub (hMmin hMp_mem hMp_sub)
  have hpMp : p ∈ Mp := hMp_eq.symm ▸ hpM
  obtain ⟨q0, hq0M, hq0p⟩ := hpMp
  let S' : Set (Ultrafilter ℕ) := {q ∈ M | umul q p = p}
  have hS'_sub : S' ⊆ M := fun _ h => h.1
  have hS'_mem : S' ∈ 𝒮 := by
    refine ⟨hS'_sub.trans hMmem.1, ⟨q0, hq0M, hq0p⟩,
      isUClosed_inter_eq_umul hMmem.2.2.1 p p, ?_⟩
    intro q1 hq1 q2 hq2
    refine ⟨hMmem.2.2.2 q1 hq1.1 q2 hq2.1, ?_⟩
    rw [umul_assoc, hq2.2, hq1.2]
  have hS'_eq : S' = M := Set.Subset.antisymm hS'_sub (hMmin hS'_mem hS'_sub)
  have hpS' : p ∈ S' := hS'_eq.symm ▸ hpM
  exact ⟨p, hMmem.1 hpM, hpS'.2⟩

/-- Finite products of terms of `x` with indices `≥ k`. -/
def FP (x : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {n | ∃ F : Finset ℕ, F.Nonempty ∧ (∀ i ∈ F, k ≤ i) ∧ n = ∏ i ∈ F, x i}

/-- Sums of two products of terms of `x` with `F1 < F2`. -/
def SP2 (x : ℕ → ℕ) : Set ℕ :=
  {n | ∃ F1 F2 : Finset ℕ, F1.Nonempty ∧ F2.Nonempty ∧
    (∀ i ∈ F1, ∀ j ∈ F2, i < j) ∧ n = (∏ i ∈ F1, x i) + (∏ j ∈ F2, x j)}

lemma prod_ge_of_strictMono {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0)
    {F : Finset ℕ} {m : ℕ} (hm : m ∈ F) : x m ≤ ∏ i ∈ F, x i := by
  have hpos : ∀ i ∈ F, 1 ≤ x i := fun i _ =>
    le_trans (by omega) (le_trans hx0 (hx.monotone (Nat.zero_le i)))
  have h1 : 1 ≤ ∏ i ∈ F.erase m, x i :=
    Finset.one_le_prod (fun i hi => hpos i (Finset.mem_of_mem_erase hi))
  rw [← Finset.mul_prod_erase F x hm]
  exact Nat.le_mul_of_pos_right (x m) h1

lemma strictMono_ge_add {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0) (i : ℕ) : i + 2 ≤ x i := by
  induction i with
  | zero => exact hx0
  | succ n ih =>
    have hlt : x n < x (n + 1) := hx (Nat.lt_succ_self n)
    omega

/-- Lemma 5.11 + Ellis's Lemma: every strictly increasing sequence `x` with `x 0 ≥ 2` has a
nonprincipal multiplicative idempotent `p` containing `FP x k` for all `k`. -/
lemma exists_idempotent_in_FP {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0) :
    ∃ p : Ultrafilter ℕ, umul p p = p ∧ (∀ k, FP x k ∈ p) ∧ (∀ N, {n : ℕ | N < n} ∈ p) := by
  let T : Set (Ultrafilter ℕ) := ⋂ k : ℕ, {p : Ultrafilter ℕ | FP x k ∈ p}
  have hTne : T.Nonempty := by
    let F : Filter ℕ := Filter.generate (Set.range (FP x))
    have hF : F.NeBot := by
      rw [Filter.generate_neBot_iff]
      intro t ht hfin
      have hbound : ∃ K : ℕ, ∀ S ∈ t, ∃ k ≤ K, S = FP x k := by
        induction t, hfin using Set.Finite.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert a s has hs ih =>
          obtain ⟨K1, hK1⟩ := ih (fun S hS => ht (Set.mem_insert_of_mem a hS))
          obtain ⟨k0, rfl⟩ := ht (Set.mem_insert a s)
          refine ⟨max k0 K1, fun S hS => ?_⟩
          rcases Set.mem_insert_iff.mp hS with rfl | hSs
          · exact ⟨k0, le_max_left _ _, rfl⟩
          · obtain ⟨k, hk, rfl⟩ := hK1 S hSs
            exact ⟨k, le_trans hk (le_max_right _ _), rfl⟩
      obtain ⟨K, hK⟩ := hbound
      refine ⟨x K, fun S hS => ?_⟩
      obtain ⟨k, hk, rfl⟩ := hK S hS
      exact ⟨{K}, Finset.singleton_nonempty K, fun i hi => by
        rw [Finset.mem_singleton.mp hi]; exact hk, by simp⟩
    obtain ⟨p, hp⟩ := @Ultrafilter.exists_le ℕ F hF
    refine ⟨p, Set.mem_iInter.mpr fun k => hp (Filter.mem_generate_of_mem ⟨k, rfl⟩)⟩
  have hTcl : IsUClosed T := isUClosed_iInter fun k => isUClosed_basic (FP x k)
  have hTmul : ∀ p ∈ T, ∀ q ∈ T, umul p q ∈ T := by
    intro p hp q hq
    rw [Set.mem_iInter]
    intro k
    show FP x k ∈ umul p q
    rw [mem_umul]
    have hpk : FP x k ∈ p := Set.mem_iInter.mp hp k
    refine p.sets_of_superset hpk ?_
    rintro u ⟨F, hFne, hFk, rfl⟩
    let l := F.max' hFne + 1
    have hql : FP x l ∈ q := Set.mem_iInter.mp hq l
    refine q.sets_of_superset hql ?_
    rintro v ⟨G, hGne, hGl, rfl⟩
    have hdisj : Disjoint F G := by
      rw [Finset.disjoint_left]
      intro i hiF hiG
      have h1 : i ≤ F.max' hFne := Finset.le_max' F i hiF
      have h2 : l ≤ i := hGl i hiG
      omega
    refine ⟨F ∪ G, hFne.mono Finset.subset_union_left, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hiF | hiG
      · exact hFk i hiF
      · have h1 : F.max' hFne ∈ F := Finset.max'_mem F hFne
        have h2 : k ≤ F.max' hFne := hFk _ h1
        have h3 : l ≤ i := hGl i hiG
        omega
    · rw [Finset.prod_union hdisj]
  obtain ⟨p, hpT, hpp⟩ := ellis_idempotent hTne hTcl hTmul
  refine ⟨p, hpp, fun k => Set.mem_iInter.mp hpT k, fun N => ?_⟩
  have hsub : FP x N ⊆ {n : ℕ | N < n} := by
    rintro n ⟨F, hFne, hFN, rfl⟩
    obtain ⟨m, hm⟩ := hFne
    have h1 : N ≤ m := hFN m hm
    have h2 : m + 2 ≤ x m := strictMono_ge_add hx hx0 m
    have h3 : x m ≤ ∏ i ∈ F, x i := prod_ge_of_strictMono hx hx0 hm
    show N < ∏ i ∈ F, x i
    omega
  exact p.sets_of_superset (Set.mem_iInter.mp hpT N) hsub

/-- Theorem 17.26 (m = 2): if `∀ k, FP x k ∈ p`, then `SP2 x ∈ uadd p p`. -/
lemma SP2_mem_uadd {x : ℕ → ℕ} {p : Ultrafilter ℕ} (hp : ∀ k, FP x k ∈ p) :
    SP2 x ∈ uadd p p := by
  rw [mem_uadd]
  refine p.sets_of_superset (hp 0) ?_
  rintro u ⟨F1, hF1ne, _, rfl⟩
  let l := F1.max' hF1ne + 1
  refine p.sets_of_superset (hp l) ?_
  rintro v ⟨F2, hF2ne, hF2l, rfl⟩
  refine ⟨F1, F2, hF1ne, hF2ne, ?_, rfl⟩
  intro i hi j hj
  have h1 : i ≤ F1.max' hF1ne := Finset.le_max' F1 i hi
  have h2 : l ≤ j := hF2l j hj
  omega

/-- The `B*` operation for an idempotent `p`: `{x ∈ B | {y | x * y ∈ B} ∈ p}`. -/
def mulStar (p : Ultrafilter ℕ) (B : Set ℕ) : Set ℕ :=
  {x ∈ B | {y : ℕ | x * y ∈ B} ∈ p}

lemma mulStar_mem {p : Ultrafilter ℕ} (hpp : umul p p = p) {B : Set ℕ} (hB : B ∈ p) :
    mulStar p B ∈ p := by
  have h1 : {x : ℕ | {y : ℕ | x * y ∈ B} ∈ p} ∈ p := by
    rw [← mem_umul, hpp]
    exact hB
  exact Filter.inter_mem hB h1

private structure FPState (p : Ultrafilter ℕ) where
  B : Set ℕ
  hBp : B ∈ p
  last : ℕ

/-- Theorem 5.8 (Hindman's Finite Products Theorem): if `p * p = p` is nonprincipal and `A ∈ p`,
then there exists a strictly increasing sequence `y` with `2 ≤ y 0` and `FP y 0 ⊆ A`. -/
lemma exists_FP_subset_of_idempotent {p : Ultrafilter ℕ} (hpp : umul p p = p)
    (hnp : ∀ N, {n : ℕ | N < n} ∈ p) {A : Set ℕ} (hA : A ∈ p) :
    ∃ y : ℕ → ℕ, StrictMono y ∧ 2 ≤ y 0 ∧ FP y 0 ⊆ A := by
  let step : FPState p → FPState p := fun s =>
    let hS : mulStar p s.B ∩ {n : ℕ | s.last < n} ∈ p :=
      Filter.inter_mem (mulStar_mem hpp s.hBp) (hnp s.last)
    let x := Classical.choose (p.nonempty_of_mem hS)
    have hx : x ∈ mulStar p s.B ∩ {n : ℕ | s.last < n} :=
      Classical.choose_spec (p.nonempty_of_mem hS)
    ⟨s.B ∩ {z : ℕ | x * z ∈ s.B}, Filter.inter_mem s.hBp hx.1.2, x⟩
  let seq : ℕ → FPState p := fun n => Nat.rec ⟨A, hA, 1⟩ (fun _ s => step s) n
  let y : ℕ → ℕ := fun n => (seq (n + 1)).last
  let B : ℕ → Set ℕ := fun n => (seq n).B
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun _ => rfl
  have hy_spec : ∀ n, y n ∈ mulStar p (B n) ∧ (seq n).last < y n := by
    intro n
    dsimp only [y, B]
    rw [hseq_succ]
    dsimp only [step]
    have hx := Classical.choose_spec (p.nonempty_of_mem
      (Filter.inter_mem (mulStar_mem hpp (seq n).hBp) (hnp (seq n).last)))
    exact ⟨hx.1, hx.2⟩
  have hB_succ : ∀ n, B (n + 1) = B n ∩ {z : ℕ | y n * z ∈ B n} := fun _ => rfl
  have hB_anti : ∀ {i j}, i ≤ j → B j ⊆ B i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact (Set.inter_subset_left).trans ih
  have hy_strict : StrictMono y := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact (hy_spec (n + 1)).2
  have hy0 : 2 ≤ y 0 := (hy_spec 0).2
  have hprod : ∀ (F : Finset ℕ) (hF : F.Nonempty), ∏ i ∈ F, y i ∈ B (F.min' hF) := by
    intro F
    induction F using Finset.strongInduction with
    | H F ih =>
      intro hF
      let m := F.min' hF
      have hmF : m ∈ F := Finset.min'_mem F hF
      by_cases hG : (F.erase m).Nonempty
      · have hlt : F.erase m ⊂ F := Finset.erase_ssubset hmF
        have hprodG := ih (F.erase m) hlt hG
        have hm_lt : m < (F.erase m).min' hG := by
          have hmem := Finset.min'_mem (F.erase m) hG
          have hne : (F.erase m).min' hG ≠ m := (Finset.mem_erase.mp hmem).1
          have hle : m ≤ (F.erase m).min' hG := Finset.min'_le F _ (Finset.mem_of_mem_erase hmem)
          omega
        have hmem_succ : ∏ i ∈ F.erase m, y i ∈ B (m + 1) := hB_anti hm_lt hprodG
        rw [← Finset.mul_prod_erase F y hmF]
        exact (hB_succ m ▸ hmem_succ).2
      · rw [Finset.not_nonempty_iff_eq_empty] at hG
        have hFeq : F = {m} := by
          ext i
          simp only [Finset.mem_singleton]
          constructor
          · intro hi
            by_contra hne
            have : i ∈ F.erase m := Finset.mem_erase.mpr ⟨hne, hi⟩
            rw [hG] at this
            exact Finset.notMem_empty i this
          · rintro rfl; exact hmF
        change ∏ i ∈ F, y i ∈ B m
        rw [hFeq, Finset.prod_singleton]
        exact (hy_spec m).1.1
  refine ⟨y, hy_strict, hy0, ?_⟩
  rintro n ⟨F, hF, _, rfl⟩
  exact hB_anti (Nat.zero_le _) (hprod F hF)

private structure SP2State (p : Ultrafilter ℕ) (A B0 : Set ℕ) where
  B : Set ℕ
  last : ℕ
  E : Finset ℕ
  hBp : B ∈ p
  hBsub : B ⊆ B0
  hE : ∀ a ∈ E, a ∈ mulStar p B0
  hBinv : ∀ a ∈ E, ∀ z ∈ B, a * z ∈ mulStar p B0 ∧ a + z ∈ A

/-- Theorem 17.24 (m = 2): if `p * p = p` is nonprincipal and `A ∈ uadd p p`, then there exists
a strictly increasing sequence `y` with `2 ≤ y 0` and `SP2 y ⊆ A`. -/
lemma exists_SP2_subset_of_idempotent {p : Ultrafilter ℕ} (hpp : umul p p = p)
    (hnp : ∀ N, {n : ℕ | N < n} ∈ p) {A : Set ℕ} (hA : A ∈ uadd p p) :
    ∃ y : ℕ → ℕ, StrictMono y ∧ 2 ≤ y 0 ∧ SP2 y ⊆ A := by
  let B0 : Set ℕ := {x : ℕ | {z : ℕ | x + z ∈ A} ∈ p}
  have hB0 : B0 ∈ p := hA
  have hB0s : mulStar p B0 ∈ p := mulStar_mem hpp hB0
  let hinit : SP2State p A B0 :=
    ⟨mulStar p B0, 1, ∅, hB0s, fun _ h => h.1, by simp, by simp⟩
  let hstep : SP2State p A B0 → SP2State p A B0 := fun s =>
    let hS : mulStar p s.B ∩ {n : ℕ | s.last < n} ∈ p :=
      Filter.inter_mem (mulStar_mem hpp s.hBp) (hnp s.last)
    let x := Classical.choose (p.nonempty_of_mem hS)
    have hx : x ∈ mulStar p s.B ∩ {n : ℕ | s.last < n} :=
      Classical.choose_spec (p.nonempty_of_mem hS)
    have hxB : x ∈ s.B := hx.1.1
    have hxB0s : x ∈ mulStar p B0 := by
      refine ⟨s.hBsub hxB, ?_⟩
      exact p.sets_of_superset hx.1.2 fun z hz => s.hBsub hz
    let E' : Finset ℕ := insert x (s.E ∪ s.E.image (fun a => a * x))
    have hE' : ∀ a ∈ E', a ∈ mulStar p B0 := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · exact hxB0s
      · rcases Finset.mem_union.mp ha1 with haE | haImg
        · exact s.hE a haE
        · rcases Finset.mem_image.mp haImg with ⟨b, hbE, rfl⟩
          exact (s.hBinv b hbE x hxB).1
    have hmem_mul : ∀ a ∈ E', {z : ℕ | a * z ∈ mulStar p B0} ∈ p := by
      intro a ha
      have haB0s := hE' a ha
      have h1 : {z : ℕ | a * z ∈ B0} ∈ p := haB0s.2
      have h2 : {z : ℕ | {w : ℕ | (a * z) * w ∈ B0} ∈ p} ∈ p := by
        have h3 : {u : ℕ | a * u ∈ B0} ∈ umul p p := hpp.symm ▸ h1
        rw [mem_umul] at h3
        simpa only [Set.mem_ofPred_eq, mul_assoc] using h3
      exact Filter.inter_mem h1 h2
    have hmem_add : ∀ a ∈ E', {z : ℕ | a + z ∈ A} ∈ p := fun a ha => (hE' a ha).1
    let B' : Set ℕ := (s.B ∩ {z : ℕ | x * z ∈ s.B}) ∩
      (⋂ a ∈ E', {z : ℕ | a * z ∈ mulStar p B0}) ∩
      (⋂ a ∈ E', {z : ℕ | a + z ∈ A})
    have hB'p : B' ∈ p := by
      refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem s.hBp hx.1.2) ?_) ?_
      · exact (Filter.biInter_finset_mem E').mpr hmem_mul
      · exact (Filter.biInter_finset_mem E').mpr hmem_add
    have hB'sub : B' ⊆ B0 := fun z hz => s.hBsub hz.1.1.1
    have hB'inv : ∀ a ∈ E', ∀ z ∈ B', a * z ∈ mulStar p B0 ∧ a + z ∈ A := by
      intro a ha z hz
      exact ⟨Set.mem_iInter₂.mp hz.1.2 a ha, Set.mem_iInter₂.mp hz.2 a ha⟩
    ⟨B', x, E', hB'p, hB'sub, hE', hB'inv⟩
  let seq : ℕ → SP2State p A B0 := fun n => Nat.rec hinit (fun _ s => hstep s) n
  let y : ℕ → ℕ := fun n => (seq (n + 1)).last
  let B : ℕ → Set ℕ := fun n => (seq n).B
  let E : ℕ → Finset ℕ := fun n => (seq n).E
  have hseq_succ : ∀ n, seq (n + 1) = hstep (seq n) := fun _ => rfl
  have hy_spec : ∀ n, y n ∈ B n ∧ (seq n).last < y n := by
    intro n
    dsimp only [y, B]
    rw [hseq_succ]
    dsimp only [hstep]
    have hx := Classical.choose_spec (p.nonempty_of_mem
      (Filter.inter_mem (mulStar_mem hpp (seq n).hBp) (hnp (seq n).last)))
    exact ⟨hx.1.1, hx.2⟩
  have hB_mul : ∀ n z, z ∈ B (n + 1) → y n * z ∈ B n := by
    intro n z hz
    dsimp only [B] at hz
    rw [hseq_succ] at hz
    exact hz.1.1.2
  have hB_anti : ∀ {i j}, i ≤ j → B j ⊆ B i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih =>
      intro z hz
      exact ih hz.1.1.1
  have hE_succ : ∀ n, E (n + 1) = insert (y n) (E n ∪ (E n).image (fun a => a * y n)) :=
    fun _ => rfl
  have hE_mono : ∀ {i j}, i ≤ j → E i ⊆ E j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih =>
      intro a ha
      rw [hE_succ]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih ha))
  have hy_strict : StrictMono y := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact (hy_spec (n + 1)).2
  have hy0 : 2 ≤ y 0 := (hy_spec 0).2
  have hprod_E : ∀ (F : Finset ℕ) (hF : F.Nonempty), (∏ i ∈ F, y i) ∈ E (F.max' hF + 1) := by
    intro F
    induction F using Finset.strongInduction with
    | H F ih =>
      intro hF
      let m := F.max' hF
      have hmF : m ∈ F := Finset.max'_mem F hF
      by_cases hG : (F.erase m).Nonempty
      · have hlt : F.erase m ⊂ F := Finset.erase_ssubset hmF
        have hprodG := ih (F.erase m) hlt hG
        have hmG_lt : (F.erase m).max' hG < m := by
          have hmem := Finset.max'_mem (F.erase m) hG
          have hne : (F.erase m).max' hG ≠ m := (Finset.mem_erase.mp hmem).1
          have hle : (F.erase m).max' hG ≤ m := Finset.le_max' F _ (Finset.mem_of_mem_erase hmem)
          omega
        have hG_in : (∏ i ∈ F.erase m, y i) ∈ E m := hE_mono hmG_lt hprodG
        rw [← Finset.mul_prod_erase F y hmF, mul_comm, hE_succ]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨∏ i ∈ F.erase m, y i, hG_in, rfl⟩))
      · rw [Finset.not_nonempty_iff_eq_empty] at hG
        have hFeq : F = {m} := by
          ext i
          simp only [Finset.mem_singleton]
          constructor
          · intro hi
            by_contra hne
            have : i ∈ F.erase m := Finset.mem_erase.mpr ⟨hne, hi⟩
            rw [hG] at this
            exact Finset.notMem_empty i this
          · rintro rfl; exact hmF
        change ∏ i ∈ F, y i ∈ E (m + 1)
        rw [hFeq, Finset.prod_singleton, hE_succ]
        exact Finset.mem_insert_self _ _
  have hprod_B : ∀ (F : Finset ℕ) (hF : F.Nonempty), (∏ i ∈ F, y i) ∈ B (F.min' hF) := by
    intro F
    induction F using Finset.strongInduction with
    | H F ih =>
      intro hF
      let m := F.min' hF
      have hmF : m ∈ F := Finset.min'_mem F hF
      by_cases hG : (F.erase m).Nonempty
      · have hlt : F.erase m ⊂ F := Finset.erase_ssubset hmF
        have hprodG := ih (F.erase m) hlt hG
        have hm_lt : m < (F.erase m).min' hG := by
          have hmem := Finset.min'_mem (F.erase m) hG
          have hne : (F.erase m).min' hG ≠ m := (Finset.mem_erase.mp hmem).1
          have hle : m ≤ (F.erase m).min' hG := Finset.min'_le F _ (Finset.mem_of_mem_erase hmem)
          omega
        have hmem_succ : ∏ i ∈ F.erase m, y i ∈ B (m + 1) := hB_anti hm_lt hprodG
        rw [← Finset.mul_prod_erase F y hmF]
        exact hB_mul m _ hmem_succ
      · rw [Finset.not_nonempty_iff_eq_empty] at hG
        have hFeq : F = {m} := by
          ext i
          simp only [Finset.mem_singleton]
          constructor
          · intro hi
            by_contra hne
            have : i ∈ F.erase m := Finset.mem_erase.mpr ⟨hne, hi⟩
            rw [hG] at this
            exact Finset.notMem_empty i this
          · rintro rfl; exact hmF
        change ∏ i ∈ F, y i ∈ B m
        rw [hFeq, Finset.prod_singleton]
        exact (hy_spec m).1
  refine ⟨y, hy_strict, hy0, ?_⟩
  rintro n ⟨F1, F2, hF1, hF2, hlt, rfl⟩
  let r := F1.max' hF1
  let k := F2.min' hF2
  have hrk : r + 1 ≤ k := by
    have h1 : r < k := hlt r (Finset.max'_mem F1 hF1) k (Finset.min'_mem F2 hF2)
    omega
  have h1 : (∏ i ∈ F1, y i) ∈ E (r + 1) := hprod_E F1 hF1
  have h2 : (∏ j ∈ F2, y j) ∈ B (r + 1) := hB_anti hrk (hprod_B F2 hF2)
  exact ((seq (r + 1)).hBinv _ h1 _ h2).2

/-- Position of leftmost 1-bit in base 2: `2 ^ aBit x ≤ x < 2 ^ (aBit x + 1)`. -/
def aBit (x : ℕ) : ℕ := Nat.log 2 x

/-- Position of rightmost 1-bit in base 2 (2-adic valuation). -/
def dBit (x : ℕ) : ℕ := x.factorization 2

lemma pow_aBit_le {x : ℕ} (hx : x ≠ 0) : 2 ^ aBit x ≤ x :=
  Nat.pow_log_le_self 2 hx

lemma lt_pow_aBit_succ (x : ℕ) : x < 2 ^ (aBit x + 1) :=
  Nat.lt_pow_succ_log_self (by decide) x

lemma aBit_eq_of_bounds {x k : ℕ} (h1 : 2 ^ k ≤ x) (h2 : x < 2 ^ (k + 1)) : aBit x = k := by
  have hx : x ≠ 0 := by
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, hx⟩)).mpr ⟨h1, h2⟩

lemma pow_dBit_dvd (x : ℕ) : 2 ^ dBit x ∣ x :=
  Nat.ordProj_dvd x 2

lemma not_pow_dBit_succ_dvd {x : ℕ} (hx : x ≠ 0) : ¬ 2 ^ (dBit x + 1) ∣ x :=
  Nat.pow_succ_factorization_not_dvd hx Nat.prime_two

lemma dBit_le_aBit {x : ℕ} (hx : x ≠ 0) : dBit x ≤ aBit x := by
  have h1 : 2 ^ dBit x ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (pow_dBit_dvd x)
  have h2 : x < 2 ^ (aBit x + 1) := lt_pow_aBit_succ x
  have h3 : 2 ^ dBit x < 2 ^ (aBit x + 1) := lt_of_le_of_lt h1 h2
  have h4 : dBit x < aBit x + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
  omega

lemma dBit_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : dBit (x * y) = dBit x + dBit y := by
  simp only [dBit, Nat.factorization_mul hx hy, Finsupp.coe_add, Pi.add_apply]

lemma dBit_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ i ∈ s, f i ≠ 0) :
    dBit (∏ i ∈ s, f i) = ∑ i ∈ s, dBit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dBit]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [dBit_mul ha hs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma dBit_eq_of_dvd {x k : ℕ} (hx : x ≠ 0) (h1 : 2 ^ k ∣ x) (h2 : ¬ 2 ^ (k + 1) ∣ x) :
    dBit x = k := by
  have hle : k ≤ dBit x := by
    by_contra hlt
    push Not at hlt
    have hd : 2 ^ (dBit x + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hlt
    exact not_pow_dBit_succ_dvd hx (dvd_trans hd h1)
  have hge : dBit x ≤ k := by
    by_contra hlt
    push Not at hlt
    have hd : 2 ^ (k + 1) ∣ 2 ^ dBit x := Nat.pow_dvd_pow 2 hlt
    exact h2 (dvd_trans hd (pow_dBit_dvd x))
  omega

lemma dBit_add_of_lt {x y : ℕ} (hx : x ≠ 0) (hlt : dBit x < dBit y) :
    dBit (x + y) = dBit x := by
  have hxy : x + y ≠ 0 := by omega
  apply dBit_eq_of_dvd hxy
  · have hdy : 2 ^ dBit x ∣ y := dvd_trans (Nat.pow_dvd_pow 2 (le_of_lt hlt)) (pow_dBit_dvd y)
    exact dvd_add (pow_dBit_dvd x) hdy
  · intro hdiv
    have hdy : 2 ^ (dBit x + 1) ∣ y := dvd_trans (Nat.pow_dvd_pow 2 hlt) (pow_dBit_dvd y)
    have hdx : 2 ^ (dBit x + 1) ∣ x := (Nat.dvd_add_left hdy).mp hdiv
    exact not_pow_dBit_succ_dvd hx hdx

lemma add_pow_dBit_le_pow_aBit_succ {x : ℕ} (hx : x ≠ 0) :
    x + 2 ^ dBit x ≤ 2 ^ (aBit x + 1) := by
  have hlt : x < 2 ^ (aBit x + 1) := lt_pow_aBit_succ x
  have hle : dBit x ≤ aBit x + 1 := Nat.le_succ_of_le (dBit_le_aBit hx)
  have hd1 : 2 ^ dBit x ∣ 2 ^ (aBit x + 1) := Nat.pow_dvd_pow 2 hle
  have hd2 : 2 ^ dBit x ∣ x := pow_dBit_dvd x
  have hd3 : 2 ^ dBit x ∣ 2 ^ (aBit x + 1) - x := Nat.dvd_sub hd1 hd2
  have hpos : 0 < 2 ^ (aBit x + 1) - x := Nat.sub_pos_of_lt hlt
  have h4 : 2 ^ dBit x ≤ 2 ^ (aBit x + 1) - x := Nat.le_of_dvd hpos hd3
  omega

lemma pow_aBit_add_pow_dBit_le {x : ℕ} (hx : x ≠ 0) (hgt : 2 ^ aBit x < x) :
    2 ^ aBit x + 2 ^ dBit x ≤ x := by
  have hle : dBit x ≤ aBit x := dBit_le_aBit hx
  have hd1 : 2 ^ dBit x ∣ 2 ^ aBit x := Nat.pow_dvd_pow 2 hle
  have hd2 : 2 ^ dBit x ∣ x := pow_dBit_dvd x
  have hd3 : 2 ^ dBit x ∣ x - 2 ^ aBit x := Nat.dvd_sub hd2 hd1
  have hpos : 0 < x - 2 ^ aBit x := Nat.sub_pos_of_lt hgt
  have h4 : 2 ^ dBit x ≤ x - 2 ^ aBit x := Nat.le_of_dvd hpos hd3
  omega

lemma aBit_add_of_lt {x y : ℕ} (hy : y ≠ 0) (hlt : aBit x < dBit y) :
    aBit (x + y) = aBit y := by
  apply aBit_eq_of_bounds
  · exact le_trans (pow_aBit_le hy) (Nat.le_add_left y x)
  · have h1 : x < 2 ^ (aBit x + 1) := lt_pow_aBit_succ x
    have h2 : 2 ^ (aBit x + 1) ≤ 2 ^ dBit y := Nat.pow_le_pow_right (by decide) hlt
    have h3 : y + 2 ^ dBit y ≤ 2 ^ (aBit y + 1) := add_pow_dBit_le_pow_aBit_succ hy
    omega

lemma aBit_mul_cases {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aBit (x * y) = aBit x + aBit y ∨ aBit (x * y) = aBit x + aBit y + 1 := by
  have h1 : 2 ^ (aBit x + aBit y) ≤ x * y := by
    rw [pow_add]
    exact Nat.mul_le_mul (pow_aBit_le hx) (pow_aBit_le hy)
  have h2 : x * y < 2 ^ (aBit x + aBit y + 2) := by
    have hlt := Nat.mul_lt_mul_of_lt_of_lt (lt_pow_aBit_succ x) (lt_pow_aBit_succ y)
    rw [← pow_add] at hlt
    have heq : aBit x + 1 + (aBit y + 1) = aBit x + aBit y + 2 := by omega
    rw [heq] at hlt
    exact hlt
  by_cases hmid : x * y < 2 ^ (aBit x + aBit y + 1)
  · exact Or.inl (aBit_eq_of_bounds h1 hmid)
  · push Not at hmid
    exact Or.inr (aBit_eq_of_bounds hmid h2)

/-- Natural-number Bernoulli inequality: `m ^ n + n * m ^ (n - 1) ≤ (m + 1) ^ n` for `n ≥ 1`. -/
lemma nat_bernoulli (m n : ℕ) (hn : 1 ≤ n) :
    m ^ n + n * m ^ (n - 1) ≤ (m + 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hk : 1 ≤ j + 1 := by omega
      have hih := ih hk
      have hstep : (m + 1) ^ (j + 2) = (m + 1) ^ (j + 1) * (m + 1) := pow_succ _ _
      rw [hstep]
      have hmul := Nat.mul_le_mul_right (m + 1) hih
      have h1 : (m ^ (j + 1) + (j + 1) * m ^ j) * (m + 1) =
          m ^ (j + 2) + (j + 2) * m ^ (j + 1) + (j + 1) * m ^ j := by
        ring
      have h2 : m ^ (j + 2) + (j + 2) * m ^ (j + 1) ≤
          (m ^ (j + 1) + (j + 1) * m ^ j) * (m + 1) := by
        rw [h1]; omega
      simpa using le_trans h2 hmul

-- The 7-cell partition of `ℕ+` from Hindman–Strauss Theorem 17.27 (m = 2):
def A0 : Set ℕ := {x | 1 ≤ x ∧ dBit x = 0}
def A1 : Set ℕ := {x | 1 ≤ x ∧ dBit x = 1}
def A2 : Set ℕ := {x | 1 ≤ x ∧ 2 ≤ dBit x ∧ x = 2 ^ aBit x}
def A3 : Set ℕ := {x | 1 ≤ x ∧ 2 ≤ dBit x ∧ Even (aBit x) ∧
  2 ^ aBit x < x ∧ x < 2 ^ aBit x + 2 ^ (aBit x - dBit x)}
def A4 : Set ℕ := {x | 1 ≤ x ∧ 2 ≤ dBit x ∧ Even (aBit x) ∧
  2 ^ aBit x + 2 ^ (aBit x - dBit x) ≤ x}
def A5 : Set ℕ := {x | 1 ≤ x ∧ 2 ≤ dBit x ∧ Odd (aBit x) ∧
  2 ^ (aBit x + 1) < x + 2 ^ (aBit x - dBit x)}
def A6 : Set ℕ := {x | 1 ≤ x ∧ 2 ≤ dBit x ∧ Odd (aBit x) ∧
  2 ^ aBit x < x ∧ x + 2 ^ (aBit x - dBit x) ≤ 2 ^ (aBit x + 1)}

/-- The explicit 2-coloring cell `BSet = A0 ∪ A2 ∪ A4 ∪ A6`. -/
def BSet : Set ℕ := A0 ∪ A2 ∪ A4 ∪ A6

lemma mem_seven_cells {x : ℕ} (hx : 1 ≤ x) :
    x ∈ BSet ∨ x ∈ A1 ∨ x ∈ A3 ∨ x ∈ A5 := by
  have hx0 : x ≠ 0 := by omega
  by_cases hd0 : dBit x = 0
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, hd0⟩)))
  · by_cases hd1 : dBit x = 1
    · exact Or.inr (Or.inl ⟨hx, hd1⟩)
    · have hd2 : 2 ≤ dBit x := by omega
      by_cases hpow : x = 2 ^ aBit x
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, hd2, hpow⟩)))
      · have hgt : 2 ^ aBit x < x := lt_of_le_of_ne (pow_aBit_le hx0) (Ne.symm hpow)
        rcases Nat.even_or_odd (aBit x) with hev | hodd
        · by_cases hlt : x < 2 ^ aBit x + 2 ^ (aBit x - dBit x)
          · exact Or.inr (Or.inr (Or.inl ⟨hx, hd2, hev, hgt, hlt⟩))
          · push Not at hlt
            exact Or.inl (Or.inl (Or.inr ⟨hx, hd2, hev, hlt⟩))
        · by_cases hlt : 2 ^ (aBit x + 1) < x + 2 ^ (aBit x - dBit x)
          · exact Or.inr (Or.inr (Or.inr ⟨hx, hd2, hodd, hlt⟩))
          · push Not at hlt
            exact Or.inl (Or.inr ⟨hx, hd2, hodd, hgt, hlt⟩)

lemma mem_SP2_pair {x : ℕ → ℕ} {i j : ℕ} (hij : i < j) : x i + x j ∈ SP2 x :=
  ⟨{i}, {j}, Finset.singleton_nonempty i, Finset.singleton_nonempty j,
    fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hij,
    by simp⟩

lemma mem_FP_pair {x : ℕ → ℕ} {i j : ℕ} (hij : i < j) : x i * x j ∈ FP x 0 :=
  ⟨{i, j}, Finset.insert_nonempty i {j}, fun _ _ => Nat.zero_le _,
    by rw [Finset.prod_pair (ne_of_lt hij)]⟩

lemma mem_FP_single {x : ℕ → ℕ} (i : ℕ) : x i ∈ FP x 0 :=
  ⟨{i}, Finset.singleton_nonempty i, fun _ _ => Nat.zero_le _, by simp⟩

lemma no_SP2_in_A0 {x : ℕ → ℕ} (h : SP2 x ⊆ A0) : False := by
  have h01 : x 0 + x 1 ∈ A0 := h (mem_SP2_pair (by decide : 0 < 1))
  have h02 : x 0 + x 2 ∈ A0 := h (mem_SP2_pair (by decide : 0 < 2))
  have h12 : x 1 + x 2 ∈ A0 := h (mem_SP2_pair (by decide : 1 < 2))
  have hodd : ∀ n, n ∈ A0 → n % 2 = 1 := by
    intro n ⟨hn1, hdn⟩
    have hn0 : n ≠ 0 := by omega
    have hnd : ¬ 2 ∣ n := by
      have := not_pow_dBit_succ_dvd hn0
      rw [hdn] at this
      simpa using this
    omega
  have h1 := hodd _ h01
  have h2 := hodd _ h02
  have h3 := hodd _ h12
  omega

lemma no_SP2_in_A2 {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0) (h : SP2 x ⊆ A2) : False := by
  have h01 : x 0 + x 1 ∈ A2 := h (mem_SP2_pair (by decide : 0 < 1))
  have h02 : x 0 + x 2 ∈ A2 := h (mem_SP2_pair (by decide : 0 < 2))
  have h12 : x 1 + x 2 ∈ A2 := h (mem_SP2_pair (by decide : 1 < 2))
  set p := aBit (x 0 + x 1)
  set q := aBit (x 0 + x 2)
  set r := aBit (x 1 + x 2)
  have ep : x 0 + x 1 = 2 ^ p := h01.2.2
  have eq : x 0 + x 2 = 2 ^ q := h02.2.2
  have er : x 1 + x 2 = 2 ^ r := h12.2.2
  have hlt1 : 2 ^ p < 2 ^ q := by
    rw [← ep, ← eq]; exact Nat.add_lt_add_left (hx (by decide : 1 < 2)) (x 0)
  have hlt2 : 2 ^ q < 2 ^ r := by
    rw [← eq, ← er]; exact Nat.add_lt_add_right (hx (by decide : 0 < 1)) (x 2)
  have hpq : p < q := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt1
  have hqr : q < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
  have hsum : 2 ^ p + 2 ^ q < 2 ^ r := by
    have h1 : 2 ^ p ≤ 2 ^ (r - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ q ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega]
      rw [pow_succ, mul_comm]
    have h4 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hpos : 0 < 2 ^ (r - 2) := Nat.two_pow_pos (r - 2)
    omega
  omega

lemma no_FP_in_A1 {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0) (h : FP x 0 ⊆ A1) : False := by
  have h0 : x 0 ∈ A1 := h (mem_FP_single 0)
  have h1 : x 1 ∈ A1 := h (mem_FP_single 1)
  have h01 : x 0 * x 1 ∈ A1 := h (mem_FP_pair (by decide : 0 < 1))
  have hx0ne : x 0 ≠ 0 := by omega
  have hx1ne : x 1 ≠ 0 := by
    have := hx (by decide : 0 < 1); omega
  have hd : dBit (x 0 * x 1) = dBit (x 0) + dBit (x 1) := dBit_mul hx0ne hx1ne
  rw [h0.2, h1.2, h01.2] at hd
  omega

lemma no_FP_in_A3 {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0) (h : FP x 0 ⊆ A3) : False := by
  let y0 := x 0
  let F1 : Finset ℕ := Finset.Icc 1 (aBit y0 + 1)
  have hF1ne : F1.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let y1 := ∏ i ∈ F1, x i
  have hy0 : y0 ∈ A3 := h (mem_FP_single 0)
  have hy1 : y1 ∈ A3 := h ⟨F1, hF1ne, fun _ _ => Nat.zero_le _, rfl⟩
  have hdisj : Disjoint ({0} : Finset ℕ) F1 := by
    rw [Finset.disjoint_singleton_left]
    intro hm
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hy01 : y0 * y1 ∈ A3 := by
    refine h ⟨insert 0 F1, Finset.insert_nonempty 0 F1, fun _ _ => Nat.zero_le _, ?_⟩
    rw [Finset.prod_insert (Finset.disjoint_singleton_left.mp hdisj)]
  have hy0ne : y0 ≠ 0 := by omega
  have hy1ne : y1 ≠ 0 := by have := hy1.1; omega
  have hxi_ne : ∀ i ∈ F1, x i ≠ 0 := fun i _ => by
    have := le_trans hx0 (hx.monotone (Nat.zero_le i)); omega
  have hd_y1 : aBit y0 < dBit y1 := by
    have hsum : dBit y1 = ∑ i ∈ F1, dBit (x i) := dBit_prod hxi_ne
    have hge : ∀ i ∈ F1, 2 ≤ dBit (x i) := fun i _ => (h (mem_FP_single i)).2.1
    have h1 : ∑ i ∈ F1, 2 ≤ ∑ i ∈ F1, dBit (x i) := Finset.sum_le_sum hge
    dsimp only [F1] at hsum h1
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h1
    omega
  have ha_mul : aBit (y0 * y1) = aBit y0 + aBit y1 := by
    rcases aBit_mul_cases hy0ne hy1ne with heq | heq
    · exact heq
    · exfalso
      obtain ⟨k0, hk0⟩ := hy0.2.2.1
      obtain ⟨k1, hk1⟩ := hy1.2.2.1
      obtain ⟨k01, hk01⟩ := hy01.2.2.1
      omega
  have hd_mul : dBit (y0 * y1) = dBit y0 + dBit y1 := dBit_mul hy0ne hy1ne
  have hy0_lb : 2 ^ aBit y0 + 2 ^ dBit y0 ≤ y0 := pow_aBit_add_pow_dBit_le hy0ne hy0.2.2.2.1
  have hy1_lb : 2 ^ aBit y1 < y1 := hy1.2.2.2.1
  have hprod_lb : (2 ^ aBit y0 + 2 ^ dBit y0) * 2 ^ aBit y1 < y0 * y1 :=
    Nat.mul_lt_mul_of_le_of_lt hy0_lb hy1_lb (by omega)
  have hexp : aBit (y0 * y1) - dBit (y0 * y1) ≤ dBit y0 + aBit y1 := by
    omega
  have hpow_le : 2 ^ (aBit (y0 * y1) - dBit (y0 * y1)) ≤ 2 ^ (dBit y0 + aBit y1) :=
    Nat.pow_le_pow_right (by decide) hexp
  have hcalc : (2 ^ aBit y0 + 2 ^ dBit y0) * 2 ^ aBit y1 =
      2 ^ aBit (y0 * y1) + 2 ^ (dBit y0 + aBit y1) := by
    rw [add_mul, ← pow_add, ← pow_add, ha_mul]
  have hcontra := hy01.2.2.2.2
  omega

lemma no_FP_in_A5 {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0) (h : FP x 0 ⊆ A5) : False := by
  let y0 := x 0
  let F1 : Finset ℕ := Finset.Icc 1 (aBit y0 + 1)
  have hF1ne : F1.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let y1 := ∏ i ∈ F1, x i
  have hy0 : y0 ∈ A5 := h (mem_FP_single 0)
  have hy1 : y1 ∈ A5 := h ⟨F1, hF1ne, fun _ _ => Nat.zero_le _, rfl⟩
  have hdisj : Disjoint ({0} : Finset ℕ) F1 := by
    rw [Finset.disjoint_singleton_left]
    intro hm
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hy01 : y0 * y1 ∈ A5 := by
    refine h ⟨insert 0 F1, Finset.insert_nonempty 0 F1, fun _ _ => Nat.zero_le _, ?_⟩
    rw [Finset.prod_insert (Finset.disjoint_singleton_left.mp hdisj)]
  have hy0ne : y0 ≠ 0 := by omega
  have hy1ne : y1 ≠ 0 := by have := hy1.1; omega
  have hxi_ne : ∀ i ∈ F1, x i ≠ 0 := fun i _ => by
    have := le_trans hx0 (hx.monotone (Nat.zero_le i)); omega
  have hd_y1 : aBit y0 < dBit y1 := by
    have hsum : dBit y1 = ∑ i ∈ F1, dBit (x i) := dBit_prod hxi_ne
    have hge : ∀ i ∈ F1, 2 ≤ dBit (x i) := fun i _ => (h (mem_FP_single i)).2.1
    have h1 : ∑ i ∈ F1, 2 ≤ ∑ i ∈ F1, dBit (x i) := Finset.sum_le_sum hge
    dsimp only [F1] at hsum h1
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h1
    omega
  have ha_mul : aBit (y0 * y1) = aBit y0 + aBit y1 + 1 := by
    rcases aBit_mul_cases hy0ne hy1ne with heq | heq
    · exfalso
      obtain ⟨k0, hk0⟩ := hy0.2.2.1
      obtain ⟨k1, hk1⟩ := hy1.2.2.1
      obtain ⟨k01, hk01⟩ := hy01.2.2.1
      omega
    · exact heq
  have hd_mul : dBit (y0 * y1) = dBit y0 + dBit y1 := dBit_mul hy0ne hy1ne
  have hy0_ub : y0 + 2 ^ dBit y0 ≤ 2 ^ (aBit y0 + 1) := add_pow_dBit_le_pow_aBit_succ hy0ne
  have hy1_ub : y1 < 2 ^ (aBit y1 + 1) := lt_pow_aBit_succ y1
  have hprod_ub : (y0 + 2 ^ dBit y0) * y1 < 2 ^ (aBit y0 + 1) * 2 ^ (aBit y1 + 1) :=
    Nat.mul_lt_mul_of_le_of_lt hy0_ub hy1_ub (Nat.two_pow_pos _)
  have hprod_ub2 : y0 * y1 + 2 ^ dBit y0 * 2 ^ aBit y1 < 2 ^ (aBit (y0 * y1) + 1) := by
    have h1 : 2 ^ dBit y0 * 2 ^ aBit y1 ≤ 2 ^ dBit y0 * y1 :=
      Nat.mul_le_mul_left _ (pow_aBit_le hy1ne)
    have h2 : 2 ^ (aBit y0 + 1) * 2 ^ (aBit y1 + 1) = 2 ^ (aBit (y0 * y1) + 1) := by
      rw [← pow_add, ha_mul]; congr 1; omega
    rw [add_mul] at hprod_ub
    omega
  have hexp : aBit (y0 * y1) - dBit (y0 * y1) ≤ dBit y0 + aBit y1 := by
    omega
  have hpow_le : 2 ^ (aBit (y0 * y1) - dBit (y0 * y1)) ≤ 2 ^ dBit y0 * 2 ^ aBit y1 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hexp
  have hcontra := hy01.2.2.2
  omega

/-- Product subsystem helper: given `x` with `2 ≤ x 0`, `StrictMono x`, and `∀ n ∈ SP2 x, 2 ≤ dBit n`,
there exists a product subsystem `y` with `dBit (y 0) ≥ 1`,
`∀ t, aBit (y t) + dBit (y 0) + 2 < dBit (y (t + 1))`, and `SP2 y ⊆ SP2 x`. -/
lemma exists_fast_dBit_subsystem {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0)
    (hSP : ∀ n ∈ SP2 x, 2 ≤ dBit n) :
    ∃ y : ℕ → ℕ, (∀ t, 1 ≤ y t) ∧ (∀ t, 1 ≤ dBit (y t)) ∧
      (∀ t, aBit (y t) + dBit (y 0) + 2 < dBit (y (t + 1))) ∧ SP2 y ⊆ SP2 x := by
  have hfin_odd : ∃ N0 : ℕ, ∀ t ≥ N0, 1 ≤ dBit (x t) := by
    by_contra hall
    push Not at hall
    obtain ⟨t0, _, ht0⟩ := hall 0
    obtain ⟨t1, ht1ge, ht1⟩ := hall (t0 + 1)
    obtain ⟨t2, ht2ge, ht2⟩ := hall (t1 + 1)
    have hmod : ∀ t, dBit (x t) < 1 → x t % 4 = 1 ∨ x t % 4 = 3 := by
      intro t ht
      have hxne : x t ≠ 0 := by have := le_trans hx0 (hx.monotone (Nat.zero_le t)); omega
      have hnd : ¬ 2 ∣ x t := by
        have := not_pow_dBit_succ_dvd hxne
        have hd0 : dBit (x t) = 0 := by omega
        rw [hd0] at this; simpa using this
      omega
    have hsum_mod4 : ∀ s t, s < t → (x s + x t) % 4 = 0 := by
      intro s t hst
      have hd : 2 ≤ dBit (x s + x t) := hSP _ (mem_SP2_pair hst)
      have h4 : 2 ^ 2 ∣ x s + x t := dvd_trans (Nat.pow_dvd_pow 2 hd) (pow_dBit_dvd _)
      omega
    have h0 := hmod t0 ht0
    have h1 := hmod t1 ht1
    have h2 := hmod t2 ht2
    have s01 := hsum_mod4 t0 t1 (by omega)
    have s02 := hsum_mod4 t0 t2 (by omega)
    have s12 := hsum_mod4 t1 t2 (by omega)
    omega
  obtain ⟨N0, hN0⟩ := hfin_odd
  let d0 := dBit (x N0)
  let step : (ℕ × ℕ) → (ℕ × ℕ) := fun ⟨a, b⟩ =>
    let ycur := ∏ i ∈ Finset.Icc a b, x i
    let a' := b + 1
    let b' := a' + (aBit ycur + d0 + 3)
    (a', b')
  let blk : ℕ → ℕ × ℕ := fun t => Nat.rec (N0, N0) (fun _ p => step p) t
  have hblk_succ : ∀ t, blk (t + 1) = step (blk t) := fun _ => rfl
  let y : ℕ → ℕ := fun t => ∏ i ∈ Finset.Icc (blk t).1 (blk t).2, x i
  have hblk_le : ∀ t, N0 ≤ (blk t).1 ∧ (blk t).1 ≤ (blk t).2 := by
    intro t
    induction t with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
      rw [hblk_succ]
      dsimp only [step]
      omega
  have hblk_lt : ∀ t, (blk t).2 < (blk (t + 1)).1 := fun t => Nat.lt_succ_self (blk t).2
  have hblk_mono : ∀ {s t}, s < t → (blk s).2 < (blk t).1 := by
    intro s t hst
    induction hst with
    | refl => exact hblk_lt s
    | @step m _ ih =>
      have h1 := (hblk_le m).2
      have h2 := hblk_lt m
      change (blk s).2 < (blk (m + 1)).1
      omega
  have hy_pos : ∀ t, 1 ≤ y t := by
    intro t
    exact Finset.one_le_prod fun i _ => le_trans (by omega) (le_trans hx0 (hx.monotone (Nat.zero_le i)))
  have hy_dBit : ∀ t, 1 ≤ dBit (y t) := by
    intro t
    have hne : ∀ i ∈ Finset.Icc (blk t).1 (blk t).2, x i ≠ 0 := fun i _ => by
      have := le_trans hx0 (hx.monotone (Nat.zero_le i)); omega
    rw [dBit_prod hne]
    have hmem : (blk t).1 ∈ Finset.Icc (blk t).1 (blk t).2 :=
      Finset.mem_Icc.mpr ⟨le_rfl, (hblk_le t).2⟩
    have h1 := hN0 (blk t).1 (hblk_le t).1
    have h2 : dBit (x (blk t).1) ≤ ∑ i ∈ Finset.Icc (blk t).1 (blk t).2, dBit (x i) :=
      Finset.single_le_sum (f := fun i => dBit (x i)) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hy0_dBit : dBit (y 0) = d0 := by
    simp [y, blk, d0]
  have hy_grow : ∀ t, aBit (y t) + dBit (y 0) + 2 < dBit (y (t + 1)) := by
    intro t
    have hne : ∀ i ∈ Finset.Icc (blk (t + 1)).1 (blk (t + 1)).2, x i ≠ 0 := fun i _ => by
      have := le_trans hx0 (hx.monotone (Nat.zero_le i)); omega
    rw [dBit_prod hne, hy0_dBit]
    have hge : ∀ i ∈ Finset.Icc (blk (t + 1)).1 (blk (t + 1)).2, 1 ≤ dBit (x i) := fun i hi =>
      hN0 i (le_trans (hblk_le (t + 1)).1 (Finset.mem_Icc.mp hi).1)
    have hsum := Finset.sum_le_sum hge
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hsum
    have hcard : (blk (t + 1)).2 + 1 - (blk (t + 1)).1 = aBit (y t) + d0 + 4 := by
      rw [hblk_succ]
      dsimp only [step, y]
      omega
    omega
  have hSP_sub : SP2 y ⊆ SP2 x := by
    rintro n ⟨F1, F2, hF1, hF2, hlt, rfl⟩
    let G1 : Finset ℕ := F1.biUnion fun t => Finset.Icc (blk t).1 (blk t).2
    let G2 : Finset ℕ := F2.biUnion fun t => Finset.Icc (blk t).1 (blk t).2
    have hpw : ∀ (F : Finset ℕ), Set.Pairwise (F : Set ℕ)
        (fun s t => Disjoint (Finset.Icc (blk s).1 (blk s).2) (Finset.Icc (blk t).1 (blk t).2)) := by
      intro F s _ t _ hne
      rw [Finset.disjoint_left]
      intro i his hit
      have h1 := Finset.mem_Icc.mp his
      have h2 := Finset.mem_Icc.mp hit
      rcases lt_or_gt_of_ne hne with hst | hts
      · have := hblk_mono hst; omega
      · have := hblk_mono hts; omega
    have hprod_eq : ∀ F : Finset ℕ, ∏ t ∈ F, y t = ∏ i ∈ F.biUnion (fun t => Finset.Icc (blk t).1 (blk t).2), x i := by
      intro F
      rw [Finset.prod_biUnion (hpw F)]
    have hG1ne : G1.Nonempty := by
      obtain ⟨t, ht⟩ := hF1
      exact ⟨(blk t).1, Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_Icc.mpr ⟨le_rfl, (hblk_le t).2⟩⟩⟩
    have hG2ne : G2.Nonempty := by
      obtain ⟨t, ht⟩ := hF2
      exact ⟨(blk t).1, Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_Icc.mpr ⟨le_rfl, (hblk_le t).2⟩⟩⟩
    refine ⟨G1, G2, hG1ne, hG2ne, ?_, by rw [hprod_eq F1, hprod_eq F2]⟩
    intro i hi j hj
    obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨t, ht, hjt⟩ := Finset.mem_biUnion.mp hj
    have hst : s < t := hlt s hs t ht
    have h1 := (Finset.mem_Icc.mp his).2
    have h2 := (Finset.mem_Icc.mp hjt).1
    have h3 := hblk_mono hst
    omega
  exact ⟨y, hy_pos, hy_dBit, hy_grow, hSP_sub⟩

lemma no_SP2_in_A4 {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0) (h : SP2 x ⊆ A4) : False := by
  obtain ⟨y, hy_pos, hy_dBit, hy_grow, hSPsub⟩ :=
    exists_fast_dBit_subsystem hx hx0 (fun n hn => (h hn).2.1)
  have hSPy : SP2 y ⊆ A4 := hSPsub.trans h
  have hy_ne : ∀ t, y t ≠ 0 := fun t => by have := hy_pos t; omega
  have hd_gt : ∀ t, 1 ≤ t → aBit (y 0) + dBit (y 0) + 2 < dBit (y t) := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact hy_grow 0
      | succ j =>
        have h1 := ih (by omega)
        have h2 := hy_grow (j + 1)
        have h3 : dBit (y (j + 1)) ≤ aBit (y (j + 1)) := dBit_le_aBit (hy_ne (j + 1))
        omega
  have ha_even : ∀ t, 1 ≤ t → Even (aBit (y t)) := by
    intro t ht
    have hmem : Even (aBit (y 0 + y t)) := (hSPy (mem_SP2_pair (by omega : 0 < t))).2.2.1
    have hlt : aBit (y 0) < dBit (y t) := by have := hd_gt t ht; omega
    rwa [aBit_add_of_lt (hy_ne t) hlt] at hmem
  let P : ℕ → ℕ := fun k => ∏ t ∈ Finset.Icc 1 k, y t
  let S : ℕ → ℕ := fun k => ∑ t ∈ Finset.Icc 1 k, aBit (y t)
  have hP_ne : ∀ k, P k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr fun t _ => hy_ne t
  have hP_even : ∀ k, 1 ≤ k → Even (aBit (P k)) := by
    intro k hk
    have hmem : Even (aBit (y 0 + P k)) := by
      have hm : y 0 + P k ∈ A4 := by
        refine hSPy ⟨{0}, Finset.Icc 1 k, Finset.singleton_nonempty 0,
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩, ?_, by simp [P]⟩
        intro i hi j hj
        rw [Finset.mem_singleton.mp hi]
        exact (Finset.mem_Icc.mp hj).1
      exact hm.2.2.1
    have hdP : dBit (P k) = ∑ t ∈ Finset.Icc 1 k, dBit (y t) :=
      dBit_prod fun t _ => hy_ne t
    have hlt : aBit (y 0) < dBit (P k) := by
      rw [hdP]
      have h1 : dBit (y 1) ≤ ∑ t ∈ Finset.Icc 1 k, dBit (y t) :=
        Finset.single_le_sum (f := fun t => dBit (y t)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
      have h2 := hd_gt 1 le_rfl
      omega
    rwa [aBit_add_of_lt (hP_ne k) hlt] at hmem
  let s := dBit (y 0) + 1
  have hex : ∃ t, 1 ≤ t ∧ y t < 2 ^ aBit (y t) + 2 ^ (aBit (y t) - s) := by
    by_contra hall
    push Not at hall
    have hmul_step : ∀ k, 2 ^ S k * (2 ^ s + 1) ^ k ≤ P k * (2 ^ s) ^ k := by
      intro k
      induction k with
      | zero => simp [P, S]
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        have hPsucc : P (k + 1) = y (k + 1) * P k := by
          simp only [P, hIcc, Finset.prod_insert hnot]
        have hSsucc : S (k + 1) = aBit (y (k + 1)) + S k := by
          simp only [S, hIcc, Finset.sum_insert hnot]
        have hs_le : s ≤ aBit (y (k + 1)) := by
          have h1 := hd_gt (k + 1) (by omega)
          have h2 := dBit_le_aBit (hy_ne (k + 1))
          omega
        have hy_ge : 2 ^ aBit (y (k + 1)) * (2 ^ s + 1) ≤ y (k + 1) * 2 ^ s := by
          have hlb := hall (k + 1) (by omega)
          have hmul := Nat.mul_le_mul_right (2 ^ s) hlb
          have hpow : 2 ^ (aBit (y (k + 1)) - s) * 2 ^ s = 2 ^ aBit (y (k + 1)) := by
            rw [← pow_add, Nat.sub_add_cancel hs_le]
          rw [add_mul, hpow] at hmul
          linarith
        have hL : 2 ^ S (k + 1) * (2 ^ s + 1) ^ (k + 1) =
            (2 ^ aBit (y (k + 1)) * (2 ^ s + 1)) * (2 ^ S k * (2 ^ s + 1) ^ k) := by
          rw [hSsucc, pow_add, pow_succ]; ring
        have hR : P (k + 1) * (2 ^ s) ^ (k + 1) =
            (y (k + 1) * 2 ^ s) * (P k * (2 ^ s) ^ k) := by
          rw [hPsucc, pow_succ]; ring
        rw [hL, hR]
        exact Nat.mul_le_mul hy_ge ih
    let L := 2 ^ s
    have hLpos : 1 ≤ L := Nat.two_pow_pos s
    have hbern : 2 * L ^ L ≤ (L + 1) ^ L := by
      have hb := nat_bernoulli L L hLpos
      have hpow : L * L ^ (L - 1) = L ^ L := by
        cases hL : L with
        | zero => omega
        | succ j => simp [pow_succ, mul_comm]
      linarith
    have hPL : 2 ^ (S L + 1) ≤ P L := by
      have h1 : 2 ^ S L * (L + 1) ^ L ≤ P L * L ^ L := hmul_step L
      have h2 : 2 ^ S L * (2 * L ^ L) ≤ 2 ^ S L * (L + 1) ^ L :=
        Nat.mul_le_mul_left _ hbern
      have h3 : 2 ^ (S L + 1) * L ^ L ≤ P L * L ^ L := by
        calc 2 ^ (S L + 1) * L ^ L = 2 ^ S L * (2 * L ^ L) := by rw [pow_succ]; ring
          _ ≤ 2 ^ S L * (L + 1) ^ L := h2
          _ ≤ P L * L ^ L := h1
      exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (Nat.two_pow_pos s))
    have hexk : ∃ k, 1 ≤ k ∧ 2 ^ (S k + 1) ≤ P k := ⟨L, hLpos, hPL⟩
    classical
    let k := Nat.find hexk
    have hk_spec : 1 ≤ k ∧ 2 ^ (S k + 1) ≤ P k := Nat.find_spec hexk
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      have hP1 : P 1 = y 1 := by simp [P]
      have hS1 : S 1 = aBit (y 1) := by simp [S]
      have hlt1 : y 1 < 2 ^ (aBit (y 1) + 1) := lt_pow_aBit_succ (y 1)
      rw [hk1, hP1, hS1] at hk_spec
      omega
    have hk_prev : P (k - 1) < 2 ^ (S (k - 1) + 1) := by
      have hmin := Nat.find_min hexk (show k - 1 < k by omega)
      push Not at hmin
      exact hmin (by omega)
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    have hPk_eq : P k = y k * P (k - 1) := by simp only [P, hIcc, Finset.prod_insert hnot]
    have hSk_eq : S k = aBit (y k) + S (k - 1) := by simp only [S, hIcc, Finset.sum_insert hnot]
    have hPk_ub : P k < 2 ^ (S k + 2) := by
      rw [hPk_eq]
      have hmul := Nat.mul_lt_mul_of_lt_of_lt (lt_pow_aBit_succ (y k)) hk_prev
      rw [← pow_add] at hmul
      have heq : aBit (y k) + 1 + (S (k - 1) + 1) = S k + 2 := by omega
      rw [heq] at hmul
      exact hmul
    have haPk : aBit (P k) = S k + 1 := aBit_eq_of_bounds hk_spec.2 hPk_ub
    have hSk_even : Even (S k) := by
      change Even (∑ t ∈ Finset.Icc 1 k, aBit (y t))
      have : ∀ F : Finset ℕ, (∀ t ∈ F, Even (aBit (y t))) → Even (∑ t ∈ F, aBit (y t)) := by
        intro F hF
        induction F using Finset.induction_on with
        | empty => exact ⟨0, rfl⟩
        | @insert a s has ih =>
          rw [Finset.sum_insert has]
          exact (hF a (Finset.mem_insert_self a s)).add
            (ih fun t ht => hF t (Finset.mem_insert_of_mem ht))
      exact this _ fun t ht => ha_even t (Finset.mem_Icc.mp ht).1
    have hPk_ev := hP_even k hk_spec.1
    rw [haPk] at hPk_ev
    obtain ⟨m1, hm1⟩ := hSk_even
    obtain ⟨m2, hm2⟩ := hPk_ev
    omega
  obtain ⟨t, ht1, hyt⟩ := hex
  have hmem : y 0 + y t ∈ A4 := hSPy (mem_SP2_pair (by omega : 0 < t))
  have hd_gt_t := hd_gt t ht1
  have ha_eq : aBit (y 0 + y t) = aBit (y t) := aBit_add_of_lt (hy_ne t) (by omega)
  have hd_eq : dBit (y 0 + y t) = dBit (y 0) :=
    dBit_add_of_lt (hy_ne 0) (by have := dBit_le_aBit (hy_ne 0); omega)
  have hy0_ub : y 0 < 2 ^ (aBit (y t) - s) := by
    have h1 : y 0 < 2 ^ (aBit (y 0) + 1) := lt_pow_aBit_succ (y 0)
    have h2 : aBit (y 0) + 1 ≤ aBit (y t) - s := by
      have := dBit_le_aBit (hy_ne t); omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
  have hpow_add : 2 ^ (aBit (y t) - s) + 2 ^ (aBit (y t) - s) = 2 ^ (aBit (y t) - dBit (y 0)) := by
    have hs_le : s ≤ aBit (y t) := by have := dBit_le_aBit (hy_ne t); omega
    have heq : aBit (y t) - dBit (y 0) = (aBit (y t) - s) + 1 := by omega
    rw [heq, pow_succ]; ring
  have hcontra := hmem.2.2.2
  rw [ha_eq, hd_eq] at hcontra
  omega

lemma no_SP2_in_A6 {x : ℕ → ℕ} (hx : StrictMono x) (hx0 : 2 ≤ x 0) (h : SP2 x ⊆ A6) : False := by
  obtain ⟨y, hy_pos, hy_dBit, hy_grow, hSPsub⟩ :=
    exists_fast_dBit_subsystem hx hx0 (fun n hn => (h hn).2.1)
  have hSPy : SP2 y ⊆ A6 := hSPsub.trans h
  have hy_ne : ∀ t, y t ≠ 0 := fun t => by have := hy_pos t; omega
  have hd_gt : ∀ t, 1 ≤ t → aBit (y 0) + dBit (y 0) + 2 < dBit (y t) := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact hy_grow 0
      | succ j =>
        have h1 := ih (by omega)
        have h2 := hy_grow (j + 1)
        have h3 : dBit (y (j + 1)) ≤ aBit (y (j + 1)) := dBit_le_aBit (hy_ne (j + 1))
        omega
  have ha_odd : ∀ t, 1 ≤ t → Odd (aBit (y t)) := by
    intro t ht
    have hmem : Odd (aBit (y 0 + y t)) := (hSPy (mem_SP2_pair (by omega : 0 < t))).2.2.1
    have hlt : aBit (y 0) < dBit (y t) := by have := hd_gt t ht; omega
    rwa [aBit_add_of_lt (hy_ne t) hlt] at hmem
  let P : ℕ → ℕ := fun k => ∏ t ∈ Finset.Icc 1 k, y t
  let S : ℕ → ℕ := fun k => ∑ t ∈ Finset.Icc 1 k, aBit (y t)
  have hP_ne : ∀ k, P k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr fun t _ => hy_ne t
  have hP_odd : ∀ k, 1 ≤ k → Odd (aBit (P k)) := by
    intro k hk
    have hmem : Odd (aBit (y 0 + P k)) := by
      have hm : y 0 + P k ∈ A6 := by
        refine hSPy ⟨{0}, Finset.Icc 1 k, Finset.singleton_nonempty 0,
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩, ?_, by simp [P]⟩
        intro i hi j hj
        rw [Finset.mem_singleton.mp hi]
        exact (Finset.mem_Icc.mp hj).1
      exact hm.2.2.1
    have hdP : dBit (P k) = ∑ t ∈ Finset.Icc 1 k, dBit (y t) :=
      dBit_prod fun t _ => hy_ne t
    have hlt : aBit (y 0) < dBit (P k) := by
      rw [hdP]
      have h1 : dBit (y 1) ≤ ∑ t ∈ Finset.Icc 1 k, dBit (y t) :=
        Finset.single_le_sum (f := fun t => dBit (y t)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
      have h2 := hd_gt 1 le_rfl
      omega
    rwa [aBit_add_of_lt (hP_ne k) hlt] at hmem
  let s := dBit (y 0) + 1
  have hex : ∃ t, 1 ≤ t ∧ 2 ^ (aBit (y t) + 1) < y t + 2 ^ (aBit (y t) - dBit (y 0)) := by
    by_contra hall
    push Not at hall
    let m := 2 ^ s - 1
    have hm_pos : 1 ≤ m := by
      have : 2 ≤ 2 ^ s := by
        have h1 : 1 ≤ s := by omega
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) h1
      omega
    have hm_succ : m + 1 = 2 ^ s := by
      have : 1 ≤ 2 ^ s := Nat.two_pow_pos s
      omega
    have hmul_step : ∀ k, P k * (m + 1) ^ k ≤ 2 ^ (S k + k) * m ^ k := by
      intro k
      induction k with
      | zero => simp [P, S]
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        have hPsucc : P (k + 1) = y (k + 1) * P k := by
          simp only [P, hIcc, Finset.prod_insert hnot]
        have hSsucc : S (k + 1) = aBit (y (k + 1)) + S k := by
          simp only [S, hIcc, Finset.sum_insert hnot]
        have hs_le : s ≤ aBit (y (k + 1)) := by
          have h1 := hd_gt (k + 1) (by omega)
          have h2 := dBit_le_aBit (hy_ne (k + 1))
          omega
        have hy_le : y (k + 1) * (m + 1) ≤ 2 ^ (aBit (y (k + 1)) + 1) * m := by
          have hub := hall (k + 1) (by omega)
          have hmul := Nat.mul_le_mul_right (2 ^ s) hub
          have hpow : 2 ^ (aBit (y (k + 1)) - dBit (y 0)) * 2 ^ s = 2 ^ (aBit (y (k + 1)) + 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [add_mul, hpow, ← hm_succ] at hmul
          have hdist : 2 ^ (aBit (y (k + 1)) + 1) * (m + 1) =
              2 ^ (aBit (y (k + 1)) + 1) * m + 2 ^ (aBit (y (k + 1)) + 1) := by ring
          omega
        have hL : P (k + 1) * (m + 1) ^ (k + 1) = (y (k + 1) * (m + 1)) * (P k * (m + 1) ^ k) := by
          rw [hPsucc, pow_succ]; ring
        have hR : 2 ^ (S (k + 1) + (k + 1)) * m ^ (k + 1) =
            (2 ^ (aBit (y (k + 1)) + 1) * m) * (2 ^ (S k + k) * m ^ k) := by
          have hexp : S (k + 1) + (k + 1) = (aBit (y (k + 1)) + 1) + (S k + k) := by omega
          rw [hexp, pow_add, pow_succ]; ring
        rw [hL, hR]
        exact Nat.mul_le_mul hy_le ih
    let L := m + 1
    have hLpos : 1 ≤ L := by omega
    have hbern : 2 * m ^ L < (m + 1) ^ L := by
      have hb := nat_bernoulli m L hLpos
      have hpow : m ^ L + L * m ^ (L - 1) = 2 * m ^ L + m ^ m := by
        have h1 : L - 1 = m := by omega
        rw [h1]
        have h2 : m ^ (m + 1) = m * m ^ m := by rw [pow_succ, mul_comm]
        have h3 : (m + 1) * m ^ m = m * m ^ m + m ^ m := by ring
        dsimp only [L]
        linarith
      have hpos : 0 < m ^ m := Nat.pow_pos (by omega)
      linarith
    have hPL : P L < 2 ^ (S L + L - 1) := by
      have h1 := hmul_step L
      have hPpos : 0 < P L := Nat.pos_of_ne_zero (hP_ne L)
      have h2 : P L * (2 * m ^ L) < P L * (m + 1) ^ L :=
        Nat.mul_lt_mul_of_pos_left hbern hPpos
      have h3 : P L * (2 * m ^ L) < 2 ^ (S L + L) * m ^ L := lt_of_lt_of_le h2 h1
      have h4 : 2 ^ (S L + L) = 2 * 2 ^ (S L + L - 1) := by
        conv_lhs => rw [show S L + L = (S L + L - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      rw [h4] at h3
      have h5 : (2 * P L) * m ^ L < (2 * 2 ^ (S L + L - 1)) * m ^ L := by linarith
      have h6 : 2 * P L < 2 * 2 ^ (S L + L - 1) :=
        Nat.lt_of_mul_lt_mul_right h5
      omega
    have hexk : ∃ k, 1 ≤ k ∧ P k < 2 ^ (S k + k - 1) := ⟨L, hLpos, hPL⟩
    classical
    let k := Nat.find hexk
    have hk_spec : 1 ≤ k ∧ P k < 2 ^ (S k + k - 1) := Nat.find_spec hexk
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      have hP1 : P 1 = y 1 := by simp [P]
      have hS1 : S 1 = aBit (y 1) := by simp [S]
      have hlb1 : 2 ^ aBit (y 1) ≤ y 1 := pow_aBit_le (hy_ne 1)
      rw [hk1, hP1, hS1] at hk_spec
      simp only [add_tsub_cancel_right] at hk_spec
      omega
    have hk_prev : 2 ^ (S (k - 1) + (k - 1) - 1) ≤ P (k - 1) := by
      have hmin := Nat.find_min hexk (show k - 1 < k by omega)
      push Not at hmin
      exact hmin (by omega)
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    have hPk_eq : P k = y k * P (k - 1) := by simp only [P, hIcc, Finset.prod_insert hnot]
    have hSk_eq : S k = aBit (y k) + S (k - 1) := by simp only [S, hIcc, Finset.sum_insert hnot]
    have hPk_lb : 2 ^ (S k + k - 2) ≤ P k := by
      rw [hPk_eq]
      have hmul := Nat.mul_le_mul (pow_aBit_le (hy_ne k)) hk_prev
      rw [← pow_add] at hmul
      have heq : aBit (y k) + (S (k - 1) + (k - 1) - 1) = S k + k - 2 := by omega
      rw [heq] at hmul
      exact hmul
    have hPk_ub : P k < 2 ^ ((S k + k - 2) + 1) := by
      have heq : (S k + k - 2) + 1 = S k + k - 1 := by omega
      rw [heq]
      exact hk_spec.2
    have haPk : aBit (P k) = S k + k - 2 := aBit_eq_of_bounds hPk_lb hPk_ub
    have hSk_par : S k % 2 = k % 2 := by
      have haux : ∀ n, (∑ t ∈ Finset.Icc 1 n, aBit (y t)) % 2 = n % 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn : n + 1 ∉ Finset.Icc 1 n := by simp
          rw [hI, Finset.sum_insert hn]
          obtain ⟨q, hq⟩ := ha_odd (n + 1) (by omega)
          omega
      exact haux k
    have hPk_od := hP_odd k hk_spec.1
    rw [haPk] at hPk_od
    obtain ⟨q, hq⟩ := hPk_od
    omega
  obtain ⟨t, ht1, hyt⟩ := hex
  have hmem : y 0 + y t ∈ A6 := hSPy (mem_SP2_pair (by omega : 0 < t))
  have hd_gt_t := hd_gt t ht1
  have ha_eq : aBit (y 0 + y t) = aBit (y t) := aBit_add_of_lt (hy_ne t) (by omega)
  have hd_eq : dBit (y 0 + y t) = dBit (y 0) :=
    dBit_add_of_lt (hy_ne 0) (by have := dBit_le_aBit (hy_ne 0); omega)
  have hcontra := hmem.2.2.2.2
  rw [ha_eq, hd_eq] at hcontra
  omega

/-- Explicit 2-coloring of `ℕ` refuting Erdős Problem 1198. -/
noncomputable def erdos1198Coloring : ℕ → Fin 2 :=
  fun n => @ite _ (n ∈ BSet) (Classical.propDecidable _) 0 1

/-- Main theorem (exact upstream signature of `FormalConjectures/ErdosProblems/1198.lean`):
There is no guarantee of an infinite strictly increasing positive sequence whose non-singleton
sums-of-products are all monochromatic under every 2-coloring of `ℕ`. -/
theorem erdos_1198 :
    ¬ ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
      ∀ (k : ℕ) (S : Fin k → Finset ℕ), 0 < k → (∀ j, (S j).Nonempty) →
        Pairwise (fun j j' => Disjoint (S j) (S j')) → ¬ (k = 1 ∧ ∀ j, #(S j) = 1) →
        c (∑ j, ∏ i ∈ S j, a i) = col := by
  intro hall
  obtain ⟨a, ha_mono, ha0, col, hcol⟩ := hall erdos1198Coloring
  let b : ℕ → ℕ := fun n => a (2 * n) * a (2 * n + 1)
  have hb_mono : StrictMono b := by
    intro m n hmn
    have h1 : a (2 * m) < a (2 * n) := ha_mono (by omega)
    have h2 : a (2 * m + 1) < a (2 * n + 1) := ha_mono (by omega)
    exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hb0 : 2 ≤ b 0 := by
    have h1 : 1 ≤ a 0 := ha0
    have h2 : a 0 < a 1 := ha_mono (by decide : 0 < 1)
    dsimp only [b]
    nlinarith
  have hFP_col : ∀ n ∈ FP b 0, erdos1198Coloring n = col := by
    rintro n ⟨F, hFne, _, rfl⟩
    let U : Finset ℕ := F.biUnion fun i => {2 * i, 2 * i + 1}
    have hpw : Set.Pairwise (F : Set ℕ) (fun i j => Disjoint ({2 * i, 2 * i + 1} : Finset ℕ) {2 * j, 2 * j + 1}) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro u hui huj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hui huj
      omega
    have hprod : ∏ i ∈ F, b i = ∏ u ∈ U, a u := by
      rw [Finset.prod_biUnion hpw]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_pair (by omega : 2 * i ≠ 2 * i + 1)]
    have hUne : U.Nonempty := by
      obtain ⟨i, hi⟩ := hFne
      exact ⟨2 * i, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_self _ _⟩⟩
    have hUcard : #(U) ≠ 1 := by
      obtain ⟨i, hi⟩ := hFne
      have h1 : 2 * i ∈ U := Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_self _ _⟩
      have h2 : 2 * i + 1 ∈ U := Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hsub : ({2 * i, 2 * i + 1} : Finset ℕ) ⊆ U := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (by omega : 2 * i ≠ 2 * i + 1)] at hle
      omega
    have hres := hcol 1 (fun _ => U) (by decide) (fun _ => hUne)
      (fun j j' hne => absurd (Subsingleton.elim j j') hne)
      (fun ⟨_, hcard⟩ => hUcard (hcard ⟨0, by decide⟩))
    simpa [hprod] using hres
  have hSP2_col : ∀ n ∈ SP2 b, erdos1198Coloring n = col := by
    rintro n ⟨F1, F2, hF1ne, hF2ne, hlt, rfl⟩
    let U1 : Finset ℕ := F1.biUnion fun i => {2 * i, 2 * i + 1}
    let U2 : Finset ℕ := F2.biUnion fun i => {2 * i, 2 * i + 1}
    have hpw : ∀ F : Finset ℕ, Set.Pairwise (F : Set ℕ)
        (fun i j => Disjoint ({2 * i, 2 * i + 1} : Finset ℕ) {2 * j, 2 * j + 1}) := by
      intro F i _ j _ hij
      rw [Finset.disjoint_left]
      intro u hui huj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hui huj
      omega
    have hprod1 : ∏ i ∈ F1, b i = ∏ u ∈ U1, a u := by
      rw [Finset.prod_biUnion (hpw F1)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_pair (by omega : 2 * i ≠ 2 * i + 1)]
    have hprod2 : ∏ i ∈ F2, b i = ∏ u ∈ U2, a u := by
      rw [Finset.prod_biUnion (hpw F2)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_pair (by omega : 2 * i ≠ 2 * i + 1)]
    have hU1ne : U1.Nonempty := by
      obtain ⟨i, hi⟩ := hF1ne
      exact ⟨2 * i, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_self _ _⟩⟩
    have hU2ne : U2.Nonempty := by
      obtain ⟨i, hi⟩ := hF2ne
      exact ⟨2 * i, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_self _ _⟩⟩
    have hdisj : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨i, hi, hui⟩ := Finset.mem_biUnion.mp hu1
      obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hu2
      have hij : i < j := hlt i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hui huj
      omega
    let S : Fin 2 → Finset ℕ := fun j => if j.1 = 0 then U1 else U2
    have hSne : ∀ j : Fin 2, (S j).Nonempty := by
      intro ⟨j, hj⟩
      match j, hj with
      | 0, _ => exact hU1ne
      | 1, _ => exact hU2ne
    have hSpw : Pairwise (fun j j' => Disjoint (S j) (S j')) := by
      intro ⟨j, hj⟩ ⟨j', hj'⟩ hne
      match j, hj, j', hj' with
      | 0, _, 0, _ => exact absurd rfl hne
      | 0, _, 1, _ => exact hdisj
      | 1, _, 0, _ => exact hdisj.symm
      | 1, _, 1, _ => exact absurd rfl hne
    have hres := hcol 2 S (by decide) hSne hSpw (by omega)
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hsum : ∑ j : Fin 2, ∏ u ∈ S j, a u = (∏ u ∈ U1, a u) + (∏ u ∈ U2, a u) := by
      rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      rfl
    rw [hsum, ← hprod1, ← hprod2] at hres
    exact hres
  obtain ⟨p, hpp, hpFP, hpNP⟩ := exists_idempotent_in_FP hb_mono hb0
  have hpSP2 : SP2 b ∈ uadd p p := SP2_mem_uadd hpFP
  rcases col with ⟨cval, hcval⟩
  match cval, hcval with
  | 0, _ =>
    have hsub : SP2 b ⊆ BSet := by
      intro n hn
      have hc := hSP2_col n hn
      dsimp only [erdos1198Coloring] at hc
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hc
      have hval := congrArg Fin.val hc
      simp at hval
    have hBmem : BSet ∈ uadd p p := (uadd p p).sets_of_superset hpSP2 hsub
    rcases Ultrafilter.union_mem_iff.mp hBmem with h024 | h6
    · rcases Ultrafilter.union_mem_iff.mp h024 with h02 | h4
      · rcases Ultrafilter.union_mem_iff.mp h02 with h0 | h2
        · obtain ⟨y, _, _, hy⟩ := exists_SP2_subset_of_idempotent hpp hpNP h0
          exact no_SP2_in_A0 hy
        · obtain ⟨y, hy_mono, hy0, hy⟩ := exists_SP2_subset_of_idempotent hpp hpNP h2
          exact no_SP2_in_A2 hy_mono hy0 hy
      · obtain ⟨y, hy_mono, hy0, hy⟩ := exists_SP2_subset_of_idempotent hpp hpNP h4
        exact no_SP2_in_A4 hy_mono hy0 hy
    · obtain ⟨y, hy_mono, hy0, hy⟩ := exists_SP2_subset_of_idempotent hpp hpNP h6
      exact no_SP2_in_A6 hy_mono hy0 hy
  | 1, _ =>
    have hsub : FP b 0 ⊆ A1 ∪ A3 ∪ A5 := by
      intro n hn
      have hc := hFP_col n hn
      dsimp only [erdos1198Coloring] at hc
      have hnot : n ∉ BSet := by
        intro hin
        simp only [hin, ↓reduceIte] at hc
        have hval := congrArg Fin.val hc
        simp at hval
      have hn1 : 1 ≤ n := by
        rcases hn with ⟨F, _, _, rfl⟩
        exact Finset.one_le_prod fun i _ => le_trans (by omega) (le_trans hb0 (hb_mono.monotone (Nat.zero_le i)))
      rcases mem_seven_cells hn1 with hB | h1 | h3 | h5
      · exact absurd hB hnot
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h5
    have hCmem : A1 ∪ A3 ∪ A5 ∈ p := p.sets_of_superset (hpFP 0) hsub
    rcases Ultrafilter.union_mem_iff.mp hCmem with h13 | h5
    · rcases Ultrafilter.union_mem_iff.mp h13 with h1 | h3
      · obtain ⟨y, hy_mono, hy0, hy⟩ := exists_FP_subset_of_idempotent hpp hpNP h1
        exact no_FP_in_A1 hy_mono hy0 hy
      · obtain ⟨y, hy_mono, hy0, hy⟩ := exists_FP_subset_of_idempotent hpp hpNP h3
        exact no_FP_in_A3 hy_mono hy0 hy
    · obtain ⟨y, hy_mono, hy0, hy⟩ := exists_FP_subset_of_idempotent hpp hpNP h5
      exact no_FP_in_A5 hy_mono hy0 hy

end

#print axioms erdos_1198
-- 'Erdos1198.erdos_1198' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1198
