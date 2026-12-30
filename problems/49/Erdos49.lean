import Mathlib

set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false

namespace Erdos49

attribute [local fun_prop] Continuous.const_cpow
attribute [local fun_prop] measurable_from_top

/-
# Problem Description

Erdős Problem 49: how large can `A ⊆ {1, ..., N}` be if Euler's totient is strictly
increasing along `A` in the ambient order? `erdos_49` proves the largest such `A` has
size `o(N)`.

Proved by Tao, who established the sharp bound `|A| ≤ (1 + O((log log N)^5 / log N)) π(N)`
for the weaker hypothesis of a weakly increasing totient. The formalisation proves Erdős's
`|A| = o(N)` conclusion unconditionally, via the density-one theorem that every fixed prime
eventually divides almost all totient values.

`TotientStrictOn A` is `∀ m ∈ A, ∀ n ∈ A, m < n → Nat.totient m < Nat.totient n`,
`strictFamilies N` collects the subsets of `Finset.Icc 1 N` satisfying it, and
`strictMaximum N` is the largest cardinality among them, so the conclusion
`(fun N ↦ (strictMaximum N : ℝ)) =o[atTop] (fun N ↦ (N : ℝ))` is exactly `|A| = o(N)`.

Declarations that `erdos_49` does not depend on have been removed.
-/
/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Fibre.lean` -/

section
open scoped BigOperators

open _root_.Finset

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/Util/Density.lean` -/

section
/-
Copyright (c) 2025 The Formal Conjectures Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors
-/

/-!
# Density Utilities

Original license: Apache 2.0. This file has been modified.

Definitions and elementary facts for upper, lower, and natural density relative to
locally finite ordered intervals.
-/

open _root_.Filter

open scoped _root_.Topology

section
open _root_.Set

open _root_.Set in
/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
private noncomputable abbrev _root_.Set.partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

open _root_.Set in
/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
private def _root_.Set.HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

open _root_.Set in
/-- In a non-trivial partial order with a least element, the set of all
elements has density one. -/
@[simp]
private theorem _root_.Set.HasDensity.univ {β : Type*} [PartialOrder β] [LocallyFiniteOrder β] [OrderBot β] [Nontrivial β] :
    (@Set.univ β).HasDensity 1 := by
  by_cases h : atTop (α := β) = ⊥
  · simp [h, HasDensity]
  · simp only [HasDensity, partialDensity, univ_inter, inter_univ]
    obtain ⟨b, hb⟩ : ∃ b : β, ⊥ < b := by
      obtain ⟨x, hx⟩ := exists_ne (⊥ : β)
      exact ⟨x, bot_lt_iff_ne_bot.mpr hx⟩
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_ge_atTop b).mono fun n hn ↦ by
      have hbot : (⊥ : β) ∈ Iio n := hb.trans_le hn
      have hncard : (Iio n).ncard ≠ 0 := by
        exact Set.ncard_ne_zero_of_mem hbot
      exact (div_self <| mod_cast hncard).symm

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos697/Erdos697FiniteModel.lean` -/

section
/-!
# Finite periodic probability model for Erdős 697

Every predicate on `ZMod q` determines a periodic set of natural numbers.
This file proves that its natural density is exactly the normalized finite
cardinality.  It is the bridge between finite CRT counting and the density
appearing in Problem 697.
-/

open _root_.Filter _root_.Set
open scoped _root_.Topology BigOperators

namespace Erdos697.FiniteModel

noncomputable section

private theorem hasDensity_of_counting_error
    (S : Set ℕ) (c C : ℝ)
    (h : ∀ n, |((S ∩ Set.Iio n).ncard : ℝ) - c * n| ≤ C) :
    S.HasDensity c := by
  rw [Set.HasDensity]
  have hzero : Tendsto
      (fun n : ℕ => (((S ∩ Set.Iio n).ncard : ℝ) - c * n) / n)
      atTop (𝓝 0) := by
    exact squeeze_zero_norm
      (fun n => by
        simpa [abs_div] using
          div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg n))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simpa only [zero_add] using (hzero.add_const c).congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have hIio : (Set.Iio n).ncard = n := by simp
    rw [hIio]
    field_simp
    ring)

private theorem hasDensity_union_of_disjoint
    {S T : Set ℕ} {s t : ℝ} (hS : S.HasDensity s)
    (hT : T.HasDensity t) (hdisj : Disjoint S T) :
    (S ∪ T).HasDensity (s + t) := by
  rw [Set.HasDensity] at hS hT ⊢
  apply (hS.add hT).congr'
  filter_upwards with n
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have hST : Disjoint (S ∩ Set.Iio n) (T ∩ Set.Iio n) :=
    hdisj.mono inter_subset_left inter_subset_left
  rw [show (S ∪ T) ∩ Set.Iio n =
      (S ∩ Set.Iio n) ∪ (T ∩ Set.Iio n) by ext; aesop]
  rw [Set.ncard_union_eq hST]
  push_cast
  ring

private def residueClass (q : ℕ) (a : ZMod q) : Set ℕ :=
  {n | (n : ZMod q) = a}

private theorem residueClass_hasDensity {q : ℕ} (hq : 0 < q)
    (a : ZMod q) :
    (residueClass q a).HasDensity (1 / (q : ℝ)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  apply hasDensity_of_counting_error _ _ 2
  intro n
  have hcard : (residueClass q a ∩ Set.Iio n).ncard =
      n.count (fun k => k ≡ a.val [MOD q]) := by
    rw [Nat.count_eq_card_filter_range]
    rw [show residueClass q a ∩ Set.Iio n =
        ↑((Finset.range n).filter (fun k => k ≡ a.val [MOD q])) by
      ext k
      simp only [Set.mem_inter_iff, residueClass, Set.mem_setOf_eq,
        Set.mem_Iio, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hk, hkn⟩
        rw [← ZMod.natCast_zmod_val a] at hk
        exact ⟨hkn, (ZMod.natCast_eq_natCast_iff k a.val q).mp hk⟩
      · rintro ⟨hkn, hk⟩
        have hk' := (ZMod.natCast_eq_natCast_iff k a.val q).mpr hk
        rw [ZMod.natCast_zmod_val a] at hk'
        exact ⟨hk', hkn⟩]
    exact Set.ncard_coe_finset _
  rw [hcard, Nat.count_modEq_card n hq a.val]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdivle : (((n / q : ℕ) : ℝ)) ≤ (n : ℝ) / q := Nat.cast_div_le
  have hnDecomp : (n : ℝ) = (q : ℝ) * (n / q : ℕ) + (n % q : ℕ) := by
    exact_mod_cast (Nat.div_add_mod n q).symm
  have hrem : ((n % q : ℕ) : ℝ) / q < 1 := by
    apply (div_lt_one hqR).2
    exact_mod_cast Nat.mod_lt n hq
  have hdivlt : (n : ℝ) / q < (n / q : ℕ) + 1 := by
    calc
      (n : ℝ) / q =
          ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) / q := by
            rw [hnDecomp]
            field_simp
      _ < (n / q : ℕ) + 1 := by linarith
  have hscale : (1 / (q : ℝ)) * n = (n : ℝ) / q := by ring
  rw [hscale]
  split_ifs with hrem
  · push_cast
    rw [abs_le]
    constructor <;> nlinarith
  · push_cast
    rw [abs_le]
    constructor <;> nlinarith

private def unionResidueClasses (q : ℕ) (R : Finset (ZMod q)) : Set ℕ :=
  {n | (n : ZMod q) ∈ R}

private theorem unionResidueClasses_insert {q : ℕ} {a : ZMod q}
    {R : Finset (ZMod q)} (ha : a ∉ R) :
    unionResidueClasses q (insert a R) =
      residueClass q a ∪ unionResidueClasses q R := by
  ext n
  simp [unionResidueClasses, residueClass]

private theorem residueClass_disjoint_unionResidueClasses {q : ℕ}
    {a : ZMod q} {R : Finset (ZMod q)} (ha : a ∉ R) :
    Disjoint (residueClass q a) (unionResidueClasses q R) := by
  rw [Set.disjoint_left]
  intro n hna hnR
  change (n : ZMod q) = a at hna
  change (n : ZMod q) ∈ R at hnR
  rw [hna] at hnR
  exact ha hnR

theorem unionResidueClasses_hasDensity {q : ℕ} (hq : 0 < q)
    (R : Finset (ZMod q)) :
    (unionResidueClasses q R).HasDensity ((R.card : ℝ) / q) := by
  classical
  induction R using Finset.induction with
  | empty =>
      simp [unionResidueClasses, Set.HasDensity, Set.partialDensity]
  | @insert a R ha ih =>
      rw [unionResidueClasses_insert ha]
      have h := hasDensity_union_of_disjoint
        (residueClass_hasDensity hq a) ih
        (residueClass_disjoint_unionResidueClasses ha)
      convert h using 1
      simp only [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring

/-- A predicate on `ZMod q`, sampled by natural numbers, has density equal
to its normalized finite counting probability. -/
theorem zmodPredicate_hasDensity {q : ℕ} [NeZero q] (hq : 0 < q)
    (A : ZMod q → Prop) [DecidablePred A] :
    {n : ℕ | A (n : ZMod q)}.HasDensity
      (((Finset.univ.filter A).card : ℝ) / q) := by
  simpa [unionResidueClasses] using
    unionResidueClasses_hasDensity hq (Finset.univ.filter A)

end

end Erdos697.FiniteModel

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos697/Erdos697Bernoulli.lean` -/

section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Sharp finite Bernoulli tail estimates for Erdős Problem 697

The CRT model in the main argument gives independent, non-identically
distributed Bernoulli variables.  The lemmas below prove Chernoff bounds
directly as identities and inequalities between finite sums over a
powerset.  The cutoff ratios are arbitrary fixed `r < 1` and `r > 1`;
this flexibility is what preserves Hall's sharp constant.
-/

open scoped BigOperators

namespace Erdos697.Bernoulli

noncomputable section

/-- The probability weight of the subset `T` in the independent Bernoulli
model indexed by `s`.  The definition is meaningful for every `T`; all
applications restrict to `T ⊆ s`. -/
def weight {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) (T : Finset ι) : ℝ :=
  (∏ i ∈ T, p i) * ∏ i ∈ s \ T, (1 - p i)

theorem weight_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    {T : Finset ι} (hT : T ∈ s.powerset) : 0 ≤ weight s p T := by
  have hsub : T ⊆ s := Finset.mem_powerset.mp hT
  exact mul_nonneg
    (Finset.prod_nonneg (fun i hi => hp0 i (hsub hi)))
    (Finset.prod_nonneg (fun i hi => by
      have his : i ∈ s := (Finset.mem_sdiff.mp hi).1
      linarith [hp1 i his]))

/-- Exact probability-generating-function identity. -/
theorem sum_pow_card_mul_weight {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) (a : ℝ) :
    (∑ T ∈ s.powerset, a ^ T.card * weight s p T) =
      ∏ i ∈ s, ((1 - p i) + p i * a) := by
  unfold weight
  calc
    (∑ T ∈ s.powerset,
        a ^ T.card * ((∏ i ∈ T, p i) * ∏ i ∈ s \ T, (1 - p i))) =
        ∏ i ∈ s, (p i * a + (1 - p i)) := by
          rw [Finset.prod_add]
          apply Finset.sum_congr rfl
          intro T _
          have hprod_mul :
              (∏ i ∈ T, p i * a) =
                (∏ i ∈ T, p i) * a ^ T.card := by
            rw [Finset.prod_mul_distrib]
            simp [Finset.prod_const]
          rw [hprod_mul]
          ring
    _ = ∏ i ∈ s, ((1 - p i) + p i * a) := by
      apply Finset.prod_congr rfl
      intro i _
      ring

/-- A lower-tail Chernoff bound at every fixed proportion `r < 1` of the
mean.  The explicit coefficient multiplying `EW` is strictly negative;
see `lower_exponent_neg`. -/
theorem lower_tail_chernoff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    {K : ℕ} {EW r : ℝ} (hEW : EW = ∑ i ∈ s, p i)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hK : (K : ℝ) ≤ r * EW) :
    (∑ T ∈ s.powerset.filter (fun T => T.card < K), weight s p T) ≤
      Real.exp
        ((r * ((1 - r) / (2 * r)) +
            (1 / (1 + ((1 - r) / (2 * r))) - 1)) * EW) := by
  classical
  let t : ℝ := (1 - r) / (2 * r)
  let a : ℝ := Real.exp (-t)
  let b : ℝ := 1 / (1 + t) - 1
  have ht_pos : 0 < t := by
    dsimp [t]
    positivity
  have ha_pos : 0 < a := by positivity
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have honept : 0 < 1 + t := by linarith
  have ha_le : a ≤ 1 / (1 + t) := by
    have hexp : 1 + t ≤ Real.exp t := by
      simpa [add_comm] using Real.add_one_le_exp t
    have hinv : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ :=
      inv_anti₀ honept hexp
    simpa [a, Real.exp_neg, one_div] using hinv
  have hb_nonpos : b ≤ 0 := by
    dsimp [b]
    have : 1 / (1 + t) ≤ 1 := (div_le_one₀ honept).2 (by linarith)
    linarith
  have hfactor_nonneg : ∀ i ∈ s, 0 ≤ (1 - p i) + p i * a := by
    intro i hi
    nlinarith [hp0 i hi, hp1 i hi,
      mul_nonneg (hp0 i hi) ha_nonneg]
  have hfactor_le : ∀ i ∈ s,
      (1 - p i) + p i * a ≤ Real.exp (b * p i) := by
    intro i hi
    have hpa : p i * a ≤ p i * (1 / (1 + t)) :=
      mul_le_mul_of_nonneg_left ha_le (hp0 i hi)
    calc
      (1 - p i) + p i * a
          ≤ (1 - p i) + p i * (1 / (1 + t)) := by linarith
      _ = 1 + b * p i := by dsimp [b]; ring
      _ = b * p i + 1 := by ring
      _ ≤ Real.exp (b * p i) := Real.add_one_le_exp _
  have hgen_le :
      (∑ T ∈ s.powerset, a ^ T.card * weight s p T) ≤
        Real.exp (b * EW) := by
    rw [sum_pow_card_mul_weight]
    calc
      ∏ i ∈ s, ((1 - p i) + p i * a)
          ≤ ∏ i ∈ s, Real.exp (b * p i) :=
            Finset.prod_le_prod hfactor_nonneg hfactor_le
      _ = Real.exp (b * EW) := by
        rw [← Real.exp_sum]
        congr 1
        rw [← Finset.mul_sum, ← hEW]
  have htail_le_gen :
      (∑ T ∈ s.powerset.filter (fun T => T.card < K), weight s p T) ≤
        Real.exp (t * (K : ℝ)) *
          (∑ T ∈ s.powerset, a ^ T.card * weight s p T) := by
    calc
      (∑ T ∈ s.powerset.filter (fun T => T.card < K), weight s p T)
          ≤ ∑ T ∈ s.powerset.filter (fun T => T.card < K),
              Real.exp (t * (K : ℝ)) *
                (a ^ T.card * weight s p T) := by
            apply Finset.sum_le_sum
            intro T hT
            have hTpowerset : T ∈ s.powerset :=
              (Finset.mem_filter.mp hT).1
            have hTcard : T.card ≤ K :=
              Nat.le_of_lt (Finset.mem_filter.mp hT).2
            have hscale :
                1 ≤ Real.exp (t * (K : ℝ)) * a ^ T.card := by
              dsimp [a]
              rw [← Real.exp_nat_mul, ← Real.exp_add]
              apply Real.one_le_exp
              have hcast : (T.card : ℝ) ≤ K := by exact_mod_cast hTcard
              nlinarith
            have hwT : 0 ≤ weight s p T :=
              weight_nonneg s p hp0 hp1 hTpowerset
            calc
              weight s p T
                  ≤ (Real.exp (t * (K : ℝ)) * a ^ T.card) *
                      weight s p T := le_mul_of_one_le_left hwT hscale
              _ = Real.exp (t * (K : ℝ)) *
                    (a ^ T.card * weight s p T) := by ring
      _ = Real.exp (t * (K : ℝ)) *
            (∑ T ∈ s.powerset.filter (fun T => T.card < K),
              a ^ T.card * weight s p T) := by
            rw [Finset.mul_sum]
      _ ≤ Real.exp (t * (K : ℝ)) *
            (∑ T ∈ s.powerset, a ^ T.card * weight s p T) := by
            apply mul_le_mul_of_nonneg_left
            · apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro T hT
                exact (Finset.mem_filter.mp hT).1
              · intro T hTpowerset _
                exact mul_nonneg (pow_nonneg ha_nonneg _)
                  (weight_nonneg s p hp0 hp1 hTpowerset)
            · positivity
  calc
    (∑ T ∈ s.powerset.filter (fun T => T.card < K), weight s p T)
        ≤ Real.exp (t * (K : ℝ)) *
            (∑ T ∈ s.powerset, a ^ T.card * weight s p T) := htail_le_gen
    _ ≤ Real.exp (t * (K : ℝ)) * Real.exp (b * EW) := by
      exact mul_le_mul_of_nonneg_left hgen_le (by positivity)
    _ = Real.exp (t * (K : ℝ) + b * EW) := by rw [Real.exp_add]
    _ ≤ Real.exp ((r * t + b) * EW) := by
      apply Real.exp_le_exp.mpr
      have hEW_nonneg : 0 ≤ EW := by
        rw [hEW]
        exact Finset.sum_nonneg (fun i hi => hp0 i hi)
      nlinarith
    _ = Real.exp
        ((r * ((1 - r) / (2 * r)) +
            (1 / (1 + ((1 - r) / (2 * r))) - 1)) * EW) := by
      rfl

/-- The coefficient in `lower_tail_chernoff` is negative. -/
theorem lower_exponent_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r * ((1 - r) / (2 * r)) +
        (1 / (1 + ((1 - r) / (2 * r))) - 1) < 0 := by
  have hrne : r ≠ 0 := hr0.ne'
  have hrpne : r + 1 ≠ 0 := by linarith
  have h1rpne : 1 + r ≠ 0 := by linarith
  have hdenform :
      1 + (1 - r) / (2 * r) = (r + 1) / (2 * r) := by
    field_simp [hrne]
    ring
  have heq :
      r * ((1 - r) / (2 * r)) +
          (1 / (1 + ((1 - r) / (2 * r))) - 1) =
        -((1 - r) ^ 2) / (2 * (r + 1)) := by
    rw [hdenform]
    field_simp [hrne, hrpne, h1rpne]
    ring
  rw [heq]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (sub_pos.mpr hr1)))
    (mul_pos (by norm_num) (by linarith))

/-! ## Odds factorization -/

def odds {I : Type*} (p : I → ℝ) (i : I) : ℝ :=
  p i / (1 - p i)

end

end Erdos697.Bernoulli

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos697/Erdos697CRTModel.lean` -/

section
/-!
# CRT product model for Erdős 697

The zero coordinates of a uniformly sampled product of residue rings have
the same product law as independent divisibility indicators.  The exact
fiber count below is the finite combinatorial identity used for the moment
and conditional-distribution estimates.
-/

open scoped BigOperators

namespace Erdos697.CRTModel

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (a : ι → ℕ) [(i : ι) → NeZero (a i)]

def zeroSet (x : (i : ι) → ZMod (a i)) : Finset ι :=
  Finset.univ.filter fun i => x i = 0

@[simp] theorem mem_zeroSet (x : (i : ι) → ZMod (a i)) (i : ι) :
    i ∈ zeroSet a x ↔ x i = 0 := by
  simp [zeroSet]

private abbrev exactZeroFiber (S : Finset ι) :=
  {x : (i : ι) → ZMod (a i) // ∀ i, x i = 0 ↔ i ∈ S}

private abbrev nonzeroCoordinates (S : Finset ι) :=
  (i : {i : ι // i ∉ S}) → {z : ZMod (a i.1) // z ≠ 0}

private def exactZeroFiberEquiv (S : Finset ι) :
    exactZeroFiber a S ≃ nonzeroCoordinates a S where
  toFun x i := ⟨x.1 i.1, by
    intro hzero
    exact i.2 ((x.2 i.1).mp hzero)⟩
  invFun y := ⟨fun i => if hi : i ∈ S then 0 else y ⟨i, hi⟩, by
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceDIte, iff_false]
      exact (y ⟨i, hi⟩).2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp [hi, (x.2 i).mpr hi]
    · simp [hi]
  right_inv y := by
    funext i
    simp [i.2]

private theorem card_nonzero_zmod (n : ℕ) [NeZero n] :
    Fintype.card {z : ZMod n // z ≠ 0} = n - 1 := by
  rw [Fintype.card_subtype_compl (fun z : ZMod n => z = 0)]
  simp [ZMod.card]

private theorem card_nonzeroCoordinates (S : Finset ι) :
    Fintype.card (nonzeroCoordinates a S) =
      ∏ i : {i : ι // i ∉ S}, (a i.1 - 1) := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact card_nonzero_zmod (a i.1)

private theorem card_exactZeroFiber (S : Finset ι) :
    Fintype.card (exactZeroFiber a S) =
      ∏ i : {i : ι // i ∉ S}, (a i.1 - 1) := by
  rw [Fintype.card_congr (exactZeroFiberEquiv a S)]
  exact card_nonzeroCoordinates a S

private def zeroSetFiberEquiv (S : Finset ι) :
    {x : (i : ι) → ZMod (a i) // zeroSet a x = S} ≃ exactZeroFiber a S where
  toFun x := ⟨x.1, fun i => by
    rw [← mem_zeroSet a x.1 i, x.2]⟩
  invFun x := ⟨x.1, by
    ext i
    rw [mem_zeroSet]
    exact x.2 i⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

/-- Exact count of coordinate vectors with a prescribed zero set. -/
theorem card_filter_zeroSet_eq (S : Finset ι) :
    ((Finset.univ : Finset ((i : ι) → ZMod (a i))).filter
      (fun x => zeroSet a x = S)).card =
      ∏ i : {i : ι // i ∉ S}, (a i.1 - 1) := by
  rw [← Fintype.card_subtype (fun x : (i : ι) → ZMod (a i) =>
    zeroSet a x = S)]
  rw [Fintype.card_congr (zeroSetFiberEquiv a S)]
  exact card_exactZeroFiber a S

/-- Exact law of the zero-coordinate set under the uniform product model. -/
theorem card_filter_zeroSet_good (Good : Finset ι → Prop)
    [DecidablePred Good] :
    ((Finset.univ : Finset ((i : ι) → ZMod (a i))).filter
      (fun x => Good (zeroSet a x))).card =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Good,
        ∏ i : {i : ι // i ∉ S}, (a i.1 - 1) := by
  classical
  let s := (Finset.univ : Finset ((i : ι) → ZMod (a i))).filter
    (fun x => Good (zeroSet a x))
  let t := (Finset.univ : Finset (Finset ι)).filter Good
  have hmap : (s : Set ((i : ι) → ZMod (a i))).MapsTo (zeroSet a) t := by
    intro x hx
    simpa [s, t] using hx
  change s.card = ∑ S ∈ t, _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro S hS
  have hGood : Good S := (Finset.mem_filter.mp hS).2
  have hfiber :
      (s.filter fun x => zeroSet a x = S) =
        (Finset.univ.filter fun x => zeroSet a x = S) := by
    ext x
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨hx ▸ hGood, hx⟩
  rw [hfiber]
  exact card_filter_zeroSet_eq a S

private theorem normalized_exactZeroFiber_eq_weight (S : Finset ι) :
    (∏ i : {i : ι // i ∉ S}, ((a i.1 - 1 : ℕ) : ℝ)) /
        (∏ i, (a i : ℝ)) =
      Bernoulli.weight (Finset.univ : Finset ι)
        (fun i => 1 / (a i : ℝ)) S := by
  classical
  unfold Bernoulli.weight
  have hsubprod :
      (∏ i : {i : ι // i ∉ S}, ((a i.1 - 1 : ℕ) : ℝ)) =
        ∏ i ∈ (Finset.univ : Finset ι) \ S, ((a i : ℝ) - 1) := by
    rw [Finset.prod_subtype (s := (Finset.univ : Finset ι) \ S)]
    · apply Finset.prod_congr rfl
      intro i _
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (a i)))]
      norm_num
    · intro i
      simp
  rw [hsubprod]
  have hSsubset : S ⊆ (Finset.univ : Finset ι) :=
    fun _ _ => Finset.mem_univ _
  have hdisj : Disjoint S ((Finset.univ : Finset ι) \ S) :=
    Finset.disjoint_sdiff
  have hunion : S ∪ ((Finset.univ : Finset ι) \ S) = Finset.univ :=
    Finset.union_sdiff_of_subset hSsubset
  have hden_split :
      (∏ i, (a i : ℝ)) =
        (∏ i ∈ S, (a i : ℝ)) *
          ∏ i ∈ (Finset.univ : Finset ι) \ S, (a i : ℝ) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hfirst :
      (∏ i ∈ S, 1 / (a i : ℝ)) =
        1 / (∏ i ∈ S, (a i : ℝ)) := by
    simp only [one_div, Finset.prod_inv_distrib]
  have hsecond :
      (∏ i ∈ (Finset.univ : Finset ι) \ S,
          (1 - 1 / (a i : ℝ))) =
        (∏ i ∈ (Finset.univ : Finset ι) \ S, ((a i : ℝ) - 1)) /
          (∏ i ∈ (Finset.univ : Finset ι) \ S, (a i : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hai : (a i : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (a i))
    field_simp
  rw [hfirst, hsecond, hden_split]
  have hAS : (∏ i ∈ S, (a i : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (NeZero.ne (a i))
  have hAC :
      (∏ i ∈ (Finset.univ : Finset ι) \ S, (a i : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (NeZero.ne (a i))
  field_simp

private theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Prop) [DecidablePred P] :
    ((Finset.univ : Finset α).filter P).card =
      ((Finset.univ : Finset β).filter (fun y => P (e.symm y))).card := by
  let E : {x : α // P x} ≃ {y : β // P (e.symm y)} :=
    { toFun := fun x => ⟨e x.1, by simpa using x.2⟩
      invFun := fun y => ⟨e.symm y.1, y.2⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro y; apply Subtype.ext; simp }
  rw [← Fintype.card_subtype P,
    ← Fintype.card_subtype (fun y : β => P (e.symm y))]
  exact Fintype.card_congr E

/-- The same exact law, expressed on the single CRT residue ring. -/
theorem card_filter_crt_zeroSet_good
    [NeZero (∏ i, a i)]
    (hcoprime : Pairwise (Function.onFun Nat.Coprime a))
    (Good : Finset ι → Prop) [DecidablePred Good] :
    ((Finset.univ : Finset (ZMod (∏ i, a i))).filter
      (fun z => Good (zeroSet a (ZMod.prodEquivPi a hcoprime z)))).card =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Good,
        ∏ i : {i : ι // i ∉ S}, (a i.1 - 1) := by
  let e := (ZMod.prodEquivPi a hcoprime).toEquiv
  calc
    ((Finset.univ : Finset (ZMod (∏ i, a i))).filter
        (fun z => Good (zeroSet a (e z)))).card =
      ((Finset.univ : Finset ((i : ι) → ZMod (a i))).filter
        (fun x => Good (zeroSet a x))).card := by
          simpa [e] using card_filter_equiv e
            (fun z => Good (zeroSet a (e z)))
    _ = _ := card_filter_zeroSet_good a Good

/-- Natural-number sampling of a CRT zero-pattern has exactly the same
density as the corresponding independent Bernoulli event. -/
theorem crt_zeroSet_good_hasDensity
    [NeZero (∏ i, a i)]
    (hcoprime : Pairwise (Function.onFun Nat.Coprime a))
    (Good : Finset ι → Prop) [DecidablePred Good] :
    {n : ℕ | Good
        (zeroSet a
          (ZMod.prodEquivPi a hcoprime (n : ZMod (∏ i, a i))))}.HasDensity
      (∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Good,
        Bernoulli.weight (Finset.univ : Finset ι)
          (fun i => 1 / (a i : ℝ)) S) := by
  let q := ∏ i, a i
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hbase := FiniteModel.zmodPredicate_hasDensity hq
    (fun z : ZMod q => Good
      (zeroSet a (ZMod.prodEquivPi a hcoprime z)))
  convert hbase using 1
  rw [card_filter_crt_zeroSet_good a hcoprime]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  simpa [q] using (normalized_exactZeroFiber_eq_weight a S).symm

end

end Erdos697.CRTModel

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos697/Erdos697Probability.lean` -/

section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Finite probability estimates for Erdős Problem 697

This file contains only elementary finite-sum arguments.  In particular,
the estimates do not use Mathlib's measure-theoretic probability API, which
makes them convenient for the exact CRT models used in the main proof.
-/

open scoped BigOperators

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos696/SubsetProduct.lean` -/

namespace Erdos696

open scoped BigOperators
open _root_.MeasureTheory

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The product `∏_{i ∈ S} f i` of a function `f : Fin K → G` indexed by
a subset `S` of `Fin K`. -/
noncomputable def subsetProd {K : ℕ} (S : Finset (Fin K)) (f : Fin K → G) : G :=
  ∏ i ∈ S, f i

/-- For a fixed nonempty `S`, the pushforward of the uniform distribution
on `G^K` under `g ↦ subsetProd S g` is uniform on `G`.

This is the assertion `X_S ~ Unif(G)` for `S ≠ ∅`.  Sketch: pick
`i₀ ∈ S`; conditioning on `(g_j)_{j ≠ i₀}`, the function
`g_{i₀} ↦ subsetProd S g` is a translation by a fixed group element,
which sends uniform to uniform.  Marginalizing gives the claim.

Proved below using the product measure on `G^K`. -/
lemma subsetProd_uniform {K : ℕ} (S : Finset (Fin K)) (hS : S.Nonempty) (a : G) :
    -- The number of `g ∈ G^K` with `subsetProd S g = a` is `|G|^(K-1)`,
    -- expressing that the pushforward is uniform.
    (Finset.univ.filter (fun g : Fin K → G => subsetProd S g = a)).card =
      (Fintype.card G) ^ (K - 1) := by
  classical
  rcases hS with ⟨i0, hi0⟩
  let P : ({j : Fin K // j ≠ i0} → G) → G :=
    fun h => ∏ x ∈ S.erase i0, if hx : x = i0 then 1 else h ⟨x, hx⟩
  let e : {g : Fin K → G // subsetProd S g = a} ≃ ({j : Fin K // j ≠ i0} → G) :=
  { toFun := fun g j => g.1 j.1
    invFun := fun h =>
      ⟨fun j => if hj : j = i0 then a * (P h)⁻¹ else h ⟨j, hj⟩, by
        dsimp [subsetProd]
        rw [← Finset.mul_prod_erase S
          (fun j => if hj : j = i0 then a * (P h)⁻¹ else h ⟨j, hj⟩) hi0]
        have hprod :
            (∏ x ∈ S.erase i0,
              (if hx : x = i0 then a * (P h)⁻¹ else h ⟨x, hx⟩)) = P h := by
          dsimp [P]
          apply Finset.prod_congr rfl
          intro x hxmem
          have hxne : x ≠ i0 := (Finset.mem_erase.mp hxmem).1
          simp [hxne]
        simp [hprod]
      ⟩
    left_inv := by
      intro g
      ext j
      by_cases hj : j = i0
      · subst j
        dsimp
        have hprod : P (fun j : {j : Fin K // j ≠ i0} => g.1 j.1) =
            (∏ x ∈ S.erase i0, g.1 x) := by
          dsimp [P]
          apply Finset.prod_congr rfl
          intro x hxmem
          have hxne : x ≠ i0 := (Finset.mem_erase.mp hxmem).1
          simp [hxne]
        have hg : g.1 i0 * (∏ x ∈ S.erase i0, g.1 x) = a := by
          rw [Finset.mul_prod_erase S (fun j => g.1 j) hi0]
          exact g.2
        simp
        rw [hprod]
        let q := ∏ x ∈ S.erase i0, g.1 x
        have hg' : (g.1 i0 * q) * q⁻¹ = a * q⁻¹ := congrArg (fun y => y * q⁻¹) hg
        have hcancel : (g.1 i0 * q) * q⁻¹ = g.1 i0 := by group
        exact hg'.symm.trans hcancel
      · dsimp
        simp [hj]
    right_inv := by
      intro h
      funext j
      dsimp
      simp [j.2] }
  have hcard_filter :
      (Finset.univ.filter (fun g : Fin K → G => subsetProd S g = a)).card =
        Fintype.card {g : Fin K → G // subsetProd S g = a} := by
    simpa using (Fintype.card_subtype (α := Fin K → G)
      (fun g => subsetProd S g = a)).symm
  rw [hcard_filter]
  rw [Fintype.card_congr e]
  rw [Fintype.card_fun]
  congr 1
  rw [Fintype.card_subtype_compl (fun j : Fin K => j = i0)]
  have h : Fintype.card {j : Fin K // j = i0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨i0, rfl⟩, ?_⟩
    intro x
    exact Subtype.ext x.2
  rw [h, Fintype.card_fin]

private lemma subsetProd_pair_uniform_aux {K : ℕ}
    (S T : Finset (Fin K)) (hi : ∃ i ∈ S, i ∉ T) (hT : T.Nonempty) (a b : G) :
    (Finset.univ.filter
        (fun g : Fin K → G => subsetProd S g = a ∧ subsetProd T g = b)).card =
      (Fintype.card G) ^ (K - 2) := by
  classical
  rcases hi with ⟨i0, hi0S, hi0T⟩
  rcases hT with ⟨j0, hj0T⟩
  have hij : i0 ≠ j0 := by
    intro h
    exact hi0T (by simpa [h] using hj0T)
  let Rest := {j : Fin K // ¬(j = i0 ∨ j = j0)}
  let Q : (Rest → G) → G :=
    fun h => ∏ x ∈ T.erase j0,
      if hxi : x = i0 then 1 else if hxj : x = j0 then 1 else h ⟨x, by
        exact not_or.mpr ⟨hxi, hxj⟩⟩
  let J : (Rest → G) → G := fun h => b * (Q h)⁻¹
  let P : (Rest → G) → G :=
    fun h => ∏ x ∈ S.erase i0,
      if hxi : x = i0 then 1 else if hxj : x = j0 then J h else h ⟨x, by
        exact not_or.mpr ⟨hxi, hxj⟩⟩
  let e :
      {g : Fin K → G // subsetProd S g = a ∧ subsetProd T g = b} ≃ (Rest → G) :=
  { toFun := fun g j => g.1 j.1
    invFun := fun h =>
      ⟨fun j =>
        if hji : j = i0 then a * (P h)⁻¹
        else if hjj : j = j0 then J h
        else h ⟨j, by exact not_or.mpr ⟨hji, hjj⟩⟩, by
        constructor
        · dsimp [subsetProd]
          rw [← Finset.mul_prod_erase S
            (fun j =>
              if hji : j = i0 then a * (P h)⁻¹
              else if hjj : j = j0 then J h
              else h ⟨j, by exact not_or.mpr ⟨hji, hjj⟩⟩) hi0S]
          have hprod :
              (∏ x ∈ S.erase i0,
                (if hxi : x = i0 then a * (P h)⁻¹
                else if hxj : x = j0 then J h
                else h ⟨x, by exact not_or.mpr ⟨hxi, hxj⟩⟩)) = P h := by
            dsimp [P]
            apply Finset.prod_congr rfl
            intro x hxmem
            have hxi : x ≠ i0 := (Finset.mem_erase.mp hxmem).1
            simp [hxi]
          simp [hprod]
        · dsimp [subsetProd]
          rw [← Finset.mul_prod_erase T
            (fun j =>
              if hji : j = i0 then a * (P h)⁻¹
              else if hjj : j = j0 then J h
              else h ⟨j, by exact not_or.mpr ⟨hji, hjj⟩⟩) hj0T]
          have hprod :
              (∏ x ∈ T.erase j0,
                (if hxi : x = i0 then a * (P h)⁻¹
                else if hxj : x = j0 then J h
                else h ⟨x, by exact not_or.mpr ⟨hxi, hxj⟩⟩)) = Q h := by
            dsimp [Q]
            apply Finset.prod_congr rfl
            intro x hxmem
            have hxj : x ≠ j0 := (Finset.mem_erase.mp hxmem).1
            have hxT : x ∈ T := (Finset.mem_erase.mp hxmem).2
            have hxi : x ≠ i0 := by
              intro hx
              exact hi0T (by simpa [hx] using hxT)
            simp [hxi, hxj]
          have hj0_ne_i0 : j0 ≠ i0 := fun h => hij h.symm
          simp [hj0_ne_i0, hprod, J]
      ⟩
    left_inv := by
      intro g
      have hJ : J (fun j : Rest => g.1 j.1) = g.1 j0 := by
        have hprodT :
            Q (fun j : Rest => g.1 j.1) = (∏ x ∈ T.erase j0, g.1 x) := by
          dsimp [Q]
          apply Finset.prod_congr rfl
          intro x hxmem
          have hxj : x ≠ j0 := (Finset.mem_erase.mp hxmem).1
          have hxT : x ∈ T := (Finset.mem_erase.mp hxmem).2
          have hxi : x ≠ i0 := by
            intro hx
            exact hi0T (by simpa [hx] using hxT)
          simp [hxi, hxj]
        have hgT : g.1 j0 * (∏ x ∈ T.erase j0, g.1 x) = b := by
          rw [Finset.mul_prod_erase T (fun j => g.1 j) hj0T]
          exact g.2.2
        dsimp [J]
        rw [hprodT]
        let q := ∏ x ∈ T.erase j0, g.1 x
        have hg' : (g.1 j0 * q) * q⁻¹ = b * q⁻¹ := congrArg (fun y => y * q⁻¹) hgT
        have hcancel : (g.1 j0 * q) * q⁻¹ = g.1 j0 := by group
        exact hg'.symm.trans hcancel
      ext j
      by_cases hji : j = i0
      · subst j
        dsimp
        have hprodS :
            P (fun j : Rest => g.1 j.1) = (∏ x ∈ S.erase i0, g.1 x) := by
          dsimp [P]
          apply Finset.prod_congr rfl
          intro x hxmem
          have hxi : x ≠ i0 := (Finset.mem_erase.mp hxmem).1
          by_cases hxj : x = j0
          · have hj0_ne_i0 : j0 ≠ i0 := fun h => hij h.symm
            simp [hxj, hj0_ne_i0, hJ]
          · simp [hxi, hxj]
        have hgS : g.1 i0 * (∏ x ∈ S.erase i0, g.1 x) = a := by
          rw [Finset.mul_prod_erase S (fun j => g.1 j) hi0S]
          exact g.2.1
        simp
        rw [hprodS]
        let q := ∏ x ∈ S.erase i0, g.1 x
        have hg' : (g.1 i0 * q) * q⁻¹ = a * q⁻¹ := congrArg (fun y => y * q⁻¹) hgS
        have hcancel : (g.1 i0 * q) * q⁻¹ = g.1 i0 := by group
        exact hg'.symm.trans hcancel
      · by_cases hjj : j = j0
        · subst j
          dsimp
          have hj0_ne_i0 : j0 ≠ i0 := fun h => hij h.symm
          simp [hj0_ne_i0, hJ]
        · dsimp
          simp [hji, hjj]
    right_inv := by
      intro h
      funext j
      dsimp
      have hji : (j : Fin K) ≠ i0 := by
        intro hj
        exact j.2 (Or.inl hj)
      have hjj : (j : Fin K) ≠ j0 := by
        intro hj
        exact j.2 (Or.inr hj)
      simp [hji, hjj] }
  have hcard_filter :
      (Finset.univ.filter
          (fun g : Fin K → G => subsetProd S g = a ∧ subsetProd T g = b)).card =
        Fintype.card {g : Fin K → G // subsetProd S g = a ∧ subsetProd T g = b} := by
    simpa using (Fintype.card_subtype (α := Fin K → G)
      (fun g => subsetProd S g = a ∧ subsetProd T g = b)).symm
  rw [hcard_filter]
  rw [Fintype.card_congr e]
  rw [Fintype.card_fun]
  congr 1
  dsimp [Rest]
  rw [Fintype.card_subtype_compl (fun j : Fin K => j = i0 ∨ j = j0)]
  rw [Fintype.card_subtype_eq_or_eq_of_ne hij, Fintype.card_fin]

/-- For distinct nonempty `S, T ⊆ Fin K`, the pair
`(X_S, X_T) := (subsetProd S, subsetProd T)` is uniformly distributed
on `G × G`.  This is the *pairwise-independence* assertion (5.6) in the
paper.

Sketch: pick `i₀ ∈ S △ T`, WLOG `i₀ ∈ S \ T`.  Conditioning on
`(g_j)_{j ≠ i₀}` fixes `X_T` and turns `X_S` into a translation of `g_{i₀}`,
which is uniform on `G`; hence `X_S ⟂ X_T`. -/
lemma subsetProd_pair_uniform {K : ℕ}
    (S T : Finset (Fin K)) (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ≠ T)
    (a b : G) :
    (Finset.univ.filter
        (fun g : Fin K → G => subsetProd S g = a ∧ subsetProd T g = b)).card =
      (Fintype.card G) ^ (K - 2) := by
  classical
  have hdiff : (∃ i ∈ S, i ∉ T) ∨ ∃ i ∈ T, i ∉ S := by
    by_contra h
    apply hST
    ext i
    constructor
    · intro hiS
      by_contra hiT
      exact h (Or.inl ⟨i, hiS, hiT⟩)
    · intro hiT
      by_contra hiS
      exact h (Or.inr ⟨i, hiT, hiS⟩)
  rcases hdiff with hdiff | hdiff
  · exact subsetProd_pair_uniform_aux S T hdiff hT a b
  · have hswap := subsetProd_pair_uniform_aux T S hdiff hS b a
    rw [← hswap]
    congr 1
    ext g
    simp [and_comm]

/-- **Subset-product successor lemma (abstract form), inequality (5.4).**

`Σ_{∅ ≠ S} P(X_S = 1) = (2^K - 1) / N`.

This follows from `subsetProd_uniform` (each summand is `N^(K-1)`) and the
fact that the number of nonempty subsets of `Fin K` is `2^K - 1`.  The
proof is "structurally trivial" given `subsetProd_uniform`, but requires
elementary `Finset.card` / `Finset.sum_const` bookkeeping. -/
lemma subset_product_mean_count {K : ℕ} :
    let N := Fintype.card G
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin K))).filter (·.Nonempty),
        (Finset.univ.filter (fun g : Fin K → G => subsetProd S g = 1)).card)
        =
    (2 ^ K - 1) * N ^ (K - 1) := by
  -- Each summand is `N^(K-1)` by `subsetProd_uniform` with `a = 1`.  Then
  -- the sum is constant across the filter, so it equals `(filter.card) ·
  -- N^(K-1)`.  The filter `Finset.univ.filter (·.Nonempty)` over
  -- `Finset (Fin K)` has cardinality `2^K - 1` (= card of all subsets minus
  -- the empty subset).
  intro N
  -- Step 1: each summand = N^(K-1).
  have step1 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin K))).filter (·.Nonempty),
      (Finset.univ.filter (fun g : Fin K → G => subsetProd S g = 1)).card = N ^ (K - 1) := by
    intro S hS
    have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
    exact subsetProd_uniform S hSne 1
  rw [Finset.sum_congr rfl step1, Finset.sum_const]
  -- Step 2: filter card = 2^K - 1.
  have card_filter :
      ((Finset.univ : Finset (Finset (Fin K))).filter (·.Nonempty)).card = 2 ^ K - 1 := by
    -- `Finset.univ : Finset (Finset (Fin K))` has card `2^K`.
    -- Filter excludes only `S = ∅`, so we lose 1.
    have huniv : (Finset.univ : Finset (Finset (Fin K))).card = 2 ^ K := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    -- Express filter as univ.erase ∅
    rw [show ((Finset.univ : Finset (Finset (Fin K))).filter (·.Nonempty)) =
        Finset.univ.erase (∅ : Finset (Fin K)) from ?_]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), huniv]
    · ext S
      simp [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty]
  rw [card_filter, smul_eq_mul]

/-- **Subset-product successor lemma (Lemma 5.1 / Lemma 6.1 of paper).**

For a finite abelian group `G` of order `N` and `K` independent uniform
samples `g₁, …, g_K ∈ G`, the probability that no nonempty subset
multiplies to `1_G` is at most `N / (2^K - 1)`.

Sketch (matching equations (5.4)–(5.7) of the paper):
* `E[Z] = (2^K - 1) / N` (`subset_product_mean_count` divided by `|Ω|`).
* `Var[Z] ≤ E[Z]` (using `subsetProd_pair_uniform`).
* Chebyshev: `P(Z = 0) ≤ Var[Z] / (E[Z])^2 ≤ 1 / E[Z] = N / (2^K - 1)`.

Structural assembly of the three steps above.  The numerical
inequality `Var Z ≤ E Z` is (5.8) of the paper. -/
theorem subset_product_main {K : ℕ} (hK : 1 ≤ K) :
    -- The number of `g ∈ G^K` with no nonempty `S` such that
    -- `subsetProd S g = 1` is at most `N · |G|^K / (2^K - 1)`, where `N = |G|`.
    ((Finset.univ.filter
        (fun g : Fin K → G =>
          ∀ S : Finset (Fin K), S.Nonempty → subsetProd S g ≠ 1)).card : ℝ) ≤
      (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) ^ K) / ((2 : ℝ) ^ K - 1) := by
  classical
  dsimp
  let A : Finset (Finset (Fin K)) := (Finset.univ : Finset (Finset (Fin K))).filter (·.Nonempty)
  let bad : Finset (Fin K → G) :=
    Finset.univ.filter
      (fun g : Fin K → G => ∀ S : Finset (Fin K), S.Nonempty → subsetProd S g ≠ 1)
  let Z : (Fin K → G) → ℕ := fun g => (A.filter (fun S => subsetProd S g = (1 : G))).card
  have hA_card : A.card = 2 ^ K - 1 := by
    have huniv : (Finset.univ : Finset (Finset (Fin K))).card = 2 ^ K := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    rw [show A = Finset.univ.erase (∅ : Finset (Fin K)) from ?_]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), huniv]
    · ext S
      simp [A, Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty]
  have hK_ne : K ≠ 0 := by omega
  have hpow_ge_one_nat : 1 ≤ 2 ^ K := le_of_lt (Nat.one_lt_two_pow hK_ne)
  have hA_card_real : (A.card : ℝ) = (2 : ℝ) ^ K - 1 := by
    rw [hA_card, Nat.cast_sub hpow_ge_one_nat]
    norm_num
  have hA_pos : 0 < A.card := by
    rw [hA_card]
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow hK_ne)
  have hA_pos_real : 0 < (A.card : ℝ) := by exact_mod_cast hA_pos
  have hOmega_card : (Finset.univ : Finset (Fin K → G)).card = (Fintype.card G) ^ K := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  by_cases hK2 : 2 ≤ K
  · have hZ_card : ∀ g : Fin K → G,
        Z g = ∑ S ∈ A, if subsetProd S g = (1 : G) then 1 else 0 := by
      intro g
      dsimp [Z]
      rw [Finset.card_filter]
    have hsumZ :
        (∑ g : Fin K → G, Z g) = A.card * (Fintype.card G) ^ (K - 1) := by
      calc
        (∑ g : Fin K → G, Z g)
            = ∑ g : Fin K → G,
                ∑ S ∈ A, if subsetProd S g = (1 : G) then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro g _
              exact hZ_card g
        _ = ∑ S ∈ A,
                ∑ g : Fin K → G, if subsetProd S g = (1 : G) then 1 else 0 := by
              rw [Finset.sum_comm]
        _ = ∑ S ∈ A,
                (Finset.univ.filter (fun g : Fin K → G => subsetProd S g = (1 : G))).card := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.card_filter]
        _ = A.card * (Fintype.card G) ^ (K - 1) := by
              have hconst : ∀ S ∈ A,
                  (Finset.univ.filter
                    (fun g : Fin K → G => subsetProd S g = (1 : G))).card =
                    (Fintype.card G) ^ (K - 1) := by
                intro S hS
                exact subsetProd_uniform S (Finset.mem_filter.mp hS).2 1
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hZ_sq : ∀ g : Fin K → G,
        (Z g) ^ 2 =
          ∑ S ∈ A, ∑ T ∈ A,
            if subsetProd S g = (1 : G) ∧ subsetProd T g = (1 : G) then 1 else 0 := by
      intro g
      rw [hZ_card g, pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      by_cases hS : subsetProd S g = (1 : G) <;>
        by_cases hT : subsetProd T g = (1 : G) <;> simp [hS, hT]
    have hpair_count :
        ∀ S ∈ A, ∀ T ∈ A,
          (∑ g : Fin K → G,
              if subsetProd S g = (1 : G) ∧ subsetProd T g = (1 : G) then 1 else 0)
            =
          if S = T then (Fintype.card G) ^ (K - 1) else (Fintype.card G) ^ (K - 2) := by
      intro S hS T hT
      by_cases hST : S = T
      · subst T
        simp
        exact subsetProd_uniform S (Finset.mem_filter.mp hS).2 1
      · simp [hST]
        exact subsetProd_pair_uniform S T (Finset.mem_filter.mp hS).2
          (Finset.mem_filter.mp hT).2 hST 1 1
    have hinner_bound : ∀ S ∈ A,
        (∑ T ∈ A,
          if S = T then (Fintype.card G) ^ (K - 1) else (Fintype.card G) ^ (K - 2))
          ≤ (Fintype.card G) ^ (K - 1) + A.card * (Fintype.card G) ^ (K - 2) := by
      intro S hS
      rw [← Finset.sum_erase_add A
        (fun T => if S = T then (Fintype.card G) ^ (K - 1)
          else (Fintype.card G) ^ (K - 2)) hS]
      have herase :
          (∑ T ∈ A.erase S,
            if S = T then (Fintype.card G) ^ (K - 1) else (Fintype.card G) ^ (K - 2))
            = (A.card - 1) * (Fintype.card G) ^ (K - 2) := by
        calc
          (∑ T ∈ A.erase S,
            if S = T then (Fintype.card G) ^ (K - 1)
              else (Fintype.card G) ^ (K - 2))
              = ∑ T ∈ A.erase S, (Fintype.card G) ^ (K - 2) := by
                apply Finset.sum_congr rfl
                intro T hT
                have hTS : T ≠ S := (Finset.mem_erase.mp hT).1
                have hST' : S ≠ T := fun h => hTS h.symm
                simp [hST']
          _ = (A.card - 1) * (Fintype.card G) ^ (K - 2) := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hS]
      rw [herase]
      simp
      have hmul :
          (A.card - 1) * (Fintype.card G) ^ (K - 2) ≤
            A.card * (Fintype.card G) ^ (K - 2) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    have hsumZ2 :
        (∑ g : Fin K → G, (Z g) ^ 2) ≤
          A.card * (Fintype.card G) ^ (K - 1) +
            A.card * A.card * (Fintype.card G) ^ (K - 2) := by
      calc
        (∑ g : Fin K → G, (Z g) ^ 2)
            = ∑ g : Fin K → G,
                ∑ S ∈ A, ∑ T ∈ A,
                  if subsetProd S g = (1 : G) ∧ subsetProd T g = (1 : G) then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro g _
              exact hZ_sq g
        _ = ∑ S ∈ A, ∑ T ∈ A,
                ∑ g : Fin K → G,
                  if subsetProd S g = (1 : G) ∧ subsetProd T g = (1 : G) then 1 else 0 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.sum_comm]
        _ = ∑ S ∈ A, ∑ T ∈ A,
                if S = T then (Fintype.card G) ^ (K - 1) else (Fintype.card G) ^ (K - 2) := by
              apply Finset.sum_congr rfl
              intro S hS
              apply Finset.sum_congr rfl
              intro T hT
              exact hpair_count S hS T hT
        _ ≤ ∑ S ∈ A,
                ((Fintype.card G) ^ (K - 1) + A.card * (Fintype.card G) ^ (K - 2)) := by
              apply Finset.sum_le_sum
              intro S hS
              exact hinner_bound S hS
        _ = A.card * (Fintype.card G) ^ (K - 1) +
              A.card * A.card * (Fintype.card G) ^ (K - 2) := by
              rw [Finset.sum_const, smul_eq_mul]
              ring_nf
    let D : (Fin K → G) → ℝ :=
      fun g => (Fintype.card G : ℝ) * (Z g : ℝ) - (A.card : ℝ)
    have hbad_Z : ∀ g ∈ bad, Z g = 0 := by
      intro g hg
      dsimp [bad, Z] at hg ⊢
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hSA hprod
      exact ((Finset.mem_filter.mp hg).2 S (Finset.mem_filter.mp hSA).2) hprod
    have hbad_lower :
        (bad.card : ℝ) * (A.card : ℝ) ^ 2 ≤ ∑ g : Fin K → G, (D g) ^ 2 := by
      calc
        (bad.card : ℝ) * (A.card : ℝ) ^ 2
            = ∑ g ∈ bad, (A.card : ℝ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ g ∈ bad, (D g) ^ 2 := by
              apply Finset.sum_congr rfl
              intro g hg
              dsimp [D]
              rw [hbad_Z g hg]
              ring
        _ ≤ ∑ g : Fin K → G, (D g) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun g _ _ => sq_nonneg (D g))
    have hsumZ_real :
        (∑ g : Fin K → G, (Z g : ℝ)) =
          (A.card * (Fintype.card G) ^ (K - 1) : ℕ) := by
      exact_mod_cast hsumZ
    have hsumZ2_real :
        (∑ g : Fin K → G, (Z g : ℝ) ^ 2) ≤
          (A.card * (Fintype.card G) ^ (K - 1) +
            A.card * A.card * (Fintype.card G) ^ (K - 2) : ℕ) := by
      exact_mod_cast hsumZ2
    have hsumD_expand :
        (∑ g : Fin K → G, (D g) ^ 2) =
          (Fintype.card G : ℝ) ^ 2 * (∑ g : Fin K → G, (Z g : ℝ) ^ 2)
          - 2 * (Fintype.card G : ℝ) * (A.card : ℝ) *
              (∑ g : Fin K → G, (Z g : ℝ))
          + ((Finset.univ : Finset (Fin K → G)).card : ℝ) * (A.card : ℝ) ^ 2 := by
      dsimp [D]
      calc
        (∑ g : Fin K → G,
            ((Fintype.card G : ℝ) * (Z g : ℝ) - (A.card : ℝ)) ^ 2)
            = ∑ g : Fin K → G,
                ((Fintype.card G : ℝ) ^ 2 * (Z g : ℝ) ^ 2
                  - 2 * (Fintype.card G : ℝ) * (A.card : ℝ) * (Z g : ℝ)
                  + (A.card : ℝ) ^ 2) := by
              apply Finset.sum_congr rfl
              intro g _
              ring
        _ = (Fintype.card G : ℝ) ^ 2 * (∑ g : Fin K → G, (Z g : ℝ) ^ 2)
            - 2 * (Fintype.card G : ℝ) * (A.card : ℝ) *
                (∑ g : Fin K → G, (Z g : ℝ))
            + ((Finset.univ : Finset (Fin K → G)).card : ℝ) * (A.card : ℝ) ^ 2 := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
                Finset.sum_const, nsmul_eq_mul]
    have hsumD_le :
        (∑ g : Fin K → G, (D g) ^ 2) ≤
          ((Finset.univ : Finset (Fin K → G)).card : ℝ) *
            (A.card : ℝ) * (Fintype.card G : ℝ) := by
      rw [hsumD_expand, hsumZ_real]
      have hnonneg : 0 ≤ (Fintype.card G : ℝ) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hsumZ2_real hnonneg
      have halg :
          (Fintype.card G : ℝ) ^ 2 *
              (A.card * (Fintype.card G) ^ (K - 1) +
                A.card * A.card * (Fintype.card G) ^ (K - 2) : ℕ)
            - 2 * (Fintype.card G : ℝ) * (A.card : ℝ) *
                (A.card * (Fintype.card G) ^ (K - 1) : ℕ)
            + ((Finset.univ : Finset (Fin K → G)).card : ℝ) * (A.card : ℝ) ^ 2
          =
          ((Finset.univ : Finset (Fin K → G)).card : ℝ) *
            (A.card : ℝ) * (Fintype.card G : ℝ) := by
        rw [hOmega_card]
        let n : ℕ := Fintype.card G
        let q : ℕ := A.card
        change
          ((n : ℝ) ^ 2 * ((q * n ^ (K - 1) + q * q * n ^ (K - 2) : ℕ) : ℝ)
              - 2 * (n : ℝ) * (q : ℝ) * ((q * n ^ (K - 1) : ℕ) : ℝ)
              + ((n ^ K : ℕ) : ℝ) * (q : ℝ) ^ 2) =
            ((n ^ K : ℕ) : ℝ) * (q : ℝ) * (n : ℝ)
        have hk1 : K - 1 = (K - 2) + 1 := by omega
        have hk2 : K = (K - 2) + 2 := by omega
        rw [hk1, hk2]
        norm_num [pow_add, pow_succ, pow_two]
        ring
      nlinarith [hmul, halg]
    have hscaled_sq :
        (bad.card : ℝ) * (A.card : ℝ) ^ 2 ≤
          ((Finset.univ : Finset (Fin K → G)).card : ℝ) *
            (A.card : ℝ) * (Fintype.card G : ℝ) :=
      le_trans hbad_lower hsumD_le
    have hscaled :
        (bad.card : ℝ) * (A.card : ℝ) ≤
          ((Finset.univ : Finset (Fin K → G)).card : ℝ) * (Fintype.card G : ℝ) := by
      exact le_of_mul_le_mul_right (by nlinarith [hscaled_sq]) hA_pos_real
    have hbad_le :
        (bad.card : ℝ) ≤
          ((Finset.univ : Finset (Fin K → G)).card : ℝ) *
            (Fintype.card G : ℝ) / (A.card : ℝ) :=
      (le_div_iff₀ hA_pos_real).2 hscaled
    simpa [bad, hOmega_card, hA_card_real, mul_comm, mul_left_comm, mul_assoc] using hbad_le
  · have hK_eq : K = 1 := by omega
    subst K
    have hbad_le_univ :
        (bad.card : ℝ) ≤ (Fintype.card G : ℝ) := by
      have hbad_le_nat : bad.card ≤ (Finset.univ : Finset (Fin 1 → G)).card :=
        Finset.card_le_univ _
      rw [hOmega_card] at hbad_le_nat
      simpa using (by exact_mod_cast hbad_le_nat : (bad.card : ℝ) ≤ ((Fintype.card G) ^ 1 : ℕ))
    have hN_ge_one : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := G)
    have hN_le_sq : (Fintype.card G : ℝ) ≤ (Fintype.card G : ℝ) * (Fintype.card G : ℝ) := by
      nlinarith [hN_ge_one]
    calc
      (Finset.univ.filter
          (fun g : Fin 1 → G =>
            ∀ S : Finset (Fin 1), S.Nonempty → subsetProd S g ≠ 1)).card
          ≤ (Fintype.card G : ℝ) := by simpa [bad] using hbad_le_univ
      _ ≤ (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ 1 / ((2 : ℝ) ^ 1 - 1) := by
        norm_num [pow_one]
        exact hN_le_sq

end Erdos696

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos697/Erdos697WeightedSubset.lean` -/

section
/-!
# Weighted subsets and almost-uniform subset products

The Bernoulli law on a finite prime set, conditional on its cardinality,
is the elementary-symmetric law with odds `p / (1-p)`.  This file compares
that law with independent draws from its one-coordinate weighted residue
distribution.  The factorial loss from ordering a subset is kept exactly;
the exponential series then sums all cardinality strata without losing the
sharp `log 2` constant.
-/

open scoped BigOperators

namespace Erdos697.WeightedSubset

noncomputable section

/-! ## Pushing product weights through a finite map -/

/-! ## Enumerating a fixed-cardinality subset -/

section Enumeration

variable {I : Type*} [Fintype I] [LinearOrder I]

end Enumeration

/-! ## Almost-uniform residue tuples -/

section AlmostUniform

variable {I G : Type*} [Fintype I] [Fintype G] [Nonempty G]
  [DecidableEq G]

end AlmostUniform

/-! ## The two subset-product events used in the density argument -/

section SubsetProductEvents

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-! The dual estimate used for the zero-limit direction.  Here a selected
subset is bad when one of its nonempty subproducts lands in a prescribed
finite target set. -/

def hitsSet {I : Type*} (f : I → G) (B : Finset G) (S : Finset I) : Prop :=
  ∃ T : Finset I, T ⊆ S ∧ T.Nonempty ∧ (∏ i ∈ T, f i) ∈ B

end SubsetProductEvents

end

end Erdos697.WeightedSubset

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos697/Erdos697Cover.lean` -/

section
/-!
# CRT cover events for the density-zero half of Erdős 697

This file conditions the independent prime-divisibility model on a fixed
small smooth factor.  Coprimality makes the extra coordinate independent,
so the resulting density is exactly `1/a` times the Bernoulli probability
of the large-prime event.
-/

open scoped BigOperators

namespace Erdos697.Cover

noncomputable section

open Erdos697

variable {I G : Type*} [Fintype I] [DecidableEq I]
  [Fintype G] [DecidableEq G] [CommGroup G]

/-- Large coordinates selected by divisibility. -/
def selected (q : I → ℕ) (n : ℕ) : Finset I :=
  Finset.univ.filter fun i => q i ∣ n

/-- A cover obtained by conditioning on one fixed factor and imposing an
arbitrary predicate on the remaining exact divisibility coordinates. -/
def eventSet (a : ℕ) (q : I → ℕ) (Good : Finset I → Prop) : Set ℕ :=
  {n | a ∣ n ∧ Good (selected q n)}

/-- The event used to cover an eligible divisor after its small part is
removed: either too many large primes divide `n`, or a nonempty selected
subproduct hits the required target set. -/
def set (a : ℕ) (q : I → ℕ) (f : I → G) (B : Finset G)
    (Kmax : ℕ) : Set ℕ :=
  {n | a ∣ n ∧
    (Kmax < (selected q n).card ∨
      WeightedSubset.hitsSet f B (selected q n))}

private theorem weight_insertNone
    (pa : ℝ) (p : I → ℝ) (S : Finset I) :
    Bernoulli.weight (Finset.univ : Finset (Option I))
        (fun o => o.elim pa p) S.insertNone =
      pa * Bernoulli.weight (Finset.univ : Finset I) p S := by
  classical
  unfold Bernoulli.weight
  rw [univ_option, Finset.prod_insertNone]
  have hdiff :
      (Finset.univ : Finset I).insertNone \ S.insertNone =
        ((Finset.univ : Finset I) \ S).map Function.Embedding.some := by
    ext (_ | i) <;> simp
  rw [hdiff, Finset.prod_map]
  simp only [Option.elim_none, Option.elim_some,
    Function.Embedding.some_apply]
  ring

private theorem sum_option_good_eq
    (pa : ℝ) (p : I → ℝ) (Good : Finset I → Prop)
    [DecidablePred Good] :
    (∑ T ∈ (Finset.univ : Finset (Finset (Option I))).filter
        (fun T => none ∈ T ∧ Good T.eraseNone),
      Bernoulli.weight Finset.univ (fun o => o.elim pa p) T) =
      pa * ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Good,
        Bernoulli.weight Finset.univ p S := by
  classical
  have hreindex :
      (∑ T ∈ (Finset.univ : Finset (Finset (Option I))).filter
          (fun T => none ∈ T ∧ Good T.eraseNone),
        Bernoulli.weight Finset.univ (fun o => o.elim pa p) T) =
        ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Good,
          Bernoulli.weight Finset.univ (fun o => o.elim pa p) S.insertNone := by
    apply Finset.sum_bij
      (fun T (_ : T ∈ (Finset.univ : Finset (Finset (Option I))).filter
        (fun T => none ∈ T ∧ Good T.eraseNone)) => T.eraseNone)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact hT.2
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hnone₁ : none ∈ T₁ := by
        exact (Finset.mem_filter.mp hT₁).2.1
      have hnone₂ : none ∈ T₂ := by
        exact (Finset.mem_filter.mp hT₂).2.1
      calc
        T₁ = T₁.eraseNone.insertNone := by
          rw [Finset.insertNone_eraseNone, Finset.insert_eq_self.mpr hnone₁]
        _ = T₂.eraseNone.insertNone := by rw [hEq]
        _ = T₂ := by
          rw [Finset.insertNone_eraseNone, Finset.insert_eq_self.mpr hnone₂]
    · intro S hS
      refine ⟨S.insertNone, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.none_mem_insertNone, by simpa using hS⟩
    · intro T hT
      have hnone : none ∈ T := by
        exact (Finset.mem_filter.mp hT).2.1
      have hTform : T = T.eraseNone.insertNone := by
        rw [Finset.insertNone_eraseNone, Finset.insert_eq_self.mpr hnone]
      rw [← hTform]
  rw [hreindex, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  exact weight_insertNone pa p S

/-- Exact CRT density after conditioning on a fixed coprime factor, for an
arbitrary event on the remaining prime-divisibility coordinates. -/
theorem eventSet_hasDensity
    [LinearOrder I]
    (a : ℕ) (ha : 0 < a)
    (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (hpair : Pairwise (Function.onFun Nat.Coprime q))
    (hacop : ∀ i, Nat.Coprime a (q i))
    (Good : Finset I → Prop) [DecidablePred Good] :
    (eventSet a q Good).HasDensity
      ((1 : ℝ) / a *
        ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Good,
          Bernoulli.weight Finset.univ (fun i => 1 / (q i : ℝ)) S) := by
  classical
  let q' : Option I → ℕ := fun o => o.elim a q
  let Good' : Finset (Option I) → Prop := fun T =>
    none ∈ T ∧ Good T.eraseNone
  letI (o : Option I) : NeZero (q' o) := ⟨by
    cases o with
    | none => simpa [q'] using ha.ne'
    | some i => simpa [q'] using (hq i).ne'⟩
  have hpair' : Pairwise (Function.onFun Nat.Coprime q') := by
    intro x y hxy
    cases x with
    | none =>
        cases y with
        | none => exact (hxy rfl).elim
        | some j =>
            change Nat.Coprime (q' none) (q' (some j))
            simpa [q'] using hacop j
    | some i =>
        cases y with
        | none =>
            change Nat.Coprime (q' (some i)) (q' none)
            simpa [q', Nat.coprime_comm] using hacop i
        | some j =>
            exact hpair (by intro h; apply hxy; simpa using h)
  let Q : ℕ := ∏ o, q' o
  letI : NeZero Q := ⟨by
    dsimp [Q]
    exact Finset.prod_ne_zero_iff.mpr fun o _ => NeZero.ne (q' o)⟩
  have hnone (n : ℕ) :
      none ∈ CRTModel.zeroSet q'
          (ZMod.prodEquivPi q' hpair' (n : ZMod Q)) ↔ a ∣ n := by
    rw [CRTModel.mem_zeroSet, ZMod.prodEquivPi_apply]
    rw [ZMod.castHom_apply,
      ZMod.cast_natCast
        (Finset.dvd_prod_of_mem q' (Finset.mem_univ none)) n]
    change (n : ZMod (q' none)) = 0 ↔ a ∣ n
    rw [ZMod.natCast_eq_zero_iff]
    rfl
  have herase (n : ℕ) :
      (CRTModel.zeroSet q'
          (ZMod.prodEquivPi q' hpair' (n : ZMod Q))).eraseNone =
        selected q n := by
    ext i
    rw [Finset.mem_eraseNone, CRTModel.mem_zeroSet,
      ZMod.prodEquivPi_apply]
    rw [ZMod.castHom_apply,
      ZMod.cast_natCast
        (Finset.dvd_prod_of_mem q' (Finset.mem_univ (some i))) n]
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
    change (n : ZMod (q' (some i))) = 0 ↔ q i ∣ n
    rw [ZMod.natCast_eq_zero_iff]
    rfl
  have hpFun : (fun o : Option I => 1 / (q' o : ℝ)) =
      (fun o => o.elim ((1 : ℝ) / a) (fun i => 1 / (q i : ℝ))) := by
    funext o
    cases o <;> rfl
  have hcrt := CRTModel.crt_zeroSet_good_hasDensity q' hpair' Good'
  convert hcrt using 1
  · ext n
    simp only [eventSet, Set.mem_setOf_eq, Good']
    rw [herase, hnone]
  · rw [hpFun]
    simpa [Good'] using
      (sum_option_good_eq (I := I) ((1 : ℝ) / a)
        (fun i => 1 / (q i : ℝ)) Good).symm

end

end Erdos697.Cover

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Density.lean` -/

section
/-!
# A density-zero bound for increasing totients

This file isolates the elementary divisibility argument for the `o(N)` part
of Erdős Problem 49.  The input is only that Euler's totient is strictly
increasing on a finite set.  The output is uniform in that finite set.

The proof uses the fact that almost every integer has arbitrarily many
distinct prime divisors.  Each odd prime divisor contributes a factor `2` to
the totient.  Thus, outside a set of arbitrarily small density, all totients
are divisible by a prescribed power of two.  Strict increase makes the
totient values distinct, and there are only `N / 2^k + 1` multiples of
`2^k` below `N`.
-/

open _root_.Filter _root_.Set _root_.Topology
open scoped BigOperators

namespace Density

noncomputable section

/-- The selected prime divisors from the primes below `M`. -/
def selectedPrimes (M n : ℕ) : Finset ℕ :=
  ((Finset.range M).filter Nat.Prime).filter fun p ↦ p ∣ n

/-- Integers having at most `k` prime divisors below `M`. -/
def fewSelectedPrimes (k M : ℕ) : Set ℕ :=
  {n | (selectedPrimes M n).card ≤ k}

/-- The Bernoulli probability which occurs as the density of
`fewSelectedPrimes k M`. -/
def fewSelectedDensity (k M : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ :
      Finset (Finset ↑((Finset.range M).filter Nat.Prime))).filter
        (fun S ↦ S.card ≤ k),
    Erdos697.Bernoulli.weight Finset.univ
      (fun p : ↑((Finset.range M).filter Nat.Prime) ↦
        1 / (p.1 : ℝ)) S

/-- The mean number of selected primes in the finite Bernoulli model. -/
def selectedPrimeMean (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range M).filter Nat.Prime, 1 / (p : ℝ)

/-- Every collection of `k` distinct odd prime divisors of `n` contributes
at least `2^k` to Euler's product for `φ(n)`. -/
lemma pow_two_dvd_totient_of_odd_primeFactors
    {n k : ℕ} {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors)
    (hsodd : ∀ p ∈ s, p ≠ 2)
    (hk : k ≤ s.card) :
    2 ^ k ∣ Nat.totient n := by
  have htwo_each : ∀ p ∈ s, 2 ∣ p - 1 := by
    intro p hp
    exact even_iff_two_dvd.mp
      ((Nat.prime_of_mem_primeFactors (hs hp)).even_sub_one (hsodd p hp))
  have htwo_prod : 2 ^ s.card ∣ ∏ p ∈ s, (p - 1) := by
    simpa using
      (Finset.prod_dvd_prod_of_dvd (s := s) (fun _ ↦ 2) (fun p ↦ p - 1)
        htwo_each)
  have hsmall_prod : (∏ p ∈ s, (p - 1)) ∣
      ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p ↦ p - 1) hs
  have hpow : 2 ^ k ∣ 2 ^ s.card := pow_dvd_pow 2 hk
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact hpow.trans (htwo_prod.trans (hsmall_prod.trans (dvd_mul_left _ _)))

/-- More than `k` selected prime divisors force `2^k ∣ φ(n)`.  The
one possible selected even prime is discarded. -/
lemma pow_two_dvd_totient_of_many_selected {k M n : ℕ}
    (hcard : k < (selectedPrimes M n).card) :
    2 ^ k ∣ Nat.totient n := by
  by_cases hn : n = 0
  · simp [hn]
  let s := (selectedPrimes M n).erase 2
  have hs : s ⊆ n.primeFactors := by
    intro p hp
    have hpselected : p ∈ selectedPrimes M n :=
      (Finset.mem_erase.mp hp).2
    have hpdata := Finset.mem_filter.mp hpselected
    have hpprime := (Finset.mem_filter.mp hpdata.1).2
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpdata.2, hn⟩
  have hsodd : ∀ p ∈ s, p ≠ 2 := by
    intro p hp
    exact (Finset.mem_erase.mp hp).1
  have hk : k ≤ s.card := by
    by_cases htwo : 2 ∈ selectedPrimes M n
    · rw [show s.card = (selectedPrimes M n).card - 1 by
          simp [s, Finset.card_erase_of_mem htwo]]
      omega
    · simp [s, Finset.erase_eq_of_notMem htwo]
      omega
  exact pow_two_dvd_totient_of_odd_primeFactors hs hsodd hk

/-- The exact natural density of the finite-prime exceptional set, expressed
as a Bernoulli lower-tail probability. -/
lemma fewSelectedPrimes_hasDensity (k M : ℕ) :
    (fewSelectedPrimes k M).HasDensity (fewSelectedDensity k M) := by
  let P := (Finset.range M).filter Nat.Prime
  let q : ↑P → ℕ := fun p ↦ p.1
  have hq : ∀ i, 0 < q i := fun i ↦
    (Finset.mem_filter.mp i.2).2.pos
  have hpair : Pairwise (Function.onFun Nat.Coprime q) := by
    intro p r hpr
    have hp := (Finset.mem_filter.mp p.2).2
    have hr := (Finset.mem_filter.mp r.2).2
    exact hp.coprime_iff_not_dvd.mpr fun hd ↦
      hpr (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd))
  have hacop : ∀ i, Nat.Coprime 1 (q i) := fun _ ↦ Nat.coprime_one_left _
  have h := Erdos697.Cover.eventSet_hasDensity
    (I := ↑P) 1 (by norm_num) q hq hpair hacop
    (fun S : Finset ↑P ↦ S.card ≤ k)
  convert h using 1
  · ext n
    simp only [fewSelectedPrimes, Set.mem_ofPred_eq,
      Erdos697.Cover.eventSet, one_dvd, true_and]
    have hcard :
        ((P.filter fun p ↦ p ∣ n).card) =
          ((P.attach.filter fun p ↦ p.1 ∣ n).card) := by
      have hfilter := Finset.filter_attach (fun p : ℕ ↦ p ∣ n) P
      rw [hfilter]
      simp
    change ((P.filter fun p ↦ p ∣ n).card ≤ k) ↔
      ((P.attach.filter fun p ↦ p.1 ∣ n).card ≤ k)
    rw [hcard]
  · simp [fewSelectedDensity, P, q]

/-- The reciprocal-prime mean tends to infinity.  This is the only analytic
input needed for the density-zero argument. -/
lemma selectedPrimeMean_tendsto_atTop :
    Tendsto selectedPrimeMean atTop atTop := by
  have hnonsum : ¬ Summable
      (fun p : ℕ ↦ if p.Prime then (1 / (p : ℝ)) else 0) := by
    intro h
    apply not_summable_one_div_on_primes
    convert h using 1
    ext p
    simp [Set.indicator]
  have hsum : Tendsto
      (fun M : ℕ ↦ ∑ p ∈ (Finset.range M).filter Nat.Prime,
        (1 / (p : ℝ))) atTop atTop := by
    convert (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun p : ℕ ↦ by split_ifs <;> positivity)).mp hnonsum using 1
    funext M
    simp [Finset.sum_filter]
  change Tendsto
    (fun M : ℕ ↦ ∑ p ∈ (Finset.range M).filter Nat.Prime,
      1 / (p : ℝ)) atTop atTop
  exact hsum

/-- For each fixed `k`, the density of integers having at most `k` selected
prime divisors tends to zero as the prime cutoff tends to infinity. -/
lemma fewSelectedDensity_tendsto_zero (k : ℕ) :
    Tendsto (fewSelectedDensity k) atTop (nhds 0) := by
  let c : ℝ :=
    (1 / 2 : ℝ) * ((1 - (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ))) +
      (1 / (1 + ((1 - (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)))) - 1)
  have hc : c < 0 := by
    exact Erdos697.Bernoulli.lower_exponent_neg (by norm_num) (by norm_num)
  have hmean := selectedPrimeMean_tendsto_atTop
  have hexp : Tendsto (fun M ↦ Real.exp (c * selectedPrimeMean M))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hmean.const_mul_atTop_of_neg hc)
  apply squeeze_zero' (g := fun M ↦ Real.exp (c * selectedPrimeMean M))
  · exact Eventually.of_forall fun M ↦ by
      unfold fewSelectedDensity
      apply Finset.sum_nonneg
      intro S hS
      apply Erdos697.Bernoulli.weight_nonneg
      · intro p hp
        positivity
      · intro p hp
        have hpPrime := (Finset.mem_filter.mp p.2).2
        have hpOne : (1 : ℝ) ≤ p.1 := by exact_mod_cast hpPrime.one_le
        exact (div_le_one (by positivity)).2 hpOne
      · apply Finset.mem_powerset.mpr
        intro p hp
        simpa using p.property
  · filter_upwards [hmean.eventually_ge_atTop (2 * (k + 1 : ℝ))] with M hM
    let P := (Finset.range M).filter Nat.Prime
    let p : ↑P → ℝ := fun q ↦ 1 / (q.1 : ℝ)
    have hp0 : ∀ q ∈ (Finset.univ : Finset ↑P), 0 ≤ p q := by
      intro q hq
      positivity
    have hp1 : ∀ q ∈ (Finset.univ : Finset ↑P), p q ≤ 1 := by
      intro q hq
      have hqPrime := (Finset.mem_filter.mp q.2).2
      have hqOne : (1 : ℝ) ≤ q.1 := by exact_mod_cast hqPrime.one_le
      exact (div_le_one (by positivity)).2 hqOne
    have hK : ((k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * selectedPrimeMean M := by
      norm_num [Nat.cast_add] at hM ⊢
      linarith
    have htail := Erdos697.Bernoulli.lower_tail_chernoff
      (Finset.univ : Finset ↑P) p hp0 hp1
      (K := k + 1) (EW := selectedPrimeMean M) (r := (1 / 2 : ℝ))
      (by
        exact (Finset.sum_attach P
          (fun q : ℕ ↦ 1 / (q : ℝ))).symm)
      (by norm_num) (by norm_num) hK
    change (∑ T ∈ (Finset.univ : Finset (Finset ↑P)).filter
        (fun T ↦ T.card ≤ k),
      Erdos697.Bernoulli.weight (Finset.univ : Finset ↑P) p T) ≤
        Real.exp (c * selectedPrimeMean M)
    rw [show (Finset.univ : Finset (Finset ↑P)) =
        (Finset.univ : Finset ↑P).powerset by
      ext T
      simp only [Finset.mem_univ, Finset.mem_powerset, true_iff]
      intro q hq
      simpa using q.property]
    simpa [Nat.lt_succ_iff, c] using htail
  · exact hexp

end

end Density

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Combinatorics.lean` -/

/-!
# Finite monotone capacities for Erdős Problem 49

This file contains the purely finite part of Tao's decomposition argument.
The capacity of a finite set is the largest cardinality of a subset on which
Euler's totient is nondecreasing.  Capacity is monotone, bounded by ordinary
cardinality, and subadditive under unions.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Euler's totient is weakly increasing on `A` in the ambient order. -/
def TotientMonotoneOn (A : Finset ℕ) : Prop :=
  ∀ ⦃m⦄, m ∈ A → ∀ ⦃n⦄, n ∈ A → m ≤ n →
    Nat.totient m ≤ Nat.totient n

/-- Euler's totient is strictly increasing on `A` in the ambient order. -/
def TotientStrictOn (A : Finset ℕ) : Prop :=
  ∀ ⦃m⦄, m ∈ A → ∀ ⦃n⦄, n ∈ A → m < n →
    Nat.totient m < Nat.totient n

lemma TotientMonotoneOn.mono {A B : Finset ℕ}
    (hA : TotientMonotoneOn A) (hBA : B ⊆ A) :
    TotientMonotoneOn B := by
  intro m hm n hn hmn
  exact hA (hBA hm) (hBA hn) hmn

lemma TotientStrictOn.mono {A B : Finset ℕ}
    (hA : TotientStrictOn A) (hBA : B ⊆ A) :
    TotientStrictOn B := by
  intro m hm n hn hmn
  exact hA (hBA hm) (hBA hn) hmn

/-- The monotone subsets of an arbitrary finite ambient set. -/
def monotoneSubsets (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter (TotientMonotoneOn ·)

@[simp] lemma mem_monotoneSubsets {S A : Finset ℕ} :
    A ∈ monotoneSubsets S ↔ A ⊆ S ∧ TotientMonotoneOn A := by
  simp [monotoneSubsets]

/-! ## Finite interval-packing bounds -/

/-- The ambient interval `[1,N]` has exactly `N` elements. -/
@[simp] lemma card_Icc_one (N : ℕ) : (Finset.Icc 1 N).card = N := by
  simp [Nat.add_one_sub_one]

/-! ## Integer hulls -/

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Arithmetic.lean` -/

section
/-!
# Arithmetic comparison lemmas for Erdős Problem 49

The primary part of Tao's argument orders integers `d * p` first by the
reduced rational number `φ(d) / d`.  The key finite fact is that two distinct
ratios coming from denominators at most `D` are separated by at least
`1 / D²`.  This file also records the exact totient formula after adjoining a
new prime factor.
-/

open scoped BigOperators

/-- The rational totient ratio used to label primary fibres. -/
def totientRatio (d : ℕ) : ℚ := (d.totient : ℚ) / (d : ℚ)

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PrimaryPacking.lean` -/

section
/-!
# The finite primary packing calculation

This file isolates the sharp-constant bookkeeping in Tao's primary set.
All analytic information is supplied through a pointwise estimate for one
`d`-slice of one interval hull.  The theorem then combines disjoint hulls with
the exact reciprocal-mass bound for a totient-ratio fibre.
-/

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

def ratioFibre (D : ℕ) (q : ℚ) : Finset ℕ :=
  (Finset.Icc 1 D).filter fun d ↦ totientRatio d = q

@[simp] lemma mem_ratioFibre {D d : ℕ} {q : ℚ} :
    d ∈ ratioFibre D q ↔ 1 ≤ d ∧ d ≤ D ∧ totientRatio d = q := by
  simp [ratioFibre, and_assoc]

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Smooth.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Smooth-number infrastructure for Erdős Problem 49

This file uses the non-strict convention that `n` is `y`-smooth when every
prime factor of `n` is at most `y`.  Mathlib's `Nat.smoothNumbers k` uses the
strict inequality `p < k`; consequently our predicate is exactly membership
in `Nat.smoothNumbers (y + 1)`.

The last section records a completely finite Euler-product identity.  It is
the algebraic core of Rankin's method: summing multiplicative weights over a
box of prime exponents factors as a product of finite geometric sums.
-/

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- `n` is a positive `y`-smooth integer: all its prime factors are at most
`y`.  Requiring `n ≠ 0` is important, since Mathlib assigns the empty prime
factor set to zero. -/
def Smooth (y n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p ≤ y

instance (y : ℕ) : DecidablePred (Smooth y) := fun _ ↦ inferInstance

@[simp] lemma smooth_zero (y : ℕ) : ¬ Smooth y 0 := by
  simp [Smooth]

@[simp] lemma smooth_one (y : ℕ) : Smooth y 1 := by
  simp [Smooth]

/-- The finite set of `y`-smooth positive integers at most `x`. -/
def smoothUpTo (x y : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (Smooth y)

@[simp] lemma mem_smoothUpTo {x y n : ℕ} :
    n ∈ smoothUpTo x y ↔ n ≤ x ∧ Smooth y n := by
  simp [smoothUpTo, Nat.lt_succ_iff, and_comm]

/-! ## Finite Euler products -/

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/Auxiliary.lean` -/

/-!
### Auxiliary lemmas
-/

section
open _root_.Complex
-- see https://leanprover.zulipchat.com/#narrow/stream/217875-Is-there-code-for-X.3F/topic/Differentiability.20of.20the.20natural.20map.20.E2.84.9D.20.E2.86.92.20.E2.84.82/near/418095234

open _root_.Complex in
private lemma _root_.Complex.hasDerivAt_ofReal (x : ℝ) : HasDerivAt ofReal 1 x :=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x

open _root_.Complex in
private lemma _root_.Complex.deriv_ofReal (x : ℝ) : deriv ofReal x = 1 :=
  (hasDerivAt_ofReal x).deriv

open _root_.Complex in
private lemma _root_.Complex.differentiableAt_ofReal (x : ℝ) : DifferentiableAt ℝ ofReal x :=
  (hasDerivAt_ofReal x).differentiableAt

end

open _root_.DifferentiableAt in
private lemma _root_.DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

open _root_.Differentiable in
private lemma _root_.Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

open _root_.DifferentiableAt in
private lemma _root_.DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt

open _root_.Differentiable in
private lemma _root_.Differentiable.ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) :=
  fun _ ↦ hf.differentiableAt.ofReal_comp

open _root_.HasDerivAt in
open _root_.Complex ContinuousLinearMap in
private lemma _root_.HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]

open _root_.DifferentiableAt in
private lemma _root_.DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂

open _root_.Differentiable in
private lemma _root_.Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff

lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/MellinCalculus.lean` -/

section
open scoped ContDiff

set_option lang.lemmaCmd true

-- TODO: move near `MeasureTheory.setIntegral_prod`
open _root_.MeasureTheory in
private theorem _root_.MeasureTheory.setIntegral_integral_swap {α : Type*} {β : Type*} {E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
    {ν : MeasureTheory.Measure β} [NormedAddCommGroup E]
    [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
    (f : α → β → E) {s : Set α} {t : Set β}
    (hf : IntegrableOn (f.uncurry) (s ×ˢ t) (μ.prod ν)) :
    (∫ (x : α) in s, ∫ (y : β) in t, f x y ∂ν ∂μ)
      = ∫ (y : β) in t, ∫ (x : α) in s, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  convert hf.integrable
  exact Measure.prod_restrict s t

-- How to deal with this coercion?... Ans: (f ·)
--- noncomputable def funCoe (f : ℝ → ℝ) : ℝ → ℂ := fun x ↦ f x

open _root_.Complex _root_.Topology _root_.Filter _root_.Real _root_.MeasureTheory _root_.Set

variable {𝕂 : Type*} [RCLike 𝕂]

open _root_.MeasureTheory in
private lemma _root_.MeasureTheory.integral_comp_mul_right_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (y * a) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_mul_right_Ioi (fun y ↦ f y / y) 0 ha
  simp only [RCLike.ofReal_mul, zero_mul, eq_inv_smul_iff₀ (ne_of_gt ha)] at this
  rw [← integral_smul] at this
  rw [← this, setIntegral_congr_fun (by simp)]
  intro _ _
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [mul_comm (a : 𝕂), div_mul, mul_div_assoc, div_self ?_, mul_one]
  exact (RCLike.ofReal_ne_zero).mpr <| ne_of_gt ha

open _root_.MeasureTheory in
private lemma _root_.MeasureTheory.integral_comp_mul_left_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a * y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  convert integral_comp_mul_right_I0i_haar f ha using 5; ring

-- TODO: generalize to `RCLike`
open _root_.MeasureTheory in
private lemma _root_.MeasureTheory.integral_comp_rpow_I0i_haar_real (f : ℝ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    ∫ (y : ℝ) in Ioi 0, |p| * f (y ^ p) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  rw [← integral_comp_rpow_Ioi (fun y ↦ f y / y) hp, setIntegral_congr_fun (by simp)]
  intro y hy
  have ypos : 0 < y := mem_Ioi.mp hy
  simp only [rpow_sub_one ypos.ne', smul_eq_mul]
  field_simp

open _root_.MeasureTheory in
private lemma _root_.MeasureTheory.integral_comp_inv_I0i_haar (f : ℝ → 𝕂) :
    ∫ (y : ℝ) in Ioi 0, f (1 / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_rpow_Ioi (fun y ↦ f y / y) (p := -1) (by simp)
  rw [← this, setIntegral_congr_fun (by simp)]
  intro y hy
  have : (y : 𝕂) ≠ 0 := (RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
  simp only [abs_neg, abs_one, rpow_neg_one, map_inv₀, div_inv_eq_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal]
  ring_nf
  simp [field]

open _root_.MeasureTheory in
private lemma _root_.MeasureTheory.integral_comp_div_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  calc
    _ = ∫ (y : ℝ) in Ioi 0, f (a * y) / y := ?_
    _ = _ := integral_comp_mul_left_I0i_haar f ha
  convert (integral_comp_inv_I0i_haar fun y ↦ f (a * (1 / y))).symm using 4
  · rw [mul_one_div]
  · rw [one_div_one_div]

open _root_.Function in
@[simp]
private lemma _root_.Function.support_abs {α : Type*} (f : α → 𝕂) :
    (fun x ↦ ‖f x‖).support = f.support := by
  simp only [support, ne_eq]; simp_rw [norm_ne_zero_iff]

open _root_.Function in
@[simp]
private lemma _root_.Function.support_ofReal {f : ℝ → ℝ} :
    (fun x ↦ ((f x) : ℂ)).support = f.support := by
  apply Function.support_comp_eq (g := ofReal); simp

open _root_.Function in
private lemma _root_.Function.support_mul_subset_of_subset {s : Set ℝ} {f g : ℝ → 𝕂}
    (fSupp : f.support ⊆ s) : (f * g).support ⊆ s := by
  simp_rw [support_mul', inter_subset, subset_union_of_subset_right fSupp]

open _root_.Function in
private lemma _root_.Function.support_deriv_subset_Icc {a b : ℝ} {f : ℝ → 𝕂}
    (fSupp : f.support ⊆ Set.Icc a b) :
    (deriv f).support ⊆ Set.Icc a b := by
    have := support_deriv_subset (f := fun x ↦ f x)
    dsimp [tsupport] at this
    have := subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this

private lemma _root_.SetIntegral.integral_eq_integral_inter_of_support_subset {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set ℝ} {f : ℝ → E} (h : f.support ⊆ t) (ht : MeasurableSet t) :
    ∫ x in s, f x ∂μ = ∫ x in s ∩ t, f x ∂μ := by
  rw [← setIntegral_indicator ht, indicator_eq_self.2 h]

private lemma _root_.SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {f : ℝ → E} (h : f.support ⊆ Icc a b) (hs : Icc a b ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x in Icc a b, f x ∂μ := by
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
      inter_eq_self_of_subset_right hs]

private lemma _root_.intervalIntegral.norm_integral_le_of_norm_le_const' {a b C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hab : a ≤ b) (h : ∀ x ∈ (Icc a b), ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun x hx ↦ h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx

open _root_.Filter in
private lemma _root_.Filter.TendstoAtZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f (𝓝[>]0) (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc; replace hc := (mem_Ioo.mp hc).2
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

open _root_.Filter in
private lemma _root_.Filter.TendstoAtTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f atTop (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioi_mem_atTop b] with c hc; rw [mem_Ioi] at hc
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

open _root_.Filter in
private lemma _root_.Filter.BigO_zero_atZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < a)] with c hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h, (mem_Ioo.mp hc).2]

open _root_.Filter in
private lemma _root_.Filter.BigO_zero_atTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[atTop] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioi_mem_atTop b] with c hc; replace hc := mem_Ioi.mp hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h]

lemma deriv.ofReal_comp' {f : ℝ → ℝ} :
    deriv (fun x : ℝ ↦ (f x : ℂ)) = (fun x ↦ ((deriv f) x : ℂ)) :=
  funext fun _ ↦ deriv.ofReal_comp

/-- *Need differentiability, and decay at `0` and `∞`* -/

lemma PartialIntegration (f g : ℝ → ℂ)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0))
    (gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0))
    (lim_at_zero : Tendsto (f * g) (𝓝[>] 0) (𝓝 0))
    (lim_at_inf : Tendsto (f * g) atTop (𝓝 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x hx ↦ fDiff.hasDerivAt (Ioi_mem_nhds hx))
    (fun x hx ↦ gDiff.hasDerivAt (Ioi_mem_nhds hx))
    fDerivgInt gDerivfInt lim_at_zero lim_at_inf

lemma PartialIntegration_of_support_in_Icc {a b : ℝ} (f g : ℝ → ℂ) (ha : 0 < a)
    (h : a ≤ b)
    (fSupp : f.support ⊆ Set.Icc a b)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fderivCont : ContinuousOn (deriv f) (Ioi 0))
    (gderivCont : ContinuousOn (deriv g) (Ioi 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  have Icc_sub : Icc a b ⊆ Ioi 0 := (Icc_subset_Ioi_iff h).mpr ha
  have fderivSupp := Function.support_deriv_subset_Icc fSupp
  have fgSupp : (f * g).support ⊆ Icc a b := Function.support_mul_subset_of_subset fSupp
  have fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fSupp).mp
    exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
  have gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fderivSupp).mp
    exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
  have lim_at_zero : Tendsto (f * g) (𝓝[>]0) (𝓝 0) :=
    TendstoAtZero_of_support_in_Icc (f * g) ha fgSupp
  have lim_at_inf : Tendsto (f * g) atTop (𝓝 0) := TendstoAtTop_of_support_in_Icc (f * g) fgSupp
  apply PartialIntegration f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf

local notation (name := mellintransform) "𝓜" => mellin

noncomputable def MellinConvolution (f g : ℝ → 𝕂) (x : ℝ) : 𝕂 :=
  ∫ y in Ioi 0, f y * g (x / y) / y

lemma MellinConvolutionSymmetric (f g : ℝ → 𝕂) {x : ℝ} (xpos : 0 < x) :
    MellinConvolution f g x = MellinConvolution g f x := by
  unfold MellinConvolution
  calc
    _ = ∫ y in Ioi 0, f (y * x) * g (1 / y) / y := ?_
    _ = _ := ?_
  · rw [← integral_comp_mul_right_I0i_haar (fun y ↦ f y * g (x / y)) xpos]
    simp [div_mul_cancel_right₀ <| ne_of_gt xpos]
  · convert (integral_comp_inv_I0i_haar fun y ↦ f (y * x) * g (1 / y)).symm using 3
    rw [one_div_one_div, mul_comm, mul_comm_div, one_mul]

set_option backward.isDefEq.respectTransparency false in

lemma MellinConvolutionTransform (f g : ℝ → ℂ) (s : ℂ)
    (hf : IntegrableOn (fun x y ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0)) :
    𝓜 (MellinConvolution f g) s = 𝓜 f s * 𝓜 g s := by
  dsimp [mellin, MellinConvolution]
  set f₁ : ℝ × ℝ → ℂ :=
    fun ⟨x, y⟩ ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)
  calc
    _ = ∫ (x : ℝ) in Ioi 0, ∫ (y : ℝ) in Ioi 0, f₁ (x, y) := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0, f₁ (x, y) :=
        setIntegral_integral_swap _ hf
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x / y) / ↑y * ↑x ^ (s - 1) := rfl
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x * y / y) / ↑y * ↑(x * y) ^ (s - 1) * y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * (g x * ↑x ^ (s - 1)) := ?_
    _ = ∫ (y : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * ∫ (x : ℝ) in Ioi 0, g x * ↑x ^ (s - 1) := ?_
    _ = _ := integral_mul_const _ _
  <;> try (rw [setIntegral_congr_fun (by simp)]; intro y hy; simp only [ofReal_mul])
  · simp only [integral_mul_const, f₁, mul_comm]
  · simp only [integral_mul_const]
    have := integral_comp_mul_right_Ioi
      (fun x ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)) 0 hy
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := slitPlane_ne_zero (Or.inl hy)
    field_simp at this ⊢
    simp only [ofReal_mul, one_div, mul_zero, real_smul, ofReal_inv, field] at this ⊢
    rw [← this]
    field_simp
    congr with x
    ring_nf
  · rw [setIntegral_congr_fun (by simp)]
    intro x hx
    have y_ne_zeroℝ : y ≠ 0 := ne_of_gt (mem_Ioi.mp hy)
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := by exact_mod_cast y_ne_zeroℝ
    field_simp
    rw [mul_cpow_ofReal_nonneg hy.le hx.le]
    ring
  · apply integral_const_mul
  · congr <;> ext <;> ring

set_option backward.isDefEq.respectTransparency false in
lemma MellinOfPsi_aux {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    {s : ℂ} (hs : s ≠ 0) :
    ∫ (x : ℝ) in Ioi 0, (ν x) * (x : ℂ) ^ (s - 1) =
    - (1 / s) * ∫ (x : ℝ) in Ioi 0, (deriv ν x) * (x : ℂ) ^ s := by
  let g (s : ℂ) := fun (x : ℝ)  ↦ x ^ s / s
  have gderiv {s : ℂ} (hs : s ≠ 0) {x: ℝ} (hx : x ∈ Ioi 0) :
      deriv (g s) x = x ^ (s - 1) := by
    have := HasDerivAt.cpow_const (c := s) (hasDerivAt_id (x : ℂ)) (Or.inl hx)
    simp_rw [mul_one, id_eq] at this
    rw [deriv_div_const, deriv.comp_ofReal (e := fun x ↦ x ^ s)]
    · rw [this.deriv, mul_div_right_comm, div_self hs, one_mul]
    · apply hasDerivAt_deriv_iff.mp
      simp only [this.deriv, this]
  calc
    _ =  ∫ (x : ℝ) in Ioi 0, ↑(ν x) * deriv (@g s) x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv (fun x ↦ ↑(ν x)) x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * x ^ s / s := by simp only [mul_div, g]
    _ = _ := ?_
  · rw [setIntegral_congr_fun (by simp)]
    intro _ hx
    simp only [gderiv hs hx]
  · apply PartialIntegration_of_support_in_Icc (ν ·) (g s)
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    · simpa only [Function.support_subset_iff, ne_eq, ofReal_eq_zero]
    · exact (Differentiable.ofReal_comp_iff.mpr
        (diffν.differentiable (by norm_num))).differentiableOn
    · refine DifferentiableOn.div_const ?_ s
      intro a ha
      refine DifferentiableAt.comp_ofReal (e := fun x ↦ x ^ s) ?_ |>.differentiableWithinAt
      apply differentiableAt_fun_id.cpow (differentiableAt_const s) <| by exact Or.inl ha
    · simp only [deriv.ofReal_comp']
      exact continuous_ofReal.comp (diffν.continuous_deriv (by norm_num)) |>.continuousOn
    · apply ContinuousOn.congr (f := fun (x : ℝ) ↦ (x : ℂ) ^ (s - 1)) ?_
        fun x hx ↦ gderiv hs hx
      exact Continuous.continuousOn (by continuity) |>.cpow continuousOn_const (by simp)
  · congr; funext; congr
    apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
    exact diffν.contDiffAt.differentiableAt (by norm_num)
  · simp only [neg_mul, neg_inj]
    conv => lhs; rhs; intro; rw [← mul_one_div, mul_comm]
    rw [integral_const_mul]

-- filter-free version:

lemma MellinOfPsi {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ C > 0, ∀ (σ₁ : ℝ) (_ : 0 < σ₁) (s : ℂ) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2),
    ‖𝓜 (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
  let f := fun (x : ℝ) ↦ ‖deriv ν x‖
  have cont : ContinuousOn f (Icc (1 / 2) 2) :=
    (Continuous.comp (by continuity) <| diffν.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨a, _, max⟩ := isCompact_Icc.exists_isMaxOn (f := f) (by norm_num) cont
  let σ₂ : ℝ := 2
  let C : ℝ := f a * 2 ^ σ₂ * (3 / 2)
  have mainBnd : ∀ (σ₁ : ℝ), 0 < σ₁ → ∀ (s : ℂ), σ₁ ≤ s.re → s.re ≤ 2 →
      ‖𝓜 (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
    intro σ₁ σ₁pos s hs₁ hs₂
    have s_ne_zero: s ≠ 0 := fun h ↦ by linarith [zero_re ▸ h ▸ hs₁]
    simp only [mellin, f, MellinOfPsi_aux diffν suppν s_ne_zero, norm_mul, smul_eq_mul, mul_comm]
    gcongr
    · simp
    calc
      _ ≤ ∫ (x : ℝ) in Ioi 0, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ = ∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ ≤ ‖∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖‖ :=
          le_abs_self _
      _ ≤ _ := ?_
    · simp_rw [norm_integral_le_integral_norm]
    · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
      · simp only [Function.support_abs, Function.support_mul, Function.support_ofReal]
        apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
      · exact (Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const' (C := f a * 2 ^ σ₂)
        (f := fun x ↦ f x * ‖(x : ℂ) ^ s‖) (a := (1 / 2 : ℝ)) ( b := 2) (by norm_num) ?_
      · simp only [Real.norm_eq_abs, norm_real, norm_mul] at this ⊢
        rwa [(by norm_num: |(2 : ℝ) - 1 / 2| = 3 / 2),
            intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at this
      · intro x hx;
        have f_bound := isMaxOn_iff.mp max x hx
        have pow_bound : ‖(x : ℂ) ^ s‖ ≤ 2 ^ σ₂ := by
          rw [norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Icc.mp hx])]
          have xpos : 0 ≤ x := by linarith [(mem_Icc.mp hx).1]
          have h := rpow_le_rpow xpos (mem_Icc.mp hx).2 (by linarith : 0 ≤ s.re)
          exact le_trans h <| rpow_le_rpow_of_exponent_le (by norm_num) hs₂
        convert! mul_le_mul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
  have Cnonneg : 0 ≤ C := by
    have hh := mainBnd 1 (by norm_num) ((3 : ℂ) / 2) (by norm_num) (by norm_num)
    have hhh : 0 ≤ ‖𝓜 (fun x ↦ (ν x : ℂ)) ((3 : ℂ) / 2)‖ := by positivity
    have hhhh : 0 < ‖(3 : ℂ) / 2‖⁻¹ := by norm_num
    have := hhh.trans hh
    exact (mul_nonneg_iff_of_pos_right hhhh).mp this
  by_cases CeqZero : C = 0
  · refine ⟨1, by linarith, ?_⟩
    intro ε εpos s hs₁ hs₂
    have := mainBnd ε εpos s hs₁ hs₂
    rw [CeqZero, zero_mul] at this
    have : 0 ≤ 1 * ‖s‖⁻¹ := by positivity
    linarith
  · exact ⟨C, lt_of_le_of_ne Cnonneg fun a ↦ CeqZero (id (Eq.symm a)), mainBnd⟩

noncomputable def DeltaSpike (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun x ↦ ν (x ^ (1 / ε)) / ε

lemma DeltaSpikeMass {ν : ℝ → ℝ} (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ}
    (εpos : 0 < ε) : ∫ x in Ioi 0, ((DeltaSpike ν ε) x) / x = 1 :=
  calc
    _ = ∫ (x : ℝ) in Ioi 0, (|1/ε| * x ^ (1 / ε - 1)) •
      ((fun z ↦ (ν z) / z) (x ^ (1 / ε))) := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards with x hx
      simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr εpos)]
      symm; calc
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε)) * x ^ (1 / ε - 1) * (1 / ε) := by ring
        _ = _ := by rw [rpow_sub hx, rpow_one]
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε) * x ^ (1 / ε) / x) * (1/ ε) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt (rpow_pos_of_pos hx (1/ε)))]
        _ = (ν (x ^ (1 / ε)) / ε / x) := by ring
    _ = 1 := by
      rw [integral_comp_rpow_Ioi (fun z ↦ (ν z) / z), ← mass_one]
      simp only [ne_eq, div_eq_zero_iff, one_ne_zero, εpos.ne', or_self, not_false_eq_true]

lemma DeltaSpikeSupport_aux {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x).support ⊆ Icc (2 ^ (-ε)) (2 ^ ε) := by
  unfold DeltaSpike
  simp only [one_div, Function.support_subset_iff, ne_eq, ite_eq_left_iff, not_lt, div_eq_zero_iff,
    not_forall, exists_prop, mem_Icc, and_imp]
  intro x hx h; push Not at h
  have := suppν <| Function.mem_support.mpr h.1
  simp only [one_div, mem_Icc] at this
  have hl := (le_rpow_inv_iff_of_pos (by norm_num) hx εpos).mp this.1
  rw [inv_rpow (by norm_num) ε, ← rpow_neg (by norm_num)] at hl
  refine ⟨hl, (rpow_inv_le_iff_of_pos ?_ (by norm_num) εpos).mp this.2⟩
  linarith [(by apply rpow_nonneg (by norm_num) : 0 ≤ (2 : ℝ) ^ (-ε))]

lemma DeltaSpikeSupport' {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    DeltaSpike ν ε x ≠ 0 → x ∈ Icc (2 ^ (-ε)) (2 ^ ε) := by
  intro h
  have : (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x = DeltaSpike ν ε x := by
    simp [xnonneg]
  rw [← this] at h
  exact (Function.support_subset_iff.mp <| DeltaSpikeSupport_aux εpos suppν) _ h

lemma DeltaSpikeSupport {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    x ∉ Icc (2 ^ (-ε)) (2 ^ ε) → DeltaSpike ν ε x = 0 := by
  contrapose!; exact DeltaSpikeSupport' εpos xnonneg suppν

@[fun_prop]
lemma DeltaSpikeContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ DeltaSpike ν ε x) := by
  apply diffν.continuous.comp (g := ν) _ |>.div_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr <| div_nonneg (by norm_num) εpos.le

lemma DeltaSpikeOfRealContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ (DeltaSpike ν ε x : ℂ)) :=
  continuous_ofReal.comp <| DeltaSpikeContinuous εpos diffν

set_option backward.isDefEq.respectTransparency false in

theorem MellinOfDeltaSpike (ν : ℝ → ℝ) {ε : ℝ} (εpos : ε > 0) (s : ℂ) :
    𝓜 (fun x ↦ (DeltaSpike ν ε x : ℂ)) s = 𝓜 (fun x ↦ (ν x : ℂ)) (ε * s) := by
  unfold DeltaSpike
  push_cast
  rw [mellin_div_const, mellin_comp_rpow (fun x ↦ (ν x : ℂ)), abs_of_nonneg (by positivity)]
  simp only [one_div, inv_inv, ofReal_inv, div_inv_eq_mul, real_smul]
  rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
  ring_nf

lemma MellinOfDeltaSpikeAt1_asymp {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ x in Set.Ioi 0, ν x / x = 1) :
    (fun (ε : ℝ) ↦ (𝓜 (fun x ↦ (ν x : ℂ)) ε) - 1) =O[𝓝[>]0] id := by
  have diff : DifferentiableWithinAt ℝ
      (fun (ε : ℝ) ↦ 𝓜 (fun x ↦ (ν x : ℂ)) ε - 1) (Ioi 0) 0 := by
    apply DifferentiableAt.differentiableWithinAt
    simp only [(differentiableAt_const _).fun_sub_iff_left]
    refine DifferentiableAt.comp_ofReal ?_
    refine mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -1) ?_ ?_ (by simp) ?_ (by simp)
    · apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
      have := diffν.continuous; continuity
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atTop_of_support_in_Icc (a := 1 / 2) (b := 2)
      rwa [Function.support_ofReal (f := ν)]
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atZero_of_support_in_Icc (a := 1 / 2) (b := 2) (ha := (by norm_num))
      rwa [Function.support_ofReal (f := ν)]
  have := ofReal_zero ▸ diff.isBigO_sub
  simp only [sub_sub_sub_cancel_right, sub_zero] at this
  convert! this using 1
  simp only [mellin, zero_sub, cpow_neg_one, smul_eq_mul]
  funext ε
  congr 1
  symm
  calc (∫ (t : ℝ) in Ioi 0, (↑t)⁻¹ * ↑(ν t) : ℂ)
      = ∫ (t : ℝ) in Ioi 0, ((ν t / t : ℝ) : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => by push_cast; ring)
    _ = ((∫ t in Ioi 0, ν t / t : ℝ) : ℂ) := integral_ofReal
    _ = 1 := by rw [mass_one, ofReal_one]

lemma MellinOf1 (s : ℂ) (h : s.re > 0) :
    𝓜 ((fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0)) s = 1 / s := by
  convert (hasMellin_one_Ioc h).right
  congr
  simp [Set.indicator_apply, Set.mem_Ioc]

noncomputable def Smooth1 (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  MellinConvolution (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) (DeltaSpike ν ε)

/-% ** Wrong delimiters on purpose, no need to include this in blueprint
\begin{lemma}[Smooth1Properties_estimate]\label{Smooth1Properties_estimate}
\lean{Smooth1Properties_estimate}\leanok
For $\epsilon>0$,
$$
  \log2>\frac{1-2^{-\epsilon}}\epsilon
$$
\end{lemma}
%-/

lemma Smooth1Properties_estimate {ε : ℝ} (εpos : 0 < ε) :
    (1 - 2 ^ (-ε)) / ε < Real.log 2 := by
  apply (div_lt_iff₀' εpos).mpr
  have : 1 - 1 / (2 : ℝ) ^ ε = ((2 : ℝ) ^ ε - 1) / (2 : ℝ) ^ ε := by
    rw [sub_div, div_self (by positivity)]
  rw [← Real.log_rpow (by norm_num), rpow_neg (by norm_num), inv_eq_one_div (2 ^ ε), this]
  set c := (2 : ℝ) ^ ε
  have hc : 1 < c := by
    rw [← rpow_zero (2 : ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) εpos
  apply (div_lt_iff₀' (by positivity)).mpr <| lt_sub_iff_add_lt'.mp ?_
  let f := (fun x ↦ x * Real.log x - x)
  rw [(by simp [f] : -1 = f 1), (by simp [f] : c * Real.log c - c = f c)]
  have mono: StrictMonoOn f <| Ici 1 := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · apply continuousOn_id.mul (continuousOn_id.log ?_) |>.sub continuousOn_id
      intro x hx; simp only [mem_Ici] at hx; simp only [id_eq, ne_eq]; linarith
    · intro x hx; simp only [nonempty_Iio, interior_Ici', mem_Ioi] at hx
      dsimp only [f]
      rw [deriv_fun_sub, deriv_fun_mul, Real.deriv_log, deriv_id'', one_mul, mul_inv_cancel₀]
      · simp [log_pos hx]
      · linarith
      · simp only [differentiableAt_fun_id]
      · simp only [differentiableAt_log_iff, ne_eq]; linarith
      · exact differentiableAt_fun_id.mul <| differentiableAt_fun_id.log (by linarith)
      · simp only [differentiableAt_fun_id]
  exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| le_of_lt hc) hc

lemma Smooth1Properties_below_aux {x ε : ℝ} (hx : x ≤ 1 - Real.log 2 * ε) (εpos : 0 < ε) :
    x < 2 ^ (-ε) := by
  calc
    x ≤ 1 - Real.log 2 * ε := hx
    _ < 2 ^ (-ε) := ?_
  rw [sub_lt_iff_lt_add, add_comm, ← sub_lt_iff_lt_add]
  exact (div_lt_iff₀ εpos).mp <| Smooth1Properties_estimate εpos

lemma Smooth1Properties_below {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ (c : ℝ), 0 < c ∧ c = Real.log 2 ∧
      ∀ (ε x) (_ : 0 < ε), 0 < x → x ≤ 1 - c * ε → Smooth1 ν ε x = 1 := by
  set c := Real.log 2; use c
  refine ⟨log_pos (by norm_num), rfl, ?_⟩
  intro ε x εpos xpos hx
  have hx2 := Smooth1Properties_below_aux hx εpos
  rewrite [← DeltaSpikeMass mass_one εpos]
  unfold Smooth1 MellinConvolution
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        indicator (Ioc 0 1) (fun y ↦ DeltaSpike ν ε (x / y) / ↑y) y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, DeltaSpike ν ε (x / y) / y := ?_
    _ = _ := integral_comp_div_I0i_haar (fun y ↦ DeltaSpike ν ε y) xpos
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    by_cases h : y ≤ 1 <;> simp [indicator, mem_Ioi.mp hy, h]
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    have : y ≠ 0 := by
      rintro rfl
      simp at hy
    simp only [indicator_apply_eq_self, mem_Ioc, not_and, not_le, div_eq_zero_iff, this, or_false]
    intro hy2; replace hy2 := hy2 <| mem_Ioi.mp hy
    apply DeltaSpikeSupport εpos ?_ suppν
    · simp only [mem_Icc, not_and, not_le]; intro
      linarith [(by apply (div_lt_iff₀ (by linarith)).mpr; nlinarith : x / y < 2 ^ (-ε))]
    · rw [le_div_iff₀ (by linarith), zero_mul]; exact xpos.le

lemma Smooth1Properties_above_aux {x ε : ℝ} (hx : 1 + (2 * Real.log 2) * ε ≤ x)
    (hε : ε ∈ Ioo 0 1) :
    2 ^ ε < x := by
  calc
    x ≥ 1 + (2 * Real.log 2) * ε := hx
    _ > 2 ^ ε := ?_
  refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
  calc
    2 * Real.log 2 > 2 * (1 - 2 ^ (-ε)) / ε := ?_
    _ > 2 ^ ε * (1 - 2 ^ (-ε)) / ε := ?_
    _ = (2 ^ ε - 1) / ε := ?_
  · field_simp
    exact Smooth1Properties_estimate hε.1
  · have : (2 : ℝ) ^ ε < 2 := by
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hε.2
      rwa [Real.rpow_one] at h
    have pos: 0 < (1 - 2 ^ (-ε)) / ε := by
      refine div_pos ?_ hε.1
      rw [sub_pos]
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (neg_lt_zero.mpr hε.1)
      rwa [Real.rpow_zero] at h
    have := (mul_lt_mul_iff_left₀ pos).mpr this
    ring_nf at this ⊢
    exact this
  · have : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = (2 : ℝ) ^ (ε - ε) := by
      rw [← rpow_add (by norm_num), add_neg_cancel, sub_self]
    conv => lhs; lhs; ring_nf; rhs; simp [this]

lemma Smooth1Properties_above_aux2 {x y ε : ℝ} (hε : ε ∈ Ioo 0 1) (hy : y ∈ Ioc 0 1)
  (hx2 : 2 ^ ε < x) :
    2 < (x / y) ^ (1 / ε) := by
  obtain ⟨εpos, ε1⟩ := hε
  obtain ⟨ypos, y1⟩ := hy
  calc
    _ > (2 ^ ε / y) ^ (1 / ε) := ?_
    _ = 2 / y ^ (1 / ε) := ?_
    _ ≥ 2 / y := ?_
    _ ≥ 2 := ?_
  · rw [gt_iff_lt, div_rpow, div_rpow, lt_div_iff₀, mul_comm_div, div_self, mul_one]
    <;> try positivity
    · exact rpow_lt_rpow (by positivity) hx2 (by positivity)
    · exact LT.lt.le <| lt_trans (by positivity) hx2
  · rw [div_rpow, ← rpow_mul, mul_div_cancel₀ 1 <| ne_of_gt εpos, rpow_one] <;> positivity
  · have : y ^ (1 / ε) ≤ y := by
      nth_rewrite 2 [← rpow_one y]
      exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
    have pos : 0 < y ^ (1 / ε) := rpow_pos_of_pos ypos _
    rw [ge_iff_le, div_le_iff₀, div_mul_eq_mul_div, le_div_iff₀', mul_comm] <;> try linarith
  · rw [ge_iff_le, le_div_iff₀ <| ypos]; exact (mul_le_iff_le_one_right zero_lt_two).mpr y1

lemma Smooth1Properties_above {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ (c : ℝ), 0 < c ∧ c = 2 * Real.log 2 ∧
      ∀ (ε x) (_ : ε ∈ Ioo 0 1), 1 + c * ε ≤ x → Smooth1 ν ε x = 0 := by
  set c := 2 * Real.log 2; use c
  constructor
  · simp only [c, zero_lt_two, mul_pos_iff_of_pos_left]; exact log_pos (by norm_num)
  constructor
  · rfl
  intro ε x hε hx
  have hx2 := Smooth1Properties_above_aux hx hε
  unfold Smooth1 MellinConvolution
  simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have ypos := mem_Ioi.mp hy
  by_cases y1 : y ≤ 1
  swap
  · simp [ypos, y1]
  simp only [mem_Ioi.mp hy, y1, and_self, ↓reduceIte, div_eq_zero_iff]; left
  apply DeltaSpikeSupport hε.1 ?_ suppν
  on_goal 1 =>
    simp only [mem_Icc, not_and, not_le]
  on_goal 2 =>
    suffices h : 2 ^ ε < x / y by
      linarith [(by apply rpow_pos_of_pos (by norm_num) : 0 < (2 : ℝ) ^ ε)]
  all_goals
  try intro
  have : x / y = ((x / y) ^ (1 / ε)) ^ ε := by
    rw [← rpow_mul]
    simp only [one_div, inv_mul_cancel₀ (ne_of_gt hε.1), rpow_one]
    apply div_nonneg_iff.mpr; left;
    exact ⟨(le_trans (rpow_pos_of_pos (by norm_num) ε).le) hx2.le, ypos.le⟩
  rw [this]
  refine rpow_lt_rpow (by norm_num) ?_ hε.1
  exact Smooth1Properties_above_aux2 hε ⟨ypos, y1⟩ hx2

lemma DeltaSpikeNonNeg_of_NonNeg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
     {x ε : ℝ} (xpos : 0 < x) (εpos : 0 < ε) :
    0 ≤ DeltaSpike ν ε x := by
  dsimp [DeltaSpike]
  have : 0 < x ^ (1 / ε) := by positivity
  have : 0 ≤ ν (x ^ (1 / ε)) := νnonneg _ this
  positivity

lemma MellinConvNonNeg_of_NonNeg {f g : ℝ → ℝ} (f_nonneg : ∀ x > 0, 0 ≤ f x)
    (g_nonneg : ∀ x > 0, 0 ≤ g x) {x : ℝ} (xpos : 0 < x) :
    0 ≤ MellinConvolution f g x := by
  dsimp [MellinConvolution]
  apply MeasureTheory.setIntegral_nonneg
  · exact measurableSet_Ioi
  · intro y ypos; simp only [mem_Ioi] at ypos
    have : 0 ≤ f y := f_nonneg _ ypos
    have : 0 < x / y := by positivity
    have : 0 ≤ g (x / y) := g_nonneg _ this
    positivity

lemma Smooth1Nonneg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x) {ε x : ℝ}
    (xpos : 0 < x) (εpos : 0 < ε) : 0 ≤ Smooth1 ν ε x := by
  dsimp [Smooth1]
  apply MellinConvNonNeg_of_NonNeg ?_ ?_ xpos
  · intro y hy; by_cases h : y ≤ 1 <;> simp [h, hy]
  · intro y ypos; exact DeltaSpikeNonNeg_of_NonNeg νnonneg ypos εpos

lemma Smooth1LeOne_aux {x ε : ℝ} {ν : ℝ → ℝ} (xpos : 0 < x) (εpos : 0 < ε)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∫ (y : ℝ) in Ioi 0, ν ((x / y) ^ (1 / ε)) / ε / y = 1 := by
    calc
      _ = ∫ (y : ℝ) in Ioi 0, (ν (y ^ (1 / ε)) / ε) / y := ?_
      _ = ∫ (y : ℝ) in Ioi 0, ν y / y := ?_
      _ = 1 := mass_one
    · have := integral_comp_div_I0i_haar (fun y ↦ ν ((x / y) ^ (1 / ε)) / ε) xpos
      convert! this.symm using 1
      congr; funext y; congr; field_simp [mul_comm]
    · have := integral_comp_rpow_I0i_haar_real (fun y ↦ ν y) (one_div_ne_zero εpos.ne')
      rw [← this, abs_of_pos <| one_div_pos.mpr εpos]
      field_simp

lemma Smooth1LeOne {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) {x : ℝ} (xpos : 0 < x) :
    Smooth1 ν ε x ≤ 1 := by
  unfold Smooth1 MellinConvolution DeltaSpike
  have := Smooth1LeOne_aux xpos εpos mass_one
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        (fun y ↦ if y ∈ Ioc 0 1 then 1 else 0) y * (ν ((x / y) ^ (1 / ε)) / ε / y) := ?_
    _ ≤ ∫ (y : ℝ) in Ioi 0, (ν ((x / y) ^ (1 / ε)) / ε) / y := ?_
    _ = 1 := this
  · rw [setIntegral_congr_fun (by simp)]
    simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq, mem_Ioc]
    intro y hy; aesop
  · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
    · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
        (ae_of_all _ <| by aesop)
      have : (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) =
          indicator (Ioc 0 1) (1 : ℝ → ℝ) := by
        aesop
      simp only [mem_Ioc, this, measurableSet_Ioc, aestronglyMeasurable_indicator_iff]
      exact aestronglyMeasurable_one
    · simp only [ite_mul, one_mul, zero_mul]
      intro y hy
      by_cases h : y ≤ 1
      · aesop
      field_simp
      simp only [mem_Ioc, h, and_false, ↓reduceIte, one_div, mul_zero]
      simp only [mem_Ioi] at hy
      apply div_nonneg
      · apply νnonneg; exact rpow_pos_of_pos (div_pos xpos <| mem_Ioi.mp hy) _
      · positivity

lemma MellinOfSmooth1a {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {s : ℂ} (hs : 0 < s.re) :
    𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s =
      s⁻¹ * 𝓜 (fun x ↦ (ν x : ℂ)) (ε * s) := by
  let f' : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x
  let f : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x / x
  let g : ℝ → ℂ := fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0
  let F : ℝ × ℝ → ℂ := Function.uncurry fun x y ↦ f y * g (x / y) * (x : ℂ) ^ (s - 1)
  let S := {⟨x, y⟩ : ℝ × ℝ | 0 < x  ∧ x ≤ y ∧ 2 ^ (-ε) ≤ y ∧ y ≤ 2 ^ ε}
  let F' : ℝ × ℝ → ℂ := piecewise S (fun ⟨x, y⟩ ↦ f y * (x : ℂ) ^ (s - 1))
     (fun _ ↦ 0)
  let Tx := Ioc 0 ((2 : ℝ) ^ ε)
  let Ty := Icc ((2 : ℝ) ^ (-ε)) ((2 : ℝ) ^ ε)

  have Seq : S = (Tx ×ˢ Ty) ∩ {(x, y) : ℝ × ℝ | x ≤ y} := by
    ext ⟨x, y⟩; constructor
    · exact fun h ↦ ⟨⟨⟨h.1, le_trans h.2.1 h.2.2.2⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, h.2.1⟩
    · exact fun h ↦  ⟨h.1.1.1, ⟨h.2, h.1.2.1, h.1.2.2⟩⟩
  have SsubI : S ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun z hz ↦ ⟨hz.1, lt_of_lt_of_le (by apply rpow_pos_of_pos; norm_num) hz.2.2.1⟩
  have SsubT: S ⊆ Tx ×ˢ Ty := by simp_rw [Seq, inter_subset_left]
  have Smeas : MeasurableSet S := by
    rw [Seq]; apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
    simp [measurableSet_prod, Tx, Ty]

  have int_F: IntegrableOn F (Ioi 0 ×ˢ Ioi 0) := by
    apply IntegrableOn.congr_fun (f := F') ?_ ?_ (by simp [measurableSet_prod]); swap
    · simp only [F, F', f, g, mul_ite, mul_one, mul_zero]
      intro ⟨x, y⟩ hz
      by_cases hS : ⟨x, y⟩ ∈ S <;> simp only [hS, piecewise]
      <;> simp only [mem_prod, mem_Ioi, mem_setOf_eq, not_and, not_le, S] at hz hS
      · simp [div_pos hz.1 hz.2, (div_le_one hz.2).mpr hS.2.1]
      · by_cases hxy : x / y ≤ 1
        swap
        · simp [hxy]
        have hy : y ∉ Icc (2 ^ (-ε)) (2 ^ ε) := by
          simp only [mem_Icc, not_and, not_le]; exact hS hz.1 <| (div_le_one hz.2).mp hxy
        simp [DeltaSpikeSupport εpos hz.2.le suppν hy]
    · apply Integrable.piecewise Smeas ?_ integrableOn_zero
      simp only [IntegrableOn, Measure.restrict_restrict_of_subset SsubI]
      apply MeasureTheory.Integrable.mono_measure ?_
      · apply MeasureTheory.Measure.restrict_mono' SsubT.eventuallyLE le_rfl
      have : volume.restrict (Tx ×ˢ Ty) = (volume.restrict Tx).prod (volume.restrict Ty) := by
        rw [Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod]
      conv => rw [this]; lhs; intro; rw [mul_comm]
      apply MeasureTheory.Integrable.mul_prod (f := fun x ↦ (x : ℂ) ^ (s - 1))
        (μ := Measure.restrict volume Tx)
      · simp only [Tx]
        rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
          intervalIntegral.integrableOn_Ioo_cpow_iff]
        · simp [hs]
        · apply rpow_pos_of_pos (by norm_num)
      · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
        · exact (DeltaSpikeOfRealContinuous εpos diffν).continuousOn
        · exact continuous_ofReal.continuousOn
        · intro x hx; simp only [mem_Icc] at hx; simp only [ofReal_ne_zero]
          linarith [(by apply rpow_pos_of_pos (by norm_num) : (0 : ℝ) < 2 ^ (-ε))]

  have : 𝓜 (MellinConvolution g f') s = 𝓜 g s * 𝓜 f' s := by
    rw [mul_comm, ← MellinConvolutionTransform f' g s
      (by convert int_F using 1; simp only [f', F, f]; field_simp)]
    dsimp [mellin]; rw [setIntegral_congr_fun (by simp)]
    intro x hx; simp_rw [MellinConvolutionSymmetric _ _ <| mem_Ioi.mp hx]

  convert! this using 1
  · congr; funext x; convert! integral_ofReal.symm
    simp only [MellinConvolution, RCLike.ofReal_div, ite_mul, one_mul, zero_mul, @apply_ite ℝ ℂ,
      algebraMap.coe_zero, g]; rfl
  · rw [MellinOf1 s hs, MellinOfDeltaSpike ν εpos s]
    simp

lemma MellinOfSmooth1b {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ (C : ℝ) (_ : 0 < C), ∀ (σ₁ : ℝ) (_ : 0 < σ₁)
    (s) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1),
    ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ := by
  obtain ⟨C, Cpos, hC⟩ := MellinOfPsi diffν suppν
  refine ⟨C, Cpos, ?_⟩
  intro σ₁ σ₁pos s hs1 hs2 ε εpos ε_lt_one
  rw [MellinOfSmooth1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
  have hh1 : ε * σ₁ ≤ (ε * s).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hh2 : (ε * s).re ≤ 2 := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  calc
    ‖s⁻¹ * 𝓜 (fun x ↦ (ν x : ℂ)) (ε * s)‖ =
        ‖s⁻¹‖ * ‖𝓜 (fun x ↦ (ν x : ℂ)) (ε * s)‖ := by simp
    _                        ≤ ‖s⁻¹‖ * (C * (ε * ‖s‖)⁻¹) := by
      gcongr
      convert! hC (ε * σ₁) (by positivity) (ε * s) hh1 hh2
      simp [abs_eq_self.mpr εpos.le]
    _                        = C * (ε * ‖s‖ ^ 2)⁻¹ := by
      simp only [norm_inv, mul_inv_rev]
      ring

lemma MellinOfSmooth1c {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    (fun ε ↦ 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1) =O[𝓝[>]0] id := by
  have h := MellinOfDeltaSpikeAt1_asymp diffν suppν mass_one
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc, Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1)] with ε hε hε'
  rw [MellinOfSmooth1a diffν suppν hε'.1 (s := 1) (by norm_num)]
  simp only [inv_one, mul_one, one_mul, id_eq, Real.norm_eq_abs]
  exact hε

lemma Smooth1ContinuousAt {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : SmoothingF.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {y : ℝ} (ypos : 0 < y) :
    ContinuousAt (fun x ↦ Smooth1 SmoothingF ε x) y := by
  apply ContinuousAt.congr
    (f := (fun x ↦ MellinConvolution (DeltaSpike SmoothingF ε)
      (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) x)) _
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply MellinConvolutionSymmetric _ _ hx
  apply continuousAt_of_dominated (bound := (fun x ↦ 2 ^ ε * DeltaSpike SmoothingF ε x))
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · apply Measurable.mul
      · exact Continuous.measurable <| DeltaSpikeContinuous εpos diffSmoothingF
      · apply Measurable.ite _ (by fun_prop) (by fun_prop)
        apply MeasurableSet.congr (s := Ici x) (by measurability)
        ext a
        constructor
        · intro ha
          have apos : 0 < a := lt_of_lt_of_le hx ha
          constructor
          · exact div_pos hx apos
          · exact (div_le_one apos).mpr ha
        · intro ha
          have : 0 < a := (div_pos_iff_of_pos_left hx).mp ha.1
          exact (div_le_one this).mp ha.2
    · fun_prop
  · filter_upwards [lt_mem_nhds ypos] with x hx
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [mul_ite, mul_one, mul_zero, RCLike.ofReal_real_eq_id, id_eq, norm_div, norm_eq_abs]
    by_cases! h : DeltaSpike SmoothingF ε t = 0
    · simp [h]
    have := DeltaSpikeSupport' εpos ht.le suppSmoothingF h
    have dsnonneg : 0 ≤ DeltaSpike SmoothingF ε t := by
      apply DeltaSpikeNonNeg_of_NonNeg <;> assumption
    calc
      _ ≤ |DeltaSpike SmoothingF ε t| / |t| := by
        gcongr
        · split_ifs with h
          · apply le_refl
          · exact dsnonneg
      _ ≤ _ := by
        rw [_root_.abs_of_nonneg dsnonneg, mul_comm, div_eq_mul_one_div, _root_.abs_of_pos ht]
        gcongr
        apply (one_div_le ht (by bound)).mpr
        · convert this.1 using 1
          rw [div_eq_iff (by positivity), ← rpow_add (by norm_num), neg_add_cancel, rpow_zero]
  · apply Integrable.const_mul
    apply (integrable_indicator_iff (by measurability)).mp
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (2 ^ (-ε)) (2 ^ ε)) _).mp
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.congr  (f := DeltaSpike SmoothingF ε)
      · apply Continuous.continuousOn
        apply DeltaSpikeContinuous<;> assumption
      · intro x hx
        have : x ∈ Ioi 0 := by
          apply mem_Ioi.mpr
          apply lt_of_lt_of_le (by bound) hx.1
        rw [indicator, if_pos this]
    · unfold indicator
      simp_rw [mem_Ioi]
      apply Function.support_subset_iff.mpr
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp, mem_Icc, and_imp]
      intro x hx
      apply DeltaSpikeSupport' εpos hx.le suppSmoothingF
  · have : ∀ᵐ (a : ℝ) ∂volume.restrict (Ioi 0), a ≠ y := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem (by measurability), this] with x hx hx2
    simp only [mem_Ioi] at hx
    apply ContinuousAt.div_const
    apply ContinuousAt.mul (by fun_prop)
    have : (fun x_1 ↦ if 0 < x_1 / x ∧ x_1 / x ≤ 1 then 1 else 0) =
        (Ioc 0 x).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      unfold indicator
      simp [div_pos_iff_of_pos_right, div_le_one₀, hx]
    rw [this]
    apply ContinuousOn.continuousAt_indicator (by fun_prop)
    simp [frontier_Ioc hx, ypos.ne', hx2.symm]

lemma Smooth1MellinConvergent {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) : MellinConvergent (fun x ↦ (Smooth1 Ψ ε x : ℂ)) s := by
  apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

lemma Smooth1MellinDifferentiable {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (𝓜 (fun x ↦ (Smooth1 Ψ ε x : ℂ))) s := by
  apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Sobolev.lean` -/

section

open _root_.Real _root_.Complex _root_.MeasureTheory _root_.Filter _root_.Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

@[ext] structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih =>
      have hderiv : ⇑(SchwartzMap.derivCLM ℝ ℂ f) = _root_.deriv (f : ℝ → ℂ) := by
        funext x
        exact SchwartzMap.derivCLM_apply (𝕜 := ℝ) (F := ℂ) f x
      simpa [iteratedDeriv_succ', hderiv] using
        ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

end W21

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Fourier.lean` -/

section

open FourierTransform _root_.Real _root_.Complex _root_.MeasureTheory _root_.Filter _root_.Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp z.norm_coe

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by
      simp only [Circle.norm_coe, one_add_one_eq_two]
      exact le_rfl)⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_e {u x : ℝ} : HasDerivAt (e u) (-2 * π * u * I * e u x) x := by
  have l2 : HasDerivAt (fun v => -v * u) (-u) x := by
    simpa only [neg_mul_comm] using hasDerivAt_mul_const (-u)
  simpa [Function.comp_def, e, mul_assoc, mul_left_comm, mul_comm] using
    (hasDerivAt_fourierChar (-x * u)).scomp x l2

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  simp [fourier_real_eq, ← integral_const_mul, Real.fourierChar, Circle.exp,
    ← smul_mul_assoc, mul_smul_comm]

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` -/

section

open _root_.Filter _root_.Real

open _root_.Real in
/-- log^b x / x^a goes to zero at infinity if a is positive. -/
private theorem _root_.Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/Rectangle.lean` -/

section
open _root_.Complex _root_.Set _root_.Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

end Rectangle

/-- A `RectangleBorder` has corners `z` and `w`. -/

def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

open _root_.ContinuousLinearEquiv in
@[simp]
private theorem _root_.ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc

open _root_.Set in
private theorem _root_.Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

open _root_.Set in
private theorem _root_.Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

open _root_.Set in
private theorem _root_.Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

open _root_.Set in
private theorem _root_.Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangle_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangle_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/Tactic/AdditiveCombination.lean` -/

/-!
# additive_combination Tactic

In this file, the `additive_combination` tactic is created.  This tactic, which
works over `AddGroup`s, attempts to simplify the target by creating a additive combination
of a list of equalities and subtracting it from the target.  This file also includes a
definition for `additive_combination_config`.  A `additive_combination_config`
object can be passed into the tactic, allowing the user to specify a
normalization tactic.

## Implementation Notes

This tactic works by creating a weighted sum of the given equations with the
given coefficients.  Then, it subtracts the right side of the weighted sum
from the left side so that the right side equals 0, and it does the same with
the target.  Afterwards, it sets the goal to be the equality between the
lefthand side of the new goal and the lefthand side of the new weighted sum.
Lastly, calls a normalization tactic on this target.

## References

* <https://leanprover.zulipchat.com/#narrow/stream/239415-metaprogramming-.2F.20tactics/topic/Linear.20algebra.20tactic/near/213928196>

-/

section
open Mathlib.Tactic.LinearCombinationPrime
open Lean
open Elab Meta Term

variable {α β : Type*}

open _root_.Mathlib in
private theorem _root_.Mathlib.Tactic.LinearCombinationPrime.pf_smul_c [SMul α β] {a b : α} (p : a = b) (c : β) : a • c = b • c := p ▸ rfl
open _root_.Mathlib in
private theorem _root_.Mathlib.Tactic.LinearCombinationPrime.c_smul_pf [SMul α β] {b c : β} (p : b = c) (a : α) : a • b = a • c := p ▸ rfl
open _root_.Mathlib in
private theorem _root_.Mathlib.Tactic.LinearCombinationPrime.smul_pf [SMul α β] {a₁ b₁ : α} (p₁ : (a₁ : α) = b₁) {a₂ b₂ : β} (p₂ : a₂ = b₂) :
    a₁ • a₂ = b₁ • b₂ := p₁ ▸ p₂ ▸ rfl

/--
Performs macro expansion of a additive combination expression,
using `+`/`-`/`*`/`/` on equations and values.
* `.proof p` means that `p` is a syntax corresponding to a proof of an equation.
  For example, if `h : a = b` then `expandAdditiveCombo (2 • h)` returns `.proof (c_add_pf 2 h)`
  which is a proof of `2 • a = 2 • b`.
* `.const c` means that the input expression is not an equation but a value.
-/
private partial def _root_.Mathlib.Tactic.LinearCombinationPrime.expandAdditiveCombo (ty : Expr) (stx : Syntax.Term) : TermElabM Expanded := withRef stx do
  match stx with
  | `(($e)) => expandLinearCombo ty e
  | `($e₁ + $e₂) => do
    match ← expandAdditiveCombo ty e₁, ← expandAdditiveCombo ty e₂ with
    | .const c₁, .const c₂ => .const <$> ``($c₁ + $c₂)
    | .proof p₁, .const c₂ => .proof <$> ``(pf_add_c $p₁ $c₂)
    | .const c₁, .proof p₂ => .proof <$> ``(c_add_pf $p₂ $c₁)
    | .proof p₁, .proof p₂ => .proof <$> ``(add_pf $p₁ $p₂)
  | `($e₁ - $e₂) => do
    match ← expandAdditiveCombo ty e₁, ← expandAdditiveCombo ty e₂ with
    | .const c₁, .const c₂ => .const <$> ``($c₁ - $c₂)
    | .proof p₁, .const c₂ => .proof <$> ``(pf_sub_c $p₁ $c₂)
    | .const c₁, .proof p₂ => .proof <$> ``(c_sub_pf $p₂ $c₁)
    | .proof p₁, .proof p₂ => .proof <$> ``(sub_pf $p₁ $p₂)
  | `(-$e) => do
    match ← expandAdditiveCombo ty e with
    | .const c => .const <$> `(-$c)
    | .proof p => .proof <$> ``(neg_pf $p)
  | `(← $e:term) => do
    match ← expandAdditiveCombo ty e with
    | .const c => return .const c
    | .proof p => .proof <$> ``(Eq.symm $p)
  | `($e₁ • $e₂) => do
    match ← expandAdditiveCombo ty e₁, ← expandAdditiveCombo ty e₂ with
    | .const c₁, .const c₂ => .const <$> ``($c₁ • $c₂)
    | .proof p₁, .const c₂ => .proof <$> ``(pf_smul_c $p₁ $c₂)
    | .const c₁, .proof p₂ => .proof <$> ``(c_smul_pf $p₂ $c₁)
    | .proof p₁, .proof p₂ => .proof <$> ``(smul_pf $p₁ $p₂)
  | e =>
    -- We have the expected type from the goal, so we can fully synthesize this leaf node.
    withSynthesize do
      -- It is OK to use `ty` as the expected type even if `e` is a proof.
      -- The expected type is just a hint.
      let c ← withSynthesizeLight <| Term.elabTerm e ty
      if (← whnfR (← inferType c)).isEq then
        .proof <$> c.toSyntax
      else
        .const <$> c.toSyntax

open _root_.Mathlib in
/-- Implementation of `additive_combination` and `additive_combination2`. -/
private def _root_.Mathlib.Tactic.LinearCombinationPrime.elabAdditiveCombination (tk : Syntax)
    (norm? : Option Syntax.Tactic) (exp? : Option Syntax.NumLit) (input : Option Syntax.Term)
    (twoGoals := false) : Tactic.TacticM Unit := Tactic.withMainContext do
  let some (ty, _) := (← (← Tactic.getMainGoal).getType').eq? |
    throwError "'additive_combination' only proves equalities"
  let p ← match input with
  | none => `(Eq.refl 0)
  | some e =>
    match ← expandAdditiveCombo ty e with
    | .const c => `(Eq.refl $c)
    | .proof p => pure p
  let norm := norm?.getD (Unhygienic.run <| withRef tk `(tactic| ((try simp only [smul_add, smul_sub]); abel)))
  Term.withoutErrToSorry <| Tactic.evalTactic <| ← withFreshMacroScope <|
  if twoGoals then
    `(tactic| (
      refine eq_trans₃ $p ?a ?b
      case' a => $norm:tactic
      case' b => $norm:tactic))
  else
    match exp? with
    | some n =>
      if n.getNat = 1 then `(tactic| (refine eq_of_add $p ?a; case' a => $norm:tactic))
      else `(tactic| (refine eq_of_add_pow $n $p ?a; case' a => $norm:tactic))
    | _ => `(tactic| (refine eq_of_add $p ?a; case' a => $norm:tactic))

/--
`additive_combination` attempts to simplify the target by creating a additive combination
  of a list of equalities and subtracting it from the target.
  The tactic will create a additive
  combination by adding the equalities together from left to right, so the order
  of the input hypotheses does matter.  If the `normalize` field of the
  configuration is set to false, then the tactic will simply set the user up to
  prove their target using the additive combination instead of normalizing the subtraction.

Note: The left and right sides of all the equalities should have the same
  type, and the coefficients should also have this type.  There must be
  instances of `Mul` and `AddGroup` for this type.

* The input `e` in `additive_combination e` is a additive combination of proofs of equalities,
  given as a sum/difference of coefficients multiplied by expressions.
  The coefficients may be arbitrary expressions.
  The expressions can be arbitrary proof terms proving equalities.
  Most commonly they are hypothesis names `h1, h2, ...`.
* `additive_combination (norm := tac) e` runs the "normalization tactic" `tac`
  on the subgoal(s) after constructing the additive combination.
  * The default normalization tactic is `abel`, which closes the goal or fails.
  * To avoid normalization entirely, use `skip` as the normalization tactic.
* `additive_combination (exp := n) e` will take the goal to the `n`th power before subtracting the
  combination `e`. In other words, if the goal is `t1 = t2`, `additive_combination (exp := n) e`
  will change the goal to `(t1 - t2)^n = 0` before proceeding as above.
  This feature is not supported for `additive_combination2`.

Example Usage:
```
example (x y : ℤ) (h1 : x*y + 2*x = 1) (h2 : x = y) : x*y = -2*y + 1 := by
  additive_combination 1*h1 - 2*h2

example (x y : ℤ) (h1 : x*y + 2*x = 1) (h2 : x = y) : x*y = -2*y + 1 := by
  additive_combination h1 - 2*h2

example (x y : ℤ) (h1 : x*y + 2*x = 1) (h2 : x = y) : x*y = -2*y + 1 := by
  additive_combination (norm := ring_nf) -2*h2
  /- Goal: x * y + x * 2 - 1 = 0 -/

example (x y z : ℝ) (ha : x + 2*y - z = 4) (hb : 2*x + y + z = -2)
    (hc : x + 2*y + z = 2) :
    -3*x - 3*y - 4*z = 2 := by
  additive_combination ha - hb - 2*hc

example (x y : ℚ) (h1 : x + y = 3) (h2 : 3*x = 7) :
    x*x*y + y*x*y + 6*x = 3*x*y + 14 := by
  additive_combination x*y*h1 + 2*h2

example (x y : ℤ) (h1 : x = -3) (h2 : y = 10) : 2*x = -6 := by
  additive_combination (norm := skip) 2*h1
  simp

axiom qc : ℚ
axiom hqc : qc = 2*qc

example (a b : ℚ) (h : ∀ p q : ℚ, p = q) : 3*a + qc = 3*b + 2*qc := by
  additive_combination 3 * h a b + hqc
```
-/
scoped syntax (name := AdditiveCombination) "additive_combination"
  (normStx)? (expStx)? (ppSpace colGt term)? : tactic
elab_rules : tactic
  | `(tactic| additive_combination%$tk $[(norm := $tac)]? $[(exp := $n)]? $(e)?) =>
    elabAdditiveCombination tk tac n e

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/ResidueCalcOnRectangles.lean` -/

/-! ## Residue calculus: residues, simple poles, and the rectangle residue theorem

The simple-pole `residue`, `sumResiduesIn`, the `HasSimplePolesOn` scaffold, and the rectangle
residue theorem `RectangleIntegral'_eq_sumResiduesIn`. Extracted from `CH2.lean` as general,
reusable contour-integration lemmas (see issue #1537). -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/EulerMaclaurin.lean` -/

/-! We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/ZetaBounds.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/ZetaConj.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/PrimeNumberTheoremAnd/SmoothExistence.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/MediumPNT.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PNT/IEANTN/Mertens.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Analytic.lean` -/

/-!
# Quantitative prime-number input for Erdős Problem 49

Tao's proof only needs an error which beats every fixed power of
`exp (log (log x) ^ 3)`.  The medium-strength prime number theorem is more
than sufficient: it gives an error `x * exp (-c * log(x)^(1/10))` for
Chebyshev's second function.  This file puts that theorem into a pointwise,
nonnegative form convenient for the interval-counting argument.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PrimaryStructure.lean` -/

/-!
# Canonical primary representations

For the primary part every integer is `d * p` with `d ≤ D` and `p > D`.
This representation is unique.  We use that uniqueness to attach functions
`primaryD` and `primaryP` to the finite primary set and then prove the
ratio-labelled interval hulls are pairwise disjoint.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/SecondaryPacking.lean` -/

/-!
# Finite secondary packing

This file isolates the counting argument for Tao's secondary set.  On one
fixed denominator and one dyadic prime band, elements have a chosen
factorisation `n = d * p * s`.  We partition both `n` and `p` into additive
buckets.  The arithmetic ordering argument used later supplies overlap at
most two for the occupied integer hulls; everything here is finite elementary
bookkeeping.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/SecondaryArithmetic.lean` -/

/-!
# Arithmetic estimates for the secondary set

The chosen secondary cofactor has at most two prime divisors, all much larger
than the distinguished prime.  This file proves the resulting uniform bound
for its totient ratio and records the exact multiplicative formula for
`d * p * s`.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/SecondaryGlobal.lean` -/

/-!
# Dyadic summation for the secondary set

This file chooses the two additive bucket widths used by the local secondary
packing theorem and sums the resulting estimate over the chosen denominator
and the dyadic prime and integer bands.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Rankin.lean` -/

/-!
# A finite Rankin majorant for smooth numbers

This file proves the exact Euler-product inequality underlying the two
smooth-number estimates in Tao's proof.  Bounds for the product itself are
kept separate from the unique-factorization argument.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/RankinBounds.lean` -/

/-!
# Explicit consequences of the Rankin majorant

The exponent in `rankinAlpha` stays at least `1 / 2`.  This makes every
local Euler factor uniformly tame.  Mertens' second theorem then bounds the
whole finite product by a fixed power of `log y`.  These deliberately coarse
constants are more than sufficient for the scale separation in Problem 49.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Anatomy.lean` -/

/-!
# Prime-factor anatomy for Erdős Problem 49

This file gives the finite decomposition behind Tao's argument.  We split the
prime-factor list (with multiplicity) at `L`.  Away from six explicitly
defined exceptional conditions, the large factors either give a primary
representation or a secondary representation.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/ExceptionalBasic.lean` -/

/-!
# Elementary exceptional-set estimates

This file treats the first four exceptional pieces: small integers, smooth
integers, repeated large factors, and an overlarge smooth part.  The last two
prime-cluster pieces are handled separately.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PrimeSums.lean` -/

/-!
# Prime-counting and reciprocal-prime estimates

The cluster estimates need two standard consequences of the prime number
theorem and Mertens' theorem.  They are recorded here in a form over natural
endpoints.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/SmoothReciprocal.lean` -/

/-!
# Reciprocal sums of smooth numbers

The pair-cluster estimate needs the sharp (up to an absolute constant)
bound `∑ 1 / d ≪ (log y)^2` over a finite collection of `y`-smooth
integers.  We prove it directly from the finite Euler product.  The exponent
two is deliberately slightly wasteful, but is small enough for Tao's final
power of `log log`.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/TripleCluster.lean` -/

/-!
# The three-prime cluster

We cover every three-prime exceptional integer by multiples of a product
`p₃ p₂ p₁`, then use Mertens' theorem twice inside the short multiplicative
prime interval.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PairCluster.lean` -/

/-!
# The two-prime cluster

We count the representations `n = d p₂ p₁` by splitting at
`p₂ = sqrt (N / (dL))`.  Below the split two applications of the prime
counting upper bound suffice.  Above it, the possible `p₂` lie in a short
multiplicative interval, so Mertens' theorem supplies the second logarithm.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/PrimaryApplication.lean` -/

/-!
# Applying the primary packing estimate

This file discharges the cell-by-cell endpoint bookkeeping in the primary
estimate from one uniform theta estimate on `[W-1,N]`.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Assembly.lean` -/

/-!
# Finite assembly of Tao's argument

The theorem in this file contains no asymptotics.  It combines the anatomy
cover with the primary and secondary packing estimates and leaves only the
six exceptional-set cardinalities to be estimated.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Scales.lean` -/

/-!
# Integer scales for Erdős Problem 49

We use ceilings of the continuous scales from Tao's proof.  The large
constant in `scaleR` is harmless and gives ample room for the deliberately
coarse eighth-power Rankin product bound.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/UniformTheta.lean` -/

/-!
# A uniform theta estimate on the primary range

The primary packing argument needs one error bound valid simultaneously for
all natural endpoints between `scaleW N - 1` and `N`.  This file derives that
bound directly from the medium prime number theorem.  Retaining its
exponential decay is essential because the number of primary cells grows
faster than every fixed power of `log N`.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/ScaleBounds.lean` -/

/-!
# Elementary consequences of the chosen scales

These are the inequalities used repeatedly when the finite estimate is
converted to Tao's asymptotic error term.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/Decay.lean` -/

/-!
# Real-variable decay estimates

Only three elementary domination statements are needed in the final
bookkeeping.  They are kept separate so all later number-theoretic estimates
reduce to algebraic substitutions.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/ClusterScaleBounds.lean` -/

/-!
# Cluster estimates at Tao's scales

This file converts the two prime-cluster counting lemmas into multiples of
`taoErrorScale`.  The elementary logarithmic estimates are stated separately
so that the final assembly contains no hidden asymptotic bookkeeping.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/BasicScaleBounds.lean` -/

/-!
# The four elementary exceptional sets at Tao's scales

We now estimate the small, smooth, repeated-factor, and large-smooth-part
pieces.  The Rankin exponent is expanded explicitly; no asymptotic notation
is used in these statements.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/MainTermBounds.lean` -/

/-!
# Primary and secondary main terms

The finite assembly theorem has three nonexceptional terms.  Here they are
converted to `N / log N` plus a fixed multiple of `taoErrorScale`.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49/FinalEstimate.lean` -/

/-!
# Final additive and relative estimates

This file combines all six exceptional pieces, then converts the resulting
additive estimate to Tao's relative prime-counting form.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos49.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 49.
https://www.erdosproblems.com/forum/thread/49

Informal authors:
- Terence Tao

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos49.md
-/
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Erdős Problem 49

Erdős asked how large a set `A ⊆ {1, ..., N}` can be if Euler's totient is
strictly increasing in the ambient ordering.  Tao proved the stronger sharp
estimate for weakly increasing totients

`|A| ≤ (1 + O((log log N)^5 / log N)) * π(N)`.

This file gives the exact finite definitions, the prime lower-bound example,
the sharp arithmetic fibre inequality used by Tao (imported from
`ErdosProblems.Erdos49.Fibre`), and an unconditional formal proof of Erdős's
`|A| = o(N)` conclusion.  The latter uses the density-one theorem that every
fixed prime eventually divides almost all totient values.

References:

* T. Tao, *Monotone Nondecreasing Sequences of the Euler Totient Function*,
  La Matematica 3 (2024), 793–820.
* https://www.erdosproblems.com/49
-/

open _root_.Filter _root_.Set _root_.Topology

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The finite sets occurring in the strict version of Erdős Problem 49. -/
def StrictAdmissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ TotientStrictOn A

/-- Admissible strict sets form a finite family. -/
def strictFamilies (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter (TotientStrictOn ·)

/-- The largest cardinality of a strict totient-monotone subset of `[1, N]`. -/
def strictMaximum (N : ℕ) : ℕ :=
  (strictFamilies N).sup Finset.card

lemma mem_strictFamilies {N : ℕ} {A : Finset ℕ} :
    A ∈ strictFamilies N ↔ StrictAdmissible N A := by
  simp [strictFamilies, StrictAdmissible]

lemma strictFamilies_nonempty (N : ℕ) : (strictFamilies N).Nonempty := by
  refine ⟨∅, ?_⟩
  rw [mem_strictFamilies]
  exact ⟨Finset.empty_subset _, by intro m hm; simp at hm⟩

private lemma totient_injective_on_of_strict {A : Finset ℕ}
    (hA : TotientStrictOn A) : Set.InjOn Nat.totient (A : Set ℕ) := by
  intro m hm n hn hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hA hm hn hlt).ne hmn
  · exact (hA hn hm hgt).ne hmn.symm

private lemma good_card_le {N q : ℕ} {A : Finset ℕ}
    (hq : 0 < q) (hA : StrictAdmissible N A) :
    (A.filter fun n ↦ q ∣ Nat.totient n).card ≤ N / q + 1 := by
  let G := A.filter fun n ↦ q ∣ Nat.totient n
  let f : ℕ → ℕ := fun n ↦ Nat.totient n / q
  have hf_inj : Set.InjOn f (G : Set ℕ) := by
    intro m hm n hn hmn
    have hmG := Finset.mem_filter.mp hm
    have hnG := Finset.mem_filter.mp hn
    change Nat.totient m / q = Nat.totient n / q at hmn
    apply totient_injective_on_of_strict hA.2 hmG.1 hnG.1
    calc
      Nat.totient m = q * (Nat.totient m / q) := (Nat.mul_div_cancel' hmG.2).symm
      _ = q * (Nat.totient n / q) := by rw [hmn]
      _ = Nat.totient n := Nat.mul_div_cancel' hnG.2
  have hcard_image : G.card = (G.image f).card := by
    symm
    exact Finset.card_image_iff.mpr fun m hm n hn hmn ↦ hf_inj hm hn hmn
  rw [show (A.filter fun n ↦ q ∣ Nat.totient n) = G from rfl, hcard_image]
  have hsubset : G.image f ⊆ Finset.range (N / q + 1) := by
    intro y hy
    obtain ⟨n, hnG, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.div_le_div_right
    exact (Nat.totient_le n).trans
      (Finset.mem_Icc.mp (hA.1 (Finset.mem_filter.mp hnG).1)).2
  exact (Finset.card_le_card hsubset).trans_eq (Finset.card_range _)

private lemma bad_card_le_few {N k M : ℕ} {A : Finset ℕ}
    (hA : StrictAdmissible N A) :
    (A.filter fun n ↦ ¬2 ^ k ∣ Nat.totient n).card ≤
      (Density.fewSelectedPrimes k M ∩ Set.Iio (N + 1)).ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnInterval : n ∈ Finset.Icc 1 N := hA.1 hn'.1
    refine ⟨?_, Nat.lt_succ_of_le (Finset.mem_Icc.mp hnInterval).2⟩
    show (Density.selectedPrimes M n).card ≤ k
    by_contra hcard
    exact hn'.2 (Density.pow_two_dvd_totient_of_many_selected
      (Nat.lt_of_not_ge hcard))
  · exact (Set.finite_Iio (N + 1)).subset Set.inter_subset_right

private lemma card_eq_good_add_bad (A : Finset ℕ) (q : ℕ) :
    A.card =
      (A.filter fun n ↦ q ∣ Nat.totient n).card +
      (A.filter fun n ↦ ¬q ∣ Nat.totient n).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext n
    by_cases h : q ∣ Nat.totient n <;> simp [h]
  · exact Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦
      (Finset.mem_filter.mp hn₂).2 (Finset.mem_filter.mp hn₁).2

/-- Uniform direct form of the `o(N)` resolution: every strict admissible set
has fewer than `ε N` elements once `N` is sufficiently large, with the
threshold independent of the set. -/
theorem erdos_49_uniform_density_zero :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, StrictAdmissible N A →
        (A.card : ℝ) < ε * N := by
  intro ε hε
  have hpowTop : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    (hpowTop.eventually_ge_atTop (8 / ε))
  let k := k₀
  let q : ℕ := 2 ^ k
  have hqNatPos : 0 < q := by simp [q]
  have hqPos : (0 : ℝ) < q := by exact_mod_cast hqNatPos
  have hqEight : 8 / ε ≤ (q : ℝ) := by
    simpa [q, k] using hk₀ k₀ le_rfl
  have hqInv : (q : ℝ)⁻¹ ≤ ε / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8),
      inv_mul_eq_div, div_le_iff₀ hqPos]
    have := (div_le_iff₀ hε).mp hqEight
    nlinarith
  have hdensityZero := Density.fewSelectedDensity_tendsto_zero k
  have hdensitySmall : ∀ᶠ M : ℕ in atTop,
      Density.fewSelectedDensity k M < ε / 8 :=
    hdensityZero.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hdensitySmall
  let M := M₀
  have hdlt : Density.fewSelectedDensity k M < ε / 8 := hM₀ M₀ le_rfl
  have hdensity := Density.fewSelectedPrimes_hasDensity k M
  rw [Set.HasDensity] at hdensity
  have hbad : ∀ᶠ X : ℕ in atTop,
      (Density.fewSelectedPrimes k M).partialDensity Set.univ X < ε / 8 :=
    hdensity.eventually (Iio_mem_nhds hdlt)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hbad
  filter_upwards [Filter.eventually_ge_atTop (max X₀ ⌈16 / ε⌉₊)] with N hN
  intro A hA
  let G := A.filter fun n ↦ q ∣ Nat.totient n
  let B := A.filter fun n ↦ ¬q ∣ Nat.totient n
  let E := (Density.fewSelectedPrimes k M ∩ Set.Iio (N + 1)).ncard
  have hbadRatio : (E : ℝ) / (N + 1 : ℕ) < ε / 8 := by
    have hpartial := hX₀ (N + 1)
      ((le_max_left X₀ _).trans hN |>.trans (Nat.le_succ _))
    simpa [E, Set.partialDensity] using hpartial
  have hNlarge : 16 / ε ≤ (N : ℝ) := by
    have hceil : ((⌈16 / ε⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast ((le_max_right X₀ _).trans hN)
    exact (Nat.le_ceil (16 / ε)).trans hceil
  have hNpos : (0 : ℝ) < N := by
    have : 0 < 16 / ε := div_pos (by norm_num) hε
    linarith
  have hgoodNat : G.card ≤ N / q + 1 := good_card_le hqNatPos hA
  have hbadNat : B.card ≤ E := by
    simpa [B, E, q] using bad_card_le_few (k := k) (M := M) hA
  have hgoodReal : (G.card : ℝ) ≤ ε / 8 * N + 1 := by
    calc
      (G.card : ℝ) ≤ ((N / q + 1 : ℕ) : ℝ) := by exact_mod_cast hgoodNat
      _ = ((N / q : ℕ) : ℝ) + 1 := by norm_num
      _ ≤ (N : ℝ) / q + 1 := by gcongr; exact Nat.cast_div_le
      _ = (q : ℝ)⁻¹ * N + 1 := by
        congr 1
        simp [div_eq_mul_inv, mul_comm]
      _ ≤ ε / 8 * N + 1 := by gcongr
  have hbadReal : (B.card : ℝ) < ε / 4 * N := by
    have hE : (E : ℝ) < ε / 8 * (N + 1 : ℕ) := by
      rw [div_lt_iff₀] at hbadRatio
      · exact hbadRatio
      · positivity
    have hEN : (E : ℝ) < ε / 4 * N := by
      have hNnatPos : 0 < N := by exact_mod_cast hNpos
      have hNnat : 1 ≤ N := hNnatPos
      have hN1 : (N + 1 : ℕ) ≤ 2 * N := by omega
      have hεnonneg : 0 ≤ ε / 8 := (div_pos hε (by norm_num)).le
      calc
        (E : ℝ) < ε / 8 * (N + 1 : ℕ) := hE
        _ ≤ ε / 8 * (2 * N) := by gcongr; exact_mod_cast hN1
        _ = ε / 4 * N := by ring
    exact (by exact_mod_cast hbadNat : (B.card : ℝ) ≤ E).trans_lt hEN
  have hconst : (1 : ℝ) < 5 * ε / 8 * N := by
    have : (16 : ℝ) ≤ ε * N := by
      have := (div_le_iff₀ hε).mp hNlarge
      nlinarith
    nlinarith
  rw [card_eq_good_add_bad A q, Nat.cast_add]
  change (G.card : ℝ) + (B.card : ℝ) < ε * N
  linarith

/-- Maximal-function formulation of the `o(N)` conclusion of Erdős Problem 49. -/
theorem erdos_49 :
    (fun N : ℕ ↦ (strictMaximum N : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h := erdos_49_uniform_density_zero ε hε
  filter_upwards [h] with N hN
  obtain ⟨A, hAfam, hAcard⟩ :=
    Finset.exists_mem_eq_sup (strictFamilies N)
      (strictFamilies_nonempty N) Finset.card
  have hbound := hN A (mem_strictFamilies.mp hAfam)
  rw [strictMaximum, hAcard]
  simpa [Real.norm_eq_abs, abs_of_nonneg] using hbound.le

end

end

#print axioms erdos_49
-- 'Erdos49.erdos_49' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos49
