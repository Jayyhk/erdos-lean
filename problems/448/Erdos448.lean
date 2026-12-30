import Mathlib

set_option linter.flexible false
set_option linter.style.longLine false

namespace Erdos448

/-
# Problem Description

Erdős Problem 448. Let `τ(n)` count the divisors of `n` and `τ⁺(n)` count the number of `k`
such that `n` has a divisor in `[2^k, 2^{k+1})`. Is it true that for all `ε > 0`,
`τ⁺(n) < ε τ(n)` for almost all `n`? `erdos_448` disproves this.

The question appears in [Er79], [ErGr80, p.89] and [Er81h, p.173]; it was refuted by Erdős and
Tenenbaum [ErTe81], who showed the upper density of the exceptional set is bounded below.
Below, `tauPlus n` is `(n.divisors.image (Nat.log 2)).card`, i.e. the number of distinct
dyadic blocks `[2^k, 2^{k+1})` containing a divisor of `n`, and "for almost all `n`" is
`HasDensity … 1`.

The formalisation is by plby (github.com/plby/lean-proofs),
`src/latest/ErdosProblems/Erdos448.lean` together with the modules of
`src/latest/ErdosProblems/Erdos448/`. Those files are concatenated here in dependency order,
with their project-internal imports removed so that `Mathlib` is the only import, each
module's contents kept in a `section` carrying its own `open` lines, the whole wrapped once in
`namespace Erdos448`, the upstream trust-base print line and trailing `alias` removed, and the
final theorem renamed from `not_erdos_448` to `erdos_448`. No mathematical content is changed.

Declarations that `erdos_448` does not depend on have been removed.
-/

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

open Filter

open scoped Topology

section
open Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

theorem partialDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : partialDensity S A b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact mod_cast Set.ncard_le_ncard <| Set.inter_subset_inter_left _ inter_subset_right

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the upper
density of `S` (relative to a set `A`) to be the limsup of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ partialDensity S A b

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => partialDensity S A b) atTop (𝓝 α)

end

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Basic.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Erdős Problem 448.

The mathematical proof and the endpoint-convention comparison with the
Erdős--Tenenbaum theorem are documented in tex/448.tex.
-/

open Filter
/-- The number of dyadic half-open blocks occupied by divisors of n. -/
def tauPlus (n : ℕ) : ℕ :=
  (n.divisors.image (Nat.log 2)).card

/-! ## Comparison with the convention in Erdős--Tenenbaum -/

/-! ## The finite Cauchy--Schwarz reduction -/

/-- The sum of squared occupancies of the fibres of `block` on `D`. -/
def occupiedBinEnergy
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (block : α → β) : ℕ :=
  ∑ b ∈ D.image block, (D.filter fun a => block a = b).card ^ 2

/-- The number of unordered off-diagonal pairs in common occupied bins. -/
def sameBinUnorderedPairCount
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (block : α → β) : ℕ :=
  ∑ b ∈ D.image block,
    (D.filter fun a => block a = b).card.choose 2

private theorem nat_sq_eq_self_add_two_mul_choose_two (m : ℕ) :
    m ^ 2 = m + 2 * m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        m.succ ^ 2 = m ^ 2 + 2 * m + 1 := by
          simp only [Nat.succ_eq_add_one]
          ring
        _ = (m + 2 * m.choose 2) + 2 * m + 1 := by rw [ih]
        _ = m.succ + 2 * m.succ.choose 2 := by
          rw [show (2 : ℕ) = Nat.succ 1 by rfl, Nat.choose_succ_succ,
            Nat.choose_one_right]
          simp only [Nat.succ_eq_add_one]
          ring

theorem occupiedBinEnergy_eq_card_add_two_mul_unorderedPairCount
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (block : α → β) :
    occupiedBinEnergy D block =
      D.card + 2 * sameBinUnorderedPairCount D block := by
  rw [occupiedBinEnergy, sameBinUnorderedPairCount]
  simp_rw [nat_sq_eq_self_add_two_mul_choose_two]
  rw [Finset.sum_add_distrib]
  rw [← Finset.card_eq_sum_card_image block D]
  rw [Finset.mul_sum]

/-- Cauchy--Schwarz for the nonempty fibres of a map on a finite set. -/
theorem card_sq_le_card_image_mul_occupiedBinEnergy
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (block : α → β) :
    D.card ^ 2 ≤ (D.image block).card * occupiedBinEnergy D block := by
  rw [Finset.card_eq_sum_card_image block D]
  exact sq_sum_le_card_mul_sum_sq

theorem finite_bin_ratio_step
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (block : α → β) (hD : D.Nonempty) :
    (D.card : ℝ) / (D.image block).card ≤
      1 + 2 * (sameBinUnorderedPairCount D block : ℝ) / D.card := by
  have hDcard : (0 : ℝ) < D.card := by
    exact_mod_cast (Finset.card_pos.mpr hD)
  have hImage : (0 : ℝ) < (D.image block).card := by
    exact_mod_cast (Finset.card_pos.mpr (hD.image block))
  have hmainNat : D.card ^ 2 ≤ (D.image block).card *
      (D.card + 2 * sameBinUnorderedPairCount D block) := by
    calc
      D.card ^ 2 ≤ (D.image block).card * occupiedBinEnergy D block :=
        card_sq_le_card_image_mul_occupiedBinEnergy D block
      _ = (D.image block).card *
          (D.card + 2 * sameBinUnorderedPairCount D block) := by
        rw [occupiedBinEnergy_eq_card_add_two_mul_unorderedPairCount]
  have hmain : (D.card : ℝ) ^ 2 ≤ (D.image block).card *
      (D.card + 2 * sameBinUnorderedPairCount D block) := by
    exact_mod_cast hmainNat
  rw [show (1 : ℝ) +
      2 * (sameBinUnorderedPairCount D block : ℝ) / D.card =
      (D.card + 2 * sameBinUnorderedPairCount D block) / D.card by
        field_simp]
  apply (div_le_iff₀ hImage).2
  rw [div_mul_eq_mul_div,
    mul_comm (D.card + 2 * sameBinUnorderedPairCount D block : ℝ)]
  exact (le_div_iff₀ hDcard).2
    (by simpa [pow_two, mul_comm] using hmain)

/-- Unordered pairs of selected divisors occupying one formal dyadic block. -/
def selectedDyadicUnorderedPairCount (D : Finset ℕ) : ℕ :=
  sameBinUnorderedPairCount D (Nat.log 2)

theorem selectedDyadicBlocks_le_tauPlus {n : ℕ} {D : Finset ℕ}
    (hD : D ⊆ n.divisors) :
    (D.image (Nat.log 2)).card ≤ tauPlus n := by
  exact Finset.card_le_card (Finset.image_mono _ hD)

/-- The concrete four-fifths selected-mass form of the finite
Erdős--Tenenbaum reduction. -/
theorem four_fifths_tau_div_tauPlus_le_closePairs
    {n : ℕ} {D : Finset ℕ} (hn : n ≠ 0) (hD : D ⊆ n.divisors)
    (hmass : 4 * n.divisors.card ≤ 5 * D.card) :
    (4 / 5 : ℝ) * (n.divisors.card : ℝ) / tauPlus n ≤
      1 + 2 * (selectedDyadicUnorderedPairCount D : ℝ) / D.card := by
  have hDcard : 0 < D.card := by
    have htauCard : 0 < n.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    omega
  have hDne : D.Nonempty := Finset.card_pos.mp hDcard
  have hTauPlus : (0 : ℝ) < tauPlus n := by
    exact_mod_cast Finset.card_pos.mpr
      ((Finset.nonempty_iff_ne_empty.mpr (by
        intro himage
        have : (Nat.log 2) 1 ∈ n.divisors.image (Nat.log 2) :=
          Finset.mem_image.mpr ⟨1, Nat.one_mem_divisors.mpr hn, rfl⟩
        simp [himage] at this)) :
        (n.divisors.image (Nat.log 2)).Nonempty)
  have hmassReal : (4 / 5 : ℝ) * (n.divisors.card : ℝ) ≤ D.card := by
    have hmass' : (4 : ℝ) * n.divisors.card ≤ 5 * D.card := by
      exact_mod_cast hmass
    linarith
  have hratio := finite_bin_ratio_step D (Nat.log 2) hDne
  calc
    (4 / 5 : ℝ) * (n.divisors.card : ℝ) / tauPlus n
        ≤ (D.card : ℝ) / tauPlus n := by
          exact (div_le_div_iff_of_pos_right hTauPlus).2 hmassReal
    _ ≤ (D.card : ℝ) / (D.image (Nat.log 2)).card := by
      have hblocks : (D.image (Nat.log 2)).card ≤ tauPlus n :=
        selectedDyadicBlocks_le_tauPlus hD
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (by exact_mod_cast Finset.card_pos.mpr (hDne.image (Nat.log 2)))
        (by exact_mod_cast hblocks)
    _ ≤ 1 + 2 * (selectedDyadicUnorderedPairCount D : ℝ) / D.card :=
      hratio

/-- A version whose close-pair statistic is normalized by the full divisor
count.  This is the form estimated by the analytic mean-value argument. -/
theorem four_fifths_tau_div_tauPlus_le_normalized_closePairs
    {n : ℕ} {D : Finset ℕ} (hn : n ≠ 0) (hD : D ⊆ n.divisors)
    (hmass : 4 * n.divisors.card ≤ 5 * D.card) :
    (4 / 5 : ℝ) * (n.divisors.card : ℝ) / tauPlus n ≤
      1 + (5 / 2 : ℝ) *
        (selectedDyadicUnorderedPairCount D : ℝ) / n.divisors.card := by
  have hbase := four_fifths_tau_div_tauPlus_le_closePairs hn hD hmass
  have htauNat : 0 < n.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  have htau : (0 : ℝ) < n.divisors.card := by exact_mod_cast htauNat
  have hDcardNat : 0 < D.card := by omega
  have hDcard : (0 : ℝ) < D.card := by exact_mod_cast hDcardNat
  have hmassReal :
      (4 : ℝ) * n.divisors.card ≤ 5 * D.card := by
    exact_mod_cast hmass
  have hpairs : (0 : ℝ) ≤ selectedDyadicUnorderedPairCount D :=
    Nat.cast_nonneg _
  have hpairRatio :
      2 * (selectedDyadicUnorderedPairCount D : ℝ) / D.card ≤
        (5 / 2 : ℝ) *
          (selectedDyadicUnorderedPairCount D : ℝ) / n.divisors.card := by
    rw [div_le_div_iff₀ hDcard htau]
    nlinarith
  exact hbase.trans (by linarith)

/-- The exceptional set occurring in the exact formal statement. -/
def smallRatioSet (ε : ℝ) : Set ℕ :=
  {n : ℕ | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}

/-- A set with a natural density has the same upper density. -/
lemma upperDensity_eq_of_hasDensity {S : Set ℕ} {d : ℝ}
    (hS : HasDensity S d) : (upperDensity S) = d := by
  simpa [upperDensity] using hS.limsup_eq

lemma partialDensity_nonneg (S : Set ℕ) (x : ℕ) :
    0 ≤ partialDensity S Set.univ x := by
  positivity

lemma partialDensity_nat_eq (S : Set ℕ) (x : ℕ) :
    partialDensity S Set.univ x =
      (((S ∩ Set.Iio x).ncard : ℕ) : ℝ) / x := by
  simp [partialDensity]

lemma partialDensity_nat_eq_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (x : ℕ) :
    partialDensity S Set.univ x =
      (((Finset.range x).filter fun n ↦ n ∈ S).card : ℝ) / x := by
  rw [partialDensity_nat_eq]
  have hset : S ∩ Set.Iio x =
      ↑((Finset.range x).filter fun n ↦ n ∈ S) := by
    ext n
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

lemma partialDensity_mono {S T : Set ℕ} (hST : S ⊆ T) (x : ℕ) :
    partialDensity S Set.univ x ≤ partialDensity T Set.univ x := by
  rw [partialDensity_nat_eq, partialDensity_nat_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard
    (Set.inter_subset_inter_left (Set.Iio x) hST)

lemma partialDensity_union_le (S T : Set ℕ) (x : ℕ) :
    partialDensity (S ∪ T) Set.univ x ≤
      partialDensity S Set.univ x + partialDensity T Set.univ x := by
  simp only [partialDensity, Set.inter_univ, Set.univ_inter]
  rw [Set.union_inter_distrib_right, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le (S ∩ Set.Iio x) (T ∩ Set.Iio x)

private lemma partialDensity_isCobounded (S : Set ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun x : ℕ ↦ partialDensity S Set.univ x) :=
  isCoboundedUnder_le_of_le atTop fun x ↦ partialDensity_nonneg S x

private lemma partialDensity_isBoundedAbove (S : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun x : ℕ ↦ partialDensity S Set.univ x) :=
  isBoundedUnder_of_eventually_le <| Eventually.of_forall fun x ↦
    partialDensity_le_one S Set.univ x

private lemma partialDensity_isBoundedBelow (S : Set ℕ) :
    IsBoundedUnder (fun x y : ℝ ↦ x ≥ y) atTop
      (fun x : ℕ ↦ partialDensity S Set.univ x) :=
  isBoundedUnder_of_eventually_ge <| Eventually.of_forall fun x ↦
    partialDensity_nonneg S x

/-- Upper density is monotone under inclusion. -/
lemma upperDensity_mono {S T : Set ℕ} (hST : S ⊆ T) :
    (upperDensity S) ≤ (upperDensity T) := by
  unfold upperDensity
  exact Filter.limsup_le_limsup
    (Eventually.of_forall fun x ↦ partialDensity_mono hST x)
    (partialDensity_isCobounded S) (partialDensity_isBoundedAbove T)

/-- Upper density is finitely subadditive. -/
lemma upperDensity_union_le (S T : Set ℕ) :
    (upperDensity (S ∪ T)) ≤ (upperDensity S) + (upperDensity T) := by
  unfold upperDensity
  calc
    limsup (fun x ↦ partialDensity (S ∪ T) Set.univ x) atTop ≤
        limsup (fun x ↦ partialDensity S Set.univ x +
          partialDensity T Set.univ x) atTop := by
      exact Filter.limsup_le_limsup
        (Eventually.of_forall fun x ↦ partialDensity_union_le S T x)
        (partialDensity_isCobounded (S ∪ T))
        (isBoundedUnder_of_eventually_le <| Eventually.of_forall fun x ↦
          add_le_add (partialDensity_le_one S Set.univ x)
            (partialDensity_le_one T Set.univ x))
    _ ≤ limsup (fun x ↦ partialDensity S Set.univ x) atTop +
        limsup (fun x ↦ partialDensity T Set.univ x) atTop := by
      change limsup ((fun x ↦ partialDensity S Set.univ x) +
          (fun x ↦ partialDensity T Set.univ x)) atTop ≤ _
      exact limsup_add_le
        (partialDensity_isBoundedBelow S)
        (partialDensity_isBoundedAbove S)
        (partialDensity_isCobounded T)
        (partialDensity_isBoundedAbove T)

lemma card_filter_mul_le_sum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {t : ℝ} (x : ℕ) :
    (((Finset.range x).filter fun n ↦ t < f n).card : ℝ) * t ≤
      ∑ n ∈ Finset.range x, f n := by
  classical
  let s := (Finset.range x).filter fun n ↦ t < f n
  have hcard : s.card • t ≤ ∑ n ∈ s, f n :=
    Finset.card_nsmul_le_sum s f t fun n hn ↦
      le_of_lt (Finset.mem_filter.mp hn).2
  have hsub : (∑ n ∈ s, f n) ≤ ∑ n ∈ Finset.range x, f n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ (Finset.mem_filter.mp hn).1) fun n _ _ ↦ hf n
  simpa [s, nsmul_eq_mul] using hcard.trans hsub

lemma partialDensity_superlevel_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {K t : ℝ} (ht : 0 < t) {x : ℕ} (hx : 0 < x)
    (hsum : (∑ n ∈ Finset.range x, f n) ≤ K * x) :
    partialDensity ({n : ℕ | t < f n} : Set ℕ) Set.univ x ≤ K / t := by
  classical
  rw [partialDensity_nat_eq_filter]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hx) ht]
  exact (card_filter_mul_le_sum f hf x).trans hsum

/-- Eventual linear control of a nonnegative first moment gives the upper
density form of Markov's inequality. -/
theorem upperDensity_superlevel_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {K t : ℝ} (ht : 0 < t)
    (hsum : ∀ᶠ x in atTop, (∑ n ∈ Finset.range x, f n) ≤ K * x) :
    (upperDensity ({n : ℕ | t < f n} : Set ℕ)) ≤ K / t := by
  rw [upperDensity]
  refine Filter.limsup_le_of_le (a := K / t) ?_ ?_
  · exact isCoboundedUnder_le_of_le atTop fun x ↦ by positivity
  · filter_upwards [hsum, eventually_gt_atTop 0] with x hxsum hx
    exact partialDensity_superlevel_le f hf ht hx hxsum

/-!
## Final density deduction from the fixed Erdős--Tenenbaum moment package

The analytic part of the argument supplies a good set `G`, a nonnegative
close-pair statistic `f`, and a linear first-moment constant `K`.  The
following lemma performs all remaining choices explicitly.
-/

theorem exists_strict_upperDensity_of_fixed_moment_package
    (G : Set ℕ) (f : ℕ → ℝ) (K : ℝ)
    (hK : 0 ≤ K)
    (hG : (upperDensity (Gᶜ)) ≤ 1 / 4)
    (hmoment : ∀ n ∈ G,
      (4 / 5 : ℝ) * (n.divisors.card : ℝ) / (tauPlus n : ℝ) ≤
        1 + f n)
    (hf : ∀ n, 0 ≤ f n)
    (hsum : ∀ᶠ x in atTop,
      (∑ n ∈ Finset.range x, f n) ≤ K * x) :
    ∃ ε : ℝ, 0 < ε ∧ (upperDensity (smallRatioSet ε)) < 1 := by
  let t : ℝ := 4 * K + 1
  let ε : ℝ := (2 / 5) / (1 + t)
  have ht : 0 < t := by
    dsimp [t]
    linarith
  have hOneT : 0 < 1 + t := by linarith
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  refine ⟨ε, hε, ?_⟩
  have hsubset :
      smallRatioSet ε ⊆ Gᶜ ∪ {n : ℕ | t < f n} := by
    intro n hnsmall
    by_cases hnG : n ∈ G
    · right
      by_contra hnlarge
      have hfle : f n ≤ t := le_of_not_gt hnlarge
      have hn0 : n ≠ 0 := by
        intro hn
        subst n
        norm_num [smallRatioSet, tauPlus] at hnsmall
      have htauNat : 0 < n.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
      have htau : (0 : ℝ) < n.divisors.card := by
        exact_mod_cast htauNat
      have htauPlusNat : 0 < tauPlus n := by
        apply Finset.card_pos.mpr
        exact ⟨Nat.log 2 1,
          Finset.mem_image.mpr ⟨1, Nat.one_mem_divisors.mpr hn0, rfl⟩⟩
      have htauPlus : (0 : ℝ) < tauPlus n := by
        exact_mod_cast htauPlusNat
      have hmoment' :
          (4 / 5 : ℝ) * (n.divisors.card : ℝ) ≤
            (1 + f n) * (tauPlus n : ℝ) :=
        (div_le_iff₀ htauPlus).mp (hmoment n hnG)
      have hupper :
          (1 + f n) * (tauPlus n : ℝ) ≤
            (1 + t) * (tauPlus n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      change (tauPlus n : ℝ) <
        ε * (n.divisors.card : ℝ) at hnsmall
      have hsmall' :
          (1 + t) * (tauPlus n : ℝ) <
            (2 / 5 : ℝ) * (n.divisors.card : ℝ) := by
        calc
          (1 + t) * (tauPlus n : ℝ) <
              (1 + t) * (ε * (n.divisors.card : ℝ)) :=
            mul_lt_mul_of_pos_left hnsmall hOneT
          _ = (2 / 5 : ℝ) * (n.divisors.card : ℝ) := by
            dsimp [ε]
            field_simp
      linarith
    · left
      exact hnG
  have hmarkov :
      (upperDensity ({n : ℕ | t < f n} : Set ℕ)) ≤ K / t :=
    upperDensity_superlevel_le f hf ht hsum
  have hratio : K / t < 1 / 4 := by
    apply (div_lt_iff₀ ht).2
    dsimp [t]
    linarith
  calc
    (upperDensity (smallRatioSet ε)) ≤
        (upperDensity (Gᶜ ∪ {n : ℕ | t < f n})) :=
      upperDensity_mono hsubset
    _ ≤ (upperDensity (Gᶜ)) +
        (upperDensity ({n : ℕ | t < f n} : Set ℕ)) :=
      upperDensity_union_le _ _
    _ ≤ 1 / 4 + K / t := add_le_add hG hmarkov
    _ < 1 := by linarith

/-- The exact yes/no theorem follows as soon as one positive threshold has
exceptional set of upper density strictly below one. -/
theorem erdos_448_of_exists_strict_upperDensity
    (hET : ∃ ε : ℝ, 0 < ε ∧ (upperDensity (smallRatioSet ε)) < 1) :
    ¬ ∀ ε : ℝ, 0 < ε →
        HasDensity {n : ℕ | (tauPlus n : ℝ) <
          ε * (n.divisors.card : ℝ)} 1 := by
  intro hall
  obtain ⟨ε, hε, hlt⟩ := hET
  have heq : (upperDensity (smallRatioSet ε)) = 1 :=
    upperDensity_eq_of_hasDensity (hall ε hε)
  linarith

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Prop2Scale448.lean` -/

namespace Erdos448Scratch.Prop2Scale

/-!
This file isolates the completely finite part of Erdős--Tenenbaum,
Proposition 2, after specializing `sigma = theta = 2`, `y = 1/2`, and
`epsilon = 1/5`.  The analytic normality assertion is exposed as the
pointwise hypothesis `Equation7`; everything after it is finite divisor,
gcd, and dyadic-scale bookkeeping.
-/

/-- The paper's symmetric ordered close-pair relation: the two entries are
distinct and their ratio lies strictly between `1/2` and `2`. -/
def closeDivisorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors.product n.divisors).filter fun p =>
    p.1 ≠ p.2 ∧ p.1 < 2 * p.2 ∧ p.2 < 2 * p.1

lemma mem_closeDivisorPairs_iff {n a b : ℕ} :
    (a, b) ∈ closeDivisorPairs n ↔
      a ∈ n.divisors ∧ b ∈ n.divisors ∧
        a ≠ b ∧ a < 2 * b ∧ b < 2 * a := by
  simp [closeDivisorPairs, and_assoc]

def swapPair (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)

lemma swapPair_mem_close_iff {n : ℕ} {p : ℕ × ℕ} :
    swapPair p ∈ closeDivisorPairs n ↔ p ∈ closeDivisorPairs n := by
  rcases p with ⟨a, b⟩
  simp only [swapPair, mem_closeDivisorPairs_iff]
  aesop

/-- The common factor extracted from a close divisor pair. -/
def pairCommon (p : ℕ × ℕ) : ℕ := Nat.gcd p.1 p.2

/-- The left coprime component after extracting the gcd. -/
def pairReducedLeft (p : ℕ × ℕ) : ℕ := p.1 / pairCommon p

/-- The right coprime component after extracting the gcd. -/
def pairReducedRight (p : ℕ × ℕ) : ℕ := p.2 / pairCommon p

lemma close_pair_left_pos {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) : 0 < p.1 := by
  rcases mem_closeDivisorPairs_iff.mp hp with ⟨ha, _, _, _, _⟩
  exact Nat.pos_of_mem_divisors ha

lemma pairCommon_pos {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) : 0 < pairCommon p := by
  exact Nat.gcd_pos_of_pos_left _ (close_pair_left_pos hp)

lemma pairReducedLeft_pos {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) : 0 < pairReducedLeft p := by
  exact Nat.div_pos
    (Nat.gcd_le_left _ (close_pair_left_pos hp)) (pairCommon_pos hp)

/-- Extracting the gcd reconstructs the left member of the original pair. -/
lemma pairReducedLeft_mul_pairCommon {n : ℕ} {p : ℕ × ℕ}
    (_hp : p ∈ closeDivisorPairs n) :
    pairReducedLeft p * pairCommon p = p.1 := by
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 p.2)

/-- Extracting the gcd reconstructs the right member of the original pair. -/
lemma pairReducedRight_mul_pairCommon {n : ℕ} {p : ℕ × ℕ}
    (_hp : p ∈ closeDivisorPairs n) :
    pairReducedRight p * pairCommon p = p.2 := by
  exact Nat.div_mul_cancel (Nat.gcd_dvd_right p.1 p.2)

/-- Division by the positive common factor preserves the close-pair
orientation. -/
lemma pairReduced_close {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) :
    pairReducedLeft p ≠ pairReducedRight p ∧
      pairReducedLeft p < 2 * pairReducedRight p ∧
      pairReducedRight p < 2 * pairReducedLeft p := by
  have hg := pairCommon_pos hp
  have ha := pairReducedLeft_mul_pairCommon hp
  have hb := pairReducedRight_mul_pairCommon hp
  rcases mem_closeDivisorPairs_iff.mp hp with ⟨_, _, hne, hab, hba⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    apply hne
    rw [← ha, ← hb, heq]
  · apply (Nat.mul_lt_mul_right hg).mp
    rw [Nat.mul_assoc, ha, hb]
    exact hab
  · apply (Nat.mul_lt_mul_right hg).mp
    rw [Nat.mul_assoc, ha, hb]
    exact hba

/-- The reduced product times the gcd is the lcm of the original pair. -/
lemma reducedProduct_mul_common_eq_lcm {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) :
    pairReducedLeft p * pairReducedRight p * pairCommon p =
      Nat.lcm p.1 p.2 := by
  have hg := pairCommon_pos hp
  have ha := pairReducedLeft_mul_pairCommon hp
  have hb := pairReducedRight_mul_pairCommon hp
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    pairCommon p * (pairReducedLeft p * pairReducedRight p * pairCommon p) =
        (pairReducedLeft p * pairCommon p) *
          (pairReducedRight p * pairCommon p) := by ring
    _ = p.1 * p.2 := by rw [ha, hb]
    _ = pairCommon p * Nat.lcm p.1 p.2 := by
      simpa [pairCommon, mul_comm] using (Nat.gcd_mul_lcm p.1 p.2).symm

/-- Consequently the reduced product times the gcd divides `n`. -/
lemma reducedProduct_mul_common_dvd {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) :
    pairReducedLeft p * pairReducedRight p * pairCommon p ∣ n := by
  rw [reducedProduct_mul_common_eq_lcm hp]
  rcases mem_closeDivisorPairs_iff.mp hp with ⟨ha, hb, _, _, _⟩
  exact Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)

/-- The gcd coordinates used after the factorization `a = dt`, `b = d't`. -/
def gcdCoordinates (p : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
  ((pairReducedLeft p, pairReducedRight p), pairCommon p)

lemma gcdCoordinates_reconstruct_left {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) :
    (gcdCoordinates p).1.1 * (gcdCoordinates p).2 = p.1 :=
  pairReducedLeft_mul_pairCommon hp

lemma gcdCoordinates_reconstruct_right {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) :
    (gcdCoordinates p).1.2 * (gcdCoordinates p).2 = p.2 :=
  pairReducedRight_mul_pairCommon hp

/-- Gcd coordinates are injective on close pairs, since multiplying the
reduced components by `t` reconstructs the original pair. -/
lemma gcdCoordinates_injOn (n : ℕ) :
    Set.InjOn gcdCoordinates (closeDivisorPairs n : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  apply Prod.ext
  · rw [← gcdCoordinates_reconstruct_left hp,
      ← gcdCoordinates_reconstruct_left hq, heq]
  · rw [← gcdCoordinates_reconstruct_right hp,
      ← gcdCoordinates_reconstruct_right hq, heq]

lemma pairReducedLeft_mem_divisors {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) : pairReducedLeft p ∈ n.divisors := by
  rcases mem_closeDivisorPairs_iff.mp hp with ⟨ha, _, _, _, _⟩
  apply Nat.mem_divisors.mpr
  refine ⟨?_, (Nat.mem_divisors.mp ha).2⟩
  have hred_dvd_left : pairReducedLeft p ∣ p.1 :=
    ⟨pairCommon p, (pairReducedLeft_mul_pairCommon hp).symm⟩
  exact hred_dvd_left.trans (Nat.dvd_of_mem_divisors ha)

lemma pairReducedRight_mem_divisors {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) : pairReducedRight p ∈ n.divisors := by
  rcases mem_closeDivisorPairs_iff.mp hp with ⟨_, hb, _, _, _⟩
  apply Nat.mem_divisors.mpr
  refine ⟨?_, (Nat.mem_divisors.mp hb).2⟩
  have hred_dvd_right : pairReducedRight p ∣ p.2 :=
    ⟨pairCommon p, (pairReducedRight_mul_pairCommon hp).symm⟩
  exact hred_dvd_right.trans (Nat.dvd_of_mem_divisors hb)

lemma pairCommon_mem_divisors {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ closeDivisorPairs n) : pairCommon p ∈ n.divisors := by
  rcases mem_closeDivisorPairs_iff.mp hp with ⟨ha, _, _, _, _⟩
  apply Nat.mem_divisors.mpr
  refine ⟨?_, (Nat.mem_divisors.mp ha).2⟩
  exact (Nat.gcd_dvd_left p.1 p.2).trans (Nat.dvd_of_mem_divisors ha)

/-- The specialized coefficient in equation (7). -/
noncomputable def specializedScaleCoefficient (ξ : ℝ) (k : ℕ) : ℝ :=
  (2 * Real.log ξ).rpow ((7 / 10 : ℝ) * Real.log 2) *
    (k : ℝ).rpow ((7 / 10 : ℝ) * Real.log 2)

/-! ## Formal-bin wrapper for the natural-grid selector -/

/-- Strictly increasing pairs from one formal half-open dyadic fibre. -/
def formalPairsInBin (D : Finset ℕ) (k : ℕ) : Finset (ℕ × ℕ) :=
  ((D.filter fun d => Nat.log 2 d = k).product
    (D.filter fun d => Nat.log 2 d = k)).filter fun p => p.1 < p.2

lemma mem_formalPairsInBin_iff {D : Finset ℕ} {k a b : ℕ} :
    (a, b) ∈ formalPairsInBin D k ↔
      a ∈ D ∧ b ∈ D ∧ Nat.log 2 a = k ∧ Nat.log 2 b = k ∧ a < b := by
  simp only [formalPairsInBin, Finset.mem_filter, Finset.mem_product,
    Prod.fst, Prod.snd]
  aesop

lemma card_formalPairsInBin (D : Finset ℕ) (k : ℕ) :
    (formalPairsInBin D k).card =
      (D.filter fun d => Nat.log 2 d = k).card.choose 2 := by
  simpa [formalPairsInBin] using
    (Finset.card_product_filter_lt
      (s := D.filter fun d => Nat.log 2 d = k))

lemma selectedDyadicUnorderedPairCount_eq_formalPairCards (D : Finset ℕ) :
    Erdos448.selectedDyadicUnorderedPairCount D =
      ∑ k ∈ D.image (Nat.log 2), (formalPairsInBin D k).card := by
  simp only [Erdos448.selectedDyadicUnorderedPairCount,
    Erdos448.sameBinUnorderedPairCount, card_formalPairsInBin]

/-! ### Reindexing unordered formal-bin pairs by their reduced gcd scale -/

/-- All increasing pairs in a common original formal dyadic bin. -/
def formalUnorderedPairs (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (D.product D).filter fun p =>
    p.1 < p.2 ∧ Nat.log 2 p.1 = Nat.log 2 p.2

lemma mem_formalUnorderedPairs_iff {D : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ formalUnorderedPairs D ↔
      a ∈ D ∧ b ∈ D ∧ a < b ∧ Nat.log 2 a = Nat.log 2 b := by
  simp [formalUnorderedPairs, and_assoc]

lemma formalPairsInBin_pairwiseDisjoint (D : Finset ℕ) :
    (D.image (Nat.log 2) : Set ℕ).PairwiseDisjoint
      (formalPairsInBin D) := by
  intro i hi j hj hij
  change Disjoint (formalPairsInBin D i) (formalPairsInBin D j)
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hiScale := (mem_formalPairsInBin_iff.mp hpi).2.2.1
  have hjScale := (mem_formalPairsInBin_iff.mp hpj).2.2.1
  exact hij (hiScale.symm.trans hjScale)

lemma biUnion_formalPairsInBin (D : Finset ℕ) :
    (D.image (Nat.log 2)).biUnion (formalPairsInBin D) =
      formalUnorderedPairs D := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
    rcases mem_formalPairsInBin_iff.mp hpk with
      ⟨ha, hb, haScale, hbScale, hab⟩
    exact mem_formalUnorderedPairs_iff.mpr
      ⟨ha, hb, hab, haScale.trans hbScale.symm⟩
  · intro hp
    rcases mem_formalUnorderedPairs_iff.mp hp with ⟨ha, hb, hab, hscale⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨Nat.log 2 p.1, Finset.mem_image.mpr ⟨p.1, ha, rfl⟩, ?_⟩
    exact mem_formalPairsInBin_iff.mpr ⟨ha, hb, rfl, hscale.symm, hab⟩

lemma selectedDyadicUnorderedPairCount_eq_card_formalUnorderedPairs
    (D : Finset ℕ) :
    Erdos448.selectedDyadicUnorderedPairCount D =
      (formalUnorderedPairs D).card := by
  rw [selectedDyadicUnorderedPairCount_eq_formalPairCards,
    ← Finset.card_biUnion (formalPairsInBin_pairwiseDisjoint D),
    biUnion_formalPairsInBin]

/-- Formal dyadic scale of the smaller reduced gcd component. -/
def reducedFormalPairScale (p : ℕ × ℕ) : ℕ :=
  Nat.log 2 (pairReducedLeft p)

/-- Same-original-bin pairs whose smaller reduced gcd component has scale
`k`. -/
def reducedFormalPairsAtScale (D : Finset ℕ) (k : ℕ) :
    Finset (ℕ × ℕ) :=
  (formalUnorderedPairs D).filter fun p => reducedFormalPairScale p = k

lemma mem_reducedFormalPairsAtScale_iff {D : Finset ℕ} {k : ℕ}
    {p : ℕ × ℕ} :
    p ∈ reducedFormalPairsAtScale D k ↔
      p ∈ formalUnorderedPairs D ∧ reducedFormalPairScale p = k := by
  simp [reducedFormalPairsAtScale]

lemma selectedDyadicUnorderedPairCount_eq_reducedScalePairCards
    (D : Finset ℕ) :
    Erdos448.selectedDyadicUnorderedPairCount D =
      ∑ k ∈ (formalUnorderedPairs D).image reducedFormalPairScale,
        (reducedFormalPairsAtScale D k).card := by
  rw [selectedDyadicUnorderedPairCount_eq_card_formalUnorderedPairs,
    Finset.card_eq_sum_card_image reducedFormalPairScale
      (formalUnorderedPairs D)]
  rfl

/-- Two positive integers in one formal dyadic bin form a symmetric close
pair.  Reversal makes the selected larger member the first coordinate. -/
lemma swap_mem_closeDivisorPairs_of_formalPair
    {n k : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors) {p : ℕ × ℕ}
    (hp : p ∈ formalPairsInBin D k) :
    swapPair p ∈ closeDivisorPairs n := by
  rcases mem_formalPairsInBin_iff.mp hp with ⟨haD, hbD, haScale, hbScale, hab⟩
  have ha := hD haD
  have hb := hD hbD
  have haPos := Nat.pos_of_mem_divisors ha
  have hbPos := Nat.pos_of_mem_divisors hb
  have haLower : 2 ^ k ≤ p.1 := by
    rw [← haScale]
    exact Nat.pow_log_le_self 2 haPos.ne'
  have hbUpper : p.2 < 2 ^ (k + 1) := by
    rw [← hbScale]
    exact Nat.lt_pow_succ_log_self (by decide) _
  rw [mem_closeDivisorPairs_iff]
  refine ⟨hb, ha, hab.ne', ?_, ?_⟩
  · change p.2 < 2 * p.1
    rw [pow_succ] at hbUpper
    omega
  · change p.1 < 2 * p.2
    omega

/-- An increasing pair in a common original formal bin is close in its
unswapped orientation. -/
lemma mem_closeDivisorPairs_of_formalUnorderedPair
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors) {p : ℕ × ℕ}
    (hp : p ∈ formalUnorderedPairs D) :
    p ∈ closeDivisorPairs n := by
  rcases mem_formalUnorderedPairs_iff.mp hp with ⟨ha, hb, hab, hscale⟩
  have hbin : p ∈ formalPairsInBin D (Nat.log 2 p.1) :=
    mem_formalPairsInBin_iff.mpr ⟨ha, hb, rfl, hscale.symm, hab⟩
  exact swapPair_mem_close_iff.mp
    (swap_mem_closeDivisorPairs_of_formalPair hD hbin)

lemma pairReducedLeft_lt_pairReducedRight_of_formalUnorderedPair
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors) {p : ℕ × ℕ}
    (hp : p ∈ formalUnorderedPairs D) :
    pairReducedLeft p < pairReducedRight p := by
  have hclose := mem_closeDivisorPairs_of_formalUnorderedPair hD hp
  have hg := pairCommon_pos hclose
  apply (Nat.mul_lt_mul_right hg).mp
  rw [pairReducedLeft_mul_pairCommon hclose,
    pairReducedRight_mul_pairCommon hclose]
  exact (mem_formalUnorderedPairs_iff.mp hp).2.2.1

/-- Proposition-2 enlargement indexed by the dyadic scale of the smaller
reduced gcd component `d`.  The weight remains on the original selected
divisor `d*t`; coprimality and the original same-bin condition have been
dropped, as permitted by nonnegativity. -/
def reducedFormalExpandedScaleTriples (n k : ℕ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  ((n.divisors.product n.divisors).product n.divisors).filter fun q =>
    q.1.1 < q.1.2 ∧
      q.1.1 < 2 * q.1.2 ∧ q.1.2 < 2 * q.1.1 ∧
      2 ^ k ≤ q.1.1 ∧ q.1.1 < 2 ^ (k + 1) ∧
      q.1.1 * q.1.2 * q.2 ∣ n

lemma mem_reducedFormalExpandedScaleTriples_iff {n k d d' t : ℕ} :
    ((d, d'), t) ∈ reducedFormalExpandedScaleTriples n k ↔
      d ∈ n.divisors ∧ d' ∈ n.divisors ∧ t ∈ n.divisors ∧
      d < d' ∧ d < 2 * d' ∧ d' < 2 * d ∧
      2 ^ k ≤ d ∧ d < 2 ^ (k + 1) ∧ d * d' * t ∣ n := by
  simp [reducedFormalExpandedScaleTriples, and_assoc]

noncomputable def reducedFormalExpandedScaleMass
    (omegaAtLogScale : ℕ → ℕ → ℕ) (n k : ℕ) : ℝ :=
  ∑ q ∈ reducedFormalExpandedScaleTriples n k,
    ((1 : ℝ) / 2) ^ omegaAtLogScale (q.1.1 * q.2) k

/-- Every reduced-scale expanded triple automatically satisfies the exact
finite truncation `2^(2k) ≤ n`. -/
lemma two_pow_two_mul_le_of_mem_reducedFormalExpandedScaleTriples
    {n k : ℕ} {q : (ℕ × ℕ) × ℕ}
    (hq : q ∈ reducedFormalExpandedScaleTriples n k) :
    2 ^ (2 * k) ≤ n := by
  rcases q with ⟨⟨d, d'⟩, t⟩
  rcases mem_reducedFormalExpandedScaleTriples_iff.mp hq with
    ⟨hd, hd', ht, hdd', hclose1, hclose2, hk, hkUpper, hdvd⟩
  have hk' : 2 ^ k ≤ d' := hk.trans hdd'.le
  have hpow : 2 ^ (2 * k) ≤ d * d' := by
    rw [show 2 * k = k + k by omega, pow_add]
    exact Nat.mul_le_mul hk hk'
  have htPos := Nat.pos_of_mem_divisors ht
  have hmul : d * d' ≤ d * d' * t := by
    simpa using Nat.mul_le_mul_left (d * d') htPos
  have hnPos : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  exact hpow.trans (hmul.trans (Nat.le_of_dvd hnPos hdvd))

lemma gcdCoordinates_mem_reducedFormalExpanded
    {n k : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors) {p : ℕ × ℕ}
    (hp : p ∈ reducedFormalPairsAtScale D k) :
    gcdCoordinates p ∈ reducedFormalExpandedScaleTriples n k := by
  rcases mem_reducedFormalPairsAtScale_iff.mp hp with ⟨hpFormal, hscale⟩
  have hclose := mem_closeDivisorPairs_of_formalUnorderedPair hD hpFormal
  have hdPos := pairReducedLeft_pos hclose
  have hblock : 2 ^ k ≤ pairReducedLeft p ∧
      pairReducedLeft p < 2 ^ (k + 1) := by
    rw [← hscale]
    exact ⟨Nat.pow_log_le_self 2 hdPos.ne',
      Nat.lt_pow_succ_log_self (by decide) _⟩
  rw [mem_reducedFormalExpandedScaleTriples_iff]
  refine ⟨pairReducedLeft_mem_divisors hclose,
    pairReducedRight_mem_divisors hclose, pairCommon_mem_divisors hclose,
    pairReducedLeft_lt_pairReducedRight_of_formalUnorderedPair hD hpFormal,
    (pairReduced_close hclose).2.1, (pairReduced_close hclose).2.2,
    hblock.1, hblock.2, reducedProduct_mul_common_dvd hclose⟩

lemma gcdCoordinates_injOn_reducedFormalPairsAtScale
    {n k : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors) :
    Set.InjOn gcdCoordinates
      (reducedFormalPairsAtScale D k : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  exact gcdCoordinates_injOn n
    (mem_closeDivisorPairs_of_formalUnorderedPair hD
      (mem_reducedFormalPairsAtScale_iff.mp hp).1)
    (mem_closeDivisorPairs_of_formalUnorderedPair hD
      (mem_reducedFormalPairsAtScale_iff.mp hq).1) heq

lemma reducedFormalPairScale_lt_left
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors) {p : ℕ × ℕ}
    (hp : p ∈ formalUnorderedPairs D) :
    reducedFormalPairScale p < p.1 := by
  have hclose := mem_closeDivisorPairs_of_formalUnorderedPair hD hp
  have hlog : Nat.log 2 (pairReducedLeft p) < pairReducedLeft p :=
    Nat.log_lt_self 2 (pairReducedLeft_pos hclose).ne'
  exact hlog.trans_le (Nat.div_le_self _ _)

/-- Pair mass indexed by the reduced smaller gcd scale, but weighted on the
selected original first divisor. -/
noncomputable def reducedFormalPairScaleMass
    (omegaAtLogScale : ℕ → ℕ → ℕ) (D : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ reducedFormalPairsAtScale D k,
    ((1 : ℝ) / 2) ^ omegaAtLogScale p.1 k

/-- Reduced-scale gcd expansion with exact weight `Omega(d*t,2^k)`. -/
theorem reducedFormalPairScaleMass_le_expandedScaleMass
    {n k : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors)
    (omegaAtLogScale : ℕ → ℕ → ℕ) :
    reducedFormalPairScaleMass omegaAtLogScale D k ≤
      reducedFormalExpandedScaleMass omegaAtLogScale n k := by
  classical
  let I := (reducedFormalPairsAtScale D k).image gcdCoordinates
  have hinj := gcdCoordinates_injOn_reducedFormalPairsAtScale
    (n := n) (k := k) hD
  have hrewrite : reducedFormalPairScaleMass omegaAtLogScale D k =
      ∑ q ∈ I, ((1 : ℝ) / 2) ^
        omegaAtLogScale (q.1.1 * q.2) k := by
    unfold reducedFormalPairScaleMass
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro p hp
      have hpFormal := (mem_reducedFormalPairsAtScale_iff.mp hp).1
      have hclose := mem_closeDivisorPairs_of_formalUnorderedPair hD hpFormal
      rw [gcdCoordinates_reconstruct_left hclose]
    · exact hinj
  rw [hrewrite]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact gcdCoordinates_mem_reducedFormalExpanded hD hp
  · intro q hq hnot
    positivity

noncomputable def formalScaleCoefficient (A : ℝ) (k : ℕ) : ℝ :=
  A * (k : ℝ) ^ (2 / 5 : ℝ)

/-- The finite range of formal scales that can contain a divisor `d` with
`d^2 ≤ n`.  This is the lower-half truncation retained after the selector
condition itself is dropped from the enlarged nonnegative sum. -/
def lowerHalfFormalScales (n : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 n + 1)).filter fun k => 2 ^ (2 * k) ≤ n

lemma four_pow_eq_two_pow_two_mul (k : ℕ) :
    4 ^ k = 2 ^ (2 * k) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]

lemma mem_lowerHalfFormalScales_iff_log_four
    {n k : ℕ} (hn : n ≠ 0) :
    k ∈ lowerHalfFormalScales n ↔ k ≤ Nat.log 4 n := by
  rw [lowerHalfFormalScales, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hkrange, hpow⟩
    apply Nat.le_log_of_pow_le (by decide)
    rwa [four_pow_eq_two_pow_two_mul]
  · intro hk
    have hfour : 4 ^ k ≤ n :=
      (Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hk).trans
        (Nat.pow_log_le_self 4 hn)
    have htwoFour : 2 ^ k ≤ 4 ^ k :=
      Nat.pow_le_pow_left (by norm_num) k
    have hklog : k ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) (htwoFour.trans hfour)
    exact ⟨Nat.lt_succ_of_le hklog, by
      rwa [← four_pow_eq_two_pow_two_mul]⟩

lemma lowerHalfFormalScales_eq_Icc (n : ℕ) (hn : n ≠ 0) :
    lowerHalfFormalScales n = Finset.Icc 0 (Nat.log 4 n) := by
  ext k
  rw [mem_lowerHalfFormalScales_iff_log_four hn]
  simp

lemma Icc_zero_eq_insert_Icc_one (M : ℕ) :
    Finset.Icc 0 M = insert 0 (Finset.Icc 1 M) := by
  ext k
  simp
  omega

/-- Zero-tail statement on the authoritative reduced scale: it uses only
gcd factorization and divisibility, with no lower-half selector. -/
lemma reducedFormalPairScaleImage_subset_lowerHalfFormalScales
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors) :
    (formalUnorderedPairs D).image reducedFormalPairScale ⊆
      lowerHalfFormalScales n := by
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
  have hAtScale : p ∈
      reducedFormalPairsAtScale D (reducedFormalPairScale p) :=
    mem_reducedFormalPairsAtScale_iff.mpr ⟨hp, rfl⟩
  have hq := gcdCoordinates_mem_reducedFormalExpanded hD hAtScale
  have hpow :=
    two_pow_two_mul_le_of_mem_reducedFormalExpandedScaleTriples hq
  have hclose := mem_closeDivisorPairs_of_formalUnorderedPair hD hp
  have hklog : reducedFormalPairScale p ≤ Nat.log 2 n := by
    unfold reducedFormalPairScale
    exact Nat.log_mono_right
      (Nat.divisor_le (pairReducedLeft_mem_divisors hclose))
  rw [lowerHalfFormalScales, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le hklog, hpow⟩

/-- Pointwise interface for NaturalGrid's arbitrary-scale theorem.  The
selected original divisor need not have formal scale `k`; only `k < d` is
required. -/
def ReducedFormalBinWeightProperty
    (selected : ℕ → Prop) (omegaAtLogScale : ℕ → ℕ → ℕ)
    (A : ℝ) : Prop :=
  ∀ d k, selected d → 0 < k → k < d →
    (1 : ℝ) ≤ formalScaleCoefficient A k *
      ((1 : ℝ) / 2) ^ omegaAtLogScale d k

/-- The finite exceptional reduced scale. -/
def reducedFormalScaleZeroPairTerm (D : Finset ℕ) : ℕ :=
  (reducedFormalPairsAtScale D 0).card

lemma reducedFormalScaleZeroPairTerm_eq_zero
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors) :
    reducedFormalScaleZeroPairTerm D = 0 := by
  rw [reducedFormalScaleZeroPairTerm, Finset.card_eq_zero]
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨p, hp⟩
  rcases mem_reducedFormalPairsAtScale_iff.mp hp with
    ⟨hpFormal, hscale⟩
  have hclose := mem_closeDivisorPairs_of_formalUnorderedPair hD hpFormal
  have hdPos := pairReducedLeft_pos hclose
  have hdlt : pairReducedLeft p < 2 := by
    apply (Nat.log_eq_zero_iff.mp ?_).resolve_right
    · exact (by decide)
    · simpa [reducedFormalPairScale] using hscale
  have hdd' := pairReducedLeft_lt_pairReducedRight_of_formalUnorderedPair
    hD hpFormal
  have hclose' := (pairReduced_close hclose).2.2
  omega

/-- The definitive reduced-scale summand after proving the zero fibre empty.
It is independent of the selected divisor set. -/
noncomputable def reducedPositiveFormalScaleSummand
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ)
    (n k : ℕ) : ℝ :=
  if k = 0 then 0 else
    formalScaleCoefficient A k *
      reducedFormalExpandedScaleMass omegaAtLogScale n k

/-- Reduced-scale Proposition-2 summand, with `k=0` kept as an explicit
finite cardinality term. -/
noncomputable def reducedFormalScaleSummand
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ)
    (D : Finset ℕ) (n k : ℕ) : ℝ :=
  if k = 0 then (reducedFormalScaleZeroPairTerm D : ℝ) else
    formalScaleCoefficient A k *
      reducedFormalExpandedScaleMass omegaAtLogScale n k

lemma reducedFormalScaleSummand_eq_positive
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors)
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ) (k : ℕ) :
    reducedFormalScaleSummand omegaAtLogScale A D n k =
      reducedPositiveFormalScaleSummand omegaAtLogScale A n k := by
  by_cases hk : k = 0
  · subst k
    simp [reducedFormalScaleSummand, reducedPositiveFormalScaleSummand,
      reducedFormalScaleZeroPairTerm_eq_zero hD]
  · simp [reducedFormalScaleSummand, reducedPositiveFormalScaleSummand, hk]

lemma sum_lowerHalf_reducedPositiveFormalScaleSummand_eq_Icc
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ lowerHalfFormalScales n,
        reducedPositiveFormalScaleSummand omegaAtLogScale A n k =
      ∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
        formalScaleCoefficient A k *
          reducedFormalExpandedScaleMass omegaAtLogScale n k := by
  rw [lowerHalfFormalScales_eq_Icc n hn, Icc_zero_eq_insert_Icc_one,
    Finset.sum_insert]
  · simp only [reducedPositiveFormalScaleSummand, if_pos, Nat.cast_zero,
      zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k ≠ 0 := by simp at hk; omega
    rw [if_neg hk0]
  · simp

lemma reducedFormalScaleSummand_nonneg
    (omegaAtLogScale : ℕ → ℕ → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (D : Finset ℕ) (n k : ℕ) :
    0 ≤ reducedFormalScaleSummand omegaAtLogScale A D n k := by
  rw [reducedFormalScaleSummand]
  split_ifs
  · positivity
  · apply mul_nonneg
    · exact mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · unfold reducedFormalExpandedScaleMass
      positivity

/-- Positive reduced scales are controlled by the arbitrary-scale
NaturalGrid weight and the gcd-expanded mass. -/
theorem card_reducedFormalPairsAtScale_le_weighted_expandedScale
    {n k : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors)
    (selected : ℕ → Prop) (hselected : ∀ d ∈ D, selected d)
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hweight : ReducedFormalBinWeightProperty selected omegaAtLogScale A)
    (hk : 0 < k) :
    ((reducedFormalPairsAtScale D k).card : ℝ) ≤
      formalScaleCoefficient A k *
        reducedFormalExpandedScaleMass omegaAtLogScale n k := by
  have hpair : ((reducedFormalPairsAtScale D k).card : ℝ) ≤
      formalScaleCoefficient A k *
        reducedFormalPairScaleMass omegaAtLogScale D k := by
    rw [show ((reducedFormalPairsAtScale D k).card : ℝ) =
      ∑ _p ∈ reducedFormalPairsAtScale D k, (1 : ℝ) by simp]
    unfold reducedFormalPairScaleMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rcases mem_reducedFormalPairsAtScale_iff.mp hp with
      ⟨hpFormal, hscale⟩
    have hkleft : k < p.1 := by
      rw [← hscale]
      exact reducedFormalPairScale_lt_left hD hpFormal
    exact hweight p.1 k
      (hselected p.1 (mem_formalUnorderedPairs_iff.mp hpFormal).1)
      hk hkleft
  calc
    ((reducedFormalPairsAtScale D k).card : ℝ) ≤
        formalScaleCoefficient A k *
          reducedFormalPairScaleMass omegaAtLogScale D k := hpair
    _ ≤ formalScaleCoefficient A k *
          reducedFormalExpandedScaleMass omegaAtLogScale n k := by
      apply mul_le_mul_of_nonneg_left
        (reducedFormalPairScaleMass_le_expandedScaleMass hD omegaAtLogScale)
      exact mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-! ### Authoritative reduced-scale Proposition-2 wrapper -/

/-- Reindex the selected unordered statistic by the smaller reduced gcd
scale.  Positive scales use the exact `Omega(d*t,2^k)` weight; scale zero is
retained as a finite cardinality term. -/
theorem selectedDyadicUnorderedPairCount_le_reducedScaleImageSum
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors)
    (selected : ℕ → Prop) (hselected : ∀ d ∈ D, selected d)
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hweight : ReducedFormalBinWeightProperty selected omegaAtLogScale A) :
    (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) ≤
      ∑ k ∈ (formalUnorderedPairs D).image reducedFormalPairScale,
        reducedFormalScaleSummand omegaAtLogScale A D n k := by
  rw [selectedDyadicUnorderedPairCount_eq_reducedScalePairCards]
  push_cast
  apply Finset.sum_le_sum
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    simp [reducedFormalScaleSummand, reducedFormalScaleZeroPairTerm]
  · rw [reducedFormalScaleSummand, if_neg hk0]
    exact card_reducedFormalPairsAtScale_le_weighted_expandedScale
      hD selected hselected omegaAtLogScale A hA hweight
        (Nat.pos_of_ne_zero hk0)

/-- Definitive finite Proposition 2: the reduced-scale image has zero tail
outside `2^(2k) ≤ n`, so it may be enlarged to the explicit finite scale
range without retaining the selection predicate. -/
theorem selectedDyadicUnorderedPairCount_le_reducedLowerHalfScaleSum
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors)
    (selected : ℕ → Prop) (hselected : ∀ d ∈ D, selected d)
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hweight : ReducedFormalBinWeightProperty selected omegaAtLogScale A) :
    (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) ≤
      ∑ k ∈ lowerHalfFormalScales n,
        reducedFormalScaleSummand omegaAtLogScale A D n k := by
  calc
    (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) ≤
        ∑ k ∈ (formalUnorderedPairs D).image reducedFormalPairScale,
          reducedFormalScaleSummand omegaAtLogScale A D n k :=
      selectedDyadicUnorderedPairCount_le_reducedScaleImageSum
        hD selected hselected omegaAtLogScale A hA hweight
    _ ≤ ∑ k ∈ lowerHalfFormalScales n,
          reducedFormalScaleSummand omegaAtLogScale A D n k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (reducedFormalPairScaleImage_subset_lowerHalfFormalScales hD)
      intro k hk hnot
      exact reducedFormalScaleSummand_nonneg omegaAtLogScale hA D n k

/-- Consumer form with no selected-set dependence on the right. -/
theorem selectedDyadicUnorderedPairCount_le_reducedPositiveLowerHalfScaleSum
    {n : ℕ} {D : Finset ℕ} (hD : D ⊆ n.divisors)
    (selected : ℕ → Prop) (hselected : ∀ d ∈ D, selected d)
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hweight : ReducedFormalBinWeightProperty selected omegaAtLogScale A) :
    (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) ≤
      ∑ k ∈ lowerHalfFormalScales n,
        reducedPositiveFormalScaleSummand omegaAtLogScale A n k := by
  calc
    (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) ≤
        ∑ k ∈ lowerHalfFormalScales n,
          reducedFormalScaleSummand omegaAtLogScale A D n k :=
      selectedDyadicUnorderedPairCount_le_reducedLowerHalfScaleSum
        hD selected hselected omegaAtLogScale A hA hweight
    _ = ∑ k ∈ lowerHalfFormalScales n,
          reducedPositiveFormalScaleSummand omegaAtLogScale A n k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact reducedFormalScaleSummand_eq_positive hD omegaAtLogScale A k

/-- Final finite Proposition 2 over the exact interval `1 ≤ k ≤ log₄ n`.
The coefficient is visibly `A * k^(2/5)` and the mass is the symmetric-free
gcd enlargement with exact weight on `d*t`. -/
theorem selectedDyadicUnorderedPairCount_le_reducedScaleIccSum
    {n : ℕ} {D : Finset ℕ} (hn : n ≠ 0) (hD : D ⊆ n.divisors)
    (selected : ℕ → Prop) (hselected : ∀ d ∈ D, selected d)
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hweight : ReducedFormalBinWeightProperty selected omegaAtLogScale A) :
    (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
        formalScaleCoefficient A k *
          reducedFormalExpandedScaleMass omegaAtLogScale n k := by
  calc
    (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) ≤
        ∑ k ∈ lowerHalfFormalScales n,
          reducedPositiveFormalScaleSummand omegaAtLogScale A n k :=
      selectedDyadicUnorderedPairCount_le_reducedPositiveLowerHalfScaleSum
        hD selected hselected omegaAtLogScale A hA hweight
    _ = ∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
          formalScaleCoefficient A k *
            reducedFormalExpandedScaleMass omegaAtLogScale n k :=
      sum_lowerHalf_reducedPositiveFormalScaleSummand_eq_Icc
        omegaAtLogScale A hn

theorem normalizedSelectedDyadicPairs_le_reducedScaleIccSum
    {n : ℕ} {D : Finset ℕ} (hn : n ≠ 0) (hD : D ⊆ n.divisors)
    (selected : ℕ → Prop) (hselected : ∀ d ∈ D, selected d)
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hweight : ReducedFormalBinWeightProperty selected omegaAtLogScale A) :
    (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) /
        n.divisors.card ≤
      (∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
        formalScaleCoefficient A k *
          reducedFormalExpandedScaleMass omegaAtLogScale n k) /
            n.divisors.card := by
  exact div_le_div_of_nonneg_right
    (selectedDyadicUnorderedPairCount_le_reducedScaleIccSum
      hn hD selected hselected omegaAtLogScale A hA hweight)
    (by positivity)

theorem five_halves_normalizedSelectedPairs_le_reducedScaleIccSum
    {n : ℕ} {D : Finset ℕ} (hn : n ≠ 0) (hD : D ⊆ n.divisors)
    (selected : ℕ → Prop) (hselected : ∀ d ∈ D, selected d)
    (omegaAtLogScale : ℕ → ℕ → ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hweight : ReducedFormalBinWeightProperty selected omegaAtLogScale A) :
    (5 / 2 : ℝ) * (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) /
        n.divisors.card ≤
      (5 / 2 : ℝ) *
        (∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
          formalScaleCoefficient A k *
            reducedFormalExpandedScaleMass omegaAtLogScale n k) /
              n.divisors.card := by
  have h := normalizedSelectedDyadicPairs_le_reducedScaleIccSum
    hn hD selected hselected omegaAtLogScale A hA hweight
  calc
    (5 / 2 : ℝ) * (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) /
        n.divisors.card =
      (5 / 2 : ℝ) *
        ((Erdos448.selectedDyadicUnorderedPairCount D : ℝ) /
          n.divisors.card) := by ring
    _ ≤ (5 / 2 : ℝ) *
        ((∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
          formalScaleCoefficient A k *
            reducedFormalExpandedScaleMass omegaAtLogScale n k) /
              n.divisors.card) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (5 / 2 : ℝ) *
        (∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
          formalScaleCoefficient A k *
            reducedFormalExpandedScaleMass omegaAtLogScale n k) /
              n.divisors.card := by ring

end Erdos448Scratch.Prop2Scale

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/HalberstamLean.lean` -/

/-!
A fully proved finite Euler-product layer toward the Halberstam--Richert
mean-value estimate used by Erdős--Tenenbaum.  The theorem proved here is the
Rankin/Euler-product bound with exact constant `1`.  Its missing factor
`1 / log x` is precisely the genuinely sieve-theoretic part of the classical
Halberstam--Richert lemma.
-/

namespace HalberstamScratch

/-- Divide an arithmetic weight by its argument.  The value at zero is `0`. -/
private noncomputable def recipWeight (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  h n / (n : ℝ)

/-- Exact local Euler-factor estimate implied by the prime-power hypothesis. -/
theorem prime_power_local_mass
    (h : ℕ → ℝ) (p : ℕ) (lambda1 lambda2 : ℝ)
    (hp : Nat.Prime p)
    (hh_nonneg : ∀ n, 0 ≤ h n)
    (hh_one : h 1 = 1)
    (hlambda1 : 0 ≤ lambda1)
    (hlambda2 : 0 ≤ lambda2)
    (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ j : ℕ,
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j) :
    Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖) ∧
      (∑' j : ℕ, ‖recipWeight h (p ^ j)‖) ≤
        1 + lambda1 / ((p : ℝ) - lambda2) := by
  let r : ℝ := lambda2 / (p : ℝ)
  let c : ℝ := lambda1 / (p : ℝ)
  have hpReal : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpTwo : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr_nonneg : 0 ≤ r := div_nonneg hlambda2 hpReal.le
  have hr_lt : r < 1 := by
    dsimp [r]
    exact (div_lt_one hpReal).2 (hlambda2_lt.trans_le hpTwo)
  have hc_nonneg : 0 ≤ c := div_nonneg hlambda1 hpReal.le
  have hbound : ∀ j : ℕ,
      ‖recipWeight h (p ^ (j + 1))‖ ≤ c * r ^ j := by
    intro j
    have hdenom_nonneg : 0 ≤ (((p ^ (j + 1) : ℕ) : ℝ)) := by positivity
    calc
      ‖recipWeight h (p ^ (j + 1))‖
          = h (p ^ (j + 1)) / ((p ^ (j + 1) : ℕ) : ℝ) := by
              rw [recipWeight, Real.norm_eq_abs, abs_of_nonneg]
              exact div_nonneg (hh_nonneg _) hdenom_nonneg
      _ ≤ (lambda1 * lambda2 ^ j) /
            ((p ^ (j + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hpow j) hdenom_nonneg
      _ = c * r ^ j := by
          rw [Nat.cast_pow, pow_succ]
          dsimp [c, r]
          have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpReal
          rw [div_pow]
          field_simp [hpNe]
  have hgeom : Summable (fun j : ℕ => r ^ j) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  have hmajor : Summable (fun j : ℕ => c * r ^ j) := hgeom.mul_left c
  have htail : Summable (fun j : ℕ => ‖recipWeight h (p ^ (j + 1))‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hbound hmajor
  have hseries : Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖) := by
    apply (summable_nat_add_iff 1).mp
    simpa [Nat.add_comm] using htail
  refine ⟨hseries, ?_⟩
  rw [hseries.tsum_eq_zero_add]
  have hzero : ‖recipWeight h (p ^ 0)‖ = 1 := by
    simp [recipWeight, hh_one]
  rw [hzero]
  have htail_le :
      (∑' j : ℕ, ‖recipWeight h (p ^ (j + 1))‖) ≤
        ∑' j : ℕ, c * r ^ j :=
    htail.tsum_le_tsum hbound hmajor
  have hmajor_sum : (∑' j : ℕ, c * r ^ j) = c * (1 - r)⁻¹ :=
    ((hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left c).tsum_eq
  calc
    1 + ∑' j : ℕ, ‖recipWeight h (p ^ (j + 1))‖
        ≤ 1 + ∑' j : ℕ, c * r ^ j := by linarith
    _ = 1 + c * (1 - r)⁻¹ := by rw [hmajor_sum]
    _ = 1 + lambda1 / ((p : ℝ) - lambda2) := by
      dsimp [c, r]
      have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpReal
      have hdiffPos : 0 < (p : ℝ) - lambda2 :=
        sub_pos.mpr (hlambda2_lt.trans_le hpTwo)
      field_simp [hpNe, ne_of_gt hdiffPos]

/-- Explicit constant in the linear prime-power mass estimate, using the
indexing `h(p^(j+1)) ≤ lambda1 * lambda2^j`. -/
noncomputable def explicitMassConstant (lambda1 lambda2 : ℝ) : ℝ :=
  lambda1 *
    (Real.log 4 +
      8 * lambda2 * Real.log 2 / (1 - lambda2 / 2) ^ 2)

lemma explicitMassConstant_nonneg {lambda1 lambda2 : ℝ}
    (h1 : 0 ≤ lambda1) (h2 : 0 ≤ lambda2) :
    0 ≤ explicitMassConstant lambda1 lambda2 := by
  unfold explicitMassConstant
  positivity

private lemma recipWeight_one {h : ℕ → ℝ} (h1 : h 1 = 1) :
    recipWeight h 1 = 1 := by
  simp [recipWeight, h1]

private lemma recipWeight_mul {h : ℕ → ℝ} (h0 : h 0 = 0)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    {m n : ℕ} (hmn : m.Coprime n) :
    recipWeight h (m * n) = recipWeight h m * recipWeight h n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using hmn
    subst n
    simp [recipWeight, h0]
  by_cases hn : n = 0
  · subst n
    have hm1 : m = 1 := by simpa [Nat.coprime_comm] using hmn
    subst m
    simp [recipWeight, h0]
  simp only [recipWeight, hmul hmn, Nat.cast_mul]
  field_simp [hm, hn]

private lemma nat_Icc_mem_smoothNumbers {x n : ℕ}
    (hn : n ∈ Finset.Icc 1 x) : n ∈ (x + 1).smoothNumbers := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
  rw [Nat.mem_smoothNumbers]
  refine ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn1), ?_⟩
  intro p hp
  exact (Nat.le_of_mem_primeFactorsList hp).trans_lt (Nat.lt_succ_of_le hnx)

/-- The reciprocal partial sum is bounded by its finite Euler product. -/
theorem reciprocal_sum_le_euler_product
    (h : ℕ → ℝ)
    (h0 : h 0 = 0)
    (h1 : h 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hnonneg : ∀ n, 0 ≤ h n)
    (hloc : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖))
    (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, h n / (n : ℝ)) ≤
      ∏ p ∈ (x + 1).primesBelow,
        ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
  let f : ℕ → ℝ := recipWeight h
  have hf1 : f 1 = 1 := recipWeight_one h1
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    exact recipWeight_mul h0 hmul hmn
  have hEuler :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      hf1 hfmul hloc (x + 1)
  let e : {n // n ∈ Finset.Icc 1 x} ↪ (x + 1).smoothNumbers :=
    { toFun := fun n => ⟨n, nat_Icc_mem_smoothNumbers n.property⟩
      inj' := by
        intro a b hab
        apply Subtype.ext
        exact congrArg (fun z : (x + 1).smoothNumbers => (z : ℕ)) hab }
  let s : Finset ((x + 1).smoothNumbers) := (Finset.Icc 1 x).attach.map e
  have hs_sum :
      (∑ n ∈ Finset.Icc 1 x, f n) = ∑ n ∈ s, f n := by
    calc
      (∑ n ∈ Finset.Icc 1 x, f n) =
          ∑ n ∈ (Finset.Icc 1 x).attach, f n :=
        (Finset.sum_attach (Finset.Icc 1 x) f).symm
      _ = ∑ n ∈ s, f n := by
        change (∑ n ∈ (Finset.Icc 1 x).attach, f n) =
          ∑ n ∈ (Finset.Icc 1 x).attach.map e, f n
        rw [Finset.sum_map]
        rfl
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n
    exact div_nonneg (hnonneg n) (Nat.cast_nonneg n)
  calc
    (∑ n ∈ Finset.Icc 1 x, h n / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 x, f n := by rfl
    _ = ∑ n ∈ s, f n := hs_sum
    _ ≤ ∑' n : (x + 1).smoothNumbers, f n :=
      hEuler.1.of_norm.sum_le_tsum s (fun n _ => hf_nonneg n)
    _ = ∏ p ∈ (x + 1).primesBelow,
        ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
      rw [hEuler.2.tsum_eq]
      rfl

/-- The ordinary partial sum of a nonnegative arithmetic weight. -/
def partialSum (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, h n

/-- The reciprocal-weighted partial sum. -/
noncomputable def reciprocalPartialSum (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, h n / (n : ℝ)

/-- The logarithmically weighted partial sum. -/
noncomputable def logPartialSum (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, h n * Real.log (n : ℝ)

/--
The exact final summation step in the Halberstam--Richert proof.  A uniform
bound

`sum h(n) log n ≤ K N sum h(n)/n`

implies the crucial `N / log N` saving, with completely explicit constant
`K + 1`.  The extra `1` comes from bounding `log (N/n)` by `N/n`.
-/
theorem mean_le_of_log_moment
    (h : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ h n) (K : ℝ) (N : ℕ)
    (hN : 2 ≤ N)
    (hlog : logPartialSum h N ≤
      K * (N : ℝ) * reciprocalPartialSum h N) :
    partialSum h N ≤
      (K + 1) * (N : ℝ) / Real.log (N : ℝ) *
        reciprocalPartialSum h N := by
  have hNpos : 0 < (N : ℝ) := by positivity
  have hlogNpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast hN)
  have hrecip_nonneg : 0 ≤ reciprocalPartialSum h N := by
    unfold reciprocalPartialSum
    exact Finset.sum_nonneg fun n hn =>
      div_nonneg (hnonneg n) (Nat.cast_nonneg n)
  have hcomplement :
      (∑ n ∈ Finset.Icc 1 N,
          h n * (Real.log (N : ℝ) - Real.log (n : ℝ))) ≤
        (N : ℝ) * reciprocalPartialSum h N := by
    unfold reciprocalPartialSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro n hn
    have hnpos_nat : 0 < n :=
      lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnpos_nat
    have hratio_nonneg : 0 ≤ (N : ℝ) / (n : ℝ) :=
      div_nonneg hNpos.le hnpos.le
    have hlog_div :
        Real.log (N : ℝ) - Real.log (n : ℝ) =
          Real.log ((N : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hNpos.ne' hnpos.ne']
    calc
      h n * (Real.log (N : ℝ) - Real.log (n : ℝ))
          = h n * Real.log ((N : ℝ) / (n : ℝ)) := by rw [hlog_div]
      _ ≤ h n * ((N : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_self hratio_nonneg) (hnonneg n)
      _ = (N : ℝ) * (h n / (n : ℝ)) := by ring
  have hidentity :
      partialSum h N * Real.log (N : ℝ) =
        (∑ n ∈ Finset.Icc 1 N,
          h n * (Real.log (N : ℝ) - Real.log (n : ℝ))) +
          logPartialSum h N := by
    unfold partialSum logPartialSum
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have hweighted :
      partialSum h N * Real.log (N : ℝ) ≤
        (K + 1) * (N : ℝ) * reciprocalPartialSum h N := by
    rw [hidentity]
    calc
      (∑ n ∈ Finset.Icc 1 N,
          h n * (Real.log (N : ℝ) - Real.log (n : ℝ))) +
          logPartialSum h N
          ≤ (N : ℝ) * reciprocalPartialSum h N +
              K * (N : ℝ) * reciprocalPartialSum h N :=
        add_le_add hcomplement hlog
      _ = (K + 1) * (N : ℝ) * reciprocalPartialSum h N := by ring
  rw [show
    (K + 1) * (N : ℝ) / Real.log (N : ℝ) * reciprocalPartialSum h N =
      ((K + 1) * (N : ℝ) * reciprocalPartialSum h N) /
        Real.log (N : ℝ) by ring]
  exact (le_div_iff₀ hlogNpos).2 hweighted

/--
The prime-power-mass-to-log-moment step, stated independently of the concrete
encoding of prime powers.  In the Halberstam--Richert proof, `W Q` is
`sum_{p^ν ≤ Q} h(p^ν) log(p^ν)`.  Unique factorization gives `hconv`, and the
Chebyshev/geometric calculation gives `hW`.  This lemma performs the remaining
finite summation with exact constant `K`.
-/
theorem log_moment_of_mass_convolution
    (h : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ h n)
    (W : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (hconv : logPartialSum h N ≤
      ∑ m ∈ Finset.Icc 1 N, h m * W (N / m))
    (hW : ∀ Q : ℕ, W Q ≤ K * (Q : ℝ)) :
    logPartialSum h N ≤
      K * (N : ℝ) * reciprocalPartialSum h N := by
  calc
    logPartialSum h N
        ≤ ∑ m ∈ Finset.Icc 1 N, h m * W (N / m) := hconv
    _ ≤ ∑ m ∈ Finset.Icc 1 N, h m * (K * ((N / m : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro m hm
      exact mul_le_mul_of_nonneg_left (hW (N / m)) (hnonneg m)
    _ ≤ ∑ m ∈ Finset.Icc 1 N,
        K * (N : ℝ) * (h m / (m : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hmpos_nat : 0 < m :=
        lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hm).1
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast hmpos_nat
      have hcastdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        Nat.cast_div_le
      calc
        h m * (K * ((N / m : ℕ) : ℝ))
            ≤ h m * (K * ((N : ℝ) / (m : ℝ))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcastdiv hK) (hnonneg m)
        _ = K * (N : ℝ) * (h m / (m : ℝ)) := by ring
    _ = K * (N : ℝ) * reciprocalPartialSum h N := by
      unfold reciprocalPartialSum
      rw [Finset.mul_sum]

/--
Consumer-shaped explicit Halberstam--Richert theorem, reduced to the
logarithmic-moment estimate.  Once the standard prime-power mass calculation
provides `hlog`, the constant is exactly `K + 1` and the Euler product is the
one used in Erdős--Tenenbaum Lemma 1.
-/
theorem halberstam_richert_of_log_moment
    (h : ℕ → ℝ)
    (h0 : h 0 = 0)
    (h1 : h 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hnonneg : ∀ n, 0 ≤ h n)
    (hloc : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖))
    (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 2 ≤ N)
    (hlog : logPartialSum h N ≤
      K * (N : ℝ) * reciprocalPartialSum h N) :
    partialSum h N ≤
      (K + 1) * (N : ℝ) / Real.log (N : ℝ) *
        ∏ p ∈ (N + 1).primesBelow,
          ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
  have hmean := mean_le_of_log_moment h hnonneg K N hN hlog
  have heuler : reciprocalPartialSum h N ≤
      ∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
    simpa [reciprocalPartialSum] using
      reciprocal_sum_le_euler_product h h0 h1 hmul hnonneg hloc N
  have hfactor_nonneg :
      0 ≤ (K + 1) * (N : ℝ) / Real.log (N : ℝ) := by
    exact div_nonneg
      (mul_nonneg (by linarith) (Nat.cast_nonneg N))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  exact hmean.trans (mul_le_mul_of_nonneg_left heuler hfactor_nonneg)

/--
Fully assembled explicit mean-value bound from the two concrete obligations
that remain in a prime-power implementation: the convolution inequality and
the linear prime-power mass bound.
-/
theorem halberstam_richert_of_mass_convolution
    (h : ℕ → ℝ)
    (h0 : h 0 = 0)
    (h1 : h 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hnonneg : ∀ n, 0 ≤ h n)
    (hloc : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖))
    (W : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 2 ≤ N)
    (hconv : logPartialSum h N ≤
      ∑ m ∈ Finset.Icc 1 N, h m * W (N / m))
    (hW : ∀ Q : ℕ, W Q ≤ K * (Q : ℝ)) :
    partialSum h N ≤
      (K + 1) * (N : ℝ) / Real.log (N : ℝ) *
        ∏ p ∈ (N + 1).primesBelow,
          ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
  apply halberstam_richert_of_log_moment h h0 h1 hmul hnonneg hloc K hK N hN
  exact log_moment_of_mass_convolution h hnonneg W K hK N hconv hW

end HalberstamScratch

/-! ### Upstream module `/tmp/plby-fresh/src/latest/UnitFractions/ForMathlib/IntegralRPow.lean` -/

noncomputable section

/-!
This file is mostly a compatibility layer for the old Lean 3 `for_mathlib/integral_rpow` file.
All of the main half-line `rpow` lemmas are now available in Mathlib 4 under standard names.
-/

end
/-! ### Upstream module `/tmp/plby-fresh/src/latest/UnitFractions/ForMathlib/Misc.lean` -/

/-!
This file only reintroduces the pieces of `src/for_mathlib/misc.lean` that are not already
available in Mathlib4 under the same names.

In particular, Mathlib4 already provides results such as:
* `Rat.cast_sum`
* `Finset.filter_comm`
* `Finset.one_le_prod`
* `Real.finsetProd_rpow`
* `Real.self_le_rpow_of_one_le`
* `Real.self_le_rpow_of_le_one`
* the add-one interval lemmas in `Finset` and `Set`
-/

@[to_additive]
theorem prod_powerset_compl {α β : Type*} [DecidableEq α] [CommMonoid β]
    (s : Finset α) (f : Finset α → β) :
    (∏ x ∈ s.powerset, f (s \ x)) = ∏ x ∈ s.powerset, f x := by
  refine Finset.prod_bij' (fun x _ ↦ s \ x) (fun x _ ↦ s \ x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro x hx
    exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro x hx
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hx)
  · intro x hx
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hx)
  · intro x hx
    rfl

/-! ### Upstream module `/tmp/plby-fresh/src/latest/UnitFractions/ForMathlib/BasicEstimates.lean` -/

noncomputable section

open Asymptotics Filter Finset MeasureTheory Real Set
open scoped ArithmeticFunction ArithmeticFunction.omega ArithmeticFunction.Omega BigOperators
open scoped Chebyshev Nat.Prime Topology

/-!
This file contains the Lean 4 statement port of the old Lean 3
`for_mathlib/basic_estimates` file.

When a result already exists upstream in Mathlib 4, this file prefers the
Mathlib version instead of reintroducing a duplicate local theorem.
-/

theorem tendsto_log_coe_at_top : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

section Summatory

variable {M : Type*} [AddCommMonoid M]

/--
Given a function `a : ℕ → M`, this is the sum `∑ k ≤ n ≤ x, a n`.
-/
def summatory (a : ℕ → M) (k : ℕ) (x : ℝ) : M :=
  ∑ n ∈ Finset.Icc k ⌊x⌋₊, a n

theorem summatory_nat (a : ℕ → M) (k n : ℕ) :
    summatory a k n = ∑ i ∈ Finset.Icc k n, a i := by
  simp [summatory]

theorem summatory_eq_floor (a : ℕ → M) {k : ℕ} (x : ℝ) :
    summatory a k x = summatory a k ⌊x⌋₊ := by
  rw [summatory, summatory, Nat.floor_natCast]

end Summatory

section PrimeSummatory

variable {M : Type*} [AddCommMonoid M]

/--
Given a function `a : ℕ → M`, this is the sum `∑ k ≤ p ≤ x, a p`
where `p` ranges over primes.
-/
def prime_summatory (a : ℕ → M) (k : ℕ) (x : ℝ) : M :=
  ∑ n ∈ (Finset.Icc k ⌊x⌋₊).filter Nat.Prime, a n

theorem prime_summatory_eq_summatory (a : ℕ → M) :
    prime_summatory a = summatory (fun n => if n.Prime then a n else 0) := by
  ext k x
  simp [prime_summatory, summatory, Finset.sum_filter]

end PrimeSummatory

theorem cast_floor_eq_cast_int_floor {a : ℝ} (ha : 0 ≤ a) : (⌊a⌋₊ : ℝ) = ⌊a⌋ := by
  exact natCast_floor_eq_intCast_floor ha

theorem log_le_log_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log x ≤ log y :=
  Real.strictMonoOn_log.monotoneOn (by simpa) (by simpa using lt_of_lt_of_le hx hxy) hxy

theorem von_mangoldt_upper {n : ℕ} : Λ n ≤ log (n : ℝ) :=
  ArithmeticFunction.vonMangoldt_le_log

abbrev chebyshev_second : ℝ → ℝ := Chebyshev.psi

theorem prime_counting_eq_card_primes {x : ℕ} :
    π x = ((Finset.Icc 1 x).filter Nat.Prime).card := by
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting' (x + 1)]
  congr 1
  ext p
  simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Nat.lt_succ_iff, and_assoc]
  constructor
  · rintro ⟨hp1, hp2⟩
    exact ⟨hp2.one_le, hp1, hp2⟩
  · rintro ⟨hp1, hp2, hp3⟩
    exact ⟨hp2, hp3⟩

def partial_euler_product (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹

theorem partial_euler_trivial_lower_bound {n : ℕ} : 1 ≤ partial_euler_product n := by
  refine Finset.one_le_prod ?_
  intro p hp
  simp only [mem_filter] at hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos_of_lt (inv_lt_one_of_one_lt₀ hp1)
  exact (one_le_inv₀ hpos).2 (by nlinarith [inv_nonneg.2 (show 0 ≤ (p : ℝ) by positivity)])

theorem my_mul_thing : ∀ {n : ℕ}, (0 : ℝ) ≤ (n - 1) * n
  | 0 => by norm_num
  | n + 1 => by
      simpa using (show (0 : ℝ) ≤ (n : ℝ) * (n + 1) by positivity)

section SummatoryExtra

variable {M : Type*} [AddCommMonoid M] (a : ℕ → M)

lemma summatory_eq_of_lt_one {k : ℕ} {x : ℝ} (hk : k ≠ 0) (hx : x < k) :
  summatory a k x = 0 := by
  rw [summatory, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
  exact (Nat.floor_lt' hk).2 hx

@[simp] lemma summatory_self {k : ℕ} : summatory a k k = a k := by
  simp [summatory]

lemma abs_summatory_le_sum {M : Type*} [SeminormedAddCommGroup M] (a : ℕ → M)
    {k : ℕ} {x : ℝ} :
  ‖summatory a k x‖ ≤ ∑ i ∈ Finset.Icc k (⌊x⌋₊), ‖a i‖ := by
  simpa [summatory] using
    (norm_sum_le (s := Finset.Icc k (⌊x⌋₊)) (f := fun i => a i))

lemma summatory_const_one {x : ℝ} :
  summatory (fun _ ↦ (1 : ℝ)) 1 x = (⌊x⌋₊ : ℝ) := by
  simp [summatory]

lemma summatory_nonneg {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M] (a : ℕ → M)
    (x : ℝ) (k : ℕ) (ha : ∀ (i : ℕ), 0 ≤ a i) :
  0 ≤ summatory a k x := by
  rw [summatory]
  exact Finset.sum_nonneg (fun i _ ↦ ha i)

lemma summatory_monotone_of_nonneg {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    (a : ℕ → M)
  (k : ℕ)
  (ha : ∀ (i : ℕ), 0 ≤ a i) :
  Monotone (summatory a k) := by
  intro i j hij
  rw [summatory, summatory]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hij)
  · intro n _ _; exact ha n

lemma abs_summatory_bound {M : Type*} [SeminormedAddCommGroup M] (a : ℕ → M) (k z : ℕ)
  {x : ℝ} (hx : x ≤ z) :
  ‖summatory a k x‖ ≤ ∑ i ∈ Finset.Icc k z, ‖a i‖ := by
  exact (abs_summatory_le_sum a).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_of_le hx))
      (by intro i _ _; exact norm_nonneg _)

@[fun_prop] lemma measurable_summatory {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
  {k : ℕ} {a : ℕ → M} :
  Measurable (summatory a k) := by
  change Measurable ((fun y ↦ ∑ i ∈ Finset.Icc k y, a i) ∘ Nat.floor)
  exact measurable_from_nat.comp Nat.measurable_floor

end SummatoryExtra

lemma Icc_eq_insert_Icc_succ {a b : ℕ} (h : a ≤ b) :
    Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
  simpa using (Finset.insert_Icc_succ_left_eq_Icc h).symm

lemma partial_summation_integrable {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    {f : ℝ → 𝕜} {x y : ℝ} {k : ℕ} (hf' : IntegrableOn f (Icc x y)) :
  IntegrableOn (summatory a k * f) (Icc x y) := by
  let b := ∑ i ∈ Finset.Icc k ⌈y⌉₊, ‖a i‖
  have hsmul : IntegrableOn (b • f) (Icc x y) := Integrable.smul b hf'
  refine hsmul.integrable.mono ?_ ?_
  · exact measurable_summatory.aestronglyMeasurable.mul hf'.1
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall (fun z hz => ?_)
    rw [Pi.mul_apply, norm_mul, Pi.smul_apply, norm_smul]
    refine mul_le_mul_of_nonneg_right ((abs_summatory_bound _ _ ⌈y⌉₊ ?_).trans ?_)
      (norm_nonneg _)
    · exact hz.2.trans (Nat.le_ceil y)
    · rw [Real.norm_eq_abs]
      exact le_abs_self b

theorem partial_summation {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (f f' : ℝ → 𝕜)
    {k : ℕ} {x : ℝ} (hk : k ≠ 0)
    (hf : ∀ i ∈ Icc (k : ℝ) x, HasDerivAt f (f' i) i)
    (hf' : IntegrableOn f' (Icc k x)) :
  summatory (fun n ↦ a n * f n) k x =
    summatory a k x * f x - ∫ t in Icc (k : ℝ) x, summatory a k t * f' t := by
  by_cases h : x < k
  · rw [Icc_eq_empty_of_lt h, Measure.restrict_empty, integral_zero_measure, sub_zero,
      summatory_eq_of_lt_one (a := fun n ↦ a n * f n) hk h,
      summatory_eq_of_lt_one (a := a) hk h, zero_mul]
  · have hle : (k : ℝ) ≤ x := le_of_not_gt h
    have hx : k ≤ ⌊x⌋₊ := by rwa [Nat.le_floor_iff' hk]
    let c : ℕ → 𝕜 := fun n => if k ≤ n then a n else 0
    have hderiv_eq : f' =ᵐ[volume.restrict (Set.Icc (k : ℝ) x)] deriv f := by
      change ∀ᵐ t ∂(volume.restrict (Set.Icc (k : ℝ) x)), f' t = deriv f t
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall ?_
      intro t ht
      exact (hf t ht).deriv.symm
    have habel := sum_mul_eq_sub_sub_integral_mul (c := c) (f := f)
      (show 0 ≤ (k : ℝ) by exact_mod_cast Nat.zero_le k) hle
      (fun t ht => (hf t ht).differentiableAt) (hf'.congr_fun_ae hderiv_eq)
    rw [Nat.floor_natCast] at habel
    have hc_partial : ∀ t : ℝ, (∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i) = summatory a k t := by
      intro t
      calc
        ∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i = ∑ i ∈ Finset.Icc k ⌊t⌋₊, c i := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro i hi
            simp only [Finset.mem_Icc] at hi ⊢
            exact ⟨Nat.zero_le _, hi.2⟩
          · intro i hi0 hi
            have hi0' := Finset.mem_Icc.mp hi0
            have hki : ¬ k ≤ i := by
              intro hk
              exact hi (Finset.mem_Icc.mpr ⟨hk, hi0'.2⟩)
            simp [c, hki]
        _ = ∑ i ∈ Finset.Icc k ⌊t⌋₊, a i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hk : k ≤ i := (Finset.mem_Icc.mp hi).1
          simp [c, hk]
        _ = summatory a k t := by rw [summatory]
    have hsum :
        ∑ n ∈ Finset.Icc k ⌊x⌋₊, a n * f n = f k * c k + ∑ n ∈ Finset.Ioc k ⌊x⌋₊, f n * c n := by
      rw [show Finset.Icc k ⌊x⌋₊ = (Finset.Ioc k ⌊x⌋₊).cons k Finset.left_notMem_Ioc by
        simpa using (Finset.Icc_eq_cons_Ioc hx)]
      rw [Finset.sum_cons]
      have htail :
          ∑ n ∈ Finset.Ioc k ⌊x⌋₊, a n * f n =
            ∑ n ∈ Finset.Ioc k ⌊x⌋₊, if k ≤ n then a n * f n else 0 := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        have hk : k ≤ n := (Finset.mem_Ioc.mp hn).1.le
        simp [hk]
      simp [c, mul_comm, htail]
    have hcongr :
        ∀ᵐ t ∂volume,
          t ∈ Set.Ioc (k : ℝ) x →
            deriv f t * ∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i = summatory a k t * f' t := by
      refine Filter.Eventually.of_forall ?_
      intro t ht
      rw [(hf t ⟨ht.1.le, ht.2⟩).deriv, hc_partial, mul_comm]
    have hIocIcc :
        (∫ t in Set.Ioc (k : ℝ) x, deriv f t * ∑ i ∈ Finset.Icc 0 ⌊t⌋₊, c i) =
          ∫ t in Set.Icc (k : ℝ) x, summatory a k t * f' t := by
      rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc hcongr,
        setIntegral_congr_set Ioc_ae_eq_Icc]
    have hc_k : ∑ i ∈ Finset.Icc 0 k, c i = summatory a k k := by
      simpa using hc_partial (k : ℝ)
    rw [summatory, hsum, habel, hc_partial x, hc_k, summatory_self, hIocIcc]
    simp [c, mul_comm]
    ring

theorem partial_summation_cont {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (f f' : ℝ → 𝕜)
    {k : ℕ} {x : ℝ} (hk : k ≠ 0)
    (hf : ∀ i ∈ Icc (k : ℝ) x, HasDerivAt f (f' i) i)
    (hf' : ContinuousOn f' (Icc k x)) :
  summatory (fun n ↦ a n * f n) k x =
    summatory a k x * f x - ∫ t in Icc (k : ℝ) x, summatory a k t * f' t := by
  exact partial_summation _ _ _ hk hf hf'.integrableOn_Icc

theorem partial_summation_cont' {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜)
    (f f' : ℝ → 𝕜) {k : ℕ} (hk : k ≠ 0)
    (hf : ∀ i ∈ Ici (k : ℝ), HasDerivAt f (f' i) i)
    (hf' : ContinuousOn f' (Ici k)) (x : ℝ) :
  summatory (fun n ↦ a n * f n) k x =
    summatory a k x * f x - ∫ t in Icc (k : ℝ) x, summatory a k t * f' t := by
  exact partial_summation_cont _ _ _ hk (fun i hi => hf i hi.1) (hf'.mono Icc_subset_Ici_self)

lemma fract_mul_integrable {f : ℝ → ℝ} (s : Set ℝ)
  (hf' : IntegrableOn f s) :
  IntegrableOn (Int.fract * f) s := by
  refine Integrable.mono hf' ?_ (Filter.Eventually.of_forall ?_)
  · exact measurable_fract.aestronglyMeasurable.mul hf'.1
  · intro x
    simp only [norm_mul, Pi.mul_apply, norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

lemma is_O_with_one_fract_mul (f : ℝ → ℝ) :
  Asymptotics.IsBigOWith 1 atTop (fun (x : ℝ) ↦ Int.fract x * f x) f := by
  apply Asymptotics.IsBigOWith.of_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [one_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one x).le

lemma summatory_log_aux {x : ℝ} (hx : 1 ≤ x) :
  summatory (fun i ↦ log i) 1 x - (x * log x - x) =
    1 + ((∫ t in 1..x, Int.fract t * t⁻¹) - Int.fract x * log x) := by
  rw [intervalIntegral.integral_of_le hx]
  have diff : ∀ i ∈ Ici (1 : ℝ), HasDerivAt log (i⁻¹) i := by
    intro i hi
    exact Real.hasDerivAt_log (show i ≠ 0 by exact (zero_lt_one.trans_le hi).ne')
  have cont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Ici 1) := by
    refine ContinuousOn.inv₀ (f := fun x : ℝ ↦ x) (s := Ici 1) continuousOn_id ?_
    intro x hx
    exact (zero_lt_one.trans_le hx).ne'
  have ps := partial_summation_cont' (fun _ ↦ (1 : ℝ)) _ _ one_ne_zero
    (by exact_mod_cast diff) (by exact_mod_cast cont) x
  simp only [one_mul] at ps
  simp only [ps, integral_Icc_eq_integral_Ioc]
  clear ps
  rw [summatory_const_one, cast_floor_eq_cast_int_floor (zero_le_one.trans hx),
    ← Int.self_sub_fract, sub_mul, sub_sub (x * log x), sub_sub_sub_cancel_left,
    sub_eq_iff_eq_add, add_assoc, ← sub_eq_iff_eq_add', ← add_assoc, sub_add_cancel, Nat.cast_one,
    ← integral_add]
  · have hEqOn :
        EqOn (fun _ : ℝ ↦ (1 : ℝ))
          (fun y : ℝ ↦ Int.fract y * y⁻¹ + summatory (fun _ ↦ (1 : ℝ)) 1 y * y⁻¹) (Ioc 1 x) := by
      intro y hy
      have hy' : 0 < y := zero_lt_one.trans hy.1
      have hs : summatory (fun _ ↦ (1 : ℝ)) 1 y = (⌊y⌋ : ℝ) := by
        simpa [cast_floor_eq_cast_int_floor hy'.le] using (summatory_const_one (x := y))
      dsimp
      rw [hs]
      have hyinv : y * y⁻¹ = (1 : ℝ) := by
        field_simp [hy'.ne']
      calc
        (1 : ℝ) = y * y⁻¹ := by simpa using hyinv.symm
        _ = (Int.fract y + (⌊y⌋ : ℝ)) * y⁻¹ := by
          rw [Int.fract_add_floor]
        _ = Int.fract y * y⁻¹ + (⌊y⌋ : ℝ) * y⁻¹ := by ring
    rw [← integral_one, intervalIntegral.integral_of_le hx,
      setIntegral_congr_fun measurableSet_Ioc hEqOn]
  · refine fract_mul_integrable _ ?_
    exact (cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact
      (partial_summation_integrable _ ((cont.mono Icc_subset_Ici_self).integrableOn_Icc)).mono_set
        Ioc_subset_Icc_self

lemma is_o_const_of_tendsto_at_top (f : ℝ → ℝ) (l : Filter ℝ) (h : Tendsto f l atTop)
    (c : ℝ) :
  Asymptotics.IsLittleO l (fun _ : ℝ ↦ c) f := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hbound : ∀ᶠ x : ℝ in atTop, ‖c‖ ≤ ε * ‖x‖ := by
    filter_upwards [eventually_ge_atTop (‖c‖ * ε⁻¹), eventually_ge_atTop (0 : ℝ)] with x hx₁ hx₂
    rw [norm_of_nonneg hx₂]
    calc
      ‖c‖ = ε * (‖c‖ * ε⁻¹) := by
        field_simp [hε.ne']
      _ ≤ ε * x := mul_le_mul_of_nonneg_left hx₁ hε.le
  exact h.eventually hbound

lemma is_o_one_log (c : ℝ) : Asymptotics.IsLittleO atTop (fun _ : ℝ ↦ c) log := by
  exact is_o_const_of_tendsto_at_top _ _ Real.tendsto_log_atTop _

lemma summatory_log {c : ℝ} (hc : 2 < c) :
  Asymptotics.IsBigOWith c atTop
    (fun x ↦ summatory (fun i ↦ log i) 1 x - (x * log x - x))
    (fun x ↦ log x) := by
  have f₁ : Asymptotics.IsBigOWith 1 atTop (fun x : ℝ ↦ Int.fract x * log x) log :=
    is_O_with_one_fract_mul _
  have f₂ : Asymptotics.IsLittleO atTop (fun x : ℝ ↦ (1 : ℝ)) log := is_o_one_log _
  have f₃ : Asymptotics.IsBigOWith 1 atTop (fun x : ℝ ↦ ∫ t in 1..x, Int.fract t * t⁻¹) log := by
    simp only [Asymptotics.isBigOWith_iff, eventually_atTop, one_mul]
    refine ⟨1, ?_⟩
    intro x hx
    rw [norm_of_nonneg (Real.log_nonneg hx), norm_of_nonneg, ← div_one x,
      ← integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx), div_one]
    · have h₁ : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 1 x := by
        simpa [one_div] using
          (intervalIntegral.intervalIntegrable_one_div (μ := volume)
            (fun y hy => by
              rw [uIcc_of_le hx] at hy
              exact (zero_lt_one.trans_le hy.1).ne')
            continuousOn_id)
      have hInvOn : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Icc 1 x) := by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hx]
        exact h₁
      have hfract :
          IntervalIntegrable (fun y : ℝ ↦ Int.fract y * y⁻¹) volume 1 x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
        change IntegrableOn (Int.fract * fun y : ℝ ↦ y⁻¹) (Icc 1 x)
        exact fract_mul_integrable (s := Icc 1 x) hInvOn
      have h₂ : ∀ y ∈ Icc 1 x, Int.fract y * y⁻¹ ≤ y⁻¹ := by
        intro y hy
        refine mul_le_of_le_one_left (inv_nonneg.2 (zero_le_one.trans hy.1)) (Int.fract_lt_one _).le
      exact intervalIntegral.integral_mono_on (μ := volume) hx hfract h₁ h₂
    · refine intervalIntegral.integral_nonneg hx ?_
      intro y hy
      exact mul_nonneg (Int.fract_nonneg _) (inv_nonneg.2 (zero_le_one.trans hy.1))
  refine (f₂.add_isBigOWith (f₃.sub f₁) ?_).congr' rfl ?_ Filter.EventuallyEq.rfl
  · norm_num [hc]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simpa using (summatory_log_aux hx).symm

lemma summatory_mul_floor_eq_summatory_sum_divisors {x y : ℝ}
  (hy : 0 ≤ x) (xy : x ≤ y) (f : ℕ → ℝ) :
  summatory (fun n ↦ f n * ⌊x / n⌋) 1 y =
    summatory (fun n ↦ ∑ i ∈ n.divisors, f i) 1 x := by
  simp_rw [summatory, ← cast_floor_eq_cast_int_floor (div_nonneg hy (Nat.cast_nonneg _)),
    ← summatory_const_one, summatory, Finset.mul_sum, mul_one]
  calc
    ∑ i ∈ Finset.Icc 1 ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 ⌊x / i⌋₊, f i
      = ∑ i ∈ Finset.Icc 1 ⌊y⌋₊,
          ∑ n ∈ (Finset.Icc 1 ⌊x / i⌋₊).image (fun j => i * j), f i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            symm
            refine Finset.sum_image ?_
            intro a ha b hb hab
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            exact Nat.eq_of_mul_eq_mul_left (Nat.succ_le_iff.mp hi1) hab
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ i ∈ n.divisors, f i := by
          refine Finset.sum_comm'
            (t := fun i : ℕ => (Finset.Icc 1 ⌊x / i⌋₊).image fun j : ℕ => i * j)
            (t' := (Finset.Icc 1 ⌊x⌋₊ : Finset ℕ)) (s' := fun n : ℕ => n.divisors)
            (f := fun i (_n : ℕ) => f i) ?_
          intro i n
          constructor
          · rintro ⟨hi, hn⟩
            rw [Finset.mem_image] at hn
            rcases hn with ⟨j, hj, rfl⟩
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjx : (j : ℝ) ≤ x / i := by
              exact
                (Nat.le_floor_iff (div_nonneg hy (Nat.cast_nonneg i))).1
                  ((Finset.mem_Icc.mp hj).2)
            have hxij : ((i * j : ℕ) : ℝ) ≤ x := by
              have hmul : (i : ℝ) * j ≤ (i : ℝ) * (x / i) :=
                mul_le_mul_of_nonneg_left hjx (show 0 ≤ (i : ℝ) by positivity)
              have hdiv : (i : ℝ) * (x / i) = x := by
                field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.succ_le_iff.mp hi1))]
              simpa [Nat.cast_mul, hdiv] using hmul
            have hi_ne : i ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hi1)
            have hj_ne : j ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hj1)
            have hij_ne : i * j ≠ 0 := Nat.mul_ne_zero hi_ne hj_ne
            refine ⟨?_, ?_⟩
            · rw [Nat.mem_divisors]
              exact ⟨dvd_mul_right i j, hij_ne⟩
            · rw [Finset.mem_Icc]
              exact ⟨Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hij_ne),
                (Nat.le_floor_iff hy).2 hxij⟩
          · rintro ⟨hin, hn⟩
            rw [Nat.mem_divisors] at hin
            rcases hin with ⟨⟨j, rfl⟩, hij_ne⟩
            have hi_ne : i ≠ 0 := by
              intro hi0
              exact hij_ne (by simp [hi0])
            have hj_ne : j ≠ 0 := by
              intro hj0
              exact hij_ne (by simp [hj0])
            have hi1 : 1 ≤ i := Nat.succ_le_iff.mpr (Nat.pos_iff_ne_zero.mpr hi_ne)
            have hj1 : 1 ≤ j := Nat.succ_le_iff.mpr (Nat.pos_iff_ne_zero.mpr hj_ne)
            have hxij : ((i * j : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hy).1 (Finset.mem_Icc.mp hn).2
            have hix : (i : ℝ) ≤ x := by
              exact
                le_trans
                  (by
                    exact_mod_cast Nat.le_mul_of_pos_right i
                      (Nat.pos_iff_ne_zero.mpr hj_ne))
                  hxij
            have hiy : (i : ℝ) ≤ y := le_trans hix xy
            have hjx : (j : ℝ) ≤ x / i := by
              exact
                (le_div_iff₀ (Nat.cast_pos.2 hi1)).2
                  (by simpa [Nat.cast_mul, mul_comm] using hxij)
            refine ⟨Finset.mem_Icc.mpr ⟨hi1, (Nat.le_floor_iff (hy.trans xy)).2 hiy⟩, ?_⟩
            rw [Finset.mem_image]
            exact ⟨j, Finset.mem_Icc.mpr ⟨hj1,
              (Nat.le_floor_iff (div_nonneg hy (Nat.cast_nonneg i))).2 hjx⟩, rfl⟩

lemma divisor_function_exact_prime_power (r : ℕ) {p : ℕ} (h : p.Prime) :
    ArithmeticFunction.sigma 0 (p ^ r) = r + 1 := by
  simpa using ArithmeticFunction.sigma_zero_apply_prime_pow (i := r) h

lemma von_mangoldt_summatory {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) :
  summatory (fun n ↦ Λ n * ⌊x / n⌋) 1 y = summatory (fun n ↦ Real.log n) 1 x := by
  simpa using
    (summatory_mul_floor_eq_summatory_sum_divisors hx xy (fun n => Λ n)).trans <| by
      simp_rw [ArithmeticFunction.vonMangoldt_sum]

lemma helpful_floor_identity2 {x : ℝ} (hx₁ : 1 ≤ x) (hx₂ : x < 2) :
  ⌊x⌋ - 2 * ⌊x/2⌋ = 1 := by
  have h₁ : ⌊x⌋ = 1 := by
    rw [Int.floor_eq_iff]
    exact ⟨by simpa using hx₁, by simpa [one_add_one_eq_two] using hx₂⟩
  have h₂ : ⌊x / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
    constructor <;> linarith
  rw [h₁, h₂]
  simp

lemma helpful_floor_identity3 {x : ℝ} :
  2 * ⌊x/2⌋ ≤ ⌊x⌋ := by
  have h₄ : (2 * ⌊x / 2⌋ : Int) - 1 < ⌊x⌋ := by
    exact_mod_cast (show (2 : ℝ) * ⌊x / 2⌋ - 1 < ⌊x⌋ by
      linarith [Int.floor_le (x / 2), Int.sub_one_lt_floor x])
  exact Int.sub_one_lt_iff.mp h₄

def chebyshev_error (x : ℝ) : ℝ := by
  exact
    (summatory (fun i ↦ Real.log i) 1 x - (x * log x - x)) -
      2 * (summatory (fun i ↦ Real.log i) 1 (x / 2) - (x / 2 * log (x / 2) - x / 2))

lemma von_mangoldt_floor_sum {x : ℝ} (hx₀ : 0 < x) :
  summatory (fun n ↦ Λ n * (⌊x / n⌋ - 2 * ⌊x / n / 2⌋)) 1 x =
    Real.log 2 * x + chebyshev_error x := by
  have hhalf :
      summatory (fun n ↦ Λ n * ⌊x / n / 2⌋) 1 x =
        summatory (fun n ↦ Real.log n) 1 (x / 2) := by
    rw [show summatory (fun n ↦ Λ n * ⌊x / n / 2⌋) 1 x =
        summatory (fun n ↦ Λ n * ⌊(x / 2) / n⌋) 1 x by
          rw [summatory]
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [div_right_comm]]
    exact von_mangoldt_summatory (div_nonneg hx₀.le zero_le_two) (half_le_self hx₀.le)
  have hx2 : (2 : ℝ) * (x / 2) = x := by
    simpa using (mul_div_cancel₀ x two_ne_zero)
  calc
    summatory (fun n ↦ Λ n * (⌊x / n⌋ - 2 * ⌊x / n / 2⌋)) 1 x
      = summatory (fun n ↦ Λ n * ⌊x / n⌋) 1 x -
          2 * summatory (fun n ↦ Λ n * ⌊x / n / 2⌋) 1 x := by
            rw [summatory, summatory, summatory, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
    _ = summatory (fun n ↦ Real.log n) 1 x - 2 * summatory (fun n ↦ Real.log n) 1 (x / 2) := by
          rw [von_mangoldt_summatory hx₀.le le_rfl, hhalf]
    _ = Real.log 2 * x + chebyshev_error x := by
          rw [chebyshev_error, mul_sub, Real.log_div hx₀.ne' two_ne_zero, mul_sub, hx2]
          ring

lemma chebyshev_second_nonneg : 0 ≤ chebyshev_second := by
  intro x
  exact Chebyshev.psi_nonneg x

lemma chebyshev_second_eq_summatory : chebyshev_second = summatory Λ 1 := by
  ext x
  change Chebyshev.psi x = summatory (⇑Λ) 1 x
  rw [Chebyshev.psi_eq_sum_Icc, summatory]
  rw [Icc_eq_insert_Icc_succ (Nat.zero_le _), Finset.sum_insert]
  · simp
  · simp

lemma chebyshev_upper_aux {x : ℝ} (hx : 0 < x) :
  chebyshev_second x - chebyshev_second (x / 2) - Real.log 2 * x ≤ chebyshev_error x := by
  rw [sub_le_iff_le_add', ← von_mangoldt_floor_sum hx, chebyshev_second_eq_summatory, summatory]
  have hs : Finset.Icc 1 ⌊x / 2⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (half_le_self hx.le))
  rw [summatory, ← Finset.sum_sdiff hs, add_sub_cancel_right]
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_)
  · simp_rw [Finset.mem_sdiff, Finset.mem_Icc, and_imp, not_and, not_le, Nat.le_floor_iff hx.le,
      Nat.floor_lt (div_nonneg hx.le zero_le_two), Nat.succ_le_iff]
    intro i hi₁ hi₂ hi₃
    replace hi₃ := hi₃ hi₁
    have hge1 : 1 ≤ x / i := by
      refine (one_le_div₀ ?_).2 hi₂
      exact_mod_cast hi₁
    have hlt2 : x / i < 2 := by
      have hi_pos : (0 : ℝ) < i := by
        exact_mod_cast hi₁
      have hmul : x < 2 * i := by
        linarith
      exact (div_lt_iff₀ hi_pos).2 (by simpa [mul_comm] using hmul)
    have hEq : (↑⌊x / ↑i⌋ - 2 * ↑⌊x / ↑i / 2⌋ : ℝ) = 1 := by
      exact_mod_cast (helpful_floor_identity2 (x := x / i) hge1 hlt2)
    rw [hEq, mul_one]
  · intro i _ _
    have hcoeff' : (2 : ℝ) * ↑⌊x / ↑i / 2⌋ ≤ ↑⌊x / ↑i⌋ := by
      exact_mod_cast (helpful_floor_identity3 (x := x / i))
    have hcoeff : 0 ≤ (↑⌊x / ↑i⌋ - 2 * ↑⌊x / ↑i / 2⌋ : ℝ) := by
      linarith
    simpa [mul_sub, mul_assoc, mul_left_comm, mul_comm] using
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hcoeff)

lemma chebyshev_error_O :
  Asymptotics.IsBigO atTop chebyshev_error log := by
  have h23 : (2 : ℝ) < 3 := by norm_num
  refine (summatory_log h23).isBigO.sub ?_
  refine (((summatory_log h23).isBigO.comp_tendsto
    (tendsto_id.atTop_div_const zero_lt_two)).const_mul_left 2).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hxhalf : 1 ≤ x / 2 := by linarith
  have hxlog : log (x / 2) ≤ log x := log_le_log_of_le (by linarith) (by linarith)
  simpa [Function.comp_apply, one_mul, norm_of_nonneg (log_nonneg hxhalf),
    norm_of_nonneg (log_nonneg (one_le_two.trans hx))] using hxlog

lemma chebyshev_trivial_upper_nat (n : ℕ) :
  chebyshev_second n ≤ n * Real.log n := by
  rw [chebyshev_second_eq_summatory, summatory_nat, ← nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ (Real.log n) ?_).trans ?_
  · intro i hi
    apply von_mangoldt_upper.trans
    simp only [Finset.mem_Icc] at hi
    exact log_le_log_of_le (by exact_mod_cast hi.1) (by exact_mod_cast hi.2)
  · simp

lemma chebyshev_trivial_upper {x : ℝ} (hx : 1 ≤ x) :
  chebyshev_second x ≤ x * log x := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rw [chebyshev_second_eq_summatory, summatory_eq_floor, ← chebyshev_second_eq_summatory]
  refine (chebyshev_trivial_upper_nat _).trans ?_
  refine mul_le_mul (Nat.floor_le hx₀.le)
    ?_ (log_nonneg (by
      have : (1 : ℝ) ≤ ⌊x⌋₊ := by
        exact_mod_cast (Nat.one_le_floor_iff x).2 hx
      exact this)) hx₀.le
  · exact log_le_log_of_le (by
      have hfloorpos : 0 < (⌊x⌋₊ : ℝ) := by
        exact_mod_cast (Nat.floor_pos.mpr hx)
      exact hfloorpos) (Nat.floor_le hx₀.le)

lemma chebyshev_upper_inductive {c : ℝ} (hc : Real.log 2 < c) :
  ∃ C, 1 ≤ C ∧ ∀ x : ℕ, chebyshev_second x ≤ 2 * c * x + C * log C := by
  have h₁ := (chebyshev_error_O.trans_isLittleO isLittleO_log_id_atTop).bound (sub_pos_of_lt hc)
  obtain ⟨C₀, hC₀⟩ := Filter.eventually_atTop.mp h₁
  let C : ℝ := max 1 C₀
  refine ⟨C, le_max_left _ _, ?_⟩
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : (n : ℝ) ≤ C
  · rw [chebyshev_second_eq_summatory]
    refine
      (summatory_monotone_of_nonneg _ _ (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) hn).trans
        ?_
    rw [← chebyshev_second_eq_summatory]
    refine (chebyshev_trivial_upper (le_max_left _ _)).trans ?_
    refine le_add_of_nonneg_left (mul_nonneg ?_ (Nat.cast_nonneg _))
    exact mul_nonneg zero_le_two ((Real.log_nonneg one_le_two).trans hc.le)
  · have hn : C < n := lt_of_not_ge hn
    have hn' : 0 < n := by
      refine Nat.succ_le_iff.mp ?_
      exact Nat.one_le_cast.mp ((le_max_left _ _).trans hn.le)
    have h₁ := chebyshev_upper_aux (Nat.cast_pos.mpr hn')
    rw [sub_sub, sub_le_iff_le_add] at h₁
    apply h₁.trans
    rw [chebyshev_second_eq_summatory, summatory_eq_floor, ← Nat.cast_two,
      Nat.floor_div_eq_div, Nat.cast_two, ← add_assoc]
    have h₃ := hC₀ (n : ℝ) ((le_max_right _ _).trans hn.le)
    rw [Real.norm_eq_abs] at h₃
    replace h₃ := le_of_abs_le h₃
    have h₂ := ih (n / 2) (Nat.div_lt_self hn' one_lt_two)
    rw [← chebyshev_second_eq_summatory]
    have hsum :
        chebyshev_error (n : ℝ) + chebyshev_second (n / 2 : ℕ) + Real.log 2 * (n : ℝ) ≤
          (c - Real.log 2) * ‖(n : ℝ)‖ + (2 * c * (n / 2 : ℕ) + C * log C) +
            Real.log 2 * (n : ℝ) := by
      simpa [add_assoc, add_left_comm, add_comm] using
        add_le_add_right (add_le_add h₃ h₂) (Real.log 2 * (n : ℝ))
    refine hsum.trans ?_
    have hc0 : 0 ≤ c := (Real.log_nonneg one_le_two).trans hc.le
    have hdiv : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    nlinarith

lemma chebyshev_upper_real {c : ℝ} (hc : 2 * Real.log 2 < c) :
  ∃ C, 1 ≤ C ∧
    Asymptotics.IsBigOWith 1 atTop chebyshev_second (fun x ↦ c * x + C * log C) := by
  have hc' : Real.log 2 < c / 2 := by
    nlinarith
  obtain ⟨C, hC₁, hC⟩ := chebyshev_upper_inductive hc'
  refine ⟨C, hC₁, ?_⟩
  apply Asymptotics.IsBigOWith.of_bound
  rw [eventually_atTop]
  refine ⟨0, ?_⟩
  intro x hx
  rw [Real.norm_of_nonneg (chebyshev_second_nonneg x), chebyshev_second_eq_summatory,
    summatory_eq_floor, ← chebyshev_second_eq_summatory, one_mul]
  refine (hC ⌊x⌋₊).trans (le_trans ?_ (le_abs_self _))
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 ≤ c := by nlinarith
  have hmul : c * (⌊x⌋₊ : ℝ) ≤ c * x := mul_le_mul_of_nonneg_left hfloor hc0
  have hEq : 2 * (c / 2) * (⌊x⌋₊ : ℝ) = c * (⌊x⌋₊ : ℝ) := by ring
  simpa [hEq, add_assoc, add_left_comm, add_comm] using add_le_add_right hmul (C * log C)

lemma chebyshev_upper_explicit {c : ℝ} (hc : 2 * Real.log 2 < c) :
  Asymptotics.IsBigOWith c atTop chebyshev_second id := by
  let c' : ℝ := Real.log 2 + c / 2
  have hc'₁ : c' < c := by
    dsimp [c']
    nlinarith
  have hc'₂ : 2 * Real.log 2 < c' := by
    dsimp [c']
    nlinarith
  have hc'₀ : 0 ≤ c' := by
    dsimp [c']
    nlinarith [Real.log_nonneg one_le_two, hc]
  obtain ⟨C, hC₁, hC⟩ := chebyshev_upper_real hc'₂
  have hconst : (fun _ : ℝ ↦ C * log C) =o[atTop] id := by
    exact (isLittleO_const_left.2 <| Or.inr tendsto_abs_atTop_atTop)
  have hmain : Asymptotics.IsBigOWith c atTop (fun x ↦ c' * x + C * log C) id := by
    have hc'₁' : ‖c'‖ < c := by
      simpa [Real.norm_of_nonneg hc'₀] using hc'₁
    simpa [c'] using
      (Asymptotics.isBigOWith_const_mul_self c' id atTop).add_isLittleO hconst hc'₁'
  exact (hC.trans hmain zero_le_one).congr_const (one_mul c)

lemma chebyshev_upper : Asymptotics.IsBigO atTop chebyshev_second id := by
  exact (chebyshev_upper_explicit (lt_add_one _)).isBigO

lemma is_O_sum_one_of_summable {f : ℕ → ℝ} (hf : Summable f) :
  Asymptotics.IsBigO atTop (fun (n : ℕ) ↦ ∑ i ∈ Finset.range n, f i)
    (fun _ ↦ (1 : ℝ)) := by
  simpa using hf.hasSum.tendsto_sum_nat.isBigO_one ℝ

lemma log_le_thing {x : ℝ} (hx : 1 ≤ x) :
  log x ≤ x^(1/2 : ℝ) - x^(-1/2 : ℝ) := by
  set f : ℝ → ℝ := log
  set g : ℝ → ℝ := fun x ↦ x^(1 / 2 : ℝ) - x^(-1 / 2 : ℝ)
  set f' : ℝ → ℝ := Inv.inv
  set g' : ℝ → ℝ := fun x ↦ 1 / 2 * x^(-3 / 2 : ℝ) + 1 / 2 * x^(-1 / 2 : ℝ)
  suffices h : ∀ y ∈ Icc (1 : ℝ) x, f y ≤ g y by
    exact h x ⟨hx, le_rfl⟩
  have f_deriv : ∀ y ∈ Ico (1 : ℝ) x, HasDerivWithinAt f (f' y) (Ici y) y := by
    intro y hy
    exact (hasDerivAt_log (zero_lt_one.trans_le hy.1).ne').hasDerivWithinAt
  have g_deriv : ∀ y ∈ Ico (1 : ℝ) x, HasDerivWithinAt g (g' y) (Ici y) y := by
    intro y hy
    have hy' : 0 < y := zero_lt_one.trans_le hy.1
    change HasDerivWithinAt _ (_ + _) _ _
    rw [add_comm, ← sub_neg_eq_add, neg_mul_eq_neg_mul]
    refine HasDerivWithinAt.sub ?_ ?_
    · have hpow : (2⁻¹ : ℝ) - 1 = -1 / 2 := by norm_num
      simpa [Set.Ici, id, one_mul, hpow] using
        ((hasDerivWithinAt_id y (Set.Ici y)).rpow_const
          (p := (1 / 2 : ℝ)) (Or.inl hy'.ne'))
    · have hpow : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
      have hpow' : (-2⁻¹ : ℝ) - 1 = -3 / 2 := by norm_num
      have hcoef : (-1 / 2 : ℝ) = -2⁻¹ := by norm_num
      have hderiv :=
        ((hasDerivWithinAt_id y (Set.Ici y)).rpow_const
          (p := (-1 / 2 : ℝ)) (Or.inl hy'.ne'))
      simpa [Set.Ici, id, one_mul, hpow, hpow', hcoef, neg_mul, mul_assoc] using hderiv
  have hmain :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := f) (f' := f') (a := 1) (b := x)
      (continuousOn_log.mono fun y hy ↦ (zero_lt_one.trans_le hy.1).ne')
      f_deriv
      (by simp [f])
      ((continuousOn_id.rpow_const (by simp)).sub
        (continuousOn_id.rpow_const fun y hy ↦ Or.inl (zero_lt_one.trans_le hy.1).ne'))
      g_deriv
      (by
        intro y hy
        dsimp [f', g']
        rw [← mul_add, mul_comm, ← div_eq_mul_one_div,
          le_div_iff₀ (show (0 : ℝ) < 2 by norm_num), ← sub_nonneg, ← Real.rpow_neg_one]
        convert sq_nonneg (y^(-1 / 4 : ℝ) - y^(-3 / 4 : ℝ)) using 1
        have hy' : 0 < y := zero_lt_one.trans_le hy.1
        rw [sub_sq, ← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_two,
          ← Real.rpow_mul hy'.le, mul_assoc, ← Real.rpow_add hy', ← Real.rpow_mul hy'.le]
        norm_num
        ring)
  intro y hy
  exact hmain hy

lemma log_div_sq_sub_le {x : ℝ} (hx : 1 < x) :
  log x * ((x⁻¹)^2 / (1 - x⁻¹)) ≤ x^(-3/2 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx' : x ≠ 0 := hx0.ne'
  have hden : 0 < x * (x - 1) := by nlinarith
  have hrewrite : (x⁻¹)^2 / (1 - x⁻¹) = 1 / (x * (x - 1)) := by
    field_simp [hx']
  rw [hrewrite, ← div_eq_mul_one_div]
  rw [div_le_iff₀ hden]
  calc
    log x ≤ x ^ (1 / 2 : ℝ) - x ^ (-1 / 2 : ℝ) := log_le_thing hx.le
    _ = x ^ (-3 / 2 : ℝ) * (x * (x - 1)) := by
      have hx1 : x ^ (-3 / 2 : ℝ) * x = x ^ (-1 / 2 : ℝ) := by
        calc
          x ^ (-3 / 2 : ℝ) * x = x ^ (-3 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hx0 (-3 / 2 : ℝ) 1]; norm_num
      have hx2 : x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) := by
        calc
          x ^ (-1 / 2 : ℝ) * x = x ^ (-1 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0 (-1 / 2 : ℝ) 1]; norm_num
      calc
        x ^ (1 / 2 : ℝ) - x ^ (-1 / 2 : ℝ)
            = x ^ (-1 / 2 : ℝ) * x - x ^ (-1 / 2 : ℝ) := by rw [hx2]
        _ = x ^ (-1 / 2 : ℝ) * (x - 1) := by ring
        _ = (x ^ (-3 / 2 : ℝ) * x) * (x - 1) := by rw [hx1]
        _ = x ^ (-3 / 2 : ℝ) * (x * (x - 1)) := by ring

@[to_additive]
lemma prod_prime_powers' {M : Type*} [CommMonoid M] {x : ℕ} {f : ℕ → M} :
  ∏ n ∈ (Finset.Icc 1 x).filter IsPrimePow, f n =
    ∏ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
      ∏ k ∈ (Finset.Icc 1 x).filter (fun k ↦ p ^ k ≤ x), f (p ^ k) := by
  rw [Finset.prod_sigma', eq_comm]
  refine Finset.prod_bij (fun pk _ ↦ pk.1 ^ pk.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, k⟩ hpk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hpk
    simp only [Finset.mem_filter, Finset.mem_Icc, isPrimePow_nat_iff]
    exact ⟨⟨Nat.one_le_pow _ _ hpk.1.1.1, hpk.2.2⟩, p, k, hpk.1.2, hpk.2.1.1, rfl⟩
  · intro a₁ h₁ a₂ h₂ h
    rcases a₁ with ⟨p₁, k₁⟩
    rcases a₂ with ⟨p₂, k₂⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    have hp : p₁ = p₂ := eq_of_prime_pow_eq (Nat.prime_iff.mp h₁.1.2) (Nat.prime_iff.mp h₂.1.2)
      h₁.2.1.1 h
    subst hp
    have hk : k₁ = k₂ := Nat.pow_right_injective h₂.1.2.two_le h
    subst hk
    rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases (isPrimePow_nat_iff n).1 hn.2 with ⟨p, k, hp, hk, rfl⟩
    have hpkx : p ^ k ≤ x := hn.1.2
    have hpk : p ≤ x := (Nat.le_self_pow hk.ne' p).trans hpkx
    have hkx : k ≤ x := by
      exact (Nat.le_of_lt k.lt_two_pow_self).trans <|
        (Nat.pow_le_pow_left hp.two_le k).trans hpkx
    exact ⟨⟨p, k⟩, by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hp.one_le, hpk⟩, hp⟩, ⟨⟨hk, hkx⟩, hpkx⟩⟩, rfl⟩
  · simp

@[to_additive]
lemma prod_prime_powers {M : Type*} [CommMonoid M] {x : ℝ} {f : ℕ → M} :
  ∏ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f n =
    ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∏ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k ↦ (p ^ k : ℝ) ≤ x), f (p ^ k) := by
  rw [prod_prime_powers']
  refine Finset.prod_congr rfl ?_
  intro p hp
  refine Finset.prod_congr (Finset.filter_congr fun k _ ↦ ?_) fun _ _ ↦ rfl
  rw [Nat.le_floor_iff']
  · simp [Nat.cast_pow]
  · rw [Finset.mem_filter] at hp
    exact pow_ne_zero _ hp.2.ne_zero

lemma sum_prime_powers' {M : Type*} [AddCommMonoid M] {x : ℕ} {f : ℕ → M} :
  ∑ n ∈ (Finset.Icc 1 x).filter IsPrimePow, f n =
    ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 1 x).filter (fun k ↦ p ^ k ≤ x), f (p ^ k) := by
  rw [Finset.sum_sigma', eq_comm]
  refine Finset.sum_bij (fun pk _ ↦ pk.1 ^ pk.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, k⟩ hpk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hpk
    simp only [Finset.mem_filter, Finset.mem_Icc, isPrimePow_nat_iff]
    exact ⟨⟨Nat.one_le_pow _ _ hpk.1.1.1, hpk.2.2⟩, p, k, hpk.1.2, hpk.2.1.1, rfl⟩
  · intro a₁ h₁ a₂ h₂ h
    rcases a₁ with ⟨p₁, k₁⟩
    rcases a₂ with ⟨p₂, k₂⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    have hp : p₁ = p₂ := eq_of_prime_pow_eq (Nat.prime_iff.mp h₁.1.2) (Nat.prime_iff.mp h₂.1.2)
      h₁.2.1.1 h
    subst hp
    have hk : k₁ = k₂ := Nat.pow_right_injective h₂.1.2.two_le h
    subst hk
    rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases (isPrimePow_nat_iff n).1 hn.2 with ⟨p, k, hp, hk, rfl⟩
    have hpkx : p ^ k ≤ x := hn.1.2
    have hpk : p ≤ x := (Nat.le_self_pow hk.ne' p).trans hpkx
    have hkx : k ≤ x := by
      exact (Nat.le_of_lt k.lt_two_pow_self).trans <|
        (Nat.pow_le_pow_left hp.two_le k).trans hpkx
    exact ⟨⟨p, k⟩, by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hp.one_le, hpk⟩, hp⟩, ⟨⟨hk, hkx⟩, hpkx⟩⟩, rfl⟩
  · simp

lemma sum_prime_powers {M : Type*} [AddCommMonoid M] {x : ℝ} {f : ℕ → M} :
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f n =
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun k ↦ (p ^ k : ℝ) ≤ x), f (p ^ k) := by
  rw [sum_prime_powers']
  refine Finset.sum_congr rfl ?_
  intro p hp
  refine Finset.sum_congr (Finset.filter_congr fun k _ ↦ ?_) fun _ _ ↦ rfl
  rw [Nat.le_floor_iff']
  · simp [Nat.cast_pow]
  · rw [Finset.mem_filter] at hp
    exact pow_ne_zero _ hp.2.ne_zero

@[to_additive]
lemma exact_prod_prime_powers {M : Type*} [CommMonoid M] {x : ℝ} {f : ℕ → M} :
  ∏ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f n =
    ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∏ k ∈ (Finset.Icc 1 ⌊log x / Real.log p⌋₊), f (p ^ k) := by
  refine prod_prime_powers.trans (Finset.prod_congr rfl fun p hp ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc] at hp
  rcases hp with ⟨hp₁, hp₂, hpPrime⟩
  have hp2' : (p : ℝ) ≤ x := (Nat.le_floor_iff' hpPrime.ne_zero).1 hp₂
  have hx : 0 < x := zero_lt_one.trans_le ((Nat.one_le_cast.2 hp₁).trans hp2')
  refine Finset.prod_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, Nat.le_floor_iff hx.le, and_assoc,
    and_congr_right fun hk ↦ ?_]
  rw [Nat.le_floor_iff' (Nat.succ_le_iff.1 hk).ne', Real.log_div_log,
    Real.le_logb_iff_rpow_le (by exact_mod_cast hpPrime.one_lt) hx, Real.rpow_natCast,
    and_iff_right_iff_imp]
  intro hk'
  apply le_trans _ hk'
  exact_mod_cast (Nat.lt_pow_self hpPrime.one_lt).le

theorem geom_sum_Ico'_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  {x : α} (hx₀ : 0 ≤ x) (hx₁ : x < 1) {m n : ℕ} (_hmn : m ≤ n) :
  ∑ i ∈ Finset.Ico m n, x ^ i ≤ x ^ m / (1 - x) := by
  exact geom_sum_Ico_le_of_lt_one hx₀ hx₁

lemma abs_von_mangoldt_div_self_sub_log_div_self_le {x : ℝ} :
  |∑ n ∈ Icc 1 (⌊x⌋₊), Λ n / (n : ℝ) -
      ∑ p ∈ filter Nat.Prime (Icc 1 (⌊x⌋₊)), Real.log p / (p : ℝ)| ≤
    ∑ n ∈ Icc 1 (⌊x⌋₊), (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have h₁ : ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) =
      ∑ n ∈ filter IsPrimePow (Icc 1 ⌊x⌋₊), Λ n / (n : ℝ) := by
    symm
    refine Finset.sum_filter_of_ne ?_
    intro n hn hne
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp <| by
      intro hΛ
      exact hne (by simp [hΛ])
  have h₂ : ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Real.log p / (p : ℝ) =
      ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Λ p / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  rw [h₁, h₂, sum_prime_powers, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum ?_
  simp only [Finset.mem_Icc, Nat.cast_pow, and_imp]
  intro p hp₁ hp₂
  split_ifs with hp
  · have hp₃ : (p : ℝ) ≤ x := (Nat.le_floor_iff' hp.ne_zero).1 hp₂
    have hInsert :
        insert 1 (filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 2 ⌊x⌋₊)) =
          filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 1 ⌊x⌋₊) := by
      rw [Icc_eq_insert_Icc_succ (hp₁.trans hp₂), filter_insert, pow_one, if_pos]
      exact hp₃
    have hnotmem : 1 ∉ filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 2 ⌊x⌋₊) := by
      simp
    rw [← hInsert, Finset.sum_insert hnotmem, add_comm, pow_one, pow_one]
    have hcancel :
        (∑ x ∈ filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 2 ⌊x⌋₊), Λ (p ^ x) / (p ^ x : ℝ)) +
            Λ p / (p : ℝ) - Λ p / (p : ℝ) =
          ∑ x ∈ filter (fun k ↦ (p ^ k : ℝ) ≤ x) (Icc 2 ⌊x⌋₊), Λ (p ^ x) / (p ^ x : ℝ) := by
      ring
    rw [hcancel]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans ?_
    · intro i hi hmem
      exact abs_nonneg _
    have hsum :
        (∑ i ∈ Icc 2 ⌊x⌋₊, |Λ (p ^ i) / (p ^ i : ℝ)|) =
          ∑ i ∈ Icc 2 ⌊x⌋₊, Λ p / (p ^ i : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ArithmeticFunction.vonMangoldt_apply_pow
          ((zero_lt_two.trans_le (Finset.mem_Icc.mp hk).1).ne'), abs_div,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_pow, Nat.abs_cast]
    rw [hsum, ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp only [div_eq_mul_inv, ← mul_sum, ← inv_pow]
    refine le_trans ?_ (log_div_sq_sub_le (by exact_mod_cast hp.one_lt))
    rw [show Finset.Icc 2 ⌊x⌋₊ = Finset.Ico 2 (⌊x⌋₊ + 1) by
      ext i
      simp]
    refine mul_le_mul_of_nonneg_left (geom_sum_Ico'_le ?_ ?_ ?_) ?_
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    · exact Nat.succ_le_succ (hp₁.trans hp₂)
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · rw [abs_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma is_O_von_mangoldt_div_self_sub_log_div_self :
  Asymptotics.IsBigO atTop
    (fun x ↦
      ∑ n ∈ Icc 1 (⌊x⌋₊), Λ n * (n : ℝ)⁻¹ -
        ∑ p ∈ filter Nat.Prime (Icc 1 (⌊x⌋₊)), Real.log p * (p : ℝ)⁻¹)
    (fun _ : ℝ ↦ (1 : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ Finset.sum (range (⌊x⌋₊ + 1)) (fun n ↦ (n : ℝ) ^ (-3 / 2 : ℝ))
  have hbound : ∀ x : ℝ,
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) -
          ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Real.log p / (p : ℝ)‖ ≤ ‖g x‖ := by
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine (abs_von_mangoldt_div_self_sub_log_div_self_le (x := x)).trans ?_
    refine le_trans ?_ (le_abs_self _)
    dsimp [g]
    rw [range_eq_Ico]
    exact Finset.sum_mono_set_of_nonneg (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Icc_subset_Icc_left zero_le_one)
  have hbound' : ∀ x : ℝ,
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (n : ℝ)⁻¹ -
          ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Real.log p * (p : ℝ)⁻¹‖ ≤ 1 * ‖g x‖ := by
    intro x
    simpa [g, div_eq_mul_inv, one_mul] using hbound x
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall hbound')).trans ?_
  refine (is_O_sum_one_of_summable ((Real.summable_nat_rpow).2 (by norm_num))).comp_tendsto ?_
  exact (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop

lemma summatory_log_sub :
  Asymptotics.IsBigO atTop
    (fun x ↦
      (∑ n ∈ Icc 1 (⌊x⌋₊), log (n : ℝ)) -
        x * ∑ n ∈ Icc 1 (⌊x⌋₊), Λ n * (n : ℝ)⁻¹)
    (fun x ↦ x) := by
  have hbound : ∀ x : ℝ, 0 ≤ x →
      |(∑ n ∈ Icc 1 ⌊x⌋₊, log (n : ℝ)) - x * ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)| ≤
        ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n := by
    intro x hx
    rw [← summatory, ← von_mangoldt_summatory hx le_rfl, mul_sum, summatory,
      ← Finset.sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [mul_div_left_comm x, abs_sub_comm, ← mul_sub, abs_mul,
      ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg, Int.self_sub_floor, Int.fract_nonneg]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (Int.fract_lt_one _).le
  refine Asymptotics.IsBigO.trans ?_ chebyshev_upper
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [one_mul, norm_eq_abs, chebyshev_second_eq_summatory,
    norm_of_nonneg (summatory_nonneg _ _ _ (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg))]
  exact hbound x hx

lemma is_O_von_mangoldt_div_self :
  Asymptotics.IsBigO atTop
    (fun x : ℝ ↦ ∑ n ∈ Icc 1 (⌊x⌋₊), Λ n * (n : ℝ)⁻¹ - log x)
    (fun _ ↦ (1 : ℝ)) := by
  suffices h :
      Asymptotics.IsBigO atTop
        (fun x : ℝ ↦ x * ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * (n : ℝ)⁻¹ - x * log x)
        (fun x ↦ x) by
    refine ((isBigO_refl (fun x : ℝ ↦ x⁻¹) atTop).mul h).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← mul_sub, inv_mul_cancel_left₀ hx.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [inv_mul_cancel₀ hx.ne']
  refine summatory_log_sub.symm.triangle ?_
  have h₁ := (summatory_log (lt_add_one 2)).isBigO
  refine ((h₁.trans isLittleO_log_id_atTop.isBigO).sub (isBigO_refl _ _)).congr_left ?_
  intro x
  dsimp [summatory]
  ring

lemma prime_summatory_one_eq_prime_summatory_two {M : Type*} [AddCommMonoid M] (a : ℕ → M) :
  prime_summatory a 1 = prime_summatory a 2 := by
  ext x
  rw [prime_summatory, prime_summatory]
  refine (Finset.sum_subset_zero_on_sdiff
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_left one_le_two))
    (fun y hy => ?_) (fun _ _ => rfl)).symm
  rcases Finset.mem_sdiff.mp hy with ⟨hy1, hy2⟩
  rcases Finset.mem_filter.mp hy1 with ⟨hyIcc, hyPrime⟩
  exact False.elim <| hy2 <|
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hyPrime.two_le, (Finset.mem_Icc.mp hyIcc).2⟩, hyPrime⟩

lemma log_reciprocal :
  Asymptotics.IsBigO atTop
    (fun x ↦ prime_summatory (fun p ↦ Real.log p / p) 1 x - log x)
    (fun _ ↦ (1 : ℝ)) := by
  exact is_O_von_mangoldt_div_self_sub_log_div_self.symm.triangle is_O_von_mangoldt_div_self

lemma prime_counting_le_self (x : ℕ) : π x ≤ x := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have :
      (Finset.range (x + 1)).filter Nat.Prime ⊆ Finset.Ioc 0 x := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact Finset.mem_Ioc.mpr ⟨hn.2.pos, Nat.lt_succ_iff.mp hn.1⟩
  exact (Finset.card_le_card this).trans (by simp)

def prime_log_div_sum_error (x : ℝ) : ℝ := by
  exact prime_summatory (fun p ↦ Real.log p * (p : ℝ)⁻¹) 1 x - log x

lemma prime_summatory_log_mul_inv_eq :
  prime_summatory (fun p ↦ Real.log p * (p : ℝ)⁻¹) 2 = log + prime_log_div_sum_error := by
  ext x
  rw [Pi.add_apply, prime_log_div_sum_error, prime_summatory_one_eq_prime_summatory_two]
  ring

lemma is_O_prime_log_div_sum_error :
    Asymptotics.IsBigO atTop prime_log_div_sum_error (fun _ ↦ (1 : ℝ)) := by
  exact log_reciprocal

@[fun_prop] lemma measurable_prime_log_div_sum_error :
  Measurable prime_log_div_sum_error := by
  change Measurable fun x ↦ prime_summatory (fun p ↦ Real.log p * (p : ℝ)⁻¹) 1 x - log x
  simp only [prime_summatory_one_eq_prime_summatory_two, prime_summatory_eq_summatory]
  measurability

def prime_reciprocal_integral : ℝ := by
  exact ∫ x in Ioi 2, prime_log_div_sum_error x * (x * log x ^ 2)⁻¹

lemma my_func_continuous_on : ContinuousOn (fun x ↦ (x * log x ^ 2)⁻¹) (Ioi 1) := by
  refine (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)).inv₀ ?_
  · intro x hx hzero
    rw [hzero] at hx
    norm_num at hx
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    have hx0 : x ≠ 0 := by
      intro hzero
      rw [hzero] at hx'
      norm_num at hx'
    exact mul_ne_zero hx0 (pow_ne_zero 2 (Real.log_pos hx').ne')

lemma integral_inv_self_mul_log_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
  ∫ x in a..b, (x * log x ^ 2)⁻¹ = (log a)⁻¹ - (log b)⁻¹ := by
  have hderiv :
      ∀ y ∈ Set.uIcc a b, HasDerivAt (fun x ↦ - (log x)⁻¹) ((y * log y ^ 2)⁻¹) y := by
    intro y hy
    have hy1 : 1 < y := (lt_min_iff.mpr ⟨ha, hb⟩).trans_le hy.1
    have hrewrite : (y * log y ^ 2)⁻¹ = -((-y⁻¹) / (log y)^2) := by
      rw [neg_div, neg_neg, div_eq_mul_inv, mul_inv]
    rw [hrewrite]
    exact ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos hy1).ne').neg
  have hcont : ContinuousOn (fun x ↦ (x * log x ^ 2)⁻¹) (Set.uIcc a b) := by
    exact my_func_continuous_on.mono fun y hy ↦ (lt_min_iff.mpr ⟨ha, hb⟩).trans_le hy.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable hcont),
    neg_sub_neg]

lemma integral_Ioi_my_func_tendsto_aux {a : ℝ} (ha : 1 < a)
  {ι : Type*} {b : ι → ℝ} {l : Filter ι} (hb : Tendsto b l atTop) :
  Tendsto (fun i ↦ ∫ x in a..b i, (x * log x ^ 2)⁻¹) l (𝓝 (log a)⁻¹) := by
  suffices h :
      Tendsto (fun i ↦ ∫ x in a..b i, (x * log x ^ 2)⁻¹) l (𝓝 ((log a)⁻¹ - 0)) by
    simpa using h
  have hEq :
      ∀ᶠ i in l, ∫ x in a..b i, (x * log x ^ 2)⁻¹ = (log a)⁻¹ - (log (b i))⁻¹ := by
    filter_upwards [hb.eventually (eventually_ge_atTop a)] with i hi
    rw [integral_inv_self_mul_log_sq ha (ha.trans_le hi)]
  rw [tendsto_congr' hEq]
  exact (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hb)).const_sub _

lemma integrable_on_my_func_Ioi {a : ℝ} (ha : 1 < a) :
  IntegrableOn (fun x ↦ (x * log x ^ 2)⁻¹) (Ioi a) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (log a)⁻¹ a (fun x ↦ ?_) tendsto_id ?_
  · by_cases hx : a ≤ x
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      exact my_func_continuous_on.mono fun y hy ↦ ha.trans_le hy.1
    · simp [Set.Ioc_eq_empty_of_le (le_of_not_ge hx)]
  · refine (integral_Ioi_my_func_tendsto_aux ha tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop a] with x hx
    have hax : a ≤ x := le_of_lt hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy' : y ∈ Set.Icc a x := by simpa [Set.uIcc_of_le hax] using hy
    rw [Real.norm_of_nonneg]
    exact inv_nonneg.2 (mul_nonneg (le_trans (by linarith) hy'.1) (sq_nonneg _))

lemma integral_my_func_Ioi {a : ℝ} (ha : 1 < a) :
  ∫ x in Ioi a, (x * log x ^ 2)⁻¹ = (log a)⁻¹ := by
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi a (integrable_on_my_func_Ioi ha) tendsto_id)
    (integral_Ioi_my_func_tendsto_aux ha tendsto_id)

lemma my_func2_continuous_on : ContinuousOn (fun x ↦ (x * log x)⁻¹) (Ioi 1) := by
  refine (continuousOn_id.mul (Real.continuousOn_log.mono ?_)).inv₀ ?_
  · intro x hx hzero
    rw [hzero] at hx
    norm_num at hx
  · intro x hx
    have hx' : 1 < x := by simpa using hx
    have hx0 : x ≠ 0 := by
      intro hzero
      rw [hzero] at hx'
      norm_num at hx'
    exact mul_ne_zero hx0 (Real.log_pos hx').ne'

lemma integral_inv_self_mul_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
  ∫ x in a..b, (x * log x)⁻¹ = log (log b) - log (log a) := by
  have hderiv :
      ∀ y ∈ Set.uIcc a b, HasDerivAt (fun x ↦ log (log x)) ((y * log y)⁻¹) y := by
    intro y hy
    have hy1 : 1 < y := (lt_min_iff.mpr ⟨ha, hb⟩).trans_le hy.1
    rw [mul_inv, ← div_eq_mul_inv]
    exact (Real.hasDerivAt_log (by linarith)).log (Real.log_pos hy1).ne'
  have hcont : ContinuousOn (fun x ↦ (x * log x)⁻¹) (Set.uIcc a b) := by
    exact my_func2_continuous_on.mono fun y hy ↦ (lt_min_iff.mpr ⟨ha, hb⟩).trans_le hy.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable hcont)]

lemma integrable_on_prime_log_div_sum_error :
  IntegrableOn (fun x ↦ prime_log_div_sum_error x * (x * log x ^ 2)⁻¹) (Ici 2) := by
  obtain ⟨c, hcpos, hcO⟩ := is_O_prime_log_div_sum_error.exists_pos
  obtain ⟨k, hk₂, hk : ∀ y, k ≤ y → ‖prime_log_div_sum_error y‖ ≤ c * ‖(1 : ℝ)‖⟩ :=
    (atTop_basis' 2).mem_iff.1 hcO.bound
  have hsplit : Ici (2 : ℝ) = Ico 2 k ∪ Ici k := by
    rw [Ico_union_Ici_eq_Ici hk₂]
  rw [hsplit]
  have hlog : ContinuousOn log (Icc 2 k) := by
    refine Real.continuousOn_log.mono ?_
    intro y hy hy0
    rw [hy0] at hy
    norm_num at hy
  have hlog' : ContinuousOn (fun i : ℝ ↦ (i * log i ^ 2)⁻¹) (Icc 2 k) := by
    refine (continuousOn_id.mul (hlog.pow 2)).inv₀ ?_
    intro y hy
    have hy2 : 2 ≤ y := hy.1
    have hy0 : 0 < y := by linarith
    exact mul_ne_zero hy0.ne' (pow_ne_zero _ (Real.log_pos (by linarith)).ne')
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_congr_set_ae Ico_ae_eq_Icc).2 ?_
    simp only [prime_log_div_sum_error, prime_summatory_one_eq_prime_summatory_two,
      prime_summatory_eq_summatory, sub_mul]
    refine (partial_summation_integrable _ (ContinuousOn.integrableOn_Icc hlog')).sub ?_
    exact (hlog.mul hlog').integrableOn_Icc
  · have hbound :
        ∀ᵐ x : ℝ ∂volume.restrict (Ici k),
          ‖prime_log_div_sum_error x * (x * log x ^ 2)⁻¹‖ ≤ ‖c * (x * log x ^ 2)⁻¹‖ := by
      rw [ae_restrict_iff' measurableSet_Ici]
      filter_upwards with x hx
      rw [norm_mul, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hk _ hx) (norm_nonneg _)).trans ?_
      have hcnorm : c * |(1 : ℝ)| ≤ ‖c‖ := by
        simp [Real.norm_eq_abs, abs_of_pos hcpos]
      exact mul_le_mul_of_nonneg_right hcnorm (norm_nonneg _)
    refine Integrable.mono (g := fun x ↦ c * (x * log x ^ 2)⁻¹) ?_
      (Measurable.aestronglyMeasurable <| by measurability) hbound
    have hbase : IntegrableOn (fun x ↦ (x * log x ^ 2)⁻¹) (Ici k) := by
      refine (integrableOn_congr_set_ae Ioi_ae_eq_Ici).1 ?_
      exact integrable_on_my_func_Ioi (one_lt_two.trans_le hk₂)
    exact hbase.const_mul c

lemma prime_reciprocal_eq {x : ℝ} (hx : 2 ≤ x) :
  prime_summatory (fun p ↦ (p : ℝ)⁻¹) 2 x -
    (log (log x) + (1 - log (Real.log 2) + prime_reciprocal_integral))
    = prime_log_div_sum_error x / log x -
      ∫ t in Ici x, prime_log_div_sum_error t / (t * log t ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ if n.Prime then Real.log n * (n : ℝ)⁻¹ else 0
  let f : ℝ → ℝ := fun x ↦ (log x)⁻¹
  let f' : ℝ → ℝ := fun x ↦ (-x⁻¹) / log x ^ 2
  have hdiff : ∀ i ∈ Ici (2 : ℝ), HasDerivAt f (f' i) i := by
    intro i hi
    rw [show f = fun x ↦ (Real.log x)⁻¹ by rfl, show f' i = (-i⁻¹) / log i ^ 2 by rfl]
    have hi2 : (2 : ℝ) ≤ i := hi
    have hi0 : i ≠ 0 := by linarith
    have hi1 : 1 < i := by linarith
    exact (Real.hasDerivAt_log hi0).inv (ne_of_gt (Real.log_pos hi1))
  have hne : ∀ y : ℝ, y ∈ Ici (2 : ℝ) → y ≠ 0 := by
    intro y hy hy0
    rw [hy0] at hy
    norm_num at hy
  have hcont : ContinuousOn f' (Ici (2 : ℝ)) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuousOn_inv₀.mono hne).neg
    · exact (Real.continuousOn_log.mono hne).pow _
    · intro y hy
      exact pow_ne_zero _ (Real.log_pos (one_lt_two.trans_le hy)).ne'
  have hps := partial_summation_cont' a f f' two_ne_zero hdiff hcont x
  rw [sub_eq_iff_eq_add]
  convert hps using 1
  · rw [prime_summatory_eq_summatory]
    refine Finset.sum_congr rfl ?_
    intro y hy
    by_cases hpy : y.Prime
    · have hy1 : (1 : ℝ) < y := by
        rw [Nat.one_lt_cast, ← Nat.succ_le_iff]
        exact (Finset.mem_Icc.mp hy).1
      simp [a, f, hpy]
      field_simp [(show (y : ℝ) ≠ 0 by positivity), (Real.log_pos hy1).ne']
    · simp [a, hpy]
  · rw [← prime_summatory_eq_summatory, prime_summatory_log_mul_inv_eq]
    rw [prime_reciprocal_integral]
    simp only [div_eq_mul_inv, Pi.add_apply, add_mul, f', f, neg_mul, mul_neg, integral_neg,
      sub_neg_eq_add, ← mul_inv]
    have h₁ :
        Integrable (fun a ↦ (a * Real.log a)⁻¹)
          (volume.restrict (Icc (((2 : ℕ) : ℝ)) x)) := by
      exact (my_func2_continuous_on.mono fun y hy ↦ one_lt_two.trans_le hy.1).integrableOn_Icc
    have hEq :
        ∫ a in Icc (((2 : ℕ) : ℝ)) x, Real.log a * (a * Real.log a ^ 2)⁻¹ +
            prime_log_div_sum_error a * (a * log a ^ 2)⁻¹ =
          ∫ a in Icc (((2 : ℕ) : ℝ)) x, (a * Real.log a)⁻¹ +
            prime_log_div_sum_error a * (a * log a ^ 2)⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Icc ?_
      intro y hy
      dsimp
      rw [mul_inv, mul_inv, mul_left_comm, ← div_eq_mul_inv, sq, div_self_mul_self']
    have hErrIcc :
        ∫ a in Icc (((2 : ℕ) : ℝ)) x, prime_log_div_sum_error a * (a * log a ^ 2)⁻¹ =
          ∫ a in Ioc (((2 : ℕ) : ℝ)) x, prime_log_div_sum_error a * (a * log a ^ 2)⁻¹ := by
      convert
        (integral_Icc_eq_integral_Ioc
          (f := fun a : ℝ ↦ prime_log_div_sum_error a * (a * log a ^ 2)⁻¹)
          (x := (((2 : ℕ) : ℝ))) (y := x) (μ := volume))
        using 1
    have hErrTail :
        ∫ t in Ici x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ =
          ∫ t in Ioi x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ := by
      convert
        (integral_Ici_eq_integral_Ioi
          (f := fun t : ℝ ↦ prime_log_div_sum_error t * (t * log t ^ 2)⁻¹)
          (x := x) (μ := volume))
        using 1
    have hInvIcc :
        ∫ t in Icc (((2 : ℕ) : ℝ)) x, (t * log t)⁻¹ =
          ∫ t in Ioc (((2 : ℕ) : ℝ)) x, (t * log t)⁻¹ := by
      simpa using
        (integral_Icc_eq_integral_Ioc (f := fun t : ℝ ↦ (t * log t)⁻¹)
          (x := (((2 : ℕ) : ℝ))) (y := x) (μ := volume))
    have hInv :
        ∫ t in Ioc (((2 : ℕ) : ℝ)) x, (t * log t)⁻¹ = log (log x) - log (log 2) := by
      calc
        ∫ t in Ioc (((2 : ℕ) : ℝ)) x, (t * log t)⁻¹ = ∫ t in (2 : ℝ)..x, (t * log t)⁻¹ := by
          symm
          exact intervalIntegral.integral_of_le (f := fun t : ℝ ↦ (t * log t)⁻¹) hx
        _ = log (log x) - log (log 2) := by
          simpa using integral_inv_self_mul_log one_lt_two (one_lt_two.trans_le hx)
    have hUnion :
        ∫ t in Ioi (2 : ℝ), prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ =
          (∫ t in Ioc (2 : ℝ) x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹) +
            ∫ t in Ioi x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ := by
      simpa [Ioc_union_Ioi_eq_Ioi hx, add_assoc] using
        (setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (integrable_on_prime_log_div_sum_error.mono_set
            (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))
          (integrable_on_prime_log_div_sum_error.mono_set <| by
            intro y hy
            exact hx.trans hy.le) :
          ∫ t in Set.Ioc (2 : ℝ) x ∪ Set.Ioi x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹ =
            (∫ t in Set.Ioc (2 : ℝ) x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹) +
              ∫ t in Set.Ioi x, prime_log_div_sum_error t * (t * log t ^ 2)⁻¹)
    rw [mul_inv_cancel₀ (Real.log_pos (one_lt_two.trans_le hx)).ne', hEq,
      integral_add h₁ (integrable_on_prime_log_div_sum_error.mono_set Icc_subset_Ici_self),
      hInvIcc, hInv, hErrIcc, hErrTail, hUnion]
    ring_nf

lemma prime_reciprocal_error :
  Asymptotics.IsBigO atTop (fun x ↦ prime_log_div_sum_error x / log x -
      ∫ t in Ici x, prime_log_div_sum_error t / (t * log t ^ 2)) (fun x ↦ (log x)⁻¹) := by
  simp only [div_eq_mul_inv]
  refine Asymptotics.IsBigO.sub ?_ ?_
  · refine (is_O_prime_log_div_sum_error.mul (isBigO_refl _ _)).trans ?_
    simpa using isBigO_refl (fun x : ℝ ↦ (log x)⁻¹) atTop
  · obtain ⟨c, hc⟩ := is_O_prime_log_div_sum_error.bound
    obtain ⟨k, hk₂, hk : ∀ y, k ≤ y → ‖prime_log_div_sum_error y‖ ≤ c * ‖(1 : ℝ)‖⟩ :=
      (atTop_basis' 2).mem_iff.1 hc
    have hbound :
        ∀ y, k ≤ y → ∀ᵐ x : ℝ ∂volume.restrict (Ici y),
          ‖prime_log_div_sum_error x * (x * log x ^ 2)⁻¹‖ ≤ c * (x * log x ^ 2)⁻¹ := by
      intro y hy
      rw [ae_restrict_iff' measurableSet_Ici]
      filter_upwards with x hx
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (hk _ (hy.trans hx)) (norm_nonneg _)).trans ?_
      rw [norm_eq_abs, abs_one, mul_one, norm_eq_abs, abs_inv, abs_mul, abs_sq, abs_of_nonneg]
      exact zero_le_two.trans (hk₂.trans (hy.trans hx))
    have hI :
        Asymptotics.IsBigO atTop
          (fun y ↦ ∫ x in Ici y, prime_log_div_sum_error x * (x * log x ^ 2)⁻¹)
          (fun y ↦ ∫ x in Ici y, c * (x * log x ^ 2)⁻¹) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [eventually_ge_atTop k] with y hy
      apply (norm_integral_le_integral_norm _).trans
      rw [norm_eq_abs, one_mul]
      refine le_trans ?_ (le_abs_self _)
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
        ?_ (hbound _ hy)
      have hbase : IntegrableOn (fun x ↦ (x * log x ^ 2)⁻¹) (Ici y) := by
        refine (integrableOn_congr_set_ae Ioi_ae_eq_Ici).1 ?_
        exact integrable_on_my_func_Ioi (one_lt_two.trans_le (hk₂.trans hy))
      exact hbase.const_mul c
    have hEq :
        (fun y ↦ ∫ x in Ici y, c * (x * log x ^ 2)⁻¹) =ᶠ[atTop] fun y ↦ c * (log y)⁻¹ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_my_func_Ioi hy]
    exact hI.trans_eventuallyEq hEq |>.trans (Asymptotics.isBigO_const_mul_self c _ _)

def meissel_mertens : ℝ := by
  exact 1 - log (Real.log 2) + prime_reciprocal_integral

lemma prime_reciprocal :
  Asymptotics.IsBigO atTop
    (fun x ↦ prime_summatory (fun p ↦ (p : ℝ)⁻¹) 1 x - (log (log x) + meissel_mertens))
    (fun x ↦ (log x)⁻¹) := by
  refine prime_reciprocal_error.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [prime_summatory_one_eq_prime_summatory_two, meissel_mertens, ← prime_reciprocal_eq hx]

lemma mul_add_one_inv (x : ℝ) (hx₀ : x ≠ 0) (hx₁ : x + 1 ≠ 0) :
  (x * (x + 1))⁻¹ = x⁻¹ - (x + 1)⁻¹ := by
  field_simp [hx₀, hx₁]
  ring

lemma sum_thing_has_sum (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((n + k + 1) * (n + k + 2) : ℝ)⁻¹) ((k + 1 : ℝ)⁻¹) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => inv_nonneg.2 (by positivity))]
  have htel :
      ∀ i : ℕ,
        ((i + k + 1 : ℝ) * (i + k + 2))⁻¹ =
          (↑(i + (k + 1)) : ℝ)⁻¹ - (↑(i + 1 + (k + 1)) : ℝ)⁻¹ := by
    intro i
    simp only [Nat.cast_add_one, Nat.cast_add, add_right_comm (i : ℝ) 1, ← add_assoc]
    convert mul_add_one_inv (i + k + 1) ?_ ?_ using 2
    · norm_num [add_assoc]
    · exact_mod_cast Nat.succ_ne_zero (i + k)
    · exact_mod_cast Nat.succ_ne_zero (i + k + 1)
  simp only [htel, Finset.sum_range_sub', zero_add, Nat.cast_add_one]
  simpa using
    (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (k + 1))).const_sub
      ((k + 1 : ℝ)⁻¹)

lemma sum_thing'_has_sum : HasSum (fun n : ℕ ↦ ((n - 1) * n : ℝ)⁻¹) 1 := by
  refine (hasSum_nat_add_iff' 2).1 ?_
  have hzero :
      (∑ i ∈ Finset.range 2, (((i : ℝ) - 1) * (i : ℝ))⁻¹) = 0 := by
    norm_num [Finset.sum_range_succ]
  rw [hzero]
  norm_num
  have hbase :
      HasSum (fun n : ℕ ↦ ((↑n + ↑0 + 1) * (↑n + ↑0 + 2) : ℝ)⁻¹) 1 := by
    simpa using sum_thing_has_sum 0
  refine HasSum.congr_fun hbase ?_
  intro n
  have hn2 : (↑n + 2 : ℝ) ≠ 0 := by positivity
  have hn1 : (↑n + 2 - 1 : ℝ) ≠ 0 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  field_simp [hn1, hn2, Nat.cast_add]
  ring

lemma sum_thing'''_has_sum {k : ℕ} (hk : 1 ≤ k) :
  HasSum (fun n : ℕ ↦ ((n + k) * (n + k + 1) : ℝ)⁻¹) ((k : ℝ)⁻¹) := by
  convert sum_thing_has_sum (k - 1) using 1
  · ext n
    rw [add_assoc, add_assoc, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel, add_sub, sub_add]
    norm_num [add_assoc]
  · simp [hk]

lemma my_mul_thing' : ∀ {n : ℕ}, (0 : ℝ) ≤ (((n - 1) * n : ℝ)⁻¹) := by
  intro n
  exact inv_nonneg.2 my_mul_thing

lemma is_O_partial_of_bound {f : ℕ → ℝ} (hf : ∀ n, f n ≤ (((n - 1) * n : ℝ)⁻¹))
    (hf' : ∀ n, 0 ≤ f n) :
  ∃ c, Asymptotics.IsBigO atTop (fun x : ℝ ↦ ∑ i ∈ range (⌊x⌋₊ + 1), f i - c)
    (fun x ↦ x⁻¹) := by
  have hf'' : Summable f := (sum_thing'_has_sum.summable).of_nonneg_of_le hf' hf
  refine ⟨tsum f, (Asymptotics.IsBigO.of_bound 2 ?_).symm⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx' : 1 ≤ ⌊x⌋₊ := by
    rwa [Nat.le_floor_iff' one_ne_zero, Nat.cast_one]
  have hx'' : (1 : ℝ) ≤ ⌊x⌋₊ := by simpa
  rw [← Summable.sum_add_tsum_nat_add _ hf'', add_tsub_cancel_left, norm_inv,
    norm_of_nonneg (tsum_nonneg fun i ↦ hf' (i + _)), norm_of_nonneg (zero_le_one.trans hx)]
  transitivity (⌊x⌋₊ : ℝ)⁻¹
  · refine hasSum_le (fun n ↦ ?_) ((summable_nat_add_iff _).2 hf'').hasSum
      (sum_thing'''_has_sum hx')
    have hsub : (↑n : ℝ) + (↑⌊x⌋₊ + 1) - 1 = ↑n + ↑⌊x⌋₊ := by ring
    simpa [Nat.cast_add, Nat.cast_add_one, add_assoc, add_left_comm, add_comm, mul_comm,
      mul_left_comm, mul_assoc, hsub] using hf (n + (⌊x⌋₊ + 1))
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hfloorpos : 0 < (⌊x⌋₊ : ℝ) := zero_lt_one.trans_le hx''
  field_simp [hxpos.ne', hfloorpos.ne']
  nlinarith [Nat.lt_floor_add_one x]

lemma is_O_partial_of_bound' {f : ℕ → ℝ} (hf : ∀ n, f n ≤ (((n - 1) * n : ℝ)⁻¹))
    (hf' : ∀ n, 0 ≤ f n) :
  ∃ c, Asymptotics.IsBigO atTop (fun x : ℝ ↦ ∑ i ∈ Icc 1 ⌊x⌋₊, f i - c)
    (fun x ↦ x⁻¹) := by
  obtain ⟨c, hc⟩ := is_O_partial_of_bound hf hf'
  refine ⟨c, hc.congr_left ?_⟩
  intro x
  have hIco : Finset.Ico 0 (⌊x⌋₊ + 1) = Finset.Icc 0 ⌊x⌋₊ := by
    simpa using (Finset.Ico_succ_right_eq_Icc 0 ⌊x⌋₊)
  rw [Finset.range_eq_Ico, hIco, Icc_eq_insert_Icc_succ (Nat.zero_le _), Finset.sum_insert]
  · have h0 : f 0 = 0 := ((hf' 0).antisymm (by simpa using hf 0)).symm
    simp [h0]
  · simp

lemma log_one_sub_recip {p : ℕ} (hp : 1 < p) :
  |(p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹)| ≤ (((p - 1) * p : ℝ)⁻¹) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hpInv : |(p : ℝ)⁻¹| < 1 := by
    simpa [abs_of_nonneg hp0.le] using (one_div_lt_one_div hp0 zero_lt_one).2 hp1
  have h := Real.abs_log_sub_add_sum_range_le hpInv 1
  have h' :
      |(p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹)| ≤ |(p : ℝ)⁻¹| ^ (1 + 1) / (1 - |(p : ℝ)⁻¹|) := by
    simpa [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, div_one, pow_one]
      using h
  have hrew : |(p : ℝ)⁻¹| ^ (1 + 1) / (1 - |(p : ℝ)⁻¹|) = (((p - 1) * p : ℝ)⁻¹) := by
    rw [abs_inv, abs_of_nonneg hp0.le, pow_two, div_eq_mul_inv]
    field_simp [hp0.ne']
  exact h'.trans_eq hrew

lemma my_func_neg {p : ℕ} (hp : 1 < p) : (p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹) ≤ 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hsub : 0 < 1 - (p : ℝ)⁻¹ := by
    exact sub_pos_of_lt <| by simpa [one_div] using (one_div_lt_one_div hp0 zero_lt_one).2 hp1
  linarith [log_le_sub_one_of_pos hsub]

lemma mertens_third_log_error :
  ∃ c, Asymptotics.IsBigO atTop
    (fun x ↦
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        -((p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹)) - c)
    (fun x : ℝ ↦ x⁻¹) := by
  simp only [Finset.sum_filter]
  refine is_O_partial_of_bound' (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs with h
    · exact neg_le_of_neg_le (neg_le_of_abs_le (log_one_sub_recip h.one_lt))
    · exact my_mul_thing'
  · split_ifs with h
    · rw [neg_nonneg]
      exact my_func_neg h.one_lt
    · rfl

lemma mertens_third_log :
  ∃ c, Asymptotics.IsBigO atTop
    (fun x : ℝ ↦
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        log (1 - (p : ℝ)⁻¹)⁻¹ - (log (log x) + c))
    (fun x : ℝ ↦ (log x)⁻¹) := by
  obtain ⟨c₂, hc₂⟩ := mertens_third_log_error
  have hc₂' : Asymptotics.IsBigO atTop
      (fun x : ℝ ↦
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          -((p : ℝ)⁻¹ + log (1 - (p : ℝ)⁻¹)) - c₂)
      (fun x ↦ (log x)⁻¹) := by
    refine hc₂.trans (isLittleO_log_id_atTop.isBigO.inv_rev ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx i using ((Real.log_pos hx).ne' i).elim
  refine ⟨c₂ + meissel_mertens, (prime_reciprocal.add hc₂').congr_left ?_⟩
  intro x
  simp only [Real.log_inv, Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_add,
    prime_summatory]
  ring

lemma partial_euler_trivial_upper_bound {n : ℕ} : partial_euler_product n ≤ 2 ^ π n := by
  rw [partial_euler_product, prime_counting_eq_card_primes, ← Finset.prod_const]
  have hpos : ∀ i : ℕ, i.Prime → 0 < (1 - (i : ℝ)⁻¹) := fun i hi =>
    sub_pos_of_lt <| by
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi.pos
      simpa using (one_div_lt_one_div hi0 zero_lt_one).2 (by exact_mod_cast hi.one_lt)
  refine Finset.prod_le_prod (fun i hi => (inv_pos.2 (hpos i (Finset.mem_filter.mp hi).2)).le)
    (fun i hi => ?_)
  rcases Finset.mem_filter.mp hi with ⟨_, hip⟩
  have hip0 : (0 : ℝ) < i := by exact_mod_cast hip.pos
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (i : ℝ)⁻¹ := by
    field_simp [hip0.ne']
    nlinarith [show (2 : ℝ) ≤ i by exact_mod_cast hip.two_le]
  have hinv : (1 - (i : ℝ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (hpos _ hip) (by positivity)]
    exact hhalf
  norm_num at hinv ⊢
  exact hinv

lemma mertens_third :
  ∃ c, 0 < c ∧
    Asymptotics.IsBigO atTop (fun x ↦ partial_euler_product ⌊x⌋₊ - c * Real.log x)
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨c, hc⟩ := mertens_third_log
  obtain ⟨k, hk₀, hk⟩ := hc.exists_pos
  refine ⟨Real.exp c, Real.exp_pos _, Asymptotics.IsBigO.of_bound (2 * (k * Real.exp c)) ?_⟩
  filter_upwards [hk.bound, Real.tendsto_log_atTop.eventually (eventually_ge_atTop k)] with x hx hx'
  have hk' : k * (Real.log x)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (hk₀.trans_le hx')]
    simpa using hx'
  rw [norm_eq_abs, norm_inv, Real.norm_of_nonneg (hk₀.le.trans hx')] at hx
  have i := (Real.abs_exp_sub_one_le (hx.trans hk')).trans
    (mul_le_mul_of_nonneg_left hx zero_le_two)
  have hx'' : 0 < Real.log x := hk₀.trans_le hx'
  have hx''' : 0 < Real.exp c * Real.log x := mul_pos (Real.exp_pos _) hx''
  have hp : ∀ p, p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime → 0 < (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact inv_pos.2 (sub_pos_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.2.one_lt)))
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hx'', ← Real.log_prod (fun p h ↦ (hp p h).ne'),
    Real.exp_log (Finset.prod_pos hp), mul_comm, div_sub_one hx'''.ne', abs_div,
    abs_of_nonneg hx'''.le, div_le_iff₀ hx''', mul_assoc, mul_mul_mul_comm,
    inv_mul_cancel₀ hx''.ne', mul_one] at i
  simpa [partial_euler_product, norm_eq_abs, mul_comm, mul_left_comm, mul_assoc] using i

lemma weak_mertens_third_upper :
    Asymptotics.IsBigO atTop (fun x ↦ partial_euler_product ⌊x⌋₊) log := by
  let ⟨c, _, hc⟩ := mertens_third
  exact ((hc.trans (is_o_one_log 1).isBigO).add
    (Asymptotics.isBigO_const_mul_self c _ _)).congr_left (by simp)

lemma weak_mertens_third_lower :
    Asymptotics.IsBigO atTop log (fun x ↦ partial_euler_product ⌊x⌋₊) := by
  obtain ⟨c, hc₀, hc⟩ := mertens_third
  have h := Asymptotics.isBigO_self_const_mul hc₀.ne' log atTop
  have h' := hc.trans_isLittleO ((is_o_one_log 1).trans_isBigO h)
  exact (h.trans h'.right_isBigO_add).congr_right (by simp)

lemma weak_mertens_third_upper_all :
  ∃ c : ℝ, 0 < c ∧
    ∀ x : ℝ, 2 ≤ x → ‖partial_euler_product (⌊x⌋₊)‖ ≤ c * ‖log x‖ := by
  obtain ⟨c, hc₀, hc⟩ := weak_mertens_third_upper.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hc
  obtain ⟨c₁, hc₁⟩ := hc
  refine ⟨max c (2 ^ c₁ / Real.log 2), lt_max_of_lt_left hc₀, fun x hx ↦ ?_⟩
  rcases le_total c₁ x with h | h
  · exact (hc₁ _ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [norm_of_nonneg (zero_le_one.trans partial_euler_trivial_lower_bound),
    norm_of_nonneg (Real.log_nonneg (one_le_two.trans hx))]
  have hpow : (2 : ℝ) ^ π ⌊x⌋₊ ≤ 2 ^ c₁ := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have hpi : (π ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℕ) := by
      exact_mod_cast (prime_counting_le_self ⌊x⌋₊)
    exact le_trans hpi ((Nat.floor_le (zero_le_two.trans hx)).trans h)
  have hupper : 2 ^ c₁ ≤ max c (2 ^ c₁ / Real.log 2) * Real.log x := by
    calc
      2 ^ c₁ = (2 ^ c₁ / Real.log 2) * Real.log 2 := by
        field_simp [(Real.log_pos one_lt_two).ne']
      _ ≤ max c (2 ^ c₁ / Real.log 2) * Real.log x := by
        refine mul_le_mul (le_max_right _ _) (Real.log_le_log zero_lt_two hx)
          (Real.log_nonneg one_le_two) ?_
        exact le_trans (by positivity : 0 ≤ 2 ^ c₁ / Real.log 2) (le_max_right _ _)
  exact (partial_euler_trivial_upper_bound.trans hpow).trans hupper

lemma weak_mertens_third_lower_all :
  ∃ c : ℝ, 0 < c ∧
    ∀ x : ℝ, 1 ≤ x → c * ‖log x‖ ≤ ‖partial_euler_product (⌊x⌋₊)‖ := by
  obtain ⟨c, hc₀, hc⟩ := weak_mertens_third_lower.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hc
  obtain ⟨c₁, hc₁⟩ := hc
  let c' := max c (Real.log c₁)
  have hc' : 0 < c' := lt_max_of_lt_left hc₀
  refine ⟨c'⁻¹, inv_pos.2 hc', fun x hx ↦ ?_⟩
  rcases le_total c₁ x with h | h
  · rw [inv_mul_le_iff₀ hc']
    exact (hc₁ _ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [norm_of_nonneg (Real.log_nonneg hx),
    norm_of_nonneg (zero_le_one.trans partial_euler_trivial_lower_bound)]
  have hlog : Real.log x ≤ c' := by
    exact le_trans (Real.log_le_log (zero_lt_one.trans_le hx) h) (le_max_right _ _)
  have hone : c'⁻¹ * Real.log x ≤ 1 := by
    rw [inv_mul_le_iff₀ hc', mul_one]
    exact hlog
  exact hone.trans (partial_euler_trivial_lower_bound (n := ⌊x⌋₊))

end
/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/MertensEulerProduct448.lean` -/

section
open Asymptotics Filter Finset Real
/-! A sharp-enough consequence of the formalized second Mertens theorem. -/

lemma eventually_prime_reciprocal_sum_le_loglog_add_one :
    ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) ≤
        Real.log (Real.log (N : ℝ)) + meissel_mertens + 1 := by
  obtain ⟨c, hc⟩ := prime_reciprocal.bound
  have hcnat := tendsto_natCast_atTop_atTop.eventually hc
  have hlarge : ∀ᶠ N : ℕ in atTop,
      max 1 |c| ≤ Real.log (N : ℝ) :=
    tendsto_log_coe_at_top.eventually_ge_atTop (max 1 |c|)
  filter_upwards [hcnat, hlarge] with N hN hlog
  have hlogpos : 0 < Real.log (N : ℝ) :=
    zero_lt_one.trans_le ((le_max_left 1 |c|).trans hlog)
  have hnorm_inv : ‖(Real.log (N : ℝ))⁻¹‖ = (Real.log (N : ℝ))⁻¹ :=
    norm_of_nonneg (inv_nonneg.mpr hlogpos.le)
  have hc_le_log : c ≤ Real.log (N : ℝ) :=
    (le_abs_self c).trans ((le_max_right 1 |c|).trans hlog)
  have hmul : c * ‖(Real.log (N : ℝ))⁻¹‖ ≤ 1 := by
    rw [hnorm_inv]
    change c / Real.log (N : ℝ) ≤ 1
    exact (div_le_one hlogpos).2 hc_le_log
  have herr :
      prime_summatory (fun p : ℕ => (p : ℝ)⁻¹) 1 (N : ℝ) -
          (Real.log (Real.log (N : ℝ)) + meissel_mertens) ≤ 1 :=
    (le_norm_self _).trans (hN.trans hmul)
  simpa [prime_summatory] using (sub_le_iff_le_add'.mp herr)

lemma sum_Icc_two_inv_mul_pred_eq {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N,
        (((n : ℝ) * ((n : ℝ) - 1))⁻¹)) = 1 - (N : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hmem : n + 1 ∉ Finset.Icc 2 n := by simp
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext m
        simp
        omega
      rw [hIcc, Finset.sum_insert hmem, ih]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hspos : (0 : ℝ) < n + 1 := by positivity
      push_cast
      field_simp [hnpos.ne', hspos.ne']
      ring

lemma prime_correction_sum_le_one (N : ℕ) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (((p : ℝ) * ((p : ℝ) - 1))⁻¹)) ≤ 1 := by
  classical
  by_cases hN : 2 ≤ N
  · have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ Finset.Icc 2 N := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.two_le, (Finset.mem_Icc.mp hp'.1).2⟩
    calc
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (((p : ℝ) * ((p : ℝ) - 1))⁻¹))
          ≤ ∑ n ∈ Finset.Icc 2 N, (((n : ℝ) * ((n : ℝ) - 1))⁻¹) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
            intro n hn _
            have hn' := Finset.mem_Icc.mp hn
            have hncast : (2 : ℝ) ≤ n := by exact_mod_cast hn'.1
            exact inv_nonneg.mpr
              (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by linarith)))
      _ = 1 - (N : ℝ)⁻¹ := sum_Icc_two_inv_mul_pred_eq hN
      _ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N))
  · have hNle : N ≤ 1 := by omega
    have hempty : (Finset.Icc 1 N).filter Nat.Prime = ∅ := by
      ext p
      constructor
      · intro hp
        have hp' := Finset.mem_filter.mp hp
        have hp2 := hp'.2.two_le
        have hpN := (Finset.mem_Icc.mp hp'.1).2
        omega
      · intro hp
        simp at hp
    simp [hempty]

lemma half_inv_pred_eq (p : ℕ) (hp : Nat.Prime p) :
    (2 * ((p : ℝ) - 1))⁻¹ =
      (1 / 2 : ℝ) * ((p : ℝ)⁻¹ + ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  field_simp [hp0, hp1]
  ring

lemma half_prime_pred_sum_le (N : ℕ) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (2 * ((p : ℝ) - 1))⁻¹) ≤
      (1 / 2 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) + 1 / 2 := by
  calc
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (2 * ((p : ℝ) - 1))⁻¹)
        = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            (1 / 2 : ℝ) *
              ((p : ℝ)⁻¹ + ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact half_inv_pred_eq p (Finset.mem_filter.mp hp).2
    _ = (1 / 2 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) +
        (1 / 2 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) +
        (1 / 2 : ℝ) * 1 := by
          gcongr
          exact prime_correction_sum_le_one N
    _ = (1 / 2 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) + 1 / 2 := by ring

lemma finite_product_one_add_le_exp_sum
    (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ s, 0 ≤ f n) :
    s.prod (fun n => 1 + f n) ≤ Real.exp (s.sum f) := by
  calc
    s.prod (fun n => 1 + f n) ≤ s.prod (fun n => Real.exp (f n)) := by
      exact Finset.prod_le_prod
        (fun n hn => add_nonneg zero_le_one (hf n hn))
        (fun n hn => by simpa [add_comm] using Real.add_one_le_exp (f n))
    _ = Real.exp (s.sum f) := by rw [← Real.exp_sum]

noncomputable def mertensHalfEulerConstant : ℝ :=
  Real.exp (meissel_mertens / 2 + 1)

lemma mertensHalfEulerConstant_pos : 0 < mertensHalfEulerConstant := by
  exact Real.exp_pos _

theorem eventually_prime_half_euler_product_le :
    ∀ᶠ N : ℕ in atTop,
      ((Finset.Icc 1 N).filter Nat.Prime).prod
          (fun p => 1 + (2 * ((p : ℝ) - 1))⁻¹) ≤
        mertensHalfEulerConstant * Real.sqrt (Real.log (N : ℝ)) := by
  filter_upwards [eventually_prime_reciprocal_sum_le_loglog_add_one,
      tendsto_log_coe_at_top.eventually_gt_atTop 0] with N hrec hlogpos
  let S := (Finset.Icc 1 N).filter Nat.Prime
  let w : ℕ → ℝ := fun p => (2 * ((p : ℝ) - 1))⁻¹
  have hw : ∀ p ∈ S, 0 ≤ w p := by
    intro p hp
    have hp' : (1 : ℝ) < p := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
    dsimp [w]
    positivity
  have hsum : S.sum w ≤
      (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) +
        (meissel_mertens / 2 + 1) := by
    have hhalf := half_prime_pred_sum_le N
    dsimp [S, w]
    calc
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (2 * ((p : ℝ) - 1))⁻¹)
          ≤ (1 / 2 : ℝ) *
              (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) + 1 / 2 :=
            hhalf
      _ ≤ (1 / 2 : ℝ) *
              (Real.log (Real.log (N : ℝ)) + meissel_mertens + 1) + 1 / 2 := by
            gcongr
      _ = (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) +
            (meissel_mertens / 2 + 1) := by ring
  have hprod : S.prod (fun p => 1 + w p) ≤ Real.exp (S.sum w) :=
    finite_product_one_add_le_exp_sum S w hw
  have hexp : Real.exp (S.sum w) ≤
      Real.exp ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) +
        (meissel_mertens / 2 + 1)) := Real.exp_le_exp.mpr hsum
  have hsqrt :
      Real.exp ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) =
        Real.sqrt (Real.log (N : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogpos]
    congr 1
    ring
  calc
    ((Finset.Icc 1 N).filter Nat.Prime).prod
        (fun p => 1 + (2 * ((p : ℝ) - 1))⁻¹)
        = S.prod (fun p => 1 + w p) := rfl
    _ ≤ Real.exp (S.sum w) := hprod
    _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) +
        (meissel_mertens / 2 + 1)) := hexp
    _ = mertensHalfEulerConstant * Real.sqrt (Real.log (N : ℝ)) := by
      rw [Real.exp_add, hsqrt]
      simp [mertensHalfEulerConstant, mul_comm]

theorem exists_prime_half_euler_product_threshold :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ((Finset.Icc 1 N).filter Nat.Prime).prod
          (fun p => 1 + (2 * ((p : ℝ) - 1))⁻¹) ≤
        mertensHalfEulerConstant * Real.sqrt (Real.log (N : ℝ)) := by
  exact eventually_atTop.1 eventually_prime_half_euler_product_le

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Prop3ShiftedMean448.lean` -/

namespace Prop3ShiftedMean448

/-- The summatory von Mangoldt function on positive naturals. -/
noncomputable def psiNat (Q : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 Q, ArithmeticFunction.vonMangoldt d

lemma psiNat_eq_chebyshev (Q : ℕ) : psiNat Q = Chebyshev.psi Q := by
  simp [psiNat, Chebyshev.psi]

lemma psiNat_le_linear (Q : ℕ) :
    psiNat Q ≤ (Real.log 4 + 4) * (Q : ℝ) := by
  rw [psiNat_eq_chebyshev]
  simpa using Chebyshev.psi_le_const_mul_self (x := (Q : ℝ)) (by positivity)

lemma Icc_one_eq_Ioc_zero (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n
  simp [Nat.succ_le_iff]

private lemma factorization_eq_zero_of_not_mem_primeFactors {n p : ℕ}
    (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
  rw [← Nat.support_factorization] at hp
  exact Finsupp.notMem_support_iff.mp hp

/-- An explicit elementary majorant for each local Euler factor. -/
noncomputable def localMajorant (p : ℕ) : ℝ :=
  1 + ((1 : ℝ) / 2) / ((p : ℝ) - 1)

/-- A threshold after which the clean second-Mertens consequence controls
the half-Euler product. -/
noncomputable def halfEulerThreshold : ℕ :=
  Classical.choose Erdos448.exists_prime_half_euler_product_threshold

lemma halfEulerThreshold_spec (N : ℕ) (hN : halfEulerThreshold ≤ N) :
    ((Finset.Icc 1 N).filter Nat.Prime).prod
        (fun p => 1 + (2 * ((p : ℝ) - 1))⁻¹) ≤
      Erdos448.mertensHalfEulerConstant *
        Real.sqrt (Real.log (N : ℝ)) := by
  exact (Classical.choose_spec
    Erdos448.exists_prime_half_euler_product_threshold) N hN

lemma localMajorant_nonneg_on_primes {p : ℕ} (hp : p.Prime) :
    0 ≤ localMajorant p := by
  unfold localMajorant
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast hp.one_lt)
  positivity

lemma localMajorant_eq_clean_factor {p : ℕ} (hp : p.Prime) :
    localMajorant p = 1 + (2 * ((p : ℝ) - 1))⁻¹ := by
  unfold localMajorant
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  field_simp [hp1]

lemma primesBelow_succ_eq_filter_Icc (N : ℕ) :
    (N + 1).primesBelow = (Finset.Icc 1 N).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hpN⟩, hp⟩
  · rintro ⟨⟨_hp1, hpN⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hpN, hp⟩

/-- A uniform constant obtained by adjoining the finitely many values below
the asymptotic Mertens threshold. -/
noncomputable def localMajorantUniformConstant : ℝ :=
  Erdos448.mertensHalfEulerConstant +
    ∑ N ∈ Finset.Icc 3 halfEulerThreshold,
      ∏ p ∈ (N + 1).primesBelow, localMajorant p

lemma localMajorantUniformConstant_pos :
    0 < localMajorantUniformConstant := by
  unfold localMajorantUniformConstant
  apply add_pos_of_pos_of_nonneg Erdos448.mertensHalfEulerConstant_pos
  apply Finset.sum_nonneg
  intro N hN
  exact Finset.prod_nonneg fun p hp =>
    localMajorant_nonneg_on_primes (Nat.prime_of_mem_primesBelow hp)

/-- Clean uniform square-root-logarithmic Euler-product bound, deduced only
from `prime_reciprocal` (through `MertensEulerProduct448`) and a finite
initial segment absorbed into the constant. -/
lemma prod_localMajorant_le_sqrt (N : ℕ) (hN : 3 ≤ N) :
    (∏ p ∈ (N + 1).primesBelow, localMajorant p) ≤
      localMajorantUniformConstant * Real.sqrt (Real.log (N : ℝ)) := by
  have hprodNonneg :
      0 ≤ ∏ p ∈ (N + 1).primesBelow, localMajorant p := by
    exact Finset.prod_nonneg fun p hp =>
      localMajorant_nonneg_on_primes (Nat.prime_of_mem_primesBelow hp)
  have hsumNonneg :
      0 ≤ ∑ n ∈ Finset.Icc 3 halfEulerThreshold,
          ∏ p ∈ (n + 1).primesBelow, localMajorant p := by
    apply Finset.sum_nonneg
    intro n hn
    exact Finset.prod_nonneg fun p hp =>
      localMajorant_nonneg_on_primes (Nat.prime_of_mem_primesBelow hp)
  by_cases hlarge : halfEulerThreshold ≤ N
  · have hclean := halfEulerThreshold_spec N hlarge
    have heq :
        (∏ p ∈ (N + 1).primesBelow, localMajorant p) =
          ((Finset.Icc 1 N).filter Nat.Prime).prod
            (fun p => 1 + (2 * ((p : ℝ) - 1))⁻¹) := by
      rw [primesBelow_succ_eq_filter_Icc]
      apply Finset.prod_congr rfl
      intro p hp
      exact localMajorant_eq_clean_factor (Finset.mem_filter.mp hp).2
    rw [heq]
    exact hclean.trans (mul_le_mul_of_nonneg_right
      (by
        unfold localMajorantUniformConstant
        exact le_add_of_nonneg_right hsumNonneg)
      (Real.sqrt_nonneg _))
  · have hmem : N ∈ Finset.Icc 3 halfEulerThreshold :=
      Finset.mem_Icc.mpr ⟨hN, Nat.le_of_lt (Nat.lt_of_not_ge hlarge)⟩
    have hterm :
        (∏ p ∈ (N + 1).primesBelow, localMajorant p) ≤
          ∑ n ∈ Finset.Icc 3 halfEulerThreshold,
            ∏ p ∈ (n + 1).primesBelow, localMajorant p := by
      let F : ℕ → ℝ := fun n =>
        ∏ p ∈ (n + 1).primesBelow, localMajorant p
      change F N ≤ ∑ n ∈ Finset.Icc 3 halfEulerThreshold, F n
      exact Finset.single_le_sum (a := N)
        (fun n hn => by
          dsimp only [F]
          exact Finset.prod_nonneg fun p hp =>
            localMajorant_nonneg_on_primes
              (Nat.prime_of_mem_primesBelow hp)) hmem
    have hsum_le_constant :
        (∑ n ∈ Finset.Icc 3 halfEulerThreshold,
            ∏ p ∈ (n + 1).primesBelow, localMajorant p) ≤
          localMajorantUniformConstant := by
      unfold localMajorantUniformConstant
      exact le_add_of_nonneg_left Erdos448.mertensHalfEulerConstant_pos.le
    have hlogOne : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have hlogThree : (1 : ℝ) ≤ Real.log 3 := by
        linarith [Real.log_three_gt_d9]
      exact hlogThree.trans (Real.log_le_log (by norm_num)
        (by exact_mod_cast hN))
    have hsqrtOne : (1 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hlogOne
    have hconstantNonneg : 0 ≤ localMajorantUniformConstant :=
      localMajorantUniformConstant_pos.le
    exact hterm.trans (hsum_le_constant.trans
      (by nlinarith))

/- The following coarse unshifted wrappers are superseded by the sharper
normalized-tau theorem below. -/
/-
/-- The assembled `2^-omega` mean estimate. -/
theorem halfOmega_partialSum_le (N : ℕ) (hN : 3 ≤ N) :
    HalberstamScratch.partialSum halfOmega N ≤
      (Real.log 4 + 5) * Real.sqrt 6 * (N : ℝ) /
        Real.sqrt (Real.log (N : ℝ)) := by
  have hmean := halfOmega_mean_le_euler_product N (by omega)
  have hprod :
      (∏ p ∈ (N + 1).primesBelow,
          ∑' j : ℕ, halfOmega (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
        ∏ p ∈ (N + 1).primesBelow, localMajorant p := by
    apply Finset.prod_le_prod
    · intro p hp
      exact tsum_nonneg fun j =>
        div_nonneg (halfOmega_nonneg _) (by positivity)
    · intro p hp
      exact halfOmega_localFactor_le (Nat.prime_of_mem_primesBelow hp)
  have hlogPos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoeffNonneg :
      0 ≤ (Real.log 4 + 5) * (N : ℝ) / Real.log (N : ℝ) := by positivity
  calc
    HalberstamScratch.partialSum halfOmega N
        ≤ (Real.log 4 + 5) * (N : ℝ) / Real.log (N : ℝ) *
            ∏ p ∈ (N + 1).primesBelow,
              ∑' j : ℕ, halfOmega (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
          convert hmean using 1 <;> ring
    _ ≤ (Real.log 4 + 5) * (N : ℝ) / Real.log (N : ℝ) *
          ∏ p ∈ (N + 1).primesBelow, localMajorant p :=
      mul_le_mul_of_nonneg_left hprod hcoeffNonneg
    _ ≤ (Real.log 4 + 5) * (N : ℝ) / Real.log (N : ℝ) *
          Real.sqrt (6 * Real.log (N : ℝ)) := by
      gcongr
      exact prod_localMajorant_le_sqrt N hN
    _ = (Real.log 4 + 5) * Real.sqrt 6 * (N : ℝ) /
          Real.sqrt (Real.log (N : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      have hsqrtPos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.2 hlogPos
      have hsqrtSq : Real.sqrt (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) :=
        Real.sq_sqrt hlogPos.le
      field_simp [hlogPos.ne', hsqrtPos.ne']
      nlinarith

/-- Specialized shifted reciprocal-divisor mean.  The explicit auxiliary
weight is the constant function `w(q)=1`. -/
theorem shifted_reciprocal_divisor_mean (q z : ℕ) (hz : 3 ≤ z) :
    (∑ m ∈ Finset.range z,
      1 / ((q * m).divisors.card : ℝ)) ≤
      (Real.log 4 + 5) * Real.sqrt 12 * (z : ℝ) /
        Real.sqrt (Real.log (2 * (z : ℝ))) := by
  have hpoint :
      (∑ m ∈ Finset.range z, 1 / ((q * m).divisors.card : ℝ)) ≤
        HalberstamScratch.partialSum halfOmega z := by
    unfold HalberstamScratch.partialSum
    have hrange : Finset.range z = {0} ∪ Finset.Ico 1 z := by
      ext m
      simp
      omega
    rw [hrange, Finset.sum_union]
    · simp only [Finset.sum_singleton]
      have hzero : 1 / ((q * 0).divisors.card : ℝ) = 0 := by simp
      rw [hzero, zero_add]
      calc
        (∑ m ∈ Finset.Ico 1 z, 1 / ((q * m).divisors.card : ℝ)) ≤
            ∑ m ∈ Finset.Ico 1 z, halfOmega m := by
              apply Finset.sum_le_sum
              intro m hm
              exact shifted_reciprocal_card_divisors_le_halfOmega q m
        _ ≤ ∑ m ∈ Finset.Icc 1 z, halfOmega m := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro m hm
                exact Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩
              · intro m hm hnot
                exact halfOmega_nonneg m
    · simp
  have hmean := halfOmega_partialSum_le z hz
  have hlogzPos : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogTwozPos : 0 < Real.log (2 * (z : ℝ)) := by
    apply Real.log_pos
    have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith
  have hlogCompare : Real.log (2 * (z : ℝ)) ≤ 2 * Real.log (z : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (z : ℝ) ≠ 0)]
    have hlog2_le_logz : Real.log 2 ≤ Real.log (z : ℝ) := by
      gcongr
      exact_mod_cast (show 2 ≤ z by omega)
    linarith
  have hsqrtCompare :
      Real.sqrt (Real.log (2 * (z : ℝ))) ≤
        Real.sqrt 2 * Real.sqrt (Real.log (z : ℝ)) := by
    calc
      Real.sqrt (Real.log (2 * (z : ℝ))) ≤
          Real.sqrt (2 * Real.log (z : ℝ)) := Real.sqrt_le_sqrt hlogCompare
      _ = Real.sqrt 2 * Real.sqrt (Real.log (z : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (∑ m ∈ Finset.range z, 1 / ((q * m).divisors.card : ℝ))
        ≤ HalberstamScratch.partialSum halfOmega z := hpoint
    _ ≤ (Real.log 4 + 5) * Real.sqrt 6 * (z : ℝ) /
          Real.sqrt (Real.log (z : ℝ)) := hmean
    _ ≤ (Real.log 4 + 5) * Real.sqrt 12 * (z : ℝ) /
          Real.sqrt (Real.log (2 * (z : ℝ))) := by
      have hsqrtzPos : 0 < Real.sqrt (Real.log (z : ℝ)) := Real.sqrt_pos.2 hlogzPos
      have hsqrt2Pos : 0 < Real.sqrt (2 : ℝ) := by positivity
      have hsqrtTwozPos : 0 < Real.sqrt (Real.log (2 * (z : ℝ))) :=
        Real.sqrt_pos.2 hlogTwozPos
      have hsqrt12 : Real.sqrt (12 : ℝ) = Real.sqrt 2 * Real.sqrt 6 := by
        rw [show (12 : ℝ) = 2 * 6 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsqrt12]
      rw [div_le_div_iff₀ hsqrtzPos hsqrtTwozPos]
      have hbase : 0 ≤ (Real.log 4 + 5) * Real.sqrt 6 * (z : ℝ) := by positivity
      nlinarith

/-- The strengthened shifted estimate with its multiplicative
divisor-reciprocal weight exposed. -/
theorem shifted_reciprocal_divisor_mean_weighted (q z : ℕ) (hz : 3 ≤ z) :
    (∑ m ∈ Finset.range z,
      1 / ((q * m).divisors.card : ℝ)) ≤
      (Real.log 4 + 5) * Real.sqrt 12 * (z : ℝ) *
        shiftedReciprocalWeight q /
          Real.sqrt (Real.log (2 * (z : ℝ))) := by
  have hpoint :
      (∑ m ∈ Finset.range z, 1 / ((q * m).divisors.card : ℝ)) ≤
        shiftedReciprocalWeight q *
          HalberstamScratch.partialSum halfOmega z := by
    unfold HalberstamScratch.partialSum
    have hrange : Finset.range z = {0} ∪ Finset.Ico 1 z := by
      ext m
      simp
      omega
    rw [hrange, Finset.sum_union]
    · simp only [Finset.sum_singleton]
      have hzero : 1 / ((q * 0).divisors.card : ℝ) = 0 := by simp
      rw [hzero, zero_add]
      calc
        (∑ m ∈ Finset.Ico 1 z, 1 / ((q * m).divisors.card : ℝ)) ≤
            ∑ m ∈ Finset.Ico 1 z,
              shiftedReciprocalWeight q * halfOmega m := by
                apply Finset.sum_le_sum
                intro m hm
                exact shifted_reciprocal_card_divisors_le_weight_mul_halfOmega q m
        _ = shiftedReciprocalWeight q *
              ∑ m ∈ Finset.Ico 1 z, halfOmega m := by
                rw [Finset.mul_sum]
        _ ≤ shiftedReciprocalWeight q *
              ∑ m ∈ Finset.Icc 1 z, halfOmega m := by
                apply mul_le_mul_of_nonneg_left
                · apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro m hm
                    exact Finset.mem_Icc.mpr
                      ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩
                  · intro m hm hnot
                    exact halfOmega_nonneg m
                · exact shiftedReciprocalWeight_nonneg q
    · simp
  have hmean := halfOmega_partialSum_le z hz
  have hlogzPos : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogTwozPos : 0 < Real.log (2 * (z : ℝ)) := by
    apply Real.log_pos
    have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith
  have hlogCompare : Real.log (2 * (z : ℝ)) ≤ 2 * Real.log (z : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (z : ℝ) ≠ 0)]
    have hlog2_le_logz : Real.log 2 ≤ Real.log (z : ℝ) := by
      gcongr
      exact_mod_cast (show 2 ≤ z by omega)
    linarith
  have hsqrtCompare :
      Real.sqrt (Real.log (2 * (z : ℝ))) ≤
        Real.sqrt 2 * Real.sqrt (Real.log (z : ℝ)) := by
    calc
      Real.sqrt (Real.log (2 * (z : ℝ))) ≤
          Real.sqrt (2 * Real.log (z : ℝ)) := Real.sqrt_le_sqrt hlogCompare
      _ = Real.sqrt 2 * Real.sqrt (Real.log (z : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hscaled :
      (Real.log 4 + 5) * Real.sqrt 6 * (z : ℝ) /
          Real.sqrt (Real.log (z : ℝ)) ≤
        (Real.log 4 + 5) * Real.sqrt 12 * (z : ℝ) /
          Real.sqrt (Real.log (2 * (z : ℝ))) := by
    have hsqrtzPos : 0 < Real.sqrt (Real.log (z : ℝ)) := Real.sqrt_pos.2 hlogzPos
    have hsqrtTwozPos : 0 < Real.sqrt (Real.log (2 * (z : ℝ))) :=
      Real.sqrt_pos.2 hlogTwozPos
    have hsqrt12 : Real.sqrt (12 : ℝ) = Real.sqrt 2 * Real.sqrt 6 := by
      rw [show (12 : ℝ) = 2 * 6 by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt12, div_le_div_iff₀ hsqrtzPos hsqrtTwozPos]
    have hbase : 0 ≤ (Real.log 4 + 5) * Real.sqrt 6 * (z : ℝ) := by positivity
    nlinarith
  calc
    (∑ m ∈ Finset.range z, 1 / ((q * m).divisors.card : ℝ))
        ≤ shiftedReciprocalWeight q *
            HalberstamScratch.partialSum halfOmega z := hpoint
    _ ≤ shiftedReciprocalWeight q *
          ((Real.log 4 + 5) * Real.sqrt 6 * (z : ℝ) /
            Real.sqrt (Real.log (z : ℝ))) := by
      exact mul_le_mul_of_nonneg_left hmean (shiftedReciprocalWeight_nonneg q)
    _ ≤ shiftedReciprocalWeight q *
          ((Real.log 4 + 5) * Real.sqrt 12 * (z : ℝ) /
            Real.sqrt (Real.log (2 * (z : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left hscaled (shiftedReciprocalWeight_nonneg q)
    _ = (Real.log 4 + 5) * Real.sqrt 12 * (z : ℝ) *
          shiftedReciprocalWeight q /
            Real.sqrt (Real.log (2 * (z : ℝ))) := by ring

-/
/-! ## Sharper `tau⁻¹`-type weight

The preceding pointwise weight is useful but loses a factor two at every
prime dividing the shift.  The Halberstam--Richert argument itself retains
that factor.  We now package the normalized function
`tau(q) / tau(qm)` and expose the sharper correction.
-/

private lemma card_divisors_eq_prod_of_primeFactors_subset
    {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (hsub : n.primeFactors ⊆ S) :
    n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [Nat.card_divisors hn]
  apply Finset.prod_subset hsub
  intro p hpS hpNot
  rw [factorization_eq_zero_of_not_mem_primeFactors hpNot]
  simp

/-- The shifted divisor counts obey the four-term identity needed for
multiplicativity of `tau(q)/tau(qm)`. -/
lemma card_divisors_shifted_coprime_identity
    {q m n : ℕ} (hq : q ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) :
    (q * m).divisors.card * (q * n).divisors.card =
      q.divisors.card * (q * (m * n)).divisors.card := by
  let U := q.primeFactors ∪ m.primeFactors ∪ n.primeFactors
  have hqm : q * m ≠ 0 := Nat.mul_ne_zero hq hm
  have hqn : q * n ≠ 0 := Nat.mul_ne_zero hq hn
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm hn
  have hqmn : q * (m * n) ≠ 0 := Nat.mul_ne_zero hq hmn0
  have hqsub : q.primeFactors ⊆ U := by
    intro p hp
    simp [U, hp]
  have hqmsub : (q * m).primeFactors ⊆ U := by
    rw [Nat.primeFactors_mul hq hm]
    exact fun p hp => by
      unfold U
      exact Finset.mem_union_left _ hp
  have hqnsub : (q * n).primeFactors ⊆ U := by
    rw [Nat.primeFactors_mul hq hn]
    intro p hp
    unfold U
    rcases Finset.mem_union.mp hp with hpq | hpn
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hpq)))
    · exact Finset.mem_union.mpr (Or.inr hpn)
  have hqmnsub : (q * (m * n)).primeFactors ⊆ U := by
    rw [Nat.primeFactors_mul hq hmn0, Nat.primeFactors_mul hm hn]
    intro p hp
    simpa [U, Finset.union_assoc] using hp
  rw [card_divisors_eq_prod_of_primeFactors_subset hqm U hqmsub,
    card_divisors_eq_prod_of_primeFactors_subset hqn U hqnsub,
    card_divisors_eq_prod_of_primeFactors_subset hq U hqsub,
    card_divisors_eq_prod_of_primeFactors_subset hqmn U hqmnsub]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hpU
  rw [Nat.factorization_mul hq hm, Nat.factorization_mul hq hn,
    Nat.factorization_mul hq hmn0, Nat.factorization_mul hm hn]
  have hzero : m.factorization p = 0 ∨ n.factorization p = 0 := by
    by_cases hpm : p ∈ m.primeFactors
    · right
      apply factorization_eq_zero_of_not_mem_primeFactors
      exact fun hpn => (Finset.disjoint_left.mp hmn.disjoint_primeFactors) hpm hpn
    · exact Or.inl (factorization_eq_zero_of_not_mem_primeFactors hpm)
  rcases hzero with hzero | hzero <;> simp [hzero] <;> ring

/-- The normalized shifted reciprocal divisor function. -/
noncomputable def normalizedTauRatio (q m : ℕ) : ℝ :=
  if q = 0 ∨ m = 0 then 0 else
    (q.divisors.card : ℝ) / ((q * m).divisors.card : ℝ)

@[simp] lemma normalizedTauRatio_zero_right (q : ℕ) :
    normalizedTauRatio q 0 = 0 := by simp [normalizedTauRatio]

lemma normalizedTauRatio_one {q : ℕ} (hq : q ≠ 0) :
    normalizedTauRatio q 1 = 1 := by
  simp [normalizedTauRatio, hq]

lemma normalizedTauRatio_nonneg (q m : ℕ) : 0 ≤ normalizedTauRatio q m := by
  simp only [normalizedTauRatio]
  split_ifs
  · exact le_rfl
  · positivity

lemma normalizedTauRatio_le_one (q m : ℕ) : normalizedTauRatio q m ≤ 1 := by
  simp only [normalizedTauRatio]
  split_ifs with h
  · norm_num
  · push_neg at h
    have hqm : q * m ≠ 0 := Nat.mul_ne_zero h.1 h.2
    have hsub := Nat.divisors_subset_of_dvd hqm (dvd_mul_right q m)
    have hcard : q.divisors.card ≤ (q * m).divisors.card := Finset.card_le_card hsub
    have hden : 0 < ((q * m).divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hqm⟩
    rw [div_le_iff₀ hden]
    have hcardR : (q.divisors.card : ℝ) ≤ ((q * m).divisors.card : ℝ) := by
      exact_mod_cast hcard
    simpa using hcardR

lemma normalizedTauRatio_mul_of_coprime {q m n : ℕ} (hq : q ≠ 0)
    (hmn : m.Coprime n) :
    normalizedTauRatio q (m * n) =
      normalizedTauRatio q m * normalizedTauRatio q n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using hmn
    subst n
    simp [normalizedTauRatio]
  by_cases hn : n = 0
  · subst n
    have hm1 : m = 1 := by simpa [Nat.coprime_comm] using hmn
    subst m
    simp [normalizedTauRatio]
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm hn
  have hqm : q * m ≠ 0 := Nat.mul_ne_zero hq hm
  have hqn : q * n ≠ 0 := Nat.mul_ne_zero hq hn
  have hqmn : q * (m * n) ≠ 0 := Nat.mul_ne_zero hq hmn0
  simp only [normalizedTauRatio, if_neg (not_or_intro hq hmn0),
    if_neg (not_or_intro hq hm), if_neg (not_or_intro hq hn)]
  have hqcard : (q.divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hq⟩
  have hqmcard : ((q * m).divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hqm⟩
  have hqncard : ((q * n).divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hqn⟩
  have hqmncard : ((q * (m * n)).divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hqmn⟩
  field_simp [hqcard, hqmcard, hqncard, hqmncard]
  have hid := card_divisors_shifted_coprime_identity hq hm hn hmn
  norm_cast

lemma normalizedTauRatio_antitone_dvd {q d n : ℕ} (hq : q ≠ 0)
    (hdn : d ∣ n) (hn : n ≠ 0) :
    normalizedTauRatio q n ≤ normalizedTauRatio q d := by
  have hd : d ≠ 0 := by
    intro hd0
    subst d
    exact hn (zero_dvd_iff.mp hdn)
  have hqd : q * d ≠ 0 := Nat.mul_ne_zero hq hd
  have hqn : q * n ≠ 0 := Nat.mul_ne_zero hq hn
  have hmulDvd : q * d ∣ q * n := Nat.mul_dvd_mul_left q hdn
  have hsub := Nat.divisors_subset_of_dvd hqn hmulDvd
  have hcard : (q * d).divisors.card ≤ (q * n).divisors.card :=
    Finset.card_le_card hsub
  simp only [normalizedTauRatio, if_neg (not_or_intro hq hn),
    if_neg (not_or_intro hq hd)]
  have hqnonneg : 0 ≤ (q.divisors.card : ℝ) := by positivity
  have hqdpos : 0 < ((q * d).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hqd⟩
  exact div_le_div₀ hqnonneg le_rfl hqdpos (by exact_mod_cast hcard)

noncomputable def normalizedTauRatioAF (q : ℕ) : ArithmeticFunction ℝ :=
  ⟨normalizedTauRatio q, normalizedTauRatio_zero_right q⟩

lemma normalizedTauRatio_mul_log_le_convolution {q n : ℕ}
    (hq : q ≠ 0) (hn : n ≠ 0) :
    normalizedTauRatio q n * Real.log (n : ℝ) ≤
      (normalizedTauRatioAF q * ArithmeticFunction.vonMangoldt) n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal'
      (fun a b => normalizedTauRatioAF q a * ArithmeticFunction.vonMangoldt b)]
  rw [← ArithmeticFunction.vonMangoldt_sum (n := n), Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro d hd
  have hdvd : n / d ∣ n := by
    exact ⟨d, (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)).symm⟩
  exact mul_le_mul_of_nonneg_right
    (normalizedTauRatio_antitone_dvd hq hdvd hn)
    ArithmeticFunction.vonMangoldt_nonneg

theorem normalizedTauRatio_log_moment_convolution (q N : ℕ) (hq : q ≠ 0) :
    HalberstamScratch.logPartialSum (normalizedTauRatio q) N ≤
      ∑ m ∈ Finset.Icc 1 N, normalizedTauRatio q m * psiNat (N / m) := by
  have hpoint : ∀ n ∈ Finset.Ioc 0 N,
      normalizedTauRatio q n * Real.log (n : ℝ) ≤
        (normalizedTauRatioAF q * ArithmeticFunction.vonMangoldt) n := by
    intro n hn
    exact normalizedTauRatio_mul_log_le_convolution hq
      (Nat.ne_of_gt (Finset.mem_Ioc.mp hn).1)
  calc
    HalberstamScratch.logPartialSum (normalizedTauRatio q) N =
        ∑ n ∈ Finset.Ioc 0 N,
          normalizedTauRatio q n * Real.log (n : ℝ) := by
      rw [HalberstamScratch.logPartialSum, Icc_one_eq_Ioc_zero]
    _ ≤ ∑ n ∈ Finset.Ioc 0 N,
        (normalizedTauRatioAF q * ArithmeticFunction.vonMangoldt) n :=
      Finset.sum_le_sum hpoint
    _ = ∑ m ∈ Finset.Ioc 0 N, normalizedTauRatioAF q m *
        ∑ d ∈ Finset.Ioc 0 (N / m), ArithmeticFunction.vonMangoldt d :=
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
        (normalizedTauRatioAF q) ArithmeticFunction.vonMangoldt N
    _ = ∑ m ∈ Finset.Icc 1 N,
        normalizedTauRatio q m * psiNat (N / m) := by
      rw [Icc_one_eq_Ioc_zero]
      rfl

theorem normalizedTauRatio_mean_le_euler_product
    (q N : ℕ) (hq : q ≠ 0) (hN : 2 ≤ N) :
    HalberstamScratch.partialSum (normalizedTauRatio q) N ≤
      (Real.log 4 + 5) * (N : ℝ) / Real.log (N : ℝ) *
        ∏ p ∈ (N + 1).primesBelow,
          ∑' j : ℕ, normalizedTauRatio q (p ^ j) /
            ((p ^ j : ℕ) : ℝ) := by
  suffices hraw :
      HalberstamScratch.partialSum (normalizedTauRatio q) N ≤
        ((Real.log 4 + 4) + 1) * (N : ℝ) / Real.log (N : ℝ) *
          ∏ p ∈ (N + 1).primesBelow,
            ∑' j : ℕ, normalizedTauRatio q (p ^ j) /
              ((p ^ j : ℕ) : ℝ) by
    convert hraw using 1 <;> ring
  apply HalberstamScratch.halberstam_richert_of_mass_convolution
    (normalizedTauRatio q) (normalizedTauRatio_zero_right q)
    (normalizedTauRatio_one hq)
    (fun {_ _} hcop => normalizedTauRatio_mul_of_coprime hq hcop)
    (normalizedTauRatio_nonneg q)
    (W := psiNat) (K := Real.log 4 + 4) (N := N)
  · intro p hp
    change Summable (fun j : ℕ =>
      ‖normalizedTauRatio q (p ^ j) / ((p ^ j : ℕ) : ℝ)‖)
    apply Summable.of_nonneg_of_le
      (fun j => norm_nonneg _)
      (fun j => ?_)
      (summable_geometric_of_norm_lt_one
        (show ‖((p : ℝ)⁻¹)‖ < 1 by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
    have hpjpos : 0 < (((p ^ j : ℕ) : ℝ)) := by
      exact_mod_cast pow_pos hp.pos j
    rw [Real.norm_of_nonneg
      (div_nonneg (normalizedTauRatio_nonneg q _) hpjpos.le)]
    calc
      normalizedTauRatio q (p ^ j) / (((p ^ j : ℕ) : ℝ))
          ≤ 1 / (((p ^ j : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (normalizedTauRatio_le_one q _) hpjpos.le
      _ = ((p : ℝ)⁻¹) ^ j := by
        norm_num [one_div, inv_pow]
  · positivity
  · exact hN
  · exact normalizedTauRatio_log_moment_convolution q N hq
  · exact psiNat_le_linear

/-- Euler correction attached to a prime dividing the shift. -/
noncomputable def sharpLocalCorrection (p : ℕ) : ℝ :=
  (2 * (p : ℝ)) / (2 * (p : ℝ) - 1)

/-- The genuine divisor-reciprocal type weight: at `p^nu` it is
`(nu+1)⁻¹ (1 + O(1/p))`. -/
noncomputable def sharpShiftedReciprocalWeight (q : ℕ) : ℝ :=
  if q = 0 then 0 else
    (1 / (q.divisors.card : ℝ)) *
      ∏ p ∈ q.primeFactors, sharpLocalCorrection p

lemma sharpLocalCorrection_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ sharpLocalCorrection p := by
  unfold sharpLocalCorrection
  have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : (0 : ℝ) < 2 * p - 1 := by nlinarith
  positivity

lemma one_le_sharpLocalCorrection {p : ℕ} (hp : p.Prime) :
    1 ≤ sharpLocalCorrection p := by
  unfold sharpLocalCorrection
  have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : (0 : ℝ) < 2 * p - 1 := by nlinarith
  rw [le_div_iff₀ hden]
  linarith

lemma sharpShiftedReciprocalWeight_nonneg (q : ℕ) :
    0 ≤ sharpShiftedReciprocalWeight q := by
  simp only [sharpShiftedReciprocalWeight]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp =>
      sharpLocalCorrection_nonneg (Nat.prime_of_mem_primeFactors hp))

lemma sharpShiftedReciprocalWeight_mul_of_coprime {q r : ℕ}
    (hqr : q.Coprime r) :
    sharpShiftedReciprocalWeight (q * r) =
      sharpShiftedReciprocalWeight q * sharpShiftedReciprocalWeight r := by
  by_cases hq : q = 0
  · subst q
    have hr : r = 1 := by simpa using hqr
    subst r
    simp [sharpShiftedReciprocalWeight]
  by_cases hr : r = 0
  · subst r
    have hq1 : q = 1 := by simpa [Nat.coprime_comm] using hqr
    subst q
    simp [sharpShiftedReciprocalWeight]
  simp only [sharpShiftedReciprocalWeight, if_neg hq, if_neg hr,
    if_neg (Nat.mul_ne_zero hq hr)]
  rw [hqr.card_divisors_mul, Nat.cast_mul, Nat.primeFactors_mul hq hr,
    Finset.prod_union hqr.disjoint_primeFactors]
  have hqcard : (q.divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hq⟩
  have hrcard : (r.divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hr⟩
  field_simp [hqcard, hrcard]

lemma sharpShiftedReciprocalWeight_prime_pow_succ {p nu : ℕ} (hp : p.Prime) :
    sharpShiftedReciprocalWeight (p ^ (nu + 1)) =
      sharpLocalCorrection p / (nu + 2 : ℝ) := by
  have hpPow : p ^ (nu + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hpf : (p ^ (nu + 1)).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  have htau : (p ^ (nu + 1)).divisors.card = nu + 2 := by
    rw [← ArithmeticFunction.sigma_zero_apply]
    simpa [Nat.add_assoc] using divisor_function_exact_prime_power (nu + 1) hp
  simp [sharpShiftedReciprocalWeight, hpf, htau, hp.ne_zero]
  ring

lemma normalizedTauRatio_prime_pow_succ_of_not_dvd
    {q p j : ℕ} (hq : q ≠ 0) (hp : p.Prime) (hpd : ¬p ∣ q) :
    normalizedTauRatio q (p ^ (j + 1)) = 1 / (j + 2 : ℝ) := by
  have hcop : q.Coprime (p ^ (j + 1)) :=
    (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right _
  have hpPow : p ^ (j + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hqcard : (q.divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hq⟩
  simp only [normalizedTauRatio, if_neg (not_or_intro hq hpPow)]
  rw [hcop.card_divisors_mul, Nat.cast_mul]
  have htau : (p ^ (j + 1)).divisors.card = j + 2 := by
    rw [← ArithmeticFunction.sigma_zero_apply]
    simpa [Nat.add_assoc] using divisor_function_exact_prime_power (j + 1) hp
  rw [htau]
  field_simp [hqcard]
  push_cast
  norm_num

lemma normalizedTauRatio_localFactor_le {q p : ℕ} (hq : q ≠ 0)
    (hp : p.Prime) :
    (∑' j : ℕ, normalizedTauRatio q (p ^ j) /
        ((p ^ j : ℕ) : ℝ)) ≤
      localMajorant p *
        (if p ∈ q.primeFactors then sharpLocalCorrection p else 1) := by
  by_cases hpq : p ∈ q.primeFactors
  · have h := HalberstamScratch.prime_power_local_mass
      (normalizedTauRatio q) p 1 1 hp
      (normalizedTauRatio_nonneg q) (normalizedTauRatio_one hq)
      (by norm_num) (by norm_num) (by norm_num)
      (fun j => by simpa using normalizedTauRatio_le_one q (p ^ (j + 1)))
    have hbound := h.2
    change (∑' j : ℕ,
        ‖normalizedTauRatio q (p ^ j) / ((p ^ j : ℕ) : ℝ)‖) ≤
          1 + 1 / ((p : ℝ) - 1) at hbound
    calc
      (∑' j : ℕ, normalizedTauRatio q (p ^ j) /
          ((p ^ j : ℕ) : ℝ)) =
        ∑' j : ℕ,
          ‖normalizedTauRatio q (p ^ j) / ((p ^ j : ℕ) : ℝ)‖ := by
            apply tsum_congr
            intro j
            rw [Real.norm_eq_abs, abs_of_nonneg]
            exact div_nonneg (normalizedTauRatio_nonneg q _) (by positivity)
      _ ≤ 1 + 1 / ((p : ℝ) - 1) := hbound
      _ = localMajorant p * sharpLocalCorrection p := by
        have hp1R : (p : ℝ) - 1 ≠ 0 := by
          exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
        have hp1R' : -1 + (p : ℝ) ≠ 0 := by
          have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          nlinarith
        have hcorr : 2 * (p : ℝ) - 1 ≠ 0 := by
          have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          nlinarith
        have hcorr' : -1 + (p : ℝ) * 2 ≠ 0 := by
          have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          nlinarith
        have hmajor :
            localMajorant p =
              (2 * (p : ℝ) - 1) / (2 * ((p : ℝ) - 1)) := by
          unfold localMajorant
          field_simp [hp1R]
          ring
        rw [hmajor]
        unfold sharpLocalCorrection
        ring_nf
        field_simp [hp1R, hp1R', hcorr, hcorr']
        ring
      _ = localMajorant p *
          (if p ∈ q.primeFactors then sharpLocalCorrection p else 1) := by
        rw [if_pos hpq]
  · have hpd : ¬p ∣ q := by
      intro hpd
      exact hpq (Nat.mem_primeFactors.mpr ⟨hp, hpd, hq⟩)
    have h := HalberstamScratch.prime_power_local_mass
      (normalizedTauRatio q) p ((1 : ℝ) / 2) 1 hp
      (normalizedTauRatio_nonneg q) (normalizedTauRatio_one hq)
      (by norm_num) (by norm_num) (by norm_num)
      (fun j => by
        rw [normalizedTauRatio_prime_pow_succ_of_not_dvd hq hp hpd]
        have hjNat : 2 ≤ j + 2 := by omega
        have hj : (2 : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast hjNat
        simpa [one_div] using
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hj))
    have hbound := h.2
    change (∑' j : ℕ,
        ‖normalizedTauRatio q (p ^ j) / ((p ^ j : ℕ) : ℝ)‖) ≤
          localMajorant p at hbound
    calc
      (∑' j : ℕ, normalizedTauRatio q (p ^ j) /
          ((p ^ j : ℕ) : ℝ)) =
        ∑' j : ℕ,
          ‖normalizedTauRatio q (p ^ j) / ((p ^ j : ℕ) : ℝ)‖ := by
            apply tsum_congr
            intro j
            rw [Real.norm_eq_abs, abs_of_nonneg]
            exact div_nonneg (normalizedTauRatio_nonneg q _) (by positivity)
      _ ≤ localMajorant p := hbound
      _ = localMajorant p *
          (if p ∈ q.primeFactors then sharpLocalCorrection p else 1) := by
        rw [if_neg hpq, mul_one]

lemma normalizedTauRatio_eulerProduct_le
    (q N : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, normalizedTauRatio q (p ^ j) /
          ((p ^ j : ℕ) : ℝ)) ≤
      (∏ p ∈ (N + 1).primesBelow, localMajorant p) *
        ∏ p ∈ q.primeFactors, sharpLocalCorrection p := by
  let S := (N + 1).primesBelow
  have hprod :
      (∏ p ∈ S,
          ∑' j : ℕ, normalizedTauRatio q (p ^ j) /
            ((p ^ j : ℕ) : ℝ)) ≤
        ∏ p ∈ S, (localMajorant p *
          (if p ∈ q.primeFactors then sharpLocalCorrection p else 1)) := by
    apply Finset.prod_le_prod
    · intro p hpS
      exact tsum_nonneg fun j =>
        div_nonneg (normalizedTauRatio_nonneg q _) (by positivity)
    · intro p hpS
      exact normalizedTauRatio_localFactor_le hq
        (Nat.prime_of_mem_primesBelow hpS)
  calc
    (∏ p ∈ S,
        ∑' j : ℕ, normalizedTauRatio q (p ^ j) /
          ((p ^ j : ℕ) : ℝ)) ≤
      ∏ p ∈ S, (localMajorant p *
        (if p ∈ q.primeFactors then sharpLocalCorrection p else 1)) := hprod
    _ = (∏ p ∈ S, localMajorant p) *
        ∏ p ∈ S, (if p ∈ q.primeFactors then sharpLocalCorrection p else 1) := by
      rw [Finset.prod_mul_distrib]
    _ = (∏ p ∈ S, localMajorant p) *
        ∏ p ∈ S ∩ q.primeFactors, sharpLocalCorrection p := by
      rw [Finset.prod_ite_mem]
    _ ≤ (∏ p ∈ S, localMajorant p) *
        ∏ p ∈ q.primeFactors, sharpLocalCorrection p := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.prod_le_prod_of_subset_of_one_le
        · exact Finset.inter_subset_right
        · intro p hp
          exact sharpLocalCorrection_nonneg
            (Nat.prime_of_mem_primeFactors (Finset.inter_subset_right hp))
        · intro p hpq hpnot
          exact one_le_sharpLocalCorrection (Nat.prime_of_mem_primeFactors hpq)
      · apply Finset.prod_nonneg
        intro p hpS
        unfold localMajorant
        have hpOneR : (1 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primesBelow hpS).one_lt
        positivity

/-- The absolute constant in the clean shifted reciprocal-divisor mean. -/
noncomputable def shiftedReciprocalMeanConstant : ℝ :=
  (Real.log 4 + 5) * localMajorantUniformConstant * Real.sqrt 2

lemma shiftedReciprocalMeanConstant_pos : 0 < shiftedReciprocalMeanConstant := by
  unfold shiftedReciprocalMeanConstant
  have hlog : 0 < Real.log 4 + 5 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  exact mul_pos (mul_pos hlog localMajorantUniformConstant_pos)
    (Real.sqrt_pos.2 (by norm_num))

/-- Final shifted reciprocal mean with the genuine `tau⁻¹`-type weight. -/
theorem shifted_reciprocal_divisor_mean_sharp (q z : ℕ) (hz : 3 ≤ z) :
    (∑ m ∈ Finset.range z,
      1 / ((q * m).divisors.card : ℝ)) ≤
      shiftedReciprocalMeanConstant * (z : ℝ) *
        sharpShiftedReciprocalWeight q /
          Real.sqrt (Real.log (2 * (z : ℝ))) := by
  by_cases hq : q = 0
  · subst q
    simp [sharpShiftedReciprocalWeight]
  have hqcardPos : 0 < (q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hq⟩
  have hsumEq :
      (∑ m ∈ Finset.range z, 1 / ((q * m).divisors.card : ℝ)) =
        (1 / (q.divisors.card : ℝ)) *
          ∑ m ∈ Finset.range z, normalizedTauRatio q m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hmRange
    by_cases hm : m = 0
    · subst m
      simp [normalizedTauRatio]
    have hqm : q * m ≠ 0 := Nat.mul_ne_zero hq hm
    simp [normalizedTauRatio, hq, hm]
    field_simp
  have hRange :
      (∑ m ∈ Finset.range z, normalizedTauRatio q m) ≤
        HalberstamScratch.partialSum (normalizedTauRatio q) z := by
    unfold HalberstamScratch.partialSum
    have hrange : Finset.range z = {0} ∪ Finset.Ico 1 z := by
      ext m
      simp
      omega
    rw [hrange, Finset.sum_union]
    · simp only [Finset.sum_singleton, normalizedTauRatio_zero_right, zero_add]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        exact Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩
      · intro m hm hnot
        exact normalizedTauRatio_nonneg q m
    · simp
  have hmean := normalizedTauRatio_mean_le_euler_product q z hq (by omega)
  have heuler := normalizedTauRatio_eulerProduct_le q z hq
  have hlogzPos : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hcoeffNonneg :
      0 ≤ (Real.log 4 + 5) * (z : ℝ) / Real.log (z : ℝ) := by positivity
  have hnormalized :
      HalberstamScratch.partialSum (normalizedTauRatio q) z ≤
        (Real.log 4 + 5) * localMajorantUniformConstant * (z : ℝ) /
          Real.sqrt (Real.log (z : ℝ)) *
            ∏ p ∈ q.primeFactors, sharpLocalCorrection p := by
    calc
      HalberstamScratch.partialSum (normalizedTauRatio q) z ≤
          (Real.log 4 + 5) * (z : ℝ) / Real.log (z : ℝ) *
            ∏ p ∈ (z + 1).primesBelow,
              ∑' j : ℕ, normalizedTauRatio q (p ^ j) /
                ((p ^ j : ℕ) : ℝ) := hmean
      _ ≤ (Real.log 4 + 5) * (z : ℝ) / Real.log (z : ℝ) *
          ((∏ p ∈ (z + 1).primesBelow, localMajorant p) *
            ∏ p ∈ q.primeFactors, sharpLocalCorrection p) :=
        mul_le_mul_of_nonneg_left heuler hcoeffNonneg
      _ ≤ (Real.log 4 + 5) * (z : ℝ) / Real.log (z : ℝ) *
          ((localMajorantUniformConstant * Real.sqrt (Real.log (z : ℝ))) *
            ∏ p ∈ q.primeFactors, sharpLocalCorrection p) := by
        apply mul_le_mul_of_nonneg_left
        · apply mul_le_mul_of_nonneg_right (prod_localMajorant_le_sqrt z hz)
          exact Finset.prod_nonneg fun p hpq =>
            sharpLocalCorrection_nonneg (Nat.prime_of_mem_primeFactors hpq)
        · exact hcoeffNonneg
      _ = (Real.log 4 + 5) * localMajorantUniformConstant * (z : ℝ) /
          Real.sqrt (Real.log (z : ℝ)) *
            ∏ p ∈ q.primeFactors, sharpLocalCorrection p := by
        have hsqrtPos : 0 < Real.sqrt (Real.log (z : ℝ)) :=
          Real.sqrt_pos.2 hlogzPos
        have hsqrtSq : Real.sqrt (Real.log (z : ℝ)) ^ 2 =
            Real.log (z : ℝ) := Real.sq_sqrt hlogzPos.le
        field_simp [hlogzPos.ne', hsqrtPos.ne']
        rw [hsqrtSq]
        ring
  have hlogTwozPos : 0 < Real.log (2 * (z : ℝ)) := by
    apply Real.log_pos
    have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith
  have hlogCompare : Real.log (2 * (z : ℝ)) ≤ 2 * Real.log (z : ℝ) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (z : ℝ) ≠ 0)]
    have hlog2_le_logz : Real.log 2 ≤ Real.log (z : ℝ) := by
      gcongr
      exact_mod_cast (show 2 ≤ z by omega)
    linarith
  have hsqrtCompare :
      Real.sqrt (Real.log (2 * (z : ℝ))) ≤
        Real.sqrt 2 * Real.sqrt (Real.log (z : ℝ)) := by
    calc
      Real.sqrt (Real.log (2 * (z : ℝ))) ≤
          Real.sqrt (2 * Real.log (z : ℝ)) := Real.sqrt_le_sqrt hlogCompare
      _ = Real.sqrt 2 * Real.sqrt (Real.log (z : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hscaled :
      (Real.log 4 + 5) * localMajorantUniformConstant * (z : ℝ) /
          Real.sqrt (Real.log (z : ℝ)) ≤
        shiftedReciprocalMeanConstant * (z : ℝ) /
          Real.sqrt (Real.log (2 * (z : ℝ))) := by
    have hsqrtzPos : 0 < Real.sqrt (Real.log (z : ℝ)) := Real.sqrt_pos.2 hlogzPos
    have hsqrtTwozPos : 0 < Real.sqrt (Real.log (2 * (z : ℝ))) :=
      Real.sqrt_pos.2 hlogTwozPos
    unfold shiftedReciprocalMeanConstant
    rw [div_le_div_iff₀ hsqrtzPos hsqrtTwozPos]
    have hbase : 0 ≤
        (Real.log 4 + 5) * localMajorantUniformConstant * (z : ℝ) := by
      have hlog : 0 ≤ Real.log 4 + 5 := by
        have : 0 < Real.log 4 := Real.log_pos (by norm_num)
        linarith
      exact mul_nonneg (mul_nonneg hlog localMajorantUniformConstant_pos.le)
        (Nat.cast_nonneg z)
    nlinarith
  rw [hsumEq]
  calc
    (1 / (q.divisors.card : ℝ)) *
        ∑ m ∈ Finset.range z, normalizedTauRatio q m ≤
      (1 / (q.divisors.card : ℝ)) *
        HalberstamScratch.partialSum (normalizedTauRatio q) z := by
          gcongr
    _ ≤ (1 / (q.divisors.card : ℝ)) *
        ((Real.log 4 + 5) * localMajorantUniformConstant * (z : ℝ) /
          Real.sqrt (Real.log (z : ℝ)) *
            ∏ p ∈ q.primeFactors, sharpLocalCorrection p) := by
          gcongr
    _ ≤ (1 / (q.divisors.card : ℝ)) *
        (shiftedReciprocalMeanConstant * (z : ℝ) /
          Real.sqrt (Real.log (2 * (z : ℝ))) *
            ∏ p ∈ q.primeFactors, sharpLocalCorrection p) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_right hscaled
              (Finset.prod_nonneg fun p hpq =>
                sharpLocalCorrection_nonneg (Nat.prime_of_mem_primeFactors hpq))
          · positivity
    _ = shiftedReciprocalMeanConstant * (z : ℝ) *
        sharpShiftedReciprocalWeight q /
          Real.sqrt (Real.log (2 * (z : ℝ))) := by
      simp only [sharpShiftedReciprocalWeight, if_neg hq]
      ring

/-- Ceiling division is the exact cutoff for a strict product inequality. -/
lemma mem_range_ceilDiv_iff_mul_lt {A x m : ℕ} (hA : 0 < A) :
    m ∈ Finset.range (x ⌈/⌉ A) ↔ A * m < x := by
  rw [Finset.mem_range]
  constructor
  · intro hm
    by_contra hnot
    have hx : x ≤ A * m := by omega
    have hceil : x ⌈/⌉ A ≤ m := (ceilDiv_le_iff_le_mul hA).mpr hx
    omega
  · intro hmul
    by_contra hnot
    have hceil : x ⌈/⌉ A ≤ m := by omega
    have hx : x ≤ A * m := (ceilDiv_le_iff_le_mul hA).mp hceil
    omega

/-- Restricting an ambient range by `A*m < x` produces exactly the ceiling
division range. -/
lemma filter_range_mul_lt_eq_range_ceilDiv {A x : ℕ} (hA : 0 < A) :
    (Finset.range x).filter (fun m => A * m < x) =
      Finset.range (x ⌈/⌉ A) := by
  ext m
  rw [Finset.mem_filter, mem_range_ceilDiv_iff_mul_lt hA]
  constructor
  · exact fun h => h.2
  · intro hmul
    refine ⟨Finset.mem_range.mpr ?_, hmul⟩
    have hmle : m ≤ A * m := by
      calc
        m = 1 * m := by simp
        _ ≤ A * m := Nat.mul_le_mul_right m hA
    exact hmle.trans_lt hmul

/-- Consumer-shaped first ET application for a strict multiplicative
cutoff. -/
theorem shifted_reciprocal_divisor_mean_sharp_mul_cutoff
    (q A x : ℕ) (hA : 0 < A) (hcut : 3 ≤ x ⌈/⌉ A) :
    (∑ m ∈ (Finset.range x).filter (fun m => A * m < x),
      1 / ((q * m).divisors.card : ℝ)) ≤
      shiftedReciprocalMeanConstant * ((x ⌈/⌉ A : ℕ) : ℝ) *
        sharpShiftedReciprocalWeight q /
          Real.sqrt (Real.log (2 * ((x ⌈/⌉ A : ℕ) : ℝ))) := by
  rw [filter_range_mul_lt_eq_range_ceilDiv hA]
  exact shifted_reciprocal_divisor_mean_sharp q (x ⌈/⌉ A) hcut

end Prop3ShiftedMean448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/FirstShiftedSmall448.lean` -/

namespace FirstShiftedSmall448

lemma ceilDiv_mul (x q t : ℕ) (hq : 0 < q) (ht : 0 < t) :
    (x ⌈/⌉ q) ⌈/⌉ t = x ⌈/⌉ (q * t) := by
  apply le_antisymm
  · rw [ceilDiv_le_iff_le_mul ht, ceilDiv_le_iff_le_mul hq]
    have hunit : x ≤ (q * t) * (x ⌈/⌉ (q * t)) :=
      (ceilDiv_le_iff_le_mul (Nat.mul_pos hq ht)).1 le_rfl
    simpa [mul_assoc] using hunit
  · rw [ceilDiv_le_iff_le_mul (Nat.mul_pos hq ht)]
    have hqceil : x ≤ q * (x ⌈/⌉ q) :=
      (ceilDiv_le_iff_le_mul hq).1 le_rfl
    have htceil : x ⌈/⌉ q ≤ t * ((x ⌈/⌉ q) ⌈/⌉ t) :=
      (ceilDiv_le_iff_le_mul ht).1 le_rfl
    calc
      x ≤ q * (x ⌈/⌉ q) := hqceil
      _ ≤ q * (t * ((x ⌈/⌉ q) ⌈/⌉ t)) :=
        Nat.mul_le_mul_left q htceil
      _ = (q * t) * ((x ⌈/⌉ q) ⌈/⌉ t) := by ring

/-- A first-shifted bound retaining the multiplicative shift weight even
for the one- or two-point cutoff. -/
noncomputable def weightedFirstShiftedBoundAll
    (x q : ℕ) : ℝ :=
  if 3 ≤ x ⌈/⌉ q then
    Prop3ShiftedMean448.shiftedReciprocalMeanConstant *
        ((x ⌈/⌉ q : ℕ) : ℝ) *
      Prop3ShiftedMean448.sharpShiftedReciprocalWeight q /
        Real.sqrt (Real.log (2 * ((x ⌈/⌉ q : ℕ) : ℝ)))
  else Prop3ShiftedMean448.sharpShiftedReciprocalWeight q

end FirstShiftedSmall448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/PrimePowerConvolution448.lean` -/

namespace PrimePowerConvolution448

noncomputable def logPartialSum (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, h n * Real.log (n : ℝ)

noncomputable def primePowerMass (h : ℕ → ℝ) (Q : ℕ) : ℝ :=
  ∑ p ∈ (Q + 1).primesBelow,
    ∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
      h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ)

lemma log_eq_sum_primeFactors (n : ℕ) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors,
        Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  simp only [Finsupp.sum, Nat.support_factorization]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_pow, Real.log_pow]

lemma weighted_log_eq_sum_primeFactors
    (h : ℕ → ℝ)
    (hmul : ∀ {a b : ℕ}, a.Coprime b → h (a * b) = h a * h b)
    {n : ℕ} (hn : n ≠ 0) :
    h n * Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors,
        h (ordCompl[p] n) *
          (h (ordProj[p] n) * Real.log ((ordProj[p] n : ℕ) : ℝ)) := by
  rw [log_eq_sum_primeFactors, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hcop : (ordProj[p] n).Coprime (ordCompl[p] n) :=
    (Nat.coprime_ordCompl hp hn).pow_left _
  have hdecomp : ordProj[p] n * ordCompl[p] n = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  calc
    h n * Real.log ((ordProj[p] n : ℕ) : ℝ) =
        h (ordProj[p] n * ordCompl[p] n) *
          Real.log ((ordProj[p] n : ℕ) : ℝ) := by rw [hdecomp]
    _ = (h (ordProj[p] n) * h (ordCompl[p] n)) *
          Real.log ((ordProj[p] n : ℕ) : ℝ) := by rw [hmul hcop]
    _ = h (ordCompl[p] n) *
          (h (ordProj[p] n) * Real.log ((ordProj[p] n : ℕ) : ℝ)) := by ring

private abbrev SourceIndex := Sigma fun _ : ℕ => ℕ
private abbrev TargetIndex := Sigma fun _ : ℕ => Sigma fun _ : ℕ => ℕ

private def sourceSet (N : ℕ) : Finset SourceIndex :=
  (Finset.Icc 1 N).sigma fun n => n.primeFactors

private def targetSet (N : ℕ) : Finset TargetIndex :=
  (Finset.Icc 1 N).sigma fun m =>
    ((N / m + 1).primesBelow).sigma fun p =>
      Finset.Icc 1 (Nat.log p (N / m))

private noncomputable def sourceWeight (h : ℕ → ℝ) (a : SourceIndex) : ℝ :=
  h (ordCompl[a.2] a.1) *
    (h (ordProj[a.2] a.1) * Real.log ((ordProj[a.2] a.1 : ℕ) : ℝ))

private noncomputable def targetWeight (h : ℕ → ℝ) (a : TargetIndex) : ℝ :=
  h a.1 * (h (a.2.1 ^ a.2.2) * Real.log ((a.2.1 ^ a.2.2 : ℕ) : ℝ))

private def sourceToTarget (a : SourceIndex) : TargetIndex :=
  ⟨ordCompl[a.2] a.1, ⟨a.2, a.1.factorization a.2⟩⟩

lemma sourceToTarget_injective_on (N : ℕ) :
    Set.InjOn sourceToTarget ↑(sourceSet N) := by
  intro a ha b hb hab
  rcases a with ⟨n, p⟩
  rcases b with ⟨n', p'⟩
  have hn : n = n' := by
    calc
      n = (sourceToTarget ⟨n, p⟩).2.1 ^ (sourceToTarget ⟨n, p⟩).2.2 *
          (sourceToTarget ⟨n, p⟩).1 :=
        (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      _ = (sourceToTarget ⟨n', p'⟩).2.1 ^ (sourceToTarget ⟨n', p'⟩).2.2 *
          (sourceToTarget ⟨n', p'⟩).1 := congrArg
            (fun z : TargetIndex => z.2.1 ^ z.2.2 * z.1) hab
      _ = n' := Nat.ordProj_mul_ordCompl_eq_self n' p'
  have hp : p = p' := congrArg (fun z : TargetIndex => z.2.1) hab
  subst n'
  subst p'
  rfl

lemma sourceToTarget_mem_targetSet {N : ℕ} {a : SourceIndex}
    (ha : a ∈ sourceSet N) : sourceToTarget a ∈ targetSet N := by
  rcases a with ⟨n, p⟩
  simp only [sourceSet, Finset.mem_sigma] at ha
  rcases ha with ⟨hnIcc, hp_mem⟩
  rcases Finset.mem_Icc.mp hnIcc with ⟨hn_one, hnN⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn_one)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp_mem).2.1
  have hnu : 0 < n.factorization p :=
    hp.factorization_pos_of_dvd hn0 hp_dvd
  have hmpos : 0 < ordCompl[p] n := Nat.ordCompl_pos p hn0
  have hmN : ordCompl[p] n ≤ N :=
    (Nat.div_le_self n (ordProj[p] n)).trans hnN
  have hpow_mul : p ^ n.factorization p * ordCompl[p] n ≤ N := by
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact hnN
  have hpowQ : p ^ n.factorization p ≤ N / ordCompl[p] n := by
    rw [Nat.le_div_iff_mul_le hmpos]
    simpa [Nat.mul_comm] using hpow_mul
  have hpQ : p < N / ordCompl[p] n + 1 :=
    Nat.lt_succ_of_le ((Nat.le_self_pow hnu.ne' p).trans hpowQ)
  have hp_below : p ∈ (N / ordCompl[p] n + 1).primesBelow := by
    simpa [Nat.mem_primesBelow] using ⟨Nat.le_of_lt_succ hpQ, hp⟩
  have hnu_log : n.factorization p ≤ Nat.log p (N / ordCompl[p] n) :=
    Nat.le_log_of_pow_le hp.one_lt hpowQ
  simp only [sourceToTarget, targetSet, Finset.mem_sigma]
  exact ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hmpos.ne', hmN⟩,
    hp_below, Finset.mem_Icc.mpr ⟨hnu, hnu_log⟩⟩

lemma sourceWeight_eq_targetWeight_sourceToTarget
    (h : ℕ → ℝ) (a : SourceIndex) :
    sourceWeight h a = targetWeight h (sourceToTarget a) := by
  rfl

lemma targetWeight_nonneg
    (h : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ h n)
    {N : ℕ} {a : TargetIndex} (ha : a ∈ targetSet N) :
    0 ≤ targetWeight h a := by
  rcases a with ⟨m, ⟨p, nu⟩⟩
  simp only [targetSet, Finset.mem_sigma] at ha
  rcases ha with ⟨hm, hp, hnu⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hnu_one : 1 ≤ nu := (Finset.mem_Icc.mp hnu).1
  have hpow_one : 1 ≤ p ^ nu := by
    exact one_le_pow₀ hp_prime.one_lt.le
  unfold targetWeight
  exact mul_nonneg (hnonneg m)
    (mul_nonneg (hnonneg (p ^ nu)) (Real.log_nonneg (by exact_mod_cast hpow_one)))

theorem logPartialSum_le_primePowerMass_convolution
    (h : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ h n)
    (hmul : ∀ {a b : ℕ}, a.Coprime b → h (a * b) = h a * h b)
    (N : ℕ) :
    logPartialSum h N ≤
      ∑ m ∈ Finset.Icc 1 N, h m * primePowerMass h (N / m) := by
  let e : {a // a ∈ sourceSet N} ↪ TargetIndex :=
    ⟨fun a => sourceToTarget a.1,
      fun a b hab => Subtype.ext (sourceToTarget_injective_on N a.2 b.2 hab)⟩
  let U : Finset TargetIndex := (sourceSet N).attach.map e
  have hsource : logPartialSum h N = ∑ a ∈ sourceSet N, sourceWeight h a := by
    unfold logPartialSum sourceSet
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro n hn
    exact weighted_log_eq_sum_primeFactors h hmul
      (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
  have himage :
      (∑ a ∈ sourceSet N, sourceWeight h a) =
        ∑ b ∈ U, targetWeight h b := by
    rw [← Finset.sum_attach]
    change (∑ a ∈ (sourceSet N).attach, sourceWeight h a.1) =
      ∑ b ∈ (sourceSet N).attach.map e, targetWeight h b
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a ha =>
      sourceWeight_eq_targetWeight_sourceToTarget h a.1
  have hUT : U ⊆ targetSet N := by
    intro b hb
    rw [Finset.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact sourceToTarget_mem_targetSet a.2
  have hsubsum :
      (∑ b ∈ U, targetWeight h b) ≤
        ∑ b ∈ targetSet N, targetWeight h b := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hUT fun b hbT hbU =>
      targetWeight_nonneg h hnonneg hbT
  have htarget :
      (∑ b ∈ targetSet N, targetWeight h b) =
        ∑ m ∈ Finset.Icc 1 N, h m * primePowerMass h (N / m) := by
    unfold targetSet primePowerMass targetWeight
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_sigma, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only
    rw [Finset.mul_sum]
  rw [hsource, himage]
  exact hsubsum.trans_eq htarget

end PrimePowerConvolution448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/PrimePowerMassLinear448.lean` -/

namespace PrimePowerMassLinear448

/-- A deliberately generous but completely explicit dyadic estimate. -/
lemma dyadic_weight_sum_eq (n : ℕ) :
    (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) =
      4 - (((2 * n + 4 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hpow]
      ring

lemma dyadic_weight_sum_le_four (n : ℕ) :
    (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) ≤ 4 := by
  rw [dyadic_weight_sum_eq]
  exact sub_le_self _ (div_nonneg (by positivity) (by positivity))

lemma prime_log_div_sq_dyadic_block_le (k : ℕ) :
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
      (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
  classical
  let B : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcard : B.card ≤ 2 ^ k := by
    calc
      B.card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card :=
        Finset.card_filter_le _ _
      _ = 2 ^ k := by
        rw [Nat.card_Ico, pow_succ]
        omega
  have hpoint : ∀ p ∈ B,
      Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
        (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) := by
    intro p hp
    have hpB := Finset.mem_filter.mp hp
    have hpIco := Finset.mem_Ico.mp hpB.1
    have hpPos : 0 < (p : ℝ) := by exact_mod_cast hpB.2.pos
    have hlow : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpIco.1
    have hupp : (p : ℝ) ≤ (((2 ^ (k + 1) : ℕ) : ℝ)) := by
      exact_mod_cast hpIco.2.le
    have hlog : Real.log (p : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc
        Real.log (p : ℝ) ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ)) :=
          Real.log_le_log hpPos hupp
        _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [show (((2 ^ (k + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ (k + 1) by norm_num,
            Real.log_pow]
    have hlowSq : (((2 ^ k : ℕ) : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by gcongr
    have hnumNonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_nonneg (by positivity) hlog2
    calc
      Real.log (p : ℝ) / (p : ℝ) ^ 2
          ≤ (((k + 1 : ℕ) : ℝ) * Real.log 2) / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hlog (sq_nonneg _)
      _ ≤ (((k + 1 : ℕ) : ℝ) * Real.log 2) /
            (((2 ^ k : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hnumNonneg (by positivity) hlowSq
      _ = (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) := by
          rw [show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k by norm_num, ← pow_mul]
          simp [Nat.mul_comm]
  calc
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ^ 2)
        = ∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ) ^ 2 := rfl
    _ ≤ ∑ p ∈ B,
          (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) :=
      Finset.sum_le_sum hpoint
    _ = (B.card : ℝ) *
          ((((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ k : ℕ) : ℝ) *
          ((((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k)) := by
      gcongr
    _ = (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
      rw [show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k by norm_num]
      have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
        rw [two_mul, pow_add]]
      field_simp [hpow]

theorem sum_primesLE_log_div_sq_le (Y : ℕ) :
    (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
      4 * Real.log 2 := by
  classical
  let S : Finset ℕ := Nat.primesLE Y
  let T : Finset ℕ := Finset.range (Nat.log 2 Y + 1)
  have hmaps : ∀ p ∈ S, Nat.log 2 p ∈ T := by
    intro p hp
    have hpS := Nat.mem_primesLE.mp hp
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right hpS.1))
  have hdecomp :
      (∑ k ∈ T, ∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2) =
        ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
    Finset.sum_fiberwise_of_maps_to hmaps
      (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ) ^ 2)
  have hfiber : ∀ k ∈ T,
      (∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
        ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
    intro k hk
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      have hpFilter := Finset.mem_filter.mp hp
      have hpS := Nat.mem_primesLE.mp hpFilter.1
      have hpPrime : Nat.Prime p := hpS.2
      have hpNe : p ≠ 0 := hpPrime.ne_zero
      have hlog : Nat.log 2 p = k := hpFilter.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr
          ⟨by simpa [hlog] using Nat.pow_log_le_self 2 hpNe,
            by simpa [hlog, Nat.succ_eq_add_one] using
              Nat.lt_pow_succ_log_self Nat.one_lt_two p⟩,
          hpPrime⟩
    · intro p hp _hnot
      have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpPrime.one_le))
        (sq_nonneg _)
  calc
    (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / (p : ℝ) ^ 2)
        = ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 := rfl
    _ = ∑ k ∈ T, ∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2 := hdecomp.symm
    _ ≤ ∑ k ∈ T,
          ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
            Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum hfiber
    _ ≤ ∑ k ∈ T,
          (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
      exact Finset.sum_le_sum (fun k hk => prime_log_div_sq_dyadic_block_le k)
    _ = Real.log 2 *
          ∑ k ∈ T, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ Real.log 2 * 4 := by
      exact mul_le_mul_of_nonneg_left
        (by simpa [T] using dyadic_weight_sum_le_four (Nat.log 2 Y + 1))
        (Real.log_nonneg (by norm_num))
    _ = 4 * Real.log 2 := by ring

/-- The exact mass used by `PrimePowerConvolution448`: the prime `p` runs
below `Q+1` and the positive exponent runs through `1,...,log_p Q`. -/
noncomputable def primePowerMass (h : ℕ → ℝ) (Q : ℕ) : ℝ :=
  ∑ p ∈ (Q + 1).primesBelow,
    ∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
      h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ)

/-- Explicit constant for the linear prime-power mass bound. -/
noncomputable def massConstant (lambda1 lambda2 : ℝ) : ℝ :=
  lambda1 *
    (Real.log 4 +
      8 * lambda2 * Real.log 2 / (1 - lambda2 / 2) ^ 2)

lemma sum_Icc_one_eq_sum_range_succ (f : ℕ → ℝ) (L : ℕ) :
    (∑ nu ∈ Finset.Icc 1 L, f nu) =
      ∑ j ∈ Finset.range L, f (j + 1) := by
  have hIcc : Finset.Icc 1 L = Finset.Ico 1 (L + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hlen : L + 1 - 1 = L := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_comm]

lemma primesBelow_succ_eq_primesLE (Q : ℕ) :
    (Q + 1).primesBelow = Nat.primesLE Q := by
  ext p
  simp [Nat.mem_primesBelow, Nat.mem_primesLE]

lemma weighted_geometric_tail_le
    (lambda2 : ℝ) (hlambda2 : 0 ≤ lambda2) (hlambda2_lt : lambda2 < 2)
    (N : ℕ) :
    (∑ k ∈ Finset.range N,
        lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) ≤
      2 * lambda2 / (1 - lambda2 / 2) ^ 2 := by
  let r : ℝ := lambda2 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hnat := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hrnorm
  have hgeom := hasSum_geometric_of_lt_one hr0 hr1
  have hsum : HasSum (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * r ^ k)
      (r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹) := by
    convert hnat.add (hgeom.mul_left 2) using 1 <;> ext k <;> push_cast <;> ring
  have hnonneg : ∀ k : ℕ, 0 ≤ ((k + 2 : ℕ) : ℝ) * r ^ k := by
    intro k
    positivity
  have hfinite :
      (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) * r ^ k) ≤
        r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹ := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range N) (fun k _hk => hnonneg k)
  have hone : 0 < 1 - r := sub_pos.mpr hr1
  have hcoarse : r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹ ≤
      2 / (1 - r) ^ 2 := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (sq_pos_of_pos hone)).2
    field_simp [ne_of_gt hone]
    nlinarith
  calc
    (∑ k ∈ Finset.range N,
        lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) =
        lambda2 * ∑ k ∈ Finset.range N,
          (((k + 2 : ℕ) : ℝ) * r ^ k) := by
      simp only [r, Finset.mul_sum]
    _ ≤ lambda2 * (2 / (1 - r) ^ 2) :=
      mul_le_mul_of_nonneg_left (hfinite.trans hcoarse) hlambda2
    _ = 2 * lambda2 / (1 - lambda2 / 2) ^ 2 := by
      dsimp [r]
      ring

lemma tail_prime_power_term_le
    (h : ℕ → ℝ) (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1) (hlambda2 : 0 ≤ lambda2)
    (hpow : ∀ (p j : ℕ), p.Prime →
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j)
    {Q p k : ℕ} (hp : p.Prime) :
    (if p ^ (k + 2) ≤ Q then
        h (p ^ (k + 2)) * Real.log ((p ^ (k + 2) : ℕ) : ℝ)
      else 0) ≤
      lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) *
        (lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpTwo : 2 ≤ p := hp.two_le
  have hlogp : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hright : 0 ≤
      lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) *
        (lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) := by
    positivity
  split_ifs with hpQ
  · have hpowLowerNat : p ^ 2 * 2 ^ k ≤ p ^ (k + 2) := by
      rw [show k + 2 = 2 + k by omega, pow_add]
      exact Nat.mul_le_mul_left (p ^ 2) (Nat.pow_le_pow_left hpTwo k)
    have hbaseQNat : p ^ 2 * 2 ^ k ≤ Q := hpowLowerNat.trans hpQ
    have hbasePos : 0 < (p : ℝ) ^ 2 * (2 : ℝ) ^ k := by positivity
    have hbaseQ : (p : ℝ) ^ 2 * (2 : ℝ) ^ k ≤ (Q : ℝ) := by
      exact_mod_cast hbaseQNat
    have hratio : 1 ≤ (Q : ℝ) / ((p : ℝ) ^ 2 * (2 : ℝ) ^ k) :=
      (le_div_iff₀ hbasePos).2 (by simpa using hbaseQ)
    have hA : 0 ≤ lambda1 * lambda2 ^ (k + 1) *
        (((k + 2 : ℕ) : ℝ) * Real.log (p : ℝ)) := by positivity
    calc
      h (p ^ (k + 2)) * Real.log ((p ^ (k + 2) : ℕ) : ℝ)
          ≤ (lambda1 * lambda2 ^ (k + 1)) *
              Real.log ((p ^ (k + 2) : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (by simpa [Nat.add_assoc] using hpow p (k + 1) hp)
              (Real.log_nonneg (by
                exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
                  (pow_ne_zero _ hp.ne_zero))))
      _ = lambda1 * lambda2 ^ (k + 1) *
            (((k + 2 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
          rw [Nat.cast_pow, Real.log_pow]
      _ ≤ (lambda1 * lambda2 ^ (k + 1) *
            (((k + 2 : ℕ) : ℝ) * Real.log (p : ℝ))) *
            ((Q : ℝ) / ((p : ℝ) ^ 2 * (2 : ℝ) ^ k)) := by
          nlinarith
      _ = lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) *
            (lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) := by
          rw [div_pow, pow_succ]
          have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
          have htwone : (2 : ℝ) ≠ 0 := by norm_num
          field_simp [hpne, htwone]
  · exact hright

lemma prime_inner_mass_le
    (h : ℕ → ℝ) (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1) (hlambda2 : 0 ≤ lambda2)
    (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ (p j : ℕ), p.Prime →
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j)
    {Q p : ℕ} (hp : p.Prime) (hpQ : p ≤ Q) :
    (∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
        h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ)) ≤
      lambda1 * Real.log (p : ℝ) +
        (lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) *
          (2 * lambda2 / (1 - lambda2 / 2) ^ 2) := by
  let L := Nat.log p Q
  let A : ℝ := lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2)
  have hLpos : 0 < L := Nat.log_pos hp.one_lt hpQ
  have hpowlog : p ^ L ≤ Q := by
    exact Nat.pow_log_le_self p (Nat.ne_of_gt (hp.pos.trans_le hpQ))
  have hlogp : 0 ≤ Real.log (p : ℝ) := hp.log_pos.le
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  rw [sum_Icc_one_eq_sum_range_succ]
  have hL : L = (L - 1) + 1 := by omega
  rw [show Nat.log p Q = L by rfl, hL, Finset.sum_range_succ']
  have htail :
      (∑ k ∈ Finset.range (L - 1),
          h (p ^ (k + 1 + 1)) *
            Real.log ((p ^ (k + 1 + 1) : ℕ) : ℝ)) ≤
        A * (2 * lambda2 / (1 - lambda2 / 2) ^ 2) := by
    calc
      (∑ k ∈ Finset.range (L - 1),
          h (p ^ (k + 1 + 1)) *
            Real.log ((p ^ (k + 1 + 1) : ℕ) : ℝ))
          ≤ ∑ k ∈ Finset.range (L - 1),
              A * (lambda2 *
                (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) := by
            refine Finset.sum_le_sum ?_
            intro k hk
            have hkL : k + 2 ≤ L := by
              have := Finset.mem_range.mp hk
              omega
            have hpkQ : p ^ (k + 2) ≤ Q :=
              (Nat.pow_le_pow_right hp.pos hkL).trans hpowlog
            simpa [A, Nat.add_assoc, hpkQ] using
              tail_prime_power_term_le h lambda1 lambda2
                hlambda1 hlambda2 hpow (Q := Q) (p := p) (k := k) hp
      _ = A * ∑ k ∈ Finset.range (L - 1),
            lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k) := by
          rw [Finset.mul_sum]
      _ ≤ A * (2 * lambda2 / (1 - lambda2 / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (weighted_geometric_tail_le lambda2 hlambda2 hlambda2_lt (L - 1)) hA
  have hfirst :
      h (p ^ (0 + 1)) * Real.log ((p ^ (0 + 1) : ℕ) : ℝ) ≤
        lambda1 * Real.log (p : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right (hpow p 0 hp) hlogp
  simpa [add_comm] using add_le_add htail hfirst

/-- The explicit linear prime-power mass estimate in exactly the indexing and
finite encoding used by `PrimePowerConvolution448.primePowerMass`. -/
theorem primePowerMass_le_linear
    (h : ℕ → ℝ) (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1) (hlambda2 : 0 ≤ lambda2)
    (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ (p j : ℕ), p.Prime →
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j) :
    ∀ Q : ℕ,
      primePowerMass h Q ≤ massConstant lambda1 lambda2 * (Q : ℝ) := by
  intro Q
  let C : ℝ := 2 * lambda2 / (1 - lambda2 / 2) ^ 2
  have hden : 0 < 1 - lambda2 / 2 := by linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hinner : ∀ p ∈ Nat.primesLE Q,
      (∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
          h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ)) ≤
        lambda1 * Real.log (p : ℝ) +
          (lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) * C := by
    intro p hpMem
    have hpData := Nat.mem_primesLE.mp hpMem
    exact prime_inner_mass_le h lambda1 lambda2 hlambda1 hlambda2
      hlambda2_lt hpow hpData.2 hpData.1
  have htheta :
      lambda1 * (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) ≤
        lambda1 * (Real.log 4 * (Q : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hlambda1
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have htailCoeff : 0 ≤ lambda1 * (Q : ℝ) * C := by positivity
  have hprimeSq :
      (lambda1 * (Q : ℝ) * C) *
          (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
        (lambda1 * (Q : ℝ) * C) * (4 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (sum_primesLE_log_div_sq_le Q) htailCoeff
  calc
    primePowerMass h Q =
        ∑ p ∈ Nat.primesLE Q,
          ∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
            h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ) := by
      rw [primePowerMass, primesBelow_succ_eq_primesLE]
    _ ≤ ∑ p ∈ Nat.primesLE Q,
          (lambda1 * Real.log (p : ℝ) +
            (lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) * C) :=
      Finset.sum_le_sum hinner
    _ = lambda1 * (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) +
          (lambda1 * (Q : ℝ) * C) *
            (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ lambda1 * (Real.log 4 * (Q : ℝ)) +
          (lambda1 * (Q : ℝ) * C) * (4 * Real.log 2) :=
      add_le_add htheta hprimeSq
    _ = massConstant lambda1 lambda2 * (Q : ℝ) := by
      dsimp [C, massConstant]
      ring

end PrimePowerMassLinear448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/HalberstamComplete448.lean` -/

/-!
A fully explicit, unconditional finite Halberstam--Richert mean-value bound.
This file assembles the three independently checked ingredients:

* the exact logarithmic prime-power convolution;
* the linear bound for the prime-power logarithmic mass;
* partial summation and the finite Euler-product majorant.

The first theorem uses the shifted prime-power indexing
`h (p^(j+1)) ≤ lambda1 * lambda2^j`.  The second restates the result in
the source-style indexing `h (p^nu) ≤ A * B^nu`.
-/

namespace HalberstamComplete448

/-- An explicit Halberstam--Richert mean-value theorem, with the prime-power
hypothesis indexed from the first nontrivial power. -/
theorem halberstam_richert_explicit
    (h : ℕ → ℝ)
    (h0 : h 0 = 0)
    (h1 : h 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hnonneg : ∀ n, 0 ≤ h n)
    (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1)
    (hlambda2 : 0 ≤ lambda2)
    (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ (p : ℕ), p.Prime → ∀ j : ℕ,
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j)
    (N : ℕ) (hN : 2 ≤ N) :
    HalberstamScratch.partialSum h N ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          ∏ p ∈ (N + 1).primesBelow,
            ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
  apply HalberstamScratch.halberstam_richert_of_mass_convolution
      h h0 h1 hmul hnonneg
      (W := PrimePowerConvolution448.primePowerMass h)
      (K := HalberstamScratch.explicitMassConstant lambda1 lambda2)
      (N := N)
  · intro p hp
    exact (HalberstamScratch.prime_power_local_mass h p lambda1 lambda2 hp
      hnonneg h1 hlambda1 hlambda2 hlambda2_lt (hpow p hp)).1
  · exact HalberstamScratch.explicitMassConstant_nonneg hlambda1 hlambda2
  · exact hN
  · simpa [HalberstamScratch.logPartialSum,
        PrimePowerConvolution448.logPartialSum] using
      (PrimePowerConvolution448.logPartialSum_le_primePowerMass_convolution
        h hnonneg hmul N)
  · intro Q
    simpa [HalberstamScratch.explicitMassConstant,
        PrimePowerConvolution448.primePowerMass,
        PrimePowerMassLinear448.primePowerMass,
        PrimePowerMassLinear448.massConstant] using
      (PrimePowerMassLinear448.primePowerMass_le_linear h lambda1 lambda2
        hlambda1 hlambda2 hlambda2_lt (fun p j hp => hpow p hp j) Q)

end HalberstamComplete448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/HRLemma2Lean448.lean` -/

/-!
Finite local-factor algebra for Lemma 2 of Erdős--Tenenbaum (1981).

The analytic mean-value engine is deliberately exposed as `hengine` in the
last theorem.  That hypothesis is exactly the output obtained by applying the
Halberstam--Richert Lemma 1 engine to the shifted multiplicative weight.  All
remaining work here--positivity of the local factors, legitimacy of the
quotient defining `w(p^i)`, and replacement of the shifted Euler factors by
the paper's correction factors--is proved without an analytic assumption.

The series are truncated at an arbitrary exponent `J`; this is the form used
for a finite sum over `n <= N`.  Passing to the infinite series is then a
monotone-convergence step, independent of the algebra formalized here.
-/

namespace ErdosTenenbaumLemma2Scratch

/-- The shifted convolution sum to which Lemma 2 is applied. -/
noncomputable def shiftedConvolutionSum
    (u v : ArithmeticFunction ℝ) (k N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, u (k * n) * v n

/-- The factors of the fixed shift supported on primes beyond the range of
the mean-value Euler product. -/
noncomputable def largePrimeShiftProduct
    (u : ArithmeticFunction ℝ) (k N : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors \ (N + 1).primesBelow,
    u (p ^ (k.factorization p))

/-- A reusable finite-product replacement lemma.  It is the algebraic heart
of the passage from the raw shifted Euler product to the correction factors
`w(p^i)` in Erdős--Tenenbaum Lemma 2. -/
lemma product_replace_on_subset
    {S T : Finset ℕ} (hTS : T ⊆ S)
    (A D W : ℕ → ℝ)
    (hD : ∀ p ∈ S, 0 ≤ D p)
    (hA : ∀ p ∈ T, 0 ≤ A p)
    (hW : ∀ p ∈ T, 0 ≤ W p)
    (hADW : ∀ p ∈ T, A p ≤ W p * D p) :
    (∏ p ∈ S, if p ∈ T then A p else D p) ≤
      (∏ p ∈ T, W p) * ∏ p ∈ S, D p := by
  classical
  let B : ℕ → ℝ := fun p => if p ∈ T then W p * D p else D p
  have hpoint : ∀ p ∈ S,
      (if p ∈ T then A p else D p) ≤ B p := by
    intro p hp
    by_cases hpT : p ∈ T
    · simpa [B, hpT] using hADW p hpT
    · simp [B, hpT]
  have hleft_nonneg : ∀ p ∈ S,
      0 ≤ (if p ∈ T then A p else D p) := by
    intro p hp
    by_cases hpT : p ∈ T
    · rw [if_pos hpT]
      exact hA p hpT
    · rw [if_neg hpT]
      exact hD p hp
  have hprod_le :
      (∏ p ∈ S, if p ∈ T then A p else D p) ≤
        ∏ p ∈ S, B p := by
    exact Finset.prod_le_prod hleft_nonneg hpoint
  have hfilter : S.filter (fun p => p ∈ T) = T := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => hp.2
    · exact fun hp => ⟨hTS hp, hp⟩
  have hBprod :
      (∏ p ∈ S, B p) =
        (∏ p ∈ T, W p) * ∏ p ∈ S, D p := by
    calc
      (∏ p ∈ S, B p) =
          (∏ p ∈ S, (if p ∈ T then W p else 1) * D p) := by
            apply Finset.prod_congr rfl
            intro p hp
            by_cases hpT : p ∈ T <;> simp [B, hpT]
      _ = (∏ p ∈ S, if p ∈ T then W p else 1) *
          ∏ p ∈ S, D p := by rw [Finset.prod_mul_distrib]
      _ = (∏ p ∈ S.filter (fun p => p ∈ T), W p) *
          ∏ p ∈ S, D p := by
            congr 1
            exact (Finset.prod_filter (s := S) (p := fun p => p ∈ T) W).symm
      _ = (∏ p ∈ T, W p) * ∏ p ∈ S, D p := by rw [hfilter]
  exact hprod_le.trans_eq hBprod

lemma largePrimeShiftProduct_nonneg
    (u : ArithmeticFunction ℝ) (hu : ∀ n, 0 ≤ u n)
    (k N : ℕ) :
    0 ≤ largePrimeShiftProduct u k N := by
  unfold largePrimeShiftProduct
  exact Finset.prod_nonneg fun p hp => hu _

/-! ## Infinite local factors

These definitions match the displayed statement of Erdős--Tenenbaum Lemma 2
literally.  The following results take summability as an argument.  In the
paper it follows immediately from the prime-power majorant with ratio
`lambda / p < 1`; separating that estimate makes these local-algebra lemmas
usable with sharper majorants as well.
-/

/-- The full diagonal Euler factor. -/
noncomputable def diagonalEuler
    (u v : ArithmeticFunction ℝ) (p : ℕ) : ℝ :=
  ∑' j : ℕ, u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)

/-- The full shifted local Euler factor. -/
noncomputable def shiftedEuler
    (u v : ArithmeticFunction ℝ) (p i : ℕ) : ℝ :=
  ∑' j : ℕ, u (p ^ (i + j)) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)

/-- The full weighted numerator used in `w(p^i)`. -/
noncomputable def weightedShiftedEuler
    (u v : ArithmeticFunction ℝ) (p i : ℕ) : ℝ :=
  ∑' j : ℕ,
    u (p ^ (i + j)) * v (p ^ j) *
      (1 + (j : ℝ) * Real.log (p : ℝ)) /
      ((p ^ j : ℕ) : ℝ)

/-- The correction factor in the published statement of Lemma 2. -/
noncomputable def eulerCorrection
    (u v : ArithmeticFunction ℝ) (p i : ℕ) : ℝ :=
  weightedShiftedEuler u v p i / diagonalEuler u v p

lemma diagonalEuler_pos
    (u v : ArithmeticFunction ℝ)
    (hu_one : u 1 = 1) (hv_one : v 1 = 1)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (p : ℕ)
    (hsum : Summable (fun j : ℕ =>
      u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ))) :
    0 < diagonalEuler u v p := by
  let a : ℕ → ℝ := fun j =>
    u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j =>
    div_nonneg (mul_nonneg (hu _) (hv _)) (Nat.cast_nonneg _)
  have hsingle : (∑ j ∈ ({0} : Finset ℕ), a j) ≤ ∑' j, a j :=
    hsum.sum_le_tsum {0} (fun j hj => ha_nonneg j)
  have ha0 : a 0 = 1 := by simp [a, hu_one, hv_one]
  have : (1 : ℝ) ≤ ∑' j, a j := by simpa [ha0] using hsingle
  change 0 < ∑' j, a j
  linarith

lemma shiftedEuler_nonneg
    (u v : ArithmeticFunction ℝ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (p i : ℕ) :
    0 ≤ shiftedEuler u v p i := by
  unfold shiftedEuler
  exact tsum_nonneg fun j =>
    div_nonneg (mul_nonneg (hu _) (hv _)) (Nat.cast_nonneg _)

lemma weightedShiftedEuler_nonneg
    (u v : ArithmeticFunction ℝ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 ≤ weightedShiftedEuler u v p i := by
  unfold weightedShiftedEuler
  refine tsum_nonneg fun j => div_nonneg ?_ (Nat.cast_nonneg _)
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  exact mul_nonneg (mul_nonneg (hu _) (hv _)) (by positivity)

lemma shiftedEuler_le_weightedShiftedEuler
    (u v : ArithmeticFunction ℝ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    {p : ℕ} (hp : p.Prime) (i : ℕ)
    (hshift : Summable (fun j : ℕ =>
      u (p ^ (i + j)) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)))
    (hweighted : Summable (fun j : ℕ =>
      u (p ^ (i + j)) * v (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ))) :
    shiftedEuler u v p i ≤ weightedShiftedEuler u v p i := by
  unfold shiftedEuler weightedShiftedEuler
  apply hshift.tsum_le_tsum
  · intro j
    have hpow_pos : 0 < p ^ j := pow_pos hp.pos j
    have hdenom_pos : 0 < (((p ^ j : ℕ) : ℝ)) := by exact_mod_cast hpow_pos
    have hbase : 0 ≤ u (p ^ (i + j)) * v (p ^ j) :=
      mul_nonneg (hu _) (hv _)
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    apply (div_le_div_iff_of_pos_right hdenom_pos).2
    nlinarith [mul_nonneg (Nat.cast_nonneg j) hlog]
  · exact hweighted

lemma shiftedEuler_le_correction_mul_diagonal
    (u v : ArithmeticFunction ℝ)
    (hu_one : u 1 = 1) (hv_one : v 1 = 1)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    {p : ℕ} (hp : p.Prime) (i : ℕ)
    (hdiag : Summable (fun j : ℕ =>
      u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)))
    (hshift : Summable (fun j : ℕ =>
      u (p ^ (i + j)) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)))
    (hweighted : Summable (fun j : ℕ =>
      u (p ^ (i + j)) * v (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ))) :
    shiftedEuler u v p i ≤
      eulerCorrection u v p i * diagonalEuler u v p := by
  have hdiag_ne : diagonalEuler u v p ≠ 0 :=
    ne_of_gt (diagonalEuler_pos u v hu_one hv_one hu hv p hdiag)
  rw [eulerCorrection, div_mul_cancel₀ _ hdiag_ne]
  exact shiftedEuler_le_weightedShiftedEuler u v hu hv hp i hshift hweighted

lemma eulerCorrection_nonneg
    (u v : ArithmeticFunction ℝ)
    (hu_one : u 1 = 1) (hv_one : v 1 = 1)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    {p : ℕ} (hp : p.Prime) (i : ℕ)
    (hdiag : Summable (fun j : ℕ =>
      u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ))) :
    0 ≤ eulerCorrection u v p i := by
  exact div_nonneg
    (weightedShiftedEuler_nonneg u v hu hv hp i)
    (diagonalEuler_pos u v hu_one hv_one hu hv p hdiag).le

/-- The prime-power hypothesis in Lemma 2 makes both local series absolutely
summable.  This is the geometric-tail calculation used to discharge the
summability arguments of the infinite-series interface below. -/
lemma localSeries_summable_of_prime_power_geometric
    (u v : ArithmeticFunction ℝ)
    {p : ℕ} (hp : p.Prime) (i : ℕ)
    (lambda_i lambda : ℝ)
    (hlambda_i : 0 ≤ lambda_i) (hlambda : 0 ≤ lambda)
    (hlambda_lt : lambda < 2)
    (hlower : ∀ j : ℕ, 0 ≤ u (p ^ (i + j)) * v (p ^ j))
    (hupper : ∀ j : ℕ,
      u (p ^ (i + j)) * v (p ^ j) ≤ lambda_i * lambda ^ j) :
    Summable (fun j : ℕ =>
      u (p ^ (i + j)) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)) ∧
    Summable (fun j : ℕ =>
      u (p ^ (i + j)) * v (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ)) := by
  let r : ℝ := lambda / (p : ℝ)
  have hpcast : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpcast_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hr_nonneg : 0 ≤ r := div_nonneg hlambda hpcast_pos.le
  have hr_lt : r < 1 := by
    dsimp [r]
    exact (div_lt_one hpcast_pos).2 (hlambda_lt.trans_le hpcast)
  have hrnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    exact hr_lt
  have hgeom : Summable (fun j : ℕ => r ^ j) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  have hjgeom : Summable (fun j : ℕ => (j : ℝ) * r ^ j) := by
    simpa using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hrnorm)
  have hplain_major : Summable (fun j : ℕ => lambda_i * r ^ j) :=
    hgeom.mul_left lambda_i
  have hplain_le : ∀ j : ℕ,
      u (p ^ (i + j)) * v (p ^ j) / ((p ^ j : ℕ) : ℝ) ≤
        lambda_i * r ^ j := by
    intro j
    have hpow_pos : 0 < p ^ j := pow_pos hp.pos j
    have hdenom_pos : 0 < (((p ^ j : ℕ) : ℝ)) := by exact_mod_cast hpow_pos
    calc
      u (p ^ (i + j)) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)
          ≤ (lambda_i * lambda ^ j) / ((p ^ j : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (hupper j) hdenom_pos.le
      _ = lambda_i * r ^ j := by
        simp only [Nat.cast_pow]
        rw [show r ^ j = lambda ^ j / (p : ℝ) ^ j by simp [r, div_pow]]
        ring
  have hplain : Summable (fun j : ℕ =>
      u (p ^ (i + j)) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun j => div_nonneg (hlower j) (Nat.cast_nonneg _))
      hplain_le hplain_major
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hweighted_major : Summable (fun j : ℕ =>
      lambda_i * r ^ j * (1 + (j : ℝ) * Real.log (p : ℝ))) := by
    have hadd : Summable (fun j : ℕ =>
        r ^ j + Real.log (p : ℝ) * ((j : ℝ) * r ^ j)) :=
      hgeom.add (hjgeom.mul_left (Real.log (p : ℝ)))
    exact (hadd.mul_left lambda_i).congr (fun j => by ring)
  have hweighted_le : ∀ j : ℕ,
      u (p ^ (i + j)) * v (p ^ j) *
          (1 + (j : ℝ) * Real.log (p : ℝ)) /
          ((p ^ j : ℕ) : ℝ) ≤
        lambda_i * r ^ j *
          (1 + (j : ℝ) * Real.log (p : ℝ)) := by
    intro j
    have hpow_pos : 0 < p ^ j := pow_pos hp.pos j
    have hdenom_pos : 0 < (((p ^ j : ℕ) : ℝ)) := by exact_mod_cast hpow_pos
    have hweight : 0 ≤ 1 + (j : ℝ) * Real.log (p : ℝ) := by positivity
    calc
      u (p ^ (i + j)) * v (p ^ j) *
            (1 + (j : ℝ) * Real.log (p : ℝ)) /
            ((p ^ j : ℕ) : ℝ)
          ≤ (lambda_i * lambda ^ j) *
              (1 + (j : ℝ) * Real.log (p : ℝ)) /
              ((p ^ j : ℕ) : ℝ) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hupper j) hweight) hdenom_pos.le
      _ = lambda_i * r ^ j *
            (1 + (j : ℝ) * Real.log (p : ℝ)) := by
        simp only [Nat.cast_pow]
        rw [show r ^ j = lambda ^ j / (p : ℝ) ^ j by simp [r, div_pow]]
        ring
  have hweighted : Summable (fun j : ℕ =>
      u (p ^ (i + j)) * v (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun j => div_nonneg
        (mul_nonneg (hlower j) (by positivity)) (Nat.cast_nonneg _))
      hweighted_le hweighted_major
  exact ⟨hplain, hweighted⟩

/-- Raw full Euler product before local replacement. -/
noncomputable def basicInfiniteShiftedEulerProduct
    (u v : ArithmeticFunction ℝ) (k N : ℕ) : ℝ :=
  ∏ p ∈ (N + 1).primesBelow,
    if p ∈ k.primeFactors then
      shiftedEuler u v p (k.factorization p)
    else
      diagonalEuler u v p

/-- Full correction times the common diagonal Euler product. -/
noncomputable def correctedInfiniteEulerProduct
    (u v : ArithmeticFunction ℝ) (k N : ℕ) : ℝ :=
  (∏ p ∈ k.primeFactors ∩ (N + 1).primesBelow,
      eulerCorrection u v p (k.factorization p)) *
    ∏ p ∈ (N + 1).primesBelow, diagonalEuler u v p

lemma basicInfiniteShiftedEulerProduct_le_correctedInfiniteEulerProduct
    (u v : ArithmeticFunction ℝ)
    (hu_one : u 1 = 1) (hv_one : v 1 = 1)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (k N : ℕ)
    (hdiag : ∀ p ∈ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)))
    (hshift : ∀ p ∈ k.primeFactors ∩ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ (k.factorization p + j)) * v (p ^ j) /
          ((p ^ j : ℕ) : ℝ)))
    (hweighted : ∀ p ∈ k.primeFactors ∩ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ (k.factorization p + j)) * v (p ^ j) *
          (1 + (j : ℝ) * Real.log (p : ℝ)) /
          ((p ^ j : ℕ) : ℝ))) :
    basicInfiniteShiftedEulerProduct u v k N ≤
      correctedInfiniteEulerProduct u v k N := by
  classical
  let S := (N + 1).primesBelow
  let T := k.primeFactors ∩ S
  have hTS : T ⊆ S := Finset.inter_subset_right
  have hprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primesBelow hp
  have hreplace := product_replace_on_subset hTS
    (fun p => shiftedEuler u v p (k.factorization p))
    (fun p => diagonalEuler u v p)
    (fun p => eulerCorrection u v p (k.factorization p))
    (fun p hp => (diagonalEuler_pos u v hu_one hv_one hu hv p
      (hdiag p (by simpa [S] using hp))).le)
    (fun p hp => shiftedEuler_nonneg u v hu hv p (k.factorization p))
    (fun p hp => eulerCorrection_nonneg u v hu_one hv_one hu hv
      (hprime p (hTS hp)) (k.factorization p)
      (hdiag p (by simpa [S] using hTS hp)))
    (fun p hp => shiftedEuler_le_correction_mul_diagonal
      u v hu_one hv_one hu hv (hprime p (hTS hp)) (k.factorization p)
      (hdiag p (by simpa [S] using hTS hp))
      (hshift p (by simpa [T] using hp))
      (hweighted p (by simpa [T] using hp)))
  have hleft : basicInfiniteShiftedEulerProduct u v k N =
      ∏ p ∈ S,
        if p ∈ T then shiftedEuler u v p (k.factorization p)
        else diagonalEuler u v p := by
    unfold basicInfiniteShiftedEulerProduct
    dsimp [S]
    apply Finset.prod_congr rfl
    intro p hp
    have hpS : p ∈ S := by simpa [S] using hp
    simp only [T, Finset.mem_inter, hpS, and_true]
  rw [hleft]
  simpa [correctedInfiniteEulerProduct, S, T] using hreplace

/-- Literal infinite-series version of the Lemma 2 local-factor conclusion,
again parameterized only by the raw Halberstam--Richert engine output. -/
theorem multiplicative_convolution_mean_value_II_infinite_of_basic_engine
    (u v : ArithmeticFunction ℝ)
    (hu_one : u 1 = 1) (hv_one : v 1 = 1)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (k N : ℕ) (scale : ℝ) (hscale : 0 ≤ scale)
    (hdiag : ∀ p ∈ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)))
    (hshift : ∀ p ∈ k.primeFactors ∩ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ (k.factorization p + j)) * v (p ^ j) /
          ((p ^ j : ℕ) : ℝ)))
    (hweighted : ∀ p ∈ k.primeFactors ∩ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ (k.factorization p + j)) * v (p ^ j) *
          (1 + (j : ℝ) * Real.log (p : ℝ)) /
          ((p ^ j : ℕ) : ℝ)))
    (hengine : shiftedConvolutionSum u v k N ≤
      scale * basicInfiniteShiftedEulerProduct u v k N *
        largePrimeShiftProduct u k N) :
    shiftedConvolutionSum u v k N ≤
      scale * correctedInfiniteEulerProduct u v k N *
        largePrimeShiftProduct u k N := by
  have heuler := basicInfiniteShiftedEulerProduct_le_correctedInfiniteEulerProduct
    u v hu_one hv_one hu hv k N hdiag hshift hweighted
  have htail := largePrimeShiftProduct_nonneg u hu k N
  exact hengine.trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left heuler hscale) htail

/-! ## The normalized shifted multiplicative function

For positive `u k`, the quotient

`h_k(n) = u(k*n) * v(n) / u(k)`

is multiplicative as a function of `n`.  The key identity is the standard
gcd--lcm identity for a multiplicative function, applied to `k*a` and `k*b`.
This is the function to which the unconditional Halberstam--Richert theorem
is applied in order to produce the previously isolated `hengine`.
-/

/-- The normalized shifted weight used in the proof of Lemma 2. -/
noncomputable def normalizedShift
    (u v : ArithmeticFunction ℝ) (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := u (k * n) * v n / u k
  map_zero' := by simp

@[simp] lemma normalizedShift_apply
    (u v : ArithmeticFunction ℝ) (k n : ℕ) :
    normalizedShift u v k n = u (k * n) * v n / u k := rfl

lemma normalizedShift_one
    (u v : ArithmeticFunction ℝ)
    (hv_one : v 1 = 1) {k : ℕ} (huk : u k ≠ 0) :
    normalizedShift u v k 1 = 1 := by
  simp [normalizedShift_apply, hv_one, huk]

lemma multiplicative_shift_identity
    (u : ArithmeticFunction ℝ) (hu : u.IsMultiplicative)
    {k a b : ℕ} (hab : a.Coprime b) :
    u (k * a) * u (k * b) = u k * u (k * (a * b)) := by
  have h := hu.lcm_apply_mul_gcd_apply (x := k * a) (y := k * b)
  have hgcd : (k * a).gcd (k * b) = k := by
    calc
      (k * a).gcd (k * b) = k * a.gcd b := by
        exact Nat.gcd_mul_left k a b
      _ = k := by rw [hab.gcd_eq_one, mul_one]
  have hlcm : (k * a).lcm (k * b) = k * (a * b) := by
    calc
      (k * a).lcm (k * b) = k * a.lcm b := by
        exact Nat.lcm_mul_left k a b
      _ = k * (a * b) := by rw [hab.lcm_eq_mul]
  rw [hgcd, hlcm] at h
  nlinarith

lemma normalizedShift_isMultiplicative
    (u v : ArithmeticFunction ℝ)
    (hu : u.IsMultiplicative) (hv : v.IsMultiplicative)
    {k : ℕ} (huk : u k ≠ 0) :
    (normalizedShift u v k).IsMultiplicative := by
  refine ⟨normalizedShift_one u v hv.map_one huk, ?_⟩
  intro a b hab
  rw [normalizedShift_apply, normalizedShift_apply, normalizedShift_apply,
    hv.map_mul_of_coprime hab]
  have hU := multiplicative_shift_identity u hu (k := k) hab
  field_simp [huk]
  calc
    u (k * (a * b)) * v a * v b * u k =
        (u k * u (k * (a * b))) * (v a * v b) := by ring
    _ = (u (k * a) * u (k * b)) * (v a * v b) := by rw [hU]
    _ = v a * v b * u (k * a) * u (k * b) := by ring

lemma normalizedShift_nonneg
    (u v : ArithmeticFunction ℝ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    {k : ℕ} (huk : 0 < u k) (n : ℕ) :
    0 ≤ normalizedShift u v k n := by
  exact div_nonneg (mul_nonneg (hu _) (hv _)) huk.le

/-- Removing the complete `p`-part of `k` gives the expected local quotient
formula for a prime power of the normalized shift. -/
lemma normalizedShift_prime_power
    (u v : ArithmeticFunction ℝ)
    (hu : u.IsMultiplicative)
    {k p j : ℕ} (hk : k ≠ 0) (hp : p.Prime)
    (hu_pos : ∀ n, n ≠ 0 → 0 < u n) :
    normalizedShift u v k (p ^ j) =
      u (p ^ (k.factorization p + j)) * v (p ^ j) /
        u (p ^ (k.factorization p)) := by
  let m := ordCompl[p] k
  have hm : m ≠ 0 := (Nat.ordCompl_pos p hk).ne'
  have hcop : (p ^ k.factorization p).Coprime m :=
    (Nat.coprime_ordCompl hp hk).pow_left _
  have hcop' : m.Coprime (p ^ (k.factorization p + j)) :=
    (Nat.coprime_ordCompl hp hk).symm.pow_right _
  have hkdecomp : p ^ k.factorization p * m = k :=
    Nat.ordProj_mul_ordCompl_eq_self k p
  have hkpdecomp : k * p ^ j = m * p ^ (k.factorization p + j) := by
    calc
      k * p ^ j = (p ^ k.factorization p * m) * p ^ j := by rw [hkdecomp]
      _ = m * p ^ (k.factorization p + j) := by rw [pow_add]; ring
  have hu_k : u k = u (p ^ k.factorization p) * u m := by
    calc
      u k = u (p ^ k.factorization p * m) := by rw [hkdecomp]
      _ = u (p ^ k.factorization p) * u m := hu.map_mul_of_coprime hcop
  have hu_kp : u (k * p ^ j) =
      u m * u (p ^ (k.factorization p + j)) := by
    rw [hkpdecomp, hu.map_mul_of_coprime hcop']
  have hum : u m ≠ 0 := ne_of_gt (hu_pos m hm)
  have huppi : u (p ^ k.factorization p) ≠ 0 :=
    ne_of_gt (hu_pos _ (pow_ne_zero _ hp.ne_zero))
  rw [normalizedShift_apply, hu_k, hu_kp]
  field_simp [hum, huppi]

lemma shiftedEuler_zero
    (u v : ArithmeticFunction ℝ) (p : ℕ) :
    shiftedEuler u v p 0 = diagonalEuler u v p := by
  simp [shiftedEuler, diagonalEuler]

lemma normalizedShift_eulerFactor
    (u v : ArithmeticFunction ℝ)
    (hu : u.IsMultiplicative)
    {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime)
    (hu_pos : ∀ n, n ≠ 0 → 0 < u n) :
    (∑' j : ℕ,
      normalizedShift u v k (p ^ j) / ((p ^ j : ℕ) : ℝ)) =
      shiftedEuler u v p (k.factorization p) /
        u (p ^ (k.factorization p)) := by
  unfold shiftedEuler
  rw [← tsum_div_const]
  apply tsum_congr
  intro j
  rw [normalizedShift_prime_power u v hu hk hp hu_pos]
  ring

lemma multiplicative_value_split_at_primes
    (u : ArithmeticFunction ℝ) (hu : u.IsMultiplicative)
    {k : ℕ} (hk : k ≠ 0) (P : Finset ℕ) :
    u k =
      (∏ p ∈ k.primeFactors ∩ P, u (p ^ (k.factorization p))) *
      ∏ p ∈ k.primeFactors \ P, u (p ^ (k.factorization p)) := by
  classical
  let T := k.primeFactors ∩ P
  let R := k.primeFactors \ P
  have hdis : Disjoint T R := by
    rw [Finset.disjoint_left]
    intro p hpT hpR
    exact (Finset.mem_sdiff.mp hpR).2 (Finset.mem_inter.mp hpT).2
  have hunion : T ∪ R = k.primeFactors := by
    ext p
    simp only [T, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hfac := hu.multiplicative_factorization u hk
  change u k =
    (∏ p ∈ T, u (p ^ (k.factorization p))) *
      ∏ p ∈ R, u (p ^ (k.factorization p))
  calc
    u k = ∏ p ∈ k.primeFactors, u (p ^ (k.factorization p)) := hfac
    _ = ∏ p ∈ T ∪ R, u (p ^ (k.factorization p)) := by rw [hunion]
    _ = (∏ p ∈ T, u (p ^ (k.factorization p))) *
        ∏ p ∈ R, u (p ^ (k.factorization p)) :=
      Finset.prod_union hdis

lemma prime_factor_denominator_product
    (u : ArithmeticFunction ℝ) (hu : u.IsMultiplicative)
    (k : ℕ) (P : Finset ℕ) :
    (∏ p ∈ P, u (p ^ (k.factorization p))) =
      ∏ p ∈ k.primeFactors ∩ P, u (p ^ (k.factorization p)) := by
  classical
  symm
  apply Finset.prod_subset Finset.inter_subset_right
  intro p hpP hpnot
  have hpnotfac : p ∉ k.primeFactors := by
    intro hpfac
    exact hpnot (Finset.mem_inter.mpr ⟨hpfac, hpP⟩)
  have hzero : k.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp hpnotfac
  simp [hzero, hu.map_one]

lemma basicInfiniteShiftedEulerProduct_eq_unconditional_product
    (u v : ArithmeticFunction ℝ) (hu : u.IsMultiplicative)
    (k N : ℕ) :
    basicInfiniteShiftedEulerProduct u v k N =
      ∏ p ∈ (N + 1).primesBelow,
        shiftedEuler u v p (k.factorization p) := by
  classical
  unfold basicInfiniteShiftedEulerProduct
  apply Finset.prod_congr rfl
  intro p hpP
  by_cases hpk : p ∈ k.primeFactors
  · simp [hpk]
  · have hzero : k.factorization p = 0 := by
      exact Finsupp.notMem_support_iff.mp hpk
    simp [hpk, hzero, shiftedEuler_zero]

/-- Euler product of the normalized shifted multiplicative function. -/
noncomputable def normalizedShiftEulerProduct
    (u v : ArithmeticFunction ℝ) (k N : ℕ) : ℝ :=
  ∏ p ∈ (N + 1).primesBelow,
    ∑' j : ℕ,
      normalizedShift u v k (p ^ j) / ((p ^ j : ℕ) : ℝ)

/-- Multiplication by `u(k)` cancels the local normalizing denominators.  The
uncancelled primes outside the Euler-product range are exactly the published
large-prime shift factor. -/
lemma normalizedShiftEulerProduct_cancellation
    (u v : ArithmeticFunction ℝ)
    (hu : u.IsMultiplicative)
    {k : ℕ} (hk : k ≠ 0)
    (hu_pos : ∀ n, n ≠ 0 → 0 < u n)
    (N : ℕ) :
    u k * normalizedShiftEulerProduct u v k N =
      basicInfiniteShiftedEulerProduct u v k N *
        largePrimeShiftProduct u k N := by
  classical
  let P := (N + 1).primesBelow
  let T := k.primeFactors ∩ P
  let U : ℕ → ℝ := fun p => u (p ^ (k.factorization p))
  let A : ℕ → ℝ := fun p => shiftedEuler u v p (k.factorization p)
  have hpprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primesBelow (by simpa [P] using hp)
  have hnorm : normalizedShiftEulerProduct u v k N =
      (∏ p ∈ P, A p) / ∏ p ∈ P, U p := by
    unfold normalizedShiftEulerProduct
    change (∏ p ∈ P,
      ∑' j : ℕ,
        normalizedShift u v k (p ^ j) / ((p ^ j : ℕ) : ℝ)) = _
    calc
      (∏ p ∈ P,
          ∑' j : ℕ,
            normalizedShift u v k (p ^ j) / ((p ^ j : ℕ) : ℝ)) =
          ∏ p ∈ P, A p / U p := by
            apply Finset.prod_congr rfl
            intro p hpP
            exact normalizedShift_eulerFactor u v hu hk (hpprime p hpP) hu_pos
      _ = (∏ p ∈ P, A p) / ∏ p ∈ P, U p := by
        rw [Finset.prod_div_distrib]
  have hdenom : (∏ p ∈ P, U p) = ∏ p ∈ T, U p := by
    simpa [P, T, U] using prime_factor_denominator_product u hu k P
  have hsplit : u k =
      (∏ p ∈ T, U p) *
        ∏ p ∈ k.primeFactors \ P, U p := by
    simpa [P, T, U] using multiplicative_value_split_at_primes u hu hk P
  have hbasic : basicInfiniteShiftedEulerProduct u v k N =
      ∏ p ∈ P, A p := by
    simpa [P, A] using
      basicInfiniteShiftedEulerProduct_eq_unconditional_product u v hu k N
  have hTpos : 0 < ∏ p ∈ T, U p := by
    refine Finset.prod_pos fun p hpT => ?_
    exact hu_pos _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors
      (Finset.mem_inter.mp hpT).1).ne_zero)
  rw [hnorm, hdenom, hsplit, hbasic]
  unfold largePrimeShiftProduct
  change ((∏ p ∈ T, U p) *
      ∏ p ∈ k.primeFactors \ P, U p) *
      ((∏ p ∈ P, A p) / ∏ p ∈ T, U p) =
    (∏ p ∈ P, A p) *
      ∏ p ∈ k.primeFactors \ P, U p
  field_simp [ne_of_gt hTpos]

lemma shiftedConvolutionSum_eq_mul_normalizedPartialSum
    (u v : ArithmeticFunction ℝ) {k : ℕ} (huk : u k ≠ 0) (N : ℕ) :
    shiftedConvolutionSum u v k N =
      u k * HalberstamScratch.partialSum (normalizedShift u v k) N := by
  unfold shiftedConvolutionSum HalberstamScratch.partialSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [normalizedShift_apply]
  field_simp [huk]

/-- The raw `hengine` in Erdős--Tenenbaum Lemma 2, now obtained
unconditionally from the explicit Halberstam--Richert Lemma 1 theorem.

The local prime-power hypothesis is stated directly for the normalized
shift.  This is the form needed in the weighted divisor applications: after
choosing `u` and `v`, it is discharged by a one-line calculation on prime
powers. -/
theorem raw_multiplicative_convolution_engine
    (u v : ArithmeticFunction ℝ)
    (hu : u.IsMultiplicative) (hv : v.IsMultiplicative)
    (hu_nonneg : ∀ n, 0 ≤ u n) (hv_nonneg : ∀ n, 0 ≤ v n)
    (hu_pos : ∀ n, n ≠ 0 → 0 < u n)
    {k : ℕ} (hk : k ≠ 0)
    (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1)
    (hlambda2 : 0 ≤ lambda2) (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ (p : ℕ), p.Prime → ∀ j : ℕ,
      u (p ^ (k.factorization p + (j + 1))) * v (p ^ (j + 1)) /
          u (p ^ (k.factorization p)) ≤
        lambda1 * lambda2 ^ j)
    (N : ℕ) (hN : 2 ≤ N) :
    shiftedConvolutionSum u v k N ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          basicInfiniteShiftedEulerProduct u v k N *
            largePrimeShiftProduct u k N := by
  let h : ArithmeticFunction ℝ := normalizedShift u v k
  have huk : 0 < u k := hu_pos k hk
  have hh_mult : h.IsMultiplicative :=
    normalizedShift_isMultiplicative u v hu hv huk.ne'
  have hh_nonneg : ∀ n, 0 ≤ h n :=
    normalizedShift_nonneg u v hu_nonneg hv_nonneg huk
  have hh_pow : ∀ (p : ℕ), p.Prime → ∀ j : ℕ,
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j := by
    intro p hp j
    rw [show h (p ^ (j + 1)) =
        u (p ^ (k.factorization p + (j + 1))) * v (p ^ (j + 1)) /
          u (p ^ k.factorization p) by
      exact normalizedShift_prime_power u v hu hk hp hu_pos]
    exact hpow p hp j
  have hHR := HalberstamComplete448.halberstam_richert_explicit
    h (by simp [h]) (by simpa [h] using hh_mult.map_one)
    (fun {_ _} hcop => hh_mult.map_mul_of_coprime hcop)
    hh_nonneg lambda1 lambda2 hlambda1 hlambda2 hlambda2_lt
    hh_pow N hN
  have hsum := shiftedConvolutionSum_eq_mul_normalizedPartialSum
    u v huk.ne' N
  have hcancel := normalizedShiftEulerProduct_cancellation
    u v hu hk hu_pos N
  change HalberstamScratch.partialSum h N ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          normalizedShiftEulerProduct u v k N at hHR
  calc
    shiftedConvolutionSum u v k N =
        u k * HalberstamScratch.partialSum h N := hsum
    _ ≤ u k *
        ((HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
          (N : ℝ) / Real.log (N : ℝ) *
            normalizedShiftEulerProduct u v k N) :=
      mul_le_mul_of_nonneg_left hHR huk.le
    _ = (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          basicInfiniteShiftedEulerProduct u v k N *
            largePrimeShiftProduct u k N := by
      calc
        u k *
            ((HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
              (N : ℝ) / Real.log (N : ℝ) *
                normalizedShiftEulerProduct u v k N) =
            ((HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
              (N : ℝ) / Real.log (N : ℝ)) *
                (u k * normalizedShiftEulerProduct u v k N) := by ring
        _ = ((HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
              (N : ℝ) / Real.log (N : ℝ)) *
                (basicInfiniteShiftedEulerProduct u v k N *
                  largePrimeShiftProduct u k N) := by rw [hcancel]
        _ = _ := by ring

/-- Unconditional infinite-series Erdős--Tenenbaum Lemma 2, obtained by
combining `raw_multiplicative_convolution_engine` with the proved local-factor
replacement.  The three summability hypotheses are local consequences of the
geometric prime-power majorants; `localSeries_summable_of_prime_power_geometric`
is provided above for that purpose. -/
theorem multiplicative_convolution_mean_value_II
    (u v : ArithmeticFunction ℝ)
    (hu : u.IsMultiplicative) (hv : v.IsMultiplicative)
    (hu_one : u 1 = 1) (hv_one : v 1 = 1)
    (hu_nonneg : ∀ n, 0 ≤ u n) (hv_nonneg : ∀ n, 0 ≤ v n)
    (hu_pos : ∀ n, n ≠ 0 → 0 < u n)
    {k : ℕ} (hk : k ≠ 0)
    (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1)
    (hlambda2 : 0 ≤ lambda2) (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ (p : ℕ), p.Prime → ∀ j : ℕ,
      u (p ^ (k.factorization p + (j + 1))) * v (p ^ (j + 1)) /
          u (p ^ (k.factorization p)) ≤
        lambda1 * lambda2 ^ j)
    (N : ℕ) (hN : 2 ≤ N)
    (hdiag : ∀ p ∈ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)))
    (hshift : ∀ p ∈ k.primeFactors ∩ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ (k.factorization p + j)) * v (p ^ j) /
          ((p ^ j : ℕ) : ℝ)))
    (hweighted : ∀ p ∈ k.primeFactors ∩ (N + 1).primesBelow,
      Summable (fun j : ℕ =>
        u (p ^ (k.factorization p + j)) * v (p ^ j) *
          (1 + (j : ℝ) * Real.log (p : ℝ)) /
          ((p ^ j : ℕ) : ℝ))) :
    shiftedConvolutionSum u v k N ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          correctedInfiniteEulerProduct u v k N *
            largePrimeShiftProduct u k N := by
  let scale : ℝ :=
    (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
      (N : ℝ) / Real.log (N : ℝ)
  have hscale : 0 ≤ scale := by
    dsimp [scale]
    exact div_nonneg
      (mul_nonneg
        (by
          have := HalberstamScratch.explicitMassConstant_nonneg
            hlambda1 hlambda2
          linarith)
        (Nat.cast_nonneg N))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  apply multiplicative_convolution_mean_value_II_infinite_of_basic_engine
    u v hu_one hv_one hu_nonneg hv_nonneg k N scale hscale
    hdiag hshift hweighted
  dsimp [scale]
  exact raw_multiplicative_convolution_engine
    u v hu hv hu_nonneg hv_nonneg hu_pos hk
    lambda1 lambda2 hlambda1 hlambda2 hlambda2_lt hpow N hN

end ErdosTenenbaumLemma2Scratch

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/TauInvTypeMean448.lean` -/

/-!
Mean values of nonnegative multiplicative functions whose prime-power values
are uniformly close to `1 / (nu + 1)`.  The local error is stated in the
`C * log p / p` form used in the Erdős--Tenenbaum argument.  Since the error
is divided by one further power of `p` in an Euler factor, its total
contribution is bounded by a convergent prime sum.
-/

namespace TauInvTypeMean448

/-! ## Clean elementary/Mertens inputs

These lemmas are kept here so that this reusable mean-value package does not
transitively import either `Erdos202` or `Util.MertensThird`, whose source
files contain enlarged computational-limit settings. -/

/-- A positive global constant in the clean weak Mertens upper bound from
`UnitFractions.ForMathlib.BasicEstimates`. -/
noncomputable def cleanMertensConstant : ℝ :=
  Classical.choose weak_mertens_third_upper_all

lemma cleanMertensConstant_pos : 0 < cleanMertensConstant :=
  (Classical.choose_spec weak_mertens_third_upper_all).1

lemma partialEulerProduct_le_cleanMertens (N : ℕ) (hN : 2 ≤ N) :
    partial_euler_product N ≤ cleanMertensConstant * Real.log (N : ℝ) := by
  have h := (Classical.choose_spec weak_mertens_third_upper_all).2
    (N : ℝ) (by exact_mod_cast hN)
  have hprod : 0 ≤ partial_euler_product N :=
    zero_le_one.trans partial_euler_trivial_lower_bound
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  change partial_euler_product N ≤
    Classical.choose weak_mertens_third_upper_all * Real.log (N : ℝ)
  simpa [Real.norm_of_nonneg hprod, Real.norm_of_nonneg hlog] using h

/-- Coefficient-one reciprocal-prime bound with a clean, non-explicit
Mertens constant. -/
theorem reciprocal_prime_sum_upper (N : ℕ) (hN : 3 ≤ N) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ)) ≤
        Real.log (cleanMertensConstant * Real.log (N : ℝ)) := by
  classical
  let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  have hterm : ∀ p ∈ P,
      (1 : ℝ) / (p : ℝ) ≤ -Real.log (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hpCast : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.one_lt
    have hpos : 0 < (1 : ℝ) - 1 / (p : ℝ) := by
      exact sub_pos.mpr (by simpa [one_div] using inv_lt_one_of_one_lt₀ hpCast)
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith
  have hsumLog :
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (partial_euler_product N) := by
    calc
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ))
          ≤ ∑ p ∈ P, -Real.log (1 - 1 / (p : ℝ)) :=
        Finset.sum_le_sum hterm
      _ = Real.log (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) := by
        rw [Real.log_prod]
        · apply Finset.sum_congr rfl
          intro p hp
          have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hpCast : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.one_lt
          have hne : (1 : ℝ) - 1 / (p : ℝ) ≠ 0 :=
            ne_of_gt (sub_pos.mpr
              (by simpa [one_div] using inv_lt_one_of_one_lt₀ hpCast))
          rw [Real.log_inv]
        · intro p hp
          have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hpCast : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.one_lt
          exact inv_ne_zero (ne_of_gt (sub_pos.mpr
            (by simpa [one_div] using inv_lt_one_of_one_lt₀ hpCast)))
      _ = Real.log (partial_euler_product N) := by
        simp [P, partial_euler_product]
  have hprodPos : 0 < partial_euler_product N :=
    zero_lt_one.trans_le partial_euler_trivial_lower_bound
  have hupper := partialEulerProduct_le_cleanMertens N (by omega)
  have hlogUpper := Real.log_le_log hprodPos hupper
  simpa [P] using hsumLog.trans hlogUpper

/-- Finite telescoping estimate for the convergent secondary Euler term. -/
lemma sum_Icc_two_inv_mul_pred (M : ℕ) (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc 2 M,
      (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) = 1 - 1 / (M : ℝ) := by
  induction M with
  | zero => omega
  | succ M ih =>
      by_cases hM0 : M = 0
      · subst M
        simp
      · have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1), ih hMpos]
        have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM0
        have hMsR : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        norm_num [Nat.cast_add, Nat.cast_one]
        field_simp [hMR, hMsR]
        ring

lemma sum_Icc_two_inv_mul_pred_le_one (M : ℕ) :
    (∑ n ∈ Finset.Icc 2 M,
      (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1 := by
  by_cases hM : 1 ≤ M
  · rw [sum_Icc_two_inv_mul_pred M hM]
    exact sub_le_self _ (by positivity)
  · have : M = 0 := by omega
    subst M
    simp

lemma dyadic_weight_sum_eq (n : ℕ) :
    (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) =
      4 - (((2 * n + 4 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hpow]
      ring

lemma dyadic_weight_sum_le_four (n : ℕ) :
    (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) ≤ 4 := by
  rw [dyadic_weight_sum_eq]
  exact sub_le_self _ (div_nonneg (by positivity) (by positivity))

lemma prime_log_div_sq_dyadic_block_le (k : ℕ) :
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
      (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
  classical
  let B : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcard : B.card ≤ 2 ^ k := by
    calc
      B.card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card :=
        Finset.card_filter_le _ _
      _ = 2 ^ k := by rw [Nat.card_Ico, pow_succ]; omega
  have hpoint : ∀ p ∈ B,
      Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
        (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) := by
    intro p hp
    have hpB := Finset.mem_filter.mp hp
    have hpIco := Finset.mem_Ico.mp hpB.1
    have hpPos : 0 < (p : ℝ) := by exact_mod_cast hpB.2.pos
    have hlow : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpIco.1
    have hupp : (p : ℝ) ≤ (((2 ^ (k + 1) : ℕ) : ℝ)) := by
      exact_mod_cast hpIco.2.le
    have hlog : Real.log (p : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc
        Real.log (p : ℝ) ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ)) :=
          Real.log_le_log hpPos hupp
        _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [show (((2 ^ (k + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ (k + 1) by norm_num,
            Real.log_pow]
    have hlowSq : (((2 ^ k : ℕ) : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by gcongr
    have hnumNonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_nonneg (by positivity) hlog2
    calc
      Real.log (p : ℝ) / (p : ℝ) ^ 2
          ≤ (((k + 1 : ℕ) : ℝ) * Real.log 2) / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hlog (sq_nonneg _)
      _ ≤ (((k + 1 : ℕ) : ℝ) * Real.log 2) /
            (((2 ^ k : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hnumNonneg (by positivity) hlowSq
      _ = (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) := by
          rw [show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k by norm_num, ← pow_mul]
          simp [Nat.mul_comm]
  calc
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ^ 2)
        = ∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ) ^ 2 := rfl
    _ ≤ ∑ p ∈ B,
          (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) :=
      Finset.sum_le_sum hpoint
    _ = (B.card : ℝ) *
          ((((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ k : ℕ) : ℝ) *
          ((((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k)) := by
      gcongr
    _ = (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
      rw [show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k by norm_num]
      have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
        rw [two_mul, pow_add]]
      field_simp [hpow]

theorem sum_primesLE_log_div_sq_le (Y : ℕ) :
    (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
      4 * Real.log 2 := by
  classical
  let S : Finset ℕ := Nat.primesLE Y
  let T : Finset ℕ := Finset.range (Nat.log 2 Y + 1)
  have hmaps : ∀ p ∈ S, Nat.log 2 p ∈ T := by
    intro p hp
    have hpS := Nat.mem_primesLE.mp hp
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right hpS.1))
  have hdecomp :
      (∑ k ∈ T, ∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2) =
        ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
    Finset.sum_fiberwise_of_maps_to hmaps
      (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ) ^ 2)
  have hfiber : ∀ k ∈ T,
      (∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
        ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
    intro k hk
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      have hpFilter := Finset.mem_filter.mp hp
      have hpS := Nat.mem_primesLE.mp hpFilter.1
      have hpPrime : Nat.Prime p := hpS.2
      have hpNe : p ≠ 0 := hpPrime.ne_zero
      have hlog : Nat.log 2 p = k := hpFilter.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr
          ⟨by simpa [hlog] using Nat.pow_log_le_self 2 hpNe,
            by simpa [hlog, Nat.succ_eq_add_one] using
              Nat.lt_pow_succ_log_self Nat.one_lt_two p⟩,
          hpPrime⟩
    · intro p hp _hnot
      have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpPrime.one_le))
        (sq_nonneg _)
  calc
    (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / (p : ℝ) ^ 2)
        = ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 := rfl
    _ = ∑ k ∈ T, ∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2 := hdecomp.symm
    _ ≤ ∑ k ∈ T,
          ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
            Real.log (p : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum hfiber
    _ ≤ ∑ k ∈ T,
          (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
      exact Finset.sum_le_sum (fun k hk => prime_log_div_sq_dyadic_block_le k)
    _ = Real.log 2 *
          ∑ k ∈ T, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ Real.log 2 * 4 := by
      exact mul_le_mul_of_nonneg_left
        (by simpa [T] using dyadic_weight_sum_le_four (Nat.log 2 Y + 1))
        (Real.log_nonneg (by norm_num))
    _ = 4 * Real.log 2 := by ring

/-- The logarithmic-error version of the `tau`-inverse local type. -/
structure IsTauInverseLogType (w : ℕ → ℝ) (C : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  map_zero : w 0 = 0
  map_one : w 1 = 1
  map_mul_of_coprime : ∀ {m n : ℕ}, m.Coprime n → w (m * n) = w m * w n
  nonneg : ∀ n, 0 ≤ w n
  prime_pow_close : ∀ {p nu : ℕ}, p.Prime → 1 ≤ nu →
    |w (p ^ nu) - 1 / (((nu + 1 : ℕ) : ℝ))| ≤
      C * Real.log (p : ℝ) / (p : ℝ)

lemma IsTauInverseLogType.prime_pow_upper
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    {p nu : ℕ} (hp : p.Prime) (hnu : 1 ≤ nu) :
    w (p ^ nu) ≤ 1 / (((nu + 1 : ℕ) : ℝ)) +
      C * Real.log (p : ℝ) / (p : ℝ) := by
  have h := (abs_le.mp (hw.prime_pow_close hp hnu)).2
  linarith

lemma IsTauInverseLogType.prime_pow_le_one_add_C
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    {p nu : ℕ} (hp : p.Prime) (hnu : 1 ≤ nu) :
    w (p ^ nu) ≤ 1 + C := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog : Real.log (p : ℝ) ≤ (p : ℝ) :=
    Real.log_le_self hpR.le
  have hratio : Real.log (p : ℝ) / (p : ℝ) ≤ 1 :=
    (div_le_one hpR).2 hlog
  have hbase : 1 / (((nu + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    norm_num
  calc
    w (p ^ nu) ≤ 1 / (((nu + 1 : ℕ) : ℝ)) +
        C * Real.log (p : ℝ) / (p : ℝ) := hw.prime_pow_upper hp hnu
    _ ≤ 1 + C := by
      have := mul_le_mul_of_nonneg_left hratio hw.C_nonneg
      have herr : C * Real.log (p : ℝ) / (p : ℝ) ≤ C := by
        calc
          C * Real.log (p : ℝ) / (p : ℝ) =
              C * (Real.log (p : ℝ) / (p : ℝ)) := by ring
          _ ≤ C * 1 := this
          _ = C := by ring
      linarith

/-- The comparison series for one local Euler factor. -/
noncomputable def localMajorant (C : ℝ) (p j : ℕ) : ℝ :=
  if j = 0 then 1
  else (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) * ((p : ℝ)⁻¹) ^ j

lemma localMajorant_summable {C : ℝ} (_hC : 0 ≤ C)
    {p : ℕ} (hp : p.Prime) :
    Summable (localMajorant C p) := by
  have hr : ‖((p : ℝ)⁻¹)‖ < 1 := by
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let a : ℝ := 1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)
  have hgeom : Summable (fun j : ℕ => a * ((p : ℝ)⁻¹) ^ j) :=
    (summable_geometric_of_norm_lt_one hr).mul_left a
  have hsingle : Summable
      (fun j : ℕ => if j = 0 then 1 - a else 0) :=
    (hasSum_ite_eq 0 (1 - a)).summable
  have heq : localMajorant C p =
      fun j : ℕ => a * ((p : ℝ)⁻¹) ^ j +
        if j = 0 then 1 - a else 0 := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp [localMajorant, a]
    · simp [localMajorant, a, hj]
  rw [heq]
  exact hgeom.add hsingle

lemma localMajorant_tsum {C : ℝ} {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, localMajorant C p j) =
      1 + (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
        ((p : ℝ) - 1) := by
  have hr : ‖((p : ℝ)⁻¹)‖ < 1 := by
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let a : ℝ := 1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)
  have hgeom : Summable (fun j : ℕ => a * ((p : ℝ)⁻¹) ^ j) :=
    (summable_geometric_of_norm_lt_one hr).mul_left a
  have hsingle : Summable
      (fun j : ℕ => if j = 0 then 1 - a else 0) :=
    (hasSum_ite_eq 0 (1 - a)).summable
  have heq : localMajorant C p =
      fun j : ℕ => a * ((p : ℝ)⁻¹) ^ j +
        if j = 0 then 1 - a else 0 := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp [localMajorant, a]
    · simp [localMajorant, a, hj]
  rw [heq, hgeom.tsum_add hsingle, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hr]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  simp only [tsum_ite_eq]
  dsimp [a]
  field_simp [hp0, hp1]
  ring

lemma local_term_le_majorant
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    {p : ℕ} (hp : p.Prime) (j : ℕ) :
    w (p ^ j) / (((p ^ j : ℕ) : ℝ)) ≤ localMajorant C p j := by
  by_cases hj : j = 0
  · subst j
    simp [localMajorant, hw.map_one]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hpjR : 0 < (((p ^ j : ℕ) : ℝ)) := by
      exact_mod_cast (Nat.pow_pos hp.pos : 0 < p ^ j)
    have hhalf : 1 / (((j + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast (show 2 ≤ j + 1 by omega))
    calc
      w (p ^ j) / (((p ^ j : ℕ) : ℝ)) ≤
          (1 / (((j + 1 : ℕ) : ℝ)) +
            C * Real.log (p : ℝ) / (p : ℝ)) /
              (((p ^ j : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (hw.prime_pow_upper hp hj1) hpjR.le
      _ ≤ (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
              (((p ^ j : ℕ) : ℝ)) := by
        gcongr
      _ = localMajorant C p j := by
        simp only [localMajorant, if_neg hj]
        norm_num [div_eq_mul_inv, inv_pow]

lemma localEuler_summable
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ => w (p ^ j) / (((p ^ j : ℕ) : ℝ))) := by
  rw [← summable_norm_iff]
  apply Summable.of_nonneg_of_le
      (fun j => norm_nonneg _)
      (fun j => ?_)
      (localMajorant_summable hw.C_nonneg hp)
  rw [Real.norm_of_nonneg (div_nonneg (hw.nonneg _) (by positivity))]
  exact local_term_le_majorant hw hp j

lemma localEuler_le_exp
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, w (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
      Real.exp (1 / (2 * (p : ℝ)) +
        1 / ((p : ℝ) * ((p : ℝ) - 1)) +
        C * Real.log (p : ℝ) /
          ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hsum := Summable.tsum_le_tsum
    (fun j => local_term_le_majorant hw hp j)
    (localEuler_summable hw hp)
    (localMajorant_summable hw.C_nonneg hp)
  rw [localMajorant_tsum hp] at hsum
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  let x : ℝ := 1 / (2 * (p : ℝ)) +
    1 / ((p : ℝ) * ((p : ℝ) - 1)) +
    C * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR.le
  have hx :
      (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
          ((p : ℝ) - 1) ≤ x := by
    dsimp [x]
    have hdiff :
        x - (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
            ((p : ℝ) - 1) =
          1 / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
      dsimp [x]
      field_simp [hp0, hp1]
      ring
    rw [← sub_nonneg]
    rw [hdiff]
    positivity
  calc
    (∑' j : ℕ, w (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
        1 + (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
          ((p : ℝ) - 1) := hsum
    _ ≤ 1 + x := by simpa [add_comm] using add_le_add_left hx 1
    _ ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
    _ = Real.exp (1 / (2 * (p : ℝ)) +
        1 / ((p : ℝ) * ((p : ℝ) - 1)) +
        C * Real.log (p : ℝ) /
          ((p : ℝ) * ((p : ℝ) - 1))) := rfl

lemma error_prime_term_le
    {C : ℝ} (hC : 0 ≤ C) {p : ℕ} (hp : p.Prime) :
    C * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      2 * C * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ (mul_pos hp0 hp1), div_eq_mul_inv]
  field_simp [hp0.ne', hp1.ne']
  have hprod := mul_le_mul_of_nonneg_left
    (show (p : ℝ) ≤ 2 * ((p : ℝ) - 1) by linarith)
    (mul_nonneg hC hlog)
  nlinarith

/-- Uniform Euler-product estimate for a logarithmic-error `tau`-inverse
weight. -/
theorem eulerProduct_le
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    (N : ℕ) (hN : 3 ≤ N) :
    (∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, w (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
      Real.exp ((1 / 2 : ℝ) * Real.log
        (cleanMertensConstant * Real.log (N : ℝ)) +
        1 + 8 * C * Real.log 2) := by
  classical
  let P : Finset ℕ := (N + 1).primesBelow
  have hP : P = (Finset.Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [P, Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hpN, hp⟩
      exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hpN⟩, hp⟩
    · rintro ⟨⟨_, hpN⟩, hp⟩
      exact ⟨Nat.lt_succ_of_le hpN, hp⟩
  have hprod :
      (∏ p ∈ P, ∑' j : ℕ, w (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
        ∏ p ∈ P, Real.exp (1 / (2 * (p : ℝ)) +
          1 / ((p : ℝ) * ((p : ℝ) - 1)) +
          C * Real.log (p : ℝ) /
            ((p : ℝ) * ((p : ℝ) - 1))) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro p hpP
      exact tsum_nonneg fun j => div_nonneg (hw.nonneg _) (by positivity)
    · intro p hpP
      exact localEuler_le_exp hw (Nat.prime_of_mem_primesBelow hpP)
  have hrec := reciprocal_prime_sum_upper N hN
  have hsecond :
      (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
    have hsub : P ⊆ Finset.Icc 2 N := by
      intro p hp
      have hp' := Nat.mem_primesBelow.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.two_le, Nat.le_of_lt_succ hp'.1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n hn _ => by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        exact div_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by linarith))))).trans
      (sum_Icc_two_inv_mul_pred_le_one N)
  have herr :
      (∑ p ∈ P, C * Real.log (p : ℝ) /
          ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 * C * Real.log 2 := by
    calc
      (∑ p ∈ P, C * Real.log (p : ℝ) /
          ((p : ℝ) * ((p : ℝ) - 1))) ≤
          ∑ p ∈ P, 2 * C *
            (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
        exact Finset.sum_le_sum fun p hp =>
          error_prime_term_le hw.C_nonneg (Nat.prime_of_mem_primesBelow hp)
      _ = 2 * C * ∑ p ∈ P,
          (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * C * (4 * Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hw.C_nonneg)
        rw [hP]
        have hset : (Finset.Icc 1 N).filter Nat.Prime = Nat.primesLE N := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨_, hpN⟩, hp⟩
            exact ⟨hpN, hp⟩
          · rintro ⟨hpN, hp⟩
            exact ⟨⟨hp.one_le, hpN⟩, hp⟩
        rw [hset]
        exact sum_primesLE_log_div_sq_le N
      _ = 8 * C * Real.log 2 := by ring
  calc
    (∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, w (p ^ j) / (((p ^ j : ℕ) : ℝ))) =
        ∏ p ∈ P, ∑' j : ℕ,
          w (p ^ j) / (((p ^ j : ℕ) : ℝ)) := rfl
    _ ≤ ∏ p ∈ P, Real.exp (1 / (2 * (p : ℝ)) +
          1 / ((p : ℝ) * ((p : ℝ) - 1)) +
          C * Real.log (p : ℝ) /
            ((p : ℝ) * ((p : ℝ) - 1))) := hprod
    _ = Real.exp (∑ p ∈ P, (1 / (2 * (p : ℝ)) +
          1 / ((p : ℝ) * ((p : ℝ) - 1)) +
          C * Real.log (p : ℝ) /
            ((p : ℝ) * ((p : ℝ) - 1)))) := by
      rw [Real.exp_sum]
    _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log
          (cleanMertensConstant * Real.log (N : ℝ)) +
          1 + 8 * C * Real.log 2) := by
      rw [Real.exp_le_exp]
      simp_rw [add_assoc]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hfirst : (∑ p ∈ P, 1 / (2 * (p : ℝ))) ≤
          (1 / 2 : ℝ) * Real.log
            (cleanMertensConstant * Real.log (N : ℝ)) := by
        calc
          (∑ p ∈ P, 1 / (2 * (p : ℝ))) =
              (1 / 2 : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            ring
          _ ≤ (1 / 2 : ℝ) * Real.log
              (cleanMertensConstant * Real.log (N : ℝ)) := by
            gcongr
            simpa [hP] using hrec
      linarith

/-- Explicit square-root logarithmic saving for every nonnegative
multiplicative logarithmic-error `tau`-inverse weight. -/
theorem mean_le_sqrt_log
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, w n) ≤
      ((HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
        Real.exp (1 + 8 * C * Real.log 2) *
          Real.sqrt cleanMertensConstant) *
        (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
  have hC1 : 0 ≤ 1 + C := by linarith [hw.C_nonneg]
  have hhr := HalberstamComplete448.halberstam_richert_explicit
    w hw.map_zero hw.map_one hw.map_mul_of_coprime hw.nonneg
    (1 + C) 1 hC1 (by norm_num) (by norm_num)
    (fun p hp j => by
      simpa using hw.prime_pow_le_one_add_C hp (show 1 ≤ j + 1 by omega))
    N (by omega)
  have heuler := eulerProduct_le hw N hN
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 3) hN))
  have hfac : 0 ≤
      (HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
        (N : ℝ) / Real.log (N : ℝ) := by
    have hm := HalberstamScratch.explicitMassConstant_nonneg hC1
      (show (0 : ℝ) ≤ 1 by norm_num)
    positivity
  have hraw := hhr.trans (mul_le_mul_of_nonneg_left heuler hfac)
  have hthree : 0 < cleanMertensConstant * Real.log (N : ℝ) :=
    mul_pos cleanMertensConstant_pos hlogN
  have hexp_half :
      Real.exp ((1 / 2 : ℝ) * Real.log
          (cleanMertensConstant * Real.log (N : ℝ))) =
        Real.sqrt (cleanMertensConstant * Real.log (N : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hthree]
    congr 1
    ring
  have hsqrt_mul :
      Real.sqrt (cleanMertensConstant * Real.log (N : ℝ)) =
        Real.sqrt cleanMertensConstant * Real.sqrt (Real.log (N : ℝ)) := by
    rw [Real.sqrt_mul cleanMertensConstant_pos.le]
  have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
    Real.sqrt_pos.mpr hlogN
  let s : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hs : 0 < s := by simpa [s] using hsqrt_pos
  have hsquare : s ^ 2 = Real.log (N : ℝ) := by
    simpa [s] using Real.sq_sqrt hlogN.le
  have hquot :
      (N : ℝ) / Real.log (N : ℝ) * s = (N : ℝ) / s := by
    rw [← hsquare]
    field_simp [hs.ne']
  have hexp_split :
      Real.exp ((1 / 2 : ℝ) * Real.log
          (cleanMertensConstant * Real.log (N : ℝ)) +
          1 + 8 * C * Real.log 2) =
        Real.exp ((1 / 2 : ℝ) * Real.log
          (cleanMertensConstant * Real.log (N : ℝ))) *
          Real.exp (1 + 8 * C * Real.log 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (∑ n ∈ Finset.Icc 1 N, w n) ≤
        (HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
          (N : ℝ) / Real.log (N : ℝ) *
          Real.exp ((1 / 2 : ℝ) * Real.log
            (cleanMertensConstant * Real.log (N : ℝ)) +
            1 + 8 * C * Real.log 2) := hraw
    _ = ((HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
          Real.exp (1 + 8 * C * Real.log 2) *
            Real.sqrt cleanMertensConstant) *
          (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
      rw [hexp_split, hexp_half, hsqrt_mul]
      change
        (HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
              (N : ℝ) / Real.log (N : ℝ) *
              (Real.sqrt cleanMertensConstant * s *
                Real.exp (1 + 8 * C * Real.log 2)) =
            (HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
              Real.exp (1 + 8 * C * Real.log 2) *
                Real.sqrt cleanMertensConstant *
              (N : ℝ) / s
      calc
        (HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
              (N : ℝ) / Real.log (N : ℝ) *
              (Real.sqrt cleanMertensConstant * s *
                Real.exp (1 + 8 * C * Real.log 2)) =
            (HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
              Real.exp (1 + 8 * C * Real.log 2) *
                Real.sqrt cleanMertensConstant *
              ((N : ℝ) / Real.log (N : ℝ) * s) := by ring
        _ = (HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
              Real.exp (1 + 8 * C * Real.log 2) *
                Real.sqrt cleanMertensConstant *
              ((N : ℝ) / s) := by rw [hquot]
        _ = ((HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
              Real.exp (1 + 8 * C * Real.log 2) *
                Real.sqrt cleanMertensConstant) *
              (N : ℝ) / s := by ring

/-- The constant in `mean_le_sqrt_log`, named for dyadic consumers. -/
noncomputable def meanConstant (C : ℝ) : ℝ :=
  (HalberstamScratch.explicitMassConstant (1 + C) 1 + 1) *
    Real.exp (1 + 8 * C * Real.log 2) *
      Real.sqrt cleanMertensConstant

lemma meanConstant_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ meanConstant C := by
  have hm := HalberstamScratch.explicitMassConstant_nonneg
    (show 0 ≤ 1 + C by linarith) (show (0 : ℝ) ≤ 1 by norm_num)
  unfold meanConstant
  positivity

/-- Dyadic form of the ordinary mean bound.  This is the exact `k^(-1/2)`
input expected for the output correction weight in the third
Erdős--Tenenbaum mean-value application. -/
theorem mean_dyadic_le
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    (k : ℕ) (hk : 1 ≤ k) :
    (∑ n ∈ Finset.Icc 1 (2 ^ (k + 2)), w n) ≤
      (4 * meanConstant C / Real.sqrt (Real.log 2)) *
        ((2 ^ k : ℕ) : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2) := by
  let N : ℕ := 2 ^ (k + 2)
  have hN : 3 ≤ N := by
    dsimp [N]
    have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hmain := mean_le_sqrt_log hw N hN
  change (∑ n ∈ Finset.Icc 1 N, w n) ≤ _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlogN : Real.log (N : ℝ) = ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [N]
    rw [show (((2 ^ (k + 2) : ℕ) : ℝ)) = (2 : ℝ) ^ (k + 2) by norm_num,
      Real.log_pow]
  have hlogs : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [hlogN]
    gcongr
    norm_num
  have hsqrtSmallPos : 0 < Real.sqrt ((k : ℝ) * Real.log 2) :=
    Real.sqrt_pos.mpr (mul_pos hkR hlog2)
  have hsqrtBigPos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
    Real.sqrt_pos.mpr ((mul_pos hkR hlog2).trans_le hlogs)
  have hsqrtLe : Real.sqrt ((k : ℝ) * Real.log 2) ≤
      Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt hlogs
  have hdiv :
      meanConstant C * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) ≤
        meanConstant C * (N : ℝ) /
          Real.sqrt ((k : ℝ) * Real.log 2) := by
    exact div_le_div_of_nonneg_left
      (mul_nonneg (meanConstant_nonneg hw.C_nonneg) (Nat.cast_nonneg N))
      hsqrtSmallPos hsqrtLe
  have hNcast : (N : ℝ) = 4 * ((2 ^ k : ℕ) : ℝ) := by
    dsimp [N]
    norm_num [pow_add]
    ring
  have hsqrtMul :
      Real.sqrt ((k : ℝ) * Real.log 2) =
        Real.sqrt (k : ℝ) * Real.sqrt (Real.log 2) := by
    rw [Real.sqrt_mul hkR.le]
  have hinvSqrt :
      (Real.sqrt (k : ℝ))⁻¹ = (k : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    have hk0 : 0 ≤ (k : ℝ) := hkR.le
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hk0]
  calc
    (∑ n ∈ Finset.Icc 1 N, w n) ≤
        meanConstant C * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
      simpa [meanConstant] using hmain
    _ ≤ meanConstant C * (N : ℝ) /
          Real.sqrt ((k : ℝ) * Real.log 2) := hdiv
    _ = (4 * meanConstant C / Real.sqrt (Real.log 2)) *
          ((2 ^ k : ℕ) : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [hNcast, hsqrtMul, ← hinvSqrt]
      field_simp [Real.sqrt_ne_zero'.mpr hlog2,
        Real.sqrt_ne_zero'.mpr hkR]

end TauInvTypeMean448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/TauInvCorrection448.lean` -/

/-!
Prime-power estimates for the correction factor in Erdős--Tenenbaum
Lemma 2.  The hypotheses `0 ≤ v(p^j) ≤ 1` are exactly what is used in the
two applications in Proposition 3 (the constant weight in the first one and
the truncated Rankin weight in the second one).
-/

namespace TauInvCorrection448

open ErdosTenenbaumLemma2Scratch

/-- A quantitatively convenient version of ``tau-inverse type''.  The
logarithm is retained because this is the error produced literally by the
weighted Euler numerator in Lemma 2. -/
def IsTauInverseLogType (u : ℕ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧
    ∀ {p nu : ℕ}, p.Prime → 1 ≤ nu →
      |u (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ)| ≤
        C * (1 + Real.log (p : ℝ)) / (p : ℝ)

/-- The power-saving interface used by the Proposition 3 consumer. -/
def IsTauInverseType (u : ℕ → ℝ) (C delta : ℝ) : Prop :=
  0 ≤ C ∧ 0 < delta ∧
    ∀ {p nu : ℕ}, p.Prime → 1 ≤ nu →
      |u (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ)| ≤
        C * (p : ℝ) ^ (-delta)

/-- A relative prime-power class.  Unlike an additive asymptotic error, this
controls quotients at arbitrarily large exponents. -/
structure IsTauInverseRelativeType (u : ℕ → ℝ) (A B : ℝ) : Prop where
  A_pos : 0 < A
  A_le_one : A ≤ 1
  one_le_B : 1 ≤ B
  prime_pow_lower : ∀ {p nu : ℕ}, p.Prime → 1 ≤ nu →
    A / ((nu + 1 : ℕ) : ℝ) ≤ u (p ^ nu)
  prime_pow_upper : ∀ {p nu : ℕ}, p.Prime → 1 ≤ nu →
    u (p ^ nu) ≤ B / ((nu + 1 : ℕ) : ℝ)

/-- The scale which occurs naturally in the correction numerator. -/
noncomputable def primeLogScale (p : ℕ) : ℝ :=
  (1 + Real.log (p : ℝ)) / (p : ℝ)

lemma primeLogScale_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ primeLogScale p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  exact div_nonneg (by linarith) hpR.le

lemma primeLogScale_le_one {p : ℕ} (hp : p.Prime) :
    primeLogScale p ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog := Real.log_le_sub_one_of_pos hpR
  rw [primeLogScale, div_le_one hpR]
  linarith

lemma IsTauInverseLogType.prime_pow_le_one_add
    {u : ℕ → ℝ} {C : ℝ} (hu : IsTauInverseLogType u C)
    (huOne : u 1 = 1) {p m : ℕ} (hp : p.Prime) :
    u (p ^ m) ≤ 1 + C := by
  by_cases hm : m = 0
  · subst m
    simp [huOne, hu.1]
  · have hmOne : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have herr := hu.2 hp hmOne
    have hself : u (p ^ m) - 1 / ((m + 1 : ℕ) : ℝ) ≤
        |u (p ^ m) - 1 / ((m + 1 : ℕ) : ℝ)| := le_abs_self _
    have htarget : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      norm_num
    have hscale := primeLogScale_le_one hp
    have herrBound :
        |u (p ^ m) - 1 / ((m + 1 : ℕ) : ℝ)| ≤ C := by
      calc
        |u (p ^ m) - 1 / ((m + 1 : ℕ) : ℝ)|
            ≤ C * (1 + Real.log (p : ℝ)) / (p : ℝ) := herr
        _ = C * primeLogScale p := by rw [primeLogScale]; ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hscale hu.1
        _ = C := mul_one C
    linarith

/-- The elementary dyadic series used to majorize every local tail. -/
lemma dyadic_shifted_weight_summable_and_tsum_le :
    Summable (fun j : ℕ => ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) ∧
      (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) ≤ 8 := by
  have hrnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hj : Summable (fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ j) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hrnorm).summable
  have hg : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two
  have hsplit : (fun j : ℕ => ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) =
      fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ j +
        2 * (1 / 2 : ℝ) ^ j := by
    funext j
    push_cast
    ring
  rw [hsplit]
  refine ⟨hj.add (hg.mul_left 2), ?_⟩
  rw [hj.tsum_add (hg.mul_left 2),
    tsum_coe_mul_geometric_of_norm_lt_one hrnorm]
  rw [show (∑' j : ℕ, 2 * (1 / 2 : ℝ) ^ j) = 4 by
    rw [tsum_mul_left, tsum_geometric_two]
    norm_num]
  norm_num

/-- For a prime `p`, the logarithmically weighted geometric tail beginning
at exponent one is at most `8 (1+log p)/p`. -/
lemma prime_geometric_log_tail
    {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ =>
      (1 / (p : ℝ)) ^ (j + 1) *
        (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) ∧
      (∑' j : ℕ,
        (1 / (p : ℝ)) ^ (j + 1) *
          (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) ≤
        8 * (1 + Real.log (p : ℝ)) / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hr : 0 ≤ (1 / (p : ℝ)) := by positivity
  have hrHalf : (1 / (p : ℝ)) ≤ (1 / 2 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hpTwo
  let major : ℕ → ℝ := fun j =>
    ((1 + Real.log (p : ℝ)) / (p : ℝ)) *
      (((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j)
  have hmajorSummable : Summable major := by
    exact dyadic_shifted_weight_summable_and_tsum_le.1.mul_left
      ((1 + Real.log (p : ℝ)) / (p : ℝ))
  have hpoint : ∀ j : ℕ,
      (1 / (p : ℝ)) ^ (j + 1) *
          (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤ major j := by
    intro j
    have hrpow : (1 / (p : ℝ)) ^ j ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_left₀ hr hrHalf j
    have hweight :
        1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ((j + 2 : ℕ) : ℝ) * (1 + Real.log (p : ℝ)) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg j) hlog]
    rw [pow_succ]
    dsimp [major]
    have hleftNonneg : 0 ≤ (1 / (p : ℝ)) ^ j := pow_nonneg hr _
    calc
      (1 / (p : ℝ)) ^ j * (1 / (p : ℝ)) *
            (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))
          = (1 / (p : ℝ)) *
              ((1 / (p : ℝ)) ^ j *
                (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) := by ring
      _ ≤ (1 / (p : ℝ)) *
              ((1 / (p : ℝ)) ^ j *
                (((j + 2 : ℕ) : ℝ) * (1 + Real.log (p : ℝ)))) := by
            gcongr
      _ ≤ (1 / (p : ℝ)) *
              ((1 / 2 : ℝ) ^ j *
                (((j + 2 : ℕ) : ℝ) * (1 + Real.log (p : ℝ)))) := by
            gcongr
      _ = ((1 + Real.log (p : ℝ)) / (p : ℝ)) *
              (((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by ring
  have hsummable : Summable (fun j : ℕ =>
      (1 / (p : ℝ)) ^ (j + 1) *
        (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) := by
    exact Summable.of_nonneg_of_le
      (fun j => mul_nonneg (pow_nonneg hr _) (by positivity)) hpoint hmajorSummable
  refine ⟨hsummable, (hsummable.tsum_le_tsum hpoint hmajorSummable).trans ?_⟩
  change (∑' j : ℕ, major j) ≤ _
  rw [show (∑' j : ℕ, major j) =
      ((1 + Real.log (p : ℝ)) / (p : ℝ)) *
        (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) by
      exact tsum_mul_left]
  have hfac : 0 ≤ (1 + Real.log (p : ℝ)) / (p : ℝ) := by positivity
  calc
    ((1 + Real.log (p : ℝ)) / (p : ℝ)) *
          (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j)
        ≤ ((1 + Real.log (p : ℝ)) / (p : ℝ)) * 8 := by
          gcongr
          exact dyadic_shifted_weight_summable_and_tsum_le.2
    _ = 8 * (1 + Real.log (p : ℝ)) / (p : ℝ) := by ring

/-- A reusable local-tail estimate from a uniform bound on the prime-power
numerators. -/
lemma weighted_tail_of_uniform_bound
    (u v : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (i : ℕ) (U : ℝ) (hU : 0 ≤ U)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    (hvPowLe : ∀ j : ℕ, v (p ^ j) ≤ 1)
    (huBound : ∀ j : ℕ, u (p ^ (i + (j + 1))) ≤ U) :
    Summable (fun j : ℕ =>
      u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) *
        (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
        ((p ^ (j + 1) : ℕ) : ℝ)) ∧
      (∑' j : ℕ,
        u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) *
          (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
          ((p ^ (j + 1) : ℕ) : ℝ)) ≤
        8 * U * primeLogScale p := by
  let a : ℕ → ℝ := fun j =>
    u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) *
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  let b : ℕ → ℝ := fun j =>
    U * ((1 / (p : ℝ)) ^ (j + 1) *
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))
  have hbSummable : Summable b :=
    (prime_geometric_log_tail hp).1.mul_left U
  have haNonneg : ∀ j, 0 ≤ a j := by
    intro j
    exact div_nonneg
      (mul_nonneg (mul_nonneg (huNonneg _) (hvNonneg _)) (by positivity))
      (Nat.cast_nonneg _)
  have hab : ∀ j, a j ≤ b j := by
    intro j
    have huvLe :
        u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) ≤ U := by
      calc
        u (p ^ (i + (j + 1))) * v (p ^ (j + 1))
            ≤ U * v (p ^ (j + 1)) :=
              mul_le_mul_of_nonneg_right (huBound j) (hvNonneg _)
        _ ≤ U * 1 := mul_le_mul_of_nonneg_left (hvPowLe (j + 1)) hU
        _ = U := mul_one U
    have hweight :
        0 ≤ 1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      have hlog : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      positivity
    have hdenom : (0 : ℝ) < ((p ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hp.pos (j + 1)
    dsimp [a, b]
    calc
      u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) *
            (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
            ((p ^ (j + 1) : ℕ) : ℝ)
          ≤ U * (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
            ((p ^ (j + 1) : ℕ) : ℝ) := by gcongr
      _ = U * ((1 / (p : ℝ)) ^ (j + 1) *
            (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) := by
          simp only [Nat.cast_pow, div_eq_mul_inv]
          ring
  have haSummable : Summable a :=
    Summable.of_nonneg_of_le haNonneg hab hbSummable
  refine ⟨haSummable, ?_⟩
  change (∑' j, a j) ≤ _
  calc
    (∑' j, a j) ≤ ∑' j, b j := haSummable.tsum_le_tsum hab hbSummable
    _ = U * (∑' j : ℕ,
        (1 / (p : ℝ)) ^ (j + 1) *
          (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) := tsum_mul_left
    _ ≤ U * (8 * (1 + Real.log (p : ℝ)) / (p : ℝ)) := by
      gcongr
      exact (prime_geometric_log_tail hp).2
    _ = 8 * U * primeLogScale p := by rw [primeLogScale]; ring

/-- The tail of a weighted shifted Euler numerator.  The estimate is
uniform in the shift exponent `i`. -/
lemma weighted_shifted_tail_summable_and_le
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (huNonneg : ∀ n, 0 ≤ u n)
    (hvNonneg : ∀ n, 0 ≤ v n)
    {C : ℝ} (huType : IsTauInverseLogType u C)
    {p : ℕ} (hp : p.Prime)
    (hvPowLe : ∀ j : ℕ, v (p ^ j) ≤ 1)
    (i : ℕ) :
    Summable (fun j : ℕ =>
      u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) *
        (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
        ((p ^ (j + 1) : ℕ) : ℝ)) ∧
      (∑' j : ℕ,
        u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) *
          (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
          ((p ^ (j + 1) : ℕ) : ℝ)) ≤
        8 * (1 + C) * primeLogScale p := by
  let U : ℝ := 1 + C
  have hC : 0 ≤ C := huType.1
  have hU : 0 ≤ U := by dsimp [U]; linarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  let a : ℕ → ℝ := fun j =>
    u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) *
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  let b : ℕ → ℝ := fun j =>
    U * ((1 / (p : ℝ)) ^ (j + 1) *
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)))
  have hbSummable : Summable b := by
    exact (prime_geometric_log_tail hp).1.mul_left U
  have haNonneg : ∀ j, 0 ≤ a j := by
    intro j
    exact div_nonneg
      (mul_nonneg
        (mul_nonneg (huNonneg _) (hvNonneg _)) (by positivity))
      (Nat.cast_nonneg _)
  have hab : ∀ j, a j ≤ b j := by
    intro j
    have huLe : u (p ^ (i + (j + 1))) ≤ U := by
      exact huType.prime_pow_le_one_add huOne hp
    have huvLe : u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) ≤ U := by
      calc
        u (p ^ (i + (j + 1))) * v (p ^ (j + 1))
            ≤ U * v (p ^ (j + 1)) :=
              mul_le_mul_of_nonneg_right huLe (hvNonneg _)
        _ ≤ U * 1 := mul_le_mul_of_nonneg_left (hvPowLe (j + 1)) hU
        _ = U := mul_one U
    have hweight :
        0 ≤ 1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by positivity
    have hdenom : (0 : ℝ) < ((p ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hp.pos (j + 1)
    dsimp [a, b]
    calc
      u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) *
            (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
            ((p ^ (j + 1) : ℕ) : ℝ)
          ≤ U *
            (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
            ((p ^ (j + 1) : ℕ) : ℝ) := by
              gcongr
      _ = U * ((1 / (p : ℝ)) ^ (j + 1) *
            (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) := by
              simp only [Nat.cast_pow, div_eq_mul_inv]
              ring
  have haSummable : Summable a :=
    Summable.of_nonneg_of_le haNonneg hab hbSummable
  refine ⟨haSummable, ?_⟩
  change (∑' j : ℕ, a j) ≤ _
  calc
    (∑' j : ℕ, a j) ≤ ∑' j : ℕ, b j :=
      haSummable.tsum_le_tsum hab hbSummable
    _ = U * (∑' j : ℕ,
        (1 / (p : ℝ)) ^ (j + 1) *
          (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ))) := by
      exact tsum_mul_left
    _ ≤ U * (8 * (1 + Real.log (p : ℝ)) / (p : ℝ)) := by
      gcongr
      exact (prime_geometric_log_tail hp).2
    _ = 8 * (1 + C) * primeLogScale p := by
      dsimp [U, primeLogScale]
      ring

/-- The unweighted diagonal tail is bounded by the same majorant. -/
lemma diagonal_tail_summable_and_le
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (huNonneg : ∀ n, 0 ≤ u n)
    (hvNonneg : ∀ n, 0 ≤ v n)
    {C : ℝ} (huType : IsTauInverseLogType u C)
    {p : ℕ} (hp : p.Prime)
    (hvPowLe : ∀ j : ℕ, v (p ^ j) ≤ 1) :
    Summable (fun j : ℕ =>
      u (p ^ (j + 1)) * v (p ^ (j + 1)) /
        ((p ^ (j + 1) : ℕ) : ℝ)) ∧
      (∑' j : ℕ,
        u (p ^ (j + 1)) * v (p ^ (j + 1)) /
          ((p ^ (j + 1) : ℕ) : ℝ)) ≤
        8 * (1 + C) * primeLogScale p := by
  let a : ℕ → ℝ := fun j =>
    u (p ^ (j + 1)) * v (p ^ (j + 1)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  let b : ℕ → ℝ := fun j =>
    u (p ^ (0 + (j + 1))) * v (p ^ (j + 1)) *
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  have hb := weighted_shifted_tail_summable_and_le
    u v huOne huNonneg hvNonneg huType hp hvPowLe 0
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have haNonneg : ∀ j, 0 ≤ a j := by
    intro j
    exact div_nonneg (mul_nonneg (huNonneg _) (hvNonneg _))
      (Nat.cast_nonneg _)
  have hab : ∀ j, a j ≤ b j := by
    intro j
    have hbase : 0 ≤ u (p ^ (j + 1)) * v (p ^ (j + 1)) :=
      mul_nonneg (huNonneg _) (hvNonneg _)
    have hdenom : (0 : ℝ) < ((p ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hp.pos (j + 1)
    dsimp [a, b]
    simp only [zero_add]
    apply (div_le_div_iff_of_pos_right hdenom).2
    nlinarith [mul_nonneg (Nat.cast_nonneg (j + 1)) hlog]
  have haSummable : Summable a :=
    Summable.of_nonneg_of_le haNonneg hab hb.1
  refine ⟨haSummable, (haSummable.tsum_le_tsum hab hb.1).trans ?_⟩
  exact hb.2

/-- A purely ordered-field estimate which turns bounds for the two local
tails into a bound for the normalized correction factor. -/
lemma normalized_ratio_error
    {N D u0 t nTail dTail : ℝ}
    (hN : N = u0 + nTail) (hD : D = 1 + dTail)
    (hn : 0 ≤ nTail) (hd : 0 ≤ dTail)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |N / D - t| ≤ |u0 - t| + nTail + dTail := by
  have hDone : 1 ≤ D := by rw [hD]; linarith
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hDone
  have hrewrite :
      N / D - t = ((u0 - t) + (nTail - t * dTail)) / D := by
    rw [hN, hD]
    field_simp [ne_of_gt hDpos]
    ring
  rw [hrewrite, abs_div, abs_of_pos hDpos]
  have hdiv :
      |(u0 - t) + (nTail - t * dTail)| / D ≤
        |(u0 - t) + (nTail - t * dTail)| := by
    rw [div_le_iff₀ hDpos]
    have habs : 0 ≤ |(u0 - t) + (nTail - t * dTail)| := abs_nonneg _
    nlinarith [mul_nonneg habs (sub_nonneg.mpr hDone)]
  calc
    |(u0 - t) + (nTail - t * dTail)| / D
        ≤ |(u0 - t) + (nTail - t * dTail)| := hdiv
    _ ≤ |u0 - t| + |nTail - t * dTail| := abs_add_le _ _
    _ ≤ |u0 - t| + (nTail + t * dTail) := by
      gcongr
      calc
        |nTail - t * dTail| = |nTail + -(t * dTail)| := by ring
        _ ≤ |nTail| + |-(t * dTail)| := abs_add_le _ _
        _ = nTail + t * dTail := by
          rw [abs_of_nonneg hn, abs_neg, abs_of_nonneg (mul_nonneg ht0 hd)]
    _ ≤ |u0 - t| + nTail + dTail := by
      nlinarith [mul_le_mul_of_nonneg_right ht1 hd]

/-- Local closure under the correction operation in Lemma 2.  The explicit
constant is immaterial analytically; what matters is that it is independent
of both the prime and the exponent. -/
theorem eulerCorrection_isTauInverseLogType_local
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {C : ℝ} (huType : IsTauInverseLogType u C)
    {p nu : ℕ} (hp : p.Prime) (hnu : 1 ≤ nu)
    (hvPowLe : ∀ j : ℕ, v (p ^ j) ≤ 1) :
    |eulerCorrection u v p nu - 1 / ((nu + 1 : ℕ) : ℝ)| ≤
      (16 + 17 * C) * primeLogScale p := by
  let target : ℝ := 1 / ((nu + 1 : ℕ) : ℝ)
  let nTail : ℝ := ∑' j : ℕ,
    u (p ^ (nu + (j + 1))) * v (p ^ (j + 1)) *
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  let dTail : ℝ := ∑' j : ℕ,
    u (p ^ (j + 1)) * v (p ^ (j + 1)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  have hnInfo := weighted_shifted_tail_summable_and_le
    u v huOne huNonneg hvNonneg huType hp hvPowLe nu
  have hdInfo := diagonal_tail_summable_and_le
    u v huOne huNonneg hvNonneg huType hp hvPowLe
  have hnNonneg : 0 ≤ nTail := by
    dsimp [nTail]
    exact tsum_nonneg fun j =>
      div_nonneg
        (mul_nonneg (mul_nonneg (huNonneg _) (hvNonneg _)) (by positivity))
        (Nat.cast_nonneg _)
  have hdNonneg : 0 ≤ dTail := by
    dsimp [dTail]
    exact tsum_nonneg fun j =>
      div_nonneg (mul_nonneg (huNonneg _) (hvNonneg _)) (Nat.cast_nonneg _)
  have hnLe : nTail ≤ 8 * (1 + C) * primeLogScale p := by
    exact hnInfo.2
  have hdLe : dTail ≤ 8 * (1 + C) * primeLogScale p := by
    exact hdInfo.2
  have hweighted : Summable (fun j : ℕ =>
      u (p ^ (nu + j)) * v (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ)) := by
    apply (summable_nat_add_iff (f := fun j : ℕ =>
      u (p ^ (nu + j)) * v (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ)) 1).mp
    simpa [Nat.add_assoc] using hnInfo.1
  have hdiag : Summable (fun j : ℕ =>
      u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)) := by
    apply (summable_nat_add_iff (f := fun j : ℕ =>
      u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)) 1).mp
    exact hdInfo.1
  have hNsplit : weightedShiftedEuler u v p nu = u (p ^ nu) + nTail := by
    unfold weightedShiftedEuler
    rw [hweighted.tsum_eq_zero_add]
    simp only [add_zero, pow_zero, hvOne, Nat.cast_zero, zero_mul, add_zero,
      mul_one, Nat.cast_one, div_one]
    rfl
  have hDsplit : diagonalEuler u v p = 1 + dTail := by
    unfold diagonalEuler
    rw [hdiag.tsum_eq_zero_add]
    simp only [pow_zero, huOne, hvOne, mul_one, Nat.cast_one, div_one]
    rfl
  have htarget0 : 0 ≤ target := by dsimp [target]; positivity
  have htarget1 : target ≤ 1 := by
    dsimp [target]
    rw [div_le_one (by positivity)]
    norm_num
  have hratio := normalized_ratio_error hNsplit hDsplit
    hnNonneg hdNonneg htarget0 htarget1
  have huErr : |u (p ^ nu) - target| ≤ C * primeLogScale p := by
    dsimp [target, primeLogScale]
    convert huType.2 hp hnu using 1
    ring
  rw [eulerCorrection]
  refine hratio.trans ?_
  have hscale0 := primeLogScale_nonneg hp
  have hC := huType.1
  calc
    |u (p ^ nu) - target| + nTail + dTail
        ≤ C * primeLogScale p +
            8 * (1 + C) * primeLogScale p +
            8 * (1 + C) * primeLogScale p := by
          gcongr
    _ = (16 + 17 * C) * primeLogScale p := by ring

/-- Relative prime-power bounds are preserved by one local correction. -/
theorem eulerCorrection_relative_local
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {A B : ℝ} (huRel : IsTauInverseRelativeType u A B)
    {p nu : ℕ} (hp : p.Prime) (hnu : 1 ≤ nu)
    (hvPowLe : ∀ j : ℕ, v (p ^ j) ≤ 1) :
    A / ((1 + 8 * B) * ((nu + 1 : ℕ) : ℝ)) ≤
        eulerCorrection u v p nu ∧
      eulerCorrection u v p nu ≤ B * 9 / ((nu + 1 : ℕ) : ℝ) := by
  let q : ℝ := ((nu + 1 : ℕ) : ℝ)
  let U : ℝ := B / q
  let nTail : ℝ := ∑' j : ℕ,
    u (p ^ (nu + (j + 1))) * v (p ^ (j + 1)) *
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  let dTail : ℝ := ∑' j : ℕ,
    u (p ^ (j + 1)) * v (p ^ (j + 1)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  have hB0 : 0 ≤ B := huRel.one_le_B.trans' zero_le_one
  have hq : 0 < q := by dsimp [q]; positivity
  have hU : 0 ≤ U := div_nonneg hB0 hq.le
  have huShiftBound : ∀ j : ℕ, u (p ^ (nu + (j + 1))) ≤ U := by
    intro j
    have hExp : 1 ≤ nu + (j + 1) := by omega
    have hu := huRel.prime_pow_upper hp hExp
    have hden : q ≤ (((nu + (j + 1) + 1 : ℕ) : ℝ)) := by
      dsimp [q]
      exact_mod_cast (show nu + 1 ≤ nu + (j + 1) + 1 by omega)
    calc
      u (p ^ (nu + (j + 1)))
          ≤ B / (((nu + (j + 1) + 1 : ℕ) : ℝ)) := hu
      _ ≤ B / q := by
        exact div_le_div_of_nonneg_left hB0 hq hden
      _ = U := rfl
  have hnInfo := weighted_tail_of_uniform_bound u v hp nu U hU
    huNonneg hvNonneg hvPowLe huShiftBound
  have huDiagBound : ∀ j : ℕ, u (p ^ (0 + (j + 1))) ≤ B := by
    intro j
    simp only [zero_add]
    have hu := huRel.prime_pow_upper hp (show 1 ≤ j + 1 by omega)
    have hden : (1 : ℝ) ≤ (((j + 1 + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (show 1 ≤ j + 1 + 1 by omega)
    exact hu.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith))
  have hdWeighted := weighted_tail_of_uniform_bound u v hp 0 B hB0
    huNonneg hvNonneg hvPowLe huDiagBound
  let dw : ℕ → ℝ := fun j =>
    u (p ^ (0 + (j + 1))) * v (p ^ (j + 1)) *
      (1 + ((j + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  let da : ℕ → ℝ := fun j =>
    u (p ^ (j + 1)) * v (p ^ (j + 1)) /
      ((p ^ (j + 1) : ℕ) : ℝ)
  have hdaNonneg : ∀ j, 0 ≤ da j := by
    intro j
    exact div_nonneg (mul_nonneg (huNonneg _) (hvNonneg _)) (Nat.cast_nonneg _)
  have hdaLe : ∀ j, da j ≤ dw j := by
    intro j
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hbase : 0 ≤ u (p ^ (j + 1)) * v (p ^ (j + 1)) :=
      mul_nonneg (huNonneg _) (hvNonneg _)
    have hden : (0 : ℝ) < ((p ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hp.pos (j + 1)
    dsimp [da, dw]
    simp only [zero_add]
    apply (div_le_div_iff_of_pos_right hden).2
    nlinarith [mul_nonneg (Nat.cast_nonneg (j + 1)) hlog]
  have hdaSummable : Summable da :=
    Summable.of_nonneg_of_le hdaNonneg hdaLe hdWeighted.1
  have hdLeWeighted : (∑' j, da j) ≤ ∑' j, dw j :=
    hdaSummable.tsum_le_tsum hdaLe hdWeighted.1
  have hnNonneg : 0 ≤ nTail := by
    dsimp [nTail]
    exact tsum_nonneg fun j =>
      div_nonneg
        (mul_nonneg (mul_nonneg (huNonneg _) (hvNonneg _)) (by positivity))
        (Nat.cast_nonneg _)
  have hdNonneg : 0 ≤ dTail := by
    change 0 ≤ ∑' j, da j
    exact tsum_nonneg hdaNonneg
  have hscale := primeLogScale_le_one hp
  have hnLe : nTail ≤ 8 * U := by
    calc
      nTail ≤ 8 * U * primeLogScale p := hnInfo.2
      _ ≤ 8 * U * 1 := mul_le_mul_of_nonneg_left hscale (mul_nonneg (by norm_num) hU)
      _ = 8 * U := by ring
  have hdLe : dTail ≤ 8 * B := by
    calc
      dTail = ∑' j, da j := rfl
      _ ≤ ∑' j, dw j := hdLeWeighted
      _ ≤ 8 * B * primeLogScale p := hdWeighted.2
      _ ≤ 8 * B * 1 := mul_le_mul_of_nonneg_left hscale (mul_nonneg (by norm_num) hB0)
      _ = 8 * B := by ring
  have hweighted : Summable (fun j : ℕ =>
      u (p ^ (nu + j)) * v (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ)) := by
    apply (summable_nat_add_iff (f := fun j : ℕ =>
      u (p ^ (nu + j)) * v (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ)) 1).mp
    simpa [Nat.add_assoc] using hnInfo.1
  have hdiag : Summable (fun j : ℕ =>
      u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)) := by
    apply (summable_nat_add_iff (f := fun j : ℕ =>
      u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)) 1).mp
    simpa [da] using hdaSummable
  have hNsplit : weightedShiftedEuler u v p nu = u (p ^ nu) + nTail := by
    unfold weightedShiftedEuler
    rw [hweighted.tsum_eq_zero_add]
    simp only [add_zero, pow_zero, hvOne, Nat.cast_zero, zero_mul, add_zero,
      mul_one, Nat.cast_one, div_one]
    rfl
  have hDsplit : diagonalEuler u v p = 1 + dTail := by
    unfold diagonalEuler
    rw [hdiag.tsum_eq_zero_add]
    simp only [pow_zero, huOne, hvOne, mul_one, Nat.cast_one, div_one]
    rfl
  let N := weightedShiftedEuler u v p nu
  let D := diagonalEuler u v p
  have hN0 : 0 ≤ N := weightedShiftedEuler_nonneg u v huNonneg hvNonneg hp nu
  have hDOne : 1 ≤ D := by dsimp [D]; rw [hDsplit]; linarith
  have hDpos : 0 < D := zero_lt_one.trans_le hDOne
  have hDupper : D ≤ 1 + 8 * B := by dsimp [D]; rw [hDsplit]; linarith
  have huLower := huRel.prime_pow_lower hp hnu
  have huUpper := huRel.prime_pow_upper hp hnu
  have hNlower : A / q ≤ N := by dsimp [N, q]; rw [hNsplit]; linarith
  have hNupper : N ≤ B * 9 / q := by
    dsimp [N]
    rw [hNsplit]
    dsimp [U] at hnLe
    dsimp [q] at huUpper ⊢
    have : 0 < (((nu + 1 : ℕ) : ℝ)) := by positivity
    calc
      u (p ^ nu) + nTail
          ≤ B / (((nu + 1 : ℕ) : ℝ)) + 8 * (B / (((nu + 1 : ℕ) : ℝ))) :=
            add_le_add huUpper hnLe
      _ = B * 9 / (((nu + 1 : ℕ) : ℝ)) := by ring
  rw [eulerCorrection]
  change A / ((1 + 8 * B) * q) ≤ N / D ∧ N / D ≤ B * 9 / q
  constructor
  · rw [le_div_iff₀ hDpos]
    calc
      A / ((1 + 8 * B) * q) * D
          ≤ A / ((1 + 8 * B) * q) * (1 + 8 * B) := by
            have hden : 0 ≤ (1 + 8 * B) * q :=
              mul_nonneg (by nlinarith) hq.le
            exact mul_le_mul_of_nonneg_left hDupper
              (div_nonneg huRel.A_pos.le hden)
      _ = A / q := by
        have hden : 0 < 1 + 8 * B := by nlinarith
        field_simp [ne_of_gt hden, ne_of_gt hq]
      _ ≤ N := hNlower
  · calc
      N / D ≤ N := by
        rw [div_le_iff₀ hDpos]
        nlinarith [mul_nonneg hN0 (sub_nonneg.mpr hDOne)]
      _ ≤ B * 9 / q := hNupper

/-- The multiplicative correction weight assembled from the local factors
of Lemma 2. -/
noncomputable def correctionWeight
    (u v : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else n.factorization.prod fun p i =>
    if i = 0 then 1 else eulerCorrection u v p i

@[simp] lemma correctionWeight_zero (u v : ArithmeticFunction ℝ) :
    correctionWeight u v 0 = 0 := by simp [correctionWeight]

lemma correctionWeight_nonneg
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {C : ℝ} (huType : IsTauInverseLogType u C)
    (hvPowLe : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, v (p ^ j) ≤ 1)
    (n : ℕ) :
    0 ≤ correctionWeight u v n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  rw [correctionWeight, if_neg hn]
  change 0 ≤ ∏ p ∈ n.factorization.support,
    (if n.factorization p = 0 then 1
      else eulerCorrection u v p (n.factorization p))
  apply Finset.prod_nonneg
  intro p hpSupport
  split_ifs with hi0
  · norm_num
  · have hpMem : p ∈ n.primeFactors := by
      simpa only [Nat.support_factorization] using hpSupport
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    have hdInfo := diagonal_tail_summable_and_le
      u v huOne huNonneg hvNonneg huType hpPrime (hvPowLe hpPrime)
    have hdiag : Summable (fun j : ℕ =>
        u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)) := by
      apply (summable_nat_add_iff (f := fun j : ℕ =>
        u (p ^ j) * v (p ^ j) / ((p ^ j : ℕ) : ℝ)) 1).mp
      exact hdInfo.1
    exact eulerCorrection_nonneg u v huOne hvOne huNonneg hvNonneg
      hpPrime (n.factorization p) hdiag

lemma correctionWeight_prime_pow
    (u v : ArithmeticFunction ℝ) {p nu : ℕ}
    (hp : p.Prime) (hnu : 1 ≤ nu) :
    correctionWeight u v (p ^ nu) = eulerCorrection u v p nu := by
  have hnu0 : nu ≠ 0 := Nat.one_le_iff_ne_zero.mp hnu
  have hpnu0 : p ^ nu ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [correctionWeight, if_neg hpnu0, hp.factorization_pow]
  rw [Finsupp.prod_single_index (by simp)]
  simp [hnu0]

/-- Uniform closure of the logarithmic tau-inverse class under the full
multiplicative correction operation. -/
theorem correctionWeight_isTauInverseLogType
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {C : ℝ} (huType : IsTauInverseLogType u C)
    (hvPowLe : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, v (p ^ j) ≤ 1) :
    IsTauInverseLogType (correctionWeight u v) (16 + 17 * C) := by
  refine ⟨by nlinarith [huType.1], ?_⟩
  intro p nu hp hnu
  rw [correctionWeight_prime_pow u v hp hnu]
  simpa [primeLogScale, mul_div_assoc] using
    (eulerCorrection_isTauInverseLogType_local
      u v huOne hvOne huNonneg hvNonneg huType hp hnu (hvPowLe hp))

/-- Global relative class of the multiplicative correction weight. -/
theorem correctionWeight_isTauInverseRelativeType
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {A B : ℝ} (huRel : IsTauInverseRelativeType u A B)
    (hvPowLe : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, v (p ^ j) ≤ 1) :
    IsTauInverseRelativeType (correctionWeight u v)
      (A / (1 + 8 * B)) (9 * B) := by
  have hden : 0 < 1 + 8 * B := by nlinarith [huRel.one_le_B]
  refine
    { A_pos := div_pos huRel.A_pos hden
      A_le_one := by
        rw [div_le_one hden]
        linarith [huRel.A_le_one, huRel.one_le_B]
      one_le_B := by nlinarith [huRel.one_le_B]
      prime_pow_lower := ?_
      prime_pow_upper := ?_ }
  · intro p nu hp hnu
    rw [correctionWeight_prime_pow u v hp hnu]
    have hlocal := (eulerCorrection_relative_local u v huOne hvOne huNonneg
      hvNonneg huRel hp hnu (hvPowLe hp)).1
    calc
      (A / (1 + 8 * B)) / (((nu + 1 : ℕ) : ℝ)) =
          A / ((1 + 8 * B) * (((nu + 1 : ℕ) : ℝ))) := by
            have hq : (0 : ℝ) < ((nu + 1 : ℕ) : ℝ) := by positivity
            field_simp [ne_of_gt hden, ne_of_gt hq]
      _ ≤ eulerCorrection u v p nu := hlocal
  · intro p nu hp hnu
    rw [correctionWeight_prime_pow u v hp hnu]
    have hlocal := (eulerCorrection_relative_local u v huOne hvOne huNonneg
      hvNonneg huRel hp hnu (hvPowLe hp)).2
    calc
      eulerCorrection u v p nu ≤ B * 9 / (((nu + 1 : ℕ) : ℝ)) := hlocal
      _ = (9 * B) / (((nu + 1 : ℕ) : ℝ)) := by ring

/-- Relative bounds give the exact normalized local hypothesis required by
the unconditional HR Lemma 2 engine, with `lambda₂ = 1`. -/
theorem relative_normalized_prime_power_ratio
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (huNonneg : ∀ n, 0 ≤ u n)
    (_hvNonneg : ∀ n, 0 ≤ v n)
    {A B : ℝ} (huRel : IsTauInverseRelativeType u A B)
    {p : ℕ} (hp : p.Prime)
    (hvPowLe : ∀ j : ℕ, v (p ^ j) ≤ 1)
    (i j : ℕ) :
    u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) /
        u (p ^ i) ≤ B / A := by
  let q : ℝ := ((i + 1 : ℕ) : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hAq : 0 < A / q := div_pos huRel.A_pos hq
  have hdenLower : A / q ≤ u (p ^ i) := by
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero, huOne]
      dsimp [q]
      simpa using huRel.A_le_one
    · exact huRel.prime_pow_lower hp (Nat.one_le_iff_ne_zero.mpr hi)
  have hdenPos : 0 < u (p ^ i) := hAq.trans_le hdenLower
  have hnumUpper : u (p ^ (i + (j + 1))) ≤ B / q := by
    have hExp : 1 ≤ i + (j + 1) := by omega
    have hu := huRel.prime_pow_upper hp hExp
    have hqden : q ≤ (((i + (j + 1) + 1 : ℕ) : ℝ)) := by
      dsimp [q]
      exact_mod_cast (show i + 1 ≤ i + (j + 1) + 1 by omega)
    exact hu.trans (div_le_div_of_nonneg_left
      (huRel.one_le_B.trans' zero_le_one) hq hqden)
  have hnumNonneg := huNonneg (p ^ (i + (j + 1)))
  have hprodUpper :
      u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) ≤ B / q := by
    calc
      u (p ^ (i + (j + 1))) * v (p ^ (j + 1))
          ≤ u (p ^ (i + (j + 1))) * 1 :=
            mul_le_mul_of_nonneg_left (hvPowLe (j + 1)) hnumNonneg
      _ = u (p ^ (i + (j + 1))) := mul_one _
      _ ≤ B / q := hnumUpper
  have hB0 : 0 ≤ B := huRel.one_le_B.trans' zero_le_one
  calc
    u (p ^ (i + (j + 1))) * v (p ^ (j + 1)) / u (p ^ i)
        ≤ (B / q) / u (p ^ i) :=
          div_le_div_of_nonneg_right hprodUpper hdenPos.le
    _ ≤ (B / q) / (A / q) :=
      div_le_div_of_nonneg_left (div_nonneg hB0 hq.le) hAq hdenLower
    _ = B / A := by
      field_simp [ne_of_gt huRel.A_pos, ne_of_gt hq]

/-- The literal logarithmic local error is a power saving.  The exponent
`1/2` is chosen only for convenience. -/
lemma primeLogScale_le_three_rpow_neg_half
    {p : ℕ} (hp : p.Prime) :
    primeLogScale p ≤ 3 * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpOne : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hone : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      _ ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hpOne hhalf.le
  have hlogRaw := Real.log_le_rpow_div (show (0 : ℝ) ≤ p by positivity) hhalf
  have hlog : Real.log (p : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    convert hlogRaw using 1
    field_simp
  have hnum :
      1 + Real.log (p : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    linarith
  rw [primeLogScale]
  calc
    (1 + Real.log (p : ℝ)) / (p : ℝ)
        ≤ (3 * (p : ℝ) ^ (1 / 2 : ℝ)) / (p : ℝ) :=
          div_le_div_of_nonneg_right hnum hpR.le
    _ = 3 * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = (1 / 2 : ℝ) - 1 by ring,
        Real.rpow_sub hpR, Real.rpow_one]
      ring

/-- Conversion from the exact logarithmic error class to the power-saving
interface used by the rest of Proposition 3. -/
lemma IsTauInverseLogType.isTauInverseType
    {u : ℕ → ℝ} {C : ℝ} (hu : IsTauInverseLogType u C) :
    IsTauInverseType u (3 * C) (1 / 2) := by
  refine ⟨mul_nonneg (by norm_num) hu.1, by norm_num, ?_⟩
  intro p nu hp hnu
  have hlocal := hu.2 hp hnu
  have hscale := primeLogScale_le_three_rpow_neg_half hp
  calc
    |u (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ)|
        ≤ C * primeLogScale p := by
          simpa [primeLogScale, mul_div_assoc] using hlocal
    _ ≤ C * (3 * (p : ℝ) ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hscale hu.1
    _ = 3 * C * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- A pointwise maximum is a convenient local envelope for hybrid weights
which use one correction below a cutoff and another one above it. -/
lemma max_isTauInverseLogType
    {w₁ w₂ : ℕ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsTauInverseLogType w₁ C₁)
    (h₂ : IsTauInverseLogType w₂ C₂) :
    IsTauInverseLogType (fun n => max (w₁ n) (w₂ n)) (max C₁ C₂) := by
  refine ⟨h₁.1.trans (le_max_left _ _), ?_⟩
  intro p nu hp hnu
  have hs := primeLogScale_nonneg hp
  change |max (w₁ (p ^ nu)) (w₂ (p ^ nu)) -
      1 / ((nu + 1 : ℕ) : ℝ)| ≤
    max C₁ C₂ * (1 + Real.log (p : ℝ)) / (p : ℝ)
  by_cases hw : w₁ (p ^ nu) ≤ w₂ (p ^ nu)
  · rw [max_eq_right hw]
    calc
      |w₂ (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ)|
          ≤ C₂ * (1 + Real.log (p : ℝ)) / (p : ℝ) := h₂.2 hp hnu
      _ = C₂ * primeLogScale p := by rw [primeLogScale]; ring
      _ ≤ max C₁ C₂ * primeLogScale p :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hs
      _ = max C₁ C₂ * (1 + Real.log (p : ℝ)) / (p : ℝ) := by
        rw [primeLogScale]
        ring
  · have hw' : w₂ (p ^ nu) ≤ w₁ (p ^ nu) := le_of_not_ge hw
    rw [max_eq_left hw']
    calc
      |w₁ (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ)|
          ≤ C₁ * (1 + Real.log (p : ℝ)) / (p : ℝ) := h₁.2 hp hnu
      _ = C₁ * primeLogScale p := by rw [primeLogScale]; ring
      _ ≤ max C₁ C₂ * primeLogScale p :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hs
      _ = max C₁ C₂ * (1 + Real.log (p : ℝ)) / (p : ℝ) := by
        rw [primeLogScale]
        ring

/-! ## Bridge to the mean-value package's bundled interface -/

lemma one_add_log_le_three_log {p : ℕ} (hp : p.Prime) :
    1 + Real.log (p : ℝ) ≤ 3 * Real.log (p : ℝ) := by
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlogMon : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) hpTwo
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  linarith

/-- The multiplicative prime-power maximum used to dominate a hybrid shift
factor: below a cutoff it may use one weight and above it the other. -/
noncomputable def maxPrimePowerWeight
    (w₁ w₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else n.factorization.prod fun p i =>
    if i = 0 then 1 else max (w₁ (p ^ i)) (w₂ (p ^ i))

lemma maxPrimePowerWeight_prime_pow
    (w₁ w₂ : ℕ → ℝ) {p nu : ℕ}
    (hp : p.Prime) (hnu : 1 ≤ nu) :
    maxPrimePowerWeight w₁ w₂ (p ^ nu) =
      max (w₁ (p ^ nu)) (w₂ (p ^ nu)) := by
  have hnu0 : nu ≠ 0 := Nat.one_le_iff_ne_zero.mp hnu
  have hpnu0 : p ^ nu ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [maxPrimePowerWeight, if_neg hpnu0, hp.factorization_pow]
  rw [Finsupp.prod_single_index (by simp)]
  simp [hnu0]

/-- The multiplicative prime-power maximum preserves relative bounds. -/
theorem maxPrimePowerWeight_isTauInverseRelativeType
    {w₁ w₂ : ℕ → ℝ} {A₁ B₁ A₂ B₂ : ℝ}
    (h₁ : IsTauInverseRelativeType w₁ A₁ B₁)
    (h₂ : IsTauInverseRelativeType w₂ A₂ B₂) :
    IsTauInverseRelativeType (maxPrimePowerWeight w₁ w₂)
      (min A₁ A₂) (max B₁ B₂) := by
  refine
    { A_pos := lt_min h₁.A_pos h₂.A_pos
      A_le_one := (min_le_left A₁ A₂).trans h₁.A_le_one
      one_le_B := h₁.one_le_B.trans (le_max_left B₁ B₂)
      prime_pow_lower := ?_
      prime_pow_upper := ?_ }
  · intro p nu hp hnu
    rw [maxPrimePowerWeight_prime_pow w₁ w₂ hp hnu]
    have hq : (0 : ℝ) < ((nu + 1 : ℕ) : ℝ) := by positivity
    calc
      min A₁ A₂ / (((nu + 1 : ℕ) : ℝ))
          ≤ A₁ / (((nu + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (min_le_left _ _) hq.le
      _ ≤ w₁ (p ^ nu) := h₁.prime_pow_lower hp hnu
      _ ≤ max (w₁ (p ^ nu)) (w₂ (p ^ nu)) := le_max_left _ _
  · intro p nu hp hnu
    rw [maxPrimePowerWeight_prime_pow w₁ w₂ hp hnu]
    have hq : (0 : ℝ) < ((nu + 1 : ℕ) : ℝ) := by positivity
    apply max_le
    · calc
        w₁ (p ^ nu) ≤ B₁ / (((nu + 1 : ℕ) : ℝ)) :=
          h₁.prime_pow_upper hp hnu
        _ ≤ max B₁ B₂ / (((nu + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hq.le
    · calc
        w₂ (p ^ nu) ≤ B₂ / (((nu + 1 : ℕ) : ℝ)) :=
          h₂.prime_pow_upper hp hnu
        _ ≤ max B₁ B₂ / (((nu + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hq.le

/-- Consumer theorem for the actual hybrid after one correction step. -/
theorem correctionHybrid_isTauInverseRelativeType
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {A B : ℝ} (huRel : IsTauInverseRelativeType u A B)
    (hvPowLe : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, v (p ^ j) ≤ 1) :
    IsTauInverseRelativeType
      (maxPrimePowerWeight (correctionWeight u v) u)
      (min (A / (1 + 8 * B)) A) (max (9 * B) B) :=
  maxPrimePowerWeight_isTauInverseRelativeType
    (correctionWeight_isTauInverseRelativeType u v huOne hvOne huNonneg
      hvNonneg huRel hvPowLe) huRel

end TauInvCorrection448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/WeightedTauInv448.lean` -/

/-!
An explicit mixed quarter/half Euler-product estimate.  The cutoff weight
`2 ^ (-Omega(n, 2^k))` changes the coefficient of `1/p` from `1/2` to
`1/4` below `2^k`.  Since the summation frontier is only `4 * 2^k`, the
remaining quarter-prime mass is bounded elementarily.
-/

namespace WeightedTauInv448

open TauInvTypeMean448

/-- Prime factors below `u`, counted with multiplicity. -/
def omegaBelow (n u : ℕ) : ℕ :=
  (n.primeFactorsList.filter fun p => p < u).length

lemma omegaBelow_prime_pow {p j u : ℕ} (hp : p.Prime) :
    omegaBelow (p ^ j) u = if p < u then j else 0 := by
  rw [omegaBelow, hp.primeFactorsList_pow]
  by_cases hpu : p < u <;> simp [hpu]

/-- `2 ^ (-Omega(n,2^k))`. -/
noncomputable def omegaWeight (k n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(omegaBelow n (2 ^ k) : ℤ))

lemma omegaWeight_nonneg (k n : ℕ) : 0 ≤ omegaWeight k n := by
  exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le

noncomputable def omegaWeightAF (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else omegaWeight k n, by simp⟩

@[simp] lemma omegaWeightAF_one (k : ℕ) : omegaWeightAF k 1 = 1 := by
  simp [omegaWeightAF, omegaWeight, omegaBelow]

lemma omegaWeightAF_nonneg (k n : ℕ) : 0 ≤ omegaWeightAF k n := by
  simp only [omegaWeightAF, ArithmeticFunction.coe_mk]
  split_ifs
  · exact le_rfl
  · exact omegaWeight_nonneg k n

lemma omegaWeightAF_prime_pow {p j k : ℕ} (hp : p.Prime) :
    omegaWeightAF k (p ^ j) =
      if p < 2 ^ k then (2 : ℝ) ^ (-(j : ℤ)) else 1 := by
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [omegaWeightAF, ArithmeticFunction.coe_mk, if_neg hpj, omegaWeight,
    omegaBelow_prime_pow hp]
  by_cases hpk : p < 2 ^ k <;> simp [hpk]

/-- Product of a logarithmic-error divisor-reciprocal weight with the
truncated Rankin weight. -/
noncomputable def weightedFunction (w : ℕ → ℝ) (k n : ℕ) : ℝ :=
  w n * omegaWeightAF k n

lemma weightedFunction_nonneg
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C) (k n : ℕ) :
    0 ≤ weightedFunction w k n :=
  mul_nonneg (hw.nonneg n) (omegaWeightAF_nonneg k n)

/-- A local majorant retaining the quarter coefficient below the cutoff. -/
noncomputable def mixedLocalMajorant (C : ℝ) (k p j : ℕ) : ℝ :=
  if j = 0 then 1
  else if p < 2 ^ k then
    (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) *
      (((2 : ℝ) * p)⁻¹) ^ j
  else
    (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) *
      ((p : ℝ)⁻¹) ^ j

lemma weighted_local_term_le_majorant
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    (k : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ)) ≤
      mixedLocalMajorant C k p j := by
  by_cases hj : j = 0
  · subst j
    simp [mixedLocalMajorant, weightedFunction, hw.map_one]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hpj0 : 0 < (((p ^ j : ℕ) : ℝ)) := by
      exact_mod_cast (Nat.pow_pos hp.pos : 0 < p ^ j)
    have hwupper := hw.prime_pow_upper hp hj1
    have hhalf : 1 / (((j + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast (show 2 ≤ j + 1 by omega))
    have hwupper' : w (p ^ j) ≤
        1 / 2 + C * Real.log (p : ℝ) / (p : ℝ) := by linarith
    by_cases hsmall : p < 2 ^ k
    · have hv : omegaWeightAF k (p ^ j) = ((2 : ℝ)⁻¹) ^ j := by
        rw [omegaWeightAF_prime_pow hp, if_pos hsmall, zpow_neg,
          zpow_natCast, inv_pow]
      rw [weightedFunction, mixedLocalMajorant, if_neg hj, if_pos hsmall, hv]
      calc
        w (p ^ j) * ((2 : ℝ)⁻¹) ^ j / (((p ^ j : ℕ) : ℝ)) ≤
            (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) *
              ((2 : ℝ)⁻¹) ^ j / (((p ^ j : ℕ) : ℝ)) := by
          gcongr
        _ = (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) *
              (((2 : ℝ) * p)⁻¹) ^ j := by
          push_cast
          rw [mul_inv, mul_pow]
          simp only [inv_pow]
          ring
    · have hv : omegaWeightAF k (p ^ j) = 1 := by
        rw [omegaWeightAF_prime_pow hp, if_neg hsmall]
      rw [weightedFunction, mixedLocalMajorant, if_neg hj, if_neg hsmall, hv,
        mul_one]
      calc
        w (p ^ j) / (((p ^ j : ℕ) : ℝ)) ≤
            (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
              (((p ^ j : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hwupper' hpj0.le
        _ = (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) *
              ((p : ℝ)⁻¹) ^ j := by
          push_cast
          simp only [div_eq_mul_inv, inv_pow]

lemma mixedLocalMajorant_summable {C : ℝ} (hC : 0 ≤ C)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Summable (mixedLocalMajorant C k p) := by
  by_cases hsmall : p < 2 ^ k
  · let A : ℝ := 1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)
    let r : ℝ := ((2 : ℝ) * p)⁻¹
    have hr : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg (by dsimp [r]; positivity)]
      dsimp [r]
      apply inv_lt_one_of_one_lt₀
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith
    have hg : Summable (fun j : ℕ => A * r ^ j) :=
      (summable_geometric_of_norm_lt_one hr).mul_left A
    have hs : Summable (fun j : ℕ => if j = 0 then 1 - A else 0) :=
      (hasSum_ite_eq 0 (1 - A)).summable
    have heq : mixedLocalMajorant C k p = fun j : ℕ =>
        A * r ^ j + if j = 0 then 1 - A else 0 := by
      funext j
      by_cases hj : j = 0
      · subst j
        simp [mixedLocalMajorant, A, r]
      · simp [mixedLocalMajorant, A, r, hj, hsmall]
    rw [heq]
    exact hg.add hs
  · let A : ℝ := 1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)
    let r : ℝ := (p : ℝ)⁻¹
    have hr : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg (by dsimp [r]; positivity)]
      dsimp [r]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hg : Summable (fun j : ℕ => A * r ^ j) :=
      (summable_geometric_of_norm_lt_one hr).mul_left A
    have hs : Summable (fun j : ℕ => if j = 0 then 1 - A else 0) :=
      (hasSum_ite_eq 0 (1 - A)).summable
    have heq : mixedLocalMajorant C k p = fun j : ℕ =>
        A * r ^ j + if j = 0 then 1 - A else 0 := by
      funext j
      by_cases hj : j = 0
      · subst j
        simp [mixedLocalMajorant, A, r]
      · simp [mixedLocalMajorant, A, r, hj, hsmall]
    rw [heq]
    exact hg.add hs

lemma weighted_local_summable
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    (k : ℕ) {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ =>
      weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ))) := by
  rw [← summable_norm_iff]
  apply Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      (mixedLocalMajorant_summable hw.C_nonneg hp k)
  rw [Real.norm_of_nonneg
    (div_nonneg (weightedFunction_nonneg hw k _) (by positivity))]
  exact weighted_local_term_le_majorant hw k hp j

lemma mixedLocalMajorant_tsum {C : ℝ} {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑' j : ℕ, mixedLocalMajorant C k p j) =
      if p < 2 ^ k then
        1 + (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
          (2 * (p : ℝ) - 1)
      else
        1 + (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
          ((p : ℝ) - 1) := by
  by_cases hsmall : p < 2 ^ k
  · let A : ℝ := 1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)
    let r : ℝ := ((2 : ℝ) * p)⁻¹
    have hr : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg (by dsimp [r]; positivity)]
      dsimp [r]
      apply inv_lt_one_of_one_lt₀
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith
    have hg : Summable (fun j : ℕ => A * r ^ j) :=
      (summable_geometric_of_norm_lt_one hr).mul_left A
    have hs : Summable (fun j : ℕ => if j = 0 then 1 - A else 0) :=
      (hasSum_ite_eq 0 (1 - A)).summable
    have heq : mixedLocalMajorant C k p = fun j : ℕ =>
        A * r ^ j + if j = 0 then 1 - A else 0 := by
      funext j
      by_cases hj : j = 0
      · subst j
        simp [mixedLocalMajorant, A, r]
      · simp [mixedLocalMajorant, A, r, hj, hsmall]
    rw [heq, hg.tsum_add hs, tsum_mul_left,
      tsum_geometric_of_norm_lt_one hr]
    simp only [tsum_ite_eq, if_pos hsmall]
    dsimp [A, r]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hd : 2 * (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < 2 * p := by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        nlinarith
      linarith
    field_simp [hp0, hd]
    ring
  · let A : ℝ := 1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)
    let r : ℝ := (p : ℝ)⁻¹
    have hr : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg (by dsimp [r]; positivity)]
      dsimp [r]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hg : Summable (fun j : ℕ => A * r ^ j) :=
      (summable_geometric_of_norm_lt_one hr).mul_left A
    have hs : Summable (fun j : ℕ => if j = 0 then 1 - A else 0) :=
      (hasSum_ite_eq 0 (1 - A)).summable
    have heq : mixedLocalMajorant C k p = fun j : ℕ =>
        A * r ^ j + if j = 0 then 1 - A else 0 := by
      funext j
      by_cases hj : j = 0
      · subst j
        simp [mixedLocalMajorant, A, r]
      · simp [mixedLocalMajorant, A, r, hj, hsmall]
    rw [heq, hg.tsum_add hs, tsum_mul_left,
      tsum_geometric_of_norm_lt_one hr]
    simp only [tsum_ite_eq, if_neg hsmall]
    dsimp [A, r]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hd : (p : ℝ) - 1 ≠ 0 := by
      exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
    field_simp [hp0, hd]
    ring

/-- Exponent used for the mixed local Euler factor. -/
noncomputable def mixedLocalExponent (C : ℝ) (k p : ℕ) : ℝ :=
  (if p < 2 ^ k then (1 : ℝ) / (4 * p) else 1 / (2 * p)) +
    1 / ((p : ℝ) * ((p : ℝ) - 1)) +
    2 * C * (Real.log (p : ℝ) / (p : ℝ) ^ 2)

private lemma small_base_le {p : ℕ} (hp : p.Prime) :
    (1 : ℝ) / (2 * (2 * (p : ℝ) - 1)) ≤
      1 / (4 * (p : ℝ)) +
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1pos : 0 < (p : ℝ) - 1 := by linarith
  have hdenSmall : 0 < 4 * ((p : ℝ) - 1) :=
    mul_pos (by norm_num) hp1pos
  have hfirst :
      (1 : ℝ) / (2 * (2 * (p : ℝ) - 1)) ≤
        1 / (4 * ((p : ℝ) - 1)) := by
    apply one_div_le_one_div_of_le hdenSmall
    nlinarith
  have heq :
      (1 : ℝ) / (4 * ((p : ℝ) - 1)) =
        1 / (4 * (p : ℝ)) +
          1 / (4 * (p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [hp0, hp1]
    ring
  have hcorr :
      (1 : ℝ) / (4 * (p : ℝ) * ((p : ℝ) - 1)) ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hp0pos : 0 < (p : ℝ) := by linarith
    have hq : 0 ≤ (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
      div_nonneg zero_le_one (mul_nonneg hp0pos.le hp1pos.le)
    calc
      (1 : ℝ) / (4 * (p : ℝ) * ((p : ℝ) - 1)) =
          (1 / 4 : ℝ) *
            (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        field_simp [hp0, hp1]
      _ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by nlinarith
  rw [heq] at hfirst
  linarith

private lemma large_base_le {p : ℕ} (hp : p.Prime) :
    (1 : ℝ) / (2 * ((p : ℝ) - 1)) ≤
      1 / (2 * (p : ℝ)) +
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  have heq :
      (1 / (2 * (p : ℝ)) +
          1 / ((p : ℝ) * ((p : ℝ) - 1))) -
          1 / (2 * ((p : ℝ) - 1)) =
        1 / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [hp0, hp1] <;> ring_nf
  rw [← sub_nonneg, heq]
  have hp1pos : 0 < (p : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast hp.one_lt)
  exact div_nonneg zero_le_one
    (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hp1pos.le)

lemma weighted_localEuler_le_exp
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    (k : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ,
        weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
      Real.exp (mixedLocalExponent C k p) := by
  have hsum := Summable.tsum_le_tsum
    (fun j => weighted_local_term_le_majorant hw k hp j)
    (weighted_local_summable hw k hp)
    (mixedLocalMajorant_summable hw.C_nonneg hp k)
  rw [mixedLocalMajorant_tsum hp k] at hsum
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp1pos : 0 < (p : ℝ) - 1 := sub_pos.mpr hpR
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR.le
  have herr := error_prime_term_le hw.C_nonneg hp
  by_cases hsmall : p < 2 ^ k
  · rw [if_pos hsmall] at hsum
    have hdenpos : 0 < 2 * (p : ℝ) - 1 := by nlinarith
    have hsplit :
        (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
            (2 * (p : ℝ) - 1) =
          1 / (2 * (2 * (p : ℝ) - 1)) +
            (C * Real.log (p : ℝ) / (p : ℝ)) /
              (2 * (p : ℝ) - 1) := by
      field_simp [hdenpos.ne']
    have herrSmall :
        (C * Real.log (p : ℝ) / (p : ℝ)) /
            (2 * (p : ℝ) - 1) ≤
          C * Real.log (p : ℝ) /
            ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp0pos : 0 < (p : ℝ) := zero_lt_one.trans hpR
      have hnum : 0 ≤ C * Real.log (p : ℝ) / (p : ℝ) :=
        div_nonneg (mul_nonneg hw.C_nonneg hlog) hp0pos.le
      calc
        (C * Real.log (p : ℝ) / (p : ℝ)) /
              (2 * (p : ℝ) - 1) ≤
            (C * Real.log (p : ℝ) / (p : ℝ)) /
              ((p : ℝ) - 1) :=
          div_le_div_of_nonneg_left hnum hp1pos (by linarith)
        _ = C * Real.log (p : ℝ) /
              ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [ne_of_gt (show (0 : ℝ) < p by positivity), hp1pos.ne']
    have hx :
        (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
            (2 * (p : ℝ) - 1) ≤ mixedLocalExponent C k p := by
      rw [hsplit, mixedLocalExponent, if_pos hsmall]
      linarith [small_base_le hp, herrSmall]
    calc
      (∑' j : ℕ,
          weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
          1 + (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
            (2 * (p : ℝ) - 1) := hsum
      _ ≤ 1 + mixedLocalExponent C k p := by linarith
      _ ≤ Real.exp (mixedLocalExponent C k p) := by
        simpa [add_comm] using Real.add_one_le_exp (mixedLocalExponent C k p)
  · rw [if_neg hsmall] at hsum
    have hsplit :
        (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
            ((p : ℝ) - 1) =
          1 / (2 * ((p : ℝ) - 1)) +
            C * Real.log (p : ℝ) /
              ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [ne_of_gt (show (0 : ℝ) < p by positivity), hp1pos.ne']
    have hx :
        (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
            ((p : ℝ) - 1) ≤ mixedLocalExponent C k p := by
      rw [hsplit, mixedLocalExponent, if_neg hsmall]
      linarith [large_base_le hp]
    calc
      (∑' j : ℕ,
          weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
          1 + (1 / 2 + C * Real.log (p : ℝ) / (p : ℝ)) /
            ((p : ℝ) - 1) := hsum
      _ ≤ 1 + mixedLocalExponent C k p := by linarith
      _ ≤ Real.exp (mixedLocalExponent C k p) := by
        simpa [add_comm] using Real.add_one_le_exp (mixedLocalExponent C k p)

private lemma high_quarter_prime_sum_le_one (k : ℕ) :
    Finset.sum (2 ^ (k + 2) + 1).primesBelow
      (fun p : ℕ => if p < 2 ^ k then 0
        else (1 : ℝ) / (4 * (p : ℝ))) ≤ 1 := by
  classical
  let N : ℕ := 2 ^ (k + 2)
  let Y : ℕ := 2 ^ k
  let P : Finset ℕ := (N + 1).primesBelow
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hYcast : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hpoint : ∀ p ∈ P,
      (if p < Y then 0 else (1 : ℝ) / (4 * (p : ℝ))) ≤
        1 / (4 * (Y : ℝ)) := by
    intro p hpP
    by_cases hpY : p < Y
    · simp [hpY]
    · rw [if_neg hpY]
      have hYp : (Y : ℝ) ≤ p := by exact_mod_cast (Nat.le_of_not_gt hpY)
      have hdenY : 0 < 4 * (Y : ℝ) := by positivity
      exact one_div_le_one_div_of_le hdenY (by nlinarith)
  have hcard : P.card ≤ N := by
    have hsub : P ⊆ Finset.Icc 1 N := by
      intro p hpP
      have hp' := Nat.mem_primesBelow.mp hpP
      exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, Nat.le_of_lt_succ hp'.1⟩
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hcalc :
    (∑ p ∈ P, if p < Y then 0 else (1 : ℝ) / (4 * (p : ℝ))) ≤ 1 := by
    calc
      (∑ p ∈ P, if p < Y then 0 else (1 : ℝ) / (4 * (p : ℝ))) ≤
        ∑ _p ∈ P, 1 / (4 * (Y : ℝ)) :=
        Finset.sum_le_sum hpoint
      _ = (P.card : ℝ) * (1 / (4 * (Y : ℝ))) := by simp
      _ ≤ (N : ℝ) * (1 / (4 * (Y : ℝ))) := by
        gcongr
      _ = 1 := by
        have hNY : N = 4 * Y := by simp [N, Y, pow_add, Nat.mul_comm]
        rw [hNY]
        push_cast
        field_simp [ne_of_gt hYcast]
  simpa [P, N, Y] using hcalc

/-- The sum of all mixed local exponents at the dyadic frontier. -/
theorem sum_mixedLocalExponent_le
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ (2 ^ (k + 2) + 1).primesBelow,
        mixedLocalExponent C k p) ≤
      (1 / 4 : ℝ) *
          Real.log (cleanMertensConstant *
            Real.log ((2 ^ (k + 2) : ℕ) : ℝ)) +
        2 + 8 * C * Real.log 2 := by
  classical
  let N : ℕ := 2 ^ (k + 2)
  let Y : ℕ := 2 ^ k
  let P : Finset ℕ := (N + 1).primesBelow
  have hN : 3 ≤ N := by
    dsimp [N]
    have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hP : P = (Finset.Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [P, Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hpN, hp⟩
      exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hpN⟩, hp⟩
    · rintro ⟨⟨_, hpN⟩, hp⟩
      exact ⟨Nat.lt_succ_of_le hpN, hp⟩
  have hbase :
      (∑ p ∈ P, if p < Y then (1 : ℝ) / (4 * (p : ℝ))
        else 1 / (2 * (p : ℝ))) ≤
        (1 / 4 : ℝ) * Real.log
          (cleanMertensConstant * Real.log (N : ℝ)) + 1 := by
    have hsplit :
        (∑ p ∈ P, if p < Y then (1 : ℝ) / (4 * (p : ℝ))
          else 1 / (2 * (p : ℝ))) =
          (1 / 4 : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
            ∑ p ∈ P, if p < Y then 0 else (1 : ℝ) / (4 * (p : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hpP
      by_cases hpY : p < Y <;> simp [hpY]
      <;> ring
    rw [hsplit]
    have hrec := TauInvTypeMean448.reciprocal_prime_sum_upper N hN
    have hhigh := high_quarter_prime_sum_le_one k
    have hrecP : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (cleanMertensConstant * Real.log (N : ℝ)) := by
      simpa [hP] using hrec
    have hrecMul := mul_le_mul_of_nonneg_left hrecP
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hhigh' :
        (∑ p ∈ P, if p < Y then 0 else (1 : ℝ) / (4 * (p : ℝ))) ≤ 1 := by
      simpa [P, N, Y] using hhigh
    linarith
  have hcorr :
      (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
    have hsub : P ⊆ Finset.Icc 2 N := by
      intro p hpP
      have hp' := Nat.mem_primesBelow.mp hpP
      exact Finset.mem_Icc.mpr ⟨hp'.2.two_le, Nat.le_of_lt_succ hp'.1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n hn _ => by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        exact div_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by linarith))))).trans
      (TauInvTypeMean448.sum_Icc_two_inv_mul_pred_le_one N)
  have herr :
      (∑ p ∈ P, 2 * C * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) ≤
        8 * C * Real.log 2 := by
    calc
      (∑ p ∈ P, 2 * C * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) =
          2 * C * ∑ p ∈ P,
            (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * C * (4 * Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hC)
        rw [hP]
        have hset : (Finset.Icc 1 N).filter Nat.Prime = Nat.primesLE N := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨_, hpN⟩, hp⟩
            exact ⟨hpN, hp⟩
          · rintro ⟨hpN, hp⟩
            exact ⟨⟨hp.one_le, hpN⟩, hp⟩
        rw [hset]
        exact TauInvTypeMean448.sum_primesLE_log_div_sq_le N
      _ = 8 * C * Real.log 2 := by ring
  change (∑ p ∈ P, mixedLocalExponent C k p) ≤ _
  simp_rw [mixedLocalExponent, Finset.sum_add_distrib]
  change
    (∑ p ∈ P, if p < Y then (1 : ℝ) / (4 * (p : ℝ))
      else 1 / (2 * (p : ℝ))) +
        (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) +
        (∑ p ∈ P, 2 * C * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) ≤ _
  dsimp [N] at hbase ⊢
  linarith

/-- Mixed Euler-product estimate at `N=2^(k+2)`. -/
theorem weighted_eulerProduct_le
    {w : ℕ → ℝ} {C : ℝ} (hw : IsTauInverseLogType w C)
    (k : ℕ) (hk : 1 ≤ k) :
    (∏ p ∈ (2 ^ (k + 2) + 1).primesBelow,
        ∑' j : ℕ,
          weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
      Real.exp ((1 / 4 : ℝ) *
          Real.log (cleanMertensConstant *
            Real.log ((2 ^ (k + 2) : ℕ) : ℝ)) +
        2 + 8 * C * Real.log 2) := by
  let P : Finset ℕ := (2 ^ (k + 2) + 1).primesBelow
  have hprod :
      (∏ p ∈ P, ∑' j : ℕ,
          weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤
        ∏ p ∈ P, Real.exp (mixedLocalExponent C k p) := by
    apply Finset.prod_le_prod
    · intro p hpP
      exact tsum_nonneg fun j => div_nonneg (weightedFunction_nonneg hw k _) (by positivity)
    · intro p hpP
      exact weighted_localEuler_le_exp hw k (Nat.prime_of_mem_primesBelow hpP)
  calc
    (∏ p ∈ (2 ^ (k + 2) + 1).primesBelow,
        ∑' j : ℕ,
          weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ))) =
        ∏ p ∈ P, ∑' j : ℕ,
          weightedFunction w k (p ^ j) / (((p ^ j : ℕ) : ℝ)) := rfl
    _ ≤ ∏ p ∈ P, Real.exp (mixedLocalExponent C k p) := hprod
    _ = Real.exp (∑ p ∈ P, mixedLocalExponent C k p) := by
      rw [Real.exp_sum]
    _ ≤ Real.exp ((1 / 4 : ℝ) *
          Real.log (cleanMertensConstant *
            Real.log ((2 ^ (k + 2) : ℕ) : ℝ)) +
        2 + 8 * C * Real.log 2) := by
      rw [Real.exp_le_exp]
      exact sum_mixedLocalExponent_le hw.C_nonneg k hk

end WeightedTauInv448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Prop3WeightedT448.lean` -/

/-!
The weighted `t`-sum occurring in the second use of
Erdos--Tenenbaum Lemma 2 in the proof of Proposition 3.

This file fixes the finite-sum and endpoint conventions, defines the
truncated big-Omega weight, and packages the three mutually exclusive
size regimes.  The final theorem is deliberately parameterized by the
three analytic estimates: it is the lossless glue used after those estimates
have been obtained from the Halberstam--Richert engine.
-/

namespace Prop3WeightedT448

/-! ## The first correction is genuinely of divisor-inverse type -/

/-- A named, checkable interface for the local estimate required of a
`tau`-inverse-type function.  The error term in the paper is allowed here;
`tauInv` itself satisfies the interface with error constant zero. -/
def IsTauInverseType (w : ℕ → ℝ) (C delta : ℝ) : Prop :=
  0 ≤ C ∧ 0 < delta ∧
    ∀ {p nu : ℕ}, p.Prime → 1 ≤ nu →
      |w (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ)| ≤ C * (p : ℝ) ^ (-delta)

lemma IsTauInverseType.prime_pow_le
    {w : ℕ → ℝ} {C delta : ℝ} (hw : IsTauInverseType w C delta)
    {p nu : ℕ} (hp : p.Prime) (hnu : 1 ≤ nu) :
    w (p ^ nu) ≤ 1 / ((nu + 1 : ℕ) : ℝ) + C * (p : ℝ) ^ (-delta) := by
  have habs := hw.2.2 hp hnu
  have hself : w (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ) ≤
      |w (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ)| := le_abs_self _
  linarith

/-- `Omega(n,u)`: prime factors of `n` below `u`, counted with multiplicity. -/
def omegaBelow (n u : ℕ) : ℕ :=
  (n.primeFactorsList.filter fun p => p < u).length

lemma omegaBelow_mul {a b u : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaBelow (a * b) u = omegaBelow a u + omegaBelow b u := by
  unfold omegaBelow
  have hp := (Nat.perm_primeFactorsList_mul ha hb).filter (fun p => p < u)
  simpa using hp.length_eq

/-- The specialized weight `2^(-Omega(t,2^k))`, written without integer
exponents. -/
noncomputable def omegaWeight (k t : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(omegaBelow t (2 ^ k) : ℤ))

lemma omegaWeight_pos (k t : ℕ) : 0 < omegaWeight k t := by
  exact zpow_pos (by norm_num) _

lemma omegaWeight_nonneg (k t : ℕ) : 0 ≤ omegaWeight k t :=
  (omegaWeight_pos k t).le

lemma omegaWeight_mul {a b k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaWeight k (a * b) = omegaWeight k a * omegaWeight k b := by
  rw [omegaWeight, omegaWeight, omegaWeight, omegaBelow_mul ha hb]
  push_cast
  rw [neg_add_rev, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact mul_comm _ _

/-- The truncated Rankin weight bundled for the second application of ET
Lemma 2. -/
noncomputable def omegaWeightAF (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else omegaWeight k n, by simp⟩

@[simp] lemma omegaWeightAF_one (k : ℕ) : omegaWeightAF k 1 = 1 := by
  simp [omegaWeightAF, omegaWeight, omegaBelow]

lemma omegaWeightAF_nonneg (k n : ℕ) : 0 ≤ omegaWeightAF k n := by
  simp only [omegaWeightAF, ArithmeticFunction.coe_mk]
  split_ifs
  · exact le_rfl
  · exact omegaWeight_nonneg k n

lemma omegaWeightAF_multiplicative (k : ℕ) :
    ArithmeticFunction.IsMultiplicative (omegaWeightAF k) := by
  refine ⟨omegaWeightAF_one k, ?_⟩
  intro a b hab
  by_cases ha : a = 0
  · subst a
    have hb : b = 1 := by simpa using hab
    subst b
    simp
  by_cases hb : b = 0
  · subst b
    have ha1 : a = 1 := by simpa [Nat.coprime_comm] using hab
    subst a
    simp
  simp only [omegaWeightAF, ArithmeticFunction.coe_mk, if_neg ha, if_neg hb,
    if_neg (Nat.mul_ne_zero ha hb)]
  exact omegaWeight_mul ha hb

lemma omegaWeightAF_le_one (k n : ℕ) : omegaWeightAF k n ≤ 1 := by
  simp only [omegaWeightAF, ArithmeticFunction.coe_mk]
  split_ifs
  · norm_num
  · unfold omegaWeight
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀
      (one_le_zpow₀ (by norm_num) (Int.ofNat_zero_le _))

/-- The local series in the second ET Lemma 2 application is summable under
the defining local estimate of a tau-inverse-type function. -/
lemma tauInverse_weighted_local_summable
    (w₁ : ArithmeticFunction ℝ)
    (hwOne : w₁ 1 = 1) (hwNonneg : ∀ n, 0 ≤ w₁ n)
    {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 < delta)
    (hwType : IsTauInverseType w₁ C delta)
    {p : ℕ} (hp : p.Prime) (i k : ℕ) :
    Summable (fun j : ℕ =>
      w₁ (p ^ (i + j)) * omegaWeightAF k (p ^ j) /
        ((p ^ j : ℕ) : ℝ)) ∧
    Summable (fun j : ℕ =>
      w₁ (p ^ (i + j)) * omegaWeightAF k (p ^ j) *
        (1 + (j : ℝ) * Real.log (p : ℝ)) /
        ((p ^ j : ℕ) : ℝ)) := by
  let A : ℝ := 1 + C * (p : ℝ) ^ (-delta)
  have hpcast : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpowNonneg : 0 ≤ (p : ℝ) ^ (-delta) := by positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply ErdosTenenbaumLemma2Scratch.localSeries_summable_of_prime_power_geometric
    w₁ (omegaWeightAF k) hp i A 1 hA (by norm_num) (by norm_num)
  · intro j
    exact mul_nonneg (hwNonneg _) (omegaWeightAF_nonneg k _)
  · intro j
    rw [one_pow, mul_one]
    have hwUpper : w₁ (p ^ (i + j)) ≤ A := by
      by_cases hij : i + j = 0
      · have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst i
        subst j
        have hAone : (1 : ℝ) ≤ A := by
          dsimp [A]
          exact le_add_of_nonneg_right (mul_nonneg hC hpowNonneg)
        simpa only [zero_add, pow_zero, hwOne] using hAone
      · have hpos : 1 ≤ i + j := Nat.one_le_iff_ne_zero.mpr hij
        have hlocal := hwType.prime_pow_le hp hpos
        have hhalf : (1 : ℝ) / (((i + j + 1 : ℕ) : ℝ)) ≤ 1 := by
          have hdenpos : (0 : ℝ) < ((i + j + 1 : ℕ) : ℝ) := by positivity
          apply (div_le_one hdenpos).2
          exact_mod_cast Nat.succ_pos (i + j)
        dsimp [A]
        linarith
    calc
      w₁ (p ^ (i + j)) * omegaWeightAF k (p ^ j)
          ≤ A * omegaWeightAF k (p ^ j) :=
            mul_le_mul_of_nonneg_right hwUpper (omegaWeightAF_nonneg k _)
      _ ≤ A * 1 :=
        mul_le_mul_of_nonneg_left (omegaWeightAF_le_one k _) hA
      _ = A := mul_one A

/-! ## The genuine correction weight furnished by ET Lemma 2 -/

/-- A cutoff-independent multiplicative envelope for the two kinds of
prime-power factors in the shifted form of ET Lemma 2.  At every prime power
it is the maximum of the Euler correction and the original weight. -/
noncomputable def hybridCorrectionWeight
    (u v : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else n.factorization.prod fun p i =>
    if i = 0 then 1
    else max (ErdosTenenbaumLemma2Scratch.eulerCorrection u v p i) (u (p ^ i))

@[simp] lemma hybridCorrectionWeight_zero
    (u v : ArithmeticFunction ℝ) :
    hybridCorrectionWeight u v 0 = 0 := by
  simp [hybridCorrectionWeight]

@[simp] lemma hybridCorrectionWeight_one
    (u v : ArithmeticFunction ℝ) :
    hybridCorrectionWeight u v 1 = 1 := by
  simp [hybridCorrectionWeight]

lemma hybridCorrectionWeight_mul_of_coprime
    (u v : ArithmeticFunction ℝ) {m n : ℕ} (hmn : m.Coprime n) :
    hybridCorrectionWeight u v (m * n) =
      hybridCorrectionWeight u v m * hybridCorrectionWeight u v n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using hmn
    subst n
    simp
  by_cases hn : n = 0
  · subst n
    have hm1 : m = 1 := by simpa [Nat.coprime_comm] using hmn
    subst m
    simp
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm hn
  simp only [hybridCorrectionWeight, if_neg hm, if_neg hn, if_neg hmn0]
  rw [Nat.factorization_mul_of_coprime hmn, ← Finsupp.prod_add_index_of_disjoint]
  exact hmn.disjoint_primeFactors

lemma hybridCorrectionWeight_prime_pow
    (u v : ArithmeticFunction ℝ) {p nu : ℕ}
    (hp : p.Prime) (hnu : 1 ≤ nu) :
    hybridCorrectionWeight u v (p ^ nu) =
      max (ErdosTenenbaumLemma2Scratch.eulerCorrection u v p nu)
        (u (p ^ nu)) := by
  have hnu0 : nu ≠ 0 := Nat.one_le_iff_ne_zero.mp hnu
  have hpnu0 : p ^ nu ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [hybridCorrectionWeight, if_neg hpnu0, hp.factorization_pow]
  rw [Finsupp.prod_single_index (by simp)]
  simp [hnu0]

/-- The envelope still has the literal logarithmic `tau`-inverse local
error, uniformly in the Rankin cutoff. -/
theorem hybridCorrectionWeight_isTauInverseLogType
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {C : ℝ} (huType : TauInvCorrection448.IsTauInverseLogType u C)
    (hvPowLe : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, v (p ^ j) ≤ 1) :
    TauInvCorrection448.IsTauInverseLogType (hybridCorrectionWeight u v)
      (max (16 + 17 * C) C) := by
  have hcorr := TauInvCorrection448.correctionWeight_isTauInverseLogType
    u v huOne hvOne huNonneg hvNonneg huType hvPowLe
  have hmax := TauInvCorrection448.max_isTauInverseLogType hcorr huType
  refine ⟨hmax.1, ?_⟩
  intro p nu hp hnu
  rw [hybridCorrectionWeight_prime_pow u v hp hnu]
  rw [← TauInvCorrection448.correctionWeight_prime_pow u v hp hnu]
  exact hmax.2 hp hnu

lemma hybridCorrectionWeight_nonneg
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {C : ℝ} (huType : TauInvCorrection448.IsTauInverseLogType u C)
    (hvPowLe : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, v (p ^ j) ≤ 1)
    (n : ℕ) :
    0 ≤ hybridCorrectionWeight u v n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  rw [hybridCorrectionWeight, if_neg hn]
  change 0 ≤ ∏ p ∈ n.factorization.support,
    (if n.factorization p = 0 then 1 else
      max (ErdosTenenbaumLemma2Scratch.eulerCorrection
        u v p (n.factorization p)) (u (p ^ n.factorization p)))
  apply Finset.prod_nonneg
  intro p hpSupport
  split_ifs with hi0
  · norm_num
  · have hpMem : p ∈ n.primeFactors := by
      simpa only [Nat.support_factorization] using hpSupport
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    have hi : 1 ≤ n.factorization p := Nat.one_le_iff_ne_zero.mpr hi0
    have hcorr : 0 ≤
        ErdosTenenbaumLemma2Scratch.eulerCorrection
          u v p (n.factorization p) := by
      rw [← TauInvCorrection448.correctionWeight_prime_pow u v hpPrime hi]
      exact TauInvCorrection448.correctionWeight_nonneg
        u v huOne hvOne huNonneg hvNonneg huType hvPowLe _
    exact hcorr.trans (le_max_left _ _)

/-- The correction product below the mean-value cutoff and the original
prime-power product above it are both bounded by one cutoff-independent
hybrid correction weight. -/
theorem correctedInfinite_mul_largePrime_le_diagonal_mul_hybrid
    (u v : ArithmeticFunction ℝ)
    (huOne : u 1 = 1) (hvOne : v 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n) (hvNonneg : ∀ n, 0 ≤ v n)
    {C : ℝ} (huType : TauInvCorrection448.IsTauInverseLogType u C)
    (hvPowLe : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, v (p ^ j) ≤ 1)
    {q N : ℕ} (hq : q ≠ 0) :
    ErdosTenenbaumLemma2Scratch.correctedInfiniteEulerProduct u v q N *
        ErdosTenenbaumLemma2Scratch.largePrimeShiftProduct u q N ≤
      (∏ p ∈ (N + 1).primesBelow,
          ErdosTenenbaumLemma2Scratch.diagonalEuler u v p) *
        hybridCorrectionWeight u v q := by
  classical
  let S := q.primeFactors
  let P := (N + 1).primesBelow
  let T := S ∩ P
  let U := S \ P
  let a : ℕ → ℝ := fun p =>
    ErdosTenenbaumLemma2Scratch.eulerCorrection u v p (q.factorization p)
  let b : ℕ → ℝ := fun p => u (p ^ q.factorization p)
  let c : ℕ → ℝ := fun p => max (a p) (b p)
  have hcorrNonneg : ∀ p ∈ T, 0 ≤ a p := by
    intro p hpT
    have hpS : p ∈ S := (Finset.mem_inter.mp hpT).1
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hi : 1 ≤ q.factorization p := by
      have hpS' : p ∈ q.primeFactors := by simpa [S] using hpS
      rw [← Nat.support_factorization] at hpS'
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpS')
    dsimp [a]
    rw [← TauInvCorrection448.correctionWeight_prime_pow u v hpPrime hi]
    exact TauInvCorrection448.correctionWeight_nonneg
      u v huOne hvOne huNonneg hvNonneg huType hvPowLe _
  have hbNonneg : ∀ p ∈ U, 0 ≤ b p := by
    intro p hpU
    exact huNonneg _
  have hT : (∏ p ∈ T, a p) ≤ ∏ p ∈ T, c p := by
    exact Finset.prod_le_prod hcorrNonneg fun p hp => le_max_left _ _
  have hU : (∏ p ∈ U, b p) ≤ ∏ p ∈ U, c p := by
    exact Finset.prod_le_prod hbNonneg fun p hp => le_max_right _ _
  have hTcNonneg : 0 ≤ ∏ p ∈ T, c p := by
    apply Finset.prod_nonneg
    intro p hp
    exact (hcorrNonneg p hp).trans (le_max_left _ _)
  have hUbNonneg : 0 ≤ ∏ p ∈ U, b p :=
    Finset.prod_nonneg hbNonneg
  have hTU : T ∪ U = S := by
    ext p
    simp only [T, U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro h
      rcases h with h | h
      · exact h.1
      · exact h.1
    · intro hpS
      by_cases hpP : p ∈ P
      · exact Or.inl ⟨hpS, hpP⟩
      · exact Or.inr ⟨hpS, hpP⟩
  have hdisj : Disjoint T U := by
    rw [Finset.disjoint_left]
    intro p hpT hpU
    simp only [T, U, Finset.mem_inter, Finset.mem_sdiff] at hpT hpU
    exact hpU.2 hpT.2
  have hhybrid : hybridCorrectionWeight u v q = ∏ p ∈ S, c p := by
    rw [hybridCorrectionWeight, if_neg hq]
    change (∏ p ∈ q.factorization.support,
      (if q.factorization p = 0 then 1 else
        max (ErdosTenenbaumLemma2Scratch.eulerCorrection
          u v p (q.factorization p)) (u (p ^ q.factorization p)))) = _
    rw [Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hpS
    have hi : q.factorization p ≠ 0 := by
      have hpS' : p ∈ q.primeFactors := by simpa [S] using hpS
      rw [← Nat.support_factorization] at hpS'
      exact Finsupp.mem_support_iff.mp hpS'
    simp [a, b, c, hi]
  have hfactor :
      (∏ p ∈ T, a p) * (∏ p ∈ U, b p) ≤ hybridCorrectionWeight u v q := by
    calc
      (∏ p ∈ T, a p) * (∏ p ∈ U, b p)
          ≤ (∏ p ∈ T, c p) * (∏ p ∈ U, c p) :=
            mul_le_mul hT hU hUbNonneg hTcNonneg
      _ = ∏ p ∈ T ∪ U, c p := by rw [Finset.prod_union hdisj]
      _ = ∏ p ∈ S, c p := by rw [hTU]
      _ = hybridCorrectionWeight u v q := hhybrid.symm
  unfold ErdosTenenbaumLemma2Scratch.correctedInfiniteEulerProduct
    ErdosTenenbaumLemma2Scratch.largePrimeShiftProduct
  change ((∏ p ∈ T, a p) * ∏ p ∈ P,
      ErdosTenenbaumLemma2Scratch.diagonalEuler u v p) *
      (∏ p ∈ U, b p) ≤ _
  calc
    ((∏ p ∈ T, a p) * ∏ p ∈ P,
        ErdosTenenbaumLemma2Scratch.diagonalEuler u v p) *
        (∏ p ∈ U, b p) =
      (∏ p ∈ P, ErdosTenenbaumLemma2Scratch.diagonalEuler u v p) *
        ((∏ p ∈ T, a p) * ∏ p ∈ U, b p) := by ring
    _ ≤ (∏ p ∈ P, ErdosTenenbaumLemma2Scratch.diagonalEuler u v p) *
        hybridCorrectionWeight u v q := by
      apply mul_le_mul_of_nonneg_left hfactor
      apply Finset.prod_nonneg
      intro p hpP
      unfold ErdosTenenbaumLemma2Scratch.diagonalEuler
      exact tsum_nonneg fun j =>
        div_nonneg (mul_nonneg (huNonneg _) (hvNonneg _)) (Nat.cast_nonneg _)
    _ = _ := by rfl

/-- Indicator of the condition that every prime factor is at least `sigma`.
At `sigma = 2` this is one on every positive integer. -/
def roughIndicator (sigma n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, sigma ≤ p then 1 else 0

lemma roughIndicator_nonneg (sigma n : ℕ) :
    0 ≤ roughIndicator sigma n := by
  unfold roughIndicator
  split_ifs <;> norm_num

lemma roughIndicator_two_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    roughIndicator 2 n = 1 := by
  rw [roughIndicator, if_pos]
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).two_le

/-- The exact weighted kernel before summing over positive `t < z`. -/
noncomputable def weightedTKernel
    (w₁ : ℕ → ℝ) (q k sigma t : ℕ) : ℝ :=
  omegaWeight k t * roughIndicator sigma t * w₁ (t * q)

lemma weightedTKernel_nonneg
    (w₁ : ℕ → ℝ) (hw₁ : ∀ n, 0 ≤ w₁ n)
    (q k sigma t : ℕ) :
    0 ≤ weightedTKernel w₁ q k sigma t := by
  exact mul_nonneg
    (mul_nonneg (omegaWeight_nonneg k t) (roughIndicator_nonneg sigma t))
    (hw₁ _)

/-- The finite interpretation of the paper's sum over `0 < t < z`. -/
noncomputable def weightedTSum
    (w₁ : ℕ → ℝ) (q k sigma z : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 z, weightedTKernel w₁ q k sigma t

lemma weightedTSum_succ_eq_shiftedConvolutionSum
    (u : ArithmeticFunction ℝ) (q k N : ℕ) :
    weightedTSum u q k 2 (N + 1) =
      ErdosTenenbaumLemma2Scratch.shiftedConvolutionSum
        u (omegaWeightAF k) q N := by
  unfold weightedTSum ErdosTenenbaumLemma2Scratch.shiftedConvolutionSum
  have hset : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext t
    simp
  rw [hset]
  apply Finset.sum_congr rfl
  intro t ht
  have htOne : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have ht0 : t ≠ 0 := Nat.ne_of_gt (zero_lt_one.trans_le htOne)
  rw [weightedTKernel, roughIndicator_two_of_ne_zero ht0]
  simp [omegaWeightAF, ht0, Nat.mul_comm, mul_comm]

/-- The actual second ET-Lemma-2 estimate before Mertens simplification.
It derives the correction weight and all local summability hypotheses; the
only extra local hypothesis is the normalized prime-power bound required by
the unconditional Halberstam--Richert engine itself. -/
theorem weightedTSum_succ_le_HR_corrected
    (u : ArithmeticFunction ℝ)
    (huMult : u.IsMultiplicative)
    (huOne : u 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n)
    (huPos : ∀ n, n ≠ 0 → 0 < u n)
    {Cpow delta : ℝ} (hCpow : 0 ≤ Cpow) (hdelta : 0 < delta)
    (huPowType : IsTauInverseType u Cpow delta)
    {Clog : ℝ}
    (huLogType : TauInvCorrection448.IsTauInverseLogType u Clog)
    {q : ℕ} (hq : q ≠ 0)
    (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1)
    (hlambda2 : 0 ≤ lambda2) (hlambda2_lt : lambda2 < 2)
    (k : ℕ)
    (hpow : ∀ (p : ℕ), p.Prime → ∀ j : ℕ,
      u (p ^ (q.factorization p + (j + 1))) *
            omegaWeightAF k (p ^ (j + 1)) /
          u (p ^ q.factorization p) ≤ lambda1 * lambda2 ^ j)
    (N : ℕ) (hN : 2 ≤ N) :
    weightedTSum u q k 2 (N + 1) ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          ((∏ p ∈ (N + 1).primesBelow,
              ErdosTenenbaumLemma2Scratch.diagonalEuler
                u (omegaWeightAF k) p) *
            hybridCorrectionWeight u (omegaWeightAF k) q) := by
  have hHR :=
    ErdosTenenbaumLemma2Scratch.multiplicative_convolution_mean_value_II
      u (omegaWeightAF k) huMult (omegaWeightAF_multiplicative k)
      huOne (omegaWeightAF_one k) huNonneg (omegaWeightAF_nonneg k)
      huPos hq lambda1 lambda2 hlambda1 hlambda2 hlambda2_lt hpow N hN
      (by
        intro p hpP
        have hp := Nat.prime_of_mem_primesBelow hpP
        simpa only [Nat.zero_add] using
          (tauInverse_weighted_local_summable u huOne huNonneg
            hCpow hdelta huPowType hp 0 k).1)
      (by
        intro p hpP
        have hp := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hpP).1
        exact (tauInverse_weighted_local_summable u huOne huNonneg
          hCpow hdelta huPowType hp (q.factorization p) k).1)
      (by
        intro p hpP
        have hp := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hpP).1
        exact (tauInverse_weighted_local_summable u huOne huNonneg
          hCpow hdelta huPowType hp (q.factorization p) k).2)
  have hcorr := correctedInfinite_mul_largePrime_le_diagonal_mul_hybrid
    u (omegaWeightAF k) huOne (omegaWeightAF_one k)
    huNonneg (omegaWeightAF_nonneg k) huLogType
    (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) (q := q) (N := N) hq
  have hscale : 0 ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) := by
    apply div_nonneg
    · exact mul_nonneg
        (by
          have hm := HalberstamScratch.explicitMassConstant_nonneg
            hlambda1 hlambda2
          linarith)
        (Nat.cast_nonneg N)
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  rw [weightedTSum_succ_eq_shiftedConvolutionSum]
  calc
    ErdosTenenbaumLemma2Scratch.shiftedConvolutionSum
        u (omegaWeightAF k) q N ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
          (N : ℝ) / Real.log (N : ℝ) *
        ErdosTenenbaumLemma2Scratch.correctedInfiniteEulerProduct
          u (omegaWeightAF k) q N *
        ErdosTenenbaumLemma2Scratch.largePrimeShiftProduct u q N := hHR
    _ = ((HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
          (N : ℝ) / Real.log (N : ℝ)) *
        (ErdosTenenbaumLemma2Scratch.correctedInfiniteEulerProduct
          u (omegaWeightAF k) q N *
        ErdosTenenbaumLemma2Scratch.largePrimeShiftProduct u q N) := by ring
    _ ≤ ((HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
          (N : ℝ) / Real.log (N : ℝ)) *
        ((∏ p ∈ (N + 1).primesBelow,
          ErdosTenenbaumLemma2Scratch.diagonalEuler
            u (omegaWeightAF k) p) *
          hybridCorrectionWeight u (omegaWeightAF k) q) :=
      mul_le_mul_of_nonneg_left hcorr hscale
    _ = _ := by ring

/-- Constant in the final shifted dyadic weighted mean. -/
noncomputable def weightedShiftedDyadicConstant
    (Clog lambda1 lambda2 : ℝ) : ℝ :=
  4 * (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
    Real.exp (2 + 24 * Clog * Real.log 2) *
    TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
    (Real.log 2) ^ (-(3 : ℝ) / 4)

lemma weightedShiftedDyadicConstant_nonneg
    {Clog lambda1 lambda2 : ℝ}
    (hC : 0 ≤ Clog) (h₁ : 0 ≤ lambda1) (h₂ : 0 ≤ lambda2) :
    0 ≤ weightedShiftedDyadicConstant Clog lambda1 lambda2 := by
  have hm := HalberstamScratch.explicitMassConstant_nonneg h₁ h₂
  have hc := TauInvTypeMean448.cleanMertensConstant_pos.le
  unfold weightedShiftedDyadicConstant
  positivity

/-- Specialized second mean estimate at the exact Proposition-3 frontier
`N = 4 * 2^k`.  The output weight is constructed from the genuine ET Euler
correction and is logarithmic-`tau`-inverse type by
`hybridCorrectionWeight_isTauInverseLogType`. -/
theorem weightedTSum_dyadic_le
    (u : ArithmeticFunction ℝ)
    (huMult : u.IsMultiplicative)
    (huOne : u 1 = 1)
    (huNonneg : ∀ n, 0 ≤ u n)
    (huPos : ∀ n, n ≠ 0 → 0 < u n)
    {Cpow delta : ℝ} (hCpow : 0 ≤ Cpow) (hdelta : 0 < delta)
    (huPowType : IsTauInverseType u Cpow delta)
    {Clog : ℝ}
    (huLogType : TauInvCorrection448.IsTauInverseLogType u Clog)
    {q : ℕ} (hq : q ≠ 0)
    (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1)
    (hlambda2 : 0 ≤ lambda2) (hlambda2_lt : lambda2 < 2)
    (k : ℕ) (hk : 1 ≤ k)
    (hpow : ∀ (p : ℕ), p.Prime → ∀ j : ℕ,
      u (p ^ (q.factorization p + (j + 1))) *
            omegaWeightAF k (p ^ (j + 1)) /
          u (p ^ q.factorization p) ≤ lambda1 * lambda2 ^ j) :
    weightedTSum u q k 2 (2 ^ (k + 2) + 1) ≤
      weightedShiftedDyadicConstant Clog lambda1 lambda2 *
        ((2 ^ k : ℕ) : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 4) *
          hybridCorrectionWeight u (omegaWeightAF k) q := by
  let N : ℕ := 2 ^ (k + 2)
  have hN : 2 ≤ N := by
    dsimp [N]
    have hpowTwo : 2 ^ 1 ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have huMeanType : TauInvTypeMean448.IsTauInverseLogType u (3 * Clog) :=
    { C_nonneg := mul_nonneg (by norm_num) huLogType.1
      map_zero := u.map_zero
      map_one := huOne
      map_mul_of_coprime := fun hmn => huMult.map_mul_of_coprime hmn
      nonneg := huNonneg
      prime_pow_close := by
        intro p nu hp hnu
        have hlocal := huLogType.2 hp hnu
        have hscale := TauInvCorrection448.one_add_log_le_three_log hp
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
        calc
          |u (p ^ nu) - 1 / (((nu + 1 : ℕ) : ℝ))| ≤
              Clog * (1 + Real.log (p : ℝ)) / (p : ℝ) := hlocal
          _ ≤ Clog * (3 * Real.log (p : ℝ)) / (p : ℝ) := by
            apply div_le_div_of_nonneg_right _ hpR.le
            exact mul_le_mul_of_nonneg_left hscale huLogType.1
          _ = 3 * Clog * Real.log (p : ℝ) / (p : ℝ) := by ring }
  have hbase := weightedTSum_succ_le_HR_corrected
    u huMult huOne huNonneg huPos hCpow hdelta huPowType huLogType hq
    lambda1 lambda2 hlambda1 hlambda2 hlambda2_lt k hpow N hN
  have heuler :
      (∏ p ∈ (N + 1).primesBelow,
          ErdosTenenbaumLemma2Scratch.diagonalEuler
            u (omegaWeightAF k) p) ≤
        Real.exp ((1 / 4 : ℝ) *
            Real.log (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
          2 + 24 * Clog * Real.log 2) := by
    have h := WeightedTauInv448.weighted_eulerProduct_le huMeanType k hk
    have homega : omegaWeightAF k = WeightedTauInv448.omegaWeightAF k := by
      rfl
    rw [homega]
    dsimp [N]
    change
      (∏ p ∈ (2 ^ (k + 2) + 1).primesBelow,
        ∑' j : ℕ, WeightedTauInv448.weightedFunction u k (p ^ j) /
          (((p ^ j : ℕ) : ℝ))) ≤ _
    convert h using 1 <;> ring
  have hhybrid : 0 ≤ hybridCorrectionWeight u (omegaWeightAF k) q :=
    hybridCorrectionWeight_nonneg u (omegaWeightAF k)
      huOne (omegaWeightAF_one k) huNonneg (omegaWeightAF_nonneg k)
      huLogType (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) q
  have heulerHybrid :
      (∏ p ∈ (N + 1).primesBelow,
          ErdosTenenbaumLemma2Scratch.diagonalEuler
            u (omegaWeightAF k) p) *
          hybridCorrectionWeight u (omegaWeightAF k) q ≤
        Real.exp ((1 / 4 : ℝ) *
            Real.log (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
          2 + 24 * Clog * Real.log 2) *
          hybridCorrectionWeight u (omegaWeightAF k) q :=
    mul_le_mul_of_nonneg_right heuler hhybrid
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale : 0 ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) := by
    have hm := HalberstamScratch.explicitMassConstant_nonneg
      hlambda1 hlambda2
    have hc := TauInvTypeMean448.cleanMertensConstant_pos.le
    positivity
  have hraw : weightedTSum u q k 2 (N + 1) ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          (Real.exp ((1 / 4 : ℝ) *
              Real.log (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
            2 + 24 * Clog * Real.log 2) *
            hybridCorrectionWeight u (omegaWeightAF k) q) :=
    hbase.trans (mul_le_mul_of_nonneg_left heulerHybrid hscale)
  have hmertensLog : 0 < TauInvTypeMean448.cleanMertensConstant *
      Real.log (N : ℝ) := by
    exact mul_pos TauInvTypeMean448.cleanMertensConstant_pos hlogN
  have hexpQuarter :
      Real.exp ((1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ))) =
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
          (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow TauInvTypeMean448.cleanMertensConstant_pos.le hlogN.le,
      Real.rpow_def_of_pos hmertensLog]
    congr 1
    ring
  have hexpSplit :
      Real.exp ((1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
          2 + 24 * Clog * Real.log 2) =
        Real.exp ((1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ))) *
          Real.exp (2 + 24 * Clog * Real.log 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogEq :
      Real.log (N : ℝ) = ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [N]
    rw [show (((2 ^ (k + 2) : ℕ) : ℝ)) = (2 : ℝ) ^ (k + 2) by norm_num,
      Real.log_pow]
  have hlogGe : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [hlogEq]
    gcongr
    norm_num
  have hrpow :
      (Real.log (N : ℝ)) ^ (-(3 : ℝ) / 4) ≤
        ((k : ℝ) * Real.log 2) ^ (-(3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hkR hlog2) hlogGe (by norm_num)
  have hcoeff : 0 ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) * Real.exp (2 + 24 * Clog * Real.log 2) *
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) := by
    have hm := HalberstamScratch.explicitMassConstant_nonneg
      hlambda1 hlambda2
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (by linarith [hm]) (Nat.cast_nonneg N))
        (Real.exp_pos _).le)
      (Real.rpow_nonneg TauInvTypeMean448.cleanMertensConstant_pos.le _)
  have hcancel :
      (N : ℝ) / Real.log (N : ℝ) *
          (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) =
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-(3 : ℝ) / 4) := by
    calc
      (N : ℝ) / Real.log (N : ℝ) *
          (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) =
        (N : ℝ) * ((Real.log (N : ℝ))⁻¹ *
          (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by ring
      _ = (N : ℝ) * ((Real.log (N : ℝ)) ^ (-(1 : ℝ)) *
          (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by rw [Real.rpow_neg_one]
      _ = (N : ℝ) * (Real.log (N : ℝ)) ^
          (-(1 : ℝ) + 1 / 4) := by rw [Real.rpow_add hlogN]
      _ = (N : ℝ) * (Real.log (N : ℝ)) ^ (-(3 : ℝ) / 4) := by
        congr 2
        ring
  change weightedTSum u q k 2 (N + 1) ≤ _
  calc
    weightedTSum u q k 2 (N + 1) ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          (Real.exp ((1 / 4 : ℝ) *
              Real.log (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
            2 + 24 * Clog * Real.log 2) *
            hybridCorrectionWeight u (omegaWeightAF k) q) := hraw
    _ = (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) * Real.exp (2 + 24 * Clog * Real.log 2) *
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
        (Real.log (N : ℝ)) ^ (-(3 : ℝ) / 4) *
        hybridCorrectionWeight u (omegaWeightAF k) q := by
      rw [hexpSplit, hexpQuarter]
      rw [show
        (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
              (N : ℝ) / Real.log (N : ℝ) *
              (TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
                (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
                Real.exp (2 + 24 * Clog * Real.log 2) *
                hybridCorrectionWeight u (omegaWeightAF k) q) =
            (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
              Real.exp (2 + 24 * Clog * Real.log 2) *
              TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
              ((N : ℝ) / Real.log (N : ℝ) *
                (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) *
              hybridCorrectionWeight u (omegaWeightAF k) q by ring,
        hcancel]
      ring
    _ ≤ (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) * Real.exp (2 + 24 * Clog * Real.log 2) *
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
        (((k : ℝ) * Real.log 2) ^ (-(3 : ℝ) / 4)) *
        hybridCorrectionWeight u (omegaWeightAF k) q := by
      have hcore := mul_le_mul_of_nonneg_left hrpow hcoeff
      have hout := mul_le_mul_of_nonneg_right hcore hhybrid
      convert hout using 1 <;> ring
    _ = weightedShiftedDyadicConstant Clog lambda1 lambda2 *
        ((2 ^ k : ℕ) : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 4) *
        hybridCorrectionWeight u (omegaWeightAF k) q := by
      have hNcast : (N : ℝ) = 4 * ((2 ^ k : ℕ) : ℝ) := by
        dsimp [N]
        norm_num [pow_add]
        ring
      rw [hNcast, Real.mul_rpow hkR.le hlog2.le]
      unfold weightedShiftedDyadicConstant
      ring

/-! ## Discharging the normalized HR hypothesis for the genuine first correction -/

noncomputable def sharpShiftedReciprocalWeightAF : ArithmeticFunction ℝ :=
  ⟨Prop3ShiftedMean448.sharpShiftedReciprocalWeight, by
    simp [Prop3ShiftedMean448.sharpShiftedReciprocalWeight]⟩

@[simp] lemma sharpShiftedReciprocalWeightAF_apply (n : ℕ) :
    sharpShiftedReciprocalWeightAF n =
      Prop3ShiftedMean448.sharpShiftedReciprocalWeight n := rfl

@[simp] lemma sharpShiftedReciprocalWeightAF_one :
    sharpShiftedReciprocalWeightAF 1 = 1 := by
  simp [sharpShiftedReciprocalWeightAF,
    Prop3ShiftedMean448.sharpShiftedReciprocalWeight]

lemma sharpShiftedReciprocalWeightAF_multiplicative :
    sharpShiftedReciprocalWeightAF.IsMultiplicative := by
  refine ⟨sharpShiftedReciprocalWeightAF_one, ?_⟩
  intro m n hmn
  exact Prop3ShiftedMean448.sharpShiftedReciprocalWeight_mul_of_coprime hmn

lemma sharpShiftedReciprocalWeightAF_nonneg (n : ℕ) :
    0 ≤ sharpShiftedReciprocalWeightAF n :=
  Prop3ShiftedMean448.sharpShiftedReciprocalWeight_nonneg n

lemma sharpShiftedReciprocalWeightAF_pos {n : ℕ} (hn : n ≠ 0) :
    0 < sharpShiftedReciprocalWeightAF n := by
  rw [sharpShiftedReciprocalWeightAF_apply,
    Prop3ShiftedMean448.sharpShiftedReciprocalWeight, if_neg hn]
  have hcard : (0 : ℝ) < n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  apply mul_pos (one_div_pos.mpr hcard)
  apply Finset.prod_pos
  intro p hp
  exact lt_of_lt_of_le zero_lt_one
    (Prop3ShiftedMean448.one_le_sharpLocalCorrection
      (Nat.prime_of_mem_primeFactors hp))

lemma sharpShiftedReciprocalWeightAF_prime_pow
    {p nu : ℕ} (hp : p.Prime) (hnu : 1 ≤ nu) :
    sharpShiftedReciprocalWeightAF (p ^ nu) =
      Prop3ShiftedMean448.sharpLocalCorrection p / (nu + 1 : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.mp hnu)
  rw [sharpShiftedReciprocalWeightAF_apply]
  convert Prop3ShiftedMean448.sharpShiftedReciprocalWeight_prime_pow_succ
      (p := p) (nu := j) hp using 1
  push_cast
  ring

lemma sharpLocalCorrection_le_two {p : ℕ} (hp : p.Prime) :
    Prop3ShiftedMean448.sharpLocalCorrection p ≤ 2 := by
  unfold Prop3ShiftedMean448.sharpLocalCorrection
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : (0 : ℝ) < 2 * p - 1 := by nlinarith
  rw [div_le_iff₀ hden]
  nlinarith

lemma sharpShiftedReciprocalWeightAF_prime_pow_le_one
    {p nu : ℕ} (hp : p.Prime) (hnu : 1 ≤ nu) :
    sharpShiftedReciprocalWeightAF (p ^ nu) ≤ 1 := by
  rw [sharpShiftedReciprocalWeightAF_prime_pow hp hnu]
  have hden : (2 : ℝ) ≤ (nu : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ nu + 1)
  have hdenPos : (0 : ℝ) < (nu : ℝ) + 1 := by positivity
  apply (div_le_one hdenPos).2
  exact (sharpLocalCorrection_le_two hp).trans hden

lemma sharpShiftedReciprocalWeightAF_ratio_le_one
    {p i j : ℕ} (hp : p.Prime) :
    sharpShiftedReciprocalWeightAF (p ^ (i + (j + 1))) /
        sharpShiftedReciprocalWeightAF (p ^ i) ≤ 1 := by
  by_cases hi : i = 0
  · subst i
    simp only [zero_add, pow_zero, sharpShiftedReciprocalWeightAF_one, div_one]
    exact sharpShiftedReciprocalWeightAF_prime_pow_le_one hp (by omega)
  · have hiOne : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    have hijOne : 1 ≤ i + (j + 1) := by omega
    rw [sharpShiftedReciprocalWeightAF_prime_pow hp hijOne,
      sharpShiftedReciprocalWeightAF_prime_pow hp hiOne]
    have hLpos : 0 < Prop3ShiftedMean448.sharpLocalCorrection p :=
      zero_lt_one.trans_le
        (Prop3ShiftedMean448.one_le_sharpLocalCorrection hp)
    have hiPos : (0 : ℝ) < (i + 1 : ℕ) := by positivity
    have hijPos : (0 : ℝ) < (i + (j + 1) + 1 : ℕ) := by positivity
    have heq :
        (Prop3ShiftedMean448.sharpLocalCorrection p /
            ((i + (j + 1) + 1 : ℕ) : ℝ)) /
          (Prop3ShiftedMean448.sharpLocalCorrection p /
            ((i + 1 : ℕ) : ℝ)) =
          ((i + 1 : ℕ) : ℝ) / ((i + (j + 1) + 1 : ℕ) : ℝ) := by
      field_simp [hLpos.ne', hiPos.ne', hijPos.ne']
    push_cast at heq ⊢
    rw [heq]
    apply (div_le_one (by positivity : (0 : ℝ) < i + (j + 1) + 1)).2
    exact_mod_cast (show i + 1 ≤ i + (j + 1) + 1 by omega)

lemma sharpShiftedReciprocalWeightAF_weighted_normalized_le
    (k : ℕ) {p i j : ℕ} (hp : p.Prime) :
    sharpShiftedReciprocalWeightAF (p ^ (i + (j + 1))) *
          omegaWeightAF k (p ^ (j + 1)) /
        sharpShiftedReciprocalWeightAF (p ^ i) ≤ 1 := by
  have hratio := sharpShiftedReciprocalWeightAF_ratio_le_one
    (p := p) (i := i) (j := j) hp
  have hdenPos : 0 < sharpShiftedReciprocalWeightAF (p ^ i) := by
    apply sharpShiftedReciprocalWeightAF_pos
    exact pow_ne_zero _ hp.ne_zero
  have hnum : 0 ≤ sharpShiftedReciprocalWeightAF (p ^ (i + (j + 1))) :=
    sharpShiftedReciprocalWeightAF_nonneg _
  have hratioNonneg : 0 ≤
      sharpShiftedReciprocalWeightAF (p ^ (i + (j + 1))) /
        sharpShiftedReciprocalWeightAF (p ^ i) :=
    div_nonneg hnum hdenPos.le
  have homega := omegaWeightAF_le_one k (p ^ (j + 1))
  calc
    sharpShiftedReciprocalWeightAF (p ^ (i + (j + 1))) *
          omegaWeightAF k (p ^ (j + 1)) /
        sharpShiftedReciprocalWeightAF (p ^ i) =
      (sharpShiftedReciprocalWeightAF (p ^ (i + (j + 1))) /
        sharpShiftedReciprocalWeightAF (p ^ i)) *
          omegaWeightAF k (p ^ (j + 1)) := by ring
    _ ≤ (sharpShiftedReciprocalWeightAF (p ^ (i + (j + 1))) /
        sharpShiftedReciprocalWeightAF (p ^ i)) * 1 :=
      mul_le_mul_of_nonneg_left homega hratioNonneg
    _ ≤ 1 := by simpa using hratio

lemma sharpShiftedReciprocalWeightAF_prime_pow_close_inv
    {p nu : ℕ} (hp : p.Prime) (hnu : 1 ≤ nu) :
    |sharpShiftedReciprocalWeightAF (p ^ nu) -
        1 / ((nu + 1 : ℕ) : ℝ)| ≤ (p : ℝ)⁻¹ := by
  rw [sharpShiftedReciprocalWeightAF_prime_pow hp hnu]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdenNu : (0 : ℝ) < (nu : ℝ) + 1 := by positivity
  have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold Prop3ShiftedMean448.sharpLocalCorrection
  have hdenP : (0 : ℝ) < 2 * p - 1 := by nlinarith
  have hdiff :
      (2 * (p : ℝ) / (2 * p - 1)) / ((nu : ℝ) + 1) -
          1 / ((nu : ℝ) + 1) =
        1 / ((2 * p - 1) * ((nu : ℝ) + 1)) := by
    field_simp [hdenP.ne', hdenNu.ne']
    ring
  push_cast
  rw [hdiff, abs_of_pos (by positivity)]
  have hdenGe : (p : ℝ) ≤ (2 * p - 1) * ((nu : ℝ) + 1) := by
    have hnuGe : (1 : ℝ) ≤ (nu : ℝ) + 1 := by
      exact_mod_cast (show 1 ≤ nu + 1 by omega)
    nlinarith
  simpa [one_div] using one_div_le_one_div_of_le hpR hdenGe

lemma sharpShiftedReciprocalWeightAF_logType :
    TauInvCorrection448.IsTauInverseLogType sharpShiftedReciprocalWeightAF 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro p nu hp hnu
  have hlocal := sharpShiftedReciprocalWeightAF_prime_pow_close_inv hp hnu
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  calc
    |sharpShiftedReciprocalWeightAF (p ^ nu) -
        1 / ((nu + 1 : ℕ) : ℝ)| ≤ (p : ℝ)⁻¹ := hlocal
    _ ≤ (1 + Real.log (p : ℝ)) / (p : ℝ) := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hpR.le
    _ = 1 * (1 + Real.log (p : ℝ)) / (p : ℝ) := by ring

lemma sharpShiftedReciprocalWeightAF_powType :
    IsTauInverseType sharpShiftedReciprocalWeightAF 1 1 := by
  refine ⟨zero_le_one, zero_lt_one, ?_⟩
  intro p nu hp hnu
  simpa [Real.rpow_neg_one] using
    (sharpShiftedReciprocalWeightAF_prime_pow_close_inv hp hnu)

/-! ## Uniform Mertens input for arbitrary residual length -/

/-- A positive constant in the weak Mertens lower bound.  It is kept
separate from the upper-bound constant because the two asymptotic estimates
have different witnesses. -/
noncomputable def cleanMertensLowerConstant : ℝ :=
  Classical.choose weak_mertens_third_lower_all

lemma cleanMertensLowerConstant_pos : 0 < cleanMertensLowerConstant :=
  (Classical.choose_spec weak_mertens_third_lower_all).1

lemma cleanMertensLowerConstant_mul_log_le_partialEulerProduct
    (N : ℕ) (hN : 1 ≤ N) :
    cleanMertensLowerConstant * Real.log (N : ℝ) ≤
      partial_euler_product N := by
  have h := (Classical.choose_spec weak_mertens_third_lower_all).2
    (N : ℝ) (by exact_mod_cast hN)
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN)
  have hprod : 0 ≤ partial_euler_product N :=
    zero_le_one.trans partial_euler_trivial_lower_bound
  change (Classical.choose weak_mertens_third_lower_all) *
    Real.log (N : ℝ) ≤ _
  simpa [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hprod] using h

/-- Lower reciprocal-prime estimate with coefficient one.  The additive
constant is the elementary convergent correction
`sum 1/(p*(p-1)) ≤ 1`. -/
theorem reciprocal_prime_sum_lower (N : ℕ) (hN : 2 ≤ N) :
    Real.log (cleanMertensLowerConstant * Real.log (N : ℝ)) - 1 ≤
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) := by
  classical
  let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  have hterm : ∀ p ∈ P,
      -Real.log (1 - 1 / (p : ℝ)) ≤
        (1 : ℝ) / (p : ℝ) +
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hpP
    have hp : p.Prime := (Finset.mem_filter.mp hpP).2
    have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hbase : 0 < (1 : ℝ) - 1 / (p : ℝ) := by
      exact sub_pos.mpr (by simpa [one_div] using inv_lt_one_of_one_lt₀ hpR)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase)
    have hinvLog : Real.log ((1 - 1 / (p : ℝ))⁻¹) =
        -Real.log (1 - 1 / (p : ℝ)) := by
      rw [Real.log_inv]
    have halg :
        (1 - 1 / (p : ℝ))⁻¹ - 1 =
          (1 : ℝ) / (p : ℝ) +
            1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [hp0, hp1]
      ring
    rw [hinvLog, halg] at hlog
    exact hlog
  have hlogProduct :
      Real.log (partial_euler_product N) ≤
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    calc
      Real.log (partial_euler_product N) =
          ∑ p ∈ P, -Real.log (1 - 1 / (p : ℝ)) := by
        rw [show partial_euler_product N =
            ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ by
          simp [P, partial_euler_product]]
        rw [Real.log_prod]
        · apply Finset.sum_congr rfl
          intro p hpP
          rw [Real.log_inv]
        · intro p hpP
          have hp : p.Prime := (Finset.mem_filter.mp hpP).2
          have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
          exact inv_ne_zero (ne_of_gt (sub_pos.mpr
            (by simpa [one_div] using inv_lt_one_of_one_lt₀ hpR)))
      _ ≤ ∑ p ∈ P,
          ((1 : ℝ) / (p : ℝ) +
            1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.sum_le_sum hterm
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Finset.sum_add_distrib]
  have hcorr :
      (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
    have hsub : P ⊆ Finset.Icc 2 N := by
      intro p hpP
      have hpP' : p ∈ (Finset.Icc 1 N).filter Nat.Prime := by
        simpa [P] using hpP
      have hp' := Finset.mem_filter.mp hpP'
      exact Finset.mem_Icc.mpr
        ⟨hp'.2.two_le, (Finset.mem_Icc.mp hp'.1).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n hn _ => by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        exact div_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by linarith))))).trans
      (TauInvTypeMean448.sum_Icc_two_inv_mul_pred_le_one N)
  have hclogPos : 0 < cleanMertensLowerConstant * Real.log (N : ℝ) := by
    exact mul_pos cleanMertensLowerConstant_pos
      (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  have hprodPos : 0 < partial_euler_product N :=
    zero_lt_one.trans_le partial_euler_trivial_lower_bound
  have hlogLower := Real.log_le_log hclogPos
    (cleanMertensLowerConstant_mul_log_le_partialEulerProduct N (by omega))
  change Real.log (cleanMertensLowerConstant * Real.log (N : ℝ)) - 1 ≤ _
  change _ ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  linarith

/-- The clean upper reciprocal-prime estimate also holds at the endpoint
`N=2`; the proof of the imported version only recorded `N≥3`. -/
theorem reciprocal_prime_sum_upper_of_two (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ)) ≤
        Real.log (TauInvTypeMean448.cleanMertensConstant *
          Real.log (N : ℝ)) := by
  by_cases hN3 : 3 ≤ N
  · exact TauInvTypeMean448.reciprocal_prime_sum_upper N hN3
  · have hNeq : N = 2 := by omega
    subst N
    have hset : (Finset.Icc 1 2).filter Nat.Prime = {2} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hp⟩
        exact le_antisymm hp2 hp.two_le
      · intro hp
        subst p
        norm_num
    have hupper := TauInvTypeMean448.partialEulerProduct_le_cleanMertens 2
      (by norm_num)
    have hprodPos : 0 < partial_euler_product 2 :=
      zero_lt_one.trans_le partial_euler_trivial_lower_bound
    have hlogUpper := Real.log_le_log hprodPos hupper
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 :=
      le_trans (by norm_num) Real.log_two_gt_d9.le
    have hprod : partial_euler_product 2 = 2 := by
      rw [partial_euler_product, hset]
      norm_num
    rw [hprod] at hlogUpper
    rw [hset]
    norm_num
    exact hhalf.trans hlogUpper

private lemma primesBelow_succ_eq_filter_Icc (N : ℕ) :
    (N + 1).primesBelow = (Finset.Icc 1 N).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hpN⟩, hp⟩
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hpN, hp⟩

private lemma mixed_secondary_sum_le_one (N : ℕ) :
    (∑ p ∈ (N + 1).primesBelow,
      1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
  classical
  have hsub : (N + 1).primesBelow ⊆ Finset.Icc 2 N := by
    intro p hpP
    have hp' := Nat.mem_primesBelow.mp hpP
    exact Finset.mem_Icc.mpr
      ⟨hp'.2.two_le, Nat.le_of_lt_succ hp'.1⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n hn _ => by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact div_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by linarith))))).trans
    (TauInvTypeMean448.sum_Icc_two_inv_mul_pred_le_one N)

private lemma mixed_error_sum_le (N : ℕ) :
    (∑ p ∈ (N + 1).primesBelow,
      6 * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) ≤
        24 * Real.log 2 := by
  classical
  rw [← Finset.mul_sum]
  calc
    6 * ∑ p ∈ (N + 1).primesBelow,
        Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
      6 * (4 * Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [primesBelow_succ_eq_filter_Icc]
        have hset : (Finset.Icc 1 N).filter Nat.Prime = Nat.primesLE N := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨_, hpN⟩, hp⟩
            exact ⟨hpN, hp⟩
          · rintro ⟨hpN, hp⟩
            exact ⟨⟨hp.one_le, hpN⟩, hp⟩
        rw [hset]
        exact TauInvTypeMean448.sum_primesLE_log_div_sq_le N
    _ = 24 * Real.log 2 := by ring

/-- Mixed Euler exponent in the middle regime `N < 2^k`. -/
theorem sum_mixedLocalExponent_middle_le
    (N k : ℕ) (hN : 2 ≤ N) (hNk : N < 2 ^ k) :
    (∑ p ∈ (N + 1).primesBelow,
        WeightedTauInv448.mixedLocalExponent 3 k p) ≤
      (1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
        1 + 24 * Real.log 2 := by
  classical
  have hbase :
      (∑ p ∈ (N + 1).primesBelow,
        (if p < 2 ^ k then (1 : ℝ) / (4 * (p : ℝ))
          else 1 / (2 * (p : ℝ)))) ≤
        (1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) := by
    have hall : ∀ p ∈ (N + 1).primesBelow, p < 2 ^ k := by
      intro p hpP
      exact (Nat.mem_primesBelow.mp hpP).1.trans_le (Nat.succ_le_iff.mp hNk)
    rw [show (∑ p ∈ (N + 1).primesBelow,
        (if p < 2 ^ k then (1 : ℝ) / (4 * (p : ℝ))
          else 1 / (2 * (p : ℝ)))) =
        ∑ p ∈ (N + 1).primesBelow, (1 : ℝ) / (4 * (p : ℝ)) by
      apply Finset.sum_congr rfl
      intro p hpP
      rw [if_pos (hall p hpP)]]
    calc
      (∑ p ∈ (N + 1).primesBelow, (1 : ℝ) / (4 * (p : ℝ))) =
          (1 / 4 : ℝ) *
            ∑ p ∈ (N + 1).primesBelow, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hpP
        ring
      _ ≤ (1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) := by
        rw [primesBelow_succ_eq_filter_Icc]
        exact mul_le_mul_of_nonneg_left
          (reciprocal_prime_sum_upper_of_two N hN) (by norm_num)
  have hsecondary := mixed_secondary_sum_le_one N
  have herr := mixed_error_sum_le N
  simp_rw [WeightedTauInv448.mixedLocalExponent,
    Finset.sum_add_distrib]
  linarith

/-- Mixed Euler exponent in the large regime.  For `k≥2`, the missing
quarter of the prime mass below `2^k` is recovered from the weak Mertens
lower bound. -/
theorem sum_mixedLocalExponent_large_le
    (N k : ℕ) (hN : 2 ≤ N) (hk : 2 ≤ k) (hkN : 2 ^ k ≤ N) :
    (∑ p ∈ (N + 1).primesBelow,
        WeightedTauInv448.mixedLocalExponent 3 k p) ≤
      (1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) -
        (1 / 4 : ℝ) * Real.log
          (cleanMertensLowerConstant * Real.log ((2 ^ k : ℕ) : ℝ)) +
        (5 / 4 : ℝ) + 24 * Real.log 2 := by
  classical
  let Y : ℕ := 2 ^ k
  let P : Finset ℕ := (N + 1).primesBelow
  have hY2 : 2 ≤ Y := by
    dsimp [Y]
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    omega
  have hYcomp : ¬Nat.Prime Y := by
    intro hprime
    have h2dvd : 2 ∣ Y := by
      dsimp [Y]
      exact dvd_pow_self 2 (by omega : k ≠ 0)
    have hEq : 2 = Y :=
      (Nat.dvd_prime_two_le hprime (by norm_num)).mp h2dvd
    have hfour : 4 ≤ Y := by
      dsimp [Y]
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
      simpa using this
    omega
  have hsmallSet :
      P.filter (fun p => p < Y) = (Finset.Icc 1 Y).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, P, Nat.mem_primesBelow, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hpN, hp⟩, hpY⟩
      exact ⟨⟨hp.one_le, Nat.le_of_lt hpY⟩, hp⟩
    · rintro ⟨⟨_, hpY⟩, hp⟩
      have hpYlt : p < Y := lt_of_le_of_ne hpY (by
        intro hEq
        apply hYcomp
        simpa [hEq] using hp)
      exact ⟨⟨Nat.lt_succ_of_lt (lt_of_lt_of_le hpYlt hkN), hp⟩, hpYlt⟩
  have hsplit :
      (∑ p ∈ P, if p < Y then (1 : ℝ) / (4 * (p : ℝ))
          else 1 / (2 * (p : ℝ))) =
        (1 / 2 : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) -
          (1 / 4 : ℝ) *
            (∑ p ∈ P.filter (fun p => p < Y), (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hpP
    by_cases hpY : p < Y <;> simp [hpY] <;> ring
  have hupper :
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (TauInvTypeMean448.cleanMertensConstant *
          Real.log (N : ℝ)) := by
    rw [show P = (Finset.Icc 1 N).filter Nat.Prime by
      simpa [P] using primesBelow_succ_eq_filter_Icc N]
    exact reciprocal_prime_sum_upper_of_two N hN
  have hlower :
      Real.log (cleanMertensLowerConstant * Real.log (Y : ℝ)) - 1 ≤
        ∑ p ∈ P.filter (fun p => p < Y), (1 : ℝ) / (p : ℝ) := by
    rw [hsmallSet]
    exact reciprocal_prime_sum_lower Y hY2
  have hbase :
      (∑ p ∈ P, if p < Y then (1 : ℝ) / (4 * (p : ℝ))
          else 1 / (2 * (p : ℝ))) ≤
        (1 / 2 : ℝ) * Real.log
            (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) -
          (1 / 4 : ℝ) * Real.log
            (cleanMertensLowerConstant * Real.log (Y : ℝ)) + 1 / 4 := by
    rw [hsplit]
    nlinarith
  have hsecondary := mixed_secondary_sum_le_one N
  have herr := mixed_error_sum_le N
  change (∑ p ∈ P,
    WeightedTauInv448.mixedLocalExponent 3 k p) ≤ _
  simp_rw [WeightedTauInv448.mixedLocalExponent,
    Finset.sum_add_distrib]
  simp only [show (2 : ℝ) * 3 = 6 by norm_num]
  change
    (∑ p ∈ P, if p < 2 ^ k then (1 : ℝ) / (4 * (p : ℝ))
      else 1 / (2 * (p : ℝ))) +
      (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) +
      (∑ p ∈ P, 6 * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) ≤ _
  dsimp [Y] at hbase
  linarith

/-- Crude half-density exponent bound, used only for the exceptional
cutoff `k=1`. -/
theorem sum_mixedLocalExponent_crude_le
    (N k : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ (N + 1).primesBelow,
        WeightedTauInv448.mixedLocalExponent 3 k p) ≤
      (1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
        1 + 24 * Real.log 2 := by
  classical
  have hbase :
      (∑ p ∈ (N + 1).primesBelow,
        (if p < 2 ^ k then (1 : ℝ) / (4 * (p : ℝ))
          else 1 / (2 * (p : ℝ)))) ≤
        (1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) := by
    calc
      (∑ p ∈ (N + 1).primesBelow,
          (if p < 2 ^ k then (1 : ℝ) / (4 * (p : ℝ))
            else 1 / (2 * (p : ℝ)))) ≤
          ∑ p ∈ (N + 1).primesBelow, (1 : ℝ) / (2 * (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hpP
        by_cases hp : p < 2 ^ k
        · rw [if_pos hp]
          have hpPos : (0 : ℝ) < p := by
            exact_mod_cast (Nat.prime_of_mem_primesBelow hpP).pos
          have hden : 0 < 2 * (p : ℝ) := by positivity
          exact one_div_le_one_div_of_le hden (by nlinarith)
        · rw [if_neg hp]
      _ = (1 / 2 : ℝ) *
          ∑ p ∈ (N + 1).primesBelow, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hpP
        ring
      _ ≤ (1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) := by
        rw [primesBelow_succ_eq_filter_Icc]
        exact mul_le_mul_of_nonneg_left
          (reciprocal_prime_sum_upper_of_two N hN) (by norm_num)
  have hsecondary := mixed_secondary_sum_le_one N
  have herr := mixed_error_sum_le N
  simp_rw [WeightedTauInv448.mixedLocalExponent,
    Finset.sum_add_distrib]
  linarith

/-- The concrete sharp first correction in the coefficient-one global
logarithmic interface used by `WeightedTauInv448`. -/
theorem sharpShiftedReciprocalWeightAF_meanType :
    TauInvTypeMean448.IsTauInverseLogType
      sharpShiftedReciprocalWeightAF 3 := by
  refine
    { C_nonneg := by norm_num
      map_zero := sharpShiftedReciprocalWeightAF.map_zero
      map_one := sharpShiftedReciprocalWeightAF_one
      map_mul_of_coprime := fun hmn =>
        sharpShiftedReciprocalWeightAF_multiplicative.map_mul_of_coprime hmn
      nonneg := sharpShiftedReciprocalWeightAF_nonneg
      prime_pow_close := ?_ }
  intro p nu hp hnu
  have hlocal := sharpShiftedReciprocalWeightAF_prime_pow_close_inv hp hnu
  have hscale := TauInvCorrection448.one_add_log_le_three_log hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  calc
    |sharpShiftedReciprocalWeightAF (p ^ nu) -
        1 / ((nu + 1 : ℕ) : ℝ)| ≤ (1 : ℝ) / (p : ℝ) := by
      simpa [one_div] using hlocal
    _ ≤ (1 + Real.log (p : ℝ)) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ hpR.le
      have hlog : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp.one_le)
      linarith
    _ ≤ (3 * Real.log (p : ℝ)) / (p : ℝ) :=
      div_le_div_of_nonneg_right hscale hpR.le
    _ = 3 * Real.log (p : ℝ) / (p : ℝ) := rfl

private theorem sharp_diagonalEuler_product_le_exp_sum (N k : ℕ) :
    (∏ p ∈ (N + 1).primesBelow,
        ErdosTenenbaumLemma2Scratch.diagonalEuler
          sharpShiftedReciprocalWeightAF (omegaWeightAF k) p) ≤
      Real.exp (∑ p ∈ (N + 1).primesBelow,
        WeightedTauInv448.mixedLocalExponent 3 k p) := by
  classical
  calc
    (∏ p ∈ (N + 1).primesBelow,
        ErdosTenenbaumLemma2Scratch.diagonalEuler
          sharpShiftedReciprocalWeightAF (omegaWeightAF k) p) ≤
      ∏ p ∈ (N + 1).primesBelow,
        Real.exp (WeightedTauInv448.mixedLocalExponent 3 k p) := by
          apply Finset.prod_le_prod
          · intro p hpP
            unfold ErdosTenenbaumLemma2Scratch.diagonalEuler
            exact tsum_nonneg fun j =>
              div_nonneg
                (mul_nonneg (sharpShiftedReciprocalWeightAF_nonneg _)
                  (omegaWeightAF_nonneg k _))
                (Nat.cast_nonneg _)
          · intro p hpP
            have h := WeightedTauInv448.weighted_localEuler_le_exp
              sharpShiftedReciprocalWeightAF_meanType k
              (Nat.prime_of_mem_primesBelow hpP)
            change
              (∑' j : ℕ,
                sharpShiftedReciprocalWeightAF (p ^ j) *
                    omegaWeightAF k (p ^ j) / (((p ^ j : ℕ) : ℝ))) ≤ _
            exact h
    _ = Real.exp (∑ p ∈ (N + 1).primesBelow,
        WeightedTauInv448.mixedLocalExponent 3 k p) := by
      rw [Real.exp_sum]

theorem sharp_diagonalEuler_product_middle_le
    (N k : ℕ) (hN : 2 ≤ N) (hNk : N < 2 ^ k) :
    (∏ p ∈ (N + 1).primesBelow,
        ErdosTenenbaumLemma2Scratch.diagonalEuler
          sharpShiftedReciprocalWeightAF (omegaWeightAF k) p) ≤
      Real.exp ((1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
        1 + 24 * Real.log 2) := by
  exact (sharp_diagonalEuler_product_le_exp_sum N k).trans
    (Real.exp_le_exp.mpr (sum_mixedLocalExponent_middle_le N k hN hNk))

theorem sharp_diagonalEuler_product_large_le
    (N k : ℕ) (hN : 2 ≤ N) (hk : 2 ≤ k) (hkN : 2 ^ k ≤ N) :
    (∏ p ∈ (N + 1).primesBelow,
        ErdosTenenbaumLemma2Scratch.diagonalEuler
          sharpShiftedReciprocalWeightAF (omegaWeightAF k) p) ≤
      Real.exp ((1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) -
        (1 / 4 : ℝ) * Real.log
          (cleanMertensLowerConstant * Real.log ((2 ^ k : ℕ) : ℝ)) +
        (5 / 4 : ℝ) + 24 * Real.log 2) := by
  exact (sharp_diagonalEuler_product_le_exp_sum N k).trans
    (Real.exp_le_exp.mpr (sum_mixedLocalExponent_large_le N k hN hk hkN))

theorem sharp_diagonalEuler_product_crude_le
    (N k : ℕ) (hN : 2 ≤ N) :
    (∏ p ∈ (N + 1).primesBelow,
        ErdosTenenbaumLemma2Scratch.diagonalEuler
          sharpShiftedReciprocalWeightAF (omegaWeightAF k) p) ≤
      Real.exp ((1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (N : ℝ)) +
        1 + 24 * Real.log 2) := by
  exact (sharp_diagonalEuler_product_le_exp_sum N k).trans
    (Real.exp_le_exp.mpr (sum_mixedLocalExponent_crude_le N k hN))

/-! ## The unconditional arbitrary-residual estimate -/

lemma weightedTSum_le_succ
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (q k sigma z : ℕ) :
    weightedTSum w q k sigma z ≤ weightedTSum w q k sigma (z + 1) := by
  unfold weightedTSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    have ht' := Finset.mem_Ico.mp ht
    exact Finset.mem_Ico.mpr ⟨ht'.1, ht'.2.trans (Nat.lt_succ_self z)⟩
  · intro t ht _
    exact weightedTKernel_nonneg w hw q k sigma t

/-- HR Lemma 2 specialized to the concrete sharp first correction, at an
arbitrary mean-value length. -/
theorem sharpWeightedTSum_succ_le_HR
    {q : ℕ} (hq : q ≠ 0) (k N : ℕ) (hN : 2 ≤ N) :
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 (N + 1) ≤
      (HalberstamScratch.explicitMassConstant 1 1 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          ((∏ p ∈ (N + 1).primesBelow,
              ErdosTenenbaumLemma2Scratch.diagonalEuler
                sharpShiftedReciprocalWeightAF (omegaWeightAF k) p) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF k) q) := by
  apply weightedTSum_succ_le_HR_corrected
    sharpShiftedReciprocalWeightAF
    sharpShiftedReciprocalWeightAF_multiplicative
    sharpShiftedReciprocalWeightAF_one
    sharpShiftedReciprocalWeightAF_nonneg
    (fun n hn => sharpShiftedReciprocalWeightAF_pos hn)
    (Cpow := 1) (delta := 1) zero_le_one zero_lt_one
    sharpShiftedReciprocalWeightAF_powType
    sharpShiftedReciprocalWeightAF_logType hq 1 1 zero_le_one zero_le_one
    (by norm_num) k ?_ N hN
  intro p hp j
  simpa using sharpShiftedReciprocalWeightAF_weighted_normalized_le
    k (p := p) (i := q.factorization p) (j := j) hp

noncomputable def sharpWeightedMiddleConstant : ℝ :=
  (HalberstamScratch.explicitMassConstant 1 1 + 1) *
    Real.exp (1 + 24 * Real.log 2) *
    TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
    (Real.log 2) ^ (1 / 4 : ℝ)

noncomputable def sharpWeightedLargeConstant : ℝ :=
  (HalberstamScratch.explicitMassConstant 1 1 + 1) *
    Real.exp ((5 / 4 : ℝ) + 24 * Real.log 2) *
    TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
    cleanMertensLowerConstant ^ (-(1 : ℝ) / 4)

noncomputable def sharpWeightedLargeOneConstant : ℝ :=
  (HalberstamScratch.explicitMassConstant 1 1 + 1) *
    Real.exp (1 + 24 * Real.log 2) *
    TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
    (Real.log 2) ^ (1 / 4 : ℝ)

/-- A single explicit uniform constant valid in all three regimes. -/
noncomputable def sharpWeightedThreeRegimeConstant : ℝ :=
  1 + sharpWeightedMiddleConstant + sharpWeightedLargeConstant +
    sharpWeightedLargeOneConstant

lemma sharpWeightedMiddleConstant_nonneg :
    0 ≤ sharpWeightedMiddleConstant := by
  have hm := HalberstamScratch.explicitMassConstant_nonneg
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
  unfold sharpWeightedMiddleConstant
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (by linarith) (Real.exp_pos _).le)
      (Real.rpow_nonneg TauInvTypeMean448.cleanMertensConstant_pos.le _))
    (Real.rpow_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le _)

lemma sharpWeightedLargeConstant_nonneg :
    0 ≤ sharpWeightedLargeConstant := by
  have hm := HalberstamScratch.explicitMassConstant_nonneg
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
  unfold sharpWeightedLargeConstant
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (by linarith) (Real.exp_pos _).le)
      (Real.rpow_nonneg TauInvTypeMean448.cleanMertensConstant_pos.le _))
    (Real.rpow_nonneg cleanMertensLowerConstant_pos.le _)

lemma sharpWeightedLargeOneConstant_nonneg :
    0 ≤ sharpWeightedLargeOneConstant := by
  have hm := HalberstamScratch.explicitMassConstant_nonneg
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
  unfold sharpWeightedLargeOneConstant
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (by linarith) (Real.exp_pos _).le)
      (Real.rpow_nonneg TauInvTypeMean448.cleanMertensConstant_pos.le _))
    (Real.rpow_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le _)

lemma sharpWeightedThreeRegimeConstant_nonneg :
    0 ≤ sharpWeightedThreeRegimeConstant := by
  unfold sharpWeightedThreeRegimeConstant
  linarith [sharpWeightedMiddleConstant_nonneg,
    sharpWeightedLargeConstant_nonneg,
    sharpWeightedLargeOneConstant_nonneg]

theorem sharpWeightedTSum_middle_le
    {q : ℕ} (hq : q ≠ 0) (k z : ℕ)
    (hz : 2 ≤ z) (hzk : z < 2 ^ k) :
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤
      sharpWeightedMiddleConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(3 : ℝ) / 4) := by
  have hmono := weightedTSum_le_succ sharpShiftedReciprocalWeightAF
    sharpShiftedReciprocalWeightAF_nonneg q k 2 z
  have hHR := sharpWeightedTSum_succ_le_HR hq k z hz
  have heuler := sharp_diagonalEuler_product_middle_le z k hz hzk
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hw2 : 0 ≤ hybridCorrectionWeight sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) q :=
    hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) q
  have hM : 0 ≤ HalberstamScratch.explicitMassConstant 1 1 + 1 := by
    have hm := HalberstamScratch.explicitMassConstant_nonneg
      (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    linarith
  have hscale : 0 ≤
      (HalberstamScratch.explicitMassConstant 1 1 + 1) *
        (z : ℝ) / Real.log (z : ℝ) :=
    div_nonneg (mul_nonneg hM (Nat.cast_nonneg z)) hlogz.le
  have hraw := hmono.trans (hHR.trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right heuler hw2) hscale))
  have hX : 0 < TauInvTypeMean448.cleanMertensConstant *
      Real.log (z : ℝ) :=
    mul_pos TauInvTypeMean448.cleanMertensConstant_pos hlogz
  have hexp :
      Real.exp ((1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) +
        1 + 24 * Real.log 2) =
      Real.exp (1 + 24 * Real.log 2) *
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
        (Real.log (z : ℝ)) ^ (1 / 4 : ℝ) := by
    have hqexp :
        Real.exp ((1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ))) =
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
          (Real.log (z : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow TauInvTypeMean448.cleanMertensConstant_pos.le hlogz.le,
        Real.rpow_def_of_pos hX]
      congr 1
      ring
    rw [show (1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) +
          1 + 24 * Real.log 2 =
        (1 / 4 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) +
          (1 + 24 * Real.log 2) by ring,
      Real.exp_add, hqexp]
    ring
  rw [hexp] at hraw
  have hzCancel : (Real.log (z : ℝ))⁻¹ *
      (Real.log (z : ℝ)) ^ (1 / 4 : ℝ) =
        (Real.log (z : ℝ)) ^ (-(3 : ℝ) / 4) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlogz]
    congr 1
    ring
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have htwoCancel :
      (Real.log 2) ^ (1 / 4 : ℝ) *
        (Real.log 2) ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hlog2]
    norm_num
  calc
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤
        (HalberstamScratch.explicitMassConstant 1 1 + 1) *
          (z : ℝ) / Real.log (z : ℝ) *
          ((Real.exp (1 + 24 * Real.log 2) *
              TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
              (Real.log (z : ℝ)) ^ (1 / 4 : ℝ)) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF k) q) := hraw
    _ = (HalberstamScratch.explicitMassConstant 1 1 + 1) *
          Real.exp (1 + 24 * Real.log 2) *
          TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log (z : ℝ)) ^ (-(3 : ℝ) / 4) := by
      rw [div_eq_mul_inv]
      calc
        _ = (HalberstamScratch.explicitMassConstant 1 1 + 1) *
              Real.exp (1 + 24 * Real.log 2) *
              TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
              (z : ℝ) *
              hybridCorrectionWeight sharpShiftedReciprocalWeightAF
                (omegaWeightAF k) q *
              ((Real.log (z : ℝ))⁻¹ *
                (Real.log (z : ℝ)) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [hzCancel]
    _ = sharpWeightedMiddleConstant * (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (Real.log z) ^ (-(3 : ℝ) / 4) := by
      unfold sharpWeightedMiddleConstant
      calc
        _ = (HalberstamScratch.explicitMassConstant 1 1 + 1) *
              Real.exp (1 + 24 * Real.log 2) *
              TauInvTypeMean448.cleanMertensConstant ^ (1 / 4 : ℝ) *
              (z : ℝ) *
              hybridCorrectionWeight sharpShiftedReciprocalWeightAF
                (omegaWeightAF k) q *
              ((Real.log 2) ^ (1 / 4 : ℝ) *
                (Real.log 2) ^ (-(1 : ℝ) / 4)) *
              (Real.log z) ^ (-(3 : ℝ) / 4) := by rw [htwoCancel]; ring
        _ = _ := by ring

theorem sharpWeightedTSum_large_of_two_le_k
    {q : ℕ} (hq : q ≠ 0) (k z : ℕ)
    (hk : 2 ≤ k) (hkz : 2 ^ k ≤ z) :
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤
      sharpWeightedLargeConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(1 : ℝ) / 2) := by
  have hz : 2 ≤ z := by
    have htwo : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
      omega
    exact htwo.trans hkz
  have hmono := weightedTSum_le_succ sharpShiftedReciprocalWeightAF
    sharpShiftedReciprocalWeightAF_nonneg q k 2 z
  have hHR := sharpWeightedTSum_succ_le_HR hq k z hz
  have heuler := sharp_diagonalEuler_product_large_le z k hz hk hkz
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogY : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 2 ^ k by
      have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (show 1 ≤ k by omega)
      omega)
  have hw2 : 0 ≤ hybridCorrectionWeight sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) q :=
    hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) q
  have hM : 0 ≤ HalberstamScratch.explicitMassConstant 1 1 + 1 := by
    have hm := HalberstamScratch.explicitMassConstant_nonneg
      (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    linarith
  have hscale : 0 ≤
      (HalberstamScratch.explicitMassConstant 1 1 + 1) *
        (z : ℝ) / Real.log (z : ℝ) :=
    div_nonneg (mul_nonneg hM (Nat.cast_nonneg z)) hlogz.le
  have hraw := hmono.trans (hHR.trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right heuler hw2) hscale))
  have hX : 0 < TauInvTypeMean448.cleanMertensConstant *
      Real.log (z : ℝ) :=
    mul_pos TauInvTypeMean448.cleanMertensConstant_pos hlogz
  have hY : 0 < cleanMertensLowerConstant *
      Real.log ((2 ^ k : ℕ) : ℝ) :=
    mul_pos cleanMertensLowerConstant_pos hlogY
  have hxpow :
      Real.exp ((1 / 2 : ℝ) * Real.log
        (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ))) =
      TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
        (Real.log (z : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow TauInvTypeMean448.cleanMertensConstant_pos.le hlogz.le,
      Real.rpow_def_of_pos hX]
    congr 1
    ring
  have hypow :
      Real.exp (-(1 / 4 : ℝ) * Real.log
        (cleanMertensLowerConstant * Real.log ((2 ^ k : ℕ) : ℝ))) =
      cleanMertensLowerConstant ^ (-(1 : ℝ) / 4) *
        (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (-(1 : ℝ) / 4) := by
    rw [← Real.mul_rpow cleanMertensLowerConstant_pos.le hlogY.le,
      Real.rpow_def_of_pos hY]
    congr 1
    ring
  have hexp :
      Real.exp ((1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) -
        (1 / 4 : ℝ) * Real.log
          (cleanMertensLowerConstant * Real.log ((2 ^ k : ℕ) : ℝ)) +
        (5 / 4 : ℝ) + 24 * Real.log 2) =
      Real.exp ((5 / 4 : ℝ) + 24 * Real.log 2) *
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
        (Real.log (z : ℝ)) ^ (1 / 2 : ℝ) *
        cleanMertensLowerConstant ^ (-(1 : ℝ) / 4) *
        (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (-(1 : ℝ) / 4) := by
    rw [show (1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) -
        (1 / 4 : ℝ) * Real.log
          (cleanMertensLowerConstant * Real.log ((2 ^ k : ℕ) : ℝ)) +
        (5 / 4 : ℝ) + 24 * Real.log 2 =
      (1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) +
      (-(1 / 4 : ℝ) * Real.log
          (cleanMertensLowerConstant * Real.log ((2 ^ k : ℕ) : ℝ))) +
      ((5 / 4 : ℝ) + 24 * Real.log 2) by ring,
      Real.exp_add, Real.exp_add, hxpow, hypow]
    ring
  rw [hexp] at hraw
  have hlogPow :
      Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k by norm_num,
      Real.log_pow]
  have hcutoffPow :
      (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (-(1 : ℝ) / 4) =
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
          (Real.log 2) ^ (-(1 : ℝ) / 4) := by
    rw [hlogPow, Real.mul_rpow hkR.le hlog2.le]
  rw [hcutoffPow] at hraw
  have hzCancel : (Real.log (z : ℝ))⁻¹ *
      (Real.log (z : ℝ)) ^ (1 / 2 : ℝ) =
        (Real.log (z : ℝ)) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlogz]
    congr 1
    ring
  calc
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤
      (HalberstamScratch.explicitMassConstant 1 1 + 1) *
        (z : ℝ) / Real.log (z : ℝ) *
        ((Real.exp ((5 / 4 : ℝ) + 24 * Real.log 2) *
            TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
            (Real.log (z : ℝ)) ^ (1 / 2 : ℝ) *
            cleanMertensLowerConstant ^ (-(1 : ℝ) / 4) *
            ((k : ℝ) ^ (-(1 : ℝ) / 4) *
              (Real.log 2) ^ (-(1 : ℝ) / 4))) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q) := hraw
    _ = sharpWeightedLargeConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(1 : ℝ) / 2) := by
      rw [div_eq_mul_inv]
      unfold sharpWeightedLargeConstant
      calc
        _ = (HalberstamScratch.explicitMassConstant 1 1 + 1) *
            Real.exp ((5 / 4 : ℝ) + 24 * Real.log 2) *
            TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
            cleanMertensLowerConstant ^ (-(1 : ℝ) / 4) *
            (z : ℝ) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF k) q *
            (Real.log 2) ^ (-(1 : ℝ) / 4) *
            (k : ℝ) ^ (-(1 : ℝ) / 4) *
            ((Real.log (z : ℝ))⁻¹ *
              (Real.log (z : ℝ)) ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hzCancel]

theorem sharpWeightedTSum_large_one
    {q : ℕ} (hq : q ≠ 0) (z : ℕ) (hz : 2 ≤ z) :
    weightedTSum sharpShiftedReciprocalWeightAF q 1 2 z ≤
      sharpWeightedLargeOneConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF 1) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (1 : ℝ) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(1 : ℝ) / 2) := by
  have hmono := weightedTSum_le_succ sharpShiftedReciprocalWeightAF
    sharpShiftedReciprocalWeightAF_nonneg q 1 2 z
  have hHR := sharpWeightedTSum_succ_le_HR hq 1 z hz
  have heuler := sharp_diagonalEuler_product_crude_le z 1 hz
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hw2 : 0 ≤ hybridCorrectionWeight sharpShiftedReciprocalWeightAF
      (omegaWeightAF 1) q :=
    hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF 1) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one 1) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg 1) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp j => omegaWeightAF_le_one 1 (p ^ j)) q
  have hM : 0 ≤ HalberstamScratch.explicitMassConstant 1 1 + 1 := by
    have hm := HalberstamScratch.explicitMassConstant_nonneg
      (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    linarith
  have hscale : 0 ≤
      (HalberstamScratch.explicitMassConstant 1 1 + 1) *
        (z : ℝ) / Real.log (z : ℝ) :=
    div_nonneg (mul_nonneg hM (Nat.cast_nonneg z)) hlogz.le
  have hraw := hmono.trans (hHR.trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right heuler hw2) hscale))
  have hX : 0 < TauInvTypeMean448.cleanMertensConstant *
      Real.log (z : ℝ) :=
    mul_pos TauInvTypeMean448.cleanMertensConstant_pos hlogz
  have hexp :
      Real.exp ((1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) +
        1 + 24 * Real.log 2) =
      Real.exp (1 + 24 * Real.log 2) *
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
        (Real.log (z : ℝ)) ^ (1 / 2 : ℝ) := by
    have hhexp :
        Real.exp ((1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ))) =
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
          (Real.log (z : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow TauInvTypeMean448.cleanMertensConstant_pos.le hlogz.le,
        Real.rpow_def_of_pos hX]
      congr 1
      ring
    rw [show (1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) +
          1 + 24 * Real.log 2 =
        (1 / 2 : ℝ) * Real.log
          (TauInvTypeMean448.cleanMertensConstant * Real.log (z : ℝ)) +
          (1 + 24 * Real.log 2) by ring,
      Real.exp_add, hhexp]
    ring
  rw [hexp] at hraw
  have hzCancel : (Real.log (z : ℝ))⁻¹ *
      (Real.log (z : ℝ)) ^ (1 / 2 : ℝ) =
        (Real.log (z : ℝ)) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlogz]
    congr 1
    ring
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have htwoCancel :
      (Real.log 2) ^ (1 / 4 : ℝ) *
        (Real.log 2) ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hlog2]
    norm_num
  calc
    weightedTSum sharpShiftedReciprocalWeightAF q 1 2 z ≤
      (HalberstamScratch.explicitMassConstant 1 1 + 1) *
        (z : ℝ) / Real.log (z : ℝ) *
        ((Real.exp (1 + 24 * Real.log 2) *
            TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
            (Real.log (z : ℝ)) ^ (1 / 2 : ℝ)) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF 1) q) := hraw
    _ = (HalberstamScratch.explicitMassConstant 1 1 + 1) *
        Real.exp (1 + 24 * Real.log 2) *
        TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
        (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF 1) q *
        (Real.log (z : ℝ)) ^ (-(1 : ℝ) / 2) := by
      rw [div_eq_mul_inv]
      calc
        _ = (HalberstamScratch.explicitMassConstant 1 1 + 1) *
            Real.exp (1 + 24 * Real.log 2) *
            TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
            (z : ℝ) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF 1) q *
            ((Real.log (z : ℝ))⁻¹ *
              (Real.log (z : ℝ)) ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hzCancel]
    _ = sharpWeightedLargeOneConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF 1) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (1 : ℝ) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(1 : ℝ) / 2) := by
      unfold sharpWeightedLargeOneConstant
      rw [Real.one_rpow]
      calc
        _ = (HalberstamScratch.explicitMassConstant 1 1 + 1) *
            Real.exp (1 + 24 * Real.log 2) *
            TauInvTypeMean448.cleanMertensConstant ^ (1 / 2 : ℝ) *
            (z : ℝ) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF 1) q *
            ((Real.log 2) ^ (1 / 4 : ℝ) *
              (Real.log 2) ^ (-(1 : ℝ) / 4)) *
            (Real.log z) ^ (-(1 : ℝ) / 2) := by rw [htwoCancel]; ring
        _ = _ := by ring

theorem sharpWeightedTSum_large_le
    {q : ℕ} (hq : q ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    (z : ℕ) (hkz : 2 ^ k ≤ z) :
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤
      (max sharpWeightedLargeConstant sharpWeightedLargeOneConstant) *
        (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(1 : ℝ) / 2) := by
  by_cases hk1 : k = 1
  · subst k
    have h := sharpWeightedTSum_large_one hq z (by simpa using hkz)
    have hfac : 0 ≤ (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF 1) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (1 : ℝ) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(1 : ℝ) / 2) := by
      have hw2 := hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
        (omegaWeightAF 1) sharpShiftedReciprocalWeightAF_one
        (omegaWeightAF_one 1) sharpShiftedReciprocalWeightAF_nonneg
        (omegaWeightAF_nonneg 1) sharpShiftedReciprocalWeightAF_logType
        (fun {p} hp j => omegaWeightAF_le_one 1 (p ^ j)) q
      positivity
    calc
      weightedTSum sharpShiftedReciprocalWeightAF q 1 2 z ≤ _ := h
      _ = sharpWeightedLargeOneConstant *
          ((z : ℝ) * hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF 1) q *
          (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (1 : ℝ) ^ (-(1 : ℝ) / 4) *
          (Real.log z) ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ max sharpWeightedLargeConstant sharpWeightedLargeOneConstant *
          ((z : ℝ) * hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF 1) q *
          (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (1 : ℝ) ^ (-(1 : ℝ) / 4) *
          (Real.log z) ^ (-(1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hfac
      _ = _ := by ring
  · have hk2 : 2 ≤ k := by omega
    have h := sharpWeightedTSum_large_of_two_le_k hq k z hk2 hkz
    have hw2 := hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) q
    have hfac : 0 ≤ (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(1 : ℝ) / 2) := by positivity
    calc
      weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤ _ := h
      _ = sharpWeightedLargeConstant *
          ((z : ℝ) * hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4) *
          (Real.log z) ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ max sharpWeightedLargeConstant sharpWeightedLargeOneConstant *
          ((z : ℝ) * hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4) *
          (Real.log z) ^ (-(1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hfac
      _ = _ := by ring

/-- The unconditional, arbitrary-residual second mean estimate at
`y=1/2`, `theta=sigma=2`.  Both weights are concrete: the first is the
sharp shifted reciprocal-divisor correction, and the second is its genuine
hybrid Euler correction produced by HR Lemma 2. -/
theorem sharpWeightedTSum_half_le
    {q : ℕ} (hq : q ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    ∀ z, weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤
      if 2 ^ k ≤ z then
        sharpWeightedThreeRegimeConstant * (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4) *
          (Real.log z) ^ (-(1 : ℝ) / 2)
      else if 2 ≤ z then
        sharpWeightedThreeRegimeConstant * (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (Real.log z) ^ (-(3 : ℝ) / 4)
      else
        sharpWeightedThreeRegimeConstant *
          sharpShiftedReciprocalWeightAF q := by
  intro z
  split_ifs with hkz hz
  ·
    have h := sharpWeightedTSum_large_le hq k hk z hkz
    have hw2 := hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) q
    have hz2 : 2 ≤ z := by
      have hpow : 2 ≤ 2 ^ k := by
        have hp := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
        omega
      exact hpow.trans hkz
    have hlogz : 0 < Real.log (z : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hfac : 0 ≤ (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(1 : ℝ) / 2) := by positivity
    have hmax :
        max sharpWeightedLargeConstant sharpWeightedLargeOneConstant ≤
          sharpWeightedThreeRegimeConstant := by
      apply max_le
      · unfold sharpWeightedThreeRegimeConstant
        linarith [sharpWeightedMiddleConstant_nonneg,
          sharpWeightedLargeOneConstant_nonneg]
      · unfold sharpWeightedThreeRegimeConstant
        linarith [sharpWeightedMiddleConstant_nonneg,
          sharpWeightedLargeConstant_nonneg]
    calc
      weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤
        max sharpWeightedLargeConstant sharpWeightedLargeOneConstant *
          ((z : ℝ) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF k) q *
            (Real.log 2) ^ (-(1 : ℝ) / 4) *
            (k : ℝ) ^ (-(1 : ℝ) / 4) *
            (Real.log z) ^ (-(1 : ℝ) / 2)) := by
          simpa only [mul_assoc] using h
      _ ≤ sharpWeightedThreeRegimeConstant *
          ((z : ℝ) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF k) q *
            (Real.log 2) ^ (-(1 : ℝ) / 4) *
            (k : ℝ) ^ (-(1 : ℝ) / 4) *
            (Real.log z) ^ (-(1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hmax hfac
      _ = _ := by ring
  · have hzk : z < 2 ^ k := Nat.lt_of_not_ge hkz
    have h := sharpWeightedTSum_middle_le hq k z hz hzk
    have hw2 := hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) q
    have hlogz : 0 < Real.log (z : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hfac : 0 ≤ (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (Real.log z) ^ (-(3 : ℝ) / 4) := by positivity
    have hmid : sharpWeightedMiddleConstant ≤
        sharpWeightedThreeRegimeConstant := by
      unfold sharpWeightedThreeRegimeConstant
      linarith [sharpWeightedLargeConstant_nonneg,
        sharpWeightedLargeOneConstant_nonneg]
    calc
      weightedTSum sharpShiftedReciprocalWeightAF q k 2 z ≤
        sharpWeightedMiddleConstant *
          ((z : ℝ) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF k) q *
            (Real.log 2) ^ (-(1 : ℝ) / 4) *
            (Real.log z) ^ (-(3 : ℝ) / 4)) := by
          simpa only [mul_assoc] using h
      _ ≤ sharpWeightedThreeRegimeConstant *
          ((z : ℝ) *
            hybridCorrectionWeight sharpShiftedReciprocalWeightAF
              (omegaWeightAF k) q *
            (Real.log 2) ^ (-(1 : ℝ) / 4) *
            (Real.log z) ^ (-(3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hmid hfac
      _ = _ := by ring
  · have hz' : z < 2 := Nat.lt_of_not_ge hz
    have hright : 0 ≤ sharpWeightedThreeRegimeConstant *
        sharpShiftedReciprocalWeightAF q :=
      mul_nonneg sharpWeightedThreeRegimeConstant_nonneg
        (sharpShiftedReciprocalWeightAF_nonneg q)
    have hzCases : z = 0 ∨ z = 1 := by omega
    rcases hzCases with rfl | rfl <;>
      simpa [weightedTSum] using hright

end Prop3WeightedT448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Prop3ClosePair448.lean` -/

namespace Prop3ClosePair448

/-- The number of prime factors of `n` below `Y`, counted with
multiplicity.  This is the finite version of the Erdős--Tenenbaum
quantity `Ω(n,Y)`. -/
noncomputable def truncatedOmega (n Y : ℕ) : ℕ :=
  (n.primeFactorsList.filter fun p ↦ p < Y).length

/-- The specialized weight `2^(-Ω(n,Y))`, written with a natural power
to avoid any ambiguity about real exponentiation. -/
noncomputable def halfTruncatedOmegaWeight (n Y : ℕ) : ℝ :=
  ((1 : ℝ) / 2) ^ truncatedOmega n Y

lemma halfTruncatedOmegaWeight_two_pow (n k : ℕ) :
    halfTruncatedOmegaWeight n (2 ^ k) = Prop3WeightedT448.omegaWeight k n := by
  unfold halfTruncatedOmegaWeight truncatedOmega
  rw [Prop3WeightedT448.omegaWeight, Prop3WeightedT448.omegaBelow,
    zpow_neg, zpow_natCast, one_div, inv_pow]

/-! ## Literal primary-source orientation

The paper's displayed third pair sum is symmetric, keeps the dyadic
restriction on `d`, and puts the truncated-Omega weight on that same
variable.  The preceding results retain the originally delegated one-sided
orientation.  The following definition and theorem record the corrected
primary-source form as well. -/

/-! ## Concrete correction-weight consumer -/

/-! ## Formal half-open dyadic bins -/

/-- The close-pair mean using exactly the half-open formal bin
`[2^k,2^(k+1))` represented by `Finset.Ico`.  This is the convention used by
`Nat.log 2` and hence by the formal definition of `tauPlus`. -/
noncomputable def formalDyadicClosePairMean (w₃ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
    ∑ d' ∈ (Finset.Icc 1 (2 ^ (k + 2))).filter
        (fun d' ↦ d' ≠ d ∧ d < 2 * d' ∧ d' < 2 * d),
      halfTruncatedOmegaWeight d (2 ^ k) * w₃ (d * d')

/-- Finite close-pair assembly for the exact formal half-open dyadic bin.
The proof is the same finite transposition and exponent addition as in the
primary-source version; only `Ioo` is replaced by `Ico`. -/
theorem formalDyadicClosePairMean_le_of_HR
    (w₃ w₄ : ℕ → ℝ) (Cshift Cmean : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hCshift : 0 ≤ Cshift)
    (hshift : ∀ d' ∈ Finset.Icc 1 (2 ^ (k + 2)),
      (∑ d ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun d ↦ d' ≠ d ∧ d < 2 * d' ∧ d' < 2 * d),
        halfTruncatedOmegaWeight d (2 ^ k) * w₃ (d * d')) ≤
      Cshift * ((2 ^ k : ℕ) : ℝ) *
        (k : ℝ) ^ (-(3 : ℝ) / 4) * w₄ d')
    (hmean :
      (∑ d' ∈ Finset.Icc 1 (2 ^ (k + 2)), w₄ d') ≤
        Cmean * ((2 ^ k : ℕ) : ℝ) *
          (k : ℝ) ^ (-(1 : ℝ) / 2)) :
    formalDyadicClosePairMean w₃ k ≤
      (Cshift * Cmean) * (2 : ℝ) ^ (2 * k) *
        (k : ℝ) ^ (-(5 : ℝ) / 4) := by
  have hkReal : (0 : ℝ) < k := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hfactorNonneg :
      0 ≤ Cshift * ((2 ^ k : ℕ) : ℝ) *
        (k : ℝ) ^ (-(3 : ℝ) / 4) := by
    positivity
  have hkPowers :
      (k : ℝ) ^ (-(3 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 2) =
        (k : ℝ) ^ (-(5 : ℝ) / 4) := by
    rw [← Real.rpow_add hkReal]
    congr 1
    norm_num
  have htwoPowers :
      (((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) =
        (2 : ℝ) ^ (2 * k) := by
    norm_num [two_mul, pow_add]
  have htranspose : formalDyadicClosePairMean w₃ k =
      ∑ d' ∈ Finset.Icc 1 (2 ^ (k + 2)),
        ∑ d ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
            (fun d ↦ d' ≠ d ∧ d < 2 * d' ∧ d' < 2 * d),
          halfTruncatedOmegaWeight d (2 ^ k) * w₃ (d * d') := by
    unfold formalDyadicClosePairMean
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [htranspose]
  calc
    (∑ d' ∈ Finset.Icc 1 (2 ^ (k + 2)),
        ∑ d ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
            (fun d ↦ d' ≠ d ∧ d < 2 * d' ∧ d' < 2 * d),
          halfTruncatedOmegaWeight d (2 ^ k) * w₃ (d * d')) ≤
        ∑ d' ∈ Finset.Icc 1 (2 ^ (k + 2)),
          Cshift * ((2 ^ k : ℕ) : ℝ) *
            (k : ℝ) ^ (-(3 : ℝ) / 4) * w₄ d' :=
      Finset.sum_le_sum hshift
    _ = (Cshift * ((2 ^ k : ℕ) : ℝ) *
          (k : ℝ) ^ (-(3 : ℝ) / 4)) *
          (∑ d' ∈ Finset.Icc 1 (2 ^ (k + 2)), w₄ d') := by
      rw [Finset.mul_sum]
    _ ≤ (Cshift * ((2 ^ k : ℕ) : ℝ) *
          (k : ℝ) ^ (-(3 : ℝ) / 4)) *
          (Cmean * ((2 ^ k : ℕ) : ℝ) *
            (k : ℝ) ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hmean hfactorNonneg
    _ = (Cshift * Cmean) * (2 : ℝ) ^ (2 * k) *
          (k : ℝ) ^ (-(5 : ℝ) / 4) := by
      rw [← hkPowers, ← htwoPowers]
      ring

/-! ## Unconditional sharp close-pair estimate -/

end Prop3ClosePair448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/LogConvolution448.lean` -/

section
open Set MeasureTheory intervalIntegral

namespace LogConvolution448

/-!
Finite real-power estimates used when the logarithmic variables in the
Erdos--Tenenbaum argument are convolved.  We use `j + 1` in the basic power
sum, so every base is positive and the zero convention for `Real.rpow` never
enters the estimates.
-/

/-- Integral-test bound for a finite power sum below the critical exponent. -/
lemma sum_range_succ_rpow_neg_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-a)) ≤
      1 + ((N : ℝ) ^ (1 - a) - 1) / (1 - a) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-a)
  have hf : AntitoneOn f (Icc ((1 : ℕ) : ℝ) (N : ℝ)) := by
    exact (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr ha0)).mono
      (by
        intro x hx
        norm_num at hx ⊢
        exact zero_lt_one.trans_le hx.1)
  have htail := AntitoneOn.sum_le_integral_Ico (f := f) hN hf
  have hsum :
      (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-a)) =
        1 + ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-a) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range]
    rw [add_comm]
    norm_num
    congr 1
    funext j
    congr 1
    ring
  rw [hsum]
  gcongr
  calc
    (∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-a))
        ≤ ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-a) := by simpa [f] using htail
    _ = ((N : ℝ) ^ (1 - a) - 1) / (1 - a) := by
      rw [integral_rpow]
      · norm_num
        ring
      · left
        linarith

/-- The `1/2` power sum in the form used in logarithmic convolutions. -/
lemma sum_range_succ_rpow_neg_half_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have h := sum_range_succ_rpow_neg_le (1 / 2 : ℝ) (by norm_num) (by norm_num) N hN
  calc
    _ ≤ 1 + ((N : ℝ) ^ (1 - (1 / 2 : ℝ)) - 1) /
          (1 - (1 / 2 : ℝ)) := h
    _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      norm_num
      linarith

/-- Reflection permutes the positive interior indices of a natural interval. -/
lemma sum_Ioo_reflect (f : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.Ioo 0 N, f (N - j)) = ∑ j ∈ Finset.Ioo 0 N, f j := by
  classical
  apply Finset.sum_bij (fun j _ ↦ N - j)
  · intro j hj
    simp only [Finset.mem_Ioo] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_Ioo] at hj₁ hj₂
    omega
  · intro j hj
    refine ⟨N - j, ?_, ?_⟩
    · simp only [Finset.mem_Ioo] at hj ⊢
      omega
    · simp only [Finset.mem_Ioo] at hj
      omega
  · intro j hj
    rfl

lemma sum_Ioo_rpow_neg_half_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.Ioo 0 N, (j : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hsub : Finset.Ioo 0 N ⊆ Finset.Icc 1 N := by
    intro j hj
    simp only [Finset.mem_Ioo, Finset.mem_Icc] at hj ⊢
    omega
  calc
    (∑ j ∈ Finset.Ioo 0 N, (j : ℝ) ^ (-(1 / 2 : ℝ)))
        ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ ↦ Real.rpow_nonneg (by positivity) _)
    _ = ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      congr 2
      ring
    _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) :=
      sum_range_succ_rpow_neg_half_le N hN

/-- Replacing a positive scale by half of that scale costs at most a factor
two for exponents between zero and one. -/
lemma half_rpow_neg_le_two_mul (x q : ℝ) (hx : 0 < x)
    (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (x / 2) ^ (-q) ≤ 2 * x ^ (-q) := by
  rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
  have htwo : ((2 : ℝ) ^ (-q))⁻¹ ≤ 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ 2 by norm_num) hq1
  calc
    x ^ (-q) * ((2 : ℝ) ^ (-q))⁻¹ ≤ x ^ (-q) * 2 :=
      mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hx.le _)
    _ = 2 * x ^ (-q) := by ring

end LogConvolution448

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/ConvolutionExtra448.lean` -/

namespace ConvolutionExtra448

open LogConvolution448

/-- The finite `3/4` power sum needed at the middle-range endpoint. -/
lemma sum_Ioo_rpow_neg_three_quarters_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ Finset.Ioo 0 N, (j : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hsub : Finset.Ioo 0 N ⊆ Finset.Icc 1 N := by
    intro j hj
    simp only [Finset.mem_Ioo, Finset.mem_Icc] at hj ⊢
    omega
  calc
    (∑ j ∈ Finset.Ioo 0 N, (j : ℝ) ^ (-(3 / 4 : ℝ))) ≤
        ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-(3 / 4 : ℝ)) := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ ↦ Real.rpow_nonneg (by positivity) _)
    _ = ∑ j ∈ Finset.range N,
          ((j + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      congr 2
      ring
    _ ≤ 1 + ((N : ℝ) ^ (1 - (3 / 4 : ℝ)) - 1) /
          (1 - (3 / 4 : ℝ)) :=
      sum_range_succ_rpow_neg_le (3 / 4 : ℝ) (by norm_num)
        (by norm_num) N hN
    _ ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hp : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      norm_num at hp ⊢
      linarith

/-- The dyadic-shell convolution in the middle regime.  The coarse constant
is intentional: only the exponent `N⁻¹/⁴` is used downstream. -/
lemma convolution_three_quarters_half_le_twelve (N : ℕ) (hN : 2 ≤ N) :
    (∑ j ∈ Finset.Ioo 0 N,
        (j : ℝ) ^ (-(3 / 4 : ℝ)) *
          ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      12 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  classical
  let S := Finset.Ioo 0 N
  let low : Finset ℕ := S.filter (fun j ↦ 2 * j ≤ N)
  let high : Finset ℕ := S.filter (fun j ↦ ¬ 2 * j ≤ N)
  have hNR : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hN)
  have hhalf : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  have hsplit :
      (∑ j ∈ S,
          (j : ℝ) ^ (-(3 / 4 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
        (∑ j ∈ low,
          (j : ℝ) ^ (-(3 / 4 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) +
        ∑ j ∈ high,
          (j : ℝ) ^ (-(3 / 4 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun j ↦ 2 * j ≤ N)
      (fun j ↦ (j : ℝ) ^ (-(3 / 4 : ℝ)) *
        ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))).symm
  have hlow :
      (∑ j ∈ low,
          (j : ℝ) ^ (-(3 / 4 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        8 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ low, (j : ℝ) ^ (-(3 / 4 : ℝ)) *
            ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjS := (Finset.mem_filter.mp hj).1
        have hjlow := (Finset.mem_filter.mp hj).2
        have hbase : (N : ℝ) / 2 ≤ ((N - j : ℕ) : ℝ) := by
          have hNat : N ≤ 2 * (N - j) := by
            have hjlt := (Finset.mem_Ioo.mp hjS).2
            omega
          apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
          exact_mod_cast (by simpa [mul_comm] using hNat)
        have hpow := Real.rpow_le_rpow_of_nonpos hhalf hbase
          (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
        exact mul_le_mul_of_nonneg_left hpow
          (Real.rpow_nonneg (by positivity) _)
      _ = ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ low, (j : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ ≤ ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ S, (j : ℝ) ^ (-(3 / 4 : ℝ)) := by
        gcongr
        simpa [low] using Finset.filter_subset (fun j ↦ 2 * j ≤ N) S
      _ ≤ ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            (4 * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        gcongr
        exact sum_Ioo_rpow_neg_three_quarters_le N (by omega)
      _ ≤ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        gcongr
        exact half_rpow_neg_le_two_mul (N : ℝ) (1 / 2 : ℝ) hNR
          (by norm_num) (by norm_num)
      _ = 8 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 8 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hNR]
        norm_num
  have hhigh :
      (∑ j ∈ high,
          (j : ℝ) ^ (-(3 / 4 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ high, ((N : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjS := (Finset.mem_filter.mp hj).1
        have hjhigh := (Finset.mem_filter.mp hj).2
        have hbase : (N : ℝ) / 2 ≤ (j : ℝ) := by
          have hNat : N ≤ 2 * j := by omega
          apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
          exact_mod_cast (by simpa [mul_comm] using hNat)
        have hpow := Real.rpow_le_rpow_of_nonpos hhalf hbase
          (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
        exact mul_le_mul_of_nonneg_right hpow
          (Real.rpow_nonneg (by positivity) _)
      _ = ((N : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
            ∑ j ∈ high, ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ ((N : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
            ∑ j ∈ S, ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        gcongr
        simpa [high] using Finset.filter_subset (fun j ↦ ¬ 2 * j ≤ N) S
      _ = ((N : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
            ∑ j ∈ S, (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
        apply congrArg (fun z : ℝ ↦ ((N : ℝ) / 2) ^ (-(3 / 4 : ℝ)) * z)
        exact sum_Ioo_reflect (fun j ↦ (j : ℝ) ^ (-(1 / 2 : ℝ))) N
      _ ≤ ((N : ℝ) / 2) ^ (-(3 / 4 : ℝ)) *
            (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact sum_Ioo_rpow_neg_half_le N (by omega)
      _ ≤ (2 * (N : ℝ) ^ (-(3 / 4 : ℝ))) *
            (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact half_rpow_neg_le_two_mul (N : ℝ) (3 / 4 : ℝ) hNR
          (by norm_num) (by norm_num)
      _ = 4 * ((N : ℝ) ^ (-(3 / 4 : ℝ)) *
            (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hNR]
        norm_num
  rw [show (∑ j ∈ Finset.Ioo 0 N,
      (j : ℝ) ^ (-(3 / 4 : ℝ)) *
        ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
      (∑ j ∈ S, (j : ℝ) ^ (-(3 / 4 : ℝ)) *
        ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) by rfl, hsplit]
  linarith

/-- The long-range endpoint convolution is uniformly bounded. -/
lemma convolution_half_half_le_eight (N : ℕ) (hN : 2 ≤ N) :
    (∑ j ∈ Finset.Ioo 0 N,
        (j : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 8 := by
  classical
  let S := Finset.Ioo 0 N
  let low : Finset ℕ := S.filter (fun j ↦ 2 * j ≤ N)
  let high : Finset ℕ := S.filter (fun j ↦ ¬ 2 * j ≤ N)
  have hNR : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hN)
  have hhalf : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  have hsplit :
      (∑ j ∈ S,
          (j : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
        (∑ j ∈ low,
          (j : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) +
        ∑ j ∈ high,
          (j : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun j ↦ 2 * j ≤ N)
      (fun j ↦ (j : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))).symm
  have hlow :
      (∑ j ∈ low,
          (j : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 4 := by
    calc
      _ ≤ ∑ j ∈ low, (j : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjS := (Finset.mem_filter.mp hj).1
        have hjlow := (Finset.mem_filter.mp hj).2
        have hbase : (N : ℝ) / 2 ≤ ((N - j : ℕ) : ℝ) := by
          have hNat : N ≤ 2 * (N - j) := by
            have hjlt := (Finset.mem_Ioo.mp hjS).2
            omega
          apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
          exact_mod_cast (by simpa [mul_comm] using hNat)
        have hpow := Real.rpow_le_rpow_of_nonpos hhalf hbase
          (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
        exact mul_le_mul_of_nonneg_left hpow
          (Real.rpow_nonneg (by positivity) _)
      _ = ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ low, (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ ≤ ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ S, (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
        gcongr
        simpa [low] using Finset.filter_subset (fun j ↦ 2 * j ≤ N) S
      _ ≤ ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact sum_Ioo_rpow_neg_half_le N (by omega)
      _ ≤ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) *
            (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact half_rpow_neg_le_two_mul (N : ℝ) (1 / 2 : ℝ) hNR
          (by norm_num) (by norm_num)
      _ = 4 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 4 := by
        rw [← Real.rpow_add hNR]
        norm_num
  have hhigh :
      (∑ j ∈ high,
          (j : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 4 := by
    calc
      _ ≤ ∑ j ∈ high, ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjhigh := (Finset.mem_filter.mp hj).2
        have hbase : (N : ℝ) / 2 ≤ (j : ℝ) := by
          have hNat : N ≤ 2 * j := by omega
          apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
          exact_mod_cast (by simpa [mul_comm] using hNat)
        have hpow := Real.rpow_le_rpow_of_nonpos hhalf hbase
          (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
        exact mul_le_mul_of_nonneg_right hpow
          (Real.rpow_nonneg (by positivity) _)
      _ = ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ high, ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
      _ ≤ ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ S, ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        gcongr
        simpa [high] using Finset.filter_subset (fun j ↦ ¬ 2 * j ≤ N) S
      _ = ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            ∑ j ∈ S, (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
        apply congrArg (fun z : ℝ ↦ ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) * z)
        exact sum_Ioo_reflect (fun j ↦ (j : ℝ) ^ (-(1 / 2 : ℝ))) N
      _ ≤ ((N : ℝ) / 2) ^ (-(1 / 2 : ℝ)) *
            (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact sum_Ioo_rpow_neg_half_le N (by omega)
      _ ≤ (2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) *
            (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact half_rpow_neg_le_two_mul (N : ℝ) (1 / 2 : ℝ) hNR
          (by norm_num) (by norm_num)
      _ = 4 * ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 4 := by
        rw [← Real.rpow_add hNR]
        norm_num
  rw [show (∑ j ∈ Finset.Ioo 0 N,
      (j : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
      (∑ j ∈ S, (j : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((N - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) by rfl, hsplit]
  linarith

end ConvolutionExtra448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Prop3CutoffShell448.lean` -/

namespace Prop3CutoffShell448

open Prop3WeightedT448

/-! The dyadic-shell step between the two shifted mean-value estimates. -/

/-- A uniform constant for the first shifted estimate, including its
two-point endpoint. -/
noncomputable def firstShiftedEnvelopeConstant : ℝ :=
  Prop3ShiftedMean448.shiftedReciprocalMeanConstant +
    Real.sqrt (Real.log 4)

lemma firstShiftedEnvelopeConstant_nonneg :
    0 ≤ firstShiftedEnvelopeConstant := by
  unfold firstShiftedEnvelopeConstant
  exact add_nonneg
    Prop3ShiftedMean448.shiftedReciprocalMeanConstant_pos.le
    (Real.sqrt_nonneg _)

lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

lemma log_four_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)

lemma ceilDiv_ge_two_of_lt {z t : ℕ} (ht : 0 < t) (htz : t < z) :
    2 ≤ z ⌈/⌉ t := by
  by_contra h
  have hle : z ⌈/⌉ t ≤ 1 := by omega
  have hzle : z ≤ t := by
    calc
      z ≤ t * (z ⌈/⌉ t) := (ceilDiv_le_iff_le_mul ht).1 le_rfl
      _ ≤ t * 1 := Nat.mul_le_mul_left t hle
      _ = t := by simp
  omega

/-- The all-cutoff shifted bound is dominated by one uniform logarithmic
envelope.  The equality of nested ceiling divisions is the reason for using
`z = ceil (x/q)` in the shell argument. -/
theorem weightedFirstShiftedBoundAll_le_envelope
    {x q t : ℕ} (hq : 0 < q) (ht : 0 < t)
    (htz : t < x ⌈/⌉ q) :
    FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t) ≤
      firstShiftedEnvelopeConstant * ((x ⌈/⌉ q) ⌈/⌉ t : ℕ) *
        Prop3ShiftedMean448.sharpShiftedReciprocalWeight (q * t) /
          Real.sqrt (Real.log
            (2 * (((x ⌈/⌉ q) ⌈/⌉ t : ℕ) : ℝ))) := by
  let z := x ⌈/⌉ q
  let u := z ⌈/⌉ t
  have hu2 : 2 ≤ u := by
    dsimp [u, z]
    exact ceilDiv_ge_two_of_lt ht htz
  have huPos : 0 < (u : ℝ) := by positivity
  have hlog : 0 < Real.log (2 * (u : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 2 * u by omega)
  have hsqrt : 0 < Real.sqrt (Real.log (2 * (u : ℝ))) :=
    Real.sqrt_pos.2 hlog
  have hw : 0 ≤
      Prop3ShiftedMean448.sharpShiftedReciprocalWeight (q * t) :=
    Prop3ShiftedMean448.sharpShiftedReciprocalWeight_nonneg _
  have hceil : x ⌈/⌉ (q * t) = u := by
    dsimp [u, z]
    exact (FirstShiftedSmall448.ceilDiv_mul x q t hq ht).symm
  by_cases hlarge : 3 ≤ u
  · rw [FirstShiftedSmall448.weightedFirstShiftedBoundAll, if_pos (hceil ▸ hlarge)]
    rw [hceil]
    apply div_le_div_of_nonneg_right _ hsqrt.le
    apply mul_le_mul_of_nonneg_right _ hw
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg u)
    unfold firstShiftedEnvelopeConstant
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · have hu : u = 2 := by omega
    have hnested : (x ⌈/⌉ q) ⌈/⌉ t = u := by rfl
    rw [FirstShiftedSmall448.weightedFirstShiftedBoundAll,
      if_neg (by simpa [hceil] using hlarge)]
    rw [hnested, hu]
    ·
      norm_num only [Nat.cast_ofNat]
      have hsqrt4 : 0 < Real.sqrt (Real.log (4 : ℝ)) :=
        Real.sqrt_pos.2 log_four_pos
      rw [div_eq_mul_inv]
      have hconst : Real.sqrt (Real.log (4 : ℝ)) ≤
          firstShiftedEnvelopeConstant := by
        unfold firstShiftedEnvelopeConstant
        linarith [Prop3ShiftedMean448.shiftedReciprocalMeanConstant_pos]
      have hunit : (1 : ℝ) ≤
          firstShiftedEnvelopeConstant * 2 *
            (Real.sqrt (Real.log (4 : ℝ)))⁻¹ := by
        have hinv : 0 ≤ (Real.sqrt (Real.log (4 : ℝ)))⁻¹ := by positivity
        calc
          (1 : ℝ) = Real.sqrt (Real.log (4 : ℝ)) *
              (Real.sqrt (Real.log (4 : ℝ)))⁻¹ := by
                field_simp [hsqrt4.ne']
          _ ≤ firstShiftedEnvelopeConstant *
              (Real.sqrt (Real.log (4 : ℝ)))⁻¹ :=
                mul_le_mul_of_nonneg_right hconst hinv
          _ ≤ firstShiftedEnvelopeConstant * 2 *
              (Real.sqrt (Real.log (4 : ℝ)))⁻¹ := by
                have hc := firstShiftedEnvelopeConstant_nonneg
                nlinarith [mul_nonneg hc hinv]
      nlinarith [mul_nonneg hw (sub_nonneg.mpr hunit)]

/-- Number of dyadic `t`-shells below a nontrivial residual cutoff. -/
def shellHeight (z : ℕ) : ℕ := Nat.log 2 (z - 1) + 1

/-- The shell `2^j ≤ t < 2^(j+1)`, intersected with `0 < t < z`. -/
def dyadicTShell (z j : ℕ) : Finset ℕ :=
  (Finset.Ico 1 z).filter (fun t ↦ Nat.log 2 t = j)

lemma mem_dyadicTShell {z j t : ℕ} :
    t ∈ dyadicTShell z j ↔
      1 ≤ t ∧ t < z ∧ Nat.log 2 t = j := by
  simp [dyadicTShell, and_assoc]

lemma log_lt_shellHeight {z t : ℕ} (ht : t ∈ Finset.Ico 1 z) :
    Nat.log 2 t < shellHeight z := by
  have ht' := Finset.mem_Ico.mp ht
  have htle : t ≤ z - 1 := by omega
  unfold shellHeight
  exact Nat.lt_succ_of_le (Nat.log_mono_right htle)

lemma sum_dyadicTShell (z : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (shellHeight z), ∑ t ∈ dyadicTShell z j, f t) =
      ∑ t ∈ Finset.Ico 1 z, f t := by
  classical
  exact Finset.sum_fiberwise_of_maps_to
    (fun t ht ↦ Finset.mem_range.mpr (log_lt_shellHeight ht)) f

lemma dyadicTShell_subset_prefix {z j : ℕ} :
    dyadicTShell z j ⊆ Finset.Ico 1 (2 ^ (j + 1)) := by
  intro t ht
  rw [mem_dyadicTShell] at ht
  refine Finset.mem_Ico.mpr ⟨ht.1, ?_⟩
  simpa [ht.2.2] using Nat.lt_pow_succ_log_self Nat.one_lt_two t

lemma pow_shellHeight_lt_two_mul {z : ℕ} (hz : 2 ≤ z) :
    2 ^ shellHeight z < 2 * z := by
  have hz1 : z - 1 ≠ 0 := by omega
  have hpow : 2 ^ Nat.log 2 (z - 1) ≤ z - 1 :=
    Nat.pow_log_le_self 2 hz1
  unfold shellHeight
  rw [pow_succ]
  omega

lemma le_pow_shellHeight {z : ℕ} (hz : 2 ≤ z) :
    z ≤ 2 ^ shellHeight z := by
  have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (z - 1)
  unfold shellHeight
  omega

lemma shell_ceilDiv_upper {z j t : ℕ} (hz : 2 ≤ z)
    (ht : t ∈ dyadicTShell z j) :
    z ⌈/⌉ t ≤ 2 ^ (shellHeight z - j) := by
  rw [mem_dyadicTShell] at ht
  have hj : j < shellHeight z := by
    rw [← ht.2.2]
    exact log_lt_shellHeight (Finset.mem_Ico.mpr ⟨ht.1, ht.2.1⟩)
  have htPow : 2 ^ j ≤ t := by
    simpa [ht.2.2] using Nat.pow_log_le_self 2 (by omega : t ≠ 0)
  rw [ceilDiv_le_iff_le_mul (by omega : 0 < t)]
  calc
    z ≤ 2 ^ shellHeight z := le_pow_shellHeight hz
    _ = 2 ^ j * 2 ^ (shellHeight z - j) := by
      rw [← pow_add]
      congr 1
      omega
    _ ≤ t * 2 ^ (shellHeight z - j) :=
      Nat.mul_le_mul_right _ htPow

lemma shell_log_lower {z j t : ℕ} (hz : 2 ≤ z)
    (ht : t ∈ dyadicTShell z j) (hj : j + 1 < shellHeight z) :
    ((shellHeight z - (j + 1) : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (2 * ((z ⌈/⌉ t : ℕ) : ℝ)) := by
  rw [mem_dyadicTShell] at ht
  let J := shellHeight z
  let b := J - (j + 1)
  let u := z ⌈/⌉ t
  have hb : 1 ≤ b := by dsimp [b, J]; omega
  have htPos : 0 < t := by omega
  have huPos : 0 < u := by
    dsimp [u]
    exact (ceilDiv_ge_two_of_lt htPos ht.2.1).trans' (by omega)
  have hzLower : 2 ^ (J - 1) < z := by
    have hz1 : z - 1 ≠ 0 := by omega
    have hpow : 2 ^ Nat.log 2 (z - 1) ≤ z - 1 :=
      Nat.pow_log_le_self 2 hz1
    dsimp [J, shellHeight]
    simpa using (show 2 ^ Nat.log 2 (z - 1) < z by omega)
  have htUpper : t < 2 ^ (j + 1) := by
    simpa [ht.2.2] using Nat.lt_pow_succ_log_self Nat.one_lt_two t
  have hzu : z ≤ t * u := by
    exact (ceilDiv_le_iff_le_mul htPos).1 le_rfl
  have hpowLt : 2 ^ (J - 1) < 2 ^ (j + 1) * u := by
    calc
      2 ^ (J - 1) < z := hzLower
      _ ≤ t * u := hzu
      _ < 2 ^ (j + 1) * u := Nat.mul_lt_mul_of_pos_right htUpper huPos
  have hJ : j + 1 ≤ J := by omega
  have hpowRewrite : 2 ^ (J - 1) = 2 ^ j * 2 ^ b := by
    rw [← pow_add]
    congr 1
    dsimp [b]
    omega
  have hrightRewrite : 2 ^ (j + 1) * u = 2 ^ j * (2 * u) := by
    rw [pow_succ]
    ring
  rw [hpowRewrite, hrightRewrite] at hpowLt
  have htwoU : 2 ^ b ≤ 2 * u := by
    have hpowPos : 0 < 2 ^ j := pow_pos (by norm_num) _
    exact (Nat.mul_lt_mul_left hpowPos).mp hpowLt |>.le
  have hcast : (((2 ^ b : ℕ) : ℝ)) ≤ 2 * (u : ℝ) := by
    exact_mod_cast htwoU
  have hpowPos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos (by norm_num : 0 < (2 : ℕ)) b)
  have hlog := Real.log_le_log hpowPos hcast
  rw [show Real.log (((2 ^ b : ℕ) : ℝ)) = (b : ℝ) * Real.log 2 by
    norm_num [Real.log_pow]] at hlog
  simpa [J, b, u] using hlog

lemma shell_envelope_factor_le {z j t : ℕ} (hz : 2 ≤ z)
    (ht : t ∈ dyadicTShell z j) (hj : j + 1 < shellHeight z) :
    ((z ⌈/⌉ t : ℕ) : ℝ) /
        Real.sqrt (Real.log (2 * ((z ⌈/⌉ t : ℕ) : ℝ))) ≤
      ((2 ^ (shellHeight z - (j + 1) + 1) : ℕ) : ℝ) *
        (Real.log 2) ^ (-(1 : ℝ) / 2) *
        ((shellHeight z - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
  let b := shellHeight z - (j + 1)
  let u := z ⌈/⌉ t
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hu2 : 2 ≤ u := by
    dsimp [u]
    rw [mem_dyadicTShell] at ht
    exact ceilDiv_ge_two_of_lt (by omega) ht.2.1
  have hlog2 : 0 < Real.log (2 : ℝ) := log_two_pos
  have hbR : 0 < (b : ℝ) := by positivity
  have hlogU : 0 < Real.log (2 * (u : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 2 * u by omega)
  have hlower : (b : ℝ) * Real.log 2 ≤ Real.log (2 * (u : ℝ)) := by
    simpa [b, u] using shell_log_lower hz ht hj
  have huUpper : u ≤ 2 ^ (b + 1) := by
    have h := shell_ceilDiv_upper hz ht
    have he : shellHeight z - j = b + 1 := by dsimp [b]; omega
    simpa [u, he] using h
  change (u : ℝ) / Real.sqrt (Real.log (2 * (u : ℝ))) ≤ _
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hlogU.le]
  have hpowLog :
      (Real.log (2 * (u : ℝ))) ^ (-(1 : ℝ) / 2) ≤
        ((b : ℝ) * Real.log 2) ^ (-(1 : ℝ) / 2) := by
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hbR hlog2) hlower (by norm_num)
  have hmulPow : ((b : ℝ) * Real.log 2) ^ (-(1 : ℝ) / 2) =
      (Real.log 2) ^ (-(1 : ℝ) / 2) *
        (b : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.mul_rpow hbR.le hlog2.le]
    ring
  rw [hmulPow] at hpowLog
  have huCast : (u : ℝ) ≤ ((2 ^ (b + 1) : ℕ) : ℝ) := by
    exact_mod_cast huUpper
  have hexp : (-(1 : ℝ) / 2) = (-(1 / 2 : ℝ)) := by ring
  rw [hexp] at hpowLog ⊢
  calc
    (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ (-(1 / 2 : ℝ)) ≤
        ((2 ^ (b + 1) : ℕ) : ℝ) *
          (Real.log (2 * (u : ℝ))) ^ (-(1 / 2 : ℝ)) := by
      gcongr
    _ ≤ ((2 ^ (b + 1) : ℕ) : ℝ) *
          ((Real.log 2) ^ (-(1 / 2 : ℝ)) *
            (b : ℝ) ^ (-(1 / 2 : ℝ))) := by
      gcongr
    _ = _ := by ring

lemma sharp_weightedTKernel_eq {q k t : ℕ} (ht : t ≠ 0) :
    weightedTKernel sharpShiftedReciprocalWeightAF q k 2 t =
      omegaWeight k t *
        Prop3ShiftedMean448.sharpShiftedReciprocalWeight (q * t) := by
  rw [weightedTKernel, roughIndicator_two_of_ne_zero ht]
  simp [Nat.mul_comm]

lemma sharpHybridCorrectionWeight_nonneg (k q : ℕ) :
    0 ≤ hybridCorrectionWeight sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) q := by
  exact hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
    (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
    (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
    (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
    (fun {p} hp n ↦ omegaWeightAF_le_one k (p ^ n)) q

/-- One interior dyadic shell, before inserting the arbitrary-cutoff HR
estimate.  This is the exact cancellation of the first shifted cutoff
against the length of the second shifted sum. -/
theorem dyadicTShell_firstShifted_le_weightedTSum
    {x q k z j : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hz : 2 ≤ z) (hj : j + 1 < shellHeight z) :
    (∑ t ∈ dyadicTShell z j,
      omegaWeight k t *
        FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      firstShiftedEnvelopeConstant *
        (((2 ^ (shellHeight z - (j + 1) + 1) : ℕ) : ℝ) *
          (Real.log 2) ^ (-(1 : ℝ) / 2) *
          ((shellHeight z - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
        weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ (j + 1)) := by
  let E : ℝ := (((2 ^ (shellHeight z - (j + 1) + 1) : ℕ) : ℝ) *
    (Real.log 2) ^ (-(1 : ℝ) / 2) *
    ((shellHeight z - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hc : 0 ≤ firstShiftedEnvelopeConstant :=
    firstShiftedEnvelopeConstant_nonneg
  calc
    (∑ t ∈ dyadicTShell z j,
        omegaWeight k t *
          FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      ∑ t ∈ dyadicTShell z j,
        firstShiftedEnvelopeConstant * E *
          weightedTKernel sharpShiftedReciprocalWeightAF q k 2 t := by
      apply Finset.sum_le_sum
      intro t ht
      have htData := (mem_dyadicTShell.mp ht)
      have htPos : 0 < t := by omega
      have hfirst := weightedFirstShiftedBoundAll_le_envelope hq htPos (by
        rw [← hzEq]
        exact htData.2.1)
      have hfac := shell_envelope_factor_le hz ht hj
      have homega := omegaWeight_nonneg k t
      have hw := Prop3ShiftedMean448.sharpShiftedReciprocalWeight_nonneg (q * t)
      calc
        omegaWeight k t *
            FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t) ≤
          omegaWeight k t *
            (firstShiftedEnvelopeConstant * (((x ⌈/⌉ q) ⌈/⌉ t : ℕ) : ℝ) *
              Prop3ShiftedMean448.sharpShiftedReciprocalWeight (q * t) /
                Real.sqrt (Real.log
                  (2 * ((((x ⌈/⌉ q) ⌈/⌉ t : ℕ) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hfirst homega
        _ = firstShiftedEnvelopeConstant *
            (((z ⌈/⌉ t : ℕ) : ℝ) /
              Real.sqrt (Real.log (2 * ((z ⌈/⌉ t : ℕ) : ℝ)))) *
            (omegaWeight k t *
              Prop3ShiftedMean448.sharpShiftedReciprocalWeight (q * t)) := by
                rw [hzEq]
                ring
        _ ≤ firstShiftedEnvelopeConstant * E *
            (omegaWeight k t *
              Prop3ShiftedMean448.sharpShiftedReciprocalWeight (q * t)) := by
                have hweight : 0 ≤ omegaWeight k t *
                    Prop3ShiftedMean448.sharpShiftedReciprocalWeight (q * t) :=
                  mul_nonneg homega hw
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hfac hc) hweight
        _ = firstShiftedEnvelopeConstant * E *
            weightedTKernel sharpShiftedReciprocalWeightAF q k 2 t := by
              rw [sharp_weightedTKernel_eq htPos.ne']
    _ = firstShiftedEnvelopeConstant * E *
        (∑ t ∈ dyadicTShell z j,
          weightedTKernel sharpShiftedReciprocalWeightAF q k 2 t) := by
      rw [Finset.mul_sum]
    _ ≤ firstShiftedEnvelopeConstant * E *
        weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ (j + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hE)
      unfold weightedTSum
      apply Finset.sum_le_sum_of_subset_of_nonneg dyadicTShell_subset_prefix
      intro t ht hnot
      exact weightedTKernel_nonneg sharpShiftedReciprocalWeightAF
        sharpShiftedReciprocalWeightAF_nonneg q k 2 t
    _ = _ := by rfl

lemma sharpWeightedTSum_two_pow_middle_le
    {q k a : ℕ} (hq : q ≠ 0) (ha : 1 ≤ a) (hak : a < k) :
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ a) ≤
      sharpWeightedThreeRegimeConstant * (((2 ^ a : ℕ) : ℝ)) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ)) *
        (a : ℝ) ^ (-(3 : ℝ) / 4) := by
  have hk : 1 ≤ k := by omega
  have hnot : ¬ 2 ^ k ≤ 2 ^ a := by
    simpa [Nat.pow_le_pow_iff_right Nat.one_lt_two] using (not_le.mpr hak)
  have htwo : 2 ≤ 2 ^ a := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) ha
    simpa using this
  have h := sharpWeightedTSum_half_le hq k hk (2 ^ a)
  rw [if_neg hnot, if_pos htwo] at h
  have haR : 0 < (a : ℝ) := by positivity
  have hlog2 : 0 < Real.log (2 : ℝ) := log_two_pos
  have hlog : Real.log (((2 ^ a : ℕ) : ℝ)) =
      (a : ℝ) * Real.log 2 := by
    norm_num [Real.log_pow]
  rw [hlog, Real.mul_rpow haR.le hlog2.le] at h
  calc
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ a) ≤
      sharpWeightedThreeRegimeConstant * (((2 ^ a : ℕ) : ℝ)) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        ((a : ℝ) ^ (-(3 : ℝ) / 4) *
          (Real.log 2) ^ (-(3 : ℝ) / 4)) := h
    _ = _ := by
      have hlogs : (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (Real.log 2) ^ (-(3 : ℝ) / 4) =
          (Real.log 2) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hlog2]
        congr 1
        ring
      rw [← hlogs]
      ring

lemma sharpWeightedTSum_two_pow_long_le
    {q k a : ℕ} (hq : q ≠ 0) (hk : 1 ≤ k) (hka : k ≤ a) :
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ a) ≤
      sharpWeightedThreeRegimeConstant * (((2 ^ a : ℕ) : ℝ)) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(3 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        (a : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hpow : 2 ^ k ≤ 2 ^ a :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hka
  have h := sharpWeightedTSum_half_le hq k hk (2 ^ a)
  rw [if_pos hpow] at h
  have ha : 1 ≤ a := hk.trans hka
  have haR : 0 < (a : ℝ) := by positivity
  have hlog2 : 0 < Real.log (2 : ℝ) := log_two_pos
  have hlog : Real.log (((2 ^ a : ℕ) : ℝ)) =
      (a : ℝ) * Real.log 2 := by
    norm_num [Real.log_pow]
  rw [hlog, Real.mul_rpow haR.le hlog2.le] at h
  calc
    weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ a) ≤
      sharpWeightedThreeRegimeConstant * (((2 ^ a : ℕ) : ℝ)) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(1 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        ((a : ℝ) ^ (-(1 : ℝ) / 2) *
          (Real.log 2) ^ (-(1 : ℝ) / 2)) := h
    _ = _ := by
      have hlogs : (Real.log 2) ^ (-(1 : ℝ) / 4) *
          (Real.log 2) ^ (-(1 : ℝ) / 2) =
          (Real.log 2) ^ (-(3 : ℝ) / 4) := by
        rw [← Real.rpow_add hlog2]
        congr 1
        ring
      rw [← hlogs]
      ring

lemma shell_power_product_le_four_mul {z j : ℕ} (hz : 2 ≤ z)
    (hj : j + 1 ≤ shellHeight z) :
    (((2 ^ (shellHeight z - (j + 1) + 1) : ℕ) : ℝ)) *
        (((2 ^ (j + 1) : ℕ) : ℝ)) ≤ 4 * (z : ℝ) := by
  have hpow := pow_shellHeight_lt_two_mul hz
  have hnat :
      2 ^ (shellHeight z - (j + 1) + 1) * 2 ^ (j + 1) ≤ 4 * z := by
    rw [← pow_add]
    have he : shellHeight z - (j + 1) + 1 + (j + 1) =
        shellHeight z + 1 := by omega
    rw [he, pow_succ]
    omega
  exact_mod_cast hnat

theorem dyadicTShell_firstShifted_middle_le
    {x q k z j : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hz : 2 ≤ z) (hj : j + 1 < shellHeight z) (hjk : j + 1 < k) :
    (∑ t ∈ dyadicTShell z j,
      omegaWeight k t *
        FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      4 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
        (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(3 : ℝ) / 2) *
        ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
        ((shellHeight z - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
  let a := j + 1
  let b := shellHeight z - a
  let W := hybridCorrectionWeight sharpShiftedReciprocalWeightAF
    (omegaWeightAF k) q
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : 1 ≤ b := by dsimp [a, b]; omega
  have hC : 0 ≤ firstShiftedEnvelopeConstant :=
    firstShiftedEnvelopeConstant_nonneg
  have hE : 0 ≤ (((2 ^ (b + 1) : ℕ) : ℝ) *
      (Real.log 2) ^ (-(1 : ℝ) / 2) *
      (b : ℝ) ^ (-(1 : ℝ) / 2)) := by positivity
  have hW : 0 ≤ W := by
    dsimp [W]
    exact hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp n ↦ omegaWeightAF_le_one k (p ^ n)) q
  have hbase := dyadicTShell_firstShifted_le_weightedTSum
    (k := k) hq hzEq hz hj
  have hHR := sharpWeightedTSum_two_pow_middle_le hq.ne' ha (by simpa [a] using hjk)
  have hprefix : 0 ≤ firstShiftedEnvelopeConstant *
      (((2 ^ (b + 1) : ℕ) : ℝ) *
        (Real.log 2) ^ (-(1 : ℝ) / 2) *
        (b : ℝ) ^ (-(1 : ℝ) / 2)) := mul_nonneg hC hE
  have hpowers : (((2 ^ (b + 1) : ℕ) : ℝ)) *
      (((2 ^ a : ℕ) : ℝ)) ≤ 4 * (z : ℝ) := by
    simpa [a, b] using shell_power_product_le_four_mul hz (by omega)
  calc
    (∑ t ∈ dyadicTShell z j,
        omegaWeight k t *
          FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      firstShiftedEnvelopeConstant *
        (((2 ^ (b + 1) : ℕ) : ℝ) *
          (Real.log 2) ^ (-(1 : ℝ) / 2) *
          (b : ℝ) ^ (-(1 : ℝ) / 2)) *
        weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ a) := by
          simpa [a, b] using hbase
    _ ≤ firstShiftedEnvelopeConstant *
        (((2 ^ (b + 1) : ℕ) : ℝ) *
          (Real.log 2) ^ (-(1 : ℝ) / 2) *
          (b : ℝ) ^ (-(1 : ℝ) / 2)) *
        (sharpWeightedThreeRegimeConstant * (((2 ^ a : ℕ) : ℝ)) * W *
          (Real.log 2) ^ (-(1 : ℝ)) *
          (a : ℝ) ^ (-(3 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left hHR hprefix
    _ ≤ 4 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
        (z : ℝ) * W *
        (Real.log 2) ^ (-(3 : ℝ) / 2) *
        (a : ℝ) ^ (-(3 : ℝ) / 4) *
        (b : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hrest : 0 ≤ firstShiftedEnvelopeConstant *
          sharpWeightedThreeRegimeConstant * W *
          (Real.log 2) ^ (-(3 : ℝ) / 2) *
          (a : ℝ) ^ (-(3 : ℝ) / 4) *
          (b : ℝ) ^ (-(1 : ℝ) / 2) := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg
                (mul_nonneg hC sharpWeightedThreeRegimeConstant_nonneg) hW)
                (Real.rpow_nonneg log_two_pos.le _))
              (Real.rpow_nonneg (Nat.cast_nonneg a) _))
          (Real.rpow_nonneg (Nat.cast_nonneg b) _)
      have hp := mul_le_mul_of_nonneg_right hpowers hrest
      have hlogs : (Real.log 2) ^ (-(1 : ℝ) / 2) *
          (Real.log 2) ^ (-(1 : ℝ)) =
          (Real.log 2) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add log_two_pos]
        congr 1
        ring
      calc
        firstShiftedEnvelopeConstant *
              (((2 ^ (b + 1) : ℕ) : ℝ) *
                (Real.log 2) ^ (-(1 : ℝ) / 2) *
                (b : ℝ) ^ (-(1 : ℝ) / 2)) *
            (sharpWeightedThreeRegimeConstant * (((2 ^ a : ℕ) : ℝ)) * W *
              (Real.log 2) ^ (-(1 : ℝ)) *
              (a : ℝ) ^ (-(3 : ℝ) / 4)) =
          (((2 ^ (b + 1) : ℕ) : ℝ) * (((2 ^ a : ℕ) : ℝ))) *
            (firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant * W *
              (Real.log 2) ^ (-(3 : ℝ) / 2) *
              (a : ℝ) ^ (-(3 : ℝ) / 4) *
              (b : ℝ) ^ (-(1 : ℝ) / 2)) := by
                rw [← hlogs]
                ring
        _ ≤ 4 * (z : ℝ) *
            (firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant * W *
              (Real.log 2) ^ (-(3 : ℝ) / 2) *
              (a : ℝ) ^ (-(3 : ℝ) / 4) *
              (b : ℝ) ^ (-(1 : ℝ) / 2)) := hp
        _ = _ := by ring
    _ = _ := by simp [a, b, W]

theorem dyadicTShell_firstShifted_long_le
    {x q k z j : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hz : 2 ≤ z) (hk : 1 ≤ k) (hj : j + 1 < shellHeight z)
    (hkj : k ≤ j + 1) :
    (∑ t ∈ dyadicTShell z j,
      omegaWeight k t *
        FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      4 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
        (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(5 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        ((j + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
        ((shellHeight z - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
  let a := j + 1
  let b := shellHeight z - a
  let W := hybridCorrectionWeight sharpShiftedReciprocalWeightAF
    (omegaWeightAF k) q
  have hb : 1 ≤ b := by dsimp [a, b]; omega
  have hC : 0 ≤ firstShiftedEnvelopeConstant :=
    firstShiftedEnvelopeConstant_nonneg
  have hE : 0 ≤ (((2 ^ (b + 1) : ℕ) : ℝ) *
      (Real.log 2) ^ (-(1 : ℝ) / 2) *
      (b : ℝ) ^ (-(1 : ℝ) / 2)) := by positivity
  have hW : 0 ≤ W := by
    dsimp [W]
    exact hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp n ↦ omegaWeightAF_le_one k (p ^ n)) q
  have hbase := dyadicTShell_firstShifted_le_weightedTSum
    (k := k) hq hzEq hz hj
  have hHR := sharpWeightedTSum_two_pow_long_le hq.ne' hk (by simpa [a] using hkj)
  have hprefix : 0 ≤ firstShiftedEnvelopeConstant *
      (((2 ^ (b + 1) : ℕ) : ℝ) *
        (Real.log 2) ^ (-(1 : ℝ) / 2) *
        (b : ℝ) ^ (-(1 : ℝ) / 2)) := mul_nonneg hC hE
  have hpowers : (((2 ^ (b + 1) : ℕ) : ℝ)) *
      (((2 ^ a : ℕ) : ℝ)) ≤ 4 * (z : ℝ) := by
    simpa [a, b] using shell_power_product_le_four_mul hz (by omega)
  calc
    (∑ t ∈ dyadicTShell z j,
        omegaWeight k t *
          FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      firstShiftedEnvelopeConstant *
        (((2 ^ (b + 1) : ℕ) : ℝ) *
          (Real.log 2) ^ (-(1 : ℝ) / 2) *
          (b : ℝ) ^ (-(1 : ℝ) / 2)) *
        weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ a) := by
          simpa [a, b] using hbase
    _ ≤ firstShiftedEnvelopeConstant *
        (((2 ^ (b + 1) : ℕ) : ℝ) *
          (Real.log 2) ^ (-(1 : ℝ) / 2) *
          (b : ℝ) ^ (-(1 : ℝ) / 2)) *
        (sharpWeightedThreeRegimeConstant * (((2 ^ a : ℕ) : ℝ)) * W *
          (Real.log 2) ^ (-(3 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4) *
          (a : ℝ) ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hHR hprefix
    _ ≤ 4 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
        (z : ℝ) * W *
        (Real.log 2) ^ (-(5 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        (a : ℝ) ^ (-(1 : ℝ) / 2) *
        (b : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hrest : 0 ≤ firstShiftedEnvelopeConstant *
          sharpWeightedThreeRegimeConstant * W *
          (Real.log 2) ^ (-(5 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4) *
          (a : ℝ) ^ (-(1 : ℝ) / 2) *
          (b : ℝ) ^ (-(1 : ℝ) / 2) := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg
                (mul_nonneg
                  (mul_nonneg hC sharpWeightedThreeRegimeConstant_nonneg) hW)
                  (Real.rpow_nonneg log_two_pos.le _))
                (Real.rpow_nonneg (Nat.cast_nonneg k) _))
              (Real.rpow_nonneg (Nat.cast_nonneg a) _))
          (Real.rpow_nonneg (Nat.cast_nonneg b) _)
      have hp := mul_le_mul_of_nonneg_right hpowers hrest
      have hlogs : (Real.log 2) ^ (-(1 : ℝ) / 2) *
          (Real.log 2) ^ (-(3 : ℝ) / 4) =
          (Real.log 2) ^ (-(5 : ℝ) / 4) := by
        rw [← Real.rpow_add log_two_pos]
        congr 1
        ring
      calc
        firstShiftedEnvelopeConstant *
              (((2 ^ (b + 1) : ℕ) : ℝ) *
                (Real.log 2) ^ (-(1 : ℝ) / 2) *
                (b : ℝ) ^ (-(1 : ℝ) / 2)) *
            (sharpWeightedThreeRegimeConstant * (((2 ^ a : ℕ) : ℝ)) * W *
              (Real.log 2) ^ (-(3 : ℝ) / 4) *
              (k : ℝ) ^ (-(1 : ℝ) / 4) *
              (a : ℝ) ^ (-(1 : ℝ) / 2)) =
          (((2 ^ (b + 1) : ℕ) : ℝ) * (((2 ^ a : ℕ) : ℝ))) *
            (firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant * W *
              (Real.log 2) ^ (-(5 : ℝ) / 4) *
              (k : ℝ) ^ (-(1 : ℝ) / 4) *
              (a : ℝ) ^ (-(1 : ℝ) / 2) *
              (b : ℝ) ^ (-(1 : ℝ) / 2)) := by
                rw [← hlogs]
                ring
        _ ≤ 4 * (z : ℝ) *
            (firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant * W *
              (Real.log 2) ^ (-(5 : ℝ) / 4) *
              (k : ℝ) ^ (-(1 : ℝ) / 4) *
              (a : ℝ) ^ (-(1 : ℝ) / 2) *
              (b : ℝ) ^ (-(1 : ℝ) / 2)) := hp
        _ = _ := by ring
    _ = _ := by simp [a, b, W]

/-- The final shell has residual ceiling exactly two, so it is already a
subsum of the second shifted kernel, with no logarithmic envelope loss. -/
theorem dyadicTShell_last_le_weightedTSum
    {x q k z : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q) (hz : 2 ≤ z) :
    (∑ t ∈ dyadicTShell z (shellHeight z - 1),
      omegaWeight k t *
        FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      weightedTSum sharpShiftedReciprocalWeightAF q k 2
        (2 ^ shellHeight z) := by
  have hJ : 1 ≤ shellHeight z := by unfold shellHeight; omega
  calc
    (∑ t ∈ dyadicTShell z (shellHeight z - 1),
        omegaWeight k t *
          FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) =
      ∑ t ∈ dyadicTShell z (shellHeight z - 1),
        weightedTKernel sharpShiftedReciprocalWeightAF q k 2 t := by
      apply Finset.sum_congr rfl
      intro t ht
      have htData := mem_dyadicTShell.mp ht
      have htPos : 0 < t := by omega
      have hu2 : 2 ≤ z ⌈/⌉ t := ceilDiv_ge_two_of_lt htPos htData.2.1
      have huUpper := shell_ceilDiv_upper hz ht
      have hu : z ⌈/⌉ t = 2 := by
        have he : shellHeight z - (shellHeight z - 1) = 1 := by omega
        rw [he] at huUpper
        norm_num at huUpper
        omega
      have hceil : x ⌈/⌉ (q * t) = 2 := by
        rw [← FirstShiftedSmall448.ceilDiv_mul x q t hq htPos, ← hzEq, hu]
      rw [FirstShiftedSmall448.weightedFirstShiftedBoundAll, if_neg (by
        rw [hceil]
        omega)]
      rw [sharp_weightedTKernel_eq htPos.ne']
    _ ≤ ∑ t ∈ Finset.Ico 1 (2 ^ shellHeight z),
        weightedTKernel sharpShiftedReciprocalWeightAF q k 2 t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg dyadicTShell_subset_prefix
      intro t ht hnot
      exact weightedTKernel_nonneg sharpShiftedReciprocalWeightAF
        sharpShiftedReciprocalWeightAF_nonneg q k 2 t
    _ = weightedTSum sharpShiftedReciprocalWeightAF q k 2
        (2 ^ shellHeight z) := by rfl

/-- The exact cutoff convolution after the first shifted mean. -/
noncomputable def cutoffFirstShiftedSum (x q k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 (x ⌈/⌉ q),
    omegaWeight k t *
      FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)

lemma cutoffFirstShiftedSum_eq_shells (x q k : ℕ) :
    cutoffFirstShiftedSum x q k =
      ∑ j ∈ Finset.range (shellHeight (x ⌈/⌉ q)),
        ∑ t ∈ dyadicTShell (x ⌈/⌉ q) j,
          omegaWeight k t *
            FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t) := by
  unfold cutoffFirstShiftedSum
  exact (sum_dyadicTShell (x ⌈/⌉ q) _).symm

lemma sum_range_pred_add_last {J : ℕ} (hJ : 1 ≤ J) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range J, f j) =
      (∑ j ∈ Finset.range (J - 1), f j) + f (J - 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  rw [Finset.sum_range_succ]
  simp

lemma sum_range_pred_succ_eq_Ioo (J : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (J - 1), f (j + 1)) =
      ∑ a ∈ Finset.Ioo 0 J, f a := by
  by_cases hJ : J = 0
  · subst J
    simp
  have hset : Finset.Ioo 0 J = Finset.Ico 1 J := by
    ext a
    simp
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  omega

/-- Sum of all shells except the last two-point endpoint. -/
noncomputable def interiorCutoffShellSum (x q k : ℕ) : ℝ :=
  let z := x ⌈/⌉ q
  ∑ j ∈ Finset.range (shellHeight z - 1),
    ∑ t ∈ dyadicTShell z j,
      omegaWeight k t *
        FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)

theorem interiorCutoffShellSum_le
    {x q k z : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hz : 2 ≤ z) (hk : 1 ≤ k) (hJ : 2 ≤ shellHeight z) :
    interiorCutoffShellSum x q k ≤
      48 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(3 : ℝ) / 2) *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) +
        32 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(5 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4) := by
  let J := shellHeight z
  let W := hybridCorrectionWeight sharpShiftedReciprocalWeightAF
    (omegaWeightAF k) q
  let A : ℝ := 4 * firstShiftedEnvelopeConstant *
    sharpWeightedThreeRegimeConstant * (z : ℝ) * W *
    (Real.log 2) ^ (-(3 : ℝ) / 2)
  let B : ℝ := 4 * firstShiftedEnvelopeConstant *
    sharpWeightedThreeRegimeConstant * (z : ℝ) * W *
    (Real.log 2) ^ (-(5 : ℝ) / 4) *
    (k : ℝ) ^ (-(1 : ℝ) / 4)
  have hW : 0 ≤ W := by
    dsimp [W]
    exact hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp n ↦ omegaWeightAF_le_one k (p ^ n)) q
  have hA : 0 ≤ A := by
    dsimp only [A]
    have h₄E : 0 ≤ (4 : ℝ) * firstShiftedEnvelopeConstant :=
      mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg
    have h₄ES : 0 ≤ (4 : ℝ) * firstShiftedEnvelopeConstant *
        sharpWeightedThreeRegimeConstant :=
      mul_nonneg h₄E sharpWeightedThreeRegimeConstant_nonneg
    have h₄ESz : 0 ≤ (4 : ℝ) * firstShiftedEnvelopeConstant *
        sharpWeightedThreeRegimeConstant * (z : ℝ) :=
      mul_nonneg h₄ES (Nat.cast_nonneg z)
    have h₄ESzW : 0 ≤ (4 : ℝ) * firstShiftedEnvelopeConstant *
        sharpWeightedThreeRegimeConstant * (z : ℝ) * W :=
      mul_nonneg h₄ESz hW
    exact mul_nonneg h₄ESzW (Real.rpow_nonneg log_two_pos.le _)
  have hB : 0 ≤ B := by
    dsimp only [B]
    have h₄E : 0 ≤ (4 : ℝ) * firstShiftedEnvelopeConstant :=
      mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg
    have h₄ES : 0 ≤ (4 : ℝ) * firstShiftedEnvelopeConstant *
        sharpWeightedThreeRegimeConstant :=
      mul_nonneg h₄E sharpWeightedThreeRegimeConstant_nonneg
    have h₄ESz : 0 ≤ (4 : ℝ) * firstShiftedEnvelopeConstant *
        sharpWeightedThreeRegimeConstant * (z : ℝ) :=
      mul_nonneg h₄ES (Nat.cast_nonneg z)
    have h₄ESzW : 0 ≤ (4 : ℝ) * firstShiftedEnvelopeConstant *
        sharpWeightedThreeRegimeConstant * (z : ℝ) * W :=
      mul_nonneg h₄ESz hW
    have hlogpow : 0 ≤ (Real.log 2) ^ (-(5 : ℝ) / 4) :=
      Real.rpow_nonneg log_two_pos.le _
    exact mul_nonneg (mul_nonneg h₄ESzW hlogpow)
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hshell : ∀ j ∈ Finset.range (J - 1),
      (∑ t ∈ dyadicTShell z j,
        omegaWeight k t *
          FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
        A * ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
            ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) +
          B * ((j + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
            ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro j hj
    have hjlt : j + 1 < J := by
      have := Finset.mem_range.mp hj
      omega
    by_cases hjk : j + 1 < k
    · have hm := dyadicTShell_firstShifted_middle_le
        hq hzEq hz hjlt hjk
      have hlongNonneg : 0 ≤ B * ((j + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
          ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
      calc
        _ ≤ A * ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
            ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
              simpa [A, J, W] using hm
        _ ≤ _ := le_add_of_nonneg_right hlongNonneg
    · have hkj : k ≤ j + 1 := by omega
      have hl := dyadicTShell_firstShifted_long_le
        hq hzEq hz hk hjlt hkj
      have hmidNonneg : 0 ≤ A * ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
          ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
      calc
        _ ≤ B * ((j + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
            ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
              simpa [B, J, W] using hl
        _ ≤ _ := le_add_of_nonneg_left hmidNonneg
  have hmidConv :
      (∑ j ∈ Finset.range (J - 1),
        ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
          ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) ≤
        12 * (J : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [sum_range_pred_succ_eq_Ioo J (fun a ↦
      (a : ℝ) ^ (-(3 : ℝ) / 4) *
        ((J - a : ℕ) : ℝ) ^ (-(1 : ℝ) / 2))]
    convert ConvolutionExtra448.convolution_three_quarters_half_le_twelve J hJ using 1 <;>
      ring
  have hlongConv :
      (∑ j ∈ Finset.range (J - 1),
        ((j + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
          ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) ≤ 8 := by
    rw [sum_range_pred_succ_eq_Ioo J (fun a ↦
      (a : ℝ) ^ (-(1 : ℝ) / 2) *
        ((J - a : ℕ) : ℝ) ^ (-(1 : ℝ) / 2))]
    convert ConvolutionExtra448.convolution_half_half_le_eight J hJ using 1 <;>
      ring
  calc
    interiorCutoffShellSum x q k =
      ∑ j ∈ Finset.range (J - 1),
        ∑ t ∈ dyadicTShell z j,
          omegaWeight k t *
            FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t) := by
              simp [interiorCutoffShellSum, J, hzEq]
    _ ≤ ∑ j ∈ Finset.range (J - 1),
        (A * ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
            ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) +
          B * ((j + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
            ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) :=
      Finset.sum_le_sum hshell
    _ = A * (∑ j ∈ Finset.range (J - 1),
          ((j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) *
            ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) +
        B * (∑ j ∈ Finset.range (J - 1),
          ((j + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
            ((J - (j + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;>
        apply Finset.sum_congr rfl <;>
        intro i hi <;> ring
    _ ≤ A * (12 * (J : ℝ) ^ (-(1 : ℝ) / 4)) + B * 8 :=
      add_le_add (mul_le_mul_of_nonneg_left hmidConv hA)
        (mul_le_mul_of_nonneg_left hlongConv hB)
    _ = _ := by simp [A, B, J, W]; ring

lemma one_le_shellHeight {z : ℕ} : 1 ≤ shellHeight z := by
  unfold shellHeight
  omega

lemma shellHeight_ge_scale_of_pow_le {z k : ℕ} (hk : 1 ≤ k)
    (hpow : 2 ^ k ≤ z) : k ≤ shellHeight z := by
  have hz : 2 ≤ z := (by
    have htwo : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
      simpa using this
    exact htwo.trans hpow)
  have hp : 2 ^ k ≤ 2 ^ shellHeight z := hpow.trans (le_pow_shellHeight hz)
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hp

lemma shellHeight_le_scale_of_lt_pow {z k : ℕ} (hz : 2 ≤ z)
    (hpow : z < 2 ^ k) : shellHeight z ≤ k := by
  have hlower : 2 ^ (shellHeight z - 1) < z := by
    have hz1 : z - 1 ≠ 0 := by omega
    have h := Nat.pow_log_le_self 2 hz1
    simpa [shellHeight] using (show 2 ^ Nat.log 2 (z - 1) < z by omega)
  have hp : 2 ^ (shellHeight z - 1) < 2 ^ k := hlower.trans hpow
  have he : shellHeight z - 1 < k :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hp
  have hJ := one_le_shellHeight (z := z)
  omega

lemma nat_rpow_neg_quarter_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b : ℝ) ^ (-(1 : ℝ) / 4) ≤ (a : ℝ) ^ (-(1 : ℝ) / 4) := by
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast (show 0 < a by omega))
    (by exact_mod_cast hab) (by norm_num)

lemma nat_rpow_neg_half_le_one {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := by
  have h := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast ha : (1 : ℝ) ≤ a)
    (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  simpa using h

lemma nat_rpow_neg_three_quarters_le_neg_quarter {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) ^ (-(3 : ℝ) / 4) ≤ (a : ℝ) ^ (-(1 : ℝ) / 4) := by
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast ha) (by norm_num)

theorem lastCutoffShell_long_le
    {x q k z : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hk : 1 ≤ k) (hlong : 2 ^ k ≤ z) :
    (∑ t ∈ dyadicTShell z (shellHeight z - 1),
      omegaWeight k t *
        FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      2 * sharpWeightedThreeRegimeConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(3 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hz : 2 ≤ z := by
    have htwo : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
      simpa using this
    exact htwo.trans hlong
  let J := shellHeight z
  let W := hybridCorrectionWeight sharpShiftedReciprocalWeightAF
    (omegaWeightAF k) q
  have hkJ : k ≤ J := by
    dsimp [J]
    exact shellHeight_ge_scale_of_pow_le hk hlong
  have hlast := dyadicTShell_last_le_weightedTSum (k := k) hq hzEq hz
  have hHR := sharpWeightedTSum_two_pow_long_le hq.ne' hk hkJ
  have hpow : (((2 ^ J : ℕ) : ℝ)) ≤ 2 * (z : ℝ) := by
    exact_mod_cast (pow_shellHeight_lt_two_mul hz).le
  have hJhalf := nat_rpow_neg_half_le_one (one_le_shellHeight (z := z))
  have hW : 0 ≤ W := by
    dsimp [W]
    exact sharpHybridCorrectionWeight_nonneg k q
  have hnonneg : 0 ≤ sharpWeightedThreeRegimeConstant * W *
      (Real.log 2) ^ (-(3 : ℝ) / 4) *
      (k : ℝ) ^ (-(1 : ℝ) / 4) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg sharpWeightedThreeRegimeConstant_nonneg hW)
        (Real.rpow_nonneg log_two_pos.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  calc
    _ ≤ weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ J) := by
      simpa [J] using hlast
    _ ≤ sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
        (Real.log 2) ^ (-(3 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) *
        (J : ℝ) ^ (-(1 : ℝ) / 2) := hHR
    _ ≤ sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
        (Real.log 2) ^ (-(3 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) := by
      let R : ℝ := sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
        (Real.log 2) ^ (-(3 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4)
      have hR : 0 ≤ R := by
        dsimp [R]
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg sharpWeightedThreeRegimeConstant_nonneg
                (Nat.cast_nonneg (2 ^ J))) hW)
              (Real.rpow_nonneg log_two_pos.le _))
          (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      calc
        _ = R * (J : ℝ) ^ (-(1 : ℝ) / 2) := by rfl
        _ ≤ R * 1 := mul_le_mul_of_nonneg_left hJhalf hR
        _ = _ := by simp [R]
    _ ≤ 2 * sharpWeightedThreeRegimeConstant * (z : ℝ) * W *
        (Real.log 2) ^ (-(3 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) := by
      let R : ℝ := sharpWeightedThreeRegimeConstant * W *
        (Real.log 2) ^ (-(3 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4)
      have hR : 0 ≤ R := by
        dsimp [R]
        exact hnonneg
      calc
        _ = (((2 ^ J : ℕ) : ℝ)) * R := by ring
        _ ≤ (2 * (z : ℝ)) * R := mul_le_mul_of_nonneg_right hpow hR
        _ = _ := by simp [R]; ring
    _ = _ := by simp [W]

theorem lastCutoffShell_middle_le
    {x q k z : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hz : 2 ≤ z) (hk : 1 ≤ k) (hmiddle : z < 2 ^ k) :
    (∑ t ∈ dyadicTShell z (shellHeight z - 1),
      omegaWeight k t *
        FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t)) ≤
      2 * sharpWeightedThreeRegimeConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        ((Real.log 2) ^ (-(1 : ℝ)) +
          (Real.log 2) ^ (-(3 : ℝ) / 4)) *
        (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) := by
  let J := shellHeight z
  let W := hybridCorrectionWeight sharpShiftedReciprocalWeightAF
    (omegaWeightAF k) q
  have hJ : 1 ≤ J := one_le_shellHeight
  have hJk : J ≤ k := by
    dsimp [J]
    exact shellHeight_le_scale_of_lt_pow hz hmiddle
  have hlast := dyadicTShell_last_le_weightedTSum (k := k) hq hzEq hz
  have hpow : (((2 ^ J : ℕ) : ℝ)) ≤ 2 * (z : ℝ) := by
    exact_mod_cast (pow_shellHeight_lt_two_mul hz).le
  have hW : 0 ≤ W := by
    dsimp [W]
    exact hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp n ↦ omegaWeightAF_le_one k (p ^ n)) q
  calc
    _ ≤ weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ J) := by
      simpa [J] using hlast
    _ ≤ 2 * sharpWeightedThreeRegimeConstant * (z : ℝ) * W *
        ((Real.log 2) ^ (-(1 : ℝ)) +
          (Real.log 2) ^ (-(3 : ℝ) / 4)) *
        (J : ℝ) ^ (-(1 : ℝ) / 4) := by
      rcases hJk.eq_or_lt with hEq | hLt
      · subst k
        have hHR := sharpWeightedTSum_two_pow_long_le hq.ne' hJ le_rfl
        have h34 := nat_rpow_neg_three_quarters_le_neg_quarter hJ
        have hfac : 0 ≤ sharpWeightedThreeRegimeConstant * W :=
          mul_nonneg sharpWeightedThreeRegimeConstant_nonneg hW
        calc
          weightedTSum sharpShiftedReciprocalWeightAF q J 2 (2 ^ J) ≤
            sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
              (Real.log 2) ^ (-(3 : ℝ) / 4) *
              (J : ℝ) ^ (-(1 : ℝ) / 4) *
              (J : ℝ) ^ (-(1 : ℝ) / 2) := hHR
          _ = sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
              (Real.log 2) ^ (-(3 : ℝ) / 4) *
              (J : ℝ) ^ (-(3 : ℝ) / 4) := by
                have hJJ : (J : ℝ) ^ (-(1 : ℝ) / 4) *
                    (J : ℝ) ^ (-(1 : ℝ) / 2) =
                    (J : ℝ) ^ (-(3 : ℝ) / 4) := by
                  rw [← Real.rpow_add (by positivity : (0 : ℝ) < J)]
                  congr 1
                  ring
                calc
                  _ = (sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
                      (Real.log 2) ^ (-(3 : ℝ) / 4)) *
                        ((J : ℝ) ^ (-(1 : ℝ) / 4) *
                          (J : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
                  _ = (sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
                      (Real.log 2) ^ (-(3 : ℝ) / 4)) *
                        (J : ℝ) ^ (-(3 : ℝ) / 4) := by rw [hJJ]
                  _ = _ := by ring
          _ ≤ sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
              (Real.log 2) ^ (-(3 : ℝ) / 4) *
              (J : ℝ) ^ (-(1 : ℝ) / 4) := by
                have hcoef : 0 ≤ sharpWeightedThreeRegimeConstant *
                    (((2 ^ J : ℕ) : ℝ)) * W *
                    (Real.log 2) ^ (-(3 : ℝ) / 4) := by
                  exact mul_nonneg
                    (mul_nonneg
                      (mul_nonneg sharpWeightedThreeRegimeConstant_nonneg
                        (Nat.cast_nonneg (2 ^ J))) hW)
                    (Real.rpow_nonneg log_two_pos.le _)
                exact mul_le_mul_of_nonneg_left h34 hcoef
          _ ≤ 2 * sharpWeightedThreeRegimeConstant * (z : ℝ) * W *
              (Real.log 2) ^ (-(3 : ℝ) / 4) *
              (J : ℝ) ^ (-(1 : ℝ) / 4) := by
                let R : ℝ := sharpWeightedThreeRegimeConstant * W *
                  (Real.log 2) ^ (-(3 : ℝ) / 4) *
                  (J : ℝ) ^ (-(1 : ℝ) / 4)
                have hR : 0 ≤ R := by
                  dsimp [R]
                  exact mul_nonneg
                    (mul_nonneg
                      (mul_nonneg sharpWeightedThreeRegimeConstant_nonneg hW)
                      (Real.rpow_nonneg log_two_pos.le _))
                    (Real.rpow_nonneg (Nat.cast_nonneg J) _)
                calc
                  _ = (((2 ^ J : ℕ) : ℝ)) * R := by ring
                  _ ≤ (2 * (z : ℝ)) * R :=
                    mul_le_mul_of_nonneg_right hpow hR
                  _ = _ := by simp [R]; ring
          _ ≤ _ := by
            have hlogNonneg : 0 ≤ (Real.log 2) ^ (-(1 : ℝ)) := by positivity
            let R : ℝ := 2 * sharpWeightedThreeRegimeConstant * (z : ℝ) * W *
              (J : ℝ) ^ (-(1 : ℝ) / 4)
            have hR : 0 ≤ R := by
              dsimp [R]
              exact mul_nonneg
                (mul_nonneg
                  (mul_nonneg
                    (mul_nonneg (by norm_num) sharpWeightedThreeRegimeConstant_nonneg)
                    (Nat.cast_nonneg z)) hW)
                (Real.rpow_nonneg (Nat.cast_nonneg J) _)
            have hadd : (Real.log 2) ^ (-(3 : ℝ) / 4) ≤
                (Real.log 2) ^ (-(1 : ℝ)) +
                  (Real.log 2) ^ (-(3 : ℝ) / 4) :=
              le_add_of_nonneg_left hlogNonneg
            calc
              _ = R * (Real.log 2) ^ (-(3 : ℝ) / 4) := by ring
              _ ≤ R * ((Real.log 2) ^ (-(1 : ℝ)) +
                  (Real.log 2) ^ (-(3 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left hadd hR
              _ = _ := by ring
      · have hHR := sharpWeightedTSum_two_pow_middle_le hq.ne' hJ hLt
        have h34 := nat_rpow_neg_three_quarters_le_neg_quarter hJ
        calc
          weightedTSum sharpShiftedReciprocalWeightAF q k 2 (2 ^ J) ≤
            sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
              (Real.log 2) ^ (-(1 : ℝ)) *
              (J : ℝ) ^ (-(3 : ℝ) / 4) := hHR
          _ ≤ sharpWeightedThreeRegimeConstant * (((2 ^ J : ℕ) : ℝ)) * W *
              (Real.log 2) ^ (-(1 : ℝ)) *
              (J : ℝ) ^ (-(1 : ℝ) / 4) := by
                have hcoef : 0 ≤ sharpWeightedThreeRegimeConstant *
                    (((2 ^ J : ℕ) : ℝ)) * W *
                    (Real.log 2) ^ (-(1 : ℝ)) := by
                  exact mul_nonneg
                    (mul_nonneg
                      (mul_nonneg sharpWeightedThreeRegimeConstant_nonneg
                        (Nat.cast_nonneg (2 ^ J))) hW)
                    (Real.rpow_nonneg log_two_pos.le _)
                exact mul_le_mul_of_nonneg_left h34 hcoef
          _ ≤ 2 * sharpWeightedThreeRegimeConstant * (z : ℝ) * W *
              (Real.log 2) ^ (-(1 : ℝ)) *
              (J : ℝ) ^ (-(1 : ℝ) / 4) := by
                let R : ℝ := sharpWeightedThreeRegimeConstant * W *
                  (Real.log 2) ^ (-(1 : ℝ)) *
                  (J : ℝ) ^ (-(1 : ℝ) / 4)
                have hR : 0 ≤ R := by
                  dsimp [R]
                  exact mul_nonneg
                    (mul_nonneg
                      (mul_nonneg sharpWeightedThreeRegimeConstant_nonneg hW)
                      (Real.rpow_nonneg log_two_pos.le _))
                    (Real.rpow_nonneg (Nat.cast_nonneg J) _)
                calc
                  _ = (((2 ^ J : ℕ) : ℝ)) * R := by ring
                  _ ≤ (2 * (z : ℝ)) * R :=
                    mul_le_mul_of_nonneg_right hpow hR
                  _ = _ := by simp [R]; ring
          _ ≤ _ := by
            have hlogNonneg : 0 ≤ (Real.log 2) ^ (-(3 : ℝ) / 4) := by positivity
            let R : ℝ := 2 * sharpWeightedThreeRegimeConstant * (z : ℝ) * W *
              (J : ℝ) ^ (-(1 : ℝ) / 4)
            have hR : 0 ≤ R := by
              dsimp [R]
              exact mul_nonneg
                (mul_nonneg
                  (mul_nonneg
                    (mul_nonneg (by norm_num) sharpWeightedThreeRegimeConstant_nonneg)
                    (Nat.cast_nonneg z)) hW)
                (Real.rpow_nonneg (Nat.cast_nonneg J) _)
            have hadd : (Real.log 2) ^ (-(1 : ℝ)) ≤
                (Real.log 2) ^ (-(1 : ℝ)) +
                  (Real.log 2) ^ (-(3 : ℝ) / 4) :=
              le_add_of_nonneg_right hlogNonneg
            calc
              _ = R * (Real.log 2) ^ (-(1 : ℝ)) := by ring
              _ ≤ R * ((Real.log 2) ^ (-(1 : ℝ)) +
                  (Real.log 2) ^ (-(3 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left hadd hR
              _ = _ := by ring
    _ = _ := by simp [J, W]

lemma cutoffFirstShiftedSum_eq_interior_add_last
    {x q k z : ℕ} (hzEq : z = x ⌈/⌉ q) :
    cutoffFirstShiftedSum x q k =
      interiorCutoffShellSum x q k +
        ∑ t ∈ dyadicTShell z (shellHeight z - 1),
          omegaWeight k t *
            FirstShiftedSmall448.weightedFirstShiftedBoundAll x (q * t) := by
  subst z
  rw [cutoffFirstShiftedSum_eq_shells]
  rw [sum_range_pred_add_last (one_le_shellHeight (z := x ⌈/⌉ q))]
  rfl

lemma interiorAnalyticBound_nonneg (z k q : ℕ) :
    0 ≤
      48 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(3 : ℝ) / 2) *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) +
        32 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(5 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hW := sharpHybridCorrectionWeight_nonneg k q
  apply add_nonneg
  · exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg)
              sharpWeightedThreeRegimeConstant_nonneg)
            (Nat.cast_nonneg z)) hW)
        (Real.rpow_nonneg log_two_pos.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg (shellHeight z)) _)
  · exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg)
              sharpWeightedThreeRegimeConstant_nonneg)
            (Nat.cast_nonneg z)) hW)
        (Real.rpow_nonneg log_two_pos.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)

theorem cutoffFirstShiftedSum_long_raw_le
    {x q k z : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hk : 1 ≤ k) (hlong : 2 ^ k ≤ z) :
    cutoffFirstShiftedSum x q k ≤
      (48 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(3 : ℝ) / 2) *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) +
        32 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(5 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4)) +
      2 * sharpWeightedThreeRegimeConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (Real.log 2) ^ (-(3 : ℝ) / 4) *
        (k : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hz : 2 ≤ z := by
    have htwo : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
      simpa using this
    exact htwo.trans hlong
  rw [cutoffFirstShiftedSum_eq_interior_add_last hzEq]
  apply add_le_add
  · by_cases hJ : 2 ≤ shellHeight z
    · exact interiorCutoffShellSum_le hq hzEq hz hk hJ
    · have he : shellHeight z = 1 := by
        have := one_le_shellHeight (z := z)
        omega
      have hzero : interiorCutoffShellSum x q k = 0 := by
        have he' : shellHeight (x ⌈/⌉ q) = 1 := by simpa [← hzEq]
        simp [interiorCutoffShellSum, he']
      rw [hzero]
      exact interiorAnalyticBound_nonneg z k q
  · exact lastCutoffShell_long_le hq hzEq hk hlong

theorem cutoffFirstShiftedSum_middle_raw_le
    {x q k z : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hz : 2 ≤ z) (hk : 1 ≤ k) (hmiddle : z < 2 ^ k) :
    cutoffFirstShiftedSum x q k ≤
      (48 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(3 : ℝ) / 2) *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) +
        32 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
          (z : ℝ) *
          hybridCorrectionWeight sharpShiftedReciprocalWeightAF
            (omegaWeightAF k) q *
          (Real.log 2) ^ (-(5 : ℝ) / 4) *
          (k : ℝ) ^ (-(1 : ℝ) / 4)) +
      2 * sharpWeightedThreeRegimeConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        ((Real.log 2) ^ (-(1 : ℝ)) +
          (Real.log 2) ^ (-(3 : ℝ) / 4)) *
        (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) := by
  rw [cutoffFirstShiftedSum_eq_interior_add_last hzEq]
  apply add_le_add
  · by_cases hJ : 2 ≤ shellHeight z
    · exact interiorCutoffShellSum_le hq hzEq hz hk hJ
    · have he : shellHeight z = 1 := by
        have := one_le_shellHeight (z := z)
        omega
      have hzero : interiorCutoffShellSum x q k = 0 := by
        have he' : shellHeight (x ⌈/⌉ q) = 1 := by simpa [← hzEq]
        simp [interiorCutoffShellSum, he']
      rw [hzero]
      exact interiorAnalyticBound_nonneg z k q
  · exact lastCutoffShell_middle_le hq hzEq hz hk hmiddle

/-- Uniform constant for both nonempty residual regimes. -/
noncomputable def cutoffShellConstant : ℝ :=
  1 +
    48 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
      (Real.log 2) ^ (-(3 : ℝ) / 2) +
    32 * firstShiftedEnvelopeConstant * sharpWeightedThreeRegimeConstant *
      (Real.log 2) ^ (-(5 : ℝ) / 4) +
    2 * sharpWeightedThreeRegimeConstant *
      ((Real.log 2) ^ (-(1 : ℝ)) +
        (Real.log 2) ^ (-(3 : ℝ) / 4))

lemma cutoffShellConstant_nonneg : 0 ≤ cutoffShellConstant := by
  unfold cutoffShellConstant
  have hc₁ : 0 ≤ 48 * firstShiftedEnvelopeConstant *
      sharpWeightedThreeRegimeConstant * (Real.log 2) ^ (-(3 : ℝ) / 2) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg)
        sharpWeightedThreeRegimeConstant_nonneg)
      (Real.rpow_nonneg log_two_pos.le _)
  have hc₂ : 0 ≤ 32 * firstShiftedEnvelopeConstant *
      sharpWeightedThreeRegimeConstant * (Real.log 2) ^ (-(5 : ℝ) / 4) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg)
        sharpWeightedThreeRegimeConstant_nonneg)
      (Real.rpow_nonneg log_two_pos.le _)
  have hc₃ : 0 ≤ 2 * sharpWeightedThreeRegimeConstant *
      ((Real.log 2) ^ (-(1 : ℝ)) +
        (Real.log 2) ^ (-(3 : ℝ) / 4)) :=
    mul_nonneg (mul_nonneg (by norm_num) sharpWeightedThreeRegimeConstant_nonneg)
      (add_nonneg (Real.rpow_nonneg log_two_pos.le _)
        (Real.rpow_nonneg log_two_pos.le _))
  linarith

/-- Aggregate long-regime cutoff convolution in the form consumed by the
close-pair mean. -/
theorem cutoffFirstShiftedSum_long_le
    {x q k z : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hk : 1 ≤ k) (hlong : 2 ^ k ≤ z) :
    cutoffFirstShiftedSum x q k ≤
      cutoffShellConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (k : ℝ) ^ (-(1 : ℝ) / 4) := by
  let W := hybridCorrectionWeight sharpShiftedReciprocalWeightAF
    (omegaWeightAF k) q
  let c₁ := 48 * firstShiftedEnvelopeConstant *
    sharpWeightedThreeRegimeConstant * (Real.log 2) ^ (-(3 : ℝ) / 2)
  let c₂ := 32 * firstShiftedEnvelopeConstant *
    sharpWeightedThreeRegimeConstant * (Real.log 2) ^ (-(5 : ℝ) / 4)
  let c₃ := 2 * sharpWeightedThreeRegimeConstant *
    (Real.log 2) ^ (-(3 : ℝ) / 4)
  have hW : 0 ≤ W := by
    dsimp [W]
    exact hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp n ↦ omegaWeightAF_le_one k (p ^ n)) q
  have hc₁ : 0 ≤ c₁ := by
    dsimp only [c₁]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg)
        sharpWeightedThreeRegimeConstant_nonneg)
      (Real.rpow_nonneg log_two_pos.le _)
  have hc₂ : 0 ≤ c₂ := by
    dsimp only [c₂]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg)
        sharpWeightedThreeRegimeConstant_nonneg)
      (Real.rpow_nonneg log_two_pos.le _)
  have hc₃ : 0 ≤ c₃ := by
    dsimp only [c₃]
    exact mul_nonneg (mul_nonneg (by norm_num) sharpWeightedThreeRegimeConstant_nonneg)
      (Real.rpow_nonneg log_two_pos.le _)
  have hbase : 0 ≤ (z : ℝ) * W := mul_nonneg (Nat.cast_nonneg z) hW
  have hkpow : 0 ≤ (k : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
  have hkJ := shellHeight_ge_scale_of_pow_le hk hlong
  have hJpow := nat_rpow_neg_quarter_antitone hk hkJ
  have hraw := cutoffFirstShiftedSum_long_raw_le hq hzEq hk hlong
  have hc : c₁ + c₂ + c₃ ≤ cutoffShellConstant := by
    dsimp [c₁, c₂, c₃, cutoffShellConstant]
    have hextra : 0 ≤ 1 + 2 * sharpWeightedThreeRegimeConstant *
        (Real.log 2) ^ (-(1 : ℝ)) := by
      exact add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by norm_num) sharpWeightedThreeRegimeConstant_nonneg)
          (Real.rpow_nonneg log_two_pos.le _))
    linarith
  calc
    cutoffFirstShiftedSum x q k ≤
      (c₁ * ((z : ℝ) * W) *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) +
        c₂ * ((z : ℝ) * W) * (k : ℝ) ^ (-(1 : ℝ) / 4)) +
      c₃ * ((z : ℝ) * W) * (k : ℝ) ^ (-(1 : ℝ) / 4) := by
        convert hraw using 1 <;> dsimp [c₁, c₂, c₃, W] <;> ring
    _ ≤ (c₁ * ((z : ℝ) * W) * (k : ℝ) ^ (-(1 : ℝ) / 4) +
        c₂ * ((z : ℝ) * W) * (k : ℝ) ^ (-(1 : ℝ) / 4)) +
      c₃ * ((z : ℝ) * W) * (k : ℝ) ^ (-(1 : ℝ) / 4) := by
        gcongr
    _ = (c₁ + c₂ + c₃) *
        ((z : ℝ) * W * (k : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
    _ ≤ cutoffShellConstant *
        ((z : ℝ) * W * (k : ℝ) ^ (-(1 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hbase hkpow)
    _ = _ := by simp [W]; ring

/-- Aggregate middle-regime cutoff convolution.  Its remaining scale is the
quarter power of the number of residual dyadic shells. -/
theorem cutoffFirstShiftedSum_middle_le
    {x q k z : ℕ} (hq : 0 < q) (hzEq : z = x ⌈/⌉ q)
    (hz : 2 ≤ z) (hk : 1 ≤ k) (hmiddle : z < 2 ^ k) :
    cutoffFirstShiftedSum x q k ≤
      cutoffShellConstant * (z : ℝ) *
        hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k) q *
        (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) := by
  let W := hybridCorrectionWeight sharpShiftedReciprocalWeightAF
    (omegaWeightAF k) q
  let c₁ := 48 * firstShiftedEnvelopeConstant *
    sharpWeightedThreeRegimeConstant * (Real.log 2) ^ (-(3 : ℝ) / 2)
  let c₂ := 32 * firstShiftedEnvelopeConstant *
    sharpWeightedThreeRegimeConstant * (Real.log 2) ^ (-(5 : ℝ) / 4)
  let c₃ := 2 * sharpWeightedThreeRegimeConstant *
    ((Real.log 2) ^ (-(1 : ℝ)) +
      (Real.log 2) ^ (-(3 : ℝ) / 4))
  have hW : 0 ≤ W := by
    dsimp [W]
    exact hybridCorrectionWeight_nonneg sharpShiftedReciprocalWeightAF
      (omegaWeightAF k) sharpShiftedReciprocalWeightAF_one
      (omegaWeightAF_one k) sharpShiftedReciprocalWeightAF_nonneg
      (omegaWeightAF_nonneg k) sharpShiftedReciprocalWeightAF_logType
      (fun {p} hp n ↦ omegaWeightAF_le_one k (p ^ n)) q
  have hc₁ : 0 ≤ c₁ := by
    dsimp only [c₁]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg)
        sharpWeightedThreeRegimeConstant_nonneg)
      (Real.rpow_nonneg log_two_pos.le _)
  have hc₂ : 0 ≤ c₂ := by
    dsimp only [c₂]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) firstShiftedEnvelopeConstant_nonneg)
        sharpWeightedThreeRegimeConstant_nonneg)
      (Real.rpow_nonneg log_two_pos.le _)
  have hc₃ : 0 ≤ c₃ := by
    dsimp only [c₃]
    exact mul_nonneg (mul_nonneg (by norm_num) sharpWeightedThreeRegimeConstant_nonneg)
      (add_nonneg (Real.rpow_nonneg log_two_pos.le _)
        (Real.rpow_nonneg log_two_pos.le _))
  have hbase : 0 ≤ (z : ℝ) * W := mul_nonneg (Nat.cast_nonneg z) hW
  have hJpow : 0 ≤ (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJk := shellHeight_le_scale_of_lt_pow hz hmiddle
  have hkToJ := nat_rpow_neg_quarter_antitone
    (one_le_shellHeight (z := z)) hJk
  have hraw := cutoffFirstShiftedSum_middle_raw_le hq hzEq hz hk hmiddle
  have hc : c₁ + c₂ + c₃ ≤ cutoffShellConstant := by
    dsimp [c₁, c₂, c₃, cutoffShellConstant]
    linarith
  calc
    cutoffFirstShiftedSum x q k ≤
      (c₁ * ((z : ℝ) * W) *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) +
        c₂ * ((z : ℝ) * W) * (k : ℝ) ^ (-(1 : ℝ) / 4)) +
      c₃ * ((z : ℝ) * W) *
        (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) := by
        convert hraw using 1 <;> dsimp [c₁, c₂, c₃, W] <;> ring
    _ ≤ (c₁ * ((z : ℝ) * W) *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) +
        c₂ * ((z : ℝ) * W) *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4)) +
      c₃ * ((z : ℝ) * W) *
        (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4) := by
          gcongr
    _ = (c₁ + c₂ + c₃) *
        ((z : ℝ) * W *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
    _ ≤ cutoffShellConstant *
        ((z : ℝ) * W *
          (shellHeight z : ℝ) ^ (-(1 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hbase hJpow)
    _ = _ := by simp [W]; ring

end Prop3CutoffShell448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Prop3W2Close448.lean` -/

namespace Prop3W2Close448

open Prop3WeightedT448
open Prop3ClosePair448

/-- The second correction weight in the Proposition 3 iteration, bundled
as an arithmetic function for use by the shifted mean-value theorem. -/
noncomputable def secondCorrectionWeightAF (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨hybridCorrectionWeight sharpShiftedReciprocalWeightAF (omegaWeightAF k),
    hybridCorrectionWeight_zero _ _⟩

@[simp] lemma secondCorrectionWeightAF_apply (k n : ℕ) :
    secondCorrectionWeightAF k n =
      hybridCorrectionWeight sharpShiftedReciprocalWeightAF
        (omegaWeightAF k) n := rfl

@[simp] lemma secondCorrectionWeightAF_one (k : ℕ) :
    secondCorrectionWeightAF k 1 = 1 := by
  simp [secondCorrectionWeightAF]

lemma secondCorrectionWeightAF_multiplicative (k : ℕ) :
    (secondCorrectionWeightAF k).IsMultiplicative := by
  refine ⟨secondCorrectionWeightAF_one k, ?_⟩
  intro m n hmn
  exact hybridCorrectionWeight_mul_of_coprime _ _ hmn

/-- The sharp first correction is relatively trapped between `1/tau(p^nu)`
and `(4/3)/tau(p^nu)` at every prime power. -/
lemma sharpShiftedReciprocalWeightAF_relativeType :
    TauInvCorrection448.IsTauInverseRelativeType
      sharpShiftedReciprocalWeightAF 1 (4 / 3) := by
  refine
    { A_pos := by norm_num
      A_le_one := by norm_num
      one_le_B := by norm_num
      prime_pow_lower := ?_
      prime_pow_upper := ?_ }
  · intro p nu hp hnu
    rw [sharpShiftedReciprocalWeightAF_prime_pow hp hnu]
    have hden : (0 : ℝ) < (nu + 1 : ℕ) := by positivity
    have hlocal := Prop3ShiftedMean448.one_le_sharpLocalCorrection hp
    push_cast
    exact div_le_div_of_nonneg_right hlocal (by positivity)
  · intro p nu hp hnu
    rw [sharpShiftedReciprocalWeightAF_prime_pow hp hnu]
    have hden : (0 : ℝ) < (nu + 1 : ℕ) := by positivity
    have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlocal :
        Prop3ShiftedMean448.sharpLocalCorrection p ≤ 4 / 3 := by
      unfold Prop3ShiftedMean448.sharpLocalCorrection
      have hpos : (0 : ℝ) < 2 * p - 1 := by nlinarith
      rw [div_le_iff₀ hpos]
      nlinarith
    push_cast
    exact div_le_div_of_nonneg_right hlocal (by positivity)

/-- The concrete second correction has the uniform relative prime-power
bounds `3/35` and `12`. -/
lemma secondCorrectionWeightAF_relativeType (k : ℕ) :
    TauInvCorrection448.IsTauInverseRelativeType
      (secondCorrectionWeightAF k) (3 / 35) 12 := by
  let u : ArithmeticFunction ℝ := sharpShiftedReciprocalWeightAF
  let v : ArithmeticFunction ℝ := omegaWeightAF k
  have hvOne : v 1 = 1 := by
    simpa [v] using omegaWeightAF_one k
  have hvNonneg : ∀ n, 0 ≤ v n := by
    intro n
    exact omegaWeightAF_nonneg k n
  have hvPowLe : ∀ {p : ℕ}, p.Prime → ∀ j : ℕ, v (p ^ j) ≤ 1 := by
    intro p hp j
    exact omegaWeightAF_le_one k (p ^ j)
  have hraw := TauInvCorrection448.correctionHybrid_isTauInverseRelativeType
    u v sharpShiftedReciprocalWeightAF_one hvOne
      sharpShiftedReciprocalWeightAF_nonneg hvNonneg
      sharpShiftedReciprocalWeightAF_relativeType hvPowLe
  have hrel : TauInvCorrection448.IsTauInverseRelativeType
      (TauInvCorrection448.maxPrimePowerWeight
        (TauInvCorrection448.correctionWeight u v) u) (3 / 35) 12 := by
    convert hraw using 1 <;> norm_num
  refine
    { A_pos := hrel.A_pos
      A_le_one := hrel.A_le_one
      one_le_B := hrel.one_le_B
      prime_pow_lower := ?_
      prime_pow_upper := ?_ }
  · intro p nu hp hnu
    have h := hrel.prime_pow_lower hp hnu
    rw [TauInvCorrection448.maxPrimePowerWeight_prime_pow _ _ hp hnu,
      TauInvCorrection448.correctionWeight_prime_pow u v hp hnu] at h
    simpa [secondCorrectionWeightAF, u, v,
      hybridCorrectionWeight_prime_pow _ _ hp hnu] using h
  · intro p nu hp hnu
    have h := hrel.prime_pow_upper hp hnu
    rw [TauInvCorrection448.maxPrimePowerWeight_prime_pow _ _ hp hnu,
      TauInvCorrection448.correctionWeight_prime_pow u v hp hnu] at h
    simpa [secondCorrectionWeightAF, u, v,
      hybridCorrectionWeight_prime_pow _ _ hp hnu] using h

lemma secondCorrectionWeightAF_nonneg (k n : ℕ) :
    0 ≤ secondCorrectionWeightAF k n := by
  exact hybridCorrectionWeight_nonneg
    sharpShiftedReciprocalWeightAF (omegaWeightAF k)
    sharpShiftedReciprocalWeightAF_one (omegaWeightAF_one k)
    sharpShiftedReciprocalWeightAF_nonneg (omegaWeightAF_nonneg k)
    sharpShiftedReciprocalWeightAF_logType
    (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) n

lemma secondCorrectionWeightAF_pos (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    0 < secondCorrectionWeightAF k n := by
  classical
  rw [secondCorrectionWeightAF_apply, hybridCorrectionWeight, if_neg hn]
  apply Finset.prod_pos
  intro p hpSupport
  by_cases hi : n.factorization p = 0
  · simp [hi]
  · simp only [hi, if_false]
    have hpMem : p ∈ n.primeFactors := by
      simpa only [Nat.support_factorization] using hpSupport
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    exact lt_of_lt_of_le
      (sharpShiftedReciprocalWeightAF_pos
        (pow_ne_zero _ hpPrime.ne_zero))
      (le_max_right _ _)

/-- Literal logarithmic tau-inverse error for the second correction. -/
lemma secondCorrectionWeightAF_logType (k : ℕ) :
    TauInvCorrection448.IsTauInverseLogType
      (secondCorrectionWeightAF k) 33 := by
  change TauInvCorrection448.IsTauInverseLogType
    (hybridCorrectionWeight sharpShiftedReciprocalWeightAF
      (omegaWeightAF k)) 33
  have h := hybridCorrectionWeight_isTauInverseLogType
    sharpShiftedReciprocalWeightAF (omegaWeightAF k)
    sharpShiftedReciprocalWeightAF_one (omegaWeightAF_one k)
    sharpShiftedReciprocalWeightAF_nonneg (omegaWeightAF_nonneg k)
    sharpShiftedReciprocalWeightAF_logType
    (fun {p} hp j => omegaWeightAF_le_one k (p ^ j))
  convert h using 1 <;> norm_num

/-- Power-saving tau-inverse error used to establish local summability in
the next shifted application. -/
lemma secondCorrectionWeightAF_powType (k : ℕ) :
    Prop3WeightedT448.IsTauInverseType
      (secondCorrectionWeightAF k) 99 (1 / 2) := by
  have h := (secondCorrectionWeightAF_logType k).isTauInverseType
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro p nu hp hnu
  have hlocal := h.2.2 hp hnu
  norm_num at hlocal ⊢
  exact hlocal

/-- The relative bounds give the exact normalized prime-power hypothesis
for the third shifted application, uniformly with `lambda1 = 140` and
`lambda2 = 1`. -/
lemma secondCorrectionWeightAF_weighted_normalized_le
    (k : ℕ) {p i j : ℕ} (hp : p.Prime) :
    secondCorrectionWeightAF k (p ^ (i + (j + 1))) *
          omegaWeightAF k (p ^ (j + 1)) /
        secondCorrectionWeightAF k (p ^ i) ≤ 140 := by
  have h := TauInvCorrection448.relative_normalized_prime_power_ratio
    (secondCorrectionWeightAF k) (omegaWeightAF k)
    (secondCorrectionWeightAF_one k) (secondCorrectionWeightAF_nonneg k)
    (omegaWeightAF_nonneg k) (secondCorrectionWeightAF_relativeType k)
    hp (fun j => omegaWeightAF_le_one k (p ^ j)) i j
  norm_num at h ⊢
  exact h

/-- The unconditional dyadic shifted estimate with the second correction
as input. -/
theorem secondCorrectionWeightedTSum_dyadic_le
    {q : ℕ} (hq : q ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    weightedTSum (secondCorrectionWeightAF k) q k 2
        (2 ^ (k + 2) + 1) ≤
      weightedShiftedDyadicConstant 33 140 1 *
        ((2 ^ k : ℕ) : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 4) *
          hybridCorrectionWeight (secondCorrectionWeightAF k)
            (omegaWeightAF k) q := by
  apply weightedTSum_dyadic_le (secondCorrectionWeightAF k)
    (secondCorrectionWeightAF_multiplicative k)
    (secondCorrectionWeightAF_one k)
    (secondCorrectionWeightAF_nonneg k)
    (fun n hn => secondCorrectionWeightAF_pos k hn)
    (Cpow := 99) (delta := 1 / 2) (by norm_num) (by norm_num)
    (secondCorrectionWeightAF_powType k)
    (secondCorrectionWeightAF_logType k) hq
    140 1 (by norm_num) (by norm_num) (by norm_num) k hk
  intro p hp j
  simpa using secondCorrectionWeightAF_weighted_normalized_le
    k (p := p) (i := q.factorization p) (j := j) hp

/-- The correction emitted by the third shifted application has an ordinary
dyadic mean of tau-inverse order, uniformly in the scale. -/
lemma thirdCorrection_meanType (k : ℕ) :
    TauInvTypeMean448.IsTauInverseLogType
      (hybridCorrectionWeight (secondCorrectionWeightAF k)
        (omegaWeightAF k)) 1731 := by
  let u : ArithmeticFunction ℝ := secondCorrectionWeightAF k
  let w : ℕ → ℝ := hybridCorrectionWeight u (omegaWeightAF k)
  have hlocal : TauInvCorrection448.IsTauInverseLogType w 577 := by
    have h := hybridCorrectionWeight_isTauInverseLogType
      u (omegaWeightAF k) (secondCorrectionWeightAF_one k)
      (omegaWeightAF_one k) (secondCorrectionWeightAF_nonneg k)
      (omegaWeightAF_nonneg k) (secondCorrectionWeightAF_logType k)
      (fun {p} hp j => omegaWeightAF_le_one k (p ^ j))
    change TauInvCorrection448.IsTauInverseLogType
      (hybridCorrectionWeight u (omegaWeightAF k)) 577
    convert h using 1 <;> norm_num
  refine
    { C_nonneg := by norm_num
      map_zero := hybridCorrectionWeight_zero _ _
      map_one := hybridCorrectionWeight_one _ _
      map_mul_of_coprime := fun hmn =>
        hybridCorrectionWeight_mul_of_coprime _ _ hmn
      nonneg := fun n => hybridCorrectionWeight_nonneg
        u (omegaWeightAF k) (secondCorrectionWeightAF_one k)
        (omegaWeightAF_one k) (secondCorrectionWeightAF_nonneg k)
        (omegaWeightAF_nonneg k) (secondCorrectionWeightAF_logType k)
        (fun {p} hp j => omegaWeightAF_le_one k (p ^ j)) n
      prime_pow_close := ?_ }
  intro p nu hp hnu
  have h := hlocal.2 hp hnu
  have hscale := TauInvCorrection448.one_add_log_le_three_log hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  calc
    |w (p ^ nu) - 1 / ((nu + 1 : ℕ) : ℝ)| ≤
        577 * (1 + Real.log (p : ℝ)) / (p : ℝ) := h
    _ ≤ 577 * (3 * Real.log (p : ℝ)) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ hpR.le
      exact mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ = 1731 * Real.log (p : ℝ) / (p : ℝ) := by ring

/-- Explicit uniform constant in the close-pair estimate for the second
correction weight. -/
noncomputable def secondFormalClosePairConstant : ℝ :=
  weightedShiftedDyadicConstant 33 140 1 *
    (4 * TauInvTypeMean448.meanConstant 1731 / Real.sqrt (Real.log 2))

lemma secondFormalClosePairConstant_nonneg :
    0 ≤ secondFormalClosePairConstant := by
  unfold secondFormalClosePairConstant
  exact mul_nonneg
    (weightedShiftedDyadicConstant_nonneg
      (by norm_num) (by norm_num) (by norm_num))
    (div_nonneg
      (mul_nonneg (by norm_num)
        (TauInvTypeMean448.meanConstant_nonneg (by norm_num)))
      (Real.sqrt_nonneg _))

/-- Fully unconditional close-pair bound with the genuine second
correction weight `w₂` as input. -/
theorem formalDyadicClosePairMean_secondCorrection_le
    (k : ℕ) (hk : 1 ≤ k) :
    formalDyadicClosePairMean
        (hybridCorrectionWeight sharpShiftedReciprocalWeightAF
          (omegaWeightAF k)) k ≤
      secondFormalClosePairConstant * (2 : ℝ) ^ (2 * k) *
        (k : ℝ) ^ (-(5 : ℝ) / 4) := by
  let u : ArithmeticFunction ℝ := secondCorrectionWeightAF k
  let w₄ : ℕ → ℝ := hybridCorrectionWeight u (omegaWeightAF k)
  change formalDyadicClosePairMean u k ≤ _
  apply formalDyadicClosePairMean_le_of_HR
    u w₄ (weightedShiftedDyadicConstant 33 140 1)
      (4 * TauInvTypeMean448.meanConstant 1731 / Real.sqrt (Real.log 2))
      k hk
  · exact weightedShiftedDyadicConstant_nonneg
      (by norm_num) (by norm_num) (by norm_num)
  · intro d' hd'
    have hd'Pos : 0 < d' :=
      lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd').1
    have hd'0 : d' ≠ 0 := hd'Pos.ne'
    let D : Finset ℕ :=
      (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun d ↦ d' ≠ d ∧ d < 2 * d' ∧ d' < 2 * d)
    have hsub : D ⊆ Finset.Ico 1 (2 ^ (k + 2) + 1) := by
      intro d hd
      have hdBin : d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) :=
        (Finset.mem_filter.mp hd).1
      have hdBounds := Finset.mem_Ico.mp hdBin
      apply Finset.mem_Ico.mpr
      constructor
      · have hpowPos : 0 < 2 ^ k := by positivity
        omega
      · have hpowLe : 2 ^ (k + 1) ≤ 2 ^ (k + 2) := by
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have hrestricted :
        (∑ d ∈ D, halfTruncatedOmegaWeight d (2 ^ k) * u (d * d')) ≤
          weightedTSum u d' k 2 (2 ^ (k + 2) + 1) := by
      calc
        (∑ d ∈ D,
            halfTruncatedOmegaWeight d (2 ^ k) * u (d * d')) =
            ∑ d ∈ D, weightedTKernel u d' k 2 d := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdBin : d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) :=
            (Finset.mem_filter.mp hd).1
          have hdPos : 0 < d := by
            have hpowPos : 0 < 2 ^ k := by positivity
            have hdLower := (Finset.mem_Ico.mp hdBin).1
            omega
          rw [halfTruncatedOmegaWeight_two_pow, weightedTKernel,
            roughIndicator_two_of_ne_zero hdPos.ne']
          ring
        _ ≤ ∑ d ∈ Finset.Ico 1 (2 ^ (k + 2) + 1),
              weightedTKernel u d' k 2 d := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d hd hnot
          exact weightedTKernel_nonneg u
            (secondCorrectionWeightAF_nonneg k) d' k 2 d
        _ = weightedTSum u d' k 2 (2 ^ (k + 2) + 1) := by
          rfl
    change (∑ d ∈ D,
        halfTruncatedOmegaWeight d (2 ^ k) * u (d * d')) ≤ _
    exact hrestricted.trans
      (secondCorrectionWeightedTSum_dyadic_le hd'0 k hk)
  · have hmean := TauInvTypeMean448.mean_dyadic_le
      (thirdCorrection_meanType k) k hk
    simpa [w₄, u] using hmean

end Prop3W2Close448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Lemma4MathLean.lean` -/

namespace Erdos448Lemma4Scratch

/-!
This scratch file isolates the finite/divisor-mass part of Erdős--Tenenbaum
Lemma 4 after specializing `σ = θ = 2` and `ε = 1/5`.

The only unproved analytic input is stated as an ordinary theorem hypothesis:
an eventual first-moment estimate for the fraction of rejected divisors.  The
rest of the argument, including the exact `1/20 -> 1/4` Markov calculation,
is proved below.
-/

end Erdos448Lemma4Scratch

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Lemma4FirstMoment448.lean` -/

namespace Lemma4FirstMoment448

attribute [local instance] Classical.propDecidable

/-!
The exponential-moment arithmetic functions used in the proof of the
specialized divisor-normal-order estimate.  This file deliberately keeps the
cutoff real: it therefore applies directly to `etGridCutoff` without a
rounding lemma.
-/

noncomputable def omegaBelow (d : ℕ) (u : ℝ) : ℕ :=
  (d.primeFactorsList.filter fun p : ℕ ↦ (p : ℝ) < u).length

lemma omegaBelow_one (u : ℝ) : omegaBelow 1 u = 0 := by
  simp [omegaBelow]

lemma omegaBelow_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (u : ℝ) :
    omegaBelow (a * b) u = omegaBelow a u + omegaBelow b u := by
  unfold omegaBelow
  have hp := (Nat.perm_primeFactorsList_mul ha hb).filter
    (fun p : ℕ ↦ (p : ℝ) < u)
  simpa using hp.length_eq

lemma omegaBelow_prime_pow {p j : ℕ} (hp : p.Prime) (u : ℝ) :
    omegaBelow (p ^ j) u = if (p : ℝ) < u then j else 0 := by
  rw [omegaBelow, hp.primeFactorsList_pow]
  by_cases hpu : (p : ℝ) < u <;> simp [hpu]

/-- The completely multiplicative Rankin weight `y ^ Ω(d,u)`, with the
standard zero value required by `ArithmeticFunction`. -/
noncomputable def omegaRankinWeight (y u : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else y ^ omegaBelow d u

@[simp] lemma omegaRankinWeight_zero (y u : ℝ) :
    omegaRankinWeight y u 0 = 0 := by simp [omegaRankinWeight]

@[simp] lemma omegaRankinWeight_one (y u : ℝ) :
    omegaRankinWeight y u 1 = 1 := by simp [omegaRankinWeight, omegaBelow_one]

lemma omegaRankinWeight_nonneg {y : ℝ} (hy : 0 ≤ y) (u : ℝ) (d : ℕ) :
    0 ≤ omegaRankinWeight y u d := by
  simp only [omegaRankinWeight]
  split_ifs
  · exact le_rfl
  · positivity

lemma omegaRankinWeight_mul {a b : ℕ} (hab : a.Coprime b) (y u : ℝ) :
    omegaRankinWeight y u (a * b) =
      omegaRankinWeight y u a * omegaRankinWeight y u b := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 1 := by simpa using hab
    subst b
    simp
  by_cases hb : b = 0
  · subst b
    have ha1 : a = 1 := by simpa [Nat.coprime_comm] using hab
    subst a
    simp
  simp only [omegaRankinWeight, if_neg ha, if_neg hb, if_neg (Nat.mul_ne_zero ha hb)]
  rw [omegaBelow_mul ha hb, pow_add]

noncomputable def omegaRankinAF (y u : ℝ) : ArithmeticFunction ℝ :=
  ⟨omegaRankinWeight y u, omegaRankinWeight_zero y u⟩

lemma omegaRankinAF_multiplicative (y u : ℝ) :
    ArithmeticFunction.IsMultiplicative (omegaRankinAF y u) := by
  refine ⟨omegaRankinWeight_one y u, ?_⟩
  intro a b hab
  exact omegaRankinWeight_mul hab y u

/-- The numerator `sum_{d|n} y ^ Ω(d,u)` as a Dirichlet convolution. -/
noncomputable def divisorMomentNumeratorAF (y u : ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * omegaRankinAF y u

lemma divisorMomentNumeratorAF_apply (y u : ℝ) (n : ℕ) :
    divisorMomentNumeratorAF y u n =
      ∑ d ∈ n.divisors, omegaRankinWeight y u d := by
  rw [divisorMomentNumeratorAF, ArithmeticFunction.coe_zeta_mul_apply]
  rfl

lemma divisorMomentNumeratorAF_multiplicative (y u : ℝ) :
    ArithmeticFunction.IsMultiplicative (divisorMomentNumeratorAF y u) :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    (omegaRankinAF_multiplicative y u)

/-- Normalized exponential moment of `Ω(d,u)` over divisors `d | n`. -/
noncomputable def divisorMoment (y u : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    divisorMomentNumeratorAF y u n / (n.divisors.card : ℝ)

@[simp] lemma divisorMoment_zero (y u : ℝ) : divisorMoment y u 0 = 0 := by
  simp [divisorMoment]

@[simp] lemma divisorMoment_one (y u : ℝ) : divisorMoment y u 1 = 1 := by
  simp [divisorMoment, divisorMomentNumeratorAF_apply]

lemma divisorMoment_nonneg {y : ℝ} (hy : 0 ≤ y) (u : ℝ) (n : ℕ) :
    0 ≤ divisorMoment y u n := by
  simp only [divisorMoment]
  split_ifs
  · exact le_rfl
  · exact div_nonneg
      (by
        rw [divisorMomentNumeratorAF_apply]
        exact Finset.sum_nonneg fun d hd ↦ omegaRankinWeight_nonneg hy u d)
      (Nat.cast_nonneg _)

lemma divisorMoment_eq_divisor_average {y u : ℝ} {n : ℕ} (hn : n ≠ 0) :
    divisorMoment y u n =
      (∑ d ∈ n.divisors, y ^ omegaBelow d u) / (n.divisors.card : ℝ) := by
  simp only [divisorMoment, if_neg hn, divisorMomentNumeratorAF_apply]
  apply congrArg (fun z : ℝ ↦ z / (n.divisors.card : ℝ))
  apply Finset.sum_congr rfl
  intro d hd
  rw [omegaRankinWeight, if_neg (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]

lemma divisorMoment_mul {a b : ℕ} (hab : a.Coprime b) (y u : ℝ) :
    divisorMoment y u (a * b) = divisorMoment y u a * divisorMoment y u b := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 1 := by simpa using hab
    subst b
    simp
  by_cases hb : b = 0
  · subst b
    have ha1 : a = 1 := by simpa [Nat.coprime_comm] using hab
    subst a
    simp
  have hnum := (divisorMomentNumeratorAF_multiplicative y u).map_mul_of_coprime hab
  have hcard := hab.card_divisors_mul
  simp only [divisorMoment, if_neg ha, if_neg hb, if_neg (Nat.mul_ne_zero ha hb)]
  rw [hnum, hcard]
  push_cast
  have hca : (a.divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr
      ⟨1, Nat.one_mem_divisors.mpr ha⟩)
  have hcb : (b.divisors.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr
      ⟨1, Nat.one_mem_divisors.mpr hb⟩)
  field_simp [hca, hcb]

lemma divisorMoment_prime_pow (y u : ℝ) {p j : ℕ} (hp : p.Prime) :
    divisorMoment y u (p ^ j) =
      (∑ i ∈ Finset.range (j + 1),
        y ^ (if (p : ℝ) < u then i else 0)) / (j + 1 : ℝ) := by
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [divisorMoment_eq_divisor_average hpj, Nat.divisors_prime_pow hp]
  simp only [Finset.card_map, Finset.card_range]
  rw [Finset.sum_map]
  by_cases hpu : (p : ℝ) < u <;>
    simp [omegaBelow_prime_pow hp u, hpu, Nat.cast_add]

/-! ## Pointwise Rankin bounds -/

noncomputable def rankinScale (c y : ℝ) : ℝ :=
  Real.exp (-c * Real.log y)

lemma rankinScale_pos (c y : ℝ) : 0 < rankinScale c y :=
  Real.exp_pos _

lemma one_le_rankinScale_mul_pow_of_one_lt
    {c y : ℝ} {m : ℕ} (hy : 1 < y) (hcm : c ≤ (m : ℝ)) :
    1 ≤ rankinScale c y * y ^ m := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  rw [rankinScale, ← Real.exp_log hy0, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  have hlog : 0 < Real.log y := Real.log_pos hy
  nlinarith

/-- Proportion of divisors satisfying a predicate.  As elsewhere in the
development, its value at `0` is set to zero. -/
noncomputable def divisorPredicateFraction (R : ℕ → Prop) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (((n.divisors.filter R).card : ℕ) : ℝ) / n.divisors.card

lemma divisorPredicateFraction_nonneg (R : ℕ → Prop) (n : ℕ) :
    0 ≤ divisorPredicateFraction R n := by
  simp only [divisorPredicateFraction]
  split_ifs
  · exact le_rfl
  · positivity

/-- Generic finite Rankin argument over the divisor set. -/
lemma divisorPredicateFraction_le_rankin
    (R : ℕ → Prop) {y c u : ℝ} (hy : 0 ≤ y)
    (hR : ∀ d, R d →
      1 ≤ rankinScale c y * y ^ omegaBelow d u)
    (n : ℕ) :
    divisorPredicateFraction R n ≤
      rankinScale c y * divisorMoment y u n := by
  by_cases hn : n = 0
  · subst n
    simp [divisorPredicateFraction]
  have htau : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨1, Nat.one_mem_divisors.mpr hn⟩
  have hsum : (((n.divisors.filter R).card : ℕ) : ℝ) ≤
      ∑ d ∈ n.divisors,
        rankinScale c y * y ^ omegaBelow d u := by
    calc
      (((n.divisors.filter R).card : ℕ) : ℝ) =
          ∑ d ∈ n.divisors.filter R, (1 : ℝ) := by simp
      _ ≤ ∑ d ∈ n.divisors.filter R,
          rankinScale c y * y ^ omegaBelow d u := by
        exact Finset.sum_le_sum fun d hd ↦ hR d (Finset.mem_filter.mp hd).2
      _ ≤ ∑ d ∈ n.divisors,
          rankinScale c y * y ^ omegaBelow d u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset R n.divisors) ?_
        intro d hd hnot
        exact mul_nonneg (rankinScale_pos c y).le (by positivity)
  rw [divisorPredicateFraction, if_neg hn,
    divisorMoment_eq_divisor_average hn]
  calc
    (((n.divisors.filter R).card : ℕ) : ℝ) / n.divisors.card ≤
        (∑ d ∈ n.divisors,
          rankinScale c y * y ^ omegaBelow d u) / n.divisors.card :=
      div_le_div_of_nonneg_right hsum htau.le
    _ = rankinScale c y *
        ((∑ d ∈ n.divisors, y ^ omegaBelow d u) /
          n.divisors.card) := by
      rw [← Finset.mul_sum]
      ring

/-! ## The finite grid union bound -/

end Lemma4FirstMoment448

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/NormalizedDivisorMoment448.lean` -/

section
open Filter Finset

namespace NormalizedDivisorMoment448

attribute [local instance] Classical.propDecidable

open Lemma4FirstMoment448

/-- The fixed-cutoff normalized divisor moment used in the upper-tail
argument.  The value at zero is zero, as for the underlying arithmetic
function. -/
noncomputable def fixedMoment (Y n : ℕ) : ℝ :=
  divisorMoment (6 / 5) (Y : ℝ) n

@[simp] lemma fixedMoment_zero (Y : ℕ) : fixedMoment Y 0 = 0 := by
  simp [fixedMoment]

@[simp] lemma fixedMoment_one (Y : ℕ) : fixedMoment Y 1 = 1 := by
  simp [fixedMoment]

lemma fixedMoment_nonneg (Y n : ℕ) : 0 ≤ fixedMoment Y n := by
  exact divisorMoment_nonneg (by norm_num) (Y : ℝ) n

lemma fixedMoment_mul {a b : ℕ} (hab : a.Coprime b) (Y : ℕ) :
    fixedMoment Y (a * b) = fixedMoment Y a * fixedMoment Y b := by
  exact divisorMoment_mul hab (6 / 5) (Y : ℝ)

lemma fixedMoment_prime_pow (Y : ℕ) {p j : ℕ} (hp : p.Prime) :
    fixedMoment Y (p ^ j) =
      (∑ i ∈ Finset.range (j + 1),
        (6 / 5 : ℝ) ^ (if p < Y then i else 0)) / (j + 1 : ℝ) := by
  unfold fixedMoment
  rw [divisorMoment_prime_pow (6 / 5) (Y : ℝ) hp]
  have hcast : ((p : ℝ) < (Y : ℝ)) = (p < Y) :=
    propext (by norm_cast)
  simp only [hcast]

lemma fixedMoment_prime_pow_eq_one_of_not_lt (Y : ℕ) {p j : ℕ}
    (hp : p.Prime) (hpY : ¬p < Y) :
    fixedMoment Y (p ^ j) = 1 := by
  rw [fixedMoment_prime_pow Y hp]
  simp [hpY, show (j + 1 : ℝ) ≠ 0 by positivity]

lemma fixedMoment_prime (Y : ℕ) {p : ℕ} (hp : p.Prime) (hpY : p < Y) :
    fixedMoment Y p = (11 / 10 : ℝ) := by
  simpa [fixedMoment_prime_pow Y hp, hpY] using
    (show fixedMoment Y (p ^ 1) = (11 / 10 : ℝ) by
      rw [fixedMoment_prime_pow Y hp]
      simp [hpY]
      norm_num)

lemma fixedMoment_prime_pow_le_pow (Y : ℕ) {p j : ℕ} (hp : p.Prime) :
    fixedMoment Y (p ^ j) ≤ (6 / 5 : ℝ) ^ j := by
  rw [fixedMoment_prime_pow Y hp]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (6 / 5 : ℝ) ^ (if p < Y then i else 0) ≤ (6 / 5 : ℝ) ^ j := by
    intro i hi
    by_cases hpY : p < Y
    · simp only [if_pos hpY]
      exact pow_le_pow_right₀ (by norm_num)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · simp only [if_neg hpY, pow_zero]
      exact one_le_pow₀ (by norm_num)
  have hsum := Finset.sum_le_sum hterm
  calc
    (∑ i ∈ Finset.range (j + 1),
        (6 / 5 : ℝ) ^ (if p < Y then i else 0)) / (j + 1 : ℝ)
        ≤ (∑ _i ∈ Finset.range (j + 1), (6 / 5 : ℝ) ^ j) /
            (j + 1 : ℝ) := div_le_div_of_nonneg_right hsum (by positivity)
    _ = (6 / 5 : ℝ) ^ j := by
      simp [show (j + 1 : ℝ) ≠ 0 by positivity]

lemma fixedMoment_prime_pow_succ_le (Y : ℕ) {p : ℕ} (hp : p.Prime)
    (j : ℕ) :
    fixedMoment Y (p ^ (j + 1)) ≤
      (6 / 5 : ℝ) * (6 / 5 : ℝ) ^ j := by
  simpa [pow_succ'] using fixedMoment_prime_pow_le_pow Y hp (j := j + 1)

/-- Absolute summability of every local Euler factor. -/
lemma fixedMoment_local_summable (Y : ℕ) {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ =>
      ‖fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)‖) := by
  exact (HalberstamScratch.prime_power_local_mass
    (fixedMoment Y) p (6 / 5) (6 / 5) hp
    (fixedMoment_nonneg Y) (fixedMoment_one Y)
    (by norm_num) (by norm_num) (by norm_num)
    (fixedMoment_prime_pow_succ_le Y hp)).1

lemma fixedMoment_local_summable_plain (Y : ℕ) {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ =>
      fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)) := by
  exact (fixedMoment_local_summable Y hp).of_norm

/-- The exact local Euler factor away from the cutoff. -/
lemma fixedMoment_local_eq_ge_cutoff (Y : ℕ) {p : ℕ} (hp : p.Prime)
    (hpY : ¬p < Y) :
    (∑' j : ℕ, fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)) =
      (1 - 1 / (p : ℝ))⁻¹ := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ (1 / (p : ℝ)) := by positivity
  have hr1 : (1 / (p : ℝ)) < 1 := by
    exact (div_lt_one hpR).mpr (by exact_mod_cast hp.one_lt)
  calc
    (∑' j : ℕ, fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)) =
        ∑' j : ℕ, (1 / (p : ℝ)) ^ j := by
      apply tsum_congr
      intro j
      rw [fixedMoment_prime_pow_eq_one_of_not_lt Y hp hpY, Nat.cast_pow]
      simp only [one_div, inv_pow]
    _ = (1 - 1 / (p : ℝ))⁻¹ :=
      (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq

/-- A tail estimate retaining the exact first prime coefficient. -/
lemma fixedMoment_local_tail_two_le (Y : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ,
      fixedMoment Y (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)) ≤
      ((6 / 5 : ℝ) / p) ^ 2 /
        (1 - (6 / 5 : ℝ) / p) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let r : ℝ := (6 / 5 : ℝ) / p
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    apply (div_lt_one hpR).mpr
    exact (show (6 / 5 : ℝ) < 2 by norm_num).trans_le hpTwo
  have hmajor : Summable (fun j : ℕ => r ^ (j + 2)) := by
    exact ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2)).congr
      (fun j => by rw [pow_add]; ring)
  have hpoint : ∀ j : ℕ,
      fixedMoment Y (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ) ≤
        r ^ (j + 2) := by
    intro j
    calc
      fixedMoment Y (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)
          ≤ (6 / 5 : ℝ) ^ (j + 2) / ((p ^ (j + 2) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right
          (fixedMoment_prime_pow_le_pow Y hp) (by positivity)
      _ = r ^ (j + 2) := by
        dsimp [r]
        rw [Nat.cast_pow, ← div_pow]
  have htail : Summable (fun j : ℕ =>
      fixedMoment Y (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)) :=
    ((summable_nat_add_iff 2).mpr (fixedMoment_local_summable_plain Y hp))
  calc
    (∑' j : ℕ,
      fixedMoment Y (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)) ≤
        ∑' j : ℕ, r ^ (j + 2) := htail.tsum_le_tsum hpoint hmajor
    _ = r ^ 2 / (1 - r) := by
      rw [show (fun j : ℕ => r ^ (j + 2)) = fun j => r ^ 2 * r ^ j by
        funext j; rw [pow_add]; ring]
      rw [tsum_mul_left]
      rw [(hasSum_geometric_of_lt_one hr0 hr1).tsum_eq]
      ring
    _ = ((6 / 5 : ℝ) / p) ^ 2 /
        (1 - (6 / 5 : ℝ) / p) := rfl

lemma geometric_tail_bound {p : ℕ} (hp : p.Prime) :
    ((6 / 5 : ℝ) / p) ^ 2 / (1 - (6 / 5 : ℝ) / p) ≤
      (18 / 5 : ℝ) / (p : ℝ) ^ 2 := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : 0 < 1 - (6 / 5 : ℝ) / p := by
    rw [sub_pos, div_lt_one hpR]
    exact (show (6 / 5 : ℝ) < 2 by norm_num).trans_le hpTwo
  rw [div_le_iff₀ hden]
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
  field_simp [hpne]
  nlinarith

lemma one_add_inv_le_geometric {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hden : 0 < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, div_lt_one hpR]
    exact hpOne
  rw [inv_eq_one_div, le_div_iff₀ hden]
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
  field_simp [hpne]
  nlinarith

noncomputable def localCorrection (Y p : ℕ) : ℝ :=
  if p < Y then
    1 + (1 / 10 : ℝ) / p + (18 / 5 : ℝ) / (p : ℝ) ^ 2
  else 1

lemma localCorrection_nonneg (Y p : ℕ) : 0 ≤ localCorrection Y p := by
  unfold localCorrection
  split_ifs <;> positivity

lemma localCorrection_eq_one_of_not_lt {Y p : ℕ} (hpY : ¬p < Y) :
    localCorrection Y p = 1 := by simp [localCorrection, hpY]

lemma fixedMoment_local_split (Y : ℕ) {p : ℕ} (hp : p.Prime)
    (hpY : p < Y) :
    (∑' j : ℕ, fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)) =
      1 + (11 / 10 : ℝ) / p +
        ∑' j : ℕ,
          fixedMoment Y (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ) := by
  let f : ℕ → ℝ := fun j =>
    fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)
  have hf : Summable f := fixedMoment_local_summable_plain Y hp
  rw [← hf.sum_add_tsum_nat_add 2]
  change (∑ i ∈ Finset.range 2, f i) + ∑' i : ℕ, f (i + 2) = _
  have hprime : fixedMoment Y p = (11 / 10 : ℝ) :=
    fixedMoment_prime Y hp hpY
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  norm_num [f, hprime, fixedMoment_one, Nat.add_comm]

/-- Sharp local-factor majorant.  Its first correction coefficient is exactly
`1/10`; all prime-power terms of degree at least two are absorbed into an
absolutely summable reciprocal-square correction. -/
lemma fixedMoment_localFactor_le (Y : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
      (1 - 1 / (p : ℝ))⁻¹ * localCorrection Y p := by
  by_cases hpY : p < Y
  · rw [fixedMoment_local_split Y hp hpY]
    have htail := fixedMoment_local_tail_two_le Y hp
    have htail' :
        (∑' j : ℕ,
          fixedMoment Y (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)) ≤
          (18 / 5 : ℝ) / (p : ℝ) ^ 2 :=
      htail.trans (geometric_tail_bound hp)
    have hbase := one_add_inv_le_geometric hp
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hbaseOne : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ :=
      le_trans (by
        have hinv : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith) hbase
    have hu : 0 ≤ (1 / 10 : ℝ) / p + (18 / 5 : ℝ) / (p : ℝ) ^ 2 := by
      positivity
    rw [localCorrection, if_pos hpY]
    calc
      1 + (11 / 10 : ℝ) / p +
          ∑' j : ℕ,
            fixedMoment Y (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)
          ≤ 1 + (11 / 10 : ℝ) / p +
              (18 / 5 : ℝ) / (p : ℝ) ^ 2 := by linarith
      _ = (1 + 1 / (p : ℝ)) +
          ((1 / 10 : ℝ) / p + (18 / 5 : ℝ) / (p : ℝ) ^ 2) := by ring
      _ ≤ (1 - 1 / (p : ℝ))⁻¹ +
          ((1 / 10 : ℝ) / p + (18 / 5 : ℝ) / (p : ℝ) ^ 2) :=
        add_le_add hbase le_rfl
      _ ≤ (1 - 1 / (p : ℝ))⁻¹ *
          (1 + (1 / 10 : ℝ) / p + (18 / 5 : ℝ) / (p : ℝ) ^ 2) := by
        nlinarith
  · rw [fixedMoment_local_eq_ge_cutoff Y hp hpY,
      localCorrection_eq_one_of_not_lt hpY, mul_one]

noncomputable def correctionExponent (Y p : ℕ) : ℝ :=
  if p < Y then
    (1 / 10 : ℝ) / p + (18 / 5 : ℝ) / (p : ℝ) ^ 2
  else 0

lemma localCorrection_eq_one_add (Y p : ℕ) :
    localCorrection Y p = 1 + correctionExponent Y p := by
  unfold localCorrection correctionExponent
  split_ifs <;> ring

lemma correctionExponent_nonneg (Y p : ℕ) :
    0 ≤ correctionExponent Y p := by
  unfold correctionExponent
  split_ifs <;> positivity

lemma prime_inv_sq_le_correction {p : ℕ} (hp : p.Prime) :
    1 / (p : ℝ) ^ 2 ≤
      (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsmall : 0 < (p : ℝ) * ((p : ℝ) - 1) :=
    mul_pos hpR (sub_pos.mpr hpOne)
  simpa only [one_div] using
    (one_div_le_one_div_of_le hsmall (by nlinarith) :
      1 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)))

lemma correctionExponent_sum_le (N Y : ℕ) :
    (∑ p ∈ (N + 1).primesBelow, correctionExponent Y p) ≤
      (1 / 10 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
        18 / 5 := by
  let S := ((N + 1).primesBelow).filter fun p => p < Y
  let P := (Finset.Icc 1 Y).filter Nat.Prime
  have hsubset : S ⊆ P := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primesBelow hp'.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hp'.2.le⟩, hprime⟩
  have hinv :
      (∑ p ∈ S, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun p hp hnot => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hinvSq :
      (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 1 := by
    calc
      (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤
          ∑ p ∈ S, (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
        apply Finset.sum_le_sum
        intro p hp
        exact prime_inv_sq_le_correction
          (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)
      _ ≤ ∑ p ∈ P, (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
        intro p hp hnot
        have hprime := (Finset.mem_filter.mp hp).2
        have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
        have hpOne : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
        positivity
      _ ≤ 1 := by
        simpa [P] using Erdos448.prime_correction_sum_le_one Y
  have hrewrite :
      (∑ p ∈ (N + 1).primesBelow, correctionExponent Y p) =
        (1 / 10 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) +
          (18 / 5 : ℝ) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
    calc
      (∑ p ∈ (N + 1).primesBelow, correctionExponent Y p) =
          ∑ p ∈ S, correctionExponent Y p := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hnot
        have hpY : ¬p < Y := by
          intro hpY
          exact hnot (Finset.mem_filter.mpr ⟨hp, hpY⟩)
        simp [correctionExponent, hpY]
      _ = ∑ p ∈ S,
          ((1 / 10 : ℝ) * (p : ℝ)⁻¹ +
            (18 / 5 : ℝ) * (1 / (p : ℝ) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpY : p < Y := (Finset.mem_filter.mp hp).2
        rw [correctionExponent, if_pos hpY]
        ring
      _ = (1 / 10 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) +
          (18 / 5 : ℝ) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hrewrite]
  calc
    (1 / 10 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) +
        (18 / 5 : ℝ) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2)
        ≤ (1 / 10 : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) +
          (18 / 5 : ℝ) * 1 := by gcongr
    _ = (1 / 10 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
        18 / 5 := by simp [P]

lemma correctionProduct_le_exp (N Y : ℕ) :
    (∏ p ∈ (N + 1).primesBelow, localCorrection Y p) ≤
      Real.exp ((1 / 10 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
        18 / 5) := by
  rw [show (∏ p ∈ (N + 1).primesBelow, localCorrection Y p) =
      ∏ p ∈ (N + 1).primesBelow, (1 + correctionExponent Y p) by
    apply Finset.prod_congr rfl
    intro p hp
    exact localCorrection_eq_one_add Y p]
  calc
    (∏ p ∈ (N + 1).primesBelow, (1 + correctionExponent Y p)) ≤
        Real.exp (∑ p ∈ (N + 1).primesBelow,
          correctionExponent Y p) :=
      Erdos448.finite_product_one_add_le_exp_sum _ _
        (fun p hp => correctionExponent_nonneg Y p)
    _ ≤ Real.exp ((1 / 10 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
        18 / 5) := Real.exp_le_exp.mpr (correctionExponent_sum_le N Y)

noncomputable def reciprocalPrimeSum (Y : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹

lemma exists_prime_reciprocal_threshold :
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      reciprocalPrimeSum Y ≤
        Real.log (Real.log (Y : ℝ)) + meissel_mertens + 1 := by
  rcases (eventually_atTop.1
      Erdos448.eventually_prime_reciprocal_sum_le_loglog_add_one) with
    ⟨Y₀, hY₀⟩
  exact ⟨Y₀, fun Y hY => by simpa [reciprocalPrimeSum] using hY₀ Y hY⟩

lemma reciprocalPrimeSum_mono {Y Z : ℕ} (hYZ : Y ≤ Z) :
    reciprocalPrimeSum Y ≤ reciprocalPrimeSum Z := by
  unfold reciprocalPrimeSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hp'.1).1,
          (Finset.mem_Icc.mp hp'.1).2.trans hYZ⟩,
        hp'.2⟩
  · intro p hp hnot
    exact inv_nonneg.mpr (Nat.cast_nonneg p)

lemma primesBelow_succ_eq_primeIcc (N : ℕ) :
    (N + 1).primesBelow = (Finset.Icc 1 N).filter Nat.Prime := by
  ext p
  rw [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hpN⟩, hp⟩
  · rintro ⟨⟨hp1, hpN⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hpN, hp⟩

lemma inv_prime_pred_identity {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) - 1) = (p : ℝ)⁻¹ +
      (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpOne : (p : ℝ) - 1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  field_simp [hpR, hpOne]
  ring

lemma baseline_local_eq_one_add {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpOne : (p : ℝ) - 1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  field_simp [hpR, hpOne]
  ring

lemma sum_prime_inv_pred_le (N : ℕ) :
    (∑ p ∈ (N + 1).primesBelow, 1 / ((p : ℝ) - 1)) ≤
      reciprocalPrimeSum N + 1 := by
  rw [primesBelow_succ_eq_primeIcc]
  calc
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        1 / ((p : ℝ) - 1)) =
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          ((p : ℝ)⁻¹ + (((p : ℝ) * ((p : ℝ) - 1))⁻¹)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact inv_prime_pred_identity (Finset.mem_filter.mp hp).2
    _ = reciprocalPrimeSum N +
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
      rw [Finset.sum_add_distrib]
      rfl
    _ ≤ reciprocalPrimeSum N + 1 := by
      exact add_le_add le_rfl (Erdos448.prime_correction_sum_le_one N)

lemma baseEulerProduct_le_exp (N : ℕ) :
    (∏ p ∈ (N + 1).primesBelow,
      (1 - 1 / (p : ℝ))⁻¹) ≤
        Real.exp (reciprocalPrimeSum N + 1) := by
  rw [show (∏ p ∈ (N + 1).primesBelow,
      (1 - 1 / (p : ℝ))⁻¹) =
      ∏ p ∈ (N + 1).primesBelow, (1 + 1 / ((p : ℝ) - 1)) by
    apply Finset.prod_congr rfl
    intro p hp
    exact baseline_local_eq_one_add (Nat.prime_of_mem_primesBelow hp)]
  calc
    (∏ p ∈ (N + 1).primesBelow, (1 + 1 / ((p : ℝ) - 1))) ≤
        Real.exp (∑ p ∈ (N + 1).primesBelow,
          1 / ((p : ℝ) - 1)) := by
      apply Erdos448.finite_product_one_add_le_exp_sum
      intro p hp
      have hpPrime := Nat.prime_of_mem_primesBelow hp
      exact div_nonneg zero_le_one
        (sub_nonneg.mpr (by exact_mod_cast hpPrime.one_le))
    _ ≤ Real.exp (reciprocalPrimeSum N + 1) :=
      Real.exp_le_exp.mpr (sum_prime_inv_pred_le N)

lemma exists_baseEulerProduct_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      (∏ p ∈ (N + 1).primesBelow,
        (1 - 1 / (p : ℝ))⁻¹) ≤ C * Real.log (N : ℝ) := by
  rcases exists_prime_reciprocal_threshold with ⟨N₀, hN₀⟩
  let Clarge : ℝ := Real.exp (meissel_mertens + 2)
  let Csmall : ℝ := Real.exp (reciprocalPrimeSum N₀ + 1) / Real.log 3
  refine ⟨Clarge + Csmall, add_nonneg (by positivity) (by
    dsimp [Csmall]
    exact div_nonneg (Real.exp_pos _).le (Real.log_pos (by norm_num)).le), ?_⟩
  intro N hN
  have hraw := baseEulerProduct_le_exp N
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  by_cases hlarge : N₀ ≤ N
  · have hrec := hN₀ N hlarge
    have hexp : Real.exp (reciprocalPrimeSum N + 1) ≤
        Clarge * Real.log (N : ℝ) := by
      calc
        Real.exp (reciprocalPrimeSum N + 1) ≤
            Real.exp (Real.log (Real.log (N : ℝ)) + meissel_mertens + 2) := by
          apply Real.exp_le_exp.mpr
          linarith
        _ = Clarge * Real.log (N : ℝ) := by
          dsimp [Clarge]
          rw [show Real.log (Real.log (N : ℝ)) + meissel_mertens + 2 =
              (meissel_mertens + 2) + Real.log (Real.log (N : ℝ)) by ring,
            Real.exp_add, Real.exp_log hlogN]
    exact hraw.trans (hexp.trans (by
      apply mul_le_mul_of_nonneg_right
      · exact le_add_of_nonneg_right (by
          dsimp [Csmall]
          exact div_nonneg (Real.exp_pos _).le
            (Real.log_pos (by norm_num)).le)
      · exact hlogN.le))
  · have hNle : N ≤ N₀ := Nat.le_of_not_ge hlarge
    have hrec := reciprocalPrimeSum_mono hNle
    have hlog3 : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hexp : Real.exp (reciprocalPrimeSum N + 1) ≤
        Csmall * Real.log (N : ℝ) := by
      calc
        Real.exp (reciprocalPrimeSum N + 1) ≤
            Real.exp (reciprocalPrimeSum N₀ + 1) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = Csmall * Real.log 3 := by
          dsimp [Csmall]
          rw [div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
        _ ≤ Csmall * Real.log (N : ℝ) := by
          apply mul_le_mul_of_nonneg_left hlog3
          dsimp [Csmall]
          exact div_nonneg (Real.exp_pos _).le
            (Real.log_pos (by norm_num)).le
    exact hraw.trans (hexp.trans (by
      apply mul_le_mul_of_nonneg_right
      · exact le_add_of_nonneg_left (by positivity : 0 ≤ Clarge)
      · exact hlogN.le))

noncomputable def baseEulerConstant : ℝ :=
  Classical.choose exists_baseEulerProduct_bound

lemma baseEulerConstant_nonneg : 0 ≤ baseEulerConstant :=
  (Classical.choose_spec exists_baseEulerProduct_bound).1

lemma baseEulerProduct_le (N : ℕ) (hN : 3 ≤ N) :
    (∏ p ∈ (N + 1).primesBelow,
      (1 - 1 / (p : ℝ))⁻¹) ≤
        baseEulerConstant * Real.log (N : ℝ) :=
  (Classical.choose_spec exists_baseEulerProduct_bound).2 N hN

lemma fixedMoment_eulerProduct_le (N Y : ℕ) (hN : 3 ≤ N) :
    (∏ p ∈ (N + 1).primesBelow,
      ∑' j : ℕ, fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
      baseEulerConstant * Real.log (N : ℝ) *
        Real.exp ((1 / 10 : ℝ) *
            (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
          18 / 5) := by
  let S := (N + 1).primesBelow
  have hfactor :
      (∏ p ∈ S,
        ∑' j : ℕ, fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
        ∏ p ∈ S, ((1 - 1 / (p : ℝ))⁻¹ * localCorrection Y p) := by
    apply Finset.prod_le_prod
    · intro p hp
      exact tsum_nonneg fun j =>
        div_nonneg (fixedMoment_nonneg Y _) (by positivity)
    · intro p hp
      exact fixedMoment_localFactor_le Y
        (Nat.prime_of_mem_primesBelow hp)
  have hbaseNonneg :
      0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    have hpPrime := Nat.prime_of_mem_primesBelow hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    have hpOne : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
    exact (inv_pos.mpr (sub_pos.mpr ((div_lt_one hpR).mpr hpOne))).le
  have hcorrectionNonneg :
      0 ≤ ∏ p ∈ S, localCorrection Y p :=
    Finset.prod_nonneg fun p hp => localCorrection_nonneg Y p
  calc
    (∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, fixedMoment Y (p ^ j) / ((p ^ j : ℕ) : ℝ))
        ≤ ∏ p ∈ S,
          ((1 - 1 / (p : ℝ))⁻¹ * localCorrection Y p) := hfactor
    _ = (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) *
          ∏ p ∈ S, localCorrection Y p := by
      rw [Finset.prod_mul_distrib]
    _ ≤ (baseEulerConstant * Real.log (N : ℝ)) *
        Real.exp ((1 / 10 : ℝ) *
            (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
          18 / 5) := by
      apply mul_le_mul
      · simpa [S] using baseEulerProduct_le N hN
      · simpa [S] using correctionProduct_le_exp N Y
      · exact hcorrectionNonneg
      · exact mul_nonneg baseEulerConstant_nonneg
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))

noncomputable def hrMomentConstant : ℝ :=
  baseEulerConstant *
    (HalberstamScratch.explicitMassConstant (6 / 5) (6 / 5) + 1)

lemma hrMomentConstant_nonneg : 0 ≤ hrMomentConstant := by
  unfold hrMomentConstant
  have hmass := HalberstamScratch.explicitMassConstant_nonneg
    (show (0 : ℝ) ≤ 6 / 5 by norm_num)
    (show (0 : ℝ) ≤ 6 / 5 by norm_num)
  exact mul_nonneg baseEulerConstant_nonneg (by linarith)

/-- The unconditional HR estimate before inserting the prime-reciprocal
asymptotic. -/
theorem fixedMoment_partialSum_le_exp (N Y : ℕ) (hN : 3 ≤ N) :
    HalberstamScratch.partialSum (fixedMoment Y) N ≤
      hrMomentConstant * (N : ℝ) *
        Real.exp ((1 / 10 : ℝ) *
            (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
          18 / 5) := by
  have hHR := HalberstamComplete448.halberstam_richert_explicit
    (fixedMoment Y) (fixedMoment_zero Y) (fixedMoment_one Y)
    (fun {_m _n} hmn => fixedMoment_mul hmn Y)
    (fixedMoment_nonneg Y)
    (6 / 5) (6 / 5)
    (by norm_num) (by norm_num) (by norm_num)
    (fun p hp j => fixedMoment_prime_pow_succ_le Y hp j)
    N (by omega)
  have hEuler := fixedMoment_eulerProduct_le N Y hN
  have hlogPos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoeff :
      0 ≤ (HalberstamScratch.explicitMassConstant (6 / 5) (6 / 5) + 1) *
        (N : ℝ) / Real.log (N : ℝ) := by
    have hmass := HalberstamScratch.explicitMassConstant_nonneg
      (show (0 : ℝ) ≤ 6 / 5 by norm_num)
      (show (0 : ℝ) ≤ 6 / 5 by norm_num)
    positivity
  calc
    HalberstamScratch.partialSum (fixedMoment Y) N ≤
        (HalberstamScratch.explicitMassConstant (6 / 5) (6 / 5) + 1) *
          (N : ℝ) / Real.log (N : ℝ) *
          ∏ p ∈ (N + 1).primesBelow,
            ∑' j : ℕ, fixedMoment Y (p ^ j) /
              ((p ^ j : ℕ) : ℝ) := hHR
    _ ≤ (HalberstamScratch.explicitMassConstant (6 / 5) (6 / 5) + 1) *
          (N : ℝ) / Real.log (N : ℝ) *
        (baseEulerConstant * Real.log (N : ℝ) *
          Real.exp ((1 / 10 : ℝ) *
              (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
            18 / 5)) :=
      mul_le_mul_of_nonneg_left hEuler hcoeff
    _ = hrMomentConstant * (N : ℝ) *
        Real.exp ((1 / 10 : ℝ) *
            (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) +
          18 / 5) := by
      unfold hrMomentConstant
      field_simp [ne_of_gt hlogPos]

noncomputable def primeAsymptoticConstant : ℝ :=
  Real.exp ((1 / 10 : ℝ) * (meissel_mertens + 1) + 18 / 5)

lemma primeAsymptoticConstant_pos : 0 < primeAsymptoticConstant := by
  exact Real.exp_pos _

lemma exp_reciprocalPrimeSum_le_log_rpow
    {Y : ℕ} (hY : 2 ≤ Y)
    (hrec : reciprocalPrimeSum Y ≤
      Real.log (Real.log (Y : ℝ)) + meissel_mertens + 1) :
    Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
      primeAsymptoticConstant *
        (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
  have hlogY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast hY)
  have hexp :
      Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
        Real.exp ((1 / 10 : ℝ) *
          (Real.log (Real.log (Y : ℝ)) + meissel_mertens + 1) + 18 / 5) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
        Real.exp ((1 / 10 : ℝ) *
          (Real.log (Real.log (Y : ℝ)) + meissel_mertens + 1) + 18 / 5) :=
      hexp
    _ = primeAsymptoticConstant *
        Real.exp ((1 / 10 : ℝ) * Real.log (Real.log (Y : ℝ))) := by
      unfold primeAsymptoticConstant
      rw [← Real.exp_add]
      congr 1
      ring
    _ = primeAsymptoticConstant *
        (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
      change primeAsymptoticConstant *
        Real.exp ((1 / 10 : ℝ) * Real.log (Real.log (Y : ℝ))) =
        primeAsymptoticConstant * (Real.log (Y : ℝ)) ^ (1 / 10 : ℝ)
      rw [Real.rpow_def_of_pos hlogY]
      congr 2
      ring

noncomputable def smallPrimeConstant (Y₀ : ℕ) : ℝ :=
  Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y₀ + 18 / 5) /
    (Real.log 2).rpow (1 / 10 : ℝ)

lemma smallPrimeConstant_nonneg (Y₀ : ℕ) : 0 ≤ smallPrimeConstant Y₀ := by
  unfold smallPrimeConstant
  apply div_nonneg (Real.exp_pos _).le
  change 0 ≤ (Real.log 2) ^ (1 / 10 : ℝ)
  exact (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _).le

lemma log_two_rpow_pos : 0 < (Real.log 2).rpow (1 / 10 : ℝ) := by
  change 0 < (Real.log 2) ^ (1 / 10 : ℝ)
  exact Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _

lemma log_two_rpow_le {Y : ℕ} (hY : 2 ≤ Y) :
    (Real.log 2).rpow (1 / 10 : ℝ) ≤
      (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
  have hlog2 : 0 ≤ Real.log (2 : ℝ) :=
    (Real.log_pos (by norm_num)).le
  have hlogle : Real.log (2 : ℝ) ≤ Real.log (Y : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hY
  change (Real.log 2) ^ (1 / 10 : ℝ) ≤
    (Real.log (Y : ℝ)) ^ (1 / 10 : ℝ)
  exact Real.rpow_le_rpow hlog2 hlogle (by norm_num)

lemma exp_reciprocalPrimeSum_le_small
    {Y Y₀ : ℕ} (hY : 2 ≤ Y) (hYY₀ : Y ≤ Y₀) :
    Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
      smallPrimeConstant Y₀ *
        (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
  have hsum := reciprocalPrimeSum_mono hYY₀
  have hexp :
      Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
        Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y₀ + 18 / 5) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hpow := log_two_rpow_le hY
  have hconst :
      Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y₀ + 18 / 5) =
        smallPrimeConstant Y₀ *
          (Real.log 2).rpow (1 / 10 : ℝ) := by
    unfold smallPrimeConstant
    rw [div_mul_cancel₀ _ (ne_of_gt log_two_rpow_pos)]
  calc
    Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
        Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y₀ + 18 / 5) := hexp
    _ = smallPrimeConstant Y₀ *
        (Real.log 2).rpow (1 / 10 : ℝ) := hconst
    _ ≤ smallPrimeConstant Y₀ *
        (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (smallPrimeConstant_nonneg Y₀)

noncomputable def uniformMomentConstant (Y₀ : ℕ) : ℝ :=
  hrMomentConstant * (primeAsymptoticConstant + smallPrimeConstant Y₀) +
    2 / (Real.log 2).rpow (1 / 10 : ℝ)

lemma uniformMomentConstant_nonneg (Y₀ : ℕ) :
    0 ≤ uniformMomentConstant Y₀ := by
  unfold uniformMomentConstant
  apply add_nonneg
  · exact mul_nonneg hrMomentConstant_nonneg
      (add_nonneg primeAsymptoticConstant_pos.le
        (smallPrimeConstant_nonneg Y₀))
  · exact div_nonneg (by norm_num) log_two_rpow_pos.le

theorem fixedMoment_partialSum_uniform_from_threshold
    {Y₀ : ℕ}
    (hthreshold : ∀ Y : ℕ, Y₀ ≤ Y →
      reciprocalPrimeSum Y ≤
        Real.log (Real.log (Y : ℝ)) + meissel_mertens + 1) :
    ∀ N Y : ℕ, 2 ≤ N → 2 ≤ Y →
      HalberstamScratch.partialSum (fixedMoment Y) N ≤
        uniformMomentConstant Y₀ * (N : ℝ) *
          (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
  intro N Y hNtwo hY
  by_cases hN : N = 2
  · subst N
    have htwo : fixedMoment Y 2 ≤ (6 / 5 : ℝ) := by
      rw [show 2 = 2 ^ 1 by norm_num]
      simpa using fixedMoment_prime_pow_le_pow Y Nat.prime_two (j := 1)
    have hsum : HalberstamScratch.partialSum (fixedMoment Y) 2 ≤ 11 / 5 := by
      rw [HalberstamScratch.partialSum, Finset.sum_Icc_succ_top (by omega)]
      have hset : Finset.Icc 1 1 = {1} := by ext n; simp
      rw [hset, Finset.sum_singleton, fixedMoment_one]
      linarith
    have hC :
        2 / (Real.log 2).rpow (1 / 10 : ℝ) ≤
          uniformMomentConstant Y₀ := by
      unfold uniformMomentConstant
      exact le_add_of_nonneg_left
        (mul_nonneg hrMomentConstant_nonneg
          (add_nonneg primeAsymptoticConstant_pos.le
            (smallPrimeConstant_nonneg Y₀)))
    have hpow := log_two_rpow_le hY
    have hfour : (4 : ℝ) ≤ uniformMomentConstant Y₀ * 2 *
        (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
      calc
        (4 : ℝ) = (2 / (Real.log 2).rpow (1 / 10 : ℝ)) * 2 *
            (Real.log 2).rpow (1 / 10 : ℝ) := by
          rw [show (2 / (Real.log 2).rpow (1 / 10 : ℝ)) * 2 *
              (Real.log 2).rpow (1 / 10 : ℝ) =
              4 * ((1 / (Real.log 2).rpow (1 / 10 : ℝ)) *
                (Real.log 2).rpow (1 / 10 : ℝ)) by ring,
            div_mul_cancel₀ _ (ne_of_gt log_two_rpow_pos)]
          ring
        _ ≤ uniformMomentConstant Y₀ * 2 *
            (Real.log 2).rpow (1 / 10 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hC
            (show 0 ≤ (2 : ℝ) * (Real.log 2).rpow (1 / 10 : ℝ) by
              exact mul_nonneg (by norm_num) log_two_rpow_pos.le)
          nlinarith
        _ ≤ uniformMomentConstant Y₀ * 2 *
            (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (uniformMomentConstant_nonneg Y₀) (by norm_num))
    exact hsum.trans (by linarith)
  · have hN3 : 3 ≤ N := by omega
    have hraw := fixedMoment_partialSum_le_exp N Y hN3
    have hexp :
        Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
          (primeAsymptoticConstant + smallPrimeConstant Y₀) *
            (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
      by_cases hlarge : Y₀ ≤ Y
      · have h := exp_reciprocalPrimeSum_le_log_rpow hY
          (hthreshold Y hlarge)
        calc
          Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
              primeAsymptoticConstant *
                (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := h
          _ ≤ (primeAsymptoticConstant + smallPrimeConstant Y₀) *
                (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
            apply mul_le_mul_of_nonneg_right
            · exact le_add_of_nonneg_right (smallPrimeConstant_nonneg Y₀)
            · change 0 ≤ Real.log (Y : ℝ) ^ (1 / 10 : ℝ)
              exact (Real.rpow_pos_of_pos
                (Real.log_pos (by exact_mod_cast hY)) _).le
      · have hsmallY : Y ≤ Y₀ := by omega
        have h := exp_reciprocalPrimeSum_le_small hY hsmallY
        calc
          Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) ≤
              smallPrimeConstant Y₀ *
                (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := h
          _ ≤ (primeAsymptoticConstant + smallPrimeConstant Y₀) *
                (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
            apply mul_le_mul_of_nonneg_right
            · exact le_add_of_nonneg_left primeAsymptoticConstant_pos.le
            · change 0 ≤ Real.log (Y : ℝ) ^ (1 / 10 : ℝ)
              exact (Real.rpow_pos_of_pos
                (Real.log_pos (by exact_mod_cast hY)) _).le
    rw [show
      (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (p : ℝ)⁻¹) =
        reciprocalPrimeSum Y by rfl] at hraw
    have hmain :
        HalberstamScratch.partialSum (fixedMoment Y) N ≤
          (hrMomentConstant *
            (primeAsymptoticConstant + smallPrimeConstant Y₀)) * (N : ℝ) *
              (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
      calc
        HalberstamScratch.partialSum (fixedMoment Y) N ≤
            hrMomentConstant * (N : ℝ) *
              Real.exp ((1 / 10 : ℝ) * reciprocalPrimeSum Y + 18 / 5) := hraw
        _ ≤ hrMomentConstant * (N : ℝ) *
            ((primeAsymptoticConstant + smallPrimeConstant Y₀) *
              (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hexp
            (mul_nonneg hrMomentConstant_nonneg (Nat.cast_nonneg N))
        _ = (hrMomentConstant *
            (primeAsymptoticConstant + smallPrimeConstant Y₀)) * (N : ℝ) *
              (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by ring
    exact hmain.trans (by
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_right
        · unfold uniformMomentConstant
          exact le_add_of_nonneg_right
            (div_nonneg (by norm_num) log_two_rpow_pos.le)
        · exact Nat.cast_nonneg N
      · change 0 ≤ Real.log (Y : ℝ) ^ (1 / 10 : ℝ)
        exact (Real.rpow_pos_of_pos
          (Real.log_pos (by exact_mod_cast hY)) _).le)

/-- Uniform fixed-cutoff normalized divisor moment bound. -/
theorem exists_fixedMoment_partialSum_uniform :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N Y : ℕ, 2 ≤ N → 2 ≤ Y →
        HalberstamScratch.partialSum (fixedMoment Y) N ≤
          C * (N : ℝ) *
            (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
  rcases exists_prime_reciprocal_threshold with ⟨Y₀, hY₀⟩
  exact ⟨uniformMomentConstant Y₀, uniformMomentConstant_nonneg Y₀,
    fixedMoment_partialSum_uniform_from_threshold hY₀⟩

end NormalizedDivisorMoment448

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/NaturalGridConcentration448.lean` -/

section
open Filter Finset
open scoped BigOperators Topology

namespace NaturalGridConcentration448

attribute [local instance] Classical.propDecidable

open Lemma4FirstMoment448

/-!
This file develops the one-sided geometric-grid selector.  Unlike the
two-sided normal-order selector in the paper, it tests only the upper tail
needed to make the close-pair weight at least one.
-/

/-- The natural logarithmic cutoffs `K, 3K, 9K, ...`. -/
def naturalGridScale (K j : ℕ) : ℕ := K * 3 ^ j

/-- Number of prime factors of `d` below the natural cutoff `2^q`. -/
noncomputable def omegaAtLogScale (d q : ℕ) : ℕ :=
  omegaBelow d ((2 ^ q : ℕ) : ℝ)

/-- A divisor passes every grid test whose index is smaller than the divisor.
This finite relevance condition is enough because a divisor of `n` is at
most `n`, so rejected divisors are covered by the first `n` grid tests. -/
def naturalGridGood (K d : ℕ) : Prop :=
  ∀ j < d, 2 ^ (5 * omegaAtLogScale d (naturalGridScale K j)) ≤
    (naturalGridScale K j) ^ 2

noncomputable def naturalGridSelectedDivisors (K n : ℕ) : Finset ℕ :=
  n.divisors.filter (naturalGridGood K)

theorem naturalGridSelectedDivisors_subset (K n : ℕ) :
    naturalGridSelectedDivisors K n ⊆ n.divisors :=
  Finset.filter_subset _ _

lemma self_le_three_pow (k : ℕ) : k ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        k + 1 ≤ 3 ^ k + 1 := Nat.add_le_add_right ih 1
        _ ≤ 3 ^ k * 3 := by
          have hpow : 1 ≤ 3 ^ k :=
            Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
          calc
            3 ^ k + 1 ≤ 3 ^ k + 3 ^ k := Nat.add_le_add_left hpow _
            _ ≤ 3 ^ k + 3 ^ k + 3 ^ k := Nat.le_add_right _ _
            _ = 3 ^ k * 3 := by ring
        _ = 3 ^ (k + 1) := by rw [pow_succ]

lemma self_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        k + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left
          (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))) _
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

lemma exists_le_naturalGridScale {K k : ℕ} (hK : 0 < K) :
    ∃ j, k ≤ naturalGridScale K j := by
  refine ⟨k, ?_⟩
  unfold naturalGridScale
  have hK1 : 1 ≤ K := hK
  exact (self_le_three_pow k).trans (by
    simpa only [one_mul] using Nat.mul_le_mul_right (3 ^ k) hK1)

lemma le_naturalGridScale_self {K k : ℕ} (hK : 0 < K) :
    k ≤ naturalGridScale K k := by
  unfold naturalGridScale
  exact (self_le_three_pow k).trans (by
    simpa only [one_mul] using
      Nat.mul_le_mul_right (3 ^ k) (show 1 ≤ K from hK))

/-- The first grid index whose scale is at least `k`; its value at `K=0`
is immaterial because every application assumes `K>0`. -/
noncomputable def gridCeilIndex (K k : ℕ) : ℕ :=
  if hK : K = 0 then 0 else
    Nat.find (exists_le_naturalGridScale (K := K) (k := k)
      (Nat.pos_of_ne_zero hK))

theorem le_gridScale_gridCeilIndex {K k : ℕ} (hK : 0 < K) :
    k ≤ naturalGridScale K (gridCeilIndex K k) := by
  rw [gridCeilIndex, dif_neg hK.ne']
  exact Nat.find_spec (exists_le_naturalGridScale (K := K) (k := k) hK)

theorem gridCeilIndex_le_self {K k : ℕ} (hK : 0 < K) :
    gridCeilIndex K k ≤ k := by
  rw [gridCeilIndex, dif_neg hK.ne']
  apply Nat.find_min'
  exact le_naturalGridScale_self hK

theorem gridScale_gridCeilIndex_le_three_mul
    {K k : ℕ} (hK : 0 < K) (hk : K ≤ k) :
    naturalGridScale K (gridCeilIndex K k) ≤ 3 * k := by
  by_cases hj : gridCeilIndex K k = 0
  · rw [hj]
    simp only [naturalGridScale, pow_zero, mul_one]
    omega
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hi]
    have hminimal : ¬ k ≤ naturalGridScale K i := by
      rw [gridCeilIndex, dif_neg hK.ne'] at hi
      exact Nat.find_min (exists_le_naturalGridScale (K := K) (k := k) hK)
        (by omega : i < Nat.find
          (exists_le_naturalGridScale (K := K) (k := k) hK))
    have hlt : naturalGridScale K i < k := Nat.lt_of_not_ge hminimal
    calc
      naturalGridScale K (i + 1) = 3 * naturalGridScale K i := by
        simp [naturalGridScale, pow_succ]
        ring
      _ ≤ 3 * k := Nat.mul_le_mul_left 3 hlt.le

lemma omegaBelow_mono_right {d : ℕ} {u v : ℝ} (huv : u ≤ v) :
    omegaBelow d u ≤ omegaBelow d v := by
  unfold omegaBelow
  generalize d.primeFactorsList = l
  induction l with
  | nil => simp
  | cons p l ih =>
      by_cases hpu : (p : ℝ) < u
      · have hpv : (p : ℝ) < v := hpu.trans_le huv
        simp [hpu, hpv, ih]
      · by_cases hpv : (p : ℝ) < v
        · simp [hpu, hpv]
          omega
        · simp [hpu, hpv, ih]

lemma omegaAtLogScale_mono {d q r : ℕ} (hqr : q ≤ r) :
    omegaAtLogScale d q ≤ omegaAtLogScale d r := by
  apply omegaBelow_mono_right
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < (2 : ℕ)) hqr

/-! The numerical weight supplied by the selector. -/

noncomputable def naturalGridWeightConstant (K : ℕ) : ℝ :=
  max ((2 : ℝ) ^ K) 3

lemma naturalGridWeightConstant_pos (K : ℕ) :
    0 < naturalGridWeightConstant K := by
  unfold naturalGridWeightConstant
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

noncomputable def naturalGridWeight (K d k : ℕ) : ℝ :=
  naturalGridWeightConstant K * (k : ℝ) ^ (2 / 5 : ℝ) *
    (1 / 2 : ℝ) ^ omegaAtLogScale d k

lemma fifth_power_bound_implies_weight
    {C k m : ℕ} (hk : 0 < k) (hC : C ≤ 3 * k)
    (hpow : 2 ^ (5 * m) ≤ C ^ 2) :
    (1 : ℝ) ≤ 3 * (k : ℝ) ^ (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ m := by
  have hpowR : (2 : ℝ) ^ (5 * m) ≤ (C : ℝ) ^ 2 := by exact_mod_cast hpow
  have hCR : (C : ℝ) ≤ 3 * k := by exact_mod_cast hC
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hCpos : 0 < C := by
    by_contra h
    have hC0 : C = 0 := Nat.eq_zero_of_not_pos h
    subst C
    norm_num at hpow
  have hlogC : Real.log (C : ℝ) ≤ Real.log (3 * (k : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hCpos) hCR
  have hlogs : 5 * (m : ℝ) * Real.log 2 ≤ 2 * Real.log (C : ℝ) := by
    have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpowR
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    convert h using 1 <;> ring
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have htarget :
      0 ≤ Real.log 3 + (2 / 5 : ℝ) * Real.log (k : ℝ) -
        (m : ℝ) * Real.log 2 := by
    have hlogmul : Real.log (3 * (k : ℝ)) = Real.log 3 + Real.log (k : ℝ) := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hkR)]
    rw [hlogmul] at hlogC
    nlinarith
  rw [Real.rpow_def_of_pos hkR]
  rw [show ((1 / 2 : ℝ) ^ m) =
      Real.exp (-(m : ℝ) * Real.log 2) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        congr 1
        rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
          (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
        ring]
  rw [show (3 : ℝ) = Real.exp (Real.log 3) by
    rw [Real.exp_log (by norm_num)]]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by convert htarget using 1 <;> ring)

lemma fifth_power_bound_implies_exact_weight
    {C m : ℕ} (hC : 0 < C) (hpow : 2 ^ (5 * m) ≤ C ^ 2) :
    (1 : ℝ) ≤ (C : ℝ) ^ (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ m := by
  have hpowR : (2 : ℝ) ^ (5 * m) ≤ (C : ℝ) ^ 2 := by exact_mod_cast hpow
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hlogs : 5 * (m : ℝ) * Real.log 2 ≤ 2 * Real.log (C : ℝ) := by
    have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpowR
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    convert h using 1 <;> ring
  have htarget :
      0 ≤ (2 / 5 : ℝ) * Real.log (C : ℝ) - (m : ℝ) * Real.log 2 := by
    linarith
  rw [Real.rpow_def_of_pos hCR]
  rw [show ((1 / 2 : ℝ) ^ m) =
      Real.exp (-(m : ℝ) * Real.log 2) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        congr 1
        rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
          (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
        ring]
  rw [← Real.exp_add, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by convert htarget using 1 <;> ring)

theorem one_le_naturalGridWeight_of_good
    {K d k : ℕ} (hK : 0 < K) (hk : 0 < k) (hkd : k < d)
    (hgood : naturalGridGood K d) :
    (1 : ℝ) ≤ naturalGridWeight K d k := by
  by_cases hlow : k < K
  · have htest := hgood 0 (by omega)
    have hkK : k ≤ K := hlow.le
    have hOmega : omegaAtLogScale d k ≤ omegaAtLogScale d K := by
      simpa [naturalGridScale] using omegaAtLogScale_mono hkK
    have hpowMono : 2 ^ (5 * omegaAtLogScale d k) ≤
        2 ^ (5 * omegaAtLogScale d K) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 5 hOmega)
    have htestK : 2 ^ (5 * omegaAtLogScale d K) ≤ K ^ 2 := by
      simpa [naturalGridScale] using htest
    have hbase : (1 : ℝ) ≤
        (K : ℝ) ^ (2 / 5 : ℝ) * (1 / 2 : ℝ) ^ omegaAtLogScale d k :=
      fifth_power_bound_implies_exact_weight hK (hpowMono.trans htestK)
    have hkpow : 1 ≤ (k : ℝ) ^ (2 / 5 : ℝ) := by
      apply Real.one_le_rpow
      · exact_mod_cast hk
      · norm_num
    have hKrpow : (K : ℝ) ^ (2 / 5 : ℝ) ≤ (K : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast hK) (by norm_num)
    have hKpow : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast self_le_two_pow K
    have hC : (K : ℝ) ^ (2 / 5 : ℝ) ≤
        naturalGridWeightConstant K :=
      hKrpow.trans (hKpow.trans (le_max_left _ _))
    have hhalfpos : 0 < (1 / 2 : ℝ) ^ omegaAtLogScale d k := by positivity
    have hcoef : (K : ℝ) ^ (2 / 5 : ℝ) ≤
        naturalGridWeightConstant K * (k : ℝ) ^ (2 / 5 : ℝ) := by
      calc
        (K : ℝ) ^ (2 / 5 : ℝ) ≤ naturalGridWeightConstant K := hC
        _ = naturalGridWeightConstant K * 1 := by ring
        _ ≤ naturalGridWeightConstant K * (k : ℝ) ^ (2 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hkpow (naturalGridWeightConstant_pos K).le
    unfold naturalGridWeight
    calc
      (1 : ℝ) ≤ (K : ℝ) ^ (2 / 5 : ℝ) *
          (1 / 2 : ℝ) ^ omegaAtLogScale d k := hbase
      _ ≤ (naturalGridWeightConstant K * (k : ℝ) ^ (2 / 5 : ℝ)) *
          (1 / 2 : ℝ) ^ omegaAtLogScale d k := by
        exact mul_le_mul_of_nonneg_right
          hcoef hhalfpos.le
  · have hkK : K ≤ k := Nat.le_of_not_gt hlow
    let j := gridCeilIndex K k
    have hjd : j < d := (gridCeilIndex_le_self hK).trans_lt hkd
    have htest := hgood j hjd
    have hkq : k ≤ naturalGridScale K j := le_gridScale_gridCeilIndex hK
    have hOmega : omegaAtLogScale d k ≤
        omegaAtLogScale d (naturalGridScale K j) := omegaAtLogScale_mono hkq
    have hpowMono : 2 ^ (5 * omegaAtLogScale d k) ≤
        2 ^ (5 * omegaAtLogScale d (naturalGridScale K j)) := by
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 5 hOmega)
    have hq : naturalGridScale K j ≤ 3 * k :=
      gridScale_gridCeilIndex_le_three_mul hK hkK
    have hbase := fifth_power_bound_implies_weight hk hq (hpowMono.trans htest)
    have hC : (3 : ℝ) ≤ naturalGridWeightConstant K := le_max_right _ _
    have hfactor : 0 ≤ (k : ℝ) ^ (2 / 5 : ℝ) *
        (1 / 2 : ℝ) ^ omegaAtLogScale d k := by positivity
    unfold naturalGridWeight
    calc
      (1 : ℝ) ≤ 3 * (k : ℝ) ^ (2 / 5 : ℝ) *
          (1 / 2 : ℝ) ^ omegaAtLogScale d k := hbase
      _ = 3 * ((k : ℝ) ^ (2 / 5 : ℝ) *
          (1 / 2 : ℝ) ^ omegaAtLogScale d k) := by ring
      _ ≤ naturalGridWeightConstant K * ((k : ℝ) ^ (2 / 5 : ℝ) *
          (1 / 2 : ℝ) ^ omegaAtLogScale d k) :=
        mul_le_mul_of_nonneg_right hC hfactor
      _ = naturalGridWeightConstant K * (k : ℝ) ^ (2 / 5 : ℝ) *
          (1 / 2 : ℝ) ^ omegaAtLogScale d k := by ring

/-! Rejection is bounded by the geometric union of one-grid upper tails. -/

def naturalGridBadAt (K j d : ℕ) : Prop :=
  (naturalGridScale K j) ^ 2 <
    2 ^ (5 * omegaAtLogScale d (naturalGridScale K j))

noncomputable def naturalGridBadFraction (K j n : ℕ) : ℝ :=
  divisorPredicateFraction (naturalGridBadAt K j) n

noncomputable def naturalGridRejectedFraction (K n : ℕ) : ℝ :=
  by
    classical
    exact if n = 0 then 0 else
      (((n.divisors.filter fun d ↦ ¬ naturalGridGood K d).card : ℕ) : ℝ) /
        n.divisors.card

lemma not_naturalGridGood_iff (K d : ℕ) :
    ¬ naturalGridGood K d ↔ ∃ j < d, naturalGridBadAt K j d := by
  constructor
  · intro h
    simp only [naturalGridGood, not_forall, not_le] at h
    rcases h with ⟨j, hj⟩
    rcases hj with ⟨hjd, hbad⟩
    exact ⟨j, hjd, hbad⟩
  · rintro ⟨j, hjd, hbad⟩ hgood
    exact (Nat.not_lt_of_ge (hgood j hjd)) hbad

theorem naturalGridRejectedFraction_le_sum (K n : ℕ) :
    naturalGridRejectedFraction K n ≤
      ∑ j ∈ Finset.range n, naturalGridBadFraction K j n := by
  by_cases hn : n = 0
  · subst n
    simp [naturalGridRejectedFraction, naturalGridBadFraction,
      divisorPredicateFraction]
  let badAt : ℕ → Finset ℕ := fun j =>
    n.divisors.filter (naturalGridBadAt K j)
  have hsubset :
      n.divisors.filter (fun d => ¬ naturalGridGood K d) ⊆
        (Finset.range n).biUnion badAt := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    rcases (not_naturalGridGood_iff K d).mp hdm.2 with ⟨j, hjd, hj⟩
    have hdn : d ≤ n := Nat.divisor_le hdm.1
    exact Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_range.mpr (hjd.trans_le hdn),
      Finset.mem_filter.mpr ⟨hdm.1, hj⟩⟩
  have hcard :
      (n.divisors.filter (fun d => ¬ naturalGridGood K d)).card ≤
        ∑ j ∈ Finset.range n, (badAt j).card :=
    (Finset.card_le_card hsubset).trans Finset.card_biUnion_le
  simp only [naturalGridRejectedFraction, naturalGridBadFraction,
    divisorPredicateFraction, if_neg hn]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  dsimp only [badAt] at hcard
  have hcard' :
      (n.divisors.filter (fun d => ¬ naturalGridGood K d)).card ≤
        ∑ j ∈ Finset.range n,
          (n.divisors.filter (naturalGridBadAt K j)).card := hcard
  have hcardReal :
      ((n.divisors.filter (fun d => ¬ naturalGridGood K d)).card : ℝ) ≤
        ((∑ j ∈ Finset.range n,
          (n.divisors.filter (naturalGridBadAt K j)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard'
  push_cast at hcardReal
  convert hcardReal using 1

/-! ## Chernoff bound for one grid point -/

noncomputable def naturalTailThreshold (q : ℕ) : ℝ :=
  (2 / 5 : ℝ) * Real.log (q : ℝ) / Real.log 2

noncomputable def naturalDecayExponent : ℝ :=
  (1 / 10 : ℝ) - (2 / 5 : ℝ) * Real.log (6 / 5) / Real.log 2

lemma naturalDecayExponent_neg : naturalDecayExponent < 0 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h65 : 0 < (6 / 5 : ℝ) := by norm_num
  have hlogpow : Real.log (2 : ℝ) < 4 * Real.log (6 / 5 : ℝ) := by
    calc
      Real.log (2 : ℝ) < Real.log ((6 / 5 : ℝ) ^ 4) := by
        apply Real.log_lt_log (by norm_num)
        norm_num
      _ = 4 * Real.log (6 / 5 : ℝ) := by
        rw [Real.log_pow]
        norm_num
  have hratio : (1 / 4 : ℝ) < Real.log (6 / 5) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2]
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hratio (by norm_num : (0 : ℝ) < 2 / 5)
  unfold naturalDecayExponent
  calc
    (1 / 10 : ℝ) - (2 / 5 : ℝ) * Real.log (6 / 5) / Real.log 2 =
        (1 / 10 : ℝ) - (2 / 5 : ℝ) *
          (Real.log (6 / 5) / Real.log 2) := by ring
    _ < (1 / 10 : ℝ) - (2 / 5 : ℝ) * (1 / 4 : ℝ) :=
      sub_lt_sub_left hmul _
    _ = 0 := by norm_num

lemma naturalGridBadAt_implies_threshold
    {K j d : ℕ} (hK : 0 < K) (hbad : naturalGridBadAt K j d) :
    naturalTailThreshold (naturalGridScale K j) ≤
      (omegaAtLogScale d (naturalGridScale K j) : ℝ) := by
  let q := naturalGridScale K j
  let m := omegaAtLogScale d q
  have hq : 0 < q := by
    dsimp [q, naturalGridScale]
    positivity
  have hpow : (q : ℝ) ^ 2 < (2 : ℝ) ^ (5 * m) := by
    exact_mod_cast hbad
  have hlog := Real.log_lt_log (pow_pos (by exact_mod_cast hq) 2) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  unfold naturalTailThreshold
  dsimp [q, m] at *
  apply (div_le_iff₀ hlog2).2
  nlinarith

lemma naturalGridBadFraction_le_moment
    {K : ℕ} (hK : 0 < K) (j n : ℕ) :
    naturalGridBadFraction K j n ≤
      rankinScale (naturalTailThreshold (naturalGridScale K j)) (6 / 5) *
        NormalizedDivisorMoment448.fixedMoment
          (2 ^ naturalGridScale K j) n := by
  unfold naturalGridBadFraction
  have h := divisorPredicateFraction_le_rankin
    (naturalGridBadAt K j) (y := (6 / 5 : ℝ))
      (c := naturalTailThreshold (naturalGridScale K j))
      (u := (((2 ^ naturalGridScale K j : ℕ) : ℝ)))
      (by norm_num) (fun d hd =>
        one_le_rankinScale_mul_pow_of_one_lt (by norm_num)
          (naturalGridBadAt_implies_threshold hK hd)) n
  simpa [NormalizedDivisorMoment448.fixedMoment, omegaAtLogScale] using h

lemma naturalGridBadFraction_nonneg (K j n : ℕ) :
    0 ≤ naturalGridBadFraction K j n :=
  divisorPredicateFraction_nonneg _ _

lemma sum_naturalGridBadFraction_le_moment
    {K : ℕ} (hK : 0 < K) (j x : ℕ) :
    (∑ n ∈ Finset.range x, naturalGridBadFraction K j n) ≤
      rankinScale (naturalTailThreshold (naturalGridScale K j)) (6 / 5) *
        ∑ n ∈ Finset.range x,
          NormalizedDivisorMoment448.fixedMoment
            (2 ^ naturalGridScale K j) n := by
  calc
    (∑ n ∈ Finset.range x, naturalGridBadFraction K j n) ≤
        ∑ n ∈ Finset.range x,
          rankinScale (naturalTailThreshold (naturalGridScale K j)) (6 / 5) *
            NormalizedDivisorMoment448.fixedMoment
              (2 ^ naturalGridScale K j) n :=
      Finset.sum_le_sum fun n hn => naturalGridBadFraction_le_moment hK j n
    _ = rankinScale (naturalTailThreshold (naturalGridScale K j)) (6 / 5) *
        ∑ n ∈ Finset.range x,
          NormalizedDivisorMoment448.fixedMoment
            (2 ^ naturalGridScale K j) n := by
      rw [Finset.mul_sum]

lemma rankin_mul_log_pow_eq_decay (q : ℕ) (hq : 0 < q) :
    rankinScale (naturalTailThreshold q) (6 / 5) *
        (Real.log ((2 ^ q : ℕ) : ℝ)).rpow (1 / 10 : ℝ) =
      (Real.log 2).rpow (1 / 10 : ℝ) *
        Real.exp (naturalDecayExponent * Real.log (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogPow : Real.log (((2 ^ q : ℕ) : ℝ)) =
      (q : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hlogPowPos : 0 < Real.log (((2 ^ q : ℕ) : ℝ)) := by
    rw [hlogPow]
    positivity
  rw [rankinScale]
  change Real.exp (-naturalTailThreshold q * Real.log (6 / 5)) *
      Real.log (((2 ^ q : ℕ) : ℝ)) ^ (1 / 10 : ℝ) =
    Real.log 2 ^ (1 / 10 : ℝ) *
      Real.exp (naturalDecayExponent * Real.log (q : ℝ))
  rw [Real.rpow_def_of_pos hlogPowPos,
    Real.rpow_def_of_pos hlog2]
  rw [hlogPow, Real.log_mul (ne_of_gt hqR) (ne_of_gt hlog2)]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold naturalTailThreshold naturalDecayExponent
  field_simp [ne_of_gt hlog2]
  ring

lemma exp_decay_log_gridScale {K j : ℕ} (hK : 0 < K) :
    Real.exp (naturalDecayExponent *
        Real.log (naturalGridScale K j : ℝ)) =
      Real.exp (naturalDecayExponent * Real.log (K : ℝ)) *
        (Real.exp (naturalDecayExponent * Real.log 3)) ^ j := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [naturalGridScale, Nat.cast_mul, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [Real.log_mul (ne_of_gt hKR) (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)),
    Real.log_pow]
  rw [mul_add, Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  ring

lemma decayRatio_nonneg : 0 ≤ Real.exp (naturalDecayExponent * Real.log 3) :=
  (Real.exp_pos _).le

lemma decayRatio_lt_one : Real.exp (naturalDecayExponent * Real.log 3) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos naturalDecayExponent_neg
    (Real.log_pos (by norm_num))

lemma finite_decay_grid_sum_le (K x : ℕ) (hK : 0 < K) :
    (∑ j ∈ Finset.range x,
      Real.exp (naturalDecayExponent *
        Real.log (naturalGridScale K j : ℝ))) ≤
      Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
        (1 - Real.exp (naturalDecayExponent * Real.log 3)) := by
  let r := Real.exp (naturalDecayExponent * Real.log 3)
  have hgeom := hasSum_geometric_of_lt_one decayRatio_nonneg decayRatio_lt_one
  have hfinite : (∑ j ∈ Finset.range x, r ^ j) ≤ (1 - r)⁻¹ := by
    rw [← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum (Finset.range x) (fun j hj => by positivity)
  calc
    (∑ j ∈ Finset.range x,
      Real.exp (naturalDecayExponent *
        Real.log (naturalGridScale K j : ℝ))) =
        Real.exp (naturalDecayExponent * Real.log (K : ℝ)) *
          ∑ j ∈ Finset.range x, r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact exp_decay_log_gridScale hK
    _ ≤ Real.exp (naturalDecayExponent * Real.log (K : ℝ)) *
        (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_left hfinite (Real.exp_pos _).le
    _ = Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
        (1 - Real.exp (naturalDecayExponent * Real.log 3)) := by
      simp only [r, div_eq_mul_inv]

lemma gridDecayCoefficient_tendsto_zero :
    Tendsto (fun K : ℕ =>
      Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
        (1 - Real.exp (naturalDecayExponent * Real.log 3)))
      atTop (𝓝 0) := by
  have hpow : Tendsto
      (fun K : ℕ => Real.exp (naturalDecayExponent * Real.log (K : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop
      (neg_pos.mpr naturalDecayExponent_neg)).comp tendsto_natCast_atTop_atTop
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with K hK
    change (K : ℝ) ^ (- -naturalDecayExponent) =
      Real.exp (naturalDecayExponent * Real.log (K : ℝ))
    rw [Real.rpow_def_of_pos (by exact_mod_cast hK : (0 : ℝ) < K)]
    congr 1
    ring
  have := hpow.mul_const
    ((1 - Real.exp (naturalDecayExponent * Real.log 3))⁻¹)
  simpa only [div_eq_mul_inv, zero_mul] using this

lemma fixedMoment_range_le_partialSum (Y x : ℕ) (hx : 0 < x) :
    (∑ n ∈ Finset.range x, NormalizedDivisorMoment448.fixedMoment Y n) ≤
      HalberstamScratch.partialSum
        (NormalizedDivisorMoment448.fixedMoment Y) x := by
  let S := (Finset.range x).erase 0
  have hzero : 0 ∈ Finset.range x := Finset.mem_range.mpr hx
  have hrange :
      (∑ n ∈ Finset.range x, NormalizedDivisorMoment448.fixedMoment Y n) =
        ∑ n ∈ S, NormalizedDivisorMoment448.fixedMoment Y n := by
    have hsplit := Finset.sum_erase_add (Finset.range x)
      (NormalizedDivisorMoment448.fixedMoment Y) hzero
    simp only [NormalizedDivisorMoment448.fixedMoment_zero, add_zero] at hsplit
    exact hsplit.symm
  rw [hrange, HalberstamScratch.partialSum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hn' := Finset.mem_erase.mp hn
    exact Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr hn'.1,
        (Nat.le_of_lt (Finset.mem_range.mp hn'.2))⟩
  · intro n hn hnot
    exact NormalizedDivisorMoment448.fixedMoment_nonneg Y n

theorem exists_fixedMoment_range_uniform :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x Y : ℕ, 2 ≤ x → 2 ≤ Y →
        (∑ n ∈ Finset.range x,
          NormalizedDivisorMoment448.fixedMoment Y n) ≤
          C * (x : ℝ) *
            (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ) := by
  rcases NormalizedDivisorMoment448.exists_fixedMoment_partialSum_uniform with
    ⟨C, hC, hmean⟩
  refine ⟨C, hC, fun x Y hx hY => ?_⟩
  exact (fixedMoment_range_le_partialSum Y x (by omega)).trans
    (hmean x Y hx hY)

lemma one_grid_sum_bound
    {C : ℝ} (hC : 0 ≤ C)
    (hmoment : ∀ x Y : ℕ, 2 ≤ x → 2 ≤ Y →
      (∑ n ∈ Finset.range x,
        NormalizedDivisorMoment448.fixedMoment Y n) ≤
        C * (x : ℝ) * (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ))
    {K : ℕ} (hK : 0 < K) (j x : ℕ) (hx : 2 ≤ x) :
    (∑ n ∈ Finset.range x, naturalGridBadFraction K j n) ≤
      (C * (Real.log 2).rpow (1 / 10 : ℝ)) * (x : ℝ) *
        Real.exp (naturalDecayExponent *
          Real.log (naturalGridScale K j : ℝ)) := by
  let q := naturalGridScale K j
  have hq : 0 < q := by
    dsimp [q, naturalGridScale]
    positivity
  have hY : 2 ≤ 2 ^ q := by
    exact (show 2 ^ 1 ≤ 2 ^ q from Nat.pow_le_pow_right (by omega) hq)
  have hpoint := sum_naturalGridBadFraction_le_moment hK j x
  have hmean := hmoment x (2 ^ q) hx hY
  have hscale : 0 ≤ rankinScale (naturalTailThreshold q) (6 / 5) :=
    (rankinScale_pos _ _).le
  calc
    (∑ n ∈ Finset.range x, naturalGridBadFraction K j n) ≤
        rankinScale (naturalTailThreshold q) (6 / 5) *
          ∑ n ∈ Finset.range x,
            NormalizedDivisorMoment448.fixedMoment (2 ^ q) n := by
      simpa [q] using hpoint
    _ ≤ rankinScale (naturalTailThreshold q) (6 / 5) *
        (C * (x : ℝ) *
          (Real.log ((2 ^ q : ℕ) : ℝ)).rpow (1 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left hmean hscale
    _ = (C * (Real.log 2).rpow (1 / 10 : ℝ)) * (x : ℝ) *
        Real.exp (naturalDecayExponent * Real.log (q : ℝ)) := by
      have hid := rankin_mul_log_pow_eq_decay q hq
      calc
        rankinScale (naturalTailThreshold q) (6 / 5) *
            (C * (x : ℝ) *
              (Real.log ((2 ^ q : ℕ) : ℝ)).rpow (1 / 10 : ℝ)) =
            (C * (x : ℝ)) *
              (rankinScale (naturalTailThreshold q) (6 / 5) *
                (Real.log ((2 ^ q : ℕ) : ℝ)).rpow (1 / 10 : ℝ)) := by ring
        _ = (C * (x : ℝ)) *
            ((Real.log 2).rpow (1 / 10 : ℝ) *
              Real.exp (naturalDecayExponent * Real.log (q : ℝ))) := by
          rw [hid]
        _ = (C * (Real.log 2).rpow (1 / 10 : ℝ)) * (x : ℝ) *
            Real.exp (naturalDecayExponent * Real.log (q : ℝ)) := by ring

lemma sum_rejectedFraction_le_grid_sum (K x : ℕ) :
    (∑ n ∈ Finset.range x, naturalGridRejectedFraction K n) ≤
      ∑ j ∈ Finset.range x,
        ∑ n ∈ Finset.range x, naturalGridBadFraction K j n := by
  calc
    (∑ n ∈ Finset.range x, naturalGridRejectedFraction K n) ≤
        ∑ n ∈ Finset.range x,
          ∑ j ∈ Finset.range n, naturalGridBadFraction K j n :=
      Finset.sum_le_sum fun n hn => naturalGridRejectedFraction_le_sum K n
    _ ≤ ∑ n ∈ Finset.range x,
          ∑ j ∈ Finset.range x, naturalGridBadFraction K j n := by
      apply Finset.sum_le_sum
      intro n hn
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_of_lt (Finset.mem_range.mp hn)))
        (fun j hj hnot => naturalGridBadFraction_nonneg K j n)
    _ = ∑ j ∈ Finset.range x,
        ∑ n ∈ Finset.range x, naturalGridBadFraction K j n := by
      rw [Finset.sum_comm]

lemma rejected_sum_bound
    {C : ℝ} (hC : 0 ≤ C)
    (hmoment : ∀ x Y : ℕ, 2 ≤ x → 2 ≤ Y →
      (∑ n ∈ Finset.range x,
        NormalizedDivisorMoment448.fixedMoment Y n) ≤
        C * (x : ℝ) * (Real.log (Y : ℝ)).rpow (1 / 10 : ℝ))
    {K : ℕ} (hK : 0 < K) {x : ℕ} (hx : 2 ≤ x) :
    (∑ n ∈ Finset.range x, naturalGridRejectedFraction K n) ≤
      (C * (Real.log 2).rpow (1 / 10 : ℝ)) * (x : ℝ) *
        (Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
          (1 - Real.exp (naturalDecayExponent * Real.log 3))) := by
  have hstart := sum_rejectedFraction_le_grid_sum K x
  have hper :
      (∑ j ∈ Finset.range x,
        ∑ n ∈ Finset.range x, naturalGridBadFraction K j n) ≤
      ∑ j ∈ Finset.range x,
        (C * (Real.log 2).rpow (1 / 10 : ℝ)) * (x : ℝ) *
          Real.exp (naturalDecayExponent *
            Real.log (naturalGridScale K j : ℝ)) := by
    exact Finset.sum_le_sum fun j hj => one_grid_sum_bound hC hmoment hK j x hx
  calc
    (∑ n ∈ Finset.range x, naturalGridRejectedFraction K n) ≤
        ∑ j ∈ Finset.range x,
          ∑ n ∈ Finset.range x, naturalGridBadFraction K j n := hstart
    _ ≤ ∑ j ∈ Finset.range x,
        (C * (Real.log 2).rpow (1 / 10 : ℝ)) * (x : ℝ) *
          Real.exp (naturalDecayExponent *
            Real.log (naturalGridScale K j : ℝ)) := hper
    _ = (C * (Real.log 2).rpow (1 / 10 : ℝ)) * (x : ℝ) *
        ∑ j ∈ Finset.range x,
          Real.exp (naturalDecayExponent *
            Real.log (naturalGridScale K j : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ (C * (Real.log 2).rpow (1 / 10 : ℝ)) * (x : ℝ) *
        (Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
          (1 - Real.exp (naturalDecayExponent * Real.log 3))) := by
      apply mul_le_mul_of_nonneg_left (finite_decay_grid_sum_le K x hK)
      exact mul_nonneg (mul_nonneg hC
        (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _).le)
        (Nat.cast_nonneg x)

theorem exists_naturalGrid_firstMoment :
    ∃ K : ℕ, 0 < K ∧
      ∀ᶠ x : ℕ in atTop,
        (∑ n ∈ Finset.range x, naturalGridRejectedFraction K n) ≤
          (1 / 20 : ℝ) * x := by
  rcases exists_fixedMoment_range_uniform with ⟨C, hC, hmoment⟩
  let A := C * (Real.log 2).rpow (1 / 10 : ℝ)
  have hcoef : Tendsto (fun K : ℕ => A *
      (Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
        (1 - Real.exp (naturalDecayExponent * Real.log 3))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul gridDecayCoefficient_tendsto_zero)
  have hev : ∀ᶠ K : ℕ in atTop,
      A * (Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
        (1 - Real.exp (naturalDecayExponent * Real.log 3))) < (1 / 20 : ℝ) :=
    (tendsto_order.1 hcoef).2 _ (by norm_num)
  rcases (hev.and (eventually_gt_atTop 0)).exists with ⟨K, hsmall, hK⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hbound := rejected_sum_bound hC hmoment hK hx
  calc
    (∑ n ∈ Finset.range x, naturalGridRejectedFraction K n) ≤
        A * (x : ℝ) *
          (Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
            (1 - Real.exp (naturalDecayExponent * Real.log 3))) := by
      simpa [A] using hbound
    _ = (A *
          (Real.exp (naturalDecayExponent * Real.log (K : ℝ)) /
            (1 - Real.exp (naturalDecayExponent * Real.log 3)))) * x := by ring
    _ ≤ (1 / 20 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg x)

theorem naturalGridRejectedFraction_nonneg (K n : ℕ) :
    0 ≤ naturalGridRejectedFraction K n := by
  simp only [naturalGridRejectedFraction]
  split_ifs <;> positivity

/-- The positive-mass set on which at least four fifths of the divisors
survive all natural-grid upper-tail tests. -/
def naturalGridFourFifthsSet (K : ℕ) : Set ℕ :=
  {n : ℕ | 4 * n.divisors.card ≤
    5 * (naturalGridSelectedDivisors K n).card}

theorem compl_naturalGridFourFifthsSet_subset_superlevel (K : ℕ) :
    (naturalGridFourFifthsSet K)ᶜ ⊆
      {n : ℕ | (1 / 5 : ℝ) < naturalGridRejectedFraction K n} := by
  intro n hn
  have hnot : ¬4 * n.divisors.card ≤
      5 * (naturalGridSelectedDivisors K n).card := hn
  have hn0 : n ≠ 0 := by
    intro hnzero
    subst n
    simp [naturalGridSelectedDivisors] at hnot
  have htau : 0 < n.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
  have hpartition :
      (naturalGridSelectedDivisors K n).card +
          (n.divisors.filter fun d ↦ ¬ naturalGridGood K d).card =
        n.divisors.card := by
    simpa [naturalGridSelectedDivisors] using
      (Finset.card_filter_add_card_filter_not
        (s := n.divisors) (naturalGridGood K))
  have hrejectedNat : n.divisors.card <
      5 * (n.divisors.filter fun d ↦ ¬ naturalGridGood K d).card := by
    omega
  change (1 / 5 : ℝ) < naturalGridRejectedFraction K n
  simp only [naturalGridRejectedFraction, if_neg hn0]
  apply (lt_div_iff₀ (by exact_mod_cast htau :
    (0 : ℝ) < n.divisors.card)).2
  have hrejectedReal : (n.divisors.card : ℝ) <
      5 * ((n.divisors.filter fun d ↦ ¬ naturalGridGood K d).card : ℝ) := by
    exact_mod_cast hrejectedNat
  linarith

theorem naturalGridFourFifthsSet_compl_upperDensity_le_one_fourth
    (K : ℕ)
    (hmean : ∀ᶠ x : ℕ in atTop,
      (∑ n ∈ Finset.range x, naturalGridRejectedFraction K n) ≤
        (1 / 20 : ℝ) * x) :
    (upperDensity ((naturalGridFourFifthsSet K)ᶜ : Set ℕ)) ≤ 1 / 4 := by
  calc
    (upperDensity ((naturalGridFourFifthsSet K)ᶜ : Set ℕ)) ≤
        (upperDensity ({n : ℕ | (1 / 5 : ℝ) < naturalGridRejectedFraction K n} :
          Set ℕ)) :=
      Erdos448.upperDensity_mono
        (compl_naturalGridFourFifthsSet_subset_superlevel K)
    _ ≤ (1 / 20 : ℝ) / (1 / 5 : ℝ) :=
      Erdos448.upperDensity_superlevel_le
        (naturalGridRejectedFraction K)
        (naturalGridRejectedFraction_nonneg K) (by norm_num) hmean
    _ = 1 / 4 := by norm_num

/-- Unconditional natural-grid selector package: a fixed positive grid origin,
an eventual rejected-mass bound, and hence a four-fifths set whose complement
has upper density at most one fourth. -/
theorem exists_naturalGrid_goodSet :
    ∃ K : ℕ, 0 < K ∧
      (upperDensity ((naturalGridFourFifthsSet K)ᶜ : Set ℕ)) ≤ 1 / 4 := by
  rcases exists_naturalGrid_firstMoment with ⟨K, hK, hmean⟩
  exact ⟨K, hK,
    naturalGridFourFifthsSet_compl_upperDensity_le_one_fourth K hmean⟩

/-! ## The normalized exponential moment and its local Euler factors -/

end NaturalGridConcentration448

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Prop4Summation448.lean` -/

/-!
This file contains the discrete summation step in the specialization of
Erdos--Tenenbaum Proposition 4.  The only analytic input is the one-scale
bound: after multiplying Proposition 3 by the weight from Proposition 2,
its three terms have the shapes formalized below.
-/

/-- A finite part of a convergent real p-series is bounded by its full sum. -/
lemma sum_Icc_natCast_rpow_le_tsum {p : ℝ} (hp : p < -1) (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ p) ≤
      ∑' k : ℕ, (k : ℝ) ^ p := by
  exact (Real.summable_nat_rpow.mpr hp).sum_le_tsum _
    (fun k _hk ↦ Real.rpow_nonneg (Nat.cast_nonneg k) p)

/-- Reflection in the interval `[1,M]` preserves a finite power sum. -/
lemma sum_Icc_reflect_rpow (p : ℝ) (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, ((M + 1 - k : ℕ) : ℝ) ^ p) =
      ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ p := by
  apply Finset.sum_bij (fun k _hk ↦ M + 1 - k)
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨M + 1 - j, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro k hk
    rfl

/-- The elementary convolution estimate used for both logarithmic terms
in Proposition 3.  Splitting according to which of `k` and `M+1-k` is
smaller bounds the product by one of two copies of the p-series with
exponent `a+b`. -/
theorem sum_Icc_rpow_mul_reflect_rpow_le
    {a b : ℝ} (ha : a < 0) (hb : b < 0) (hab : a + b < -1)
    (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M,
        (k : ℝ) ^ a * ((M + 1 - k : ℕ) : ℝ) ^ b) ≤
      2 * ∑' k : ℕ, (k : ℝ) ^ (a + b) := by
  have hpoint : ∀ k ∈ Finset.Icc 1 M,
      (k : ℝ) ^ a * ((M + 1 - k : ℕ) : ℝ) ^ b ≤
        (k : ℝ) ^ (a + b) +
          ((M + 1 - k : ℕ) : ℝ) ^ (a + b) := by
    intro k hk
    have hkIcc := Finset.mem_Icc.mp hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hkIcc.1
    have hjposNat : 0 < M + 1 - k := by omega
    have hjpos : (0 : ℝ) < ((M + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast hjposNat
    by_cases hkj : k ≤ M + 1 - k
    · have hbcomp : ((M + 1 - k : ℕ) : ℝ) ^ b ≤ (k : ℝ) ^ b := by
        apply Real.rpow_le_rpow_of_nonpos hkpos
        · exact_mod_cast hkj
        · exact hb.le
      calc
        (k : ℝ) ^ a * ((M + 1 - k : ℕ) : ℝ) ^ b
            ≤ (k : ℝ) ^ a * (k : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left hbcomp
            (Real.rpow_nonneg (Nat.cast_nonneg k) a)
        _ = (k : ℝ) ^ (a + b) := (Real.rpow_add hkpos a b).symm
        _ ≤ (k : ℝ) ^ (a + b) +
            ((M + 1 - k : ℕ) : ℝ) ^ (a + b) := by
          exact le_add_of_nonneg_right
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hjk : M + 1 - k ≤ k := Nat.le_of_not_ge hkj
      have hacomp : (k : ℝ) ^ a ≤ ((M + 1 - k : ℕ) : ℝ) ^ a := by
        apply Real.rpow_le_rpow_of_nonpos hjpos
        · exact_mod_cast hjk
        · exact ha.le
      calc
        (k : ℝ) ^ a * ((M + 1 - k : ℕ) : ℝ) ^ b
            ≤ ((M + 1 - k : ℕ) : ℝ) ^ a *
                ((M + 1 - k : ℕ) : ℝ) ^ b :=
          mul_le_mul_of_nonneg_right hacomp
            (Real.rpow_nonneg (Nat.cast_nonneg _) b)
        _ = ((M + 1 - k : ℕ) : ℝ) ^ (a + b) :=
          (Real.rpow_add hjpos a b).symm
        _ ≤ (k : ℝ) ^ (a + b) +
            ((M + 1 - k : ℕ) : ℝ) ^ (a + b) := by
          exact le_add_of_nonneg_left
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc
    (∑ k ∈ Finset.Icc 1 M,
        (k : ℝ) ^ a * ((M + 1 - k : ℕ) : ℝ) ^ b)
        ≤ ∑ k ∈ Finset.Icc 1 M,
            ((k : ℝ) ^ (a + b) +
              ((M + 1 - k : ℕ) : ℝ) ^ (a + b)) :=
      Finset.sum_le_sum hpoint
    _ = (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (a + b)) +
        ∑ k ∈ Finset.Icc 1 M,
          ((M + 1 - k : ℕ) : ℝ) ^ (a + b) :=
      Finset.sum_add_distrib
    _ = 2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (a + b) := by
      rw [sum_Icc_reflect_rpow]
      ring
    _ ≤ 2 * ∑' k : ℕ, (k : ℝ) ^ (a + b) := by
      gcongr
      exact sum_Icc_natCast_rpow_le_tsum hab M

/-- The explicit constant in the finite summation form of Proposition 4.
Here `a` is the combined outer exponent
`-(1/2+eps) log y + (y-3)/2`, while `b=(y-1)/2`.
The last p-series corresponds to the `L^(-1/2)` term. -/
noncomputable def prop4SummationConstant
    (a b δ C D : ℝ) : ℝ :=
  D * ((1 + 2 * δ ^ b) * (∑' k : ℕ, (k : ℝ) ^ (a + b)) +
    2 * C * δ ^ (-(1 : ℝ) / 2) *
      (∑' k : ℕ, (k : ℝ) ^ (a - 1 / 2)))

/-- Proposition 4's finite scale summation.  The hypothesis `hL` is the
only fact about the moving logarithm needed here: if `M` is the largest
admissible scale then `L(k)` is bounded below by a positive constant times
`M+1-k`. -/
theorem prop4_weighted_scale_sum_le_linear
    {a b δ C D : ℝ}
    (ha : a < 0) (hb : b < 0)
    (hab : a + b < -1) (haHalf : a - 1 / 2 < -1)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (s : ℕ → ℝ) (L : ℕ → ℝ) (M x : ℕ)
    (hL : ∀ k ∈ Finset.Icc 1 M,
      δ * (M + 1 - k : ℕ) ≤ L k)
    (hscale : ∀ k ∈ Finset.Icc 1 M,
      s k ≤ D * x *
        ((k : ℝ) ^ (a + b) + (k : ℝ) ^ a * L k ^ b +
          C * (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2))) :
    (∑ k ∈ Finset.Icc 1 M, s k) ≤
      prop4SummationConstant a b δ C D * x := by
  let T : ℝ := ∑' k : ℕ, (k : ℝ) ^ (a + b)
  let U : ℝ := ∑' k : ℕ, (k : ℝ) ^ (a - 1 / 2)
  have hT0 : 0 ≤ T := by
    exact tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hU0 : 0 ≤ U := by
    exact tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hδb0 : 0 ≤ δ ^ b := Real.rpow_nonneg hδ.le _
  have hδh0 : 0 ≤ δ ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hδ.le _
  have hfirst :
      (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (a + b)) ≤ T := by
    exact sum_Icc_natCast_rpow_le_tsum hab M
  have hmiddle :
      (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ a * L k ^ b) ≤
        2 * δ ^ b * T := by
    calc
      (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ a * L k ^ b)
          ≤ ∑ k ∈ Finset.Icc 1 M,
              δ ^ b * ((k : ℝ) ^ a *
                ((M + 1 - k : ℕ) : ℝ) ^ b) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkIcc := Finset.mem_Icc.mp hk
            have hjposNat : 0 < M + 1 - k := by omega
            have hjpos : (0 : ℝ) < ((M + 1 - k : ℕ) : ℝ) := by
              exact_mod_cast hjposNat
            have hbase : δ * ((M + 1 - k : ℕ) : ℝ) ≤ L k := by
              exact_mod_cast hL k hk
            have hrpow : L k ^ b ≤
                (δ * ((M + 1 - k : ℕ) : ℝ)) ^ b := by
              exact Real.rpow_le_rpow_of_nonpos (mul_pos hδ hjpos) hbase hb.le
            calc
              (k : ℝ) ^ a * L k ^ b ≤
                  (k : ℝ) ^ a *
                    (δ * ((M + 1 - k : ℕ) : ℝ)) ^ b :=
                mul_le_mul_of_nonneg_left hrpow
                  (Real.rpow_nonneg (Nat.cast_nonneg k) _)
              _ = δ ^ b * ((k : ℝ) ^ a *
                    ((M + 1 - k : ℕ) : ℝ) ^ b) := by
                rw [Real.mul_rpow hδ.le (Nat.cast_nonneg _)]
                ring
      _ = δ ^ b * (∑ k ∈ Finset.Icc 1 M,
            (k : ℝ) ^ a * ((M + 1 - k : ℕ) : ℝ) ^ b) := by
        rw [Finset.mul_sum]
      _ ≤ δ ^ b * (2 * T) := by
        apply mul_le_mul_of_nonneg_left _ hδb0
        exact sum_Icc_rpow_mul_reflect_rpow_le ha hb hab M
      _ = 2 * δ ^ b * T := by ring
  have hlast :
      (∑ k ∈ Finset.Icc 1 M,
          (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2)) ≤
        2 * δ ^ (-(1 : ℝ) / 2) * U := by
    have hbHalf : -(1 : ℝ) / 2 < 0 := by norm_num
    have habHalf : a + (-(1 : ℝ) / 2) < -1 := by
      linarith
    calc
      (∑ k ∈ Finset.Icc 1 M,
          (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2))
          ≤ ∑ k ∈ Finset.Icc 1 M,
              δ ^ (-(1 : ℝ) / 2) * ((k : ℝ) ^ a *
                ((M + 1 - k : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkIcc := Finset.mem_Icc.mp hk
            have hjposNat : 0 < M + 1 - k := by omega
            have hjpos : (0 : ℝ) < ((M + 1 - k : ℕ) : ℝ) := by
              exact_mod_cast hjposNat
            have hbase : δ * ((M + 1 - k : ℕ) : ℝ) ≤ L k := by
              exact_mod_cast hL k hk
            have hrpow : L k ^ (-(1 : ℝ) / 2) ≤
                (δ * ((M + 1 - k : ℕ) : ℝ)) ^ (-(1 : ℝ) / 2) := by
              exact Real.rpow_le_rpow_of_nonpos (mul_pos hδ hjpos) hbase hbHalf.le
            calc
              (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2) ≤
                  (k : ℝ) ^ a *
                    (δ * ((M + 1 - k : ℕ) : ℝ)) ^ (-(1 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hrpow
                  (Real.rpow_nonneg (Nat.cast_nonneg k) _)
              _ = δ ^ (-(1 : ℝ) / 2) * ((k : ℝ) ^ a *
                    ((M + 1 - k : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) := by
                rw [Real.mul_rpow hδ.le (Nat.cast_nonneg _)]
                ring
      _ = δ ^ (-(1 : ℝ) / 2) * (∑ k ∈ Finset.Icc 1 M,
            (k : ℝ) ^ a *
              ((M + 1 - k : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) := by
        rw [Finset.mul_sum]
      _ ≤ δ ^ (-(1 : ℝ) / 2) * (2 * U) := by
        apply mul_le_mul_of_nonneg_left _ hδh0
        dsimp [U]
        have hconv :=
          sum_Icc_rpow_mul_reflect_rpow_le ha hbHalf habHalf M
        rw [show a + (-(1 : ℝ) / 2) = a - 1 / 2 by ring] at hconv
        exact hconv
      _ = 2 * δ ^ (-(1 : ℝ) / 2) * U := by ring
  have hinside :
      (∑ k ∈ Finset.Icc 1 M,
          ((k : ℝ) ^ (a + b) + (k : ℝ) ^ a * L k ^ b +
            C * (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2))) ≤
        (1 + 2 * δ ^ b) * T +
          2 * C * δ ^ (-(1 : ℝ) / 2) * U := by
    rw [show (∑ k ∈ Finset.Icc 1 M,
        ((k : ℝ) ^ (a + b) + (k : ℝ) ^ a * L k ^ b +
          C * (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2))) =
      (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (a + b)) +
      (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ a * L k ^ b) +
      C * (∑ k ∈ Finset.Icc 1 M,
        (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2)) by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
          ring]
    calc
      _ ≤ T + 2 * δ ^ b * T +
          C * (2 * δ ^ (-(1 : ℝ) / 2) * U) := by
        gcongr
      _ = (1 + 2 * δ ^ b) * T +
          2 * C * δ ^ (-(1 : ℝ) / 2) * U := by ring
  calc
    (∑ k ∈ Finset.Icc 1 M, s k)
        ≤ ∑ k ∈ Finset.Icc 1 M, D * x *
            ((k : ℝ) ^ (a + b) + (k : ℝ) ^ a * L k ^ b +
              C * (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2)) :=
      Finset.sum_le_sum hscale
    _ = D * x * (∑ k ∈ Finset.Icc 1 M,
          ((k : ℝ) ^ (a + b) + (k : ℝ) ^ a * L k ^ b +
            C * (k : ℝ) ^ a * L k ^ (-(1 : ℝ) / 2))) := by
      rw [Finset.mul_sum]
    _ ≤ D * x * ((1 + 2 * δ ^ b) * T +
          2 * C * δ ^ (-(1 : ℝ) / 2) * U) := by
      gcongr
    _ = prop4SummationConstant a b δ C D * x := by
      dsimp [prop4SummationConstant, T, U]
      ring

/-- The summation constant is nonnegative in the parameter range used in
the moment argument. -/
theorem prop4SummationConstant_nonneg
    {a b δ C D : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    0 ≤ prop4SummationConstant a b δ C D := by
  unfold prop4SummationConstant
  positivity

/-- A direct interface matching Propositions 2 and 3.  Proposition 2
contributes the weight `k^c`; Proposition 3 contributes `k^q` and the
parenthesized three-term expression.  Thus `a=c+q` in the finite
summation theorem above. -/
theorem prop4_of_prop2_prop3_at
    {c q b δ C A B : ℝ}
    (ha : c + q < 0) (hb : b < 0)
    (hab : (c + q) + b < -1)
    (haHalf : (c + q) - 1 / 2 < -1)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (total : ℝ) (scale : ℕ → ℝ) (L : ℕ → ℝ) (M x : ℕ)
    (hL : ∀ k ∈ Finset.Icc 1 M,
      δ * (M + 1 - k : ℕ) ≤ L k)
    (hProp2 : total ≤
      A * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ c * scale k)
    (hProp3 : ∀ k ∈ Finset.Icc 1 M,
      scale k ≤ B * x * (k : ℝ) ^ q *
        ((k : ℝ) ^ b + L k ^ b +
          C * L k ^ (-(1 : ℝ) / 2))) :
    total ≤ prop4SummationConstant (c + q) b δ C (A * B) * x := by
  let weighted : ℕ → ℝ := fun k ↦ A * (k : ℝ) ^ c * scale k
  have hweighted : ∀ k ∈ Finset.Icc 1 M,
      weighted k ≤ (A * B) * x *
        ((k : ℝ) ^ ((c + q) + b) +
          (k : ℝ) ^ (c + q) * L k ^ b +
          C * (k : ℝ) ^ (c + q) * L k ^ (-(1 : ℝ) / 2)) := by
    intro k hk
    have hkposNat : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hkposNat
    calc
      weighted k = A * (k : ℝ) ^ c * scale k := rfl
      _ ≤ A * (k : ℝ) ^ c *
          (B * x * (k : ℝ) ^ q *
            ((k : ℝ) ^ b + L k ^ b +
              C * L k ^ (-(1 : ℝ) / 2))) := by
        exact mul_le_mul_of_nonneg_left (hProp3 k hk)
          (mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg k) _))
      _ = (A * B) * x *
          ((k : ℝ) ^ ((c + q) + b) +
            (k : ℝ) ^ (c + q) * L k ^ b +
            C * (k : ℝ) ^ (c + q) * L k ^ (-(1 : ℝ) / 2)) := by
        rw [Real.rpow_add hkpos (c + q) b,
          Real.rpow_add hkpos c q]
        ring
  calc
    total ≤ ∑ k ∈ Finset.Icc 1 M, weighted k := by
      calc
        total ≤ A * ∑ k ∈ Finset.Icc 1 M,
            (k : ℝ) ^ c * scale k := hProp2
        _ = ∑ k ∈ Finset.Icc 1 M, weighted k := by
          rw [Finset.mul_sum]
          simp only [weighted]
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ ≤ prop4SummationConstant (c + q) b δ C (A * B) * x :=
      prop4_weighted_scale_sum_le_linear ha hb hab haHalf hδ hC
        (mul_nonneg hA hB) weighted L M x hL hweighted

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Prop3Assembly448.lean` -/

namespace Erdos448Prop3Assembly

/-- Positive integers strictly below `x`. -/
def positiveBelow (x : ℕ) : Finset ℕ := Finset.Ico 1 x

/-- Largest reduced dyadic scale compatible with a product below `x`.
The subtraction converts the strict bound `< x` to a power bound by
`x - 1`. -/
def sqrtScaleCutoff (x : ℕ) : ℕ := Nat.log 2 (x - 1) / 2

/-! ### The exact three-range bookkeeping in Proposition 3 -/

/-- The three ranges in the second mean-value estimate in the proof of
Erdős--Tenenbaum Proposition 3. -/
inductive ScaleRegime
  | long
  | middle
  | short
  deriving DecidableEq

/-- Classify the remaining length `z`.  The boundary conventions agree with
the three cases in the paper: `thetaPow ≤ z`, `sigma ≤ z < thetaPow`, and
`z < sigma`. -/
def scaleRegime (sigma thetaPow z : ℕ) : ScaleRegime :=
  if thetaPow ≤ z then .long else if sigma ≤ z then .middle else .short

lemma scaleRegime_eq_long_iff (sigma thetaPow z : ℕ) :
    scaleRegime sigma thetaPow z = .long ↔ thetaPow ≤ z := by
  by_cases hlong : thetaPow ≤ z
  · simp [scaleRegime, hlong]
  · by_cases hmiddle : sigma ≤ z
    · simp [scaleRegime, hlong, hmiddle]
    · simp [scaleRegime, hlong, hmiddle]

lemma scaleRegime_eq_middle_iff (sigma thetaPow z : ℕ) :
    scaleRegime sigma thetaPow z = .middle ↔
      sigma ≤ z ∧ z < thetaPow := by
  simp only [scaleRegime]
  by_cases hlong : thetaPow ≤ z
  · simp [hlong]
  · simp [hlong, Nat.lt_of_not_ge hlong]

lemma scaleRegime_eq_short_iff (sigma thetaPow z : ℕ) :
    scaleRegime sigma thetaPow z = .short ↔
      z < sigma ∧ z < thetaPow := by
  by_cases hlong : thetaPow ≤ z
  · simp [scaleRegime, hlong]
  · have hztheta : z < thetaPow := Nat.lt_of_not_ge hlong
    by_cases hmiddle : sigma ≤ z
    · simp [scaleRegime, hlong, hmiddle, hztheta]
    · have hzsigma : z < sigma := Nat.lt_of_not_ge hmiddle
      simp [scaleRegime, hlong, hmiddle, hztheta, hzsigma]

/-- The contribution of one of the three remaining-length regimes. -/
def regimeContribution { ι : Type* } [DecidableEq ι]
    (I : Finset ι) (sigma thetaPow : ℕ) (z : ι → ℕ)
    (weight : ι → ℝ) (r : ScaleRegime) : ℝ :=
  ∑ i ∈ I.filter (fun i ↦ scaleRegime sigma thetaPow (z i) = r), weight i

/-- Exact `A+B+C` decomposition.  This is deliberately independent of the
analytic estimates: every reindexed quadruple belongs to exactly one range. -/
theorem sum_eq_regimeContributions { ι : Type* } [DecidableEq ι]
    (I : Finset ι) (sigma thetaPow : ℕ) (z : ι → ℕ)
    (weight : ι → ℝ) :
    (∑ i ∈ I, weight i) =
      regimeContribution I sigma thetaPow z weight .long +
      regimeContribution I sigma thetaPow z weight .middle +
      regimeContribution I sigma thetaPow z weight .short := by
  classical
  simp only [regimeContribution, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases scaleRegime sigma thetaPow (z i) <;> simp

/-! ### Reindexing the corrected specialized `f_k` -/

open Erdos448Scratch.Prop2Scale

/-- Candidate positive triples `(d,d',t)` below the first-moment cutoff. -/
def positiveTriplesBelow (x : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((positiveBelow x).product (positiveBelow x)).product (positiveBelow x)

/-- The product `d*d'*t` attached to an expanded triple. -/
def expandedTripleProduct (q : ((ℕ × ℕ) × ℕ)) : ℕ :=
  q.1.1 * q.1.2 * q.2

/-- Extract the complementary factor `m` from a source pair `(n,(d,d',t))`. -/
def sourceToFactor (s : Σ _n : ℕ, ((ℕ × ℕ) × ℕ)) :
    (((ℕ × ℕ) × ℕ) × ℕ) :=
  (s.2, s.1 / expandedTripleProduct s.2)

/-- Reconstruct `n` from the four factor variables. -/
def factorToSource (r : (((ℕ × ℕ) × ℕ) × ℕ)) :
    Σ _n : ℕ, ((ℕ × ℕ) × ℕ) :=
  ⟨expandedTripleProduct r.1 * r.2, r.1⟩

/-- The explicit bound supplied by the checked first shifted reciprocal
mean, at the exact strict-product cutoff. -/
noncomputable def concreteFirstShiftedBound (x : ℕ)
    (q : ((ℕ × ℕ) × ℕ)) : ℝ :=
  Prop3ShiftedMean448.shiftedReciprocalMeanConstant *
      ((x ⌈/⌉ expandedTripleProduct q : ℕ) : ℝ) *
    Prop3ShiftedMean448.sharpShiftedReciprocalWeight (expandedTripleProduct q) /
      Real.sqrt (Real.log
        (2 * ((x ⌈/⌉ expandedTripleProduct q : ℕ) : ℝ)))

/-- All-cutoff first-shifted bound which retains the multiplicative shift
weight in the tiny-cutoff case. -/
noncomputable def concreteWeightedFirstShiftedBoundAll (x : ℕ)
    (q : ((ℕ × ℕ) × ℕ)) : ℝ :=
  if 3 ≤ x ⌈/⌉ expandedTripleProduct q then concreteFirstShiftedBound x q
  else Prop3ShiftedMean448.sharpShiftedReciprocalWeight
    (expandedTripleProduct q)

lemma one_div_card_divisors_le_sharpShiftedWeight {q : ℕ} (hq : q ≠ 0) :
    (1 : ℝ) / (q.divisors.card : ℝ) ≤
      Prop3ShiftedMean448.sharpShiftedReciprocalWeight q := by
  rw [Prop3ShiftedMean448.sharpShiftedReciprocalWeight, if_neg hq]
  have hprod : (1 : ℝ) ≤
      ∏ p ∈ q.primeFactors,
        Prop3ShiftedMean448.sharpLocalCorrection p := by
    exact Finset.one_le_prod fun p hp ↦
      Prop3ShiftedMean448.one_le_sharpLocalCorrection
        (Nat.prime_of_mem_primeFactors hp)
  have hdiv : 0 ≤ (1 : ℝ) / (q.divisors.card : ℝ) := by positivity
  calc
    (1 : ℝ) / (q.divisors.card : ℝ) =
        (1 / (q.divisors.card : ℝ)) * 1 := by ring
    _ ≤ (1 / (q.divisors.card : ℝ)) *
        ∏ p ∈ q.primeFactors,
          Prop3ShiftedMean448.sharpLocalCorrection p :=
      mul_le_mul_of_nonneg_left hprod hdiv

lemma positive_m_reciprocal_sum_le_concreteWeightedFirstShiftedBoundAll
    {x : ℕ} {q : ((ℕ × ℕ) × ℕ)}
    (hq : 0 < expandedTripleProduct q) :
    (∑ m ∈ (positiveBelow x).filter
        (fun m ↦ expandedTripleProduct q * m < x),
      1 / ((expandedTripleProduct q * m).divisors.card : ℝ)) ≤
      concreteWeightedFirstShiftedBoundAll x q := by
  let Q := expandedTripleProduct q
  have hsub : (positiveBelow x).filter (fun m ↦ Q * m < x) ⊆
      (Finset.range x).filter (fun m ↦ Q * m < x) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hm'.1).2, hm'.2⟩
  calc
    (∑ m ∈ (positiveBelow x).filter (fun m ↦ Q * m < x),
        1 / ((Q * m).divisors.card : ℝ)) ≤
        ∑ m ∈ (Finset.range x).filter (fun m ↦ Q * m < x),
          1 / ((Q * m).divisors.card : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro m hm hnot
      positivity
    _ ≤ concreteWeightedFirstShiftedBoundAll x q := by
      by_cases hlarge : 3 ≤ x ⌈/⌉ Q
      · rw [concreteWeightedFirstShiftedBoundAll, if_pos hlarge]
        exact Prop3ShiftedMean448.shifted_reciprocal_divisor_mean_sharp_mul_cutoff
          Q Q x hq hlarge
      · rw [concreteWeightedFirstShiftedBoundAll, if_neg hlarge]
        have hz : x ⌈/⌉ Q < 3 := Nat.lt_of_not_ge hlarge
        have hcutSub : (Finset.range x).filter (fun m ↦ Q * m < x) ⊆
            Finset.range (x ⌈/⌉ Q) := by
          intro m hm
          exact (Prop3ShiftedMean448.mem_range_ceilDiv_iff_mul_lt hq).2
            (Finset.mem_filter.mp hm).2
        have hsmall : (Finset.range x).filter (fun m ↦ Q * m < x) ⊆
            ({0, 1} : Finset ℕ) := by
          intro m hm
          have hmz := Finset.mem_range.mp (hcutSub hm)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc
          (∑ m ∈ (Finset.range x).filter (fun m ↦ Q * m < x),
              1 / ((Q * m).divisors.card : ℝ)) ≤
              ∑ m ∈ ({0, 1} : Finset ℕ),
                1 / ((Q * m).divisors.card : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsmall
            intro m hm hnot
            positivity
          _ = 1 / (Q.divisors.card : ℝ) := by simp
          _ ≤ Prop3ShiftedMean448.sharpShiftedReciprocalWeight Q :=
            one_div_card_divisors_le_sharpShiftedWeight hq.ne'

/-- The first-shifted bound with the genuinely empty outer `t` tail kept
equal to zero. -/
noncomputable def activeConcreteWeightedFirstShiftedBoundAll (x : ℕ)
    (q : ((ℕ × ℕ) × ℕ)) : ℝ :=
  if expandedTripleProduct q < x then
    concreteWeightedFirstShiftedBoundAll x q
  else 0

lemma positive_m_reciprocal_sum_le_activeWeightedFirstShiftedBoundAll
    {x : ℕ} {q : ((ℕ × ℕ) × ℕ)}
    (hq : 0 < expandedTripleProduct q) :
    (∑ m ∈ (positiveBelow x).filter
        (fun m ↦ expandedTripleProduct q * m < x),
      1 / ((expandedTripleProduct q * m).divisors.card : ℝ)) ≤
      activeConcreteWeightedFirstShiftedBoundAll x q := by
  by_cases hactive : expandedTripleProduct q < x
  · rw [activeConcreteWeightedFirstShiftedBoundAll, if_pos hactive]
    exact positive_m_reciprocal_sum_le_concreteWeightedFirstShiftedBoundAll hq
  · rw [activeConcreteWeightedFirstShiftedBoundAll, if_neg hactive]
    have hempty : (positiveBelow x).filter
        (fun m ↦ expandedTripleProduct q * m < x) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨m, hm⟩
      have hmPos := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hprod := (Finset.mem_filter.mp hm).2
      have hle : expandedTripleProduct q ≤ expandedTripleProduct q * m := by
        simpa using Nat.mul_le_mul_left (expandedTripleProduct q)
          (show 1 ≤ m by omega)
      exact hactive (hle.trans_lt hprod)
    rw [hempty]
    simp

/-- The literal logarithm `L = log(2*x*2^(1-2k))` in specialized
Erdős--Tenenbaum Proposition 3. -/
noncomputable def specializedOneScaleLog (x k : ℕ) : ℝ :=
  Real.log (2 * (x : ℝ) * (2 : ℝ) ^ (1 - 2 * (k : ℝ)))

/-- The common factor in Proposition 3 after setting
`sigma = theta = 2` and `y = 1/2`. -/
noncomputable def specializedOneScaleCommon (C : ℝ) (x k : ℕ) : ℝ :=
  C * (x : ℝ) * (Real.log 2) ^ (-(1 : ℝ) / 2) *
    (k : ℝ) ^ (-(5 : ℝ) / 4)

/-! ### Exact half-open formal-bin scale -/

/-! ### Authoritative reduced formal scale -/

/-- Normalized expanded mass on the dyadic scale of the smaller reduced
gcd coordinate.  This is the scale used by the corrected Proposition 2. -/
noncomputable def normalizedReducedFormalExpandedScaleMoment
    (omegaAtLogScale : ℕ → ℕ → ℕ) (n k : ℕ) : ℝ :=
  reducedFormalExpandedScaleMass omegaAtLogScale n k /
    (n.divisors.card : ℝ)

abbrev reducedFormalExpandedBaseCondition (k : ℕ)
    (q : ((ℕ × ℕ) × ℕ)) : Prop :=
  q.1.1 < q.1.2 ∧ q.1.1 < 2 * q.1.2 ∧ q.1.2 < 2 * q.1.1 ∧
    2 ^ k ≤ q.1.1 ∧ q.1.1 < 2 ^ (k + 1)

def reducedFormalExpandedSourceIndices (x k : ℕ) :
    Finset (Σ _n : ℕ, ((ℕ × ℕ) × ℕ)) :=
  (positiveBelow x).sigma fun n ↦ reducedFormalExpandedScaleTriples n k

def reducedFormalExpandedFactorIndices (x k : ℕ) :
    Finset ((((ℕ × ℕ) × ℕ) × ℕ)) :=
  ((positiveTriplesBelow x).product (positiveBelow x)).filter fun r ↦
    reducedFormalExpandedBaseCondition k r.1 ∧
      expandedTripleProduct r.1 * r.2 < x

/-- The reduced-scale triples before the complementary multiplier is
inserted.  This is the exact outer index set for the first shifted mean. -/
def reducedFormalExpandedBaseTriples (x k : ℕ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  (positiveTriplesBelow x).filter (reducedFormalExpandedBaseCondition k)

lemma reducedFormalSourceToFactor_mem {x k : ℕ}
    {s : Σ _n : ℕ, ((ℕ × ℕ) × ℕ)}
    (hs : s ∈ reducedFormalExpandedSourceIndices x k) :
    sourceToFactor s ∈ reducedFormalExpandedFactorIndices x k := by
  rcases Finset.mem_sigma.mp hs with ⟨hn, hq⟩
  have hnIco := Finset.mem_Ico.mp hn
  rcases mem_reducedFormalExpandedScaleTriples_iff.mp hq with
    ⟨hd, hd', ht, hdd', hforward, hbackward, hdlower, hdupper, hprod⟩
  have hDpos : 0 < expandedTripleProduct s.2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors hd)
      (Nat.pos_of_mem_divisors hd')) (Nat.pos_of_mem_divisors ht)
  have hmPos : 0 < s.1 / expandedTripleProduct s.2 :=
    Nat.div_pos (Nat.le_of_dvd hnIco.1 hprod) hDpos
  have hmLt : s.1 / expandedTripleProduct s.2 < x :=
    (Nat.div_le_self _ _).trans_lt hnIco.2
  have hdLt := (Nat.divisor_le hd).trans_lt hnIco.2
  have hd'Lt := (Nat.divisor_le hd').trans_lt hnIco.2
  have htLt := (Nat.divisor_le ht).trans_lt hnIco.2
  rw [reducedFormalExpandedFactorIndices, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd, hdLt⟩,
            Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd', hd'Lt⟩⟩,
          Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors ht, htLt⟩⟩,
        Finset.mem_Ico.mpr ⟨hmPos, hmLt⟩⟩
  · exact ⟨⟨hdd', hforward, hbackward, hdlower, hdupper⟩,
      (Nat.mul_div_cancel' hprod).trans_lt hnIco.2⟩

lemma reducedFormalFactorToSource_mem {x k : ℕ}
    {r : ((((ℕ × ℕ) × ℕ) × ℕ))}
    (hr : r ∈ reducedFormalExpandedFactorIndices x k) :
    factorToSource r ∈ reducedFormalExpandedSourceIndices x k := by
  rcases Finset.mem_filter.mp hr with ⟨hrange, hbase, hprodLt⟩
  rcases Finset.mem_product.mp hrange with ⟨htriple, hm⟩
  rcases Finset.mem_product.mp htriple with ⟨hpair, ht⟩
  rcases Finset.mem_product.mp hpair with ⟨hd, hd'⟩
  rcases hbase with ⟨hdd', hforward, hbackward, hdlower, hdupper⟩
  have hdPos := (Finset.mem_Ico.mp hd).1
  have hd'Pos := (Finset.mem_Ico.mp hd').1
  have htPos := (Finset.mem_Ico.mp ht).1
  have hmPos := (Finset.mem_Ico.mp hm).1
  have hnPos : 0 < expandedTripleProduct r.1 * r.2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdPos hd'Pos) htPos) hmPos
  have hnNe := Nat.ne_of_gt hnPos
  rw [reducedFormalExpandedSourceIndices, Finset.mem_sigma]
  refine ⟨Finset.mem_Ico.mpr ⟨hnPos, hprodLt⟩, ?_⟩
  rw [mem_reducedFormalExpandedScaleTriples_iff]
  refine ⟨?_, ?_, ?_, hdd', hforward, hbackward, hdlower, hdupper,
    dvd_mul_right (expandedTripleProduct r.1) r.2⟩
  · exact Nat.mem_divisors.mpr
      ⟨⟨r.1.1.2 * r.1.2 * r.2, by
          simp [factorToSource, expandedTripleProduct]; ring⟩, hnNe⟩
  · exact Nat.mem_divisors.mpr
      ⟨⟨r.1.1.1 * r.1.2 * r.2, by
          simp [factorToSource, expandedTripleProduct]; ring⟩, hnNe⟩
  · exact Nat.mem_divisors.mpr
      ⟨⟨r.1.1.1 * r.1.1.2 * r.2, by
          simp [factorToSource, expandedTripleProduct]; ring⟩, hnNe⟩

noncomputable def reducedFormalExpandedSourceWeight
    (omegaAtLogScale : ℕ → ℕ → ℕ) (k : ℕ)
    (s : Σ _n : ℕ, ((ℕ × ℕ) × ℕ)) : ℝ :=
  ((1 : ℝ) / 2) ^ omegaAtLogScale (s.2.1.1 * s.2.2) k /
    (s.1.divisors.card : ℝ)

noncomputable def reducedFormalExpandedFactorWeight
    (omegaAtLogScale : ℕ → ℕ → ℕ) (k : ℕ)
    (r : ((((ℕ × ℕ) × ℕ) × ℕ))) : ℝ :=
  ((1 : ℝ) / 2) ^ omegaAtLogScale (r.1.1.1 * r.1.2) k /
    ((expandedTripleProduct r.1 * r.2).divisors.card : ℝ)

lemma reducedFormalSourceWeight_toFactor
    (omegaAtLogScale : ℕ → ℕ → ℕ) {x k : ℕ}
    {s : Σ _n : ℕ, ((ℕ × ℕ) × ℕ)}
    (hs : s ∈ reducedFormalExpandedSourceIndices x k) :
    reducedFormalExpandedSourceWeight omegaAtLogScale k s =
      reducedFormalExpandedFactorWeight omegaAtLogScale k
        (sourceToFactor s) := by
  unfold reducedFormalExpandedSourceWeight reducedFormalExpandedFactorWeight
    sourceToFactor
  simp only [expandedTripleProduct]
  have hprod : s.2.1.1 * s.2.1.2 * s.2.2 ∣ s.1 :=
    (mem_reducedFormalExpandedScaleTriples_iff.mp
      (Finset.mem_sigma.mp hs).2).2.2.2.2.2.2.2.2
  rw [Nat.mul_div_cancel' hprod]

/-- Exact factorization reindex for the authoritative reduced scale. -/
theorem normalizedReducedFormalExpandedScaleMoment_sum_reindex
    (omegaAtLogScale : ℕ → ℕ → ℕ) (x k : ℕ) :
    (∑ n ∈ positiveBelow x,
      normalizedReducedFormalExpandedScaleMoment omegaAtLogScale n k) =
      ∑ r ∈ reducedFormalExpandedFactorIndices x k,
        reducedFormalExpandedFactorWeight omegaAtLogScale k r := by
  classical
  calc
    (∑ n ∈ positiveBelow x,
        normalizedReducedFormalExpandedScaleMoment omegaAtLogScale n k) =
        ∑ s ∈ reducedFormalExpandedSourceIndices x k,
          reducedFormalExpandedSourceWeight omegaAtLogScale k s := by
      unfold reducedFormalExpandedSourceIndices
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n hn
      unfold normalizedReducedFormalExpandedScaleMoment
        reducedFormalExpandedScaleMass
      rw [Finset.sum_div]
      rfl
    _ = ∑ r ∈ reducedFormalExpandedFactorIndices x k,
          reducedFormalExpandedFactorWeight omegaAtLogScale k r := by
      refine Finset.sum_bij' (fun s hs ↦ sourceToFactor s)
        (fun r hr ↦ factorToSource r) ?_ ?_ ?_ ?_ ?_
      · exact fun s hs ↦ reducedFormalSourceToFactor_mem hs
      · exact fun r hr ↦ reducedFormalFactorToSource_mem hr
      · intro s hs
        apply Sigma.ext
        · have hprod : s.2.1.1 * s.2.1.2 * s.2.2 ∣ s.1 :=
            (mem_reducedFormalExpandedScaleTriples_iff.mp
              (Finset.mem_sigma.mp hs).2).2.2.2.2.2.2.2.2
          exact Nat.mul_div_cancel' hprod
        · rfl
      · intro r hr
        have hrange := (Finset.mem_filter.mp hr).1
        rcases Finset.mem_product.mp hrange with ⟨htriple, hm⟩
        rcases Finset.mem_product.mp htriple with ⟨hpair, ht⟩
        rcases Finset.mem_product.mp hpair with ⟨hd, hd'⟩
        apply Prod.ext
        · rfl
        · exact Nat.mul_div_cancel_left r.2
            (Nat.mul_pos
              (Nat.mul_pos (Finset.mem_Ico.mp hd).1
                (Finset.mem_Ico.mp hd').1)
              (Finset.mem_Ico.mp ht).1)
      · exact fun s hs ↦
          reducedFormalSourceWeight_toFactor omegaAtLogScale hs

lemma expandedTripleProduct_pos_of_reducedBaseMem {x k : ℕ}
    {q : ((ℕ × ℕ) × ℕ)}
    (hq : q ∈ reducedFormalExpandedBaseTriples x k) :
    0 < expandedTripleProduct q := by
  have hqrange := (Finset.mem_filter.mp hq).1
  rcases Finset.mem_product.mp hqrange with ⟨hpair, ht⟩
  rcases Finset.mem_product.mp hpair with ⟨hd, hd'⟩
  exact Nat.mul_pos
    (Nat.mul_pos (Finset.mem_Ico.mp hd).1 (Finset.mem_Ico.mp hd').1)
    (Finset.mem_Ico.mp ht).1

/-- The natural-grid numerator is exactly the truncated-Omega weight used
by the two later mean-value estimates. -/
lemma naturalGrid_half_weight_eq_omegaWeight (n k : ℕ) :
    ((1 : ℝ) / 2) ^
        NaturalGridConcentration448.omegaAtLogScale n k =
      Prop3WeightedT448.omegaWeight k n := by
  have hcount :
      (n.primeFactorsList.filter
          (fun p : ℕ ↦ (p : ℝ) < ((2 ^ k : ℕ) : ℝ))).length =
        (n.primeFactorsList.filter (fun p : ℕ ↦ p < 2 ^ k)).length := by
    norm_cast
  change ((1 : ℝ) / 2) ^
      (n.primeFactorsList.filter
        (fun p : ℕ ↦ (p : ℝ) < ((2 ^ k : ℕ) : ℝ))).length =
    (2 : ℝ) ^ (-((n.primeFactorsList.filter
      (fun p : ℕ ↦ p < 2 ^ k)).length : ℤ))
  rw [hcount, zpow_neg, zpow_natCast]
  rw [one_div, inv_pow]

def reducedFormalExpandedScaleResidualLength (x : ℕ)
    (r : (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ :=
  x ⌈/⌉ (r.1.1.1 * r.1.1.2)

noncomputable def reducedFormalExpandedScaleRegimeContribution
    (omegaAtLogScale : ℕ → ℕ → ℕ) (x k : ℕ)
    (regime : ScaleRegime) : ℝ :=
  regimeContribution (reducedFormalExpandedFactorIndices x k) 2 (2 ^ k)
    (reducedFormalExpandedScaleResidualLength x)
    (reducedFormalExpandedFactorWeight omegaAtLogScale k) regime

lemma reducedFormalExpandedShortFilter_eq_empty (x k : ℕ) :
    (reducedFormalExpandedFactorIndices x k).filter (fun r ↦
      scaleRegime 2 (2 ^ k)
        (reducedFormalExpandedScaleResidualLength x r) = .short) = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨r, hr⟩
  rcases Finset.mem_filter.mp hr with ⟨hrIndex, hrShort⟩
  rcases Finset.mem_filter.mp hrIndex with ⟨hrange, hbase, hprodLt⟩
  rcases Finset.mem_product.mp hrange with ⟨htriple, hm⟩
  rcases Finset.mem_product.mp htriple with ⟨hpair, ht⟩
  rcases Finset.mem_product.mp hpair with ⟨hd, hd'⟩
  have hdPos := (Finset.mem_Ico.mp hd).1
  have hd'Pos := (Finset.mem_Ico.mp hd').1
  have htPos := (Finset.mem_Ico.mp ht).1
  have hmPos := (Finset.mem_Ico.mp hm).1
  have hApos : 0 < r.1.1.1 * r.1.1.2 := Nat.mul_pos hdPos hd'Pos
  have hAlt : r.1.1.1 * r.1.1.2 < x := by
    calc
      r.1.1.1 * r.1.1.2 =
          r.1.1.1 * r.1.1.2 * 1 * 1 := by simp
      _ ≤ r.1.1.1 * r.1.1.2 * r.1.2 * r.2 :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (show 1 ≤ r.1.2 by omega))
          (show 1 ≤ r.2 by omega)
      _ < x := hprodLt
  have honeMem :
      1 ∈ Finset.range (x ⌈/⌉ (r.1.1.1 * r.1.1.2)) :=
    (Prop3ShiftedMean448.mem_range_ceilDiv_iff_mul_lt hApos).2
      (by simpa using hAlt)
  have htwoLe : 2 ≤ x ⌈/⌉ (r.1.1.1 * r.1.1.2) := by
    have := Finset.mem_range.mp honeMem
    omega
  have hshort := (scaleRegime_eq_short_iff 2 (2 ^ k)
    (reducedFormalExpandedScaleResidualLength x r)).mp hrShort
  exact (Nat.not_lt_of_ge htwoLe) hshort.1

theorem reducedFormalExpandedScaleRegimeContribution_short_eq_zero
    (omegaAtLogScale : ℕ → ℕ → ℕ) (x k : ℕ) :
    reducedFormalExpandedScaleRegimeContribution
        omegaAtLogScale x k .short = 0 := by
  unfold reducedFormalExpandedScaleRegimeContribution regimeContribution
  rw [reducedFormalExpandedShortFilter_eq_empty]
  simp

noncomputable def reducedFormalTripleMRegimeContribution
    (omegaAtLogScale : ℕ → ℕ → ℕ) (x k : ℕ)
    (regime : ScaleRegime) : ℝ :=
  ∑ q ∈ (reducedFormalExpandedBaseTriples x k).filter (fun q ↦
      scaleRegime 2 (2 ^ k) (x ⌈/⌉ (q.1.1 * q.1.2)) = regime),
    ((1 : ℝ) / 2) ^ omegaAtLogScale (q.1.1 * q.2) k *
      ∑ m ∈ (positiveBelow x).filter
          (fun m ↦ expandedTripleProduct q * m < x),
        1 / ((expandedTripleProduct q * m).divisors.card : ℝ)

/-- Exact per-regime regrouping, with no analytic estimate. -/
theorem reducedFormalExpandedScaleRegimeContribution_eq_triple_m
    (omegaAtLogScale : ℕ → ℕ → ℕ) (x k : ℕ)
    (regime : ScaleRegime) :
    reducedFormalExpandedScaleRegimeContribution
        omegaAtLogScale x k regime =
      reducedFormalTripleMRegimeContribution
        omegaAtLogScale x k regime := by
  classical
  unfold reducedFormalExpandedScaleRegimeContribution regimeContribution
  rw [Finset.sum_filter]
  unfold reducedFormalExpandedFactorIndices
  rw [Finset.sum_filter]
  have hproduct := Finset.sum_product (positiveTriplesBelow x)
    (positiveBelow x) (fun a ↦
      if reducedFormalExpandedBaseCondition k a.1 ∧
          expandedTripleProduct a.1 * a.2 < x then
        if scaleRegime 2 (2 ^ k)
            (reducedFormalExpandedScaleResidualLength x a) = regime then
          reducedFormalExpandedFactorWeight omegaAtLogScale k a
        else 0
      else 0)
  change (∑ a ∈ positiveTriplesBelow x ×ˢ positiveBelow x,
      if reducedFormalExpandedBaseCondition k a.1 ∧
          expandedTripleProduct a.1 * a.2 < x then
        if scaleRegime 2 (2 ^ k)
            (reducedFormalExpandedScaleResidualLength x a) = regime then
          reducedFormalExpandedFactorWeight omegaAtLogScale k a
        else 0
      else 0) = _
  rw [hproduct]
  unfold reducedFormalTripleMRegimeContribution
  unfold reducedFormalExpandedBaseTriples
  rw [Finset.filter_filter]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hbase : reducedFormalExpandedBaseCondition k q
  · by_cases hreg :
        scaleRegime 2 (2 ^ k) (x ⌈/⌉ (q.1.1 * q.1.2)) = regime
    · rw [if_pos ⟨hbase, hreg⟩]
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hprod : expandedTripleProduct q * m < x
      · rw [if_pos ⟨hbase, hprod⟩]
        rw [show reducedFormalExpandedScaleResidualLength x (q, m) =
            x ⌈/⌉ (q.1.1 * q.1.2) by rfl, if_pos hreg, if_pos hprod]
        unfold reducedFormalExpandedFactorWeight
        simp only [div_eq_mul_inv, one_mul]
      · rw [if_neg]
        · rw [if_neg hprod]
        · intro h
          exact hprod h.2
    · rw [if_neg]
      · apply Finset.sum_eq_zero
        intro m hm
        by_cases hprod : expandedTripleProduct q * m < x
        · rw [if_pos ⟨hbase, hprod⟩]
          rw [show reducedFormalExpandedScaleResidualLength x (q, m) =
              x ⌈/⌉ (q.1.1 * q.1.2) by rfl, if_neg hreg]
        · rw [if_neg]
          intro h
          exact hprod h.2
      · intro h
        exact hreg h.2
  · rw [if_neg]
    · apply Finset.sum_eq_zero
      intro m hm
      rw [if_neg]
      intro h
      exact hbase h.1
    · intro h
      exact hbase h.1

theorem reducedFormalExpandedScaleRegimeContribution_le_active_first_shifted
    (omegaAtLogScale : ℕ → ℕ → ℕ) (x k : ℕ)
    (regime : ScaleRegime) :
    reducedFormalExpandedScaleRegimeContribution
        omegaAtLogScale x k regime ≤
      ∑ q ∈ (reducedFormalExpandedBaseTriples x k).filter (fun q ↦
          scaleRegime 2 (2 ^ k) (x ⌈/⌉ (q.1.1 * q.1.2)) = regime),
        ((1 : ℝ) / 2) ^ omegaAtLogScale (q.1.1 * q.2) k *
          activeConcreteWeightedFirstShiftedBoundAll x q := by
  rw [reducedFormalExpandedScaleRegimeContribution_eq_triple_m]
  unfold reducedFormalTripleMRegimeContribution
  apply Finset.sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact positive_m_reciprocal_sum_le_activeWeightedFirstShiftedBoundAll
    (expandedTripleProduct_pos_of_reducedBaseMem
      (Finset.mem_filter.mp hq).1)

/-- Positive strict multiplication cutoffs are precisely half-open ceiling
intervals. -/
lemma positiveBelow_filter_mul_lt_eq_Ico_ceilDiv
    {A x : ℕ} (hA : 0 < A) :
    (positiveBelow x).filter (fun t ↦ A * t < x) =
      Finset.Ico 1 (x ⌈/⌉ A) := by
  ext t
  simp only [Finset.mem_filter, positiveBelow, Finset.mem_Ico]
  have hceil : t < x ⌈/⌉ A ↔ A * t < x := by
    simpa [Finset.mem_range] using
      (Prop3ShiftedMean448.mem_range_ceilDiv_iff_mul_lt
        (x := x) (m := t) hA)
  constructor
  · rintro ⟨⟨htPos, htx⟩, hprod⟩
    exact ⟨htPos, hceil.2 hprod⟩
  · rintro ⟨htPos, htceil⟩
    have hprod := hceil.1 htceil
    have honeA : 1 ≤ A := hA
    have htx : t < x := by
      calc
        t = 1 * t := by simp
        _ ≤ A * t := Nat.mul_le_mul_right t honeA
        _ < x := hprod
    exact ⟨⟨htPos, htx⟩, hprod⟩

lemma ceilDiv_le_div_add_one {x q : ℕ} (hq : 0 < q) :
    x ⌈/⌉ q ≤ x / q + 1 := by
  apply (ceilDiv_le_iff_le_mul hq).2
  have hmod : x % q ≤ q := (Nat.mod_lt x hq).le
  calc
    x = q * (x / q) + x % q := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod x q).symm
    _ ≤ q * (x / q) + q := Nat.add_le_add_left hmod _
    _ = q * (x / q + 1) := by ring

lemma cast_ceilDiv_le_two_mul_div {x q : ℕ}
    (hq : 0 < q) (hqx : q < x) :
    ((x ⌈/⌉ q : ℕ) : ℝ) ≤ 2 * (x : ℝ) / (q : ℝ) := by
  have hnat := ceilDiv_le_div_add_one (x := x) hq
  have hcast : ((x ⌈/⌉ q : ℕ) : ℝ) ≤ ((x / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  have hfloor : ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) :=
    Nat.cast_div_le
  have hratio : (1 : ℝ) < (x : ℝ) / (q : ℝ) := by
    rw [one_lt_div (by exact_mod_cast hq)]
    exact_mod_cast hqx
  calc
    ((x ⌈/⌉ q : ℕ) : ℝ) ≤ ((x / q : ℕ) : ℝ) + 1 := hcast
    _ ≤ (x : ℝ) / (q : ℝ) + 1 := by linarith
    _ ≤ 2 * ((x : ℝ) / (q : ℝ)) := by linarith
    _ = 2 * (x : ℝ) / (q : ℝ) := by ring

abbrev reducedFormalPairBaseCondition (k : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 < p.2 ∧ p.1 < 2 * p.2 ∧ p.2 < 2 * p.1 ∧
    2 ^ k ≤ p.1 ∧ p.1 < 2 ^ (k + 1)

lemma two_pow_two_k_le_pair_product {k : ℕ} {p : ℕ × ℕ}
    (hbase : reducedFormalPairBaseCondition k p) :
    (2 : ℝ) ^ (2 * k) ≤ (p.1 * p.2 : ℕ) := by
  have hnat : 2 ^ (2 * k) ≤ p.1 * p.2 := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hbase.2.2.2.1
      (hbase.2.2.2.1.trans hbase.1.le)
  exact_mod_cast hnat

def reducedFormalPairRegimeIndices (x k : ℕ) (regime : ScaleRegime) :
    Finset (ℕ × ℕ) :=
  ((positiveBelow x).product (positiveBelow x)).filter (fun p ↦
    reducedFormalPairBaseCondition k p ∧
      scaleRegime 2 (2 ^ k) (x ⌈/⌉ (p.1 * p.2)) = regime)

/-- The exact post-first-shift expression with `(d,d')` outside and the
active `t` cutoff inside. -/
noncomputable def reducedFormalPairTFirstShiftedContribution
    (x k : ℕ) (regime : ScaleRegime) : ℝ :=
  ∑ p ∈ reducedFormalPairRegimeIndices x k regime,
    Prop3WeightedT448.omegaWeight k p.1 *
      ∑ t ∈ Finset.Ico 1 (x ⌈/⌉ (p.1 * p.2)),
        Prop3WeightedT448.omegaWeight k t *
          concreteWeightedFirstShiftedBoundAll x (p, t)

/-- Exact transposition from reduced triples to the weighted `t` sum. -/
theorem naturalGrid_active_first_shifted_eq_pair_t
    (x k : ℕ) (regime : ScaleRegime) :
    (∑ q ∈ (reducedFormalExpandedBaseTriples x k).filter (fun q ↦
        scaleRegime 2 (2 ^ k) (x ⌈/⌉ (q.1.1 * q.1.2)) = regime),
      ((1 : ℝ) / 2) ^
          NaturalGridConcentration448.omegaAtLogScale (q.1.1 * q.2) k *
        activeConcreteWeightedFirstShiftedBoundAll x q) =
      reducedFormalPairTFirstShiftedContribution x k regime := by
  classical
  unfold reducedFormalExpandedBaseTriples positiveTriplesBelow
  rw [Finset.filter_filter]
  conv_lhs => rw [Finset.sum_filter]
  let P := (positiveBelow x).product (positiveBelow x)
  let f : (((ℕ × ℕ) × ℕ)) → ℝ := fun a ↦
    if reducedFormalExpandedBaseCondition k a ∧
        scaleRegime 2 (2 ^ k) (x ⌈/⌉ (a.1.1 * a.1.2)) = regime then
      ((1 : ℝ) / 2) ^
          NaturalGridConcentration448.omegaAtLogScale (a.1.1 * a.2) k *
        activeConcreteWeightedFirstShiftedBoundAll x a
    else 0
  change (∑ a ∈ P ×ˢ positiveBelow x, f a) = _
  rw [Finset.sum_product P (positiveBelow x) f]
  dsimp only [P, f]
  unfold reducedFormalPairTFirstShiftedContribution
    reducedFormalPairRegimeIndices
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hdPos : 0 < p.1 :=
    (Finset.mem_Ico.mp (Finset.mem_product.mp hp).1).1
  have hd'Pos : 0 < p.2 :=
    (Finset.mem_Ico.mp (Finset.mem_product.mp hp).2).1
  have hApos : 0 < p.1 * p.2 := Nat.mul_pos hdPos hd'Pos
  by_cases hbase : reducedFormalPairBaseCondition k p
  · by_cases hreg :
        scaleRegime 2 (2 ^ k) (x ⌈/⌉ (p.1 * p.2)) = regime
    · rw [if_pos ⟨hbase, hreg⟩]
      have hcond (t : ℕ) :
          reducedFormalExpandedBaseCondition k (p, t) ∧
            scaleRegime 2 (2 ^ k) (x ⌈/⌉ (p.1 * p.2)) = regime :=
        ⟨hbase, hreg⟩
      simp_rw [if_pos (hcond _)]
      rw [Finset.mul_sum]
      simp_rw [activeConcreteWeightedFirstShiftedBoundAll, mul_ite,
        mul_zero]
      rw [← Finset.sum_filter]
      change (∑ t ∈ (positiveBelow x).filter
          (fun t ↦ p.1 * p.2 * t < x),
        ((1 : ℝ) / 2) ^
            NaturalGridConcentration448.omegaAtLogScale (p.1 * t) k *
          concreteWeightedFirstShiftedBoundAll x (p, t)) = _
      rw [positiveBelow_filter_mul_lt_eq_Ico_ceilDiv hApos]
      apply Finset.sum_congr rfl
      intro t ht
      have htPos := (Finset.mem_Ico.mp ht).1
      rw [naturalGrid_half_weight_eq_omegaWeight,
        Prop3WeightedT448.omegaWeight_mul hdPos.ne'
          (show t ≠ 0 by omega)]
      ring
    · rw [if_neg]
      · apply Finset.sum_eq_zero
        intro t ht
        rw [if_neg]
        intro h
        exact hreg h.2
      · intro h
        exact hreg h.2
  · rw [if_neg]
    · apply Finset.sum_eq_zero
      intro t ht
      rw [if_neg]
      intro h
      exact hbase h.1
    · intro h
      exact hbase h.1

/-- Checked reduction of either nonempty analytic regime to its literal
pair/weighted-`t` convolution. -/
theorem naturalGrid_reduced_regime_le_pair_t
    (x k : ℕ) (regime : ScaleRegime) :
    reducedFormalExpandedScaleRegimeContribution
        NaturalGridConcentration448.omegaAtLogScale x k regime ≤
      reducedFormalPairTFirstShiftedContribution x k regime := by
  calc
    reducedFormalExpandedScaleRegimeContribution
        NaturalGridConcentration448.omegaAtLogScale x k regime ≤
      ∑ q ∈ (reducedFormalExpandedBaseTriples x k).filter (fun q ↦
          scaleRegime 2 (2 ^ k) (x ⌈/⌉ (q.1.1 * q.1.2)) = regime),
        ((1 : ℝ) / 2) ^
            NaturalGridConcentration448.omegaAtLogScale (q.1.1 * q.2) k *
          activeConcreteWeightedFirstShiftedBoundAll x q :=
      reducedFormalExpandedScaleRegimeContribution_le_active_first_shifted
        NaturalGridConcentration448.omegaAtLogScale x k regime
    _ = reducedFormalPairTFirstShiftedContribution x k regime :=
      naturalGrid_active_first_shifted_eq_pair_t x k regime

/-- Cartesian presentation of the exact formal close-pair range used by
the third mean-value estimate. -/
def formalClosePairIndices (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).product
      (Finset.Icc 1 (2 ^ (k + 2)))).filter (fun p ↦
    p.2 ≠ p.1 ∧ p.1 < 2 * p.2 ∧ p.2 < 2 * p.1)

noncomputable def formalClosePairCartesianMean
    (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ formalClosePairIndices k,
    Prop3WeightedT448.omegaWeight k p.1 * w (p.1 * p.2)

lemma formalClosePairCartesianMean_eq
    (w : ℕ → ℝ) (k : ℕ) :
    formalClosePairCartesianMean w k =
      Prop3ClosePair448.formalDyadicClosePairMean w k := by
  classical
  unfold formalClosePairCartesianMean formalClosePairIndices
    Prop3ClosePair448.formalDyadicClosePairMean
  rw [Finset.sum_filter]
  let D := Finset.Ico (2 ^ k) (2 ^ (k + 1))
  let E := Finset.Icc 1 (2 ^ (k + 2))
  let f : ℕ × ℕ → ℝ := fun p ↦
    if p.2 ≠ p.1 ∧ p.1 < 2 * p.2 ∧ p.2 < 2 * p.1 then
      Prop3WeightedT448.omegaWeight k p.1 * w (p.1 * p.2)
    else 0
  change (∑ p ∈ D ×ˢ E, f p) = _
  rw [Finset.sum_product D E f]
  dsimp only [D, E, f]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d' hd'
  by_cases hclose : d' ≠ d ∧ d < 2 * d' ∧ d' < 2 * d
  · rw [if_pos hclose, if_pos hclose]
    rw [Prop3ClosePair448.halfTruncatedOmegaWeight_two_pow]
  · rw [if_neg hclose, if_neg hclose]

lemma reducedFormalPairRegimeIndices_subset_formalClosePairIndices
    {x k : ℕ} {regime : ScaleRegime} :
    reducedFormalPairRegimeIndices x k regime ⊆ formalClosePairIndices k := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hprange, hcond⟩
  rcases hcond with ⟨hbase, hreg⟩
  rcases hbase with ⟨hdd', hforward, hbackward, hdlower, hdupper⟩
  rcases Finset.mem_product.mp hprange with ⟨hd, hd'⟩
  have hd'Pos := (Finset.mem_Ico.mp hd').1
  have hd'Upper : p.2 ≤ 2 ^ (k + 2) := by
    have htwo : 2 * p.1 ≤ 2 * (2 ^ (k + 1) - 1) := by omega
    have hpstep : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      omega
    omega
  rw [formalClosePairIndices, Finset.mem_filter]
  exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hdlower, hdupper⟩,
        Finset.mem_Icc.mpr ⟨hd'Pos, hd'Upper⟩⟩,
    ⟨Nat.ne_of_gt hdd', hforward, hbackward⟩⟩

/-- Every restricted residual regime is dominated by the full formal
close-pair mean for a nonnegative outer weight. -/
theorem reducedFormalPairRegimeWeightSum_le_formalClosePairMean
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (x k : ℕ) (regime : ScaleRegime) :
    (∑ p ∈ reducedFormalPairRegimeIndices x k regime,
      Prop3WeightedT448.omegaWeight k p.1 * w (p.1 * p.2)) ≤
      Prop3ClosePair448.formalDyadicClosePairMean w k := by
  rw [← formalClosePairCartesianMean_eq]
  unfold formalClosePairCartesianMean
  apply Finset.sum_le_sum_of_subset_of_nonneg
    reducedFormalPairRegimeIndices_subset_formalClosePairIndices
  intro p hp hnot
  exact mul_nonneg (Prop3WeightedT448.omegaWeight_nonneg k p.1)
    (hw _)

/-- Generic outer assembly: a uniform pointwise bound for the inner
`t`-convolution is summed by the formal close-pair mean. -/
theorem reducedFormalPairInnerSum_le_closePairMean
    (inner : ℕ × ℕ → ℝ) (w : ℕ → ℝ) (F : ℝ)
    (hF : 0 ≤ F) (hw : ∀ n, 0 ≤ w n)
    (x k : ℕ) (regime : ScaleRegime)
    (hinner : ∀ p ∈ reducedFormalPairRegimeIndices x k regime,
      inner p ≤ F * w (p.1 * p.2)) :
    (∑ p ∈ reducedFormalPairRegimeIndices x k regime,
      Prop3WeightedT448.omegaWeight k p.1 * inner p) ≤
      F * Prop3ClosePair448.formalDyadicClosePairMean w k := by
  calc
    (∑ p ∈ reducedFormalPairRegimeIndices x k regime,
        Prop3WeightedT448.omegaWeight k p.1 * inner p) ≤
      ∑ p ∈ reducedFormalPairRegimeIndices x k regime,
        Prop3WeightedT448.omegaWeight k p.1 *
          (F * w (p.1 * p.2)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hinner p hp)
        (Prop3WeightedT448.omegaWeight_nonneg k p.1)
    _ = F * ∑ p ∈ reducedFormalPairRegimeIndices x k regime,
        Prop3WeightedT448.omegaWeight k p.1 * w (p.1 * p.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ F * Prop3ClosePair448.formalDyadicClosePairMean w k :=
      mul_le_mul_of_nonneg_left
        (reducedFormalPairRegimeWeightSum_le_formalClosePairMean
          w hw x k regime) hF

theorem normalizedReducedFormalExpandedScaleMoment_sum_eq_three_regimes
    (omegaAtLogScale : ℕ → ℕ → ℕ) (x k : ℕ) :
    (∑ n ∈ positiveBelow x,
      normalizedReducedFormalExpandedScaleMoment omegaAtLogScale n k) =
      reducedFormalExpandedScaleRegimeContribution omegaAtLogScale x k .long +
      reducedFormalExpandedScaleRegimeContribution omegaAtLogScale x k .middle +
      reducedFormalExpandedScaleRegimeContribution omegaAtLogScale x k .short := by
  rw [normalizedReducedFormalExpandedScaleMoment_sum_reindex]
  exact sum_eq_regimeContributions
    (reducedFormalExpandedFactorIndices x k) 2 (2 ^ k)
    (reducedFormalExpandedScaleResidualLength x)
    (reducedFormalExpandedFactorWeight omegaAtLogScale k)

theorem normalizedReducedFormalExpandedScaleMoment_one_scale_bound
    (omegaAtLogScale : ℕ → ℕ → ℕ) (C : ℝ) (x k : ℕ)
    (hLong : reducedFormalExpandedScaleRegimeContribution
      omegaAtLogScale x k .long ≤ specializedOneScaleCommon C x k *
        (k : ℝ) ^ (-(1 : ℝ) / 4))
    (hMiddle : reducedFormalExpandedScaleRegimeContribution
      omegaAtLogScale x k .middle ≤ specializedOneScaleCommon C x k *
        (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4))
    (hShort : reducedFormalExpandedScaleRegimeContribution
      omegaAtLogScale x k .short ≤ specializedOneScaleCommon C x k *
        ((Real.log 2) ^ ((1 : ℝ) / 4) *
          (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 2))) :
    (∑ n ∈ positiveBelow x,
      normalizedReducedFormalExpandedScaleMoment omegaAtLogScale n k) ≤
      C * (x : ℝ) * (Real.log 2) ^ (-(1 : ℝ) / 2) *
        (k : ℝ) ^ (-(5 : ℝ) / 4) *
          ((k : ℝ) ^ (-(1 : ℝ) / 4) +
            (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) +
            (Real.log 2) ^ ((1 : ℝ) / 4) *
              (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 2)) := by
  rw [normalizedReducedFormalExpandedScaleMoment_sum_eq_three_regimes]
  calc
    reducedFormalExpandedScaleRegimeContribution omegaAtLogScale x k .long +
          reducedFormalExpandedScaleRegimeContribution omegaAtLogScale x k .middle +
          reducedFormalExpandedScaleRegimeContribution omegaAtLogScale x k .short ≤
        specializedOneScaleCommon C x k * (k : ℝ) ^ (-(1 : ℝ) / 4) +
          specializedOneScaleCommon C x k *
            (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) +
          specializedOneScaleCommon C x k *
            ((Real.log 2) ^ ((1 : ℝ) / 4) *
              (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 2)) :=
      add_le_add (add_le_add hLong hMiddle) hShort
    _ = C * (x : ℝ) * (Real.log 2) ^ (-(1 : ℝ) / 2) *
          (k : ℝ) ^ (-(5 : ℝ) / 4) *
            ((k : ℝ) ^ (-(1 : ℝ) / 4) +
              (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) +
              (Real.log 2) ^ ((1 : ℝ) / 4) *
                (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 2)) := by
      simp only [specializedOneScaleCommon]
      ring

/-- The authoritative one-scale assembly needs only the long and middle
estimates: the short residual regime is empty. -/
theorem normalizedReducedFormalExpandedScaleMoment_one_scale_bound_two_regimes
    (omegaAtLogScale : ℕ → ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (x k : ℕ) (hL : 0 ≤ specializedOneScaleLog x k)
    (hLong : reducedFormalExpandedScaleRegimeContribution
      omegaAtLogScale x k .long ≤ specializedOneScaleCommon C x k *
        (k : ℝ) ^ (-(1 : ℝ) / 4))
    (hMiddle : reducedFormalExpandedScaleRegimeContribution
      omegaAtLogScale x k .middle ≤ specializedOneScaleCommon C x k *
        (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4)) :
    (∑ n ∈ positiveBelow x,
      normalizedReducedFormalExpandedScaleMoment omegaAtLogScale n k) ≤
      C * (x : ℝ) * (Real.log 2) ^ (-(1 : ℝ) / 2) *
        (k : ℝ) ^ (-(5 : ℝ) / 4) *
          ((k : ℝ) ^ (-(1 : ℝ) / 4) +
            (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) +
            (Real.log 2) ^ ((1 : ℝ) / 4) *
              (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 2)) := by
  apply normalizedReducedFormalExpandedScaleMoment_one_scale_bound
    omegaAtLogScale C x k hLong hMiddle
  rw [reducedFormalExpandedScaleRegimeContribution_short_eq_zero]
  have hcommon : 0 ≤ specializedOneScaleCommon C x k := by
    unfold specializedOneScaleCommon
    positivity
  exact mul_nonneg hcommon
    (mul_nonneg
      (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
      (Real.rpow_nonneg hL _))

/-! ### Natural-grid Proposition 2 consumer -/

/-- The exact close-pair term appearing in the finite Cauchy package. -/
noncomputable def naturalGridSelectedPairTerm (K n : ℕ) : ℝ :=
  (5 / 2 : ℝ) *
    (Erdos448.selectedDyadicUnorderedPairCount
      (NaturalGridConcentration448.naturalGridSelectedDivisors K n) : ℝ) /
    (n.divisors.card : ℝ)

lemma naturalGrid_reducedFormalBinWeightProperty {K : ℕ} (hK : 0 < K) :
    ReducedFormalBinWeightProperty
      (NaturalGridConcentration448.naturalGridGood K)
      NaturalGridConcentration448.omegaAtLogScale
      (NaturalGridConcentration448.naturalGridWeightConstant K) := by
  intro d k hgood hk hkd
  simpa [formalScaleCoefficient,
    NaturalGridConcentration448.naturalGridWeight] using
    (NaturalGridConcentration448.one_le_naturalGridWeight_of_good
      hK hk hkd hgood)

/-- Converting `n < x` to the exact common reduced-scale cutoff. -/
lemma log_four_le_sqrtScaleCutoff {n x : ℕ}
    (hnPos : 0 < n) (hnLt : n < x) :
    Nat.log 4 n ≤ sqrtScaleCutoff x := by
  have hpowN : 4 ^ Nat.log 4 n ≤ n :=
    Nat.pow_log_le_self 4 hnPos.ne'
  have hnPred : n ≤ x - 1 := by omega
  have hpowPred : 2 ^ (2 * Nat.log 4 n) ≤ x - 1 := by
    rw [← four_pow_eq_two_pow_two_mul]
    exact hpowN.trans hnPred
  have hlog : 2 * Nat.log 4 n ≤ Nat.log 2 (x - 1) :=
    Nat.le_log_of_pow_le (by omega) hpowPred
  unfold sqrtScaleCutoff
  omega

lemma Icc_one_log_four_subset_sqrtScaleCutoff {n x : ℕ}
    (hnPos : 0 < n) (hnLt : n < x) :
    Finset.Icc 1 (Nat.log 4 n) ⊆
      Finset.Icc 1 (sqrtScaleCutoff x) := by
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  exact Finset.mem_Icc.mpr
    ⟨hk'.1, hk'.2.trans (log_four_le_sqrtScaleCutoff hnPos hnLt)⟩

/-- The moving logarithm in Proposition 3 dominates the reflected distance
to the final square-root scale cutoff. -/
lemma specializedOneScaleLog_lower_bound
    {x k : ℕ} (hx : 3 ≤ x)
    (hk : k ∈ Finset.Icc 1 (sqrtScaleCutoff x)) :
    Real.log 2 * (sqrtScaleCutoff x + 1 - k : ℕ) ≤
      specializedOneScaleLog x k := by
  let M := sqrtScaleCutoff x
  have hM : 2 * M ≤ Nat.log 2 (x - 1) := by
    dsimp [M, sqrtScaleCutoff]
    omega
  have hxPred : x - 1 ≠ 0 := by omega
  have hpow : 2 ^ (2 * M) ≤ x - 1 := by
    exact (Nat.pow_le_pow_right (by omega) hM).trans
      (Nat.pow_log_le_self 2 hxPred)
  have hpowX : 2 ^ (2 * M) ≤ x := hpow.trans (by omega)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogLower : ((2 * M : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (x : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hpowX
  have hL : specializedOneScaleLog x k =
      Real.log (x : ℝ) + (2 - 2 * (k : ℝ)) * Real.log 2 := by
    unfold specializedOneScaleLog
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow (by norm_num)]
    ring
  have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
  have hcastSub : ((M + 1 - k : ℕ) : ℝ) = (M : ℝ) + 1 - k := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hL, show sqrtScaleCutoff x = M by rfl, hcastSub]
  push_cast at hlogLower
  have hgap : 0 ≤ ((M : ℝ) + 1 - k) * Real.log 2 := by
    have hkMR : (k : ℝ) ≤ (M : ℝ) + 1 := by
      exact_mod_cast (show k ≤ M + 1 by omega)
    apply mul_nonneg
    · linarith
    · exact hlog2.le
  nlinarith

/-- Pointwise Proposition 2, enlarged to the common square-root cutoff for
all `n < x`. -/
theorem naturalGridSelectedPairTerm_le_common_scale_sum
    {K x n : ℕ} (hK : 0 < K) (hn : n ∈ positiveBelow x) :
    naturalGridSelectedPairTerm K n ≤
      (5 / 2 : ℝ) *
        NaturalGridConcentration448.naturalGridWeightConstant K *
        ∑ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
          (k : ℝ) ^ (2 / 5 : ℝ) *
            normalizedReducedFormalExpandedScaleMoment
              NaturalGridConcentration448.omegaAtLogScale n k := by
  classical
  let D := NaturalGridConcentration448.naturalGridSelectedDivisors K n
  have hnPos : 0 < n := (Finset.mem_Ico.mp hn).1
  have hnLt : n < x := (Finset.mem_Ico.mp hn).2
  have hD : D ⊆ n.divisors :=
    NaturalGridConcentration448.naturalGridSelectedDivisors_subset K n
  have hselected : ∀ d ∈ D,
      NaturalGridConcentration448.naturalGridGood K d := by
    intro d hd
    exact (Finset.mem_filter.mp hd).2
  have hProp2 :=
    five_halves_normalizedSelectedPairs_le_reducedScaleIccSum
      hnPos.ne' hD (NaturalGridConcentration448.naturalGridGood K)
      hselected NaturalGridConcentration448.omegaAtLogScale
      (NaturalGridConcentration448.naturalGridWeightConstant K)
      (NaturalGridConcentration448.naturalGridWeightConstant_pos K).le
      (naturalGrid_reducedFormalBinWeightProperty hK)
  have hsub := Icc_one_log_four_subset_sqrtScaleCutoff hnPos hnLt
  have htermNonneg : ∀ k : ℕ,
      0 ≤ (5 / 2 : ℝ) *
        NaturalGridConcentration448.naturalGridWeightConstant K *
        (k : ℝ) ^ (2 / 5 : ℝ) *
          normalizedReducedFormalExpandedScaleMoment
            NaturalGridConcentration448.omegaAtLogScale n k := by
    intro k
    apply mul_nonneg
    · apply mul_nonneg
      · exact mul_nonneg (by norm_num)
          (NaturalGridConcentration448.naturalGridWeightConstant_pos K).le
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · unfold normalizedReducedFormalExpandedScaleMoment
        reducedFormalExpandedScaleMass
      exact div_nonneg (by positivity) (Nat.cast_nonneg _)
  change (5 / 2 : ℝ) *
      (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) /
        (n.divisors.card : ℝ) ≤ _
  calc
    (5 / 2 : ℝ) *
          (Erdos448.selectedDyadicUnorderedPairCount D : ℝ) /
            (n.divisors.card : ℝ) ≤
        (5 / 2 : ℝ) *
          (∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
            formalScaleCoefficient
                (NaturalGridConcentration448.naturalGridWeightConstant K) k *
              reducedFormalExpandedScaleMass
                NaturalGridConcentration448.omegaAtLogScale n k) /
            (n.divisors.card : ℝ) := hProp2
    _ = ∑ k ∈ Finset.Icc 1 (Nat.log 4 n),
          (5 / 2 : ℝ) *
            NaturalGridConcentration448.naturalGridWeightConstant K *
            (k : ℝ) ^ (2 / 5 : ℝ) *
              normalizedReducedFormalExpandedScaleMoment
                NaturalGridConcentration448.omegaAtLogScale n k := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      unfold formalScaleCoefficient
        normalizedReducedFormalExpandedScaleMoment
      ring
    _ ≤ ∑ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
          (5 / 2 : ℝ) *
            NaturalGridConcentration448.naturalGridWeightConstant K *
            (k : ℝ) ^ (2 / 5 : ℝ) *
              normalizedReducedFormalExpandedScaleMoment
                NaturalGridConcentration448.omegaAtLogScale n k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro k hk hnot
      exact htermNonneg k
    _ = (5 / 2 : ℝ) *
        NaturalGridConcentration448.naturalGridWeightConstant K *
        ∑ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
          (k : ℝ) ^ (2 / 5 : ℝ) *
            normalizedReducedFormalExpandedScaleMoment
              NaturalGridConcentration448.omegaAtLogScale n k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- Aggregated finite Proposition 2 with one common scale interval, ready
for Proposition 4. -/
theorem naturalGridSelectedPair_firstMoment_le_common_scale_sum
    {K x : ℕ} (hK : 0 < K) (hx : 0 < x) :
    (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤
      ((5 / 2 : ℝ) *
        NaturalGridConcentration448.naturalGridWeightConstant K) *
        ∑ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
          (k : ℝ) ^ (2 / 5 : ℝ) *
            (∑ n ∈ positiveBelow x,
              normalizedReducedFormalExpandedScaleMoment
                NaturalGridConcentration448.omegaAtLogScale n k) := by
  classical
  have hrange : Finset.range x = insert 0 (positiveBelow x) := by
    ext n
    simp [positiveBelow]
    omega
  rw [hrange, Finset.sum_insert (by simp [positiveBelow])]
  have hzero : naturalGridSelectedPairTerm K 0 = 0 := by
    simp [naturalGridSelectedPairTerm,
      NaturalGridConcentration448.naturalGridSelectedDivisors]
  rw [hzero, zero_add]
  calc
    (∑ n ∈ positiveBelow x, naturalGridSelectedPairTerm K n) ≤
        ∑ n ∈ positiveBelow x,
          ((5 / 2 : ℝ) *
            NaturalGridConcentration448.naturalGridWeightConstant K *
            ∑ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
              (k : ℝ) ^ (2 / 5 : ℝ) *
                normalizedReducedFormalExpandedScaleMoment
                  NaturalGridConcentration448.omegaAtLogScale n k) := by
      exact Finset.sum_le_sum fun n hn ↦
        naturalGridSelectedPairTerm_le_common_scale_sum hK hn
    _ = ((5 / 2 : ℝ) *
          NaturalGridConcentration448.naturalGridWeightConstant K) *
        ∑ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
          (k : ℝ) ^ (2 / 5 : ℝ) *
            (∑ n ∈ positiveBelow x,
              normalizedReducedFormalExpandedScaleMoment
                NaturalGridConcentration448.omegaAtLogScale n k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The explicit fixed-`K` constant obtained after feeding the common-scale
Proposition 2 bound and the specialized one-scale estimate into Proposition
4. -/
noncomputable def naturalGridProp4Constant (K : ℕ) (C₀ : ℝ) : ℝ :=
  Erdos448.prop4SummationConstant
    ((2 / 5 : ℝ) + (-(5 : ℝ) / 4)) (-(1 : ℝ) / 4)
    (Real.log 2) ((Real.log 2) ^ ((1 : ℝ) / 4))
    (((5 / 2 : ℝ) *
        NaturalGridConcentration448.naturalGridWeightConstant K) *
      (C₀ * (Real.log 2) ^ (-(1 : ℝ) / 2)))

lemma naturalGridProp4Constant_nonneg (K : ℕ) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) : 0 ≤ naturalGridProp4Constant K C₀ := by
  unfold naturalGridProp4Constant
  apply Erdos448.prop4SummationConstant_nonneg
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  · exact Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  · exact mul_nonneg
      (mul_nonneg (by norm_num)
        (NaturalGridConcentration448.naturalGridWeightConstant_pos K).le)
      (mul_nonneg hC₀
        (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _))

/-- Complete finite Proposition-4 consumer.  Its only hypothesis is the
specialized one-scale analytic estimate on the authoritative reduced mass;
the selector, normalization, common cutoff, moving-log lower bound, and
all exponent arithmetic are discharged here. -/
theorem naturalGridSelectedPair_firstMoment_le_of_one_scale
    {K x : ℕ} (hK : 0 < K) (hx : 3 ≤ x) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hOneScale : ∀ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
      (∑ n ∈ positiveBelow x,
        normalizedReducedFormalExpandedScaleMoment
          NaturalGridConcentration448.omegaAtLogScale n k) ≤
        C₀ * (x : ℝ) * (Real.log 2) ^ (-(1 : ℝ) / 2) *
          (k : ℝ) ^ (-(5 : ℝ) / 4) *
            ((k : ℝ) ^ (-(1 : ℝ) / 4) +
              (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) +
              (Real.log 2) ^ ((1 : ℝ) / 4) *
                (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 2))) :
    (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤
      naturalGridProp4Constant K C₀ * (x : ℝ) := by
  let A : ℝ := (5 / 2 : ℝ) *
    NaturalGridConcentration448.naturalGridWeightConstant K
  let B : ℝ := C₀ * (Real.log 2) ^ (-(1 : ℝ) / 2)
  let C : ℝ := (Real.log 2) ^ ((1 : ℝ) / 4)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by norm_num)
      (NaturalGridConcentration448.naturalGridWeightConstant_pos K).le
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hC₀ (Real.rpow_nonneg hlog2.le _)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Real.rpow_nonneg hlog2.le _
  have hProp2 :
      (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤
        A * ∑ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
          (k : ℝ) ^ (2 / 5 : ℝ) *
            (∑ n ∈ positiveBelow x,
              normalizedReducedFormalExpandedScaleMoment
                NaturalGridConcentration448.omegaAtLogScale n k) := by
    simpa only [A] using
      naturalGridSelectedPair_firstMoment_le_common_scale_sum hK
        (by omega : 0 < x)
  have hProp3 : ∀ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
      (∑ n ∈ positiveBelow x,
        normalizedReducedFormalExpandedScaleMoment
          NaturalGridConcentration448.omegaAtLogScale n k) ≤
        B * (x : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 4) *
          ((k : ℝ) ^ (-(1 : ℝ) / 4) +
            (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) +
            C * (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 2)) := by
    intro k hk
    convert hOneScale k hk using 1 <;> dsimp [B, C] <;> ring
  have hfinal := Erdos448.prop4_of_prop2_prop3_at
    (c := (2 / 5 : ℝ)) (q := (-(5 : ℝ) / 4))
    (b := (-(1 : ℝ) / 4)) (δ := Real.log 2)
    (C := C) (A := A) (B := B)
    (by norm_num : (2 / 5 : ℝ) + (-(5 : ℝ) / 4) < 0)
    (by norm_num : (-(1 : ℝ) / 4) < 0)
    (by norm_num :
      ((2 / 5 : ℝ) + (-(5 : ℝ) / 4)) + (-(1 : ℝ) / 4) < -1)
    (by norm_num :
      ((2 / 5 : ℝ) + (-(5 : ℝ) / 4)) - 1 / 2 < -1)
    hlog2 hC hA hB
    (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n)
    (fun k ↦ ∑ n ∈ positiveBelow x,
      normalizedReducedFormalExpandedScaleMoment
        NaturalGridConcentration448.omegaAtLogScale n k)
    (specializedOneScaleLog x) (sqrtScaleCutoff x) x
    (fun k hk ↦ specializedOneScaleLog_lower_bound hx hk)
    hProp2 hProp3
  simpa [naturalGridProp4Constant, A, B, C] using hfinal

/-- Final finite Prop2--Prop4 consumer with only the two nonempty analytic
regimes. -/
theorem naturalGridSelectedPair_firstMoment_le_of_two_regimes
    {K x : ℕ} (hK : 0 < K) (hx : 3 ≤ x) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hLong : ∀ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
      reducedFormalExpandedScaleRegimeContribution
        NaturalGridConcentration448.omegaAtLogScale x k .long ≤
          specializedOneScaleCommon C₀ x k *
            (k : ℝ) ^ (-(1 : ℝ) / 4))
    (hMiddle : ∀ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
      reducedFormalExpandedScaleRegimeContribution
        NaturalGridConcentration448.omegaAtLogScale x k .middle ≤
          specializedOneScaleCommon C₀ x k *
            (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4)) :
    (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤
      naturalGridProp4Constant K C₀ * (x : ℝ) := by
  apply naturalGridSelectedPair_firstMoment_le_of_one_scale hK hx hC₀
  intro k hk
  have hLlower := specializedOneScaleLog_lower_bound hx hk
  have hL : 0 ≤ specializedOneScaleLog x k := by
    have hleft : 0 ≤ Real.log 2 *
        (sqrtScaleCutoff x + 1 - k : ℕ) := by positivity
    exact hleft.trans hLlower
  exact normalizedReducedFormalExpandedScaleMoment_one_scale_bound_two_regimes
    NaturalGridConcentration448.omegaAtLogScale hC₀ x k hL
    (hLong k hk) (hMiddle k hk)

/-- Direct consumer for the concrete post-first-shift pair/`t` sums. -/
theorem naturalGridSelectedPair_firstMoment_le_of_pair_t
    {K x : ℕ} (hK : 0 < K) (hx : 3 ≤ x) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hLong : ∀ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
      reducedFormalPairTFirstShiftedContribution x k .long ≤
        specializedOneScaleCommon C₀ x k *
          (k : ℝ) ^ (-(1 : ℝ) / 4))
    (hMiddle : ∀ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
      reducedFormalPairTFirstShiftedContribution x k .middle ≤
        specializedOneScaleCommon C₀ x k *
          (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4)) :
    (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤
      naturalGridProp4Constant K C₀ * (x : ℝ) := by
  apply naturalGridSelectedPair_firstMoment_le_of_two_regimes hK hx hC₀
  · intro k hk
    exact (naturalGrid_reduced_regime_le_pair_t x k .long).trans
      (hLong k hk)
  · intro k hk
    exact (naturalGrid_reduced_regime_le_pair_t x k .middle).trans
      (hMiddle k hk)

theorem naturalGridSelectedPair_eventually_linear_of_pair_t
    {K : ℕ} (hK : 0 < K) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hAnalytic : ∀ᶠ x : ℕ in Filter.atTop,
      3 ≤ x ∧
      (∀ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
        reducedFormalPairTFirstShiftedContribution x k .long ≤
          specializedOneScaleCommon C₀ x k *
            (k : ℝ) ^ (-(1 : ℝ) / 4)) ∧
      (∀ k ∈ Finset.Icc 1 (sqrtScaleCutoff x),
        reducedFormalPairTFirstShiftedContribution x k .middle ≤
          specializedOneScaleCommon C₀ x k *
            (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in Filter.atTop,
      (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤
        C * (x : ℝ) := by
  refine ⟨naturalGridProp4Constant K C₀,
    naturalGridProp4Constant_nonneg K hC₀, ?_⟩
  filter_upwards [hAnalytic] with x hx
  exact naturalGridSelectedPair_firstMoment_le_of_pair_t
    hK hx.1 hC₀ hx.2.1 hx.2.2

/-! ### Unconditional analytic discharge -/

lemma concreteWeightedFirstShiftedBoundAll_eq_cutoff
    (x : ℕ) (p : ℕ × ℕ) (t : ℕ) :
    concreteWeightedFirstShiftedBoundAll x (p, t) =
      FirstShiftedSmall448.weightedFirstShiftedBoundAll x
        ((p.1 * p.2) * t) := by
  rfl

lemma reducedFormalPair_product_pos {x k : ℕ} {regime : ScaleRegime}
    {p : ℕ × ℕ} (hp : p ∈ reducedFormalPairRegimeIndices x k regime) :
    0 < p.1 * p.2 := by
  have hpRange := (Finset.mem_filter.mp hp).1
  rcases Finset.mem_product.mp hpRange with ⟨hd, hd'⟩
  exact Nat.mul_pos (Finset.mem_Ico.mp hd).1 (Finset.mem_Ico.mp hd').1

lemma reducedFormalPair_product_lt_two_pow {x k : ℕ}
    {regime : ScaleRegime} {p : ℕ × ℕ}
    (hp : p ∈ reducedFormalPairRegimeIndices x k regime) :
    p.1 * p.2 < 2 ^ (2 * k + 3) := by
  have hbase := (Finset.mem_filter.mp hp).2.1
  have hd'Pos : 0 < p.2 := by omega
  have hpowPos : 0 < 2 ^ (k + 1) := by positivity
  have hd'Upper : p.2 < 2 ^ (k + 2) := by
    calc
      p.2 < 2 * p.1 := hbase.2.2.1
      _ < 2 * 2 ^ (k + 1) :=
        Nat.mul_lt_mul_of_pos_left hbase.2.2.2.2 (by omega)
      _ = 2 ^ (k + 2) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
        omega
  calc
    p.1 * p.2 < 2 ^ (k + 1) * p.2 :=
      Nat.mul_lt_mul_of_pos_right hbase.2.2.2.2 hd'Pos
    _ < 2 ^ (k + 1) * 2 ^ (k + 2) :=
      Nat.mul_lt_mul_of_pos_left hd'Upper hpowPos
    _ = 2 ^ (2 * k + 3) := by
      rw [← pow_add]
      congr 1
      omega

lemma ceilDiv_base_lt_of_two_le {x q z : ℕ} (hq : 0 < q)
    (hzEq : z = x ⌈/⌉ q) (hz : 2 ≤ z) : q < x := by
  by_contra hnot
  have hxq : x ≤ q := Nat.le_of_not_gt hnot
  have hceil : x ⌈/⌉ q ≤ 1 := by
    rw [ceilDiv_le_iff_le_mul hq]
    simpa using hxq
  omega

/-- The logarithmic scale in Proposition 3 is at most six times the number
of residual dyadic shells.  The harmless factor six absorbs both the
close-pair width and the five endpoint powers of two. -/
lemma specializedOneScaleLog_le_six_shellHeight
    {x k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ reducedFormalPairRegimeIndices x k .middle) :
    specializedOneScaleLog x k ≤
      6 * (Prop3CutoffShell448.shellHeight
        (x ⌈/⌉ (p.1 * p.2)) : ℝ) := by
  let q := p.1 * p.2
  let z := x ⌈/⌉ q
  let J := Prop3CutoffShell448.shellHeight z
  have hq : 0 < q := reducedFormalPair_product_pos hp
  have hreg := (Finset.mem_filter.mp hp).2.2
  have hz : 2 ≤ z := by
    rw [scaleRegime_eq_middle_iff] at hreg
    exact hreg.1
  have hqUpper : q < 2 ^ (2 * k + 3) :=
    reducedFormalPair_product_lt_two_pow hp
  have hxqz : x ≤ q * z := by
    dsimp [z]
    exact (ceilDiv_le_iff_le_mul hq).1 le_rfl
  have hzPow : z ≤ 2 ^ J := by
    dsimp [J]
    exact Prop3CutoffShell448.le_pow_shellHeight hz
  have hqzPow : q * z < 2 ^ (2 * k + 3 + J) := by
    calc
      q * z < 2 ^ (2 * k + 3) * z :=
        Nat.mul_lt_mul_of_pos_right hqUpper (by omega)
      _ ≤ 2 ^ (2 * k + 3) * 2 ^ J :=
        Nat.mul_le_mul_left _ hzPow
      _ = 2 ^ (2 * k + 3 + J) := by rw [← pow_add]
  have hxPow : x ≤ 2 ^ (2 * k + 3 + J) := hxqz.trans hqzPow.le
  have hxPos : 0 < x := by
    have hqx : q < x := ceilDiv_base_lt_of_two_le hq rfl hz
    omega
  have hlogX : Real.log (x : ℝ) ≤
      ((2 * k + 3 + J : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hxPow
  have hL : specializedOneScaleLog x k =
      Real.log (x : ℝ) + (2 - 2 * (k : ℝ)) * Real.log 2 := by
    unfold specializedOneScaleLog
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow (by norm_num)]
    ring
  have hlogTwoLe : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hJ : 1 ≤ J := Prop3CutoffShell448.one_le_shellHeight
  have hpre : specializedOneScaleLog x k ≤
      ((J : ℝ) + 5) * Real.log 2 := by
    rw [hL]
    push_cast at hlogX
    nlinarith
  calc
    specializedOneScaleLog x k ≤
        ((J : ℝ) + 5) * Real.log 2 := hpre
    _ ≤ ((J : ℝ) + 5) * 1 := by
      gcongr
    _ ≤ 6 * (J : ℝ) := by
      norm_num
      exact_mod_cast (show J + 5 ≤ 6 * J by omega)
    _ = _ := by rfl

lemma shellHeight_rpow_neg_quarter_le_six_mul
    {L : ℝ} {J : ℕ} (hL : 0 < L) (hJ : 1 ≤ J)
    (hLJ : L ≤ 6 * (J : ℝ)) :
    (J : ℝ) ^ (-(1 : ℝ) / 4) ≤
      6 * L ^ (-(1 : ℝ) / 4) := by
  have h6J : 0 < 6 * (J : ℝ) := by positivity
  have hp := Real.rpow_le_rpow_of_nonpos hL hLJ
    (by norm_num : (-(1 : ℝ) / 4) ≤ 0)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6)
      (by positivity : (0 : ℝ) ≤ (J : ℝ))] at hp
  have hp' := mul_le_mul_of_nonneg_left hp
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (1 / 4 : ℝ))
  have hcancel : (6 : ℝ) ^ (1 / 4 : ℝ) *
      ((6 : ℝ) ^ (-(1 : ℝ) / 4) *
        (J : ℝ) ^ (-(1 : ℝ) / 4)) =
      (J : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]
    norm_num
  have hsix : (6 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  calc
    (J : ℝ) ^ (-(1 : ℝ) / 4) =
        (6 : ℝ) ^ (1 / 4 : ℝ) *
          ((6 : ℝ) ^ (-(1 : ℝ) / 4) *
            (J : ℝ) ^ (-(1 : ℝ) / 4)) := hcancel.symm
    _ ≤ (6 : ℝ) ^ (1 / 4 : ℝ) *
        L ^ (-(1 : ℝ) / 4) := hp'
    _ ≤ 6 * L ^ (-(1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hsix (Real.rpow_nonneg hL.le _)

lemma reducedFormalPair_ceilDiv_le_scale
    {x k : ℕ} {regime : ScaleRegime} {p : ℕ × ℕ}
    (hp : p ∈ reducedFormalPairRegimeIndices x k regime)
    (hz : 2 ≤ x ⌈/⌉ (p.1 * p.2)) :
    ((x ⌈/⌉ (p.1 * p.2) : ℕ) : ℝ) ≤
      2 * (x : ℝ) / (2 : ℝ) ^ (2 * k) := by
  have hq : 0 < p.1 * p.2 := reducedFormalPair_product_pos hp
  have hqx : p.1 * p.2 < x := ceilDiv_base_lt_of_two_le hq rfl hz
  have hscale := two_pow_two_k_le_pair_product
    (Finset.mem_filter.mp hp).2.1
  calc
    ((x ⌈/⌉ (p.1 * p.2) : ℕ) : ℝ) ≤
        2 * (x : ℝ) / (p.1 * p.2 : ℕ) :=
      cast_ceilDiv_le_two_mul_div hq hqx
    _ ≤ 2 * (x : ℝ) / (2 : ℝ) ^ (2 * k) := by
      apply div_le_div_of_nonneg_left
      · positivity
      · positivity
      · exact hscale

lemma secondCorrectionWeight_nonneg (k n : ℕ) :
    0 ≤ Prop3WeightedT448.hybridCorrectionWeight
      Prop3WeightedT448.sharpShiftedReciprocalWeightAF
      (Prop3WeightedT448.omegaWeightAF k) n := by
  simpa using Prop3W2Close448.secondCorrectionWeightAF_nonneg k n

/-- Fully concrete long-range pair/`t` estimate, before the final
close-pair mean is inserted. -/
theorem reducedFormalPairTFirstShiftedContribution_long_le
    (x k : ℕ) (hk : 1 ≤ k) :
    reducedFormalPairTFirstShiftedContribution x k .long ≤
      (12 * Prop3CutoffShell448.cutoffShellConstant * (x : ℝ) /
          (2 : ℝ) ^ (2 * k) * (k : ℝ) ^ (-(1 : ℝ) / 4)) *
        Prop3ClosePair448.formalDyadicClosePairMean
          (Prop3WeightedT448.hybridCorrectionWeight
            Prop3WeightedT448.sharpShiftedReciprocalWeightAF
            (Prop3WeightedT448.omegaWeightAF k)) k := by
  unfold reducedFormalPairTFirstShiftedContribution
  apply reducedFormalPairInnerSum_le_closePairMean
    (inner := fun p ↦ ∑ t ∈ Finset.Ico 1 (x ⌈/⌉ (p.1 * p.2)),
      Prop3WeightedT448.omegaWeight k t *
        concreteWeightedFirstShiftedBoundAll x (p, t))
    (w := Prop3WeightedT448.hybridCorrectionWeight
      Prop3WeightedT448.sharpShiftedReciprocalWeightAF
      (Prop3WeightedT448.omegaWeightAF k))
  · exact mul_nonneg
      (div_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num)
            Prop3CutoffShell448.cutoffShellConstant_nonneg)
          (Nat.cast_nonneg x))
        (pow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  · exact secondCorrectionWeight_nonneg k
  · intro p hp
    let q := p.1 * p.2
    let z := x ⌈/⌉ q
    have hq : 0 < q := reducedFormalPair_product_pos hp
    have hreg := (Finset.mem_filter.mp hp).2.2
    have hlong : 2 ^ k ≤ z :=
      (scaleRegime_eq_long_iff 2 (2 ^ k) z).mp hreg
    have hz : 2 ≤ z := by
      have htwo : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
        simpa using this
      exact htwo.trans hlong
    have hshell := Prop3CutoffShell448.cutoffFirstShiftedSum_long_le
      hq rfl hk hlong
    have hzBound : (z : ℝ) ≤
        2 * (x : ℝ) / (2 : ℝ) ^ (2 * k) := by
      simpa [q, z] using reducedFormalPair_ceilDiv_le_scale hp (by simpa [q, z] using hz)
    have hrest : 0 ≤ Prop3CutoffShell448.cutoffShellConstant *
        Prop3WeightedT448.hybridCorrectionWeight
          Prop3WeightedT448.sharpShiftedReciprocalWeightAF
          (Prop3WeightedT448.omegaWeightAF k) q *
        (k : ℝ) ^ (-(1 : ℝ) / 4) := by
      exact mul_nonneg
        (mul_nonneg Prop3CutoffShell448.cutoffShellConstant_nonneg
          (secondCorrectionWeight_nonneg k q))
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    calc
      (∑ t ∈ Finset.Ico 1 (x ⌈/⌉ (p.1 * p.2)),
          Prop3WeightedT448.omegaWeight k t *
            concreteWeightedFirstShiftedBoundAll x (p, t)) =
          Prop3CutoffShell448.cutoffFirstShiftedSum x q k := by
        unfold Prop3CutoffShell448.cutoffFirstShiftedSum
        simp only [q, concreteWeightedFirstShiftedBoundAll_eq_cutoff]
      _ ≤ Prop3CutoffShell448.cutoffShellConstant * (z : ℝ) *
          Prop3WeightedT448.hybridCorrectionWeight
            Prop3WeightedT448.sharpShiftedReciprocalWeightAF
            (Prop3WeightedT448.omegaWeightAF k) q *
          (k : ℝ) ^ (-(1 : ℝ) / 4) := hshell
      _ ≤ Prop3CutoffShell448.cutoffShellConstant *
          (2 * (x : ℝ) / (2 : ℝ) ^ (2 * k)) *
          Prop3WeightedT448.hybridCorrectionWeight
            Prop3WeightedT448.sharpShiftedReciprocalWeightAF
            (Prop3WeightedT448.omegaWeightAF k) q *
          (k : ℝ) ^ (-(1 : ℝ) / 4) := by
        have hm := mul_le_mul_of_nonneg_right hzBound hrest
        calc
          _ = (z : ℝ) *
              (Prop3CutoffShell448.cutoffShellConstant *
                Prop3WeightedT448.hybridCorrectionWeight
                  Prop3WeightedT448.sharpShiftedReciprocalWeightAF
                  (Prop3WeightedT448.omegaWeightAF k) q *
                (k : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
          _ ≤ (2 * (x : ℝ) / (2 : ℝ) ^ (2 * k)) *
              (Prop3CutoffShell448.cutoffShellConstant *
                Prop3WeightedT448.hybridCorrectionWeight
                  Prop3WeightedT448.sharpShiftedReciprocalWeightAF
                  (Prop3WeightedT448.omegaWeightAF k) q *
                (k : ℝ) ^ (-(1 : ℝ) / 4)) := hm
          _ = _ := by ring
      _ ≤ (12 * Prop3CutoffShell448.cutoffShellConstant * (x : ℝ) /
            (2 : ℝ) ^ (2 * k) * (k : ℝ) ^ (-(1 : ℝ) / 4)) *
          Prop3WeightedT448.hybridCorrectionWeight
            Prop3WeightedT448.sharpShiftedReciprocalWeightAF
            (Prop3WeightedT448.omegaWeightAF k) (p.1 * p.2) := by
        let R : ℝ := Prop3CutoffShell448.cutoffShellConstant *
            (x : ℝ) / (2 : ℝ) ^ (2 * k) *
            (k : ℝ) ^ (-(1 : ℝ) / 4) *
            Prop3WeightedT448.hybridCorrectionWeight
              Prop3WeightedT448.sharpShiftedReciprocalWeightAF
              (Prop3WeightedT448.omegaWeightAF k) q
        have hR : 0 ≤ R := by
          dsimp [R]
          exact mul_nonneg
            (mul_nonneg
              (div_nonneg
                (mul_nonneg Prop3CutoffShell448.cutoffShellConstant_nonneg
                  (Nat.cast_nonneg x))
                (pow_nonneg (by norm_num) _))
              (Real.rpow_nonneg (Nat.cast_nonneg k) _))
            (secondCorrectionWeight_nonneg k q)
        have hmul := mul_le_mul_of_nonneg_right
          (show (2 : ℝ) ≤ 12 by norm_num) hR
        calc
          _ = 2 * R := by simp [q, R]; ring
          _ ≤ 12 * R := hmul
          _ = _ := by simp [q, R]; ring

/-- Fully concrete middle-range pair/`t` estimate. -/
theorem reducedFormalPairTFirstShiftedContribution_middle_le
    (x k : ℕ) (hk : 1 ≤ k) (hL : 0 < specializedOneScaleLog x k) :
    reducedFormalPairTFirstShiftedContribution x k .middle ≤
      (12 * Prop3CutoffShell448.cutoffShellConstant * (x : ℝ) /
          (2 : ℝ) ^ (2 * k) *
          (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4)) *
        Prop3ClosePair448.formalDyadicClosePairMean
          (Prop3WeightedT448.hybridCorrectionWeight
            Prop3WeightedT448.sharpShiftedReciprocalWeightAF
            (Prop3WeightedT448.omegaWeightAF k)) k := by
  unfold reducedFormalPairTFirstShiftedContribution
  apply reducedFormalPairInnerSum_le_closePairMean
    (inner := fun p ↦ ∑ t ∈ Finset.Ico 1 (x ⌈/⌉ (p.1 * p.2)),
      Prop3WeightedT448.omegaWeight k t *
        concreteWeightedFirstShiftedBoundAll x (p, t))
    (w := Prop3WeightedT448.hybridCorrectionWeight
      Prop3WeightedT448.sharpShiftedReciprocalWeightAF
      (Prop3WeightedT448.omegaWeightAF k))
  · exact mul_nonneg
      (div_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num)
            Prop3CutoffShell448.cutoffShellConstant_nonneg)
          (Nat.cast_nonneg x))
        (pow_nonneg (by norm_num) _))
      (Real.rpow_nonneg hL.le _)
  · exact secondCorrectionWeight_nonneg k
  · intro p hp
    let q := p.1 * p.2
    let z := x ⌈/⌉ q
    let J := Prop3CutoffShell448.shellHeight z
    have hq : 0 < q := reducedFormalPair_product_pos hp
    have hreg := (Finset.mem_filter.mp hp).2.2
    have hzData := (scaleRegime_eq_middle_iff 2 (2 ^ k) z).mp hreg
    have hz : 2 ≤ z := hzData.1
    have hmiddle : z < 2 ^ k := hzData.2
    have hshell := Prop3CutoffShell448.cutoffFirstShiftedSum_middle_le
      hq rfl hz hk hmiddle
    have hzBound : (z : ℝ) ≤
        2 * (x : ℝ) / (2 : ℝ) ^ (2 * k) := by
      simpa [q, z] using reducedFormalPair_ceilDiv_le_scale hp (by simpa [q, z] using hz)
    have hJ : 1 ≤ J := Prop3CutoffShell448.one_le_shellHeight
    have hLJ : specializedOneScaleLog x k ≤ 6 * (J : ℝ) := by
      simpa [q, z, J] using specializedOneScaleLog_le_six_shellHeight hp
    have hpow : (J : ℝ) ^ (-(1 : ℝ) / 4) ≤
        6 * (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) :=
      shellHeight_rpow_neg_quarter_le_six_mul hL hJ hLJ
    have hW : 0 ≤ Prop3WeightedT448.hybridCorrectionWeight
        Prop3WeightedT448.sharpShiftedReciprocalWeightAF
        (Prop3WeightedT448.omegaWeightAF k) q :=
      secondCorrectionWeight_nonneg k q
    calc
      (∑ t ∈ Finset.Ico 1 (x ⌈/⌉ (p.1 * p.2)),
          Prop3WeightedT448.omegaWeight k t *
            concreteWeightedFirstShiftedBoundAll x (p, t)) =
          Prop3CutoffShell448.cutoffFirstShiftedSum x q k := by
        unfold Prop3CutoffShell448.cutoffFirstShiftedSum
        simp only [q, concreteWeightedFirstShiftedBoundAll_eq_cutoff]
      _ ≤ Prop3CutoffShell448.cutoffShellConstant * (z : ℝ) *
          Prop3WeightedT448.hybridCorrectionWeight
            Prop3WeightedT448.sharpShiftedReciprocalWeightAF
            (Prop3WeightedT448.omegaWeightAF k) q *
          (J : ℝ) ^ (-(1 : ℝ) / 4) := hshell
      _ ≤ Prop3CutoffShell448.cutoffShellConstant *
          (2 * (x : ℝ) / (2 : ℝ) ^ (2 * k)) *
          Prop3WeightedT448.hybridCorrectionWeight
            Prop3WeightedT448.sharpShiftedReciprocalWeightAF
            (Prop3WeightedT448.omegaWeightAF k) q *
          (6 * (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4)) := by
        have hJpow : 0 ≤ (J : ℝ) ^ (-(1 : ℝ) / 4) :=
          Real.rpow_nonneg (Nat.cast_nonneg J) _
        have hscaleNonneg : 0 ≤
            2 * (x : ℝ) / (2 : ℝ) ^ (2 * k) := by positivity
        have hzStep := mul_le_mul_of_nonneg_right hzBound
          (mul_nonneg
            (mul_nonneg Prop3CutoffShell448.cutoffShellConstant_nonneg hW)
            hJpow)
        have hpowStep := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg
            (mul_nonneg Prop3CutoffShell448.cutoffShellConstant_nonneg
              hscaleNonneg) hW)
        calc
          _ = (z : ℝ) *
              (Prop3CutoffShell448.cutoffShellConstant *
                Prop3WeightedT448.hybridCorrectionWeight
                  Prop3WeightedT448.sharpShiftedReciprocalWeightAF
                  (Prop3WeightedT448.omegaWeightAF k) q *
                (J : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
          _ ≤ (2 * (x : ℝ) / (2 : ℝ) ^ (2 * k)) *
              (Prop3CutoffShell448.cutoffShellConstant *
                Prop3WeightedT448.hybridCorrectionWeight
                  Prop3WeightedT448.sharpShiftedReciprocalWeightAF
                  (Prop3WeightedT448.omegaWeightAF k) q *
                (J : ℝ) ^ (-(1 : ℝ) / 4)) := hzStep
          _ = Prop3CutoffShell448.cutoffShellConstant *
              (2 * (x : ℝ) / (2 : ℝ) ^ (2 * k)) *
              Prop3WeightedT448.hybridCorrectionWeight
                Prop3WeightedT448.sharpShiftedReciprocalWeightAF
                (Prop3WeightedT448.omegaWeightAF k) q *
              (J : ℝ) ^ (-(1 : ℝ) / 4) := by ring
          _ ≤ _ := hpowStep
      _ = (12 * Prop3CutoffShell448.cutoffShellConstant * (x : ℝ) /
            (2 : ℝ) ^ (2 * k) *
            (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4)) *
          Prop3WeightedT448.hybridCorrectionWeight
            Prop3WeightedT448.sharpShiftedReciprocalWeightAF
            (Prop3WeightedT448.omegaWeightAF k) (p.1 * p.2) := by
        simp [q]
        ring

/-- Uniform constant in the unconditional reduced one-scale estimate. -/
noncomputable def concreteReducedOneScaleConstant : ℝ :=
  12 * Prop3CutoffShell448.cutoffShellConstant *
    Prop3W2Close448.secondFormalClosePairConstant /
      (Real.log 2) ^ (-(1 : ℝ) / 2)

lemma concreteReducedOneScaleConstant_nonneg :
    0 ≤ concreteReducedOneScaleConstant := by
  unfold concreteReducedOneScaleConstant
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg (by norm_num)
        Prop3CutoffShell448.cutoffShellConstant_nonneg)
      Prop3W2Close448.secondFormalClosePairConstant_nonneg)
    (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)

/-- The long residual range satisfies the exact one-scale bound with no
remaining analytic hypotheses. -/
theorem reducedFormalPairTFirstShiftedContribution_long_unconditional
    (x k : ℕ) (hk : 1 ≤ k) :
    reducedFormalPairTFirstShiftedContribution x k .long ≤
      specializedOneScaleCommon concreteReducedOneScaleConstant x k *
        (k : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hfirst := reducedFormalPairTFirstShiftedContribution_long_le x k hk
  have hclose :=
    Prop3W2Close448.formalDyadicClosePairMean_secondCorrection_le k hk
  let P : ℝ := (2 : ℝ) ^ (2 * k)
  let U : ℝ := (k : ℝ) ^ (-(1 : ℝ) / 4)
  let V : ℝ := (k : ℝ) ^ (-(5 : ℝ) / 4)
  have hF : 0 ≤ 12 * Prop3CutoffShell448.cutoffShellConstant *
      (x : ℝ) / P * U := by
    dsimp [P, U]
    exact mul_nonneg
      (div_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num)
            Prop3CutoffShell448.cutoffShellConstant_nonneg)
          (Nat.cast_nonneg x))
        (pow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hP : 0 < P := by dsimp [P]; positivity
  calc
    reducedFormalPairTFirstShiftedContribution x k .long ≤
        (12 * Prop3CutoffShell448.cutoffShellConstant * (x : ℝ) /
            P * U) *
          Prop3ClosePair448.formalDyadicClosePairMean
            (Prop3WeightedT448.hybridCorrectionWeight
              Prop3WeightedT448.sharpShiftedReciprocalWeightAF
              (Prop3WeightedT448.omegaWeightAF k)) k := by
      simpa [P, U] using hfirst
    _ ≤ (12 * Prop3CutoffShell448.cutoffShellConstant * (x : ℝ) /
            P * U) *
          (Prop3W2Close448.secondFormalClosePairConstant * P * V) :=
      mul_le_mul_of_nonneg_left (by simpa [P, V] using hclose) hF
    _ = 12 * Prop3CutoffShell448.cutoffShellConstant *
          Prop3W2Close448.secondFormalClosePairConstant * (x : ℝ) *
          V * U := by
      field_simp [hP.ne']
    _ = specializedOneScaleCommon concreteReducedOneScaleConstant x k *
          (k : ℝ) ^ (-(1 : ℝ) / 4) := by
      unfold specializedOneScaleCommon concreteReducedOneScaleConstant
      have hlogPow : (Real.log 2) ^ (-(1 : ℝ) / 2) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)) _)
      dsimp [V, U]
      field_simp [hlogPow]

/-- The middle residual range satisfies the moving-log one-scale bound
unconditionally. -/
theorem reducedFormalPairTFirstShiftedContribution_middle_unconditional
    (x k : ℕ) (hk : 1 ≤ k)
    (hL : 0 < specializedOneScaleLog x k) :
    reducedFormalPairTFirstShiftedContribution x k .middle ≤
      specializedOneScaleCommon concreteReducedOneScaleConstant x k *
        (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) := by
  have hfirst := reducedFormalPairTFirstShiftedContribution_middle_le x k hk hL
  have hclose :=
    Prop3W2Close448.formalDyadicClosePairMean_secondCorrection_le k hk
  let P : ℝ := (2 : ℝ) ^ (2 * k)
  let U : ℝ := (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4)
  let V : ℝ := (k : ℝ) ^ (-(5 : ℝ) / 4)
  have hF : 0 ≤ 12 * Prop3CutoffShell448.cutoffShellConstant *
      (x : ℝ) / P * U := by
    dsimp [P, U]
    exact mul_nonneg
      (div_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num)
            Prop3CutoffShell448.cutoffShellConstant_nonneg)
          (Nat.cast_nonneg x))
        (pow_nonneg (by norm_num) _))
      (Real.rpow_nonneg hL.le _)
  have hP : 0 < P := by dsimp [P]; positivity
  calc
    reducedFormalPairTFirstShiftedContribution x k .middle ≤
        (12 * Prop3CutoffShell448.cutoffShellConstant * (x : ℝ) /
            P * U) *
          Prop3ClosePair448.formalDyadicClosePairMean
            (Prop3WeightedT448.hybridCorrectionWeight
              Prop3WeightedT448.sharpShiftedReciprocalWeightAF
              (Prop3WeightedT448.omegaWeightAF k)) k := by
      simpa [P, U] using hfirst
    _ ≤ (12 * Prop3CutoffShell448.cutoffShellConstant * (x : ℝ) /
            P * U) *
          (Prop3W2Close448.secondFormalClosePairConstant * P * V) :=
      mul_le_mul_of_nonneg_left (by simpa [P, V] using hclose) hF
    _ = 12 * Prop3CutoffShell448.cutoffShellConstant *
          Prop3W2Close448.secondFormalClosePairConstant * (x : ℝ) *
          V * U := by
      field_simp [hP.ne']
    _ = specializedOneScaleCommon concreteReducedOneScaleConstant x k *
          (specializedOneScaleLog x k) ^ (-(1 : ℝ) / 4) := by
      unfold specializedOneScaleCommon concreteReducedOneScaleConstant
      have hlogPow : (Real.log 2) ^ (-(1 : ℝ) / 2) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)) _)
      dsimp [V, U]
      field_simp [hlogPow]

lemma specializedOneScaleLog_pos_of_mem
    {x k : ℕ} (hx : 3 ≤ x)
    (hk : k ∈ Finset.Icc 1 (sqrtScaleCutoff x)) :
    0 < specializedOneScaleLog x k := by
  have hlower := specializedOneScaleLog_lower_bound hx hk
  have hgap : 1 ≤ sqrtScaleCutoff x + 1 - k := by
    have hkM := (Finset.mem_Icc.mp hk).2
    omega
  have hpos : 0 < Real.log 2 *
      (sqrtScaleCutoff x + 1 - k : ℕ) := by positivity
  exact hpos.trans_le hlower

/-- Unconditional eventual linear first moment for the natural-grid
selected close-pair term.  This is the complete Prop2--Prop4 package used
by the final Erdős 448 argument. -/
theorem naturalGridSelectedPair_eventually_linear
    {K : ℕ} (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in Filter.atTop,
      (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤
        C * (x : ℝ) := by
  apply naturalGridSelectedPair_eventually_linear_of_pair_t
    hK concreteReducedOneScaleConstant_nonneg
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with x hx
  refine ⟨hx, ?_, ?_⟩
  · intro k hk
    exact reducedFormalPairTFirstShiftedContribution_long_unconditional
      x k (Finset.mem_Icc.mp hk).1
  · intro k hk
    exact reducedFormalPairTFirstShiftedContribution_middle_unconditional
      x k (Finset.mem_Icc.mp hk).1
      (specializedOneScaleLog_pos_of_mem hx hk)

theorem naturalGridSelectedPair_eventually_linear_all_K :
    ∀ K : ℕ, 0 < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in Filter.atTop,
        (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤
          C * (x : ℝ) := by
  intro K hK
  exact naturalGridSelectedPair_eventually_linear hK

end Erdos448Prop3Assembly

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/Final448Assembly.lean` -/

section
open Filter Finset
namespace Erdos448FinalAssembly

open Erdos448Prop3Assembly

lemma naturalGridSelectedPairTerm_nonneg (K n : ℕ) :
    0 ≤ naturalGridSelectedPairTerm K n := by
  unfold naturalGridSelectedPairTerm
  positivity

/-- The final density conclusion, isolated from the last analytic first-moment
estimate.  The latter will be supplied uniformly for the selector parameter. -/
theorem erdos_448_of_naturalGrid_linear_moment
    (hlinear : ∀ K : ℕ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ x : ℕ in atTop,
        (∑ n ∈ Finset.range x, naturalGridSelectedPairTerm K n) ≤ C * x) :
    ¬ ∀ ε : ℝ, 0 < ε →
        HasDensity {n : ℕ | (Erdos448.tauPlus n : ℝ) <
          ε * (n.divisors.card : ℝ)} 1 := by
  rcases NaturalGridConcentration448.exists_naturalGrid_goodSet with
    ⟨K, hK, hG⟩
  rcases hlinear K hK with ⟨C, hC, hsum⟩
  apply Erdos448.erdos_448_of_exists_strict_upperDensity
  apply Erdos448.exists_strict_upperDensity_of_fixed_moment_package
    (NaturalGridConcentration448.naturalGridFourFifthsSet K)
    (naturalGridSelectedPairTerm K) C hC hG
  · intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [naturalGridSelectedPairTerm, Erdos448.tauPlus]
    · simpa [naturalGridSelectedPairTerm] using
        (Erdos448.four_fifths_tau_div_tauPlus_le_normalized_closePairs
          hn0
          (NaturalGridConcentration448.naturalGridSelectedDivisors_subset K n)
          hn)
  · exact naturalGridSelectedPairTerm_nonneg K
  · exact hsum

end Erdos448FinalAssembly

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos202.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 202.
https://www.erdosproblems.com/forum/thread/202

Informal authors:
- GPT-5.4 Pro
- Boon Suan Ho

Formal authors:
- Claude
- Pawan Sasanka Ammanamanchi

URLs:
- https://www.erdosproblems.com/forum/thread/202#post-6456
- https://boonsuan.github.io/erdos202.pdf
- https://github.com/Shashi456/erdos-formalizations/blob/main/Erdos/P202/Proof.lean
- https://raw.githubusercontent.com/Shashi456/erdos-formalizations/refs/heads/main/Erdos/P202/Proof.lean
-/
/-
**STANDALONE FLAT BUNDLE** of Erdős Problem #202.

Generated from the modular files under `Erdos/P202` and intended as
a one-file proof snapshot: one `import Mathlib`, no project-local imports.

Trust boundary:
  Mathlib/Lean core only (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

/-! =============================================================
    Section from: Erdos/P202/P202Basic.lean
    ============================================================= -/

/-
Erdős Problem 202 — Statement layer.

Defines residue classes, admissible families, the extremal function `f(N)`,
the BFV scale `L(α, N) = exp(α · sqrt(log N · log log N))`, and the sharp
asymptotic predicate `HasErdos202Asymptotic`.

Reference: PDF in `docs/`. BFV (de la Bretèche–Ford–Vandehey) for the
unconditional bounds; spread-core variant for the matching upper bound
`f(N) = N · L(-(1+o(1)), N)`. This file formalizes the sharp asymptotic
for Erdős Problem 202 (PDF Theorem 1.1).  The integral / partial-summation
corollary about Erdős Problem 1190 (PDF Corollary 1.2) is formalized as
`Erdos202.erdos1190_main` in `Erdos/P1190/Proof.lean`.
-/

namespace Erdos202

/-! ## §1 Residue classes and admissibility -/

/-! ## §2 The BFV scale -/

/-! ## §3 The sharp asymptotic -/

/-! ## §4 The non-coprime gcd criterion (foundational lemma) -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/P202Arithmetic.lean
    ============================================================= -/

/-
Erdős Problem 202 — Arithmetic layer.

Project-local definitions of `omega`, `rad`, `h(n) = ∏ p^{vₚ(n)} factors`,
and the exact prime-power block `exactBlock C q = ∏_{p ∈ C} p^{vₚ(q)}`.

All built on top of `Nat.factorization` to avoid drift between
`Nat.primeFactorsList`, `padicValNat`, and `multiplicity`.
-/

namespace Erdos202

/-! ## Basic API -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/SpreadDefs.lean
    ============================================================= -/

/-
Erdős Problem 202 — Spread / dense-core layer, definitions.

Bare definitions only: `UniformFamily`, `SpreadFamily`,
`PairwiseDisjointMembers`. Split out from `SpreadCore.lean` so the
ParkPham layer can use these definitions without importing the
spread-disjointness theorem (which would create an import cycle with
`SpreadCore.lean` and the ParkPham proof).
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/BooleanFamilies.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 1.

Finite Boolean families, upper closures, increasing predicate, minimal
members, and the `ell(U)` complexity bound used by the Park–Pham
expectation-threshold theorem.

All definitions live over a finite ground universe `X : Finset α`. We
avoid any general measure theory; subsets of `X` are represented as
`Finset α` filtered by `S ⊆ X`.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/ProductMeasure.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 2.

Finite Bernoulli product measure on subsets of a finite universe `X`,
expressed as a finite sum (no `MeasureTheory`). Used by the expectation-
threshold theorem and the random-partition argument downstream.
-/

namespace Erdos202
namespace ParkPham

/-! ## Marginal at a fixed subset

If `U = upClosureIn X {T₀}` (the upper closure of a single set), then
`muP X U p = p^|T₀|`. This is the "probability that random subset at
density `p` contains `T₀`" identity used by the random-partition argument.
-/

/-! ## Conditioning on one coordinate -/

end ParkPham
end Erdos202

/-! =============================================================
    Section from: Erdos/P202/ParkPham/Smallness.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 3.

The `p`-small predicate underlying the Kahn–Kalai expectation threshold:
a family `U` is `p`-small if some "cover" `G` (a finite family whose
upper closure contains `U`) has total `p`-weight at most `1/2`.

`qSmallUpper X U q` asserts that `U` is NOT `p`-small for any `p > q`,
i.e. the threshold lies in `[0, q]`. This is the form consumed by the
Park–Pham theorem in `Threshold.lean`.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/Fragments.lean
    ============================================================= -/

/-
Erdos Problem 202 — Park–Pham layer, fragment infrastructure.

This file starts the source-aligned formalization of the Park--Pham /
Kahn--Kalai expectation-threshold proof.  The "simple proof" route of
Park--Vondrak works with fragments

  F(H, W) = {S \ W | S in H}

and their inclusion-minimal members, then splits those minimal fragments into
large and small parts at a cardinality cutoff.  The deep probabilistic cost
lemma is not proved here; this file only provides the finite set-system
bookkeeping needed to state it cleanly.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/Cost.lean
    ============================================================= -/

/-
Erdos Problem 202 — Park–Pham layer, finite cover cost.

The Park--Pham/Park--Vondrak proofs use the cost of a family: the minimum
`p`-weight of a cover.  The existing `pSmall` predicate only needs existence
of a cover of weight at most `1/2`; this file packages the corresponding
finite minimum over covers supported on the ground set `X`.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/FragmentCost.lean
    ============================================================= -/

/-
Erdos Problem 202 — Park–Pham layer, fragment cost bookkeeping.

This file connects the fragment infrastructure to the finite cover-cost API.
The key local step in the Park--Vondrak proof is that minimal fragments split
into small and large parts, and cost subadditivity gives

  cost(H) <= cost(S_m(F*(H,W))) + cost(L_m(F*(H,W))).

No probabilistic estimate is used here.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/FragmentIteration.lean
    ============================================================= -/

/-
Erdos Problem 202 — Park–Pham layer, fragment iteration bookkeeping.

This file packages the deterministic Park--Vondrak iteration skeleton.  It
does not prove the probabilistic large-fragment estimate; it only proves that
if the accumulated large-fragment cost losses are strictly smaller than the
initial cover cost, then the final cutoff-`1` small-fragment step forces an
original generator to be contained in the union of the exposed sets.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/Threshold.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 4.

# Status

This file formalizes the Park–Pham / Kahn–Kalai expectation-threshold package
used by the spread-disjointness layer.  The finite Boolean-family reductions,
fragment-cost iteration, and scalar snoc budget schedule are all proved in
`ParkPham/`; the exported theorem below has no project-level assumption
dependency.

# Classical content

The Kahn–Kalai expectation-threshold conjecture, proved by Jinyoung Park
and Huy Tuan Pham in 2022 (arXiv:2203.17207), states roughly:

  For every increasing family `U` on a finite ground set `X`, the actual
  threshold `p_c(U)` differs from the expectation threshold `q(U)` by at
  most a logarithmic factor:
        `p_c(U) ≤ C · q(U) · log(ℓ(U))`
  for an absolute constant `C` and a complexity parameter
  `ℓ(U) := max(2, max cardinality of minimal members of U)`.

In the finite form below we phrase the conclusion as: if `q` is an upper
bound on the expectation threshold (in the sense of `qSmallUpper`), then
at density `p = C · q · log(ℓ(U))` the product measure `muP X U p` is at
least `1/2`.

# Shape decision

The deep input is stated as an existential package at the exact threshold
`p = C_KK q log ell`, in the genuinely subcritical case `p < 1`.
The endpoint case `p = 1` is elementary and is proved below, using
`muP_one_of_nonempty_increasing`.  The "any larger `p`" downstream interface is
then derived using the finite density-monotonicity theorem `muP_mono_density`.

# Formalization status

The final scalar schedule uses constant block length `64` and power-of-two
cutoffs of length `Nat.log 2 m + 1`, reducing the recursive snoc budget to the
finite geometric bound `∑ (1/16)^(2^j) < 1/4`.
-/

/-! =============================================================
    Section from: Erdos/P202/ParkPham/ParkPhamTheorem.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 5.

Consequences of the Park–Pham threshold theorem for spread families:

1. `pSmall_mono_density`: `pSmall` decreases monotonically as `p` decreases.
2. `qSmallUpper_of_not_pSmall`: lifting `¬ pSmall at p₀` to
   `qSmallUpper X U p₀`.
3. `not_pSmall_of_spread`: the counting argument showing that the upper
   closure of a `κ`-spread family is not `p`-small at `p = κ⁻¹`. **Proved.**
4. `mu_at_partition_density_ge_half`: chains (3), (2), and
   `park_pham_threshold` to get `muP ≥ 1/2` at density `1/(2r)` when
   `κ ≥ Csp · r · log(ek)`. **Proved against the threshold package.**
-/

namespace Erdos202
namespace ParkPham

/-! ## Counting argument: spread families are not small -/

/-! ## Main consequence: muP ≥ 1/2 at partition density

The chain is:
1. `not_pSmall_of_spread` gives `¬ pSmall X (upClosureIn X A) (1/κ)`.
2. `qSmallUpper_of_not_pSmall` lifts to `qSmallUpper X U (1/κ)`.
3. `park_pham_threshold` gives `muP ≥ 1/2` at any density
   `≥ CKK · (1/κ) · log(ell U)`.
4. From `κ ≥ Csp · r · log(ek)` and `ell U ≤ max 2 k ≤ ek`, derive
   `CKK · (1/κ) · log(ell U) ≤ 1/(2r)` with `Csp := max 10 (8 · CKK)`.

The bookkeeping in step 4 is purely algebraic (log inequalities and a few
positivity arguments). It is isolated behind the named Park--Pham threshold
target for a focused subpass. -/

end ParkPham
end Erdos202

/-! =============================================================
    Section from: Erdos/P202/ParkPham/SpreadDisjointness.lean
    ============================================================= -/

/-
Erdős Problem 202 — Park–Pham layer, Stage 6.

Final spread-disjointness theorem via the random-partition argument.

# Strategy

Given a κ-spread, k-uniform, nonempty family A with
`κ ≥ Csp · r · log(ek)`:

1. By `mu_at_partition_density_ge_half`, the Bernoulli measure of
   `upClosureIn X A` at density `1/(2r)` is at least `1/2`.
2. Equivalently (via the random-partition / coloring identification): for
   a uniformly random coloring `c : X → Fin (2r)`, the expected number
   of color classes `c⁻¹(i)` that contain a member of A is at least `r`.
3. Hence there exists a coloring with at least `r` "successful" parts.
4. Pick one member of A inside each successful part. The parts are
   pairwise disjoint, so the chosen members are pairwise disjoint.

The translation from "muP ≥ 1/2" to "∃ r pairwise-disjoint members"
(steps 2-4) is purely finite/discrete bookkeeping with no analytic
content.  This file proves that bookkeeping directly, then combines it
with the named Park--Pham threshold package.
-/

/-! =============================================================
    Section from: Erdos/P202/SpreadCore.lean
    ============================================================= -/

/-
Erdős Problem 202 — Spread / dense-core layer.

The new ingredient in the May 2026 proof is the spread-core lemma replacing
the Erdős–Lovász / minimal-family loss in the BFV descending chain.

This file:
  * states the finite combinatorial spread-disjointness consequence of
    Park–Pham (Kahn–Kalai) as a derived theorem.
  * derives the dense-core corollary used downstream.

Park–Pham theorem reference: arXiv:2203.17207. We do NOT formalize the full
expectation-threshold theorem here; we isolate exactly the finite consequence
the descending chain needs.
-/

namespace Erdos202

/-! ## Spread-disjointness (discharged via Park–Pham layer)

Definitions `UniformFamily`, `SpreadFamily`, `PairwiseDisjointMembers`
live in `Erdos.P202.SpreadDefs`. The finite spread-disjointness
consequence of Park–Pham is now proved as
`Erdos202.ParkPham.spread_disjointness_theorem`; the historical name
`spread_disjointness_input` is preserved here as a derived theorem so
downstream consumers (chain, dense-core, optimization) need no edits. -/

/-! ## Dense-core corollary -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/Mertens.lean
    ============================================================= -/

/-
Erdős Problem 202 — Mertens / Euler-product estimate.

# Status

This file proves the consumer-shaped weighted-sum bound used by the BFV
omega-tail proof in `Erdos/P202/BFV/OmegaTail.lean`.

# Relation to P694's `mertens_product`

The repo's `Erdos/P694/Proof.lean:417` axiomatizes **Mertens' third theorem**
(the product form `∏_{p ≤ y} p/(p-1) ~ e^γ · log y`). P202 only needs a weak
Mertens-style upper bound `∑_{p ≤ y} 1/p = O(log log y)`, proved below from
Mathlib's Chebyshev upper bound for `Nat.primeCounting`. The sharp Mertens
second theorem is also derivable from Mertens 3rd by taking logs:
  `log ∏_{p ≤ y} (1 - 1/p)^{-1} = ∑_{p ≤ y} (1/p + 1/(2 p²) + …)
                                = ∑_{p ≤ y} 1/p + O(1)`.

P694's sharper product-form Mertens input remains a separate issue, but P202 no
longer depends on it.

# Classical content

The finite Hardy-Ramanujan sieve bookkeeping is proved in this file, as is the
weak reciprocal-prime upper bound:

* **A Mertens-type upper bound**: there exist constants `A > 0` and `C` such
   that for all sufficiently large `N`,
   `∑_{p prime, p ≤ N} (1 / p : ℝ) ≤ A * Real.log (Real.log N) + C`.
   Mertens' second theorem gives the sharp `A = 1`.  For this P202 consumer,
   any fixed `A` is enough because `BFVz N * log log N = sqrt(log N) = o(Z(N))`.
   In Mathlib `v4.27.0`, the prime-counting function `Nat.primeCounting` and
   Chebyshev's upper bound on it are available; the dyadic summation below
   packages them into the reciprocal-prime bound needed here.

Combining the proved finite sieve below with this Mertens input: with
`BFVz N := √(log N) / log log N`,
  `∏_{p ≤ N} (1 + BFVz N / p)
     ≤ Real.exp (BFVz N * ∑_{p ≤ N} 1 / p)
     ≤ Real.exp (BFVz N * (A * Real.log (Real.log N) + C))`,
which is `≤ Real.exp (ε * Zscale N)` eventually for any `ε > 0`, since
`BFVz N · log log N = √(log N) = Zscale N / √(log log N) = o(Zscale N)`.

# Where this is consumed

* `Erdos.P202.BFV.OmegaExact` → `Erdos.P202.BFV.OmegaCountInput` →
  supplies the historical `Erdos202.bfv_omega_count_input` interface.

-/

/-! =============================================================
    Section from: Erdos/P202/BFV/OmegaTail.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV omega-tail estimates.

This file contains the elementary Rankin counting step used before the
BFV/Hardy-Ramanujan analytic input.  The Euler-product estimate is proved in
`Erdos.P202.BFV.Mertens`.
-/

namespace Erdos202

/-! ## Rankin's inequality for omega tails

The BFV Rankin parameter `BFVz N := √(log N) / log log N` lives in
`Erdos.P202.BFV.Mertens`, alongside the weighted omega-sum estimate consumed
below. -/

/-! ## BFV analytic omega tail -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/OmegaExact.lean
    ============================================================= -/

/-
Erdos Problem 202 -- exact omega-count reduction.

This file reduces an exact omega level to the omega-tail estimate from
`OmegaTail.lean` and performs the scale algebra for the BFV `W` factor.
-/

namespace Erdos202

/-! ## Exact omega levels are bounded by omega tails -/

/-! ## BFV scale algebra -/

/-! ## Exact BFV omega count -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/OmegaCountInput.lean
    ============================================================= -/

/-
Erdos Problem 202 -- theorem-shaped BFV omega-count input.

This file exposes the theorem name intended to replace
`Erdos202.bfv_omega_count_input` in a later review step.
-/

/-! =============================================================
    Section from: Erdos/P202/BFV/PrimeIntervals.lean
    ============================================================= -/

/-
Erdos Problem 202 -- prime supply for the BFV lower construction.

This file defines the `dyadicPrimeInterval` used by the explicit lower
construction. The analytic lower bound on its cardinality lives in
`Erdos.P202.BFV.Chebyshev`; this file contains only definitions.
-/

namespace Erdos202

/-! ## Dyadic prime intervals -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/Chebyshev.lean
    ============================================================= -/

/-
Erdős Problem 202 — Chebyshev-style dyadic-interval prime cardinality bound.

# Status

This file proves the prime-supply theorem consumed by the BFV lower path
construction.  The lower bound has a fixed positive Chebyshev constant, which
is enough for the `Lscale (-(1 + ε), N)` BFV lower-bound target.

# Classical content

Chebyshev (1850) proved that there exist absolute constants `c_1, c_2 > 0`
with `c_1 · y / log y ≤ π(y) ≤ c_2 · y / log y`. Subtracting gives, for
some absolute `c > 0`,
  `π(2y) − π(y) ≥ c · y / log y`  for all sufficiently large `y`.

Mathlib `v4.27.0` already has Chebyshev's `θ`-function bounds
(`Nat.theta_le`, `Nat.theta_le_id`, `Nat.id_lt_theta`, etc.) and the
prime-counting function `Nat.primeCounting`. What is NOT packaged is the
Chebyshev-style dyadic-interval lower bound `π(2y) − π(y) ≥ c · y / log y`
nor its `(1 − ε) · y / log y` PNT-strength refinement.

The earlier `(1 - ε)` PNT-strength target has been replaced by the fixed
positive constant `dyadicPrimeIntervalConstant = log 4 / 16`.  The proof below
uses central-binomial/Bertrand-style estimates rather than PNT.

# Where this is consumed

* `Erdos.P202.BFV.Chebyshev.dyadicPrimeInterval_card_lower_bound`
* downstream: `Erdos.P202.BFV.LowerPathConstruction.lowerPath_f_lower_bound_eventually`
  → `Erdos.P202.BFV.LowerBoundInput.bfv_lower_bound_theorem`
  → supplies the historical `Erdos202.bfv_lower_bound_input` interface.
-/

/-! =============================================================
    Section from: Erdos/P202/BFV/LowerPathScales.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV lower construction, source-aligned path scales.

This file is a non-consuming scaffold for replacing the current fixed-root
lower construction in `LowerConstruction.lean`.  The key point is the BFV
source scale:

* roughly `2 * M(N)` prime blocks,
* logarithmic gap about `(1 / 2) * log log N - sqrt (log log N)`,
* exact normalization `prod_i (2 * Y_i) = N`.

The existing rooted construction fixes a whole root block and is too small for
the lower-bound target.  These path scales are the product/capacity side of the
BFV Section 2 construction, isolated so the later refactor can proceed without
destabilizing the current proof path.
-/

namespace Erdos202

/-! ## Source-aligned path parameters -/

/-! ## Startup scale estimates -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/LowerPathConstruction.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV lower construction, source-aligned rooted path family.

This file builds on `LowerPathScales.lean` and defines the finite objects for
the BFV-compatible lower-bound refactor.  It is intentionally not wired into
`LowerBoundInput.lean` yet: the live lower theorem still uses
`LowerConstruction.lean`.  The point here is to grow a fully proved replacement
around the corrected path scales.
-/

namespace Erdos202

/-! ## Path choices and moduli -/

/-! ## Eventual separation and root coprimality -/

/-! ## CRT modulus skeleton -/

/-! ## CRT targets and residues -/

/-! ## From the source-aligned path family to lower-bound input -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/LowerBoundInput.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV lower-bound theorem.

This file proves the theorem with the same signature as
`Erdos202.bfv_lower_bound_input`, using the source-aligned rooted path lower
construction from `LowerPathConstruction.lean`.
-/

/-! =============================================================
    Section from: Erdos/P202/BFVInputs.lean
    ============================================================= -/

/-
Erdős Problem 202 — BFV inputs layer.

The BFV (de la Bretèche–Ford–Vandehey) input interface used by
the descending chain:

  * `bfv_omega_count_input`       : count of `n ≤ y` with `omega n = K - W`,
                                     uniform in K, W in the BFV range.
  * `bfv_lower_bound_input`       : matching lower bound `f(N) ≥ N · L(-(1+ε), N)`.

The omega-count and lower-bound historical names are theorem aliases to the
current BFV subdirectory replacements.  The pruning theorem is proved in
`Erdos.P202.BFV.Pruning`, which imports this file for the `PrunedData`
structure.
-/

namespace Erdos202

/-! ## §1 The pruned-data structure -/

/-! ## §2 BFV ω-count estimate -/

/-! ## §3 BFV lower-bound construction -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/P202Chain.lean
    ============================================================= -/

/-
Erdős Problem 202 — Descending chain.

Heart of the new contribution. Builds an `R`-step chain of pairwise coprime
prime-power blocks `P_1, …, P_R` such that every surviving modulus has
`P_{≤r}` as an exact divisor, residues agree mod `P_{≤r}`, and the size
inequality (PDF eq. 9)

  P_r ≤ (N / |Q'|) · exp((-d/2 + ε) Z) · (log N)^{W_{r-1}/2} · LowerOrder(N, ω(P_{≤r}))

holds at each step.

Combines the gcd criterion (`P202Basic.lean`), the dense-core lemma
(`SpreadCore.lean`), and the BFV ω-count input (`BFVInputs.lean`).
-/

namespace Erdos202

/-! ## §0 Weighted pigeonhole -/

/-! ## §1 The chain state -/

/-! ## §2 Initial state -/

/-! ## §3 Structural chain step -/

/-! ## §4 Chain step -/

/-! ## §5 The chain inequality (telescoped) -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/Filtering.lean
    ============================================================= -/

/-
Erdos Problem 202 -- finite filtering helpers for BFV pruning.

These lemmas are deliberately elementary.  They isolate the finite-set
bookkeeping used by the pruning step from the analytic BFV estimates.
-/

namespace Erdos202

/-! ## Removing a small bad set -/

/-! ## Pigeonhole over a finite range -/

/-! ## Choosing one representative per fiber -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/BFV/RadMultiplicity.lean
    ============================================================= -/

/-
Erdos Problem 202 -- radical multiplicity in BFV pruning.

For fixed radical, fixed omega, and bounded `hExp`, BFV Lemma 3.3 gives a
finite multiplicity bound.  This is a finite combinatorial theorem, but the
full exponent-vector encoding is kept isolated here so the final pruning file
only consumes a single clean interface.
-/

/-! =============================================================
    Section from: Erdos/P202/BFV/HExpRare.lean
    ============================================================= -/

/-
Erdos Problem 202 -- rarity of large hExp values in BFV pruning.

The paper-shaped BFV Lemma 3.2 estimate is isolated as a named theorem stub.
The super-`L` consumer form used by pruning is proved from that estimate by
explicit scale algebra.
-/

/-! =============================================================
    Section from: Erdos/P202/BFV/Pruning.lean
    ============================================================= -/

/-
Erdos Problem 202 -- BFV pruning theorem.

This file proves `bfv_pruning_theorem`, the pruning interface consumed by the
upper-bound argument.
-/

namespace Erdos202

/-!
The pruning proof uses the following BFV-local inputs:

* `bfv_lower_bound_theorem` to compare deleted sets with a near-extremal `Q`.
* `bfv_omega_tail_theorem` to delete the large-omega tail.
* `hExp_rare_count_rankin_squarefull` to delete large hExp values.
* `rad_multiplicity_bfv33` and `choose_one_per_fiber_card_lower` to choose one
  representative per radical.

The remaining work in this file is epsilon bookkeeping: each deletion and each
pigeonhole loss is bounded by a small `Lscale(η, N)` factor, and the factors are
combined with `Lscale_add`.
-/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/P202Optimization.lean
    ============================================================= -/

/-
Erdős Problem 202 — Final optimization layer.

Converts the chain inequality into the upper bound `f(N) ≤ N · L(-(1-ε), N)`.

Key explicit replacements (versus the PDF):

  * `(π²/6)`-constants → `2`, via the elementary `∑_{ν=1}^m 1/ν² ≤ 2`.
  * `T = ∑ W_{r-1}` is bounded by `R K - R(R-1)/2` (no informal `O(R)`).
  * The single inequality `c σ - c²/4 ≤ σ²` is a square-completion.

The `o(1)` of the PDF is replaced by an explicit `η`-quantifier:
"for every `η > 0`, eventually `1 - η ≤ c σ_N - c²/4 + η`".
-/

namespace Erdos202

/-! ## §1 Explicit elementary inequalities -/

/-! ## §2 The σ-bookkeeping -/

/-! ## §3 The upper bound -/

end Erdos202

/-! =============================================================
    Section from: Erdos/P202/P202Main.lean
    ============================================================= -/

/-
Erdős Problem 202 — Main theorem.

Combines:
  * upper bound from `Optimization.f_upper_bound`
    (Chain inequality + σ optimization, conditional on the BFV inputs and
     the spread-disjointness input),
  * lower bound from `bfv_lower_bound_theorem`.

The historical omega-count and lower-bound input names now point to theorem
aliases. The only project-level dependency is the Park--Pham threshold
package.

-/

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/Util/MertensThird.lean` -/

section
/-
Below you can find a formalization of (a version of) Mertens third theorem,
which is used in the conditional Lean proofs of Erdős Problems #237
(https://www.erdosproblems.com/237) and #1141
(https://www.erdosproblems.com/1141) that you can find here:

https://gist.githubusercontent.com/pitmonticone/8ea0d1cdb963b6213ac639b11d33f811/raw/98a5824d16da14313f65d77eeab5563dd874613a/Erdos237.lean

https://github.com/yuta0x89/ErdosProblems/blob/9eebc7a51466e6ad1b57318302cdc821d30df4ff/Erdos1141.lean

The formalization of Mertens third theorem was obtained by Aristotle from Harmonic (aristotle-harmonic@harmonic.fun).

-/

set_option maxRecDepth 4000

/-! # Lemma: Central Binomial Coefficient Bounds -/

/-! # LCM helpers -/

/-! # LCM Divisibility Lemmas -/

/-! # LCM Bound: L_n ≤ 4^n -/

/-! # Chebyshev ψ bound -/

/-! # S(n) Upper Bound -/

/-
S(n) ≤ (log(n!) + ψ(n)) / n
-/
/-! # Tail bound -/

/-
-log P(n) ≤ T(n) + 1/10 via log series truncation
-/
set_option maxHeartbeats 800000 in
-- The generated tail-bound proof uses large `norm_num` and summability terms.

/-! ### Helper lemmas for sumT_sub_199_bound -/

/-! # Finite Check -/

/-! # Main Theorem -/

end

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448/MeanValueSpecial448.lean` -/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos448.lean` -/

/-- Erdős Problem 448 has a negative answer: for some positive threshold,
the exceptional set has upper density strictly smaller than one. -/
theorem erdos_448 :
    ¬ ∀ ε : ℝ, 0 < ε →
      HasDensity {n : ℕ | (tauPlus n : ℝ) <
        ε * (n.divisors.card : ℝ)} 1 :=
  Erdos448FinalAssembly.erdos_448_of_naturalGrid_linear_moment
    Erdos448Prop3Assembly.naturalGridSelectedPair_eventually_linear_all_K

#print axioms erdos_448
-- 'Erdos448.erdos_448' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos448
