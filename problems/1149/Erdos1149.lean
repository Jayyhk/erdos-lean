import Mathlib
set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false

namespace Erdos1149

/-
# Erdős Problem 1149

Let $\alpha>0$ be a real number, not an integer. The density of integers $n\geq 1$ for which
$(n,\lfloor n^\alpha\rfloor)=1$ is $6/\pi^2$.

This is true, as Bergelson and Richter proved. `erdos_1149` shows that for every real $\alpha > 0$
that is not an integer, the set of $n \geq 1$ with $(n, \lfloor n^\alpha \rfloor) = 1$ has natural
density $6/\pi^2$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos1149.lean`), with Codex and GPT-5.6
Sol as formal authors; the 643 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. One upstream proof
that does not compile in this single-file form was repaired, changing tactic steps only. Proofs in 2
upstream modules that do not compile at plby's pinned Lean and Mathlib versions were repaired,
changing tactic steps only. No mathematical content is changed.

Declarations that `erdos_1149` does not depend on have been removed.
-/
/-! ### Upstream module `Util/Density.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

open _root_.Set in
/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev _root_.Set.partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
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
def _root_.Set.HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end

/-! ### Upstream module `ErdosProblems/Erdos1149/Mobius.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Möbius identities for Erdős Problem 1149

The analytic constant and the finite coprimality indicator are proved here
without importing the much larger existing Erdős 1102 development.
-/

section

open scoped ArithmeticFunction.Moebius LSeries.notation
open _root_.Filter

/-- The absolutely convergent Möbius Dirichlet series at two has value
`6 / π²`. -/
theorem mobius_div_sq_hasSum :
    HasSum (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2)
      (6 / Real.pi ^ 2) := by
  have hs : (1 : ℝ) < ((2 : ℂ).re) := by norm_num
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at hmul
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hL : L ↗ArithmeticFunction.moebius (2 : ℂ) =
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    apply (mul_left_cancel₀
      (div_ne_zero (pow_ne_zero 2 hpi) (by norm_num : (6 : ℂ) ≠ 0)))
    rw [hmul]
    push_cast
    field_simp
  have hsum :=
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  rw [hL] at hsum
  apply Complex.hasSum_ofReal.mp
  exact HasSum.congr_fun hsum (fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, ArithmeticFunction.moebius]
    · simp [LSeries.term, hn])

/-- Möbius inversion for the indicator of coprimality, in integer form. -/
theorem coprime_indicator_mobius (n m : ℕ) :
    (if n.Coprime m then 1 else 0 : ℤ) =
      ∑ d ∈ (Nat.gcd n m).divisors, ArithmeticFunction.moebius d := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Möbius inversion for the indicator of coprimality, cast to `ℝ`. -/
theorem coprime_indicator_mobius_real (n m : ℕ) :
    (if n.Coprime m then 1 else 0 : ℝ) =
      ∑ d ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius d : ℝ) := by
  exact_mod_cast coprime_indicator_mobius n m

/-- Divisors of `gcd g Q`, expressed inside the fixed divisor set of `Q`. -/
theorem gcd_divisors_eq_divisors_filter {g Q : ℕ} (hQ : Q ≠ 0) :
    (Nat.gcd g Q).divisors = Q.divisors.filter (fun d ↦ d ∣ g) := by
  ext d
  have hg : Nat.gcd g Q ≠ 0 :=
    (Nat.gcd_pos_of_pos_right g (Nat.pos_of_ne_zero hQ)).ne'
  simp only [Nat.mem_divisors, Finset.mem_filter,
    Nat.dvd_gcd_iff]
  aesop

/-- Finite Möbius expansion of avoidance of all prime factors of `Q`. -/
theorem finite_sieve_indicator_mobius {g Q : ℕ} (hQ : Q ≠ 0) :
    (if g.Coprime Q then 1 else 0 : ℝ) =
      ∑ d ∈ Q.divisors.filter (fun d ↦ d ∣ g),
        (ArithmeticFunction.moebius d : ℝ) := by
  rw [coprime_indicator_mobius_real, gcd_divisors_eq_divisors_filter hQ]

/-- Absolute summability of the Möbius Dirichlet series at two. -/
theorem mobius_abs_div_sq_summable :
    Summable
      (fun n : ℕ ↦ |(ArithmeticFunction.moebius n : ℝ)| / (n : ℝ) ^ 2) := by
  simpa [Real.norm_eq_abs, abs_div] using
    (summable_norm_iff.mpr mobius_div_sq_hasSum.summable)

/-- The divisor sets of `D!` exhaust every positive integer.  Since the
zero term of the Möbius series vanishes, their partial sums converge to the
same value as the full unconditional sum. -/
theorem mobius_div_sq_factorial_divisor_sums_tendsto :
    Tendsto
      (fun D : ℕ ↦ ∑ d ∈ D.factorial.divisors,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
      atTop (nhds (6 / Real.pi ^ 2)) := by
  let F : ℕ → Finset ℕ := fun D ↦ insert 0 D.factorial.divisors
  have hF : Tendsto F atTop atTop := by
    rw [tendsto_atTop]
    intro s
    filter_upwards [eventually_ge_atTop (∑ n ∈ s, n)] with D hD
    intro n hn
    by_cases hn0 : n = 0
    · simp [F, hn0]
    have hnle : n ≤ ∑ k ∈ s, k := by
      simpa using (Finset.single_le_sum (s := s) (f := fun k : ℕ ↦ k)
        (fun k _ ↦ Nat.zero_le k) hn)
    have hndvd : n ∣ D.factorial :=
      Nat.dvd_factorial (Nat.pos_of_ne_zero hn0) (hnle.trans hD)
    simp [F, hn0, Nat.mem_divisors, hndvd, Nat.factorial_ne_zero]
  have hs := mobius_div_sq_hasSum
  rw [HasSum] at hs
  have hcomp := hs.comp hF
  convert hcomp using 1
  funext D
  simp [F, ArithmeticFunction.moebius]

end

end

/-! ### Upstream module `ErdosProblems/Erdos1149/Sieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Abstract density assembly for Erdős Problem 1149

This file contains only the limit-theoretic sieve assembly.  Its hypotheses
are the finite-prime approximations and their uniformly negligible excess.
-/

section

open _root_.Filter
/-- Number of indices in the zero-based prefix `[0,N)` satisfying `P`. -/
noncomputable def prefixCount (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter P).card

/-- Normalized zero-based prefix count. -/
noncomputable def prefixRatio (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (prefixCount P N : ℝ) / N

/-- Set-cardinality presentation of `prefixCount`. -/
lemma prefixCount_eq_ncard (P : ℕ → Prop) (N : ℕ) :
    prefixCount P N = ({n | P n} ∩ Set.Iio N).ncard := by
  classical
  unfold prefixCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- The local event that the fixed integer `d` divides the positive value
indexed by `n`. -/
def localDivisorEvent (ξ : ℕ → ℕ) (d n : ℕ) : Prop :=
  0 < n ∧ d ∣ ξ n

/-- The outer approximation in which all prime factors up to `D` are
excluded at once by coprimality with `D!`. -/
def factorialCutoffEvent (ξ : ℕ → ℕ) (D n : ℕ) : Prop :=
  0 < n ∧ (ξ n).Coprime D.factorial

/-- The exact event `ξ n = 1` on positive indices. -/
def exactOneEvent (ξ : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ξ n = 1

/-- The error event left after removing all prime factors at most `D`. -/
def largePrimeEvent (ξ : ℕ → ℕ) (D n : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℕ, p.Prime ∧ D < p ∧ p ∣ ξ n

instance (ξ : ℕ → ℕ) (d n : ℕ) : Decidable (localDivisorEvent ξ d n) := by
  unfold localDivisorEvent
  infer_instance

instance (ξ : ℕ → ℕ) (D n : ℕ) : Decidable (factorialCutoffEvent ξ D n) := by
  unfold factorialCutoffEvent
  infer_instance

/-- An exact-one value survives every factorial cutoff. -/
lemma exactOneEvent_subset_factorialCutoffEvent (ξ : ℕ → ℕ) (D : ℕ) :
    {n | exactOneEvent ξ n} ⊆ {n | factorialCutoffEvent ξ D n} := by
  rintro n ⟨hn, hξ⟩
  refine ⟨hn, ?_⟩
  simp [hξ]

/-- A value which survives the cutoff but is not one has a prime factor
strictly larger than the cutoff. -/
lemma factorialCutoffEvent_diff_exactOneEvent_subset_largePrimeEvent
    (ξ : ℕ → ℕ) (D : ℕ) :
    {n | factorialCutoffEvent ξ D n} \ {n | exactOneEvent ξ n} ⊆
      {n | largePrimeEvent ξ D n} := by
  rintro n ⟨⟨hn, hcop⟩, hnot⟩
  have hξne : ξ n ≠ 1 := by
    intro hξ
    exact hnot ⟨hn, hξ⟩
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hξne
  refine ⟨hn, p, hp, ?_, hpdvd⟩
  have hpcop : p.Coprime D.factorial := hcop.coprime_dvd_left hpdvd
  have hpnot : ¬p ∣ D.factorial := hp.coprime_iff_not_dvd.mp hpcop
  exact lt_of_not_ge (fun hpD ↦ hpnot (hp.dvd_factorial.mpr hpD))

/-- At every finite prefix, the factorial-cutoff ratio exceeds the exact-one
ratio by at most the large-prime error ratio. -/
theorem factorialCutoff_prefixRatio_sub_exactOne_bounds
    (ξ : ℕ → ℕ) (D N : ℕ) :
    0 ≤ prefixRatio (factorialCutoffEvent ξ D) N -
        prefixRatio (exactOneEvent ξ) N ∧
    prefixRatio (factorialCutoffEvent ξ D) N -
        prefixRatio (exactOneEvent ξ) N ≤
      prefixRatio (largePrimeEvent ξ D) N := by
  let A : Set ℕ := {n | factorialCutoffEvent ξ D n} ∩ Set.Iio N
  let B : Set ℕ := {n | exactOneEvent ξ n} ∩ Set.Iio N
  let T : Set ℕ := {n | largePrimeEvent ξ D n} ∩ Set.Iio N
  have hBA : B ⊆ A := by
    rintro n ⟨hnB, hnN⟩
    exact ⟨exactOneEvent_subset_factorialCutoffEvent ξ D hnB, hnN⟩
  have hdiff : A \ B ⊆ T := by
    rintro n ⟨⟨hnA, hnN⟩, hnB⟩
    refine ⟨factorialCutoffEvent_diff_exactOneEvent_subset_largePrimeEvent
      ξ D ⟨hnA, ?_⟩, hnN⟩
    intro hexact
    exact hnB ⟨hexact, hnN⟩
  have hAfin : A.Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  have hTfin : T.Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  have hdecompNat : (A \ B).ncard + B.ncard = A.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hBA hAfin
  have hdiffNat : (A \ B).ncard ≤ T.ncard :=
    Set.ncard_le_ncard hdiff hTfin
  have hdecompReal : ((A \ B).ncard : ℝ) + B.ncard = A.ncard := by
    exact_mod_cast hdecompNat
  have hdiffReal : ((A \ B).ncard : ℝ) ≤ T.ncard := by
    exact_mod_cast hdiffNat
  rw [prefixRatio, prefixRatio, prefixRatio,
    prefixCount_eq_ncard, prefixCount_eq_ncard, prefixCount_eq_ncard]
  change 0 ≤ (A.ncard : ℝ) / N - (B.ncard : ℝ) / N ∧
    (A.ncard : ℝ) / N - (B.ncard : ℝ) / N ≤ (T.ncard : ℝ) / N
  constructor
  · apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    linarith
  · calc
      (A.ncard : ℝ) / N - (B.ncard : ℝ) / N =
          ((A \ B).ncard : ℝ) / N := by rw [← hdecompReal]; ring
      _ ≤ (T.ncard : ℝ) / N :=
        div_le_div_of_nonneg_right hdiffReal (Nat.cast_nonneg N)

/-- Pointwise finite Möbius expansion of a factorial cutoff. -/
lemma factorialCutoff_indicator_eq_mobius_sum (ξ : ℕ → ℕ)
    (D n : ℕ) :
    (if factorialCutoffEvent ξ D n then 1 else 0 : ℝ) =
      ∑ d ∈ D.factorial.divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          (if localDivisorEvent ξ d n then 1 else 0) := by
  classical
  by_cases hn : 0 < n
  · simp only [factorialCutoffEvent, localDivisorEvent, hn, true_and]
    rw [finite_sieve_indicator_mobius (Nat.factorial_ne_zero D)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdiv : d ∣ ξ n <;> simp [hdiv]
  · simp [factorialCutoffEvent, localDivisorEvent, hn]

/-- The exact finite-count identity obtained by summing the pointwise
factorial-cutoff expansion and interchanging two finite sums. -/
lemma factorialCutoff_prefixCount_eq_mobius_sum (ξ : ℕ → ℕ)
    (D N : ℕ) :
    (prefixCount (factorialCutoffEvent ξ D) N : ℝ) =
      ∑ d ∈ D.factorial.divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          (prefixCount (localDivisorEvent ξ d) N : ℝ) := by
  classical
  calc
    (prefixCount (factorialCutoffEvent ξ D) N : ℝ) =
        ∑ n ∈ Finset.range N,
          (if factorialCutoffEvent ξ D n then 1 else 0 : ℝ) := by
      rw [Finset.sum_boole]
      norm_cast
      apply congrArg Finset.card
      apply Finset.ext
      intro n
      simp
    _ = ∑ n ∈ Finset.range N, ∑ d ∈ D.factorial.divisors,
          (ArithmeticFunction.moebius d : ℝ) *
            (if localDivisorEvent ξ d n then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact factorialCutoff_indicator_eq_mobius_sum ξ D n
    _ = ∑ d ∈ D.factorial.divisors, ∑ n ∈ Finset.range N,
          (ArithmeticFunction.moebius d : ℝ) *
            (if localDivisorEvent ξ d n then 1 else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ d ∈ D.factorial.divisors,
          (ArithmeticFunction.moebius d : ℝ) *
            (prefixCount (localDivisorEvent ξ d) N : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_boole]
      norm_cast
      apply congrArg Finset.card
      apply Finset.ext
      intro n
      simp

/-- Normalized form of `factorialCutoff_prefixCount_eq_mobius_sum`. -/
lemma factorialCutoff_prefixRatio_eq_mobius_sum (ξ : ℕ → ℕ)
    (D N : ℕ) :
    prefixRatio (factorialCutoffEvent ξ D) N =
      ∑ d ∈ D.factorial.divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          prefixRatio (localDivisorEvent ξ d) N := by
  rw [prefixRatio, factorialCutoff_prefixCount_eq_mobius_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [prefixRatio]
  ring

/-- Fixed local divisor densities give the density of every fixed factorial
prime cutoff by finite Möbius inversion. -/
theorem factorialCutoff_tendsto_of_localDivisor_tendsto (ξ : ℕ → ℕ)
    (hlocal : ∀ d, 0 < d →
      Tendsto (prefixRatio (localDivisorEvent ξ d)) atTop
        (nhds ((d : ℝ)⁻¹ ^ 2))) (D : ℕ) :
    Tendsto (prefixRatio (factorialCutoffEvent ξ D)) atTop
      (nhds (∑ d ∈ D.factorial.divisors,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)) := by
  have hsum : Tendsto
      (fun N ↦ ∑ d ∈ D.factorial.divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          prefixRatio (localDivisorEvent ξ d) N)
      atTop
      (nhds (∑ d ∈ D.factorial.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ)⁻¹ ^ 2))) := by
    apply tendsto_finsetSum
    intro d hd
    exact tendsto_const_nhds.mul (hlocal d (Nat.pos_of_dvd_of_pos
      (Nat.dvd_of_mem_divisors hd) (Nat.factorial_pos D)))
  convert hsum using 1
  · funext N
    exact factorialCutoff_prefixRatio_eq_mobius_sum ξ D N
  · congr 1
    apply Finset.sum_congr rfl
    intro d hd
    rw [inv_pow]
    ring

/-- If `a D` is an outer approximation to `b`, its limit `c D` tends to `L`,
and the excess `a D - b` is uniformly negligible as `D → ∞`, then `b → L`.

This is the precise two-limit squeeze used to remove the finite prime cutoff.
-/
theorem tendsto_of_outer_approximants
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (L : ℝ)
    (hc : Tendsto c atTop (nhds L))
    (ha : ∀ D, Tendsto (a D) atTop (nhds (c D)))
    (hbound : ∀ D N, 0 ≤ a D N - b N ∧ a D N - b N ≤ r D N)
    (htail : ∀ ε > 0, ∃ D₀, ∀ D ≥ D₀,
      ∀ᶠ N : ℕ in atTop, r D N < ε) :
    Tendsto b atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨Dc, hDc⟩ := Metric.tendsto_atTop.mp hc (ε / 3) hthird
  obtain ⟨Dt, hDt⟩ := htail (ε / 3) hthird
  let D := max Dc Dt
  have hcD : dist (c D) L < ε / 3 := hDc D (le_max_left _ _)
  have haD : ∀ᶠ N : ℕ in atTop, dist (a D N) (c D) < ε / 3 :=
    (ha D).eventually (Metric.ball_mem_nhds _ hthird)
  have htD : ∀ᶠ N : ℕ in atTop, r D N < ε / 3 :=
    hDt D (le_max_right _ _)
  have hall : ∀ᶠ N : ℕ in atTop, dist (b N) L < ε := by
    filter_upwards [haD, htD] with N haN htN
    rw [Real.dist_eq] at haN hcD ⊢
    have habs : |a D N - b N| < ε / 3 := by
      rw [abs_of_nonneg (hbound D N).1]
      exact (hbound D N).2.trans_lt htN
    calc
      |b N - L| =
          |-(a D N - b N) + (a D N - c D) + (c D - L)| := by ring_nf
      _ ≤ |a D N - b N| + |a D N - c D| + |c D - L| := by
        calc
          |-(a D N - b N) + (a D N - c D) + (c D - L)|
              ≤ |-(a D N - b N) + (a D N - c D)| + |c D - L| :=
                abs_add_le _ _
          _ ≤ (|-(a D N - b N)| + |a D N - c D|) + |c D - L| := by
                gcongr
                exact abs_add_le _ _
          _ = |a D N - b N| + |a D N - c D| + |c D - L| := by
                rw [abs_neg]
      _ < ε := by linarith
  exact Filter.eventually_atTop.mp hall

/-- Abstract factorial-cutoff sieve.  Fixed local divisor densities and a
uniformly negligible large-prime event imply density `6 / π²` for the
exact-one event. -/
theorem exactOne_tendsto_of_localDivisor_and_largePrime
    (ξ : ℕ → ℕ)
    (hlocal : ∀ d, 0 < d →
      Tendsto (prefixRatio (localDivisorEvent ξ d)) atTop
        (nhds ((d : ℝ)⁻¹ ^ 2)))
    (htail : ∀ ε > 0, ∃ D₀, ∀ D ≥ D₀,
      ∀ᶠ N : ℕ in atTop, prefixRatio (largePrimeEvent ξ D) N < ε) :
    Tendsto (prefixRatio (exactOneEvent ξ)) atTop
      (nhds (6 / Real.pi ^ 2)) := by
  apply tendsto_of_outer_approximants
    (a := fun D ↦ prefixRatio (factorialCutoffEvent ξ D))
    (b := prefixRatio (exactOneEvent ξ))
    (r := fun D ↦ prefixRatio (largePrimeEvent ξ D))
    (c := fun D ↦ ∑ d ∈ D.factorial.divisors,
      (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
    (L := 6 / Real.pi ^ 2)
  · exact mobius_div_sq_factorial_divisor_sums_tendsto
  · exact factorialCutoff_tendsto_of_localDivisor_tendsto ξ hlocal
  · exact factorialCutoff_prefixRatio_sub_exactOne_bounds ξ
  · exact htail

end

end

/-! ### Upstream module `ErdosProblems/Erdos1149/RestrictedWeyl.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Lightweight restricted Weyl differencing

This file isolates the purely finite, complex-valued restricted-interval
Weyl machinery used by the proof of Erdős Problem 1149.  In contrast with
the corresponding development for Problem 387, it has no rational-function,
`ZMod`, conductor-elimination, or Waring-theory dependencies.

The sequence is only assumed to take values in the closed complex unit ball.
The exact cost of translating a prefix is retained, and the one-step estimate
is iterated over a finite tree of prescribed off-diagonal shifts.
-/

section

open scoped BigOperators ComplexConjugate

namespace RestrictedWeyl

/-- A correlation between two translates by multiples of one step. -/
def translatedPairCorrelation
    (z : ℕ → ℂ) (d k l x : ℕ) : ℂ :=
  z (x + k * d) * conj (z (x + l * d))

/-- Successive prescribed pair correlations.  A record `(d,k,l)` applies
the two translates `k*d` and `l*d` to the correlation constructed from the
tail of the history. -/
def iteratedPairCorrelation
    (z : ℕ → ℂ) : List (ℕ × ℕ × ℕ) → ℕ → ℂ
  | [], x => z x
  | (d, k, l) :: hs, x =>
      translatedPairCorrelation (iteratedPairCorrelation z hs) d k l x

/-- Pair correlation preserves the pointwise unit-ball condition. -/
theorem norm_iteratedPairCorrelation_le_one
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    (hs : List (ℕ × ℕ × ℕ)) (x : ℕ) :
    ‖iteratedPairCorrelation z hs x‖ ≤ 1 := by
  induction hs generalizing x with
  | nil => exact hz x
  | cons h hs ih =>
      rcases h with ⟨d, k, l⟩
      simp only [iteratedPairCorrelation, translatedPairCorrelation,
        norm_mul, Complex.norm_conj]
      calc
        ‖iteratedPairCorrelation z hs (x + k * d)‖ *
            ‖iteratedPairCorrelation z hs (x + l * d)‖ ≤ 1 * 1 :=
          mul_le_mul (ih _) (ih _) (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num

/-- Exact difference between an interval sum and its translate.  Only the
initial and terminal boundary pieces remain. -/
theorem sum_range_sub_sum_range_translate
    (z : ℕ → ℂ) (P s : ℕ) :
    (∑ x ∈ Finset.range P, z x) -
        (∑ x ∈ Finset.range P, z (x + s)) =
      (∑ x ∈ Finset.range s, z x) -
        ∑ x ∈ Finset.range s, z (P + x) := by
  have hleft := Finset.sum_range_add z P s
  have hright :
      (∑ x ∈ Finset.range (P + s), z x) =
        (∑ x ∈ Finset.range s, z x) +
          ∑ x ∈ Finset.range P, z (x + s) := by
    simpa [add_comm] using Finset.sum_range_add z s P
  linear_combination -hleft + hright

/-- Translating an interval by `s` changes a sum of unit-ball terms by at
most `2s`. -/
theorem norm_sum_range_sub_translate_le
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (P s : ℕ) :
    ‖(∑ x ∈ Finset.range P, z x) -
        ∑ x ∈ Finset.range P, z (x + s)‖ ≤ 2 * s := by
  rw [sum_range_sub_sum_range_translate]
  calc
    ‖(∑ x ∈ Finset.range s, z x) -
        ∑ x ∈ Finset.range s, z (P + x)‖ ≤
      ‖∑ x ∈ Finset.range s, z x‖ +
        ‖∑ x ∈ Finset.range s, z (P + x)‖ := norm_sub_le _ _
    _ ≤ (∑ _x ∈ Finset.range s, (1 : ℝ)) +
        ∑ _x ∈ Finset.range s, (1 : ℝ) := by
      gcongr
      · exact (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun x _hx ↦ hz x)
      · exact (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun x _hx ↦ hz (P + x))
    _ = 2 * s := by simp; ring

/-- Exact boundary budget for averaging the translates `k*d`, `k<K`. -/
def boundaryBudget (K d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, 2 * ((k * d : ℕ) : ℝ)

theorem boundaryBudget_nonneg (K d : ℕ) :
    0 ≤ boundaryBudget K d := by
  unfold boundaryBudget
  positivity

/-- The averaged translated interval sum differs from `K` copies of the
original sum by at most the explicit boundary budget. -/
theorem norm_card_mul_sum_sub_shiftAverage_le
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (P K d : ℕ) :
    ‖(K : ℂ) * (∑ x ∈ Finset.range P, z x) -
        ∑ x ∈ Finset.range P, ∑ k ∈ Finset.range K,
          z (x + k * d)‖ ≤ boundaryBudget K d := by
  rw [Finset.sum_comm]
  have heq :
      (K : ℂ) * (∑ x ∈ Finset.range P, z x) -
          ∑ k ∈ Finset.range K, ∑ x ∈ Finset.range P,
            z (x + k * d) =
        ∑ k ∈ Finset.range K,
          ((∑ x ∈ Finset.range P, z x) -
            ∑ x ∈ Finset.range P, z (x + k * d)) := by
    simp_rw [Finset.sum_sub_distrib]
    simp
  rw [heq]
  calc
    ‖∑ k ∈ Finset.range K,
        ((∑ x ∈ Finset.range P, z x) -
          ∑ x ∈ Finset.range P, z (x + k * d))‖ ≤
      ∑ k ∈ Finset.range K,
        ‖(∑ x ∈ Finset.range P, z x) -
          ∑ x ∈ Finset.range P, z (x + k * d)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range K, 2 * ((k * d : ℕ) : ℝ) := by
      exact Finset.sum_le_sum fun k _hk ↦
        norm_sum_range_sub_translate_le z hz P (k * d)
    _ = boundaryBudget K d := rfl

/-- A convenient upper bound for the boundary budget. -/
theorem boundaryBudget_le (K d : ℕ) :
    boundaryBudget K d ≤ 2 * K ^ 2 * d := by
  unfold boundaryBudget
  calc
    (∑ k ∈ Finset.range K, 2 * ((k * d : ℕ) : ℝ)) ≤
        ∑ _k ∈ Finset.range K, 2 * ((K * d : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      exact_mod_cast Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right d (Finset.mem_range.mp hk).le)
    _ = 2 * K ^ 2 * d := by
      simp
      ring

/-- Expansion of the energy of the restricted shift average. -/
theorem sum_shiftAverage_mul_conj_eq_pairCorrelations
    (z : ℕ → ℂ) (P K d : ℕ) :
    (∑ x ∈ Finset.range P,
        (∑ k ∈ Finset.range K, z (x + k * d)) *
          conj (∑ k ∈ Finset.range K, z (x + k * d))) =
      ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ∑ x ∈ Finset.range P,
          translatedPairCorrelation z d k l x := by
  simp_rw [map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _hl
  rfl

/-- Cauchy--Schwarz and the energy expansion for the restricted shift
average. -/
theorem norm_shiftAverage_sq_le_pairCorrelations
    (z : ℕ → ℂ) (P K d : ℕ) :
    ‖∑ x ∈ Finset.range P, ∑ k ∈ Finset.range K,
        z (x + k * d)‖ ^ 2 ≤
      P * ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ‖∑ x ∈ Finset.range P,
          translatedPairCorrelation z d k l x‖ := by
  let w : ℕ → ℂ := fun x ↦ ∑ k ∈ Finset.range K, z (x + k * d)
  have htriangle :
      ‖∑ x ∈ Finset.range P, w x‖ ≤
        ∑ x ∈ Finset.range P, ‖w x‖ := norm_sum_le _ _
  have hcauchy :
      (∑ x ∈ Finset.range P, ‖w x‖) ^ 2 ≤
        (P : ℝ) * ∑ x ∈ Finset.range P, ‖w x‖ ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq
      (s := Finset.range P) (f := fun x ↦ ‖w x‖))
  have henergy :
      (∑ x ∈ Finset.range P, ‖w x‖ ^ 2) ≤
        ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          ‖∑ x ∈ Finset.range P,
            translatedPairCorrelation z d k l x‖ := by
    have hexpand := sum_shiftAverage_mul_conj_eq_pairCorrelations z P K d
    have hreal :
        ‖∑ x ∈ Finset.range P, w x * conj (w x)‖ =
          ∑ x ∈ Finset.range P, ‖w x‖ ^ 2 := by
      have heq :
          (∑ x ∈ Finset.range P, w x * conj (w x)) =
            (((∑ x ∈ Finset.range P, ‖w x‖ ^ 2 : ℝ) : ℂ)) := by
        calc
          (∑ x ∈ Finset.range P, w x * conj (w x)) =
              ∑ x ∈ Finset.range P,
                (((‖w x‖ ^ 2 : ℝ) : ℂ)) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [Complex.mul_conj']
            norm_num
          _ = (((∑ x ∈ Finset.range P, ‖w x‖ ^ 2 : ℝ) : ℂ)) := by
            push_cast
            apply Finset.sum_congr rfl
            intro x _hx
            norm_num
      rw [heq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun _x _hx ↦ sq_nonneg _)]
    rw [← hreal]
    calc
      ‖∑ x ∈ Finset.range P, w x * conj (w x)‖ =
          ‖∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            ∑ x ∈ Finset.range P,
              translatedPairCorrelation z d k l x‖ := by
        rw [hexpand]
      _ ≤ ∑ k ∈ Finset.range K,
          ‖∑ l ∈ Finset.range K, ∑ x ∈ Finset.range P,
            translatedPairCorrelation z d k l x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          ‖∑ x ∈ Finset.range P,
            translatedPairCorrelation z d k l x‖ := by
        apply Finset.sum_le_sum
        intro k _hk
        exact norm_sum_le _ _
  calc
    ‖∑ x ∈ Finset.range P, ∑ k ∈ Finset.range K,
        z (x + k * d)‖ ^ 2 ≤
      (∑ x ∈ Finset.range P, ‖w x‖) ^ 2 := by
        simpa only [w] using
          (pow_le_pow_left₀ (norm_nonneg _) htriangle 2)
    _ ≤ (P : ℝ) * ∑ x ∈ Finset.range P, ‖w x‖ ^ 2 := hcauchy
    _ ≤ (P : ℝ) *
        ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          ‖∑ x ∈ Finset.range P,
            translatedPairCorrelation z d k l x‖ := by gcongr

/-- Sum of all genuinely off-diagonal restricted correlations. -/
noncomputable def offDiagonalCorrelationSum
    (z : ℕ → ℂ) (P K d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K,
    ∑ l ∈ (Finset.range K).erase k,
      ‖∑ x ∈ Finset.range P,
        translatedPairCorrelation z d k l x‖

/-- A diagonal correlation of unit-ball terms has the trivial interval
bound. -/
theorem norm_diagonalCorrelation_le
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    (P d k : ℕ) :
    ‖∑ x ∈ Finset.range P,
        translatedPairCorrelation z d k k x‖ ≤ P := by
  calc
    ‖∑ x ∈ Finset.range P,
        translatedPairCorrelation z d k k x‖ ≤
      ∑ x ∈ Finset.range P,
        ‖translatedPairCorrelation z d k k x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Finset.range P, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _hx
      unfold translatedPairCorrelation
      rw [norm_mul, Complex.norm_conj]
      calc
        ‖z (x + k * d)‖ * ‖z (x + k * d)‖ ≤ 1 * 1 :=
          mul_le_mul (hz _) (hz _) (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    _ = P := by simp

/-- Separate the diagonal pairs from the pair-correlation energy. -/
theorem sum_pairCorrelations_le_diagonal_add_offDiagonal
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    (P K d : ℕ) :
    (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ‖∑ x ∈ Finset.range P,
          translatedPairCorrelation z d k l x‖) ≤
      (K : ℝ) * P + offDiagonalCorrelationSum z P K d := by
  calc
    (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        ‖∑ x ∈ Finset.range P,
          translatedPairCorrelation z d k l x‖) =
      ∑ k ∈ Finset.range K,
        (‖∑ x ∈ Finset.range P,
            translatedPairCorrelation z d k k x‖ +
          ∑ l ∈ (Finset.range K).erase k,
            ‖∑ x ∈ Finset.range P,
              translatedPairCorrelation z d k l x‖) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.add_sum_erase _ _ hk]
    _ ≤ ∑ k ∈ Finset.range K,
        ((P : ℝ) +
          ∑ l ∈ (Finset.range K).erase k,
            ‖∑ x ∈ Finset.range P,
              translatedPairCorrelation z d k l x‖) := by
      apply Finset.sum_le_sum
      intro k _hk
      gcongr
      exact norm_diagonalCorrelation_le z hz P d k
    _ = (K : ℝ) * P + offDiagonalCorrelationSum z P K d := by
      unfold offDiagonalCorrelationSum
      simp_rw [Finset.sum_add_distrib]
      simp

/-- One exact restricted interval Weyl step, including the full translation
boundary loss. -/
theorem card_sq_mul_norm_sum_sq_le
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (P K d : ℕ) :
    (K : ℝ) ^ 2 * ‖∑ x ∈ Finset.range P, z x‖ ^ 2 ≤
      2 * ((P : ℝ) *
          ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            ‖∑ x ∈ Finset.range P,
              translatedPairCorrelation z d k l x‖ +
        boundaryBudget K d ^ 2) := by
  let S : ℂ := ∑ x ∈ Finset.range P, z x
  let A : ℂ := ∑ x ∈ Finset.range P, ∑ k ∈ Finset.range K,
    z (x + k * d)
  let B : ℝ := boundaryBudget K d
  have hboundary : ‖(K : ℂ) * S - A‖ ≤ B := by
    simpa only [S, A, B] using
      norm_card_mul_sum_sub_shiftAverage_le z hz P K d
  have hlinear : (K : ℝ) * ‖S‖ ≤ ‖A‖ + B := by
    calc
      (K : ℝ) * ‖S‖ = ‖(K : ℂ) * S‖ := by
        rw [norm_mul, Complex.norm_natCast]
      _ ≤ ‖(K : ℂ) * S - A‖ + ‖A‖ := by
        have h := norm_add_le ((K : ℂ) * S - A) A
        simpa only [sub_add_cancel] using h
      _ ≤ ‖A‖ + B := by linarith
  have hsquare :
      ((K : ℝ) * ‖S‖) ^ 2 ≤ (‖A‖ + B) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlinear 2
  have hA :
      ‖A‖ ^ 2 ≤ (P : ℝ) *
        ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          ‖∑ x ∈ Finset.range P,
            translatedPairCorrelation z d k l x‖ := by
    simpa only [A] using norm_shiftAverage_sq_le_pairCorrelations z P K d
  calc
    (K : ℝ) ^ 2 * ‖∑ x ∈ Finset.range P, z x‖ ^ 2 =
        ((K : ℝ) * ‖S‖) ^ 2 := by simp only [S]; ring
    _ ≤ (‖A‖ + B) ^ 2 := hsquare
    _ ≤ 2 * (‖A‖ ^ 2 + B ^ 2) := add_sq_le
    _ ≤ 2 * ((P : ℝ) *
          ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            ‖∑ x ∈ Finset.range P,
              translatedPairCorrelation z d k l x‖ + B ^ 2) := by
      gcongr
    _ = _ := rfl

/-- Diagonal/off-diagonal form of the exact restricted interval step. -/
theorem card_sq_mul_norm_sum_sq_le_offDiagonal
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (P K d : ℕ) :
    (K : ℝ) ^ 2 * ‖∑ x ∈ Finset.range P, z x‖ ^ 2 ≤
      2 * ((P : ℝ) *
          ((K : ℝ) * P + offDiagonalCorrelationSum z P K d) +
        boundaryBudget K d ^ 2) := by
  calc
    (K : ℝ) ^ 2 * ‖∑ x ∈ Finset.range P, z x‖ ^ 2 ≤
      2 * ((P : ℝ) *
          ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            ‖∑ x ∈ Finset.range P,
              translatedPairCorrelation z d k l x‖ +
        boundaryBudget K d ^ 2) :=
      card_sq_mul_norm_sum_sq_le z hz P K d
    _ ≤ 2 * ((P : ℝ) *
          ((K : ℝ) * P + offDiagonalCorrelationSum z P K d) +
        boundaryBudget K d ^ 2) := by
      gcongr
      exact sum_pairCorrelations_le_diagonal_add_offDiagonal z hz P K d

/-- Iteratable diagonal/off-diagonal recurrence. -/
theorem card_sq_mul_norm_iterated_sum_sq_le_offDiagonal
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    (hs : List (ℕ × ℕ × ℕ)) (P K d : ℕ) :
    (K : ℝ) ^ 2 *
        ‖∑ x ∈ Finset.range P, iteratedPairCorrelation z hs x‖ ^ 2 ≤
      2 * ((P : ℝ) *
          ((K : ℝ) * P +
            offDiagonalCorrelationSum
              (iteratedPairCorrelation z hs) P K d) +
        boundaryBudget K d ^ 2) := by
  exact card_sq_mul_norm_sum_sq_le_offDiagonal
    (iteratedPairCorrelation z hs)
    (norm_iteratedPairCorrelation_le_one z hz hs) P K d

/-- A prescribed differencing step. -/
structure ConductorStep where
  shiftCount : ℕ
  stepSize : ℕ
  shiftCount_pos : 0 < shiftCount

/-- Histories are listed in the same order as `iteratedPairCorrelation`:
the most recently chosen step is prepended. -/
abbrev History := List (ℕ × ℕ × ℕ)

/-- All ordered genuinely off-diagonal pairs of shifts below `K`. -/
def offDiagonalPairs (K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range K).product (Finset.range K)).filter fun kl ↦ kl.1 ≠ kl.2

@[simp] theorem mem_offDiagonalPairs_iff {K k l : ℕ} :
    (k, l) ∈ offDiagonalPairs K ↔ k < K ∧ l < K ∧ k ≠ l := by
  simp [offDiagonalPairs, and_assoc]

/-- The immediate children of a history at one conductor step. -/
def offDiagonalChildren (s : ConductorStep) (hs : History) :
    Finset History :=
  (offDiagonalPairs s.shiftCount).image fun kl ↦
    (s.stepSize, kl.1, kl.2) :: hs

theorem cons_mem_offDiagonalChildren
    (s : ConductorStep) (hs : History) {k l : ℕ}
    (hk : k < s.shiftCount) (hl : l < s.shiftCount) (hne : k ≠ l) :
    (s.stepSize, k, l) :: hs ∈ offDiagonalChildren s hs := by
  apply Finset.mem_image.mpr
  exact ⟨(k, l), mem_offDiagonalPairs_iff.mpr ⟨hk, hl, hne⟩, rfl⟩

/-- The leaves obtained after applying every prescribed step. -/
def offDiagonalHistoryLeaves :
    List ConductorStep → History → Finset History
  | [], hs => {hs}
  | s :: ss, hs =>
      (offDiagonalChildren s hs).biUnion fun hs' ↦
        offDiagonalHistoryLeaves ss hs'

/-- The right-hand side of one restricted Weyl step after every child norm
has been bounded by `next`. -/
def stepRadicand (P : ℕ) (s : ConductorStep) (next : ℝ) : ℝ :=
  2 * ((P : ℝ) *
      ((s.shiftCount : ℝ) * P +
        (s.shiftCount : ℝ) * (s.shiftCount - 1 : ℕ) * next) +
    boundaryBudget s.shiftCount s.stepSize ^ 2)

theorem stepRadicand_nonneg
    (P : ℕ) (s : ConductorStep) {next : ℝ} (hnext : 0 ≤ next) :
    0 ≤ stepRadicand P s next := by
  unfold stepRadicand
  positivity

/-- The recursive real envelope for a complete finite history tree. -/
noncomputable def finiteHistoryEnvelope (P : ℕ) (terminal : ℝ) :
    List ConductorStep → ℝ
  | [] => terminal
  | s :: ss =>
      Real.sqrt (stepRadicand P s (finiteHistoryEnvelope P terminal ss)) /
        s.shiftCount

theorem finiteHistoryEnvelope_nonneg
    (P : ℕ) {terminal : ℝ} (hterminal : 0 ≤ terminal)
    (steps : List ConductorStep) :
    0 ≤ finiteHistoryEnvelope P terminal steps := by
  induction steps with
  | nil => simpa [finiteHistoryEnvelope] using hterminal
  | cons s ss ih =>
      simp only [finiteHistoryEnvelope]
      positivity

/-- The off-diagonal correlation sum at a node is bounded by the number of
ordered off-diagonal children times a common child bound. -/
theorem offDiagonalCorrelationSum_le_children
    (z : ℕ → ℂ) (P : ℕ) (s : ConductorStep) (hs : History) {E : ℝ}
    (hchild : ∀ k ∈ Finset.range s.shiftCount,
      ∀ l ∈ (Finset.range s.shiftCount).erase k,
        ‖∑ x ∈ Finset.range P,
          iteratedPairCorrelation z ((s.stepSize, k, l) :: hs) x‖ ≤ E) :
    offDiagonalCorrelationSum (iteratedPairCorrelation z hs)
        P s.shiftCount s.stepSize ≤
      (s.shiftCount : ℝ) * (s.shiftCount - 1 : ℕ) * E := by
  unfold offDiagonalCorrelationSum
  calc
    (∑ k ∈ Finset.range s.shiftCount,
        ∑ l ∈ (Finset.range s.shiftCount).erase k,
          ‖∑ x ∈ Finset.range P,
            translatedPairCorrelation
              (iteratedPairCorrelation z hs) s.stepSize k l x‖) ≤
        ∑ k ∈ Finset.range s.shiftCount,
          ∑ _l ∈ (Finset.range s.shiftCount).erase k, E := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      simpa only [iteratedPairCorrelation, translatedPairCorrelation] using
        hchild k hk l hl
    _ = (s.shiftCount : ℝ) * (s.shiftCount - 1 : ℕ) * E := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (∑ k ∈ Finset.range s.shiftCount,
            (((Finset.range s.shiftCount).erase k).card : ℝ) * E) =
            ∑ _k ∈ Finset.range s.shiftCount,
              ((s.shiftCount - 1 : ℕ) : ℝ) * E := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.card_erase_of_mem hk, Finset.card_range]
        _ = _ := by simp; ring

/-- Honest finite iteration of the exact one-step inequality. -/
theorem norm_iteratedPrefix_le_finiteHistoryEnvelope
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    (P : ℕ) (steps : List ConductorStep) (hs : History)
    {terminal : ℝ} (hterminal_nonneg : 0 ≤ terminal)
    (hterminal : ∀ leaf ∈ offDiagonalHistoryLeaves steps hs,
      ‖∑ x ∈ Finset.range P,
        iteratedPairCorrelation z leaf x‖ ≤ terminal) :
    ‖∑ x ∈ Finset.range P,
      iteratedPairCorrelation z hs x‖ ≤
      finiteHistoryEnvelope P terminal steps := by
  induction steps generalizing hs with
  | nil =>
      simpa only [iteratedPairCorrelation, finiteHistoryEnvelope] using
        hterminal hs (by simp [offDiagonalHistoryLeaves])
  | cons s ss ih =>
      let E : ℝ := finiteHistoryEnvelope P terminal ss
      have hE : 0 ≤ E := finiteHistoryEnvelope_nonneg P hterminal_nonneg ss
      have hchildren : ∀ k ∈ Finset.range s.shiftCount,
          ∀ l ∈ (Finset.range s.shiftCount).erase k,
            ‖∑ x ∈ Finset.range P,
              iteratedPairCorrelation z
                ((s.stepSize, k, l) :: hs) x‖ ≤ E := by
        intro k hk l hl
        apply ih ((s.stepSize, k, l) :: hs)
        intro leaf hleaf
        apply hterminal leaf
        simp only [offDiagonalHistoryLeaves, Finset.mem_biUnion]
        refine ⟨(s.stepSize, k, l) :: hs, ?_, hleaf⟩
        obtain ⟨hlne, hlrange⟩ := Finset.mem_erase.mp hl
        exact cons_mem_offDiagonalChildren s hs
          (Finset.mem_range.mp hk) (Finset.mem_range.mp hlrange) hlne.symm
      have hoff :
          offDiagonalCorrelationSum (iteratedPairCorrelation z hs)
              P s.shiftCount s.stepSize ≤
            (s.shiftCount : ℝ) * (s.shiftCount - 1 : ℕ) * E :=
        offDiagonalCorrelationSum_le_children z P s hs hchildren
      have hstep :=
        card_sq_mul_norm_iterated_sum_sq_le_offDiagonal
          z hz hs P s.shiftCount s.stepSize
      have hrec :
          (s.shiftCount : ℝ) ^ 2 *
              ‖∑ x ∈ Finset.range P,
                iteratedPairCorrelation z hs x‖ ^ 2 ≤
            stepRadicand P s E := by
        calc
          _ ≤ 2 * ((P : ℝ) *
                ((s.shiftCount : ℝ) * P +
                  offDiagonalCorrelationSum
                    (iteratedPairCorrelation z hs)
                    P s.shiftCount s.stepSize) +
              boundaryBudget s.shiftCount s.stepSize ^ 2) := hstep
          _ ≤ stepRadicand P s E := by
            unfold stepRadicand
            gcongr
      have hK : 0 < (s.shiftCount : ℝ) := by
        exact_mod_cast s.shiftCount_pos
      have hrad : 0 ≤ stepRadicand P s E :=
        stepRadicand_nonneg P s hE
      have hsqrt :
          Real.sqrt (stepRadicand P s E) ^ 2 = stepRadicand P s E :=
        Real.sq_sqrt hrad
      rw [finiteHistoryEnvelope]
      apply (le_div_iff₀ hK).2
      have hnorm : 0 ≤ ‖∑ x ∈ Finset.range P,
          iteratedPairCorrelation z hs x‖ := norm_nonneg _
      have hsqrtnonneg : 0 ≤ Real.sqrt (stepRadicand P s E) :=
        Real.sqrt_nonneg _
      nlinarith

/-- Root-history form: the raw prefix of the original unit-ball sequence is
bounded by the finite recursive envelope. -/
theorem norm_rawPrefix_le_finiteHistoryEnvelope
    (z : ℕ → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    (P : ℕ) (steps : List ConductorStep)
    {terminal : ℝ} (hterminal_nonneg : 0 ≤ terminal)
    (hterminal : ∀ leaf ∈ offDiagonalHistoryLeaves steps [],
      ‖∑ x ∈ Finset.range P,
        iteratedPairCorrelation z leaf x‖ ≤ terminal) :
    ‖∑ x ∈ Finset.range P, z x‖ ≤
      finiteHistoryEnvelope P terminal steps := by
  simpa only [iteratedPairCorrelation] using
    norm_iteratedPrefix_le_finiteHistoryEnvelope z hz P steps []
      hterminal_nonneg hterminal

end RestrictedWeyl

end

end

/-! ### Upstream module `ErdosProblems/Erdos1149/AnalyticParameters.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0 mathlib v4.33.0 -/

/-!
# Quantitative parameters for controlled Weyl differencing

This file contains only the elementary numerical part of the analytic
argument for Erdős problem 1149.  In particular, it turns the exact
restricted-Weyl recurrence into a power-saving estimate and records the
rounding facts used to choose the number and spacing of the shifts.
-/

namespace AnalyticParameters

open RestrictedWeyl
open _root_.Filter

/-! ## Rounding the real parameters -/

/-- A natural ceiling of a number at least one is at most twice that
number. -/
lemma natCeil_le_two_mul {t : ℝ} (ht : 1 ≤ t) :
    (⌈t⌉₊ : ℝ) ≤ 2 * t := by
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hceil : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  linarith

/-- A natural ceiling of a positive number is positive. -/
lemma natCeil_pos {t : ℝ} (ht : 0 < t) : 0 < ⌈t⌉₊ := by
  have hle : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
  exact_mod_cast ht.trans_le hle

/-- Once `t ≥ 2`, its natural floor loses at most a factor two. -/
lemma half_le_natFloor {t : ℝ} (ht : 2 ≤ t) :
    t / 2 ≤ (⌊t⌋₊ : ℝ) := by
  have hfloor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hfloorOne : 1 ≤ (⌊t⌋₊ : ℝ) := by
    linarith
  linarith

/-- The natural floor never exceeds a nonnegative real number. -/
lemma natFloor_le {t : ℝ} (ht : 0 ≤ t) : (⌊t⌋₊ : ℝ) ≤ t :=
  Nat.floor_le ht

/-- In particular, the floor of a number at least two is nonzero. -/
lemma natFloor_pos {t : ℝ} (ht : 2 ≤ t) : 0 < ⌊t⌋₊ := by
  have h := half_le_natFloor ht
  have hpos : 0 < (⌊t⌋₊ : ℝ) := lt_of_lt_of_le (by linarith) h
  exact_mod_cast hpos

/-- Taking a natural power preserves the two elementary floor bounds. -/
lemma natFloor_pow_bounds {t : ℝ} (ht : 2 ≤ t) (r : ℕ) :
    (t / 2) ^ r ≤ ((⌊t⌋₊ : ℝ) : ℝ) ^ r ∧
      ((⌊t⌋₊ : ℝ) : ℝ) ^ r ≤ t ^ r := by
  constructor
  · exact pow_le_pow_left₀ (by positivity) (half_le_natFloor ht) r
  · exact pow_le_pow_left₀ (by positivity)
      (natFloor_le (show 0 ≤ t by linarith)) r

/-- The concrete rounding estimate for an `r`th-root step size.  It is
stated with ordinary natural powers, which is the form used by products of
`r` finite differences. -/
lemma natFloor_rpow_inv_pow_bounds
    {Y : ℝ} {r : ℕ} (hY : 0 ≤ Y) (hr : r ≠ 0)
    (hlarge : 2 ≤ Y ^ ((r : ℝ)⁻¹)) :
    Y / (2 : ℝ) ^ r ≤
        ((⌊Y ^ ((r : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) ^ r ∧
      ((⌊Y ^ ((r : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) ^ r ≤ Y := by
  let t : ℝ := Y ^ ((r : ℝ)⁻¹)
  have ht := natFloor_pow_bounds hlarge r
  have htPow : t ^ r = Y := by
    dsimp only [t]
    exact Real.rpow_inv_natCast_pow hY hr
  constructor
  · calc
      Y / (2 : ℝ) ^ r = t ^ r / (2 : ℝ) ^ r := by rw [htPow]
      _ = (t / 2) ^ r := by
        rw [div_pow]
      _ ≤ ((⌊Y ^ ((r : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) ^ r := by
        simpa only [t] using ht.1
  · calc
      ((⌊Y ^ ((r : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) ^ r ≤ t ^ r := by
        simpa only [t] using ht.2
      _ = Y := htPow

/-! ## The exact normalized recurrence -/

/-- One step of the history envelope after dividing the exact restricted
Weyl inequality by the square of the shift count. -/
theorem finiteHistoryEnvelope_cons_sq_le
    (P : ℕ) (s : ConductorStep) (terminal : ℝ)
    (hterminal : 0 ≤ terminal) (steps : List ConductorStep) :
    finiteHistoryEnvelope P terminal (s :: steps) ^ 2 ≤
      2 * ((P : ℝ) ^ 2 / s.shiftCount +
        (P : ℝ) * finiteHistoryEnvelope P terminal steps +
        4 * ((s.shiftCount : ℝ) * s.stepSize) ^ 2) := by
  let E := finiteHistoryEnvelope P terminal steps
  have hE : 0 ≤ E := finiteHistoryEnvelope_nonneg P hterminal steps
  have hK : 0 < (s.shiftCount : ℝ) := by
    exact_mod_cast s.shiftCount_pos
  have hB := boundaryBudget_le s.shiftCount s.stepSize
  have hB0 := boundaryBudget_nonneg s.shiftCount s.stepSize
  have hBsq : boundaryBudget s.shiftCount s.stepSize ^ 2 ≤
      (2 * (s.shiftCount : ℝ) ^ 2 * s.stepSize) ^ 2 := by
    exact pow_le_pow_left₀ hB0 hB 2
  rw [finiteHistoryEnvelope]
  have hrad : 0 ≤ stepRadicand P s E := stepRadicand_nonneg P s hE
  rw [div_pow, Real.sq_sqrt hrad]
  unfold stepRadicand
  have hKm1 : ((s.shiftCount - 1 : ℕ) : ℝ) ≤ s.shiftCount := by
    exact_mod_cast Nat.sub_le s.shiftCount 1
  calc
    2 * ((P : ℝ) *
          ((s.shiftCount : ℝ) * P +
            (s.shiftCount : ℝ) * (s.shiftCount - 1 : ℕ) * E) +
          boundaryBudget s.shiftCount s.stepSize ^ 2) /
        (s.shiftCount : ℝ) ^ 2 ≤
        2 * ((P : ℝ) *
          ((s.shiftCount : ℝ) * P +
            (s.shiftCount : ℝ) ^ 2 * E) +
          (2 * (s.shiftCount : ℝ) ^ 2 * s.stepSize) ^ 2) /
        (s.shiftCount : ℝ) ^ 2 := by
      gcongr
      · nlinarith
    _ = 2 * ((P : ℝ) ^ 2 / s.shiftCount +
          (P : ℝ) * E +
          4 * ((s.shiftCount : ℝ) * s.stepSize) ^ 2) := by
      field_simp [ne_of_gt hK]
      ring

/-! ## Iterating a scale-invariant recurrence -/

/-- Constants generated by repeatedly taking the square root in the Weyl
recurrence.  The number `A` bounds all fresh diagonal and boundary terms,
while `C` is the terminal constant. -/
noncomputable def envelopeConstant (A C : ℝ) : ℕ → ℝ
  | 0 => C
  | r + 1 => Real.sqrt (2 * A + 2 * envelopeConstant A C r)

lemma envelopeConstant_nonneg {A C : ℝ} (_hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ r, 0 ≤ envelopeConstant A C r := by
  intro r
  induction r with
  | zero => simpa [envelopeConstant] using hC
  | succ r _ => simp [envelopeConstant]

/-- Abstract iteration lemma.  It is often more convenient than the
specialized power statement below: `q` is the small parameter and every
fresh term in one Weyl step is assumed to cost at most `A*q` after
normalization by the interval length.

The exponent `1 / 2^r` is the exact loss caused by `r` square roots. -/
theorem finiteHistoryEnvelope_replicate_le_qRoot
    (X q A C : ℝ) (P K d r : ℕ)
    (hX : 0 < X) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hP : (P : ℝ) ≤ X)
    (hK : 0 < K)
    (hdiag : 2 / (K : ℝ) ≤ A * q)
    (hboundary : 8 * ((K : ℝ) * d) ^ 2 ≤ A * X ^ 2 * q)
    (terminal : ℝ) (hterminal0 : 0 ≤ terminal)
    (hterminal : terminal ≤ C * X * q) :
    finiteHistoryEnvelope P terminal
        (List.replicate r
          { shiftCount := K, stepSize := d, shiftCount_pos := hK }) ≤
      envelopeConstant A C r * X * q ^ ((2 : ℝ) ^ r)⁻¹ := by
  let s : ConductorStep :=
    { shiftCount := K, stepSize := d, shiftCount_pos := hK }
  have hqpow0 (j : ℕ) : 0 ≤ q ^ ((2 : ℝ) ^ j)⁻¹ :=
    Real.rpow_nonneg hq0.le _
  have hq_mono (j : ℕ) : q ≤ q ^ ((2 : ℝ) ^ j)⁻¹ := by
    have hexp0 : 0 ≤ ((2 : ℝ) ^ j)⁻¹ := by positivity
    have hexp1 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hexp1
  induction r with
  | zero =>
      simp only [List.replicate_zero, finiteHistoryEnvelope,
        envelopeConstant, pow_zero, inv_one, Real.rpow_one]
      exact hterminal
  | succ r ih =>
      rw [List.replicate_succ]
      have hE0 : 0 ≤ finiteHistoryEnvelope P terminal
          (List.replicate r s) :=
        finiteHistoryEnvelope_nonneg P hterminal0 _
      have hsq := finiteHistoryEnvelope_cons_sq_le
        P s terminal hterminal0 (List.replicate r s)
      have hPr : (0 : ℝ) ≤ P := by positivity
      have hP2 : (P : ℝ) ^ 2 ≤ X ^ 2 := by nlinarith
      have hdiag' : 2 * (P : ℝ) ^ 2 / K ≤ A * X ^ 2 * q := by
        calc
          2 * (P : ℝ) ^ 2 / K = (P : ℝ) ^ 2 * (2 / K) := by ring
          _ ≤ X ^ 2 * (A * q) :=
            mul_le_mul hP2 hdiag (by positivity) (sq_nonneg X)
          _ = A * X ^ 2 * q := by ring
      have hrecSq : finiteHistoryEnvelope P terminal (s :: List.replicate r s) ^ 2 ≤
          X ^ 2 * (2 * A + 2 * envelopeConstant A C r) *
            q ^ ((2 : ℝ) ^ r)⁻¹ := by
        calc
          finiteHistoryEnvelope P terminal (s :: List.replicate r s) ^ 2 ≤
              2 * ((P : ℝ) ^ 2 / K +
                (P : ℝ) * finiteHistoryEnvelope P terminal
                  (List.replicate r s) +
                4 * ((K : ℝ) * d) ^ 2) := hsq
          _ = 2 * (P : ℝ) ^ 2 / K +
                2 * (P : ℝ) * finiteHistoryEnvelope P terminal
                  (List.replicate r s) +
                8 * ((K : ℝ) * d) ^ 2 := by ring
          _ ≤ A * X ^ 2 * q +
                2 * X *
                  (envelopeConstant A C r * X *
                    q ^ ((2 : ℝ) ^ r)⁻¹) +
                A * X ^ 2 * q := by
              gcongr
          _ ≤ A * X ^ 2 * q ^ ((2 : ℝ) ^ r)⁻¹ +
                2 * X *
                  (envelopeConstant A C r * X *
                    q ^ ((2 : ℝ) ^ r)⁻¹) +
                A * X ^ 2 * q ^ ((2 : ℝ) ^ r)⁻¹ := by
              have hmono := hq_mono r
              have hAX2 : 0 ≤ A * X ^ 2 := mul_nonneg hA (sq_nonneg X)
              gcongr
          _ = X ^ 2 * (2 * A + 2 * envelopeConstant A C r) *
                q ^ ((2 : ℝ) ^ r)⁻¹ := by ring
      have hexp :
          (((2 : ℝ) ^ (r + 1))⁻¹) * 2 = ((2 : ℝ) ^ r)⁻¹ := by
        rw [pow_succ]
        field_simp
      have hqrootSq :
          (q ^ ((2 : ℝ) ^ (r + 1))⁻¹) ^ 2 =
            q ^ ((2 : ℝ) ^ r)⁻¹ := by
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul hq0.le]
        norm_num
        rw [hexp]
      have hrad0 : 0 ≤ 2 * A + 2 * envelopeConstant A C r := by
        have hCr := envelopeConstant_nonneg hA hC r
        positivity
      have htargetSq :
          (envelopeConstant A C (r + 1) * X *
              q ^ ((2 : ℝ) ^ (r + 1))⁻¹) ^ 2 =
            X ^ 2 * (2 * A + 2 * envelopeConstant A C r) *
              q ^ ((2 : ℝ) ^ r)⁻¹ := by
        rw [envelopeConstant, mul_pow, mul_pow,
          Real.sq_sqrt hrad0, hqrootSq]
        ring
      have hleft0 : 0 ≤ finiteHistoryEnvelope P terminal
          (s :: List.replicate r s) :=
        finiteHistoryEnvelope_nonneg P hterminal0 _
      have htarget0 : 0 ≤ envelopeConstant A C (r + 1) * X *
          q ^ ((2 : ℝ) ^ (r + 1))⁻¹ := by
        exact mul_nonneg
          (mul_nonneg (envelopeConstant_nonneg hA hC _) hX.le)
          (hqpow0 _)
      rw [← htargetSq] at hrecSq
      nlinarith

/-! ## A power-saving form -/

/-- Explicit power-saving consequence of the repeated restricted-Weyl
recurrence.

The lower bound for `K` pays for the diagonal term, `K*d` controls every
translation boundary, and `terminal` controls every leaf.  The inequalities
`κ ≤ θ` and `κ ≤ 2*δ` say that both the leaves and the boundary decay at
least as quickly as the diagonal contribution.  Each of the `r` Weyl steps
halves the saving exponent. -/
theorem finiteHistoryEnvelope_replicate_le_rpow
    (X P K d r : ℕ) (κ δ θ Cb Ct terminal : ℝ)
    (hX : 1 ≤ X) (hP : P ≤ X) (hK : 0 < K)
    (hκ : 0 < κ) (hCb : 0 ≤ Cb) (hCt : 0 ≤ Ct)
    (hκθ : κ ≤ θ) (hκδ : κ ≤ 2 * δ)
    (hKlower : (X : ℝ) ^ κ ≤ K)
    (hKd : (K : ℝ) * d ≤ Cb * (X : ℝ) ^ (1 - δ))
    (hterminal0 : 0 ≤ terminal)
    (hterminal : terminal ≤ Ct * (X : ℝ) ^ (1 - θ)) :
    finiteHistoryEnvelope P terminal
        (List.replicate r
          { shiftCount := K, stepSize := d, shiftCount_pos := hK }) ≤
      envelopeConstant (2 + 8 * Cb ^ 2) Ct r *
        (X : ℝ) ^ (1 - κ / (2 : ℝ) ^ r) := by
  let XR : ℝ := X
  let q : ℝ := XR ^ (-κ)
  let A : ℝ := 2 + 8 * Cb ^ 2
  have hXR : 1 ≤ XR := by
    change (1 : ℝ) ≤ (X : ℝ)
    exact_mod_cast hX
  have hXR0 : 0 < XR := zero_lt_one.trans_le hXR
  have hq0 : 0 < q := Real.rpow_pos_of_pos hXR0 _
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hXR (show -κ ≤ 0 by linarith)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hpowκ : 0 < XR ^ κ := Real.rpow_pos_of_pos hXR0 _
  have hinv : ((K : ℝ) : ℝ)⁻¹ ≤ (XR ^ κ)⁻¹ := by
    exact (inv_le_inv₀ hKreal hpowκ).2 (by simpa only [XR] using hKlower)
  have hqeq : (XR ^ κ)⁻¹ = q := by
    dsimp only [q]
    rw [Real.rpow_neg hXR0.le]
  have hdiag : 2 / (K : ℝ) ≤ A * q := by
    calc
      2 / (K : ℝ) = 2 * ((K : ℝ) : ℝ)⁻¹ := by ring
      _ ≤ 2 * (XR ^ κ)⁻¹ := by gcongr
      _ = 2 * q := by rw [hqeq]
      _ ≤ A * q := by
        dsimp only [A]
        have := hq0.le
        nlinarith [sq_nonneg Cb]
  have hKd0 : 0 ≤ (K : ℝ) * d := by positivity
  have hCbPow0 : 0 ≤ Cb * XR ^ (1 - δ) :=
    mul_nonneg hCb (Real.rpow_nonneg hXR0.le _)
  have hKdSq : ((K : ℝ) * d) ^ 2 ≤
      (Cb * XR ^ (1 - δ)) ^ 2 :=
    pow_le_pow_left₀ hKd0 hKd 2
  have hpowSquare : (XR ^ (1 - δ)) ^ 2 = XR ^ (2 - 2 * δ) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hXR0.le]
    congr 1
    norm_num
    ring
  have hexponents : 2 - 2 * δ ≤ 2 - κ := by linarith
  have hpowBoundary : XR ^ (2 - 2 * δ) ≤ XR ^ (2 - κ) :=
    Real.rpow_le_rpow_of_exponent_le hXR hexponents
  have hpowTwo : XR ^ (2 - κ) = XR ^ 2 * q := by
    dsimp only [q]
    rw [show 2 - κ = 2 + (-κ) by ring, Real.rpow_add hXR0]
    exact congrArg (fun z : ℝ ↦ z * XR ^ (-κ))
      (Real.rpow_natCast XR 2)
  have hboundary : 8 * ((K : ℝ) * d) ^ 2 ≤ A * XR ^ 2 * q := by
    calc
      8 * ((K : ℝ) * d) ^ 2 ≤
          8 * (Cb * XR ^ (1 - δ)) ^ 2 := by gcongr
      _ = 8 * Cb ^ 2 * XR ^ (2 - 2 * δ) := by
        rw [mul_pow, hpowSquare]
        ring
      _ ≤ 8 * Cb ^ 2 * XR ^ (2 - κ) := by gcongr
      _ = 8 * Cb ^ 2 * (XR ^ 2 * q) := by rw [hpowTwo]
      _ ≤ A * XR ^ 2 * q := by
        dsimp only [A]
        have hnonneg : 0 ≤ XR ^ 2 * q := mul_nonneg (sq_nonneg XR) hq0.le
        nlinarith [sq_nonneg Cb]
  have hexponentsTerminal : 1 - θ ≤ 1 - κ := by linarith
  have hpowTerminal : XR ^ (1 - θ) ≤ XR ^ (1 - κ) :=
    Real.rpow_le_rpow_of_exponent_le hXR hexponentsTerminal
  have hpowOne : XR ^ (1 - κ) = XR * q := by
    dsimp only [q]
    rw [show 1 - κ = 1 + (-κ) by ring, Real.rpow_add hXR0,
      Real.rpow_one]
  have hterminal' : terminal ≤ Ct * XR * q := by
    calc
      terminal ≤ Ct * XR ^ (1 - θ) := by simpa only [XR] using hterminal
      _ ≤ Ct * XR ^ (1 - κ) := by gcongr
      _ = Ct * XR * q := by rw [hpowOne]; ring
  have hmain := finiteHistoryEnvelope_replicate_le_qRoot
    XR q A Ct P K d r hXR0 hq0 hq1 hA hCt
    (by change (P : ℝ) ≤ (X : ℝ); exact_mod_cast hP)
    hK hdiag hboundary terminal hterminal0 hterminal'
  have hqroot : q ^ ((2 : ℝ) ^ r)⁻¹ =
      XR ^ (-κ / (2 : ℝ) ^ r) := by
    dsimp only [q]
    rw [← Real.rpow_mul hXR0.le]
    congr 1
  have hcombine : XR * q ^ ((2 : ℝ) ^ r)⁻¹ =
      XR ^ (1 - κ / (2 : ℝ) ^ r) := by
    rw [hqroot]
    calc
      XR * XR ^ (-κ / (2 : ℝ) ^ r) =
          XR ^ 1 * XR ^ (-κ / (2 : ℝ) ^ r) := by rw [Real.rpow_one]
      _ = XR ^ (1 + (-κ / (2 : ℝ) ^ r)) :=
        (Real.rpow_add hXR0 _ _).symm
      _ = XR ^ (1 - κ / (2 : ℝ) ^ r) := by congr 1; ring
  simpa only [XR, A, hcombine, mul_assoc] using hmain

/-! ## The concrete monomial parameter regime -/

/-- Exponent used to place the terminal first derivative below one. -/
noncomputable def terminalScaleExponent (ρ : ℝ) : ℝ := 1 - ρ / 2

/-- Small loss used to absorb all fixed rounding constants. -/
noncomputable def roundingLossExponent (ρ : ℝ) : ℝ := ρ / 8

/-- Growth exponent of the number of restricted shifts. -/
noncomputable def shiftCountExponent (ρ : ℝ) (R : ℕ) : ℝ :=
  ρ / (32 * R)

/-- Four elementary power inequalities which are sufficient for all
rounding estimates, uniformly over `2 ≤ r ≤ R`. -/
noncomputable def IsLargeMonomialScale
    (ρ cRatio cU : ℝ) (R X : ℕ) : Prop :=
  let τ := terminalScaleExponent ρ
  let σ := roundingLossExponent ρ
  let κ := shiftCountExponent ρ R
  1 ≤ X ∧
    (2 : ℝ) ^ R * cU ≤ (X : ℝ) ^ τ ∧
    (2 : ℝ) ^ R ≤ cRatio * (X : ℝ) ^ σ ∧
    (2 : ℝ) ^ (R + 1) ≤ (X : ℝ) ^ (τ - R * κ) ∧
    2 ≤ (X : ℝ) ^ (τ + σ)

/-- The concrete large-scale conditions hold beyond one threshold. -/
theorem exists_largeMonomialScale_threshold
    {ρ cRatio cU : ℝ} {R : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcRatio : 0 < cRatio) (hR : 0 < R) :
    ∃ X0 : ℕ, ∀ X ≥ X0, IsLargeMonomialScale ρ cRatio cU R X := by
  let τ := terminalScaleExponent ρ
  let σ := roundingLossExponent ρ
  let κ := shiftCountExponent ρ R
  have hτ : 0 < τ := by dsimp only [τ, terminalScaleExponent]; linarith
  have hσ : 0 < σ := by dsimp only [σ, roundingLossExponent]; linarith
  have hRreal : 0 < (R : ℝ) := by exact_mod_cast hR
  have hκR : (R : ℝ) * κ = ρ / 32 := by
    dsimp only [κ, shiftCountExponent]
    field_simp [ne_of_gt hRreal]
  have hτκ : 0 < τ - (R : ℝ) * κ := by
    rw [hκR]
    dsimp only [τ, terminalScaleExponent]
    linarith
  have hτσ : 0 < τ + σ := by linarith
  have htτ : Tendsto (fun X : ℕ ↦ (X : ℝ) ^ τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop
  have htσ : Tendsto (fun X : ℕ ↦ (X : ℝ) ^ σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  have htτκ : Tendsto (fun X : ℕ ↦
      (X : ℝ) ^ (τ - (R : ℝ) * κ)) atTop atTop :=
    (tendsto_rpow_atTop hτκ).comp tendsto_natCast_atTop_atTop
  have htτσ : Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (τ + σ)) atTop atTop :=
    (tendsto_rpow_atTop hτσ).comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ X : ℕ in atTop, 1 ≤ X := eventually_ge_atTop 1
  have h2 := htτ.eventually (eventually_ge_atTop ((2 : ℝ) ^ R * cU))
  have h3raw := htσ.eventually
    (eventually_ge_atTop (((2 : ℝ) ^ R) / cRatio))
  have h4 := htτκ.eventually
    (eventually_ge_atTop ((2 : ℝ) ^ (R + 1)))
  have h5 := htτσ.eventually (eventually_ge_atTop (2 : ℝ))
  have hall : ∀ᶠ X : ℕ in atTop,
      IsLargeMonomialScale ρ cRatio cU R X := by
    filter_upwards [h1, h2, h3raw, h4, h5] with X hX hXτ hXσ hXτκ hXτσ
    dsimp only [IsLargeMonomialScale]
    change 1 ≤ X ∧
      (2 : ℝ) ^ R * cU ≤ (X : ℝ) ^ τ ∧
      (2 : ℝ) ^ R ≤ cRatio * (X : ℝ) ^ σ ∧
      (2 : ℝ) ^ (R + 1) ≤ (X : ℝ) ^ (τ - (R : ℝ) * κ) ∧
      2 ≤ (X : ℝ) ^ (τ + σ)
    refine ⟨hX, hXτ, ?_, hXτκ, hXτσ⟩
    simpa only [mul_comm] using (div_le_iff₀ hcRatio).mp hXσ
  exact eventually_atTop.1 hall

/-- Rounded shift count in the monomial application. -/
noncomputable def monomialShiftCount (ρ : ℝ) (R X : ℕ) : ℕ :=
  ⌈(X : ℝ) ^ shiftCountExponent ρ R⌉₊

/-- Rounded common spacing in the monomial application. -/
noncomputable def monomialStepSize
    (ρ Dup : ℝ) (X r : ℕ) : ℕ :=
  ⌊(((X : ℝ) ^ (-terminalScaleExponent ρ) / Dup) ^
      ((r : ℝ)⁻¹))⌋₊

lemma largeMonomialScale_lambda_le_half
    {ρ cRatio cU : ℝ} {R X : ℕ}
    (hlarge : IsLargeMonomialScale ρ cRatio cU R X) :
    (X : ℝ) ^ (-(terminalScaleExponent ρ +
      roundingLossExponent ρ)) ≤ 1 / 2 := by
  let τ := terminalScaleExponent ρ
  let σ := roundingLossExponent ρ
  rcases hlarge with ⟨hX, _h2, _h3, _h4, h5⟩
  have hXR : 0 < (X : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hX)
  have hp : 0 < (X : ℝ) ^ (τ + σ) := Real.rpow_pos_of_pos hXR _
  rw [Real.rpow_neg hXR.le]
  simpa only [one_div, τ, σ] using
    (inv_le_inv₀ hp (by norm_num : (0 : ℝ) < 2)).2 h5

/-- The third large-scale inequality is exactly the one which makes the
largest terminal derivative at most one half. -/
lemma largeMonomialScale_shift_pow_mul_le_half
    {ρ cRatio cU : ℝ} {R X : ℕ}
    (hlarge : IsLargeMonomialScale ρ cRatio cU R X) :
    (2 * (X : ℝ) ^ shiftCountExponent ρ R) ^ R *
        (X : ℝ) ^ (-terminalScaleExponent ρ) ≤ 1 / 2 := by
  let τ := terminalScaleExponent ρ
  let κ := shiftCountExponent ρ R
  rcases hlarge with ⟨hX, _h2, _h3, h4, _h5⟩
  have hXR : 0 < (X : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hX)
  have hpow : 0 < (X : ℝ) ^ (τ - (R : ℝ) * κ) :=
    Real.rpow_pos_of_pos hXR _
  have htwo : (2 : ℝ) ^ R ≤
      (1 / 2) * (X : ℝ) ^ (τ - (R : ℝ) * κ) := by
    have hrewrite : (2 : ℝ) ^ (R + 1) = 2 * (2 : ℝ) ^ R := by
      rw [pow_succ]
      ring
    rw [hrewrite] at h4
    nlinarith
  have hcombine :
      (X : ℝ) ^ (τ - (R : ℝ) * κ) *
          ((X : ℝ) ^ κ) ^ R * (X : ℝ) ^ (-τ) = 1 := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hXR.le]
    rw [← Real.rpow_add hXR, ← Real.rpow_add hXR]
    convert Real.rpow_zero (X : ℝ) using 1
    · congr 1
      ring
  calc
    (2 * (X : ℝ) ^ shiftCountExponent ρ R) ^ R *
        (X : ℝ) ^ (-terminalScaleExponent ρ) =
        (2 : ℝ) ^ R * (((X : ℝ) ^ κ) ^ R *
          (X : ℝ) ^ (-τ)) := by
      dsimp only [κ, τ]
      rw [mul_pow]
      ring
    _ ≤ ((1 / 2) * (X : ℝ) ^ (τ - (R : ℝ) * κ)) *
        (((X : ℝ) ^ κ) ^ R * (X : ℝ) ^ (-τ)) := by
      gcongr
    _ = (1 / 2) * ((X : ℝ) ^ (τ - (R : ℝ) * κ) *
        ((X : ℝ) ^ κ) ^ R * (X : ℝ) ^ (-τ)) := by ring
    _ = (1 / 2) * 1 := by rw [hcombine]
    _ = 1 / 2 := by ring

/-- The rounded choices of `K` and `d` give the two terminal derivative
bounds needed by Kusmin--Landau.  The ratio hypothesis is essential: it
retains the same coefficient in the lower and upper derivative estimates. -/
theorem monomialParameters_leaf_bounds
    {ρ cRatio cL cU Dlow Dup : ℝ} {R X r : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcRatio : 0 < cRatio) (hcL : 0 < cL)
    (hr2 : 2 ≤ r) (hrR : r ≤ R)
    (hlarge : IsLargeMonomialScale ρ cRatio cU R X)
    (hDup : 0 < Dup)
    (hDupUpper : Dup ≤ cU * (X : ℝ) ^ (ρ - 2))
    (hDlowLower : cL * (X : ℝ) ^ (ρ - 3) ≤ Dlow)
    (hRatio : cRatio * Dup ≤ Dlow) (hDlowDup : Dlow ≤ Dup) :
    let K := monomialShiftCount ρ R X
    let d := monomialStepSize ρ Dup X r
    let τ := terminalScaleExponent ρ
    let σ := roundingLossExponent ρ
    0 < K ∧ 0 < d ∧
      (K : ℝ) ^ r * (d : ℝ) ^ r * Dup ≤ 1 / 2 ∧
      (X : ℝ) ^ (-(τ + σ)) ≤ (d : ℝ) ^ r * Dlow ∧
      (X : ℝ) ^ (-(τ + σ)) ≤ 1 / 2 ∧
      (K : ℝ) * d ≤ 2 * Real.sqrt (cL⁻¹) *
        (X : ℝ) ^ (1 - σ) := by
  let τ := terminalScaleExponent ρ
  let σ := roundingLossExponent ρ
  let κ := shiftCountExponent ρ R
  let Y := (X : ℝ) ^ (-τ) / Dup
  let t := Y ^ ((r : ℝ)⁻¹)
  let K := monomialShiftCount ρ R X
  let d := monomialStepSize ρ Dup X r
  rcases hlarge with ⟨hX, hscaleUpper, hscaleRatio,
    hscaleTerminal, hscaleLambda⟩
  have hXR : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hXR0 : 0 < (X : ℝ) := zero_lt_one.trans_le hXR
  have hR : 0 < R := lt_of_lt_of_le (by omega : 0 < r) hrR
  have hRreal : 0 < (R : ℝ) := by exact_mod_cast hR
  have hr : r ≠ 0 := by omega
  have hκ0 : 0 < κ := by
    dsimp only [κ, shiftCountExponent]
    positivity
  have hXκ1 : 1 ≤ (X : ℝ) ^ κ :=
    Real.one_le_rpow hXR hκ0.le
  have hKlower : (X : ℝ) ^ κ ≤ (K : ℝ) := by
    dsimp only [K, monomialShiftCount]
    exact Nat.le_ceil _
  have hKupper : (K : ℝ) ≤ 2 * (X : ℝ) ^ κ := by
    dsimp only [K, monomialShiftCount]
    exact natCeil_le_two_mul hXκ1
  have hKpos : 0 < K := by
    dsimp only [K, monomialShiftCount]
    exact natCeil_pos (Real.rpow_pos_of_pos hXR0 _)
  have hY0 : 0 < Y := div_pos (Real.rpow_pos_of_pos hXR0 _) hDup
  have hpowIdentity :
      (X : ℝ) ^ τ * (X : ℝ) ^ (ρ - 2) =
        (X : ℝ) ^ (-τ) := by
    rw [← Real.rpow_add hXR0]
    congr 1
    dsimp only [τ, terminalScaleExponent]
    ring
  have htwoR_Y : (2 : ℝ) ^ R ≤ Y := by
    apply (le_div_iff₀ hDup).2
    calc
      (2 : ℝ) ^ R * Dup ≤
          (2 : ℝ) ^ R * (cU * (X : ℝ) ^ (ρ - 2)) := by gcongr
      _ = ((2 : ℝ) ^ R * cU) * (X : ℝ) ^ (ρ - 2) := by ring
      _ ≤ (X : ℝ) ^ τ * (X : ℝ) ^ (ρ - 2) := by gcongr
      _ = (X : ℝ) ^ (-τ) := hpowIdentity
  have htwoR : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ R :=
    pow_le_pow_right₀ (by norm_num) hrR
  have htPow : t ^ r = Y := by
    dsimp only [t]
    exact Real.rpow_inv_natCast_pow hY0.le hr
  have ht2 : 2 ≤ t := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hY0.le _) hr).mp
    rw [htPow]
    exact htwoR.trans htwoR_Y
  have hdDef : d = ⌊t⌋₊ := by
    rfl
  have hdpow := natFloor_rpow_inv_pow_bounds hY0.le hr ht2
  change Y / (2 : ℝ) ^ r ≤ (d : ℝ) ^ r ∧
      (d : ℝ) ^ r ≤ Y at hdpow
  have hdpos : 0 < d := by
    rw [hdDef]
    exact natFloor_pos ht2
  have hupperTerminal : (K : ℝ) ^ r * (d : ℝ) ^ r * Dup ≤ 1 / 2 := by
    have hKpow : (K : ℝ) ^ r ≤ (2 * (X : ℝ) ^ κ) ^ r :=
      pow_le_pow_left₀ (by positivity) hKupper r
    have hbaseOne : 1 ≤ 2 * (X : ℝ) ^ κ := by nlinarith
    have hrpowR : (2 * (X : ℝ) ^ κ) ^ r ≤
        (2 * (X : ℝ) ^ κ) ^ R :=
      pow_le_pow_right₀ hbaseOne hrR
    calc
      (K : ℝ) ^ r * (d : ℝ) ^ r * Dup ≤
          (2 * (X : ℝ) ^ κ) ^ r * Y * Dup := by
        gcongr
        exact hdpow.2
      _ = (2 * (X : ℝ) ^ κ) ^ r * (X : ℝ) ^ (-τ) := by
        dsimp only [Y]
        field_simp [hDup.ne']
      _ ≤ (2 * (X : ℝ) ^ κ) ^ R * (X : ℝ) ^ (-τ) := by gcongr
      _ ≤ 1 / 2 := largeMonomialScale_shift_pow_mul_le_half
        (ρ := ρ) (cRatio := cRatio) (cU := cU)
          (R := R) (X := X) ⟨hX, hscaleUpper, hscaleRatio,
            hscaleTerminal, hscaleLambda⟩
  have hratioDiv : cRatio ≤ Dlow / Dup :=
    (le_div_iff₀ hDup).2 (by simpa only [mul_comm] using hRatio)
  have hYlow : cRatio * (X : ℝ) ^ (-τ) ≤ Y * Dlow := by
    dsimp only [Y]
    calc
      cRatio * (X : ℝ) ^ (-τ) ≤
          (Dlow / Dup) * (X : ℝ) ^ (-τ) := by gcongr
      _ = ((X : ℝ) ^ (-τ) / Dup) * Dlow := by ring
  have htwoRatio : (2 : ℝ) ^ r ≤ cRatio * (X : ℝ) ^ σ :=
    htwoR.trans hscaleRatio
  have hpowLoss :
      (X : ℝ) ^ σ * (X : ℝ) ^ (-(τ + σ)) =
        (X : ℝ) ^ (-τ) := by
    rw [← Real.rpow_add hXR0]
    congr 1
    ring
  have hlowerScaled :
      (X : ℝ) ^ (-(τ + σ)) * (2 : ℝ) ^ r ≤
        cRatio * (X : ℝ) ^ (-τ) := by
    calc
      (X : ℝ) ^ (-(τ + σ)) * (2 : ℝ) ^ r ≤
          (X : ℝ) ^ (-(τ + σ)) *
            (cRatio * (X : ℝ) ^ σ) := by gcongr
      _ = cRatio * (X : ℝ) ^ (-τ) := by rw [← hpowLoss]; ring
  have hpow2pos : 0 < (2 : ℝ) ^ r := by positivity
  have hlowerTerminal :
      (X : ℝ) ^ (-(τ + σ)) ≤ (d : ℝ) ^ r * Dlow := by
    calc
      (X : ℝ) ^ (-(τ + σ)) ≤
          (cRatio * (X : ℝ) ^ (-τ)) / (2 : ℝ) ^ r :=
        (le_div_iff₀ hpow2pos).2 hlowerScaled
      _ ≤ (Y * Dlow) / (2 : ℝ) ^ r := by gcongr
      _ = (Y / (2 : ℝ) ^ r) * Dlow := by ring
      _ ≤ (d : ℝ) ^ r * Dlow :=
        mul_le_mul_of_nonneg_right hdpow.1
          (lt_of_lt_of_le (mul_pos hcRatio hDup) hRatio).le
  have hlambda := largeMonomialScale_lambda_le_half
    (ρ := ρ) (cRatio := cRatio) (cU := cU)
      (R := R) (X := X) ⟨hX, hscaleUpper, hscaleRatio,
        hscaleTerminal, hscaleLambda⟩
  have hDupLower : cL * (X : ℝ) ^ (ρ - 3) ≤ Dup :=
    hDlowLower.trans hDlowDup
  have hlowerPositive : 0 < cL * (X : ℝ) ^ (ρ - 3) :=
    mul_pos hcL (Real.rpow_pos_of_pos hXR0 _)
  have hinvDup : Dup⁻¹ ≤ (cL * (X : ℝ) ^ (ρ - 3))⁻¹ :=
    (inv_le_inv₀ hDup hlowerPositive).2 hDupLower
  have hYupper : Y ≤ cL⁻¹ * (X : ℝ) ^ (3 - ρ - τ) := by
    dsimp only [Y]
    rw [div_eq_mul_inv]
    calc
      (X : ℝ) ^ (-τ) * Dup⁻¹ ≤
          (X : ℝ) ^ (-τ) *
            (cL * (X : ℝ) ^ (ρ - 3))⁻¹ := by gcongr
      _ = cL⁻¹ * (X : ℝ) ^ (3 - ρ - τ) := by
        rw [mul_inv]
        rw [← Real.rpow_neg hXR0.le]
        calc
          (X : ℝ) ^ (-τ) * (cL⁻¹ * (X : ℝ) ^ (-(ρ - 3))) =
              cL⁻¹ * ((X : ℝ) ^ (-τ) *
                (X : ℝ) ^ (-(ρ - 3))) := by ring
          _ = cL⁻¹ * (X : ℝ) ^ ((-τ) + (-(ρ - 3))) := by
            rw [Real.rpow_add hXR0]
          _ = cL⁻¹ * (X : ℝ) ^ (3 - ρ - τ) := by
            congr 2
            ring
  have htOne : 1 ≤ t := by linarith
  have htSq : t ^ 2 ≤ Y := by
    calc
      t ^ 2 ≤ t ^ r := pow_le_pow_right₀ htOne hr2
      _ = Y := htPow
  let z : ℝ := Real.sqrt (cL⁻¹) * (X : ℝ) ^ (1 - ρ / 4)
  have hcLinv0 : 0 ≤ cL⁻¹ := inv_nonneg.mpr hcL.le
  have hz0 : 0 ≤ z := by
    dsimp only [z]
    positivity
  have hzSq : z ^ 2 = cL⁻¹ * (X : ℝ) ^ (3 - ρ - τ) := by
    dsimp only [z]
    rw [mul_pow, Real.sq_sqrt hcLinv0]
    have hpowSq : ((X : ℝ) ^ (1 - ρ / 4)) ^ 2 =
        (X : ℝ) ^ (2 - ρ / 2) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hXR0.le]
      congr 1
      norm_num
      ring
    rw [hpowSq]
    congr 2
    dsimp only [τ, terminalScaleExponent]
    ring
  have htZ : t ≤ z := by
    have hsq : t ^ 2 ≤ z ^ 2 := by rw [hzSq]; exact htSq.trans hYupper
    nlinarith
  have hdT : (d : ℝ) ≤ t := by
    rw [hdDef]
    exact natFloor_le (by positivity)
  have hκle : κ ≤ ρ / 8 := by
    dsimp only [κ, shiftCountExponent]
    apply (div_le_div_iff_of_pos_left hρ0
      (by positivity : (0 : ℝ) < 32 * R) (by norm_num : (0 : ℝ) < 8)).2
    have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hr2.trans hrR
    nlinarith only [hR2]
  have hexpBoundary : κ + (1 - ρ / 4) ≤ 1 - σ := by
    dsimp only [σ, roundingLossExponent]
    linarith
  have hpowBoundary : (X : ℝ) ^ (κ + (1 - ρ / 4)) ≤
      (X : ℝ) ^ (1 - σ) :=
    Real.rpow_le_rpow_of_exponent_le hXR hexpBoundary
  have hboundary : (K : ℝ) * d ≤ 2 * Real.sqrt (cL⁻¹) *
      (X : ℝ) ^ (1 - σ) := by
    calc
      (K : ℝ) * d ≤ (2 * (X : ℝ) ^ κ) * z := by
        gcongr
        exact hdT.trans htZ
      _ = 2 * Real.sqrt (cL⁻¹) *
          (X : ℝ) ^ (κ + (1 - ρ / 4)) := by
        dsimp only [z]
        rw [Real.rpow_add hXR0]
        ring
      _ ≤ 2 * Real.sqrt (cL⁻¹) * (X : ℝ) ^ (1 - σ) := by gcongr
  exact ⟨hKpos, hdpos, hupperTerminal, hlowerTerminal, hlambda, hboundary⟩

/-- A second harmless threshold absorbs the fixed translation constant.
Combined with the boundary conclusion of `monomialParameters_leaf_bounds`,
it ensures that all `r` differencing translations stay inside one further
dyadic block. -/
theorem exists_monomialTranslation_threshold
    {ρ cL : ℝ} {R : ℕ} (hρ : 0 < ρ) :
    ∃ X0 : ℕ, ∀ X ≥ X0,
      2 * Real.sqrt (cL⁻¹) * R ≤
        (X : ℝ) ^ roundingLossExponent ρ := by
  have hσ : 0 < roundingLossExponent ρ := by
    dsimp only [roundingLossExponent]
    linarith
  have ht : Tendsto (fun X : ℕ ↦
      (X : ℝ) ^ roundingLossExponent ρ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.1
    (ht.eventually (eventually_ge_atTop
      (2 * Real.sqrt (cL⁻¹) * R)))

/-- The boundary power estimate and the preceding scale condition imply
the concrete domain bound for all `r ≤ R`. -/
theorem monomialTranslation_le
    {ρ cL : ℝ} {R X r K d : ℕ}
    (hX : 1 ≤ X) (hrR : r ≤ R)
    (hscale : 2 * Real.sqrt (cL⁻¹) * R ≤
      (X : ℝ) ^ roundingLossExponent ρ)
    (hKd : (K : ℝ) * d ≤ 2 * Real.sqrt (cL⁻¹) *
      (X : ℝ) ^ (1 - roundingLossExponent ρ)) :
    (r : ℝ) * K * d ≤ X := by
  have hXR : 0 < (X : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hX)
  have hrRreal : (r : ℝ) ≤ R := by exact_mod_cast hrR
  have hconst0 : 0 ≤ 2 * Real.sqrt (cL⁻¹) := by positivity
  have hpow0 : 0 ≤ (X : ℝ) ^ (1 - roundingLossExponent ρ) :=
    Real.rpow_nonneg hXR.le _
  have hfirst : (r : ℝ) * ((K : ℝ) * d) ≤
      ((R : ℝ) * (2 * Real.sqrt (cL⁻¹))) *
        (X : ℝ) ^ (1 - roundingLossExponent ρ) := by
    calc
      (r : ℝ) * ((K : ℝ) * d) ≤
          (r : ℝ) * (2 * Real.sqrt (cL⁻¹) *
            (X : ℝ) ^ (1 - roundingLossExponent ρ)) := by gcongr
      _ ≤ (R : ℝ) * (2 * Real.sqrt (cL⁻¹) *
            (X : ℝ) ^ (1 - roundingLossExponent ρ)) := by gcongr
      _ = ((R : ℝ) * (2 * Real.sqrt (cL⁻¹))) *
            (X : ℝ) ^ (1 - roundingLossExponent ρ) := by ring
  have hscale' : (R : ℝ) * (2 * Real.sqrt (cL⁻¹)) ≤
      (X : ℝ) ^ roundingLossExponent ρ := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hscale
  calc
    (r : ℝ) * K * d = (r : ℝ) * ((K : ℝ) * d) := by ring
    _ ≤ ((R : ℝ) * (2 * Real.sqrt (cL⁻¹))) *
        (X : ℝ) ^ (1 - roundingLossExponent ρ) := hfirst
    _ ≤ (X : ℝ) ^ roundingLossExponent ρ *
        (X : ℝ) ^ (1 - roundingLossExponent ρ) := by gcongr
    _ = X := by
      rw [← Real.rpow_add hXR]
      convert Real.rpow_one (X : ℝ) using 1
      ring_nf

end AnalyticParameters

end

/-! ### Upstream module `ErdosProblems/Erdos1149/ErdosTuran.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# A finite one-dimensional Erdős--Turán inequality

This file proves the trigonometric-approximation input needed in the proof of
Erdős problem 1149.  Multiplicities are retained: the points are indexed by an
arbitrary finite set rather than stored in a `Finset` of points.

The approximation is obtained from one-sided difference quotients of the
periodic second Bernoulli polynomial.  These difference quotients sandwich the
periodic first Bernoulli function.  Since the Fourier series of `B₂` is
absolutely summable, it can be truncated *uniformly*.  The resulting upper and
lower trigonometric polynomials have zero-frequency errors as small as desired,
and every nonzero coefficient has the usual harmonic `1 / |h|` bound.  This is
a qualitative (finite-frequency) form of the Erdős--Turán inequality; unlike a
Weyl-criterion statement, it records the concrete finite exponential-sum
bound used downstream.
-/

open _root_.Filter _root_.Finset _root_.Function _root_.Set _root_.Topology

namespace ErdosTuran

noncomputable section

/-- The periodic first Bernoulli function, with the right-continuous convention
at integers. -/
def sawtooth (x : ℝ) : ℝ := Int.fract x - 1 / 2

/-- The periodic second Bernoulli polynomial. -/
def periodicB₂ (x : ℝ) : ℝ := bernoulliFun 2 (Int.fract x)

theorem periodicB₂_eq (x : ℝ) :
    periodicB₂ x = (Int.fract x) ^ 2 - Int.fract x + 6⁻¹ := by
  simp [periodicB₂, bernoulliFun_two]

/-- A forward difference quotient of the periodic second Bernoulli polynomial. -/
def forwardQuotient (δ x : ℝ) : ℝ :=
  (periodicB₂ (x + δ) - periodicB₂ x) / (2 * δ)

/-- A backward difference quotient of the periodic second Bernoulli polynomial. -/
def backwardQuotient (δ x : ℝ) : ℝ :=
  (periodicB₂ x - periodicB₂ (x - δ)) / (2 * δ)

private theorem fract_add_small_cases (x δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Int.fract (x + δ) = Int.fract x + δ ∨
      Int.fract (x + δ) = Int.fract x + δ - 1 := by
  by_cases hδeq : δ = 1
  · subst δ
    right
    simp
  have hδlt : δ < 1 := lt_of_le_of_ne hδ1 hδeq
  have hδfract : Int.fract δ = δ := Int.fract_eq_self.mpr ⟨hδ0, hδlt⟩
  obtain ⟨z, hz⟩ := Int.fract_add x δ
  rw [hδfract] at hz
  have hzlo : (-2 : ℝ) < (z : ℝ) := by
    have hv0 := Int.fract_nonneg (x + δ)
    have hu1 := Int.fract_lt_one x
    linarith
  have hzhi : (z : ℝ) ≤ 0 := by
    have hle := Int.fract_add_le x δ
    rw [hδfract] at hle
    linarith
  have hz' : z = 0 ∨ z = -1 := by
    have hzlo' : (-2 : ℤ) < z := by exact_mod_cast hzlo
    have hzhi' : z ≤ 0 := by exact_mod_cast hzhi
    omega
  rcases hz' with rfl | rfl
  · left
    norm_num at hz ⊢
    linarith
  · right
    norm_num at hz ⊢
    linarith

private theorem fract_sub_small_cases (x δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Int.fract (x - δ) = Int.fract x - δ ∨
      Int.fract (x - δ) = Int.fract x - δ + 1 := by
  have h := fract_add_small_cases (x - δ) δ hδ0 hδ1
  simp only [sub_add_cancel] at h
  rcases h with h | h
  · left
    linarith
  · right
    linarith

/-- A forward quotient lies below the right-continuous first Bernoulli
function, up to `δ / 2`. -/
theorem forwardQuotient_sub_half_le_sawtooth (x δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    forwardQuotient δ x - δ / 2 ≤ sawtooth x := by
  have hcases := fract_add_small_cases x δ hδ.le hδ1
  rcases hcases with h | h
  · rw [forwardQuotient, periodicB₂_eq, periodicB₂_eq, sawtooth, h]
    field_simp
    ring_nf
    exact le_rfl
  · rw [forwardQuotient, periodicB₂_eq, periodicB₂_eq, sawtooth, h]
    have hu1 := Int.fract_lt_one x
    have hv0 := Int.fract_nonneg (x + δ)
    rw [h] at hv0
    field_simp
    nlinarith

/-- A backward quotient lies above the right-continuous first Bernoulli
function, up to `δ / 2`. -/
theorem sawtooth_le_backwardQuotient_add_half (x δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    sawtooth x ≤ backwardQuotient δ x + δ / 2 := by
  have hcases := fract_sub_small_cases x δ hδ.le hδ1
  rcases hcases with h | h
  · rw [backwardQuotient, periodicB₂_eq, periodicB₂_eq, sawtooth, h]
    field_simp
    ring_nf
    exact le_rfl
  · rw [backwardQuotient, periodicB₂_eq, periodicB₂_eq, sawtooth, h]
    have hu0 := Int.fract_nonneg x
    have hv1 := Int.fract_lt_one (x - δ)
    rw [h] at hv1
    field_simp
    nlinarith

/-- The interval indicator is the jump of the first periodic Bernoulli
function.  This identity includes both endpoints with the convention
`[0,b)`. -/
theorem intervalIndicator_sub_eq_sawtooth (x b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (if Int.fract x < b then (1 : ℝ) else 0) - b =
      sawtooth (x - b) - sawtooth x := by
  rw [sawtooth, sawtooth]
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  by_cases hxb : Int.fract x < b
  · rw [if_pos hxb]
    have hfract : Int.fract (x - b) = Int.fract x - b + 1 := by
      have hcases := fract_sub_small_cases x b hb0 hb1
      rcases hcases with h | h
      · have hnonneg := Int.fract_nonneg (x - b)
        rw [h] at hnonneg
        linarith
      · exact h
    rw [hfract]
    ring
  · rw [if_neg hxb]
    have hbx : b ≤ Int.fract x := le_of_not_gt hxb
    have hfract : Int.fract (x - b) = Int.fract x - b := by
      have hcases := fract_sub_small_cases x b hb0 hb1
      rcases hcases with h | h
      · exact h
      · have hlt := Int.fract_lt_one (x - b)
        rw [h] at hlt
        linarith
    rw [hfract]
    ring

/-- The real function appearing above the interval indicator. -/
def upperEnvelope (δ b x : ℝ) : ℝ :=
  b + δ + backwardQuotient δ (x - b) - forwardQuotient δ x

/-- The real function appearing below the interval indicator. -/
def lowerEnvelope (δ b x : ℝ) : ℝ :=
  b - δ + forwardQuotient δ (x - b) - backwardQuotient δ x

theorem intervalIndicator_le_upperEnvelope (x b δ : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (if Int.fract x < b then (1 : ℝ) else 0) ≤ upperEnvelope δ b x := by
  have h₁ := sawtooth_le_backwardQuotient_add_half (x - b) δ hδ hδ1
  have h₂ := forwardQuotient_sub_half_le_sawtooth x δ hδ hδ1
  have hid := intervalIndicator_sub_eq_sawtooth x b hb0 hb1
  rw [upperEnvelope]
  linarith

theorem lowerEnvelope_le_intervalIndicator (x b δ : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    lowerEnvelope δ b x ≤ (if Int.fract x < b then (1 : ℝ) else 0) := by
  have h₁ := forwardQuotient_sub_half_le_sawtooth (x - b) δ hδ hδ1
  have h₂ := sawtooth_le_backwardQuotient_add_half x δ hδ hδ1
  have hid := intervalIndicator_sub_eq_sawtooth x b hb0 hb1
  rw [lowerEnvelope]
  linarith

/-! ## Absolutely convergent Fourier expansions -/

/-- The Fourier coefficient of the periodic second Bernoulli polynomial. -/
def b₂Coeff (h : ℤ) : ℂ :=
  -(2 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * h) ^ 2

/-- Fourier coefficients of the forward Bernoulli difference quotient. -/
def forwardCoeff (δ : ℝ) (h : ℤ) : ℂ :=
  b₂Coeff h * (fourier h (δ : UnitAddCircle) - 1) / (2 * δ)

/-- Fourier coefficients of the backward Bernoulli difference quotient. -/
def backwardCoeff (δ : ℝ) (h : ℤ) : ℂ :=
  b₂Coeff h * (1 - fourier h ((-δ : ℝ) : UnitAddCircle)) / (2 * δ)

theorem hasSum_b₂_fourier (x : ℝ) :
    HasSum (fun h : ℤ => b₂Coeff h * fourier h (x : UnitAddCircle)) (periodicB₂ x) := by
  let B : C(UnitAddCircle, ℂ) :=
    ContinuousMap.mk ((↑) ∘ periodizedBernoulli 2)
      (Complex.continuous_ofReal.comp (periodizedBernoulli.continuous (by norm_num)))
  have hc : ∀ h : ℤ, fourierCoeff B h = b₂Coeff h := by
    intro h
    rw [show B = ContinuousMap.mk ((↑) ∘ periodizedBernoulli 2) _ from rfl,
      ContinuousMap.coe_mk, fourierCoeff_bernoulli_eq (by norm_num)]
    rfl
  have hs := has_pointwise_sum_fourier_series_of_summable
    ((summable_bernoulli_fourier (by norm_num : 2 ≤ 2)).congr fun h => (hc h).symm)
    (x : UnitAddCircle)
  simp_rw [hc, smul_eq_mul] at hs
  convert hs using 1
  dsimp [B]
  norm_cast
  have hxcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change x - Int.fract x ∈ AddSubgroup.zmultiples (1 : ℝ)
    rw [Int.self_sub_fract]
    exact ⟨⌊x⌋, by simp⟩
  rw [periodicB₂, hxcoe]
  unfold periodizedBernoulli
  rw [AddCircle.liftIco_coe_apply]
  refine ⟨Int.fract_nonneg x, ?_⟩
  simpa only [zero_add] using Int.fract_lt_one x

private theorem fourier_coe_add (h : ℤ) (x y : ℝ) :
    fourier h ((x + y : ℝ) : UnitAddCircle) =
      fourier h (y : UnitAddCircle) * fourier h (x : UnitAddCircle) := by
  rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hasSum_forwardCoeff (δ x : ℝ) :
    HasSum (fun h : ℤ => forwardCoeff δ h * fourier h (x : UnitAddCircle))
      (forwardQuotient δ x) := by
  have hd := ((hasSum_b₂_fourier (x + δ)).sub (hasSum_b₂_fourier x)).div_const
    (2 * δ : ℂ)
  have heq : (fun h : ℤ => forwardCoeff δ h * fourier h (x : UnitAddCircle)) =
      (fun h : ℤ => (b₂Coeff h * fourier h ((x + δ : ℝ) : UnitAddCircle) -
        b₂Coeff h * fourier h (x : UnitAddCircle)) / (2 * δ)) := by
    funext h
    change b₂Coeff h * (fourier h (δ : UnitAddCircle) - 1) / (2 * δ) *
      fourier h (x : UnitAddCircle) = _
    rw [fourier_coe_add]
    ring
  rw [heq]
  exact_mod_cast hd

theorem hasSum_backwardCoeff (δ x : ℝ) :
    HasSum (fun h : ℤ => backwardCoeff δ h * fourier h (x : UnitAddCircle))
      (backwardQuotient δ x) := by
  have hd := ((hasSum_b₂_fourier x).sub (hasSum_b₂_fourier (x - δ))).div_const
    (2 * δ : ℂ)
  have heq : (fun h : ℤ => backwardCoeff δ h * fourier h (x : UnitAddCircle)) =
      (fun h : ℤ => (b₂Coeff h * fourier h (x : UnitAddCircle) -
        b₂Coeff h * fourier h ((x - δ : ℝ) : UnitAddCircle)) / (2 * δ)) := by
    funext h
    change b₂Coeff h * (1 - fourier h ((-δ : ℝ) : UnitAddCircle)) / (2 * δ) *
      fourier h (x : UnitAddCircle) = _
    have hadd : fourier h ((x - δ : ℝ) : UnitAddCircle) =
        fourier h ((-δ : ℝ) : UnitAddCircle) * fourier h (x : UnitAddCircle) := by
      simpa only [sub_eq_add_neg] using fourier_coe_add h x (-δ)
    rw [hadd]
    ring
  rw [heq]
  exact_mod_cast hd

/-- Coefficients of the zero-mean part of the upper envelope. -/
def upperCoeff (δ b : ℝ) (h : ℤ) : ℂ :=
  backwardCoeff δ h * fourier h ((-b : ℝ) : UnitAddCircle) - forwardCoeff δ h

/-- Coefficients of the zero-mean part of the lower envelope. -/
def lowerCoeff (δ b : ℝ) (h : ℤ) : ℂ :=
  forwardCoeff δ h * fourier h ((-b : ℝ) : UnitAddCircle) - backwardCoeff δ h

theorem hasSum_upperCoeff (δ b x : ℝ) :
    HasSum (fun h : ℤ => upperCoeff δ b h * fourier h (x : UnitAddCircle))
      (upperEnvelope δ b x - (b + δ)) := by
  have hb := hasSum_backwardCoeff δ (x - b)
  have hf := hasSum_forwardCoeff δ x
  have heq : (fun h : ℤ => upperCoeff δ b h * fourier h (x : UnitAddCircle)) =
      (fun h : ℤ => backwardCoeff δ h * fourier h ((x - b : ℝ) : UnitAddCircle) -
        forwardCoeff δ h * fourier h (x : UnitAddCircle)) := by
    funext h
    rw [upperCoeff]
    have hadd : fourier h ((x - b : ℝ) : UnitAddCircle) =
        fourier h ((-b : ℝ) : UnitAddCircle) * fourier h (x : UnitAddCircle) := by
      simpa only [sub_eq_add_neg] using fourier_coe_add h x (-b)
    rw [hadd]
    ring
  rw [heq]
  have hval : upperEnvelope δ b x - (b + δ) =
      backwardQuotient δ (x - b) - forwardQuotient δ x := by
    unfold upperEnvelope
    ring
  have hvalc : (upperEnvelope δ b x : ℂ) - ((b : ℂ) + δ) =
      (backwardQuotient δ (x - b) : ℂ) - forwardQuotient δ x := by
    exact_mod_cast hval
  rw [hvalc]
  exact_mod_cast hb.sub hf

theorem hasSum_lowerCoeff (δ b x : ℝ) :
    HasSum (fun h : ℤ => lowerCoeff δ b h * fourier h (x : UnitAddCircle))
      (lowerEnvelope δ b x - (b - δ)) := by
  have hf := hasSum_forwardCoeff δ (x - b)
  have hb := hasSum_backwardCoeff δ x
  have heq : (fun h : ℤ => lowerCoeff δ b h * fourier h (x : UnitAddCircle)) =
      (fun h : ℤ => forwardCoeff δ h * fourier h ((x - b : ℝ) : UnitAddCircle) -
        backwardCoeff δ h * fourier h (x : UnitAddCircle)) := by
    funext h
    rw [lowerCoeff]
    have hadd : fourier h ((x - b : ℝ) : UnitAddCircle) =
        fourier h ((-b : ℝ) : UnitAddCircle) * fourier h (x : UnitAddCircle) := by
      simpa only [sub_eq_add_neg] using fourier_coe_add h x (-b)
    rw [hadd]
    ring
  rw [heq]
  have hval : lowerEnvelope δ b x - (b - δ) =
      forwardQuotient δ (x - b) - backwardQuotient δ x := by
    unfold lowerEnvelope
    ring
  have hvalc : (lowerEnvelope δ b x : ℂ) - ((b : ℂ) - δ) =
      (forwardQuotient δ (x - b) : ℂ) - backwardQuotient δ x := by
    exact_mod_cast hval
  rw [hvalc]
  exact_mod_cast hf.sub hb

/-! ## Coefficient estimates -/

@[simp]
theorem norm_fourier_apply (h : ℤ) (x : UnitAddCircle) : ‖fourier h x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem norm_fourier_sub_one_le (h : ℤ) (x : ℝ) :
    ‖fourier h (x : UnitAddCircle) - 1‖ ≤
      2 * Real.pi * |(h : ℝ)| * |x| := by
  rw [fourier_coe_apply]
  have ht := Real.norm_exp_I_mul_ofReal_sub_one_le
    (x := 2 * Real.pi * (h : ℝ) * x)
  convert ht using 1
  · congr 3
    push_cast
    ring
  · simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]

theorem norm_b₂Coeff_le (h : ℤ) (hh : h ≠ 0) :
    ‖b₂Coeff h‖ ≤ ((h : ℝ) ^ 2)⁻¹ := by
  rw [b₂Coeff, norm_div, norm_neg, norm_pow]
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  simp only [Real.norm_of_nonneg Real.pi_pos.le]
  norm_num
  have hhabs : 0 < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast hh)
  have hpi : 1 ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
  calc
    2 / (2 * Real.pi * |(h : ℝ)|) ^ 2 =
        1 / ((2 * Real.pi * |(h : ℝ)|) ^ 2 / 2) := by field_simp
    _ ≤ 1 / |(h : ℝ)| ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg ((Real.pi - 1) * |(h : ℝ)|)]
    _ = ((h : ℝ) ^ 2)⁻¹ := by rw [one_div, sq_abs]

theorem norm_forwardCoeff_le_harmonic (δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hh : h ≠ 0) :
    ‖forwardCoeff δ h‖ ≤ 4 / |(h : ℝ)| := by
  rw [forwardCoeff, norm_div, norm_mul]
  norm_num [Real.norm_eq_abs, abs_of_pos hδ]
  have hc := norm_b₂Coeff_le h hh
  have he := norm_fourier_sub_one_le h δ
  have he' : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * h * δ) - 1‖ ≤
      2 * Real.pi * |(h : ℝ)| * δ := by
    simpa [fourier_coe_apply, abs_of_pos hδ] using he
  have habs : 0 < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast hh)
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  calc
    _ ≤ ((h : ℝ) ^ 2)⁻¹ * (2 * Real.pi * |(h : ℝ)| * δ) / (2 * δ) := by
      gcongr
    _ = Real.pi / |(h : ℝ)| := by rw [← sq_abs]; field_simp
    _ ≤ 4 / |(h : ℝ)| := by gcongr

theorem norm_backwardCoeff_le_harmonic (δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hh : h ≠ 0) :
    ‖backwardCoeff δ h‖ ≤ 4 / |(h : ℝ)| := by
  have he := norm_fourier_sub_one_le h (-δ)
  have heback : ‖1 - fourier h ((-δ : ℝ) : UnitAddCircle)‖ ≤
      2 * Real.pi * |(h : ℝ)| * δ := by
    rw [norm_sub_rev]
    simpa [abs_of_pos hδ] using he
  rw [backwardCoeff, norm_div, norm_mul]
  norm_num [Real.norm_eq_abs, abs_of_pos hδ]
  have hc := norm_b₂Coeff_le h hh
  have habs : 0 < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast hh)
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  calc
    _ ≤ ((h : ℝ) ^ 2)⁻¹ * (2 * Real.pi * |(h : ℝ)| * δ) / (2 * δ) := by
      gcongr
      simpa [fourier_coe_apply] using heback
    _ = Real.pi / |(h : ℝ)| := by rw [← sq_abs]; field_simp
    _ ≤ 4 / |(h : ℝ)| := by gcongr

theorem norm_upperCoeff_le_harmonic (δ b : ℝ) (h : ℤ)
    (hδ : 0 < δ) (hh : h ≠ 0) :
    ‖upperCoeff δ b h‖ ≤ 8 / |(h : ℝ)| := by
  rw [upperCoeff]
  calc
    _ ≤ ‖backwardCoeff δ h * fourier h ((-b : ℝ) : UnitAddCircle)‖ +
        ‖forwardCoeff δ h‖ := norm_sub_le _ _
    _ = ‖backwardCoeff δ h‖ + ‖forwardCoeff δ h‖ := by
      rw [norm_mul, norm_fourier_apply, mul_one]
    _ ≤ 4 / |(h : ℝ)| + 4 / |(h : ℝ)| :=
      add_le_add (norm_backwardCoeff_le_harmonic δ h hδ hh)
        (norm_forwardCoeff_le_harmonic δ h hδ hh)
    _ = 8 / |(h : ℝ)| := by ring

theorem norm_lowerCoeff_le_harmonic (δ b : ℝ) (h : ℤ)
    (hδ : 0 < δ) (hh : h ≠ 0) :
    ‖lowerCoeff δ b h‖ ≤ 8 / |(h : ℝ)| := by
  rw [lowerCoeff]
  calc
    _ ≤ ‖forwardCoeff δ h * fourier h ((-b : ℝ) : UnitAddCircle)‖ +
        ‖backwardCoeff δ h‖ := norm_sub_le _ _
    _ = ‖forwardCoeff δ h‖ + ‖backwardCoeff δ h‖ := by
      rw [norm_mul, norm_fourier_apply, mul_one]
    _ ≤ 4 / |(h : ℝ)| + 4 / |(h : ℝ)| :=
      add_le_add (norm_forwardCoeff_le_harmonic δ h hδ hh)
        (norm_backwardCoeff_le_harmonic δ h hδ hh)
    _ = 8 / |(h : ℝ)| := by ring

/-! ## An explicit square-series tail -/

theorem nat_square_tail (H : ℕ) (hH : 1 ≤ H) :
    (∑' n : ℕ, 1 / (((n + H + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / (H : ℝ) := by
  let b : ℕ → ℝ := fun n ↦ (((n + H : ℕ) : ℝ))⁻¹
  have hb_nonneg (n : ℕ) : 0 ≤ b n - b (n + 1) := by
    apply sub_nonneg.mpr
    dsimp [b]
    have hpos : (0 : ℝ) < (n + H : ℕ) := by positivity
    have hle : ((n + H : ℕ) : ℝ) ≤ (n + 1 + H : ℕ) := by norm_cast; omega
    simpa only [one_div] using one_div_le_one_div_of_le hpos hle
  have hb_lim : Tendsto b atTop (nhds 0) := by
    dsimp [b]
    simpa only using
      ((tendsto_add_atTop_iff_nat H).2 (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have htel : HasSum (fun n : ℕ ↦ b n - b (n + 1)) (1 / (H : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hb_nonneg]
    simpa only [Finset.sum_range_sub', b, Nat.zero_add, one_div, sub_zero] using
      ((tendsto_const_nhds (x := b 0)).sub hb_lim)
  have hs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs_tail : Summable (fun n : ℕ ↦ 1 / (((n + H + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) (H + 1)).2 hs)
  rw [← htel.tsum_eq]
  apply Summable.tsum_le_tsum (f := fun n : ℕ ↦ 1 / (((n + H + 1 : ℕ) : ℝ) ^ 2))
    (g := fun n : ℕ ↦ b n - b (n + 1)) _ hs_tail htel.summable
  intro n
  dsimp [b]
  have hm : (0 : ℝ) < (n + H : ℕ) := by positivity
  have hm1 : (0 : ℝ) < (n + H + 1 : ℕ) := by positivity
  push_cast at hm hm1 ⊢
  field_simp
  nlinarith

theorem int_square_tail (H : ℕ) (hH : 1 ≤ H) :
    (∑' h : ℤ, if H < h.natAbs then 1 / ((h : ℝ) ^ 2) else 0) ≤ 2 / (H : ℝ) := by
  let f : ℤ → ℝ := fun h ↦ if H < h.natAbs then 1 / ((h : ℝ) ^ 2) else 0
  let gp : ℕ → ℝ := fun n ↦ if H < n then 1 / ((n : ℝ) ^ 2) else 0
  let gn : ℕ → ℝ := fun n ↦ if H < n + 1 then 1 / (((n + 1 : ℕ) : ℝ) ^ 2) else 0
  have hs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs_one : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa only using ((summable_nat_add_iff
      (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) 1).2 hs)
  have hgp : Summable gp := by
    apply (hs.indicator {n : ℕ | H < n}).congr
    intro n
    by_cases hn : H < n <;> simp [gp, hn]
  have hgn : Summable gn := by
    apply (hs_one.indicator {n : ℕ | H < n + 1}).congr
    intro n
    simp [Set.indicator_apply, gn]
  have hfp (n : ℕ) : f n = gp n := by simp [f, gp]
  have hfn (n : ℕ) : f (Int.negSucc n) = gn n := by
    by_cases hn : H < n + 1
    · simp only [f, Int.natAbs_negSucc, if_pos hn, gn]
      push_cast
      ring
    · simp only [f, Int.natAbs_negSucc, if_neg hn, gn]
  have hpos : Summable (fun n : ℕ ↦ f n) := hgp.congr (fun n ↦ (hfp n).symm)
  have hneg : Summable (fun n : ℕ ↦ f (-(n + 1))) := by
    simpa only [Int.negSucc_eq] using hgn.congr (fun n ↦ (hfn n).symm)
  have hgp_eq : (∑' n : ℕ, gp n) =
      ∑' n : ℕ, 1 / (((n + H + 1 : ℕ) : ℝ) ^ 2) := by
    have hsplit := hgp.sum_add_tsum_nat_add (H + 1)
    rw [show ∑ i ∈ Finset.range (H + 1), gp i = 0 by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      have hnot : ¬ H < i := by omega
      rw [show gp i = 0 by simp only [gp, if_neg hnot]]] at hsplit
    have hshift (n : ℕ) : gp (n + (H + 1)) =
        1 / (((n + H + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp [gp]
      rw [if_pos (by omega)]
      push_cast
      ring
    rw [tsum_congr hshift] at hsplit
    simpa only [zero_add] using hsplit.symm
  have hgn_eq : (∑' n : ℕ, gn n) =
      ∑' n : ℕ, 1 / (((n + H + 1 : ℕ) : ℝ) ^ 2) := by
    have hsplit := hgn.sum_add_tsum_nat_add H
    rw [show ∑ i ∈ Finset.range H, gn i = 0 by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      have hnot : ¬ H < i + 1 := by omega
      rw [show gn i = 0 by simp only [gn, if_neg hnot]]] at hsplit
    have hshift (n : ℕ) : gn (n + H) =
        1 / (((n + H + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp [gn]
      rw [if_pos (by omega)]
    rw [tsum_congr hshift] at hsplit
    simpa only [zero_add] using hsplit.symm
  rw [show (∑' h : ℤ, if H < h.natAbs then 1 / ((h : ℝ) ^ 2) else 0) =
      ∑' h : ℤ, f h by rfl]
  rw [tsum_of_nat_of_neg_add_one hpos hneg]
  rw [tsum_congr hfp]
  rw [show (∑' n : ℕ, f (-(n + 1))) = ∑' n : ℕ, gn n by
    apply tsum_congr
    intro n
    simpa only [Int.negSucc_eq] using hfn n]
  rw [hgp_eq, hgn_eq]
  have htail := nat_square_tail H hH
  calc
    _ ≤ 1 / (H : ℝ) + 1 / (H : ℝ) := add_le_add htail htail
    _ = 2 / (H : ℝ) := by ring

theorem int_square_tail_subtype (H : ℕ) (hH : 1 ≤ H) :
    (∑' h : {h : ℤ // H < h.natAbs}, 1 / (((h : ℤ) : ℝ) ^ 2)) ≤ 2 / (H : ℝ) := by
  calc
    _ = ∑' h : ℤ, ({h : ℤ | H < h.natAbs}.indicator
        (fun h : ℤ ↦ 1 / ((h : ℝ) ^ 2))) h := tsum_subtype _ _
    _ ≤ 2 / (H : ℝ) := by
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using int_square_tail H hH

theorem norm_forwardCoeff_le_square (δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hh : h ≠ 0) :
    ‖forwardCoeff δ h‖ ≤ 1 / (δ * (h : ℝ) ^ 2) := by
  have hc := norm_b₂Coeff_le h hh
  have he : ‖fourier h (δ : UnitAddCircle) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖fourier h (δ : UnitAddCircle)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_fourier_apply]; norm_num
  have he' : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * h * δ) - 1‖ ≤ 2 := by
    simpa [fourier_coe_apply] using he
  rw [forwardCoeff, norm_div, norm_mul]
  norm_num [Real.norm_eq_abs, abs_of_pos hδ]
  calc
    _ ≤ ((h : ℝ) ^ 2)⁻¹ * 2 / (2 * δ) := by gcongr
    _ = ((h : ℝ) ^ 2)⁻¹ * δ⁻¹ := by
      field_simp [hδ.ne', (by exact_mod_cast hh : (h : ℝ) ≠ 0)]

theorem norm_backwardCoeff_le_square (δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hh : h ≠ 0) :
    ‖backwardCoeff δ h‖ ≤ 1 / (δ * (h : ℝ) ^ 2) := by
  have hc := norm_b₂Coeff_le h hh
  have he : ‖1 - fourier h ((-δ : ℝ) : UnitAddCircle)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖fourier h ((-δ : ℝ) : UnitAddCircle)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_fourier_apply]; norm_num
  have he' : ‖1 - (starRingEnd ℂ) (Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * h * δ))‖ ≤ 2 := by
    simpa [fourier_coe_apply] using he
  rw [backwardCoeff, norm_div, norm_mul]
  norm_num [Real.norm_eq_abs, abs_of_pos hδ]
  calc
    _ ≤ ((h : ℝ) ^ 2)⁻¹ * 2 / (2 * δ) := by gcongr
    _ = ((h : ℝ) ^ 2)⁻¹ * δ⁻¹ := by
      field_simp [hδ.ne', (by exact_mod_cast hh : (h : ℝ) ≠ 0)]

theorem norm_upperCoeff_le_square (δ b : ℝ) (h : ℤ) (hδ : 0 < δ) (hh : h ≠ 0) :
    ‖upperCoeff δ b h‖ ≤ 2 / (δ * (h : ℝ) ^ 2) := by
  rw [upperCoeff]
  calc
    _ ≤ ‖backwardCoeff δ h * fourier h ((-b : ℝ) : UnitAddCircle)‖ +
        ‖forwardCoeff δ h‖ := norm_sub_le _ _
    _ = ‖backwardCoeff δ h‖ + ‖forwardCoeff δ h‖ := by
      rw [norm_mul, norm_fourier_apply, mul_one]
    _ ≤ 1 / (δ * (h : ℝ) ^ 2) + 1 / (δ * (h : ℝ) ^ 2) :=
      add_le_add (norm_backwardCoeff_le_square δ h hδ hh)
        (norm_forwardCoeff_le_square δ h hδ hh)
    _ = 2 / (δ * (h : ℝ) ^ 2) := by ring

theorem norm_lowerCoeff_le_square (δ b : ℝ) (h : ℤ) (hδ : 0 < δ) (hh : h ≠ 0) :
    ‖lowerCoeff δ b h‖ ≤ 2 / (δ * (h : ℝ) ^ 2) := by
  rw [lowerCoeff]
  calc
    _ ≤ ‖forwardCoeff δ h * fourier h ((-b : ℝ) : UnitAddCircle)‖ +
        ‖backwardCoeff δ h‖ := norm_sub_le _ _
    _ = ‖forwardCoeff δ h‖ + ‖backwardCoeff δ h‖ := by
      rw [norm_mul, norm_fourier_apply, mul_one]
    _ ≤ 1 / (δ * (h : ℝ) ^ 2) + 1 / (δ * (h : ℝ) ^ 2) :=
      add_le_add (norm_forwardCoeff_le_square δ h hδ hh)
        (norm_backwardCoeff_le_square δ h hδ hh)
    _ = 2 / (δ * (h : ℝ) ^ 2) := by ring

/-- The symmetric frequency window `|h| ≤ H`. -/
def frequencyWindow (H : ℕ) : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ)

theorem mem_frequencyWindow_iff (H : ℕ) (h : ℤ) :
    h ∈ frequencyWindow H ↔ h.natAbs ≤ H := by
  simp only [frequencyWindow, Finset.mem_Icc]
  rcases Int.natAbs_eq h with hh | hh
  · constructor
    · intro hb
      have hc : (h.natAbs : ℤ) ≤ (H : ℤ) := hh.symm.le.trans hb.2
      exact_mod_cast hc
    · intro ha
      have hc : (h.natAbs : ℤ) ≤ (H : ℤ) := by exact_mod_cast ha
      constructor
      · rw [hh]; omega
      · exact hh.le.trans hc
  · constructor
    · intro hb
      have hc : (h.natAbs : ℤ) ≤ (H : ℤ) := by
        have ht := hb.1
        rw [hh] at ht
        omega
      exact_mod_cast hc
    · intro ha
      have hc : (h.natAbs : ℤ) ≤ (H : ℤ) := by exact_mod_cast ha
      constructor <;> rw [hh] <;> omega

private def outsideWindowEquiv (H : ℕ) :
    {h : ℤ // h ∉ frequencyWindow H} ≃ {h : ℤ // H < h.natAbs} :=
  Equiv.subtypeEquivRight fun h => by
    rw [mem_frequencyWindow_iff]
    omega

theorem upperCoeff_tail (H : ℕ) (δ b : ℝ) (hH : 1 ≤ H) (hδ : 0 < δ) :
    (∑' h : {h : ℤ // h ∉ frequencyWindow H}, ‖upperCoeff δ b h‖) ≤
      4 / (δ * H) := by
  let e := outsideWindowEquiv H
  have hsbase : Summable (fun h : ℤ => 1 / ((h : ℝ) ^ 2)) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hsrhs : Summable (fun h : {h : ℤ // h ∉ frequencyWindow H} =>
      2 / (δ * ((h : ℤ) : ℝ) ^ 2)) := by
    have hs0 := hsbase.subtype (fun h => h ∉ frequencyWindow H)
    apply (Summable.mul_left (2 / δ) hs0).congr
    intro h
    dsimp only [Function.comp_apply]
    field_simp [hδ.ne']
  have hcoeff : Summable (fun h : {h : ℤ // h ∉ frequencyWindow H} =>
      ‖upperCoeff δ b h‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsrhs
    intro h
    exact norm_upperCoeff_le_square δ b h hδ (by
      intro hz
      apply h.property
      rw [show (h : ℤ) = 0 from hz]
      simp [frequencyWindow])
  calc
    _ ≤ ∑' h : {h : ℤ // h ∉ frequencyWindow H},
        2 / (δ * (((h : ℤ) : ℝ) ^ 2)) :=
      hcoeff.tsum_le_tsum (fun h => norm_upperCoeff_le_square δ b h hδ (by
        intro hz
        apply h.property
        rw [show (h : ℤ) = 0 from hz]
        simp [frequencyWindow])) hsrhs
    _ = (2 / δ) * ∑' h : {h : ℤ // h ∉ frequencyWindow H},
        1 / ((((h : ℤ) : ℝ) ^ 2)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro h
      field_simp [hδ.ne']
    _ = (2 / δ) * ∑' h : {h : ℤ // H < h.natAbs},
        1 / ((((h : ℤ) : ℝ) ^ 2)) := by
      congr 1
      calc
        _ = ∑' h : {h : ℤ // h ∉ frequencyWindow H},
            1 / ((((e h : {h : ℤ // H < h.natAbs}) : ℤ) : ℝ) ^ 2) := by
          apply tsum_congr
          intro h
          rfl
        _ = _ := e.tsum_eq (fun h : {h : ℤ // H < h.natAbs} =>
          1 / ((((h : ℤ) : ℝ) ^ 2)))
    _ ≤ (2 / δ) * (2 / (H : ℝ)) := by
      gcongr
      exact int_square_tail_subtype H hH
    _ = 4 / (δ * H) := by field_simp [hδ.ne']; ring

theorem lowerCoeff_tail (H : ℕ) (δ b : ℝ) (hH : 1 ≤ H) (hδ : 0 < δ) :
    (∑' h : {h : ℤ // h ∉ frequencyWindow H}, ‖lowerCoeff δ b h‖) ≤
      4 / (δ * H) := by
  let e := outsideWindowEquiv H
  have hsbase : Summable (fun h : ℤ => 1 / ((h : ℝ) ^ 2)) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hsrhs : Summable (fun h : {h : ℤ // h ∉ frequencyWindow H} =>
      2 / (δ * ((h : ℤ) : ℝ) ^ 2)) := by
    have hs0 := hsbase.subtype (fun h => h ∉ frequencyWindow H)
    apply (Summable.mul_left (2 / δ) hs0).congr
    intro h
    dsimp only [Function.comp_apply]
    field_simp [hδ.ne']
  have hcoeff : Summable (fun h : {h : ℤ // h ∉ frequencyWindow H} =>
      ‖lowerCoeff δ b h‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsrhs
    intro h
    exact norm_lowerCoeff_le_square δ b h hδ (by
      intro hz
      apply h.property
      rw [show (h : ℤ) = 0 from hz]
      simp [frequencyWindow])
  calc
    _ ≤ ∑' h : {h : ℤ // h ∉ frequencyWindow H},
        2 / (δ * (((h : ℤ) : ℝ) ^ 2)) :=
      hcoeff.tsum_le_tsum (fun h => norm_lowerCoeff_le_square δ b h hδ (by
        intro hz
        apply h.property
        rw [show (h : ℤ) = 0 from hz]
        simp [frequencyWindow])) hsrhs
    _ = (2 / δ) * ∑' h : {h : ℤ // h ∉ frequencyWindow H},
        1 / ((((h : ℤ) : ℝ) ^ 2)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro h
      field_simp [hδ.ne']
    _ = (2 / δ) * ∑' h : {h : ℤ // H < h.natAbs},
        1 / ((((h : ℤ) : ℝ) ^ 2)) := by
      congr 1
      calc
        _ = ∑' h : {h : ℤ // h ∉ frequencyWindow H},
            1 / ((((e h : {h : ℤ // H < h.natAbs}) : ℤ) : ℝ) ^ 2) := by
          apply tsum_congr
          intro h
          rfl
        _ = _ := e.tsum_eq (fun h : {h : ℤ // H < h.natAbs} =>
          1 / ((((h : ℤ) : ℝ) ^ 2)))
    _ ≤ (2 / δ) * (2 / (H : ℝ)) := by
      gcongr
      exact int_square_tail_subtype H hH
    _ = 4 / (δ * H) := by field_simp [hδ.ne']; ring

/-- The finite upper trigonometric polynomial. -/
def upperPolynomial (H : ℕ) (δ b x : ℝ) : ℝ :=
  (∑ h ∈ frequencyWindow H,
    upperCoeff δ b h * fourier h (x : UnitAddCircle)).re

/-- The finite lower trigonometric polynomial. -/
def lowerPolynomial (H : ℕ) (δ b x : ℝ) : ℝ :=
  (∑ h ∈ frequencyWindow H,
    lowerCoeff δ b h * fourier h (x : UnitAddCircle)).re

theorem norm_upperEnvelope_sub_sum_le (H : ℕ) (δ b x : ℝ)
    (hH : 1 ≤ H) (hδ : 0 < δ) :
    ‖(upperEnvelope δ b x : ℂ) - ((b : ℂ) + δ) -
        ∑ h ∈ frequencyWindow H,
          upperCoeff δ b h * fourier h (x : UnitAddCircle)‖ ≤
      4 / (δ * H) := by
  let term : ℤ → ℂ := fun h => upperCoeff δ b h * fourier h (x : UnitAddCircle)
  have hs := hasSum_upperCoeff δ b x
  have hsum : Summable term := hs.summable
  have hdecomp := hsum.sum_add_tsum_subtype_compl (frequencyWindow H)
  have htotal : (∑' h : ℤ, term h) =
      (upperEnvelope δ b x : ℂ) - ((b : ℂ) + δ) := hs.tsum_eq
  have hremainder :
      (upperEnvelope δ b x : ℂ) - ((b : ℂ) + δ) -
          ∑ h ∈ frequencyWindow H, term h =
        ∑' h : {h : ℤ // h ∉ frequencyWindow H}, term h := by
    rw [← htotal, ← hdecomp]
    ring
  rw [hremainder]
  calc
    _ ≤ ∑' h : {h : ℤ // h ∉ frequencyWindow H}, ‖term h‖ :=
      norm_tsum_le_tsum_norm ((hsum.norm.subtype fun h => h ∉ frequencyWindow H))
    _ = ∑' h : {h : ℤ // h ∉ frequencyWindow H}, ‖upperCoeff δ b h‖ := by
      apply tsum_congr
      intro h
      change ‖upperCoeff δ b h * fourier h (x : UnitAddCircle)‖ = ‖upperCoeff δ b h‖
      rw [norm_mul, norm_fourier_apply, mul_one]
    _ ≤ 4 / (δ * H) := upperCoeff_tail H δ b hH hδ

theorem norm_lowerEnvelope_sub_sum_le (H : ℕ) (δ b x : ℝ)
    (hH : 1 ≤ H) (hδ : 0 < δ) :
    ‖(lowerEnvelope δ b x : ℂ) - ((b : ℂ) - δ) -
        ∑ h ∈ frequencyWindow H,
          lowerCoeff δ b h * fourier h (x : UnitAddCircle)‖ ≤
      4 / (δ * H) := by
  let term : ℤ → ℂ := fun h => lowerCoeff δ b h * fourier h (x : UnitAddCircle)
  have hs := hasSum_lowerCoeff δ b x
  have hsum : Summable term := hs.summable
  have hdecomp := hsum.sum_add_tsum_subtype_compl (frequencyWindow H)
  have htotal : (∑' h : ℤ, term h) =
      (lowerEnvelope δ b x : ℂ) - ((b : ℂ) - δ) := hs.tsum_eq
  have hremainder :
      (lowerEnvelope δ b x : ℂ) - ((b : ℂ) - δ) -
          ∑ h ∈ frequencyWindow H, term h =
        ∑' h : {h : ℤ // h ∉ frequencyWindow H}, term h := by
    rw [← htotal, ← hdecomp]
    ring
  rw [hremainder]
  calc
    _ ≤ ∑' h : {h : ℤ // h ∉ frequencyWindow H}, ‖term h‖ :=
      norm_tsum_le_tsum_norm ((hsum.norm.subtype fun h => h ∉ frequencyWindow H))
    _ = ∑' h : {h : ℤ // h ∉ frequencyWindow H}, ‖lowerCoeff δ b h‖ := by
      apply tsum_congr
      intro h
      change ‖lowerCoeff δ b h * fourier h (x : UnitAddCircle)‖ = ‖lowerCoeff δ b h‖
      rw [norm_mul, norm_fourier_apply, mul_one]
    _ ≤ 4 / (δ * H) := lowerCoeff_tail H δ b hH hδ

theorem abs_upperEnvelope_sub_polynomial_le (H : ℕ) (δ b x : ℝ)
    (hH : 1 ≤ H) (hδ : 0 < δ) :
    |upperEnvelope δ b x - (b + δ) - upperPolynomial H δ b x| ≤
      4 / (δ * H) := by
  let z : ℂ := (upperEnvelope δ b x : ℂ) - ((b : ℂ) + δ) -
    ∑ h ∈ frequencyWindow H, upperCoeff δ b h * fourier h (x : UnitAddCircle)
  have hz := norm_upperEnvelope_sub_sum_le H δ b x hH hδ
  have hre : z.re = upperEnvelope δ b x - (b + δ) - upperPolynomial H δ b x := by
    simp [z, upperPolynomial]
  rw [← hre]
  exact (Complex.abs_re_le_norm z).trans hz

theorem abs_lowerEnvelope_sub_polynomial_le (H : ℕ) (δ b x : ℝ)
    (hH : 1 ≤ H) (hδ : 0 < δ) :
    |lowerEnvelope δ b x - (b - δ) - lowerPolynomial H δ b x| ≤
      4 / (δ * H) := by
  let z : ℂ := (lowerEnvelope δ b x : ℂ) - ((b : ℂ) - δ) -
    ∑ h ∈ frequencyWindow H, lowerCoeff δ b h * fourier h (x : UnitAddCircle)
  have hz := norm_lowerEnvelope_sub_sum_le H δ b x hH hδ
  have hre : z.re = lowerEnvelope δ b x - (b - δ) - lowerPolynomial H δ b x := by
    simp [z, lowerPolynomial]
  rw [← hre]
  exact (Complex.abs_re_le_norm z).trans hz

theorem intervalIndicator_le_upperPolynomial (H : ℕ) (δ b x : ℝ)
    (hH : 1 ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (if Int.fract x < b then (1 : ℝ) else 0) ≤
      b + δ + 4 / (δ * H) + upperPolynomial H δ b x := by
  have hi := intervalIndicator_le_upperEnvelope x b δ hb0 hb1 hδ hδ1
  have ha := abs_upperEnvelope_sub_polynomial_le H δ b x hH hδ
  rw [abs_le] at ha
  linarith

theorem lowerPolynomial_le_intervalIndicator (H : ℕ) (δ b x : ℝ)
    (hH : 1 ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    b - δ - 4 / (δ * H) + lowerPolynomial H δ b x ≤
      (if Int.fract x < b then (1 : ℝ) else 0) := by
  have hi := lowerEnvelope_le_intervalIndicator x b δ hb0 hb1 hδ hδ1
  have ha := abs_lowerEnvelope_sub_polynomial_le H δ b x hH hδ
  rw [abs_le] at ha
  linarith

/-- Exponential sum over an arbitrary finite family of real phases. -/
def exponentialSum {ι : Type*} (s : Finset ι) (phase : ι → ℝ) (h : ℤ) : ℂ :=
  ∑ i ∈ s, fourier h (phase i : UnitAddCircle)

@[simp]
theorem upperCoeff_zero (δ b : ℝ) : upperCoeff δ b 0 = 0 := by
  simp [upperCoeff, backwardCoeff, forwardCoeff, b₂Coeff]

@[simp]
theorem lowerCoeff_zero (δ b : ℝ) : lowerCoeff δ b 0 = 0 := by
  simp [lowerCoeff, backwardCoeff, forwardCoeff, b₂Coeff]

/-- The nonzero modes in the symmetric frequency window. -/
def nonzeroFrequencyWindow (H : ℕ) : Finset ℤ := (frequencyWindow H).erase 0

theorem sum_upperPolynomial {ι : Type*} (s : Finset ι) (phase : ι → ℝ)
    (H : ℕ) (δ b : ℝ) :
    ∑ i ∈ s, upperPolynomial H δ b (phase i) =
      (∑ h ∈ nonzeroFrequencyWindow H,
        upperCoeff δ b h * exponentialSum s phase h).re := by
  classical
  rw [nonzeroFrequencyWindow, Finset.sum_erase (frequencyWindow H)
    (show upperCoeff δ b 0 * exponentialSum s phase 0 = 0 by simp)]
  simp_rw [upperPolynomial, exponentialSum, Complex.re_sum, mul_sum]
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm]

theorem sum_lowerPolynomial {ι : Type*} (s : Finset ι) (phase : ι → ℝ)
    (H : ℕ) (δ b : ℝ) :
    ∑ i ∈ s, lowerPolynomial H δ b (phase i) =
      (∑ h ∈ nonzeroFrequencyWindow H,
        lowerCoeff δ b h * exponentialSum s phase h).re := by
  classical
  rw [nonzeroFrequencyWindow, Finset.sum_erase (frequencyWindow H)
    (show lowerCoeff δ b 0 * exponentialSum s phase 0 = 0 by simp)]
  simp_rw [lowerPolynomial, exponentialSum, Complex.re_sum, mul_sum]
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm]

theorem abs_sum_upperPolynomial_le {ι : Type*} (s : Finset ι) (phase : ι → ℝ)
    (H : ℕ) (δ b : ℝ) (hδ : 0 < δ) :
    |∑ i ∈ s, upperPolynomial H δ b (phase i)| ≤
      ∑ h ∈ nonzeroFrequencyWindow H,
        8 / |(h : ℝ)| * ‖exponentialSum s phase h‖ := by
  classical
  rw [sum_upperPolynomial]
  calc
    _ ≤ ‖∑ h ∈ nonzeroFrequencyWindow H,
        upperCoeff δ b h * exponentialSum s phase h‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ h ∈ nonzeroFrequencyWindow H,
        ‖upperCoeff δ b h * exponentialSum s phase h‖ := norm_sum_le _ _
    _ = ∑ h ∈ nonzeroFrequencyWindow H,
        ‖upperCoeff δ b h‖ * ‖exponentialSum s phase h‖ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [norm_mul]
    _ ≤ ∑ h ∈ nonzeroFrequencyWindow H,
        8 / |(h : ℝ)| * ‖exponentialSum s phase h‖ := by
      gcongr with h hh
      exact norm_upperCoeff_le_harmonic δ b h hδ (by
        exact Finset.ne_of_mem_erase hh)

theorem abs_sum_lowerPolynomial_le {ι : Type*} (s : Finset ι) (phase : ι → ℝ)
    (H : ℕ) (δ b : ℝ) (hδ : 0 < δ) :
    |∑ i ∈ s, lowerPolynomial H δ b (phase i)| ≤
      ∑ h ∈ nonzeroFrequencyWindow H,
        8 / |(h : ℝ)| * ‖exponentialSum s phase h‖ := by
  classical
  rw [sum_lowerPolynomial]
  calc
    _ ≤ ‖∑ h ∈ nonzeroFrequencyWindow H,
        lowerCoeff δ b h * exponentialSum s phase h‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ h ∈ nonzeroFrequencyWindow H,
        ‖lowerCoeff δ b h * exponentialSum s phase h‖ := norm_sum_le _ _
    _ = ∑ h ∈ nonzeroFrequencyWindow H,
        ‖lowerCoeff δ b h‖ * ‖exponentialSum s phase h‖ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [norm_mul]
    _ ≤ ∑ h ∈ nonzeroFrequencyWindow H,
        8 / |(h : ℝ)| * ‖exponentialSum s phase h‖ := by
      gcongr with h hh
      exact norm_lowerCoeff_le_harmonic δ b h hδ (by
        exact Finset.ne_of_mem_erase hh)

/-- A quantitative Erdős--Turán inequality for the anchored half-open interval
`[0,b)`.  The smoothing width `δ` is left explicit; taking `δ = H⁻¹/²`
gives an error of order `H⁻¹/²`, while the Fourier weights are the standard
harmonic weights and are independent of `δ`. -/
theorem erdosTuran_fract_count {ι : Type*} (s : Finset ι) (phase : ι → ℝ)
    (H : ℕ) (δ b : ℝ) (hH : 1 ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |((s.filter fun i => Int.fract (phase i) < b).card : ℝ) - b * s.card| ≤
      (δ + 4 / (δ * H)) * s.card +
        ∑ h ∈ nonzeroFrequencyWindow H,
          8 / |(h : ℝ)| * ‖exponentialSum s phase h‖ := by
  classical
  let E : ℝ := ∑ h ∈ nonzeroFrequencyWindow H,
    8 / |(h : ℝ)| * ‖exponentialSum s phase h‖
  have hE0 : 0 ≤ E := by
    apply Finset.sum_nonneg
    intro h hh
    have hh0 : h ≠ 0 := Finset.ne_of_mem_erase hh
    positivity
  have hcount : ∑ i ∈ s, (if Int.fract (phase i) < b then (1 : ℝ) else 0) =
      ((s.filter fun i => Int.fract (phase i) < b).card : ℝ) := by
    simp
  have hu0 : ∑ i ∈ s, (if Int.fract (phase i) < b then (1 : ℝ) else 0) ≤
      ∑ i ∈ s, (b + δ + 4 / (δ * H) + upperPolynomial H δ b (phase i)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact intervalIndicator_le_upperPolynomial H δ b (phase i) hH hδ hδ1 hb0 hb1
  have hl0 : ∑ i ∈ s, (b - δ - 4 / (δ * H) + lowerPolynomial H δ b (phase i)) ≤
      ∑ i ∈ s, (if Int.fract (phase i) < b then (1 : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    exact lowerPolynomial_le_intervalIndicator H δ b (phase i) hH hδ hδ1 hb0 hb1
  rw [hcount] at hu0 hl0
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hu0 hl0
  have hup := abs_sum_upperPolynomial_le s phase H δ b hδ
  have hlp := abs_sum_lowerPolynomial_le s phase H δ b hδ
  change |∑ i ∈ s, upperPolynomial H δ b (phase i)| ≤ E at hup
  change |∑ i ∈ s, lowerPolynomial H δ b (phase i)| ≤ E at hlp
  rw [abs_le] at hup hlp ⊢
  constructor <;> nlinarith

end

end ErdosTuran
end

/-! ### Upstream module `ErdosProblems/Erdos387/AdditiveCharacterOrthogonality.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite additive-character orthogonality

This file records the exact finite identities used when the high-moment
argument of BNPZ Lemma 9.2 is opened.  Keeping these identities separate
from the later dyadic and divisor bookkeeping makes clear that no analytic
estimate is hidden in the character-orthogonality step.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/KloostermanOrthogonality.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Elementary mean-square identities for Kloosterman phases

The pointwise Weil estimate is deeper, but its surrounding mean-square
structure is pure finite Fourier analysis.  This file isolates the exact
identity available without any unproved character-sum input.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/InverseWeylDifferencing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Weyl differencing for reciprocal additive phases

This file records the exact phase after any finite list of positive-shift
correlations.  It is independent of the later analytic estimate for the
resulting rational-function character sum.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/FiniteWeylInequality.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A finite positive-shift Weyl inequality

The result is purely algebraic: expand a squared finite sum, separate the
diagonal, and reindex the strict upper triangle by its positive gap.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos587/Analytic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace Erdos587

/-- The standard phase `e(x) = exp(2πix)`. -/
noncomputable def phase (x : ℝ) : ℂ :=
  Real.fourierChar x

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  change ((Real.fourierChar (x + y) : Circle) : ℂ) =
    ((Real.fourierChar x : Circle) : ℂ) * Real.fourierChar y
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

lemma phase_neg (x : ℝ) : phase (-x) = starRingEnd ℂ (phase x) := by
  change ((Real.fourierChar (-x) : Circle) : ℂ) =
    starRingEnd ℂ ((Real.fourierChar x : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _

/-- Distance from a real number to the nearest integer. -/
noncomputable def nearestIntDist (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma fourierChar_intCast (n : ℤ) :
    ((Real.fourierChar (n : ℝ) : Circle) : ℂ) = 1 := by
  rw [Real.fourierChar_apply]
  rw [show (↑(2 * Real.pi * (n : ℝ)) : ℂ) * Complex.I =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- The Fourier character only depends on a real number modulo `ℤ`. -/
lemma fourierChar_sub_round (x : ℝ) :
    ((Real.fourierChar (x - (round x : ℝ)) : Circle) : ℂ) =
      Real.fourierChar x := by
  rw [AddChar.map_sub_eq_div, Circle.coe_div, fourierChar_intCast, div_one]

/-- The chord cut out by the Fourier character controls distance to the
nearest integer. -/
lemma four_mul_nearestIntDist_le_norm_fourierChar_sub_one (x : ℝ) :
    4 * nearestIntDist x ≤
      ‖((Real.fourierChar x : Circle) : ℂ) - 1‖ := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1 / 2 := by
    simpa [y] using (abs_sub_round x)
  have harg : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin harg
  have hscale : 2 / Real.pi * |Real.pi * y| = 2 * |y| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  have hreal : 4 * |y| ≤ 2 * |Real.sin (Real.pi * y)| := by
    rw [hscale] at hsin
    nlinarith
  have hnorm :
      ‖((Real.fourierChar y : Circle) : ℂ) - 1‖ =
        2 * |Real.sin (Real.pi * y)| := by
    rw [Real.fourierChar_apply]
    rw [show (↑(2 * Real.pi * y) : ℂ) * Complex.I =
        Complex.I * (2 * Real.pi * y : ℝ) by push_cast; ring]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    norm_num [abs_mul]
    congr 2
    ring
  rw [← fourierChar_sub_round x]
  change 4 * |y| ≤ ‖((Real.fourierChar y : Circle) : ℂ) - 1‖
  rwa [hnorm]

end Erdos587

end

/-! ### Upstream module `ErdosProblems/Erdos1149/KusminLandau.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright 2026.
Released under Apache 2.0 license.
-/

/-!
# A discrete Kusmin--Landau inequality

This file proves the first-derivative estimate for a finite exponential sum.
The formulation is entirely discrete: the consecutive increments of the real
phase are monotone and remain a distance at least `lambda` from the integers.

The proof is summation by parts.  For `e(x) = exp(2 * pi * I * x)`, put
`w(x) = (1 - e(x))⁻¹`.  On `0 < x < 1`, `w(x)` has real part `1/2` and
imaginary part `cot (pi*x) / 2`.  Thus `w` moves monotonically along a vertical
line when `x` is monotone.  Its total variation telescopes, while the elementary
chord estimate `4 * min(x,1-x) ≤ ‖1-e(x)‖` controls both endpoints.
-/

/-- The reciprocal chord used in the Kusmin--Landau summation-by-parts proof. -/
noncomputable def chordWeight (x : ℝ) : ℂ :=
  (1 - Erdos587.phase x)⁻¹

private lemma phase_ne_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Erdos587.phase x ≠ 1 := by
  intro h
  rw [Erdos587.phase, Real.fourierChar_apply] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him := congrArg Complex.im hn
  norm_num at him
  have hxn : x = (n : ℝ) := by
    have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply (mul_left_cancel₀ hp)
    simpa [mul_assoc, mul_left_comm, mul_comm] using him
  have hn0 : (0 : ℤ) < n := by
    exact_mod_cast (hxn ▸ hx.1)
  have hn1 : n < (1 : ℤ) := by
    exact_mod_cast (hxn ▸ hx.2)
  omega

/-- The reciprocal chord has real part `1/2` and imaginary part one half of a
cotangent on the fundamental interval. -/
private lemma chordWeight_eq_half_add_cot {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    chordWeight x = ⟨1 / 2, Real.cot (Real.pi * x) / 2⟩ := by
  have hphase : Erdos587.phase x ≠ 1 := phase_ne_one_of_mem_Ioo hx
  rw [chordWeight, Erdos587.phase, Real.fourierChar_apply]
  rw [show (↑(2 * Real.pi * x) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) by push_cast; ring]
  have hcot := Complex.cot_pi_eq_exp_ratio (x : ℂ)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cot] at hcot
  have hden : 1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ≠ 0 := by
    rw [sub_ne_zero]
    symm
    simpa [Erdos587.phase, Real.fourierChar_apply, mul_assoc, mul_left_comm, mul_comm] using hphase
  let E := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
  let c : ℂ := Real.cot (Real.pi * x)
  have hcot' : c * Complex.I * (1 - E) = E + 1 := by
    have hIden : Complex.I * (1 - E) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by simpa [E] using hden)
    have := (eq_div_iff hIden).mp hcot
    simpa [E, c, mul_assoc] using this
  have hprod : ((1 / 2 : ℂ) + c / 2 * Complex.I) * (1 - E) = 1 := by
    calc
      ((1 / 2 : ℂ) + c / 2 * Complex.I) * (1 - E) =
          ((1 - E) + c * Complex.I * (1 - E)) / 2 := by ring
      _ = ((1 - E) + (E + 1)) / 2 := by rw [hcot']
      _ = 1 := by ring
  rw [show (⟨1 / 2, Real.cot (Real.pi * x) / 2⟩ : ℂ) =
      (1 / 2 : ℂ) + c / 2 * Complex.I by
        apply Complex.ext <;> norm_num [c] <;>
          rw [← Complex.ofReal_mul, ← Complex.ofReal_cot] <;> rfl]
  rw [← one_div, div_eq_iff hden]
  simpa [E, c, mul_assoc] using hprod.symm

private lemma chordWeight_re {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (chordWeight x).re = 1 / 2 := by
  rw [chordWeight_eq_half_add_cot hx]

private lemma chordWeight_im {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (chordWeight x).im = Real.cot (Real.pi * x) / 2 := by
  rw [chordWeight_eq_half_add_cot hx]

private lemma antitoneOn_cot_pi :
    AntitoneOn (fun x : ℝ => Real.cot (Real.pi * x)) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  change Real.cot (Real.pi * y) ≤ Real.cot (Real.pi * x)
  by_cases hxy' : x = y
  · simp [hxy']
  have hlt : x < y := lt_of_le_of_ne hxy hxy'
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  rw [div_le_div_iff₀]
  · rw [← sub_nonneg, mul_comm (Real.cos (Real.pi * x)),
        mul_comm (Real.cos (Real.pi * y)),
        mul_comm (Real.sin (Real.pi * x)) (Real.cos (Real.pi * y)), ← Real.sin_sub]
    have harg : Real.pi * y - Real.pi * x ∈ Set.Icc 0 Real.pi := by
      have hpx : 0 < Real.pi * x := mul_pos Real.pi_pos hx.1
      have hpy : Real.pi * y < Real.pi := by
        simpa using mul_lt_mul_of_pos_left hy.2 Real.pi_pos
      have hpxy : Real.pi * x ≤ Real.pi * y :=
        mul_le_mul_of_nonneg_left hxy Real.pi_pos.le
      constructor <;> nlinarith
    exact Real.sin_nonneg_of_mem_Icc harg
  · exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1)
      (by simpa using mul_lt_mul_of_pos_left hy.2 Real.pi_pos)
  · exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
      (by simpa using mul_lt_mul_of_pos_left hx.2 Real.pi_pos)

private lemma antitoneOn_chordWeight_im :
    AntitoneOn (fun x : ℝ => (chordWeight x).im) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  change (chordWeight y).im ≤ (chordWeight x).im
  rw [chordWeight_im hx, chordWeight_im hy]
  exact div_le_div_of_nonneg_right (antitoneOn_cot_pi hx hy hxy) (by norm_num)

/-- If two reciprocal chords correspond to ordered frequencies in `(0,1)`,
their distance is the drop of their imaginary parts. -/
private lemma norm_chordWeight_sub_eq {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hxy : x ≤ y) :
    ‖chordWeight y - chordWeight x‖ = (chordWeight x).im - (chordWeight y).im := by
  rw [Complex.norm_def]
  have hre : (chordWeight y - chordWeight x).re = 0 := by
    simp [chordWeight_re hx, chordWeight_re hy]
  have him : (chordWeight y).im ≤ (chordWeight x).im :=
    antitoneOn_chordWeight_im hx hy hxy
  rw [Complex.normSq_apply, hre, zero_mul, zero_add]
  rw [show (chordWeight y - chordWeight x).im * (chordWeight y - chordWeight x).im =
      (chordWeight y - chordWeight x).im ^ 2 by ring]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos]
  · simp
  · simpa using sub_nonpos.mpr him

private lemma nearestIntDist_ge {x lam : ℝ} (hlam : 0 < lam)
    (hx : lam ≤ x) (hx' : x ≤ 1 - lam) :
    lam ≤ Erdos587.nearestIntDist x := by
  have hx0 : 0 ≤ x := hlam.le.trans hx
  have hx1 : x < 1 := by linarith
  rw [Erdos587.nearestIntDist, abs_sub_round_eq_min,
    Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  exact le_min hx (by linarith)

private lemma norm_chordWeight_le {x lam : ℝ} (hlam : 0 < lam)
    (hx : lam ≤ x) (hx' : x ≤ 1 - lam) :
    ‖chordWeight x‖ ≤ 1 / (4 * lam) := by
  have hdist := nearestIntDist_ge hlam hx hx'
  have hfour := Erdos587.four_mul_nearestIntDist_le_norm_fourierChar_sub_one x
  have hchord : 4 * lam ≤ ‖1 - Erdos587.phase x‖ := by
    calc
      4 * lam ≤ 4 * Erdos587.nearestIntDist x := by gcongr
      _ ≤ ‖Erdos587.phase x - 1‖ := hfour
      _ = ‖1 - Erdos587.phase x‖ := by rw [← norm_neg]; congr 1; ring
  have hlam4 : 0 < 4 * lam := mul_pos (by norm_num) hlam
  have hnorm : 0 < ‖1 - Erdos587.phase x‖ := hlam4.trans_le hchord
  rw [chordWeight, norm_inv, one_div]
  exact (inv_le_inv₀ hnorm hlam4).2 hchord

/-- A finite summation-by-parts identity adapted to consecutive differences. -/
private lemma sum_range_eq_boundary_add_variation (z w : ℕ → ℂ)
    (N : ℕ) (hzw : ∀ k < N + 1, z k = (z k - z (k + 1)) * w k) :
    ∑ k ∈ Finset.range (N + 1), z k =
      z 0 * w 0 - z (N + 1) * w N +
        ∑ k ∈ Finset.range N, z (k + 1) * (w (k + 1) - w k) := by
  induction N with
  | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Finset.sum_range_zero, add_zero]
      exact (hzw 0 (by omega)).trans (by ring)
  | succ N ih =>
      have ih' := ih (fun k hk => hzw k (by omega))
      rw [Finset.sum_range_succ, ih', Finset.sum_range_succ]
      calc
        (z 0 * w 0 - z (N + 1) * w N +
              ∑ k ∈ Finset.range N, z (k + 1) * (w (k + 1) - w k)) + z (N + 1) =
            (z 0 * w 0 - z (N + 1) * w N +
              ∑ k ∈ Finset.range N, z (k + 1) * (w (k + 1) - w k)) +
              ((z (N + 1) - z (N + 1 + 1)) * w (N + 1)) := by
                exact congrArg _ (hzw (N + 1) (by omega))
        _ = z 0 * w 0 - z (N + 1 + 1) * w (N + 1) +
              (∑ k ∈ Finset.range N, z (k + 1) * (w (k + 1) - w k) +
                z (N + 1) * (w (N + 1) - w N)) := by ring

private lemma phase_difference_mul_chordWeight (g : ℕ → ℝ) (a k : ℕ)
    (hk : g (a + k + 1) - g (a + k) ∈ Set.Ioo (0 : ℝ) 1) :
    Erdos587.phase (g (a + k)) =
      (Erdos587.phase (g (a + k)) - Erdos587.phase (g (a + (k + 1)))) *
        chordWeight (g (a + k + 1) - g (a + k)) := by
  have hphase : Erdos587.phase (g (a + k + 1) - g (a + k)) ≠ 1 :=
    phase_ne_one_of_mem_Ioo hk
  have hnext :
      Erdos587.phase (g (a + (k + 1))) =
        Erdos587.phase (g (a + k)) *
          Erdos587.phase (g (a + k + 1) - g (a + k)) := by
    rw [← Erdos587.phase_add]
    congr 1
    ring_nf
  rw [hnext, chordWeight]
  field_simp [sub_ne_zero.mpr hphase.symm]

/-- Discrete Kusmin--Landau inequality on a translated natural-number range.

The `N` sampled increments are required to be monotone and to lie in
`[λ, 1-λ]`.  The sum itself has `N` terms; asking for the last additional
increment makes the summation-by-parts boundary uniform, including `N = 0`.
-/
theorem norm_sum_phase_add_range_le_inv (g : ℕ → ℝ) (a N : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (_hlamhalf : lam ≤ 1 / 2)
    (hinc : ∀ k < N, lam ≤ g (a + k + 1) - g (a + k) ∧
      g (a + k + 1) - g (a + k) ≤ 1 - lam)
    (hmono : MonotoneOn (fun k : ℕ => g (a + k + 1) - g (a + k)) (Set.Iio N)) :
    ‖∑ k ∈ Finset.range N, Erdos587.phase (g (a + k))‖ ≤ 1 / lam := by
  cases N with
  | zero => simp [hlam.le]
  | succ M =>
      let d : ℕ → ℝ := fun k => g (a + k + 1) - g (a + k)
      let z : ℕ → ℂ := fun k => Erdos587.phase (g (a + k))
      let w : ℕ → ℂ := fun k => chordWeight (d k)
      have hd (k : ℕ) (hk : k < M + 1) : lam ≤ d k ∧ d k ≤ 1 - lam := by
        simpa [d] using hinc k (by omega)
      have hdIoo (k : ℕ) (hk : k < M + 1) : d k ∈ Set.Ioo (0 : ℝ) 1 := by
        have h := hd k hk
        constructor <;> linarith
      have hzw : ∀ k < M + 1, z k = (z k - z (k + 1)) * w k := by
        intro k hk
        simpa [z, w, d] using phase_difference_mul_chordWeight g a k (hdIoo k hk)
      have hab := sum_range_eq_boundary_add_variation z w M hzw
      rw [show M + 1 = Nat.succ M by omega] at hab
      rw [hab]
      calc
        ‖z 0 * w 0 - z (M + 1) * w M +
              ∑ k ∈ Finset.range M, z (k + 1) * (w (k + 1) - w k)‖
            ≤ ‖z 0 * w 0‖ + ‖z (M + 1) * w M‖ +
                ∑ k ∈ Finset.range M, ‖z (k + 1) * (w (k + 1) - w k)‖ := by
              calc
                _ ≤ ‖z 0 * w 0 - z (M + 1) * w M‖ +
                    ‖∑ k ∈ Finset.range M, z (k + 1) * (w (k + 1) - w k)‖ := norm_add_le _ _
                _ ≤ (‖z 0 * w 0‖ + ‖z (M + 1) * w M‖) +
                    ∑ k ∈ Finset.range M, ‖z (k + 1) * (w (k + 1) - w k)‖ := by
                      gcongr
                      · exact norm_sub_le _ _
                      · exact norm_sum_le _ _
                _ = _ := by ring
        _ = ‖w 0‖ + ‖w M‖ +
              ∑ k ∈ Finset.range M, ((w k).im - (w (k + 1)).im) := by
            congr 1
            · simp [z, Erdos587.norm_phase]
            · apply Finset.sum_congr rfl
              intro k hk
              have hkM : k < M := Finset.mem_range.mp hk
              have hdk := hdIoo k (by omega)
              have hdks := hdIoo (k + 1) (by omega)
              have hle : d k ≤ d (k + 1) :=
                hmono (by simpa using (show k < M + 1 by omega))
                  (by simpa using (show k + 1 < M + 1 by omega)) (by omega)
              simp only [norm_mul, z, w, Erdos587.norm_phase, one_mul]
              exact norm_chordWeight_sub_eq hdk hdks hle
        _ = ‖w 0‖ + ‖w M‖ + ((w 0).im - (w M).im) := by
            rw [Finset.sum_range_sub']
        _ ≤ 2 * (‖w 0‖ + ‖w M‖) := by
            have h0 := Complex.abs_im_le_norm (w 0)
            have hM := Complex.abs_im_le_norm (w M)
            rw [abs_le] at h0 hM
            linarith
        _ ≤ 2 * (1 / (4 * lam) + 1 / (4 * lam)) := by
            gcongr
            · exact norm_chordWeight_le hlam (hd 0 (by omega)).1 (hd 0 (by omega)).2
            · exact norm_chordWeight_le hlam (hd M (by omega)).1 (hd M (by omega)).2
        _ = 1 / lam := by
            field_simp [hlam.ne']
            norm_num

/-- The reflected form of the discrete Kusmin--Landau inequality.  It is
useful when the consecutive increments are antitone and lie in
`[-1+lam,-lam]`. -/
theorem norm_sum_phase_add_range_le_inv_of_antitone (g : ℕ → ℝ) (a N : ℕ)
    (lam : ℝ) (hlam : 0 < lam) (hlamhalf : lam ≤ 1 / 2)
    (hinc : ∀ k < N, -1 + lam ≤ g (a + k + 1) - g (a + k) ∧
      g (a + k + 1) - g (a + k) ≤ -lam)
    (hanti : AntitoneOn (fun k : ℕ => g (a + k + 1) - g (a + k)) (Set.Iio N)) :
    ‖∑ k ∈ Finset.range N, Erdos587.phase (g (a + k))‖ ≤ 1 / lam := by
  have hpos := norm_sum_phase_add_range_le_inv (fun n => -g n) a N lam hlam hlamhalf
    (fun k hk => by
      have h := hinc k hk
      constructor <;> linarith)
    (by
      intro i hi j hj hij
      have h := hanti hi hj hij
      dsimp at h ⊢
      linarith)
  simp only [Erdos587.phase_neg] at hpos
  rw [← map_sum] at hpos
  change ‖(starRingEnd ℂ) (∑ k ∈ Finset.range N, Erdos587.phase (g (a + k)))‖ ≤ 1 / lam at hpos
  rw [Complex.norm_conj] at hpos
  exact hpos

/-- Kusmin--Landau for positive, antitone increments.  Reversing the sampled
sequence turns these into negative, antitone increments; the one extra endpoint
increment is chosen as a repeat of the first original increment. -/
theorem norm_sum_phase_add_range_le_inv_of_antitone_pos (g : ℕ → ℝ) (a N : ℕ)
    (lam : ℝ) (hlam : 0 < lam) (hlamhalf : lam ≤ 1 / 2)
    (hinc : ∀ k < N, lam ≤ g (a + k + 1) - g (a + k) ∧
      g (a + k + 1) - g (a + k) ≤ 1 - lam)
    (hanti : AntitoneOn (fun k : ℕ => g (a + k + 1) - g (a + k)) (Set.Iio N)) :
    ‖∑ k ∈ Finset.range N, Erdos587.phase (g (a + k))‖ ≤ 1 / lam := by
  cases N with
  | zero => simp [hlam.le]
  | succ M =>
      let r : ℕ → ℝ := fun k =>
        if k < M + 1 then g (a + (M - k))
        else g a - (g (a + 1) - g a)
      have hrinc (k : ℕ) (hk : k < M + 1) :
          r (k + 1) - r k =
            -(g (a + (M - (k + 1)) + 1) - g (a + (M - (k + 1)))) := by
        by_cases hkM : k < M
        · have hks : k + 1 < M + 1 := by omega
          simp only [r, if_pos hk, if_pos hks]
          rw [show M - k = M - (k + 1) + 1 by omega]
          ring_nf
        · have hkEq : k = M := by omega
          subst k
          simp only [r, if_pos (by omega : M < M + 1), if_neg (by omega : ¬ M + 1 < M + 1)]
          simp
      have hrbound (k : ℕ) (hk : k < M + 1) :
          -1 + lam ≤ r (k + 1) - r k ∧ r (k + 1) - r k ≤ -lam := by
        rw [hrinc k hk]
        have h := hinc (M - (k + 1)) (by omega)
        constructor <;> linarith
      have hranti : AntitoneOn (fun k : ℕ => r (k + 1) - r k) (Set.Iio (M + 1)) := by
        intro i hi j hj hij
        change r (j + 1) - r j ≤ r (i + 1) - r i
        rw [hrinc i (by simpa using hi), hrinc j (by simpa using hj)]
        have hrev : M - (j + 1) ≤ M - (i + 1) := by omega
        have hold := hanti (show M - (j + 1) < M + 1 by omega)
          (show M - (i + 1) < M + 1 by omega) hrev
        linarith
      have hrev := norm_sum_phase_add_range_le_inv_of_antitone r 0 (M + 1)
        lam hlam hlamhalf (by simpa only [Nat.zero_add] using hrbound)
          (by simpa only [Nat.zero_add] using hranti)
      have hsum :
          (∑ k ∈ Finset.range (M + 1), Erdos587.phase (r (0 + k))) =
            ∑ k ∈ Finset.range (M + 1), Erdos587.phase (g (a + k)) := by
        calc
          (∑ k ∈ Finset.range (M + 1), Erdos587.phase (r (0 + k))) =
              ∑ k ∈ Finset.range (M + 1), Erdos587.phase (g (a + (M - k))) := by
                apply Finset.sum_congr rfl
                intro k hk
                simp only [Nat.zero_add, r, if_pos (Finset.mem_range.mp hk)]
          _ = ∑ k ∈ Finset.range (M + 1), Erdos587.phase (g (a + k)) := by
                simpa only [show M + 1 - 1 = M by omega] using
                  Finset.sum_range_reflect (fun k => Erdos587.phase (g (a + k))) (M + 1)
      rwa [hsum] at hrev

/-- Kusmin--Landau for negative, monotone increments.  Negating the phase
reduces this to `norm_sum_phase_add_range_le_inv_of_antitone_pos`. -/
theorem norm_sum_phase_add_range_le_inv_of_monotone_neg (g : ℕ → ℝ) (a N : ℕ)
    (lam : ℝ) (hlam : 0 < lam) (hlamhalf : lam ≤ 1 / 2)
    (hinc : ∀ k < N, -1 + lam ≤ g (a + k + 1) - g (a + k) ∧
      g (a + k + 1) - g (a + k) ≤ -lam)
    (hmono : MonotoneOn (fun k : ℕ => g (a + k + 1) - g (a + k)) (Set.Iio N)) :
    ‖∑ k ∈ Finset.range N, Erdos587.phase (g (a + k))‖ ≤ 1 / lam := by
  have hpos := norm_sum_phase_add_range_le_inv_of_antitone_pos (fun n => -g n) a N
    lam hlam hlamhalf
    (fun k hk => by
      have h := hinc k hk
      constructor <;> linarith)
    (by
      intro i hi j hj hij
      have h := hmono hi hj hij
      dsimp at h ⊢
      linarith)
  simp only [Erdos587.phase_neg] at hpos
  rw [← map_sum] at hpos
  change ‖(starRingEnd ℂ) (∑ k ∈ Finset.range N, Erdos587.phase (g (a + k)))‖ ≤ 1 / lam at hpos
  rw [Complex.norm_conj] at hpos
  exact hpos

end

/-! ### Upstream module `ErdosProblems/Erdos1149/MixedDifference.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Mixed finite differences

This file supplies the real-variable calculus used at the leaves of a
controlled Weyl-differencing tree.  An arbitrary ordered translate pair is
written as a signed positive forward difference.  Iterating this identity
turns an entire mixed history into one sign, one harmless base translation,
and a list of nonnegative forward steps.  The resulting positive differences
are then estimated by repeated applications of the mean-value theorem.
-/

namespace MixedDifference

/-! ## Positive forward differences -/

/-- A real forward difference with real displacement `h`. -/
def realPositiveDifference (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  f (x + h) - f x

/-- Iterated real forward differences.  The head of the list is the
outermost difference, matching controlled-correlation histories. -/
def iteratedRealPositiveDifference (f : ℝ → ℝ) :
    List ℝ → ℝ → ℝ
  | [], x => f x
  | h :: hs, x =>
      realPositiveDifference (iteratedRealPositiveDifference f hs) h x

@[simp] theorem iteratedRealPositiveDifference_nil
    (f : ℝ → ℝ) (x : ℝ) :
    iteratedRealPositiveDifference f [] x = f x := rfl

@[simp] theorem iteratedRealPositiveDifference_cons
    (f : ℝ → ℝ) (h : ℝ) (hs : List ℝ) (x : ℝ) :
    iteratedRealPositiveDifference f (h :: hs) x =
      iteratedRealPositiveDifference f hs (x + h) -
        iteratedRealPositiveDifference f hs x := rfl

/-! ### Localized calculus on a translation window -/

/-- A forward-difference history only asks for the derivative of the
underlying function between its base point and its total translation. -/
theorem hasDerivAt_iteratedRealPositiveDifference_of_mem_Icc
    {f f' : ℝ → ℝ} {A B x : ℝ} (hs : List ℝ)
    (hsteps : ∀ h ∈ hs, 0 ≤ h)
    (hf : ∀ y ∈ Set.Icc A B, HasDerivAt f (f' y) y)
    (hxA : A ≤ x) (hxB : x + hs.sum ≤ B) :
    HasDerivAt (iteratedRealPositiveDifference f hs)
      (iteratedRealPositiveDifference f' hs x) x := by
  induction hs generalizing x with
  | nil =>
      apply hf x
      constructor
      · exact hxA
      · simpa using hxB
  | cons h hs ih =>
      have hh : 0 ≤ h := hsteps h (by simp)
      have htail : ∀ t ∈ hs, 0 ≤ t := by
        intro t ht
        exact hsteps t (by simp [ht])
      have hxTail : x + hs.sum ≤ B := by
        have htotal : x + h + hs.sum ≤ B := by
          simpa only [List.sum_cons, add_assoc] using hxB
        linarith
      have hxhA : A ≤ x + h := hxA.trans (by linarith)
      have hxhB : x + h + hs.sum ≤ B := by
        simpa only [List.sum_cons, add_assoc] using hxB
      simp only [iteratedRealPositiveDifference_cons]
      have hderiv :=
        (ih (x := x + h) htail hxhA hxhB).comp_add_const x h |>.sub
          (ih (x := x) htail hxA hxTail)
      exact hderiv.congr_of_eventuallyEq (by
        filter_upwards [] with y
        rfl)

/-- Localized repeated mean-value bounds.  All derivatives and the final
derivative estimate are required only on a containing interval `[A,B]`;
`x + hs.sum ≤ B` is the complete translation-budget condition. -/
theorem iteratedRealPositiveDifference_bounds_on_Icc
    (F : ℕ → ℝ → ℝ) (hs : List ℝ)
    (A B L U x : ℝ)
    (hsteps : ∀ h ∈ hs, 0 ≤ h)
    (hxA : A ≤ x) (hxB : x + hs.sum ≤ B)
    (hsmooth : ∀ j < hs.length, ∀ y ∈ Set.Icc A B,
      HasDerivAt (F j) (F (j + 1) y) y)
    (hfinal : ∀ y ∈ Set.Icc A B,
      L ≤ F hs.length y ∧ F hs.length y ≤ U) :
    L * hs.prod ≤ iteratedRealPositiveDifference (F 0) hs x ∧
      iteratedRealPositiveDifference (F 0) hs x ≤ U * hs.prod := by
  induction hs generalizing F x with
  | nil =>
      have hx : x ∈ Set.Icc A B := ⟨hxA, by simpa using hxB⟩
      simpa only [iteratedRealPositiveDifference_nil, List.prod_nil,
        mul_one, List.length_nil] using hfinal x hx
  | cons h hs ih =>
      have hh : 0 ≤ h := hsteps h (by simp)
      have htail : ∀ t ∈ hs, 0 ≤ t := by
        intro t ht
        exact hsteps t (by simp [ht])
      by_cases hh0 : h = 0
      · subst h
        simp
      have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
      let G : ℕ → ℝ → ℝ := fun j ↦ F (j + 1)
      have hsmoothTail : ∀ j < hs.length, ∀ y ∈ Set.Icc A B,
          HasDerivAt (G j) (G (j + 1) y) y := by
        intro j hj y hy
        simpa only [G, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hsmooth (j + 1) (by simp only [List.length_cons]; omega) y hy
      have hfinalTail : ∀ y ∈ Set.Icc A B,
          L ≤ G hs.length y ∧ G hs.length y ≤ U := by
        intro y hy
        simpa only [G, List.length_cons, Nat.add_comm] using hfinal y hy
      have hderivBounds (y : ℝ) (hy : y ∈ Set.Icc x (x + h)) :
          L * hs.prod ≤ iteratedRealPositiveDifference (F 1) hs y ∧
            iteratedRealPositiveDifference (F 1) hs y ≤ U * hs.prod := by
        have hyA : A ≤ y := hxA.trans hy.1
        have hyB : y + hs.sum ≤ B := by
          have hbudget : x + h + hs.sum ≤ B := by
            simpa only [List.sum_cons, add_assoc] using hxB
          linarith [hy.2]
        simpa only [G] using
          ih G y htail hyA hyB hsmoothTail hfinalTail
      let g : ℝ → ℝ := iteratedRealPositiveDifference (F 0) hs
      let g' : ℝ → ℝ := iteratedRealPositiveDifference (F 1) hs
      have hgderiv (y : ℝ) (hy : y ∈ Set.Icc x (x + h)) :
          HasDerivAt g (g' y) y := by
        have hyA : A ≤ y := hxA.trans hy.1
        have hyB : y + hs.sum ≤ B := by
          have hbudget : x + h + hs.sum ≤ B := by
            simpa only [List.sum_cons, add_assoc] using hxB
          linarith [hy.2]
        apply hasDerivAt_iteratedRealPositiveDifference_of_mem_Icc hs htail
        · intro z hz
          simpa only [g, g'] using hsmooth 0 (by simp) z hz
        · exact hyA
        · exact hyB
      have hgcont : ContinuousOn g (Set.Icc x (x + h)) := by
        intro y hy
        exact (hgderiv y hy).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hcSlope⟩ := exists_hasDerivAt_eq_slope g g'
        (by linarith) hgcont (fun y hy ↦ hgderiv y ⟨hy.1.le, hy.2.le⟩)
      have hcBounds := hderivBounds c ⟨hc.1.le, hc.2.le⟩
      have hslope : g' c * h = g (x + h) - g x := by
        rw [hcSlope, show x + h - x = h by ring]
        exact div_mul_cancel₀ _ hh0
      simp only [iteratedRealPositiveDifference_cons, List.prod_cons]
      constructor <;> nlinarith

/-- Localized bounds for a unit increment.  The interval budget includes
both the history translations and the additional unit displacement. -/
theorem iteratedRealPositiveDifference_unitIncrement_bounds_on_Icc
    (F : ℕ → ℝ → ℝ) (hs : List ℝ)
    (A B L U x : ℝ)
    (hsteps : ∀ h ∈ hs, 0 ≤ h)
    (hxA : A ≤ x) (hxB : x + 1 + hs.sum ≤ B)
    (hsmooth : ∀ j < hs.length + 1, ∀ y ∈ Set.Icc A B,
      HasDerivAt (F j) (F (j + 1) y) y)
    (hfinal : ∀ y ∈ Set.Icc A B,
      L ≤ F (hs.length + 1) y ∧ F (hs.length + 1) y ≤ U) :
    L * hs.prod ≤
        iteratedRealPositiveDifference (F 0) hs (x + 1) -
          iteratedRealPositiveDifference (F 0) hs x ∧
      iteratedRealPositiveDifference (F 0) hs (x + 1) -
          iteratedRealPositiveDifference (F 0) hs x ≤ U * hs.prod := by
  have hsteps' : ∀ h ∈ (1 : ℝ) :: hs, 0 ≤ h := by
    intro h hh
    simp only [List.mem_cons] at hh
    rcases hh with rfl | hh
    · norm_num
    · exact hsteps h hh
  have h := iteratedRealPositiveDifference_bounds_on_Icc F
    ((1 : ℝ) :: hs) A B L U x hsteps' hxA (by simpa [add_assoc] using hxB)
    (by simpa using hsmooth) (by simpa using hfinal)
  simpa only [iteratedRealPositiveDifference_cons, List.prod_cons, one_mul]
    using h

/-- Localized antitonicity of a forward difference. -/
theorem antitoneOn_iteratedRealPositiveDifference_of_deriv_nonpos_on_Icc
    {f f' : ℝ → ℝ} (hs : List ℝ) (A B C D : ℝ)
    (hsteps : ∀ h ∈ hs, 0 ≤ h)
    (hCA : A ≤ C) (hDB : D + hs.sum ≤ B)
    (hf : ∀ y ∈ Set.Icc A B, HasDerivAt f (f' y) y)
    (hnonpos : ∀ y ∈ Set.Icc C D,
      iteratedRealPositiveDifference f' hs y ≤ 0) :
    AntitoneOn (iteratedRealPositiveDifference f hs) (Set.Icc C D) := by
  have hd (y : ℝ) (hy : y ∈ Set.Icc C D) :
      HasDerivAt (iteratedRealPositiveDifference f hs)
        (iteratedRealPositiveDifference f' hs y) y := by
    apply hasDerivAt_iteratedRealPositiveDifference_of_mem_Icc hs hsteps hf
    · exact hCA.trans hy.1
    · linarith [hy.2]
  apply antitoneOn_of_deriv_nonpos (convex_Icc C D)
  · intro y hy
    exact (hd y hy).continuousAt.continuousWithinAt
  · intro y hy
    exact (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hdy := hd y (interior_subset hy)
    rw [hdy.deriv]
    exact hnonpos y (interior_subset hy)

/-- If the next iterated derivative is nonpositive, the consecutive
increments are antitone on `[C,D]`. -/
theorem antitoneOn_unitIncrement_of_nextDifference_nonpos_on_Icc
    {f f' : ℝ → ℝ} (hs : List ℝ) (A B C D : ℝ)
    (hsteps : ∀ h ∈ hs, 0 ≤ h)
    (hCA : A ≤ C) (hDB : D + 1 + hs.sum ≤ B)
    (hf : ∀ y ∈ Set.Icc A B, HasDerivAt f (f' y) y)
    (hnonpos : ∀ y ∈ Set.Icc C D,
      iteratedRealPositiveDifference f' ((1 : ℝ) :: hs) y ≤ 0) :
    AntitoneOn
      (fun y ↦ iteratedRealPositiveDifference f hs (y + 1) -
        iteratedRealPositiveDifference f hs y) (Set.Icc C D) := by
  have hsteps' : ∀ h ∈ (1 : ℝ) :: hs, 0 ≤ h := by
    intro h hh
    rcases (List.mem_cons.mp hh) with rfl | hh
    · norm_num
    · exact hsteps h hh
  have hm :=
    antitoneOn_iteratedRealPositiveDifference_of_deriv_nonpos_on_Icc
      ((1 : ℝ) :: hs) A B C D hsteps' hCA (by simpa [add_assoc] using hDB)
        hf hnonpos
  intro x hx y hy hxy
  simpa only [iteratedRealPositiveDifference_cons] using hm hx hy hxy

/-- The fixed nonpositive-sign counterpart of the preceding theorem. -/
theorem antitoneOn_unitIncrement_of_finalDerivative_nonpos_on_Icc
    (F : ℕ → ℝ → ℝ) (hs : List ℝ)
    (A B C D L U : ℝ)
    (hsteps : ∀ h ∈ hs, 0 ≤ h)
    (hCA : A ≤ C) (hDB : D + 1 + hs.sum ≤ B) (hU : U ≤ 0)
    (hsmooth : ∀ j < hs.length + 2, ∀ y ∈ Set.Icc A B,
      HasDerivAt (F j) (F (j + 1) y) y)
    (hfinal : ∀ y ∈ Set.Icc A B,
      L ≤ F (hs.length + 2) y ∧ F (hs.length + 2) y ≤ U) :
    AntitoneOn
      (fun y ↦ iteratedRealPositiveDifference (F 0) hs (y + 1) -
        iteratedRealPositiveDifference (F 0) hs y) (Set.Icc C D) := by
  have hsteps' : ∀ h ∈ (1 : ℝ) :: hs, 0 ≤ h := by
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · norm_num
    · exact hsteps h hh
  let G : ℕ → ℝ → ℝ := fun j ↦ F (j + 1)
  have hnonpos (y : ℝ) (hy : y ∈ Set.Icc C D) :
      iteratedRealPositiveDifference (F 1) ((1 : ℝ) :: hs) y ≤ 0 := by
    have hyA : A ≤ y := hCA.trans hy.1
    have hyB : y + ((1 : ℝ) :: hs).sum ≤ B := by
      simp only [List.sum_cons]
      linarith [hy.2]
    have hb := iteratedRealPositiveDifference_bounds_on_Icc G
      ((1 : ℝ) :: hs) A B L U y hsteps' hyA hyB
        (by
          intro j hj z hz
          rw [List.length_cons] at hj
          simpa only [G, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            hsmooth (j + 1) (by omega) z hz)
        (by
          intro z hz
          simpa only [G, List.length_cons, Nat.add_comm, Nat.add_left_comm,
            Nat.add_assoc] using hfinal z hz)
    have hp : 0 ≤ ((1 : ℝ) :: hs).prod := List.prod_nonneg hsteps'
    have hUp : U * ((1 : ℝ) :: hs).prod ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hU hp
    simpa only [G] using hb.2.trans hUp
  apply antitoneOn_unitIncrement_of_nextDifference_nonpos_on_Icc
    hs A B C D hsteps hCA hDB
  · intro y hy
    exact hsmooth 0 (by omega) y hy
  · exact hnonpos

/-! ## Normalizing ordered translate pairs -/

/-- Difference of two real translates. -/
def realPairDifference (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  f (x + a) - f (x + b)

/-- Iterated translate-pair differences, with the head outermost. -/
def iteratedRealPairDifference (f : ℝ → ℝ) :
    List (ℝ × ℝ) → ℝ → ℝ
  | [], x => f x
  | (a, b) :: hs, x =>
      realPairDifference (iteratedRealPairDifference f hs) a b x

@[simp] theorem iteratedRealPairDifference_nil (f : ℝ → ℝ) (x : ℝ) :
    iteratedRealPairDifference f [] x = f x := rfl

@[simp] theorem iteratedRealPairDifference_cons
    (f : ℝ → ℝ) (a b : ℝ) (hs : List (ℝ × ℝ)) (x : ℝ) :
    iteratedRealPairDifference f ((a, b) :: hs) x =
      iteratedRealPairDifference f hs (x + a) -
        iteratedRealPairDifference f hs (x + b) := rfl

/-- Orientation of an ordered pair: `1` for a forward-oriented pair and
`-1` for a backward-oriented pair. -/
noncomputable def pairOrientation (a b : ℝ) : ℝ :=
  if b ≤ a then 1 else -1

/-- The nonnegative length of an ordered translate pair. -/
def pairStep (a b : ℝ) : ℝ := |a - b|

/-- The common base translation in the positive-difference normal form. -/
def pairBase (a b : ℝ) : ℝ := min a b

@[simp] theorem abs_pairOrientation (a b : ℝ) :
    |pairOrientation a b| = 1 := by
  by_cases h : b ≤ a
  · simp [pairOrientation, h]
  · simp [pairOrientation, h]

@[simp] theorem pairStep_nonneg (a b : ℝ) : 0 ≤ pairStep a b :=
  abs_nonneg _

/-- Exact signed-positive normalization of one ordered pair. -/
theorem realPairDifference_eq_orientation_mul
    (f : ℝ → ℝ) (a b x : ℝ) :
    realPairDifference f a b x =
      pairOrientation a b *
        realPositiveDifference f (pairStep a b) (x + pairBase a b) := by
  by_cases h : b ≤ a
  · rw [show pairOrientation a b = 1 by simp [pairOrientation, h]]
    simp only [realPairDifference, pairStep, pairBase, min_eq_right h,
      one_mul, realPositiveDifference]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1
    ring_nf
  · have hab : a ≤ b := le_of_not_ge h
    rw [show pairOrientation a b = -1 by simp [pairOrientation, h]]
    simp only [realPairDifference, pairStep, pairBase, min_eq_left hab,
      neg_mul, realPositiveDifference]
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    ring_nf

/-- Product of the orientation signs in a mixed history. -/
noncomputable def historyOrientation (hs : List (ℝ × ℝ)) : ℝ :=
  (hs.map fun ab ↦ pairOrientation ab.1 ab.2).prod

/-- Positive step lengths in a mixed history. -/
def historySteps (hs : List (ℝ × ℝ)) : List ℝ :=
  hs.map fun ab ↦ pairStep ab.1 ab.2

/-- Total base translation in a mixed history. -/
def historyBase (hs : List (ℝ × ℝ)) : ℝ :=
  (hs.map fun ab ↦ pairBase ab.1 ab.2).sum

@[simp] theorem length_historySteps (hs : List (ℝ × ℝ)) :
    (historySteps hs).length = hs.length := by
  simp [historySteps]

@[simp] theorem historyOrientation_nil : historyOrientation [] = 1 := rfl
@[simp] theorem historySteps_nil : historySteps [] = [] := rfl
@[simp] theorem historyBase_nil : historyBase [] = 0 := rfl

@[simp] theorem historyOrientation_cons (a b : ℝ) (hs : List (ℝ × ℝ)) :
    historyOrientation ((a, b) :: hs) =
      pairOrientation a b * historyOrientation hs := by
  simp [historyOrientation]

@[simp] theorem historySteps_cons (a b : ℝ) (hs : List (ℝ × ℝ)) :
    historySteps ((a, b) :: hs) = pairStep a b :: historySteps hs := rfl

@[simp] theorem historyBase_cons (a b : ℝ) (hs : List (ℝ × ℝ)) :
    historyBase ((a, b) :: hs) = pairBase a b + historyBase hs := by
  simp [historyBase]

theorem historySteps_nonneg (hs : List (ℝ × ℝ)) :
    ∀ h ∈ historySteps hs, 0 ≤ h := by
  intro h hh
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hh
  exact pairStep_nonneg ab.1 ab.2

@[simp] theorem abs_historyOrientation (hs : List (ℝ × ℝ)) :
    |historyOrientation hs| = 1 := by
  induction hs with
  | nil => simp
  | cons ab hs ih =>
      rcases ab with ⟨a, b⟩
      rw [historyOrientation_cons, abs_mul, abs_pairOrientation, ih, one_mul]

theorem historyOrientation_eq_one_or_neg_one (hs : List (ℝ × ℝ)) :
    historyOrientation hs = 1 ∨ historyOrientation hs = -1 := by
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (abs_historyOrientation hs)

/-- Exact normal form for a full mixed history. -/
theorem iteratedRealPairDifference_eq_normalForm
    (f : ℝ → ℝ) (hs : List (ℝ × ℝ)) (x : ℝ) :
    iteratedRealPairDifference f hs x =
      historyOrientation hs *
        iteratedRealPositiveDifference f (historySteps hs) (x + historyBase hs) := by
  induction hs generalizing x with
  | nil => simp
  | cons ab hs ih =>
      rcases ab with ⟨a, b⟩
      let g : ℝ → ℝ :=
        fun y ↦ iteratedRealPositiveDifference f (historySteps hs) y
      calc
        iteratedRealPairDifference f ((a, b) :: hs) x =
            historyOrientation hs * realPairDifference g a b
              (x + historyBase hs) := by
          rw [iteratedRealPairDifference_cons, ih, ih]
          simp only [realPairDifference, g]
          ring_nf
        _ = historyOrientation hs * pairOrientation a b *
              realPositiveDifference g (pairStep a b)
                (x + historyBase hs + pairBase a b) := by
          rw [realPairDifference_eq_orientation_mul]
          ring
        _ = historyOrientation ((a, b) :: hs) *
              iteratedRealPositiveDifference f
                (historySteps ((a, b) :: hs))
                (x + historyBase ((a, b) :: hs)) := by
          rw [historyOrientation_cons, historySteps_cons, historyBase_cons,
            iteratedRealPositiveDifference_cons]
          simp only [realPositiveDifference, g]
          congr 1 <;> ring_nf

/-! ## Natural histories and sampled smooth functions -/

/-- A controlled history entry `(d,k,l)` represents translations `k*d` and
`l*d`. -/
abbrev NatPairHistory := List (ℕ × ℕ × ℕ)

/-- Explicit positive step contributed by `(d,k,l)`. -/
def natPairStep (h : ℕ × ℕ × ℕ) : ℝ :=
  (h.1 : ℝ) * |(h.2.1 : ℝ) - h.2.2|

/-- Explicit base translation contributed by `(d,k,l)`. -/
def natPairBase (h : ℕ × ℕ × ℕ) : ℝ :=
  (h.1 : ℝ) * (min h.2.1 h.2.2 : ℕ)

def natHistorySteps (hs : NatPairHistory) : List ℝ := hs.map natPairStep

def natHistoryBase (hs : NatPairHistory) : ℝ := (hs.map natPairBase).sum

/-- Cast a controlled natural history to its two real translations. -/
def realHistory (hs : NatPairHistory) : List (ℝ × ℝ) :=
  hs.map fun h ↦ (((h.2.1 * h.1 : ℕ) : ℝ), ((h.2.2 * h.1 : ℕ) : ℝ))

@[simp] theorem length_realHistory (hs : NatPairHistory) :
    (realHistory hs).length = hs.length := by
  simp [realHistory]

theorem pairStep_nat_translations (d k l : ℕ) :
    pairStep ((k * d : ℕ) : ℝ) ((l * d : ℕ) : ℝ) =
      (d : ℝ) * |(k : ℝ) - l| := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [pairStep]
  push_cast
  calc
    |(k : ℝ) * d - (l : ℝ) * d| = |((k : ℝ) - l) * d| := by ring_nf
    _ = |(k : ℝ) - l| * |(d : ℝ)| := abs_mul _ _
    _ = (d : ℝ) * |(k : ℝ) - l| := by rw [abs_of_nonneg hd0]; ring

theorem pairBase_nat_translations (d k l : ℕ) :
    pairBase ((k * d : ℕ) : ℝ) ((l * d : ℕ) : ℝ) =
      (d : ℝ) * (min k l : ℕ) := by
  unfold pairBase
  by_cases hkl : k ≤ l
  · have hmulNat : k * d ≤ l * d := Nat.mul_le_mul_right d hkl
    have hmul : ((k * d : ℕ) : ℝ) ≤ (l * d : ℕ) := by
      exact_mod_cast hmulNat
    rw [min_eq_left hmul, min_eq_left hkl]
    push_cast
    ring
  · have hlk : l ≤ k := le_of_not_ge hkl
    have hmulNat : l * d ≤ k * d := Nat.mul_le_mul_right d hlk
    have hmul : ((l * d : ℕ) : ℝ) ≤ (k * d : ℕ) := by
      exact_mod_cast hmulNat
    rw [min_eq_right hmul, min_eq_right hlk]
    push_cast
    ring

@[simp] theorem historySteps_realHistory (hs : NatPairHistory) :
    historySteps (realHistory hs) = natHistorySteps hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      rcases h with ⟨d, k, l⟩
      simp only [realHistory, List.map_cons, historySteps_cons,
        natHistorySteps, List.map_cons]
      change pairStep ((k * d : ℕ) : ℝ) ((l * d : ℕ) : ℝ) ::
          historySteps (realHistory hs) =
        natPairStep (d, k, l) :: natHistorySteps hs
      rw [ih]
      congr 1
      exact pairStep_nat_translations d k l

@[simp] theorem historyBase_realHistory (hs : NatPairHistory) :
    historyBase (realHistory hs) = natHistoryBase hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      rcases h with ⟨d, k, l⟩
      simp only [realHistory, List.map_cons, historyBase_cons,
        natHistoryBase, List.map_cons, List.sum_cons]
      change pairBase ((k * d : ℕ) : ℝ) ((l * d : ℕ) : ℝ) +
          historyBase (realHistory hs) =
        natPairBase (d, k, l) + natHistoryBase hs
      rw [ih, pairBase_nat_translations]
      unfold natPairBase
      push_cast
      rfl

/-- Pair differences of an arbitrary real-valued natural sequence. -/
def iteratedNatPairDifference (u : ℕ → ℝ) :
    NatPairHistory → ℕ → ℝ
  | [], x => u x
  | (d, k, l) :: hs, x =>
      iteratedNatPairDifference u hs (x + k * d) -
        iteratedNatPairDifference u hs (x + l * d)

@[simp] theorem iteratedNatPairDifference_cons
    (u : ℕ → ℝ) (d k l : ℕ) (hs : NatPairHistory) (x : ℕ) :
    iteratedNatPairDifference u ((d, k, l) :: hs) x =
      iteratedNatPairDifference u hs (x + k * d) -
        iteratedNatPairDifference u hs (x + l * d) := rfl

/-- Sampling a smooth real function commutes exactly with the history cast. -/
theorem iteratedNatPairDifference_sample
    (f : ℝ → ℝ) (hs : NatPairHistory) (x : ℕ) :
    iteratedNatPairDifference (fun n ↦ f n) hs x =
      iteratedRealPairDifference f (realHistory hs) x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
      rcases h with ⟨d, k, l⟩
      simp only [iteratedNatPairDifference_cons, realHistory, List.map_cons,
        iteratedRealPairDifference_cons, ih]
      push_cast
      rfl

/-- Sampled controlled histories have the same signed-positive normal form. -/
theorem iteratedNatPairDifference_eq_normalForm
    (f : ℝ → ℝ) (hs : NatPairHistory) (x : ℕ) :
    iteratedNatPairDifference (fun n ↦ f n) hs x =
      historyOrientation (realHistory hs) *
        iteratedRealPositiveDifference f (historySteps (realHistory hs))
          ((x : ℝ) + historyBase (realHistory hs)) := by
  rw [iteratedNatPairDifference_sample,
    iteratedRealPairDifference_eq_normalForm]

/-- The unit increment of a sampled mixed history is its orientation sign
times the unit increment of the normalized positive difference. -/
theorem iteratedNatPairDifference_unitIncrement_eq_normalForm
    (f : ℝ → ℝ) (hs : NatPairHistory) (x : ℕ) :
    iteratedNatPairDifference (fun n ↦ f n) hs (x + 1) -
        iteratedNatPairDifference (fun n ↦ f n) hs x =
      historyOrientation (realHistory hs) *
        (iteratedRealPositiveDifference f (historySteps (realHistory hs))
            ((x : ℝ) + historyBase (realHistory hs) + 1) -
          iteratedRealPositiveDifference f (historySteps (realHistory hs))
            ((x : ℝ) + historyBase (realHistory hs))) := by
  rw [iteratedNatPairDifference_eq_normalForm,
    iteratedNatPairDifference_eq_normalForm]
  push_cast
  ring_nf

/-- The unit increment before applying the history orientation. -/
def normalizedNatUnitIncrement
    (f : ℝ → ℝ) (hs : NatPairHistory) (x : ℕ) : ℝ :=
  iteratedRealPositiveDifference f (historySteps (realHistory hs))
      ((x : ℝ) + historyBase (realHistory hs) + 1) -
    iteratedRealPositiveDifference f (historySteps (realHistory hs))
      ((x : ℝ) + historyBase (realHistory hs))

/-- The actual unit increment of a sampled controlled history. -/
def mixedNatUnitIncrement
    (f : ℝ → ℝ) (hs : NatPairHistory) (x : ℕ) : ℝ :=
  iteratedNatPairDifference (fun n ↦ f n) hs (x + 1) -
    iteratedNatPairDifference (fun n ↦ f n) hs x

theorem mixedNatUnitIncrement_eq_orientation_mul
    (f : ℝ → ℝ) (hs : NatPairHistory) (x : ℕ) :
    mixedNatUnitIncrement f hs x =
      historyOrientation (realHistory hs) * normalizedNatUnitIncrement f hs x := by
  exact iteratedNatPairDifference_unitIncrement_eq_normalForm f hs x

/-! ## Monotonicity and unit increments -/

/-! ## Fourier phases -/

end MixedDifference

end

/-! ### Upstream module `ErdosProblems/Erdos1149/HigherDerivative.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite higher differencing for real exponential phases

This is the algebraic higher-differencing layer used for the power phases
in Erdős problem 1149.  Successive complex correlations are identified
with Fourier phases of successive real forward differences, and the finite
Weyl inequality is honestly iterated.  The endpoint is designed to accept
a Kusmin--Landau bound.
-/

namespace HigherDerivative

/-- The standard real Fourier phase `e(x) = exp(2πix)`. -/
noncomputable def phase (x : ℝ) : ℂ :=
  Real.fourierChar x

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _

theorem phase_sub (x y : ℝ) :
    phase (x - y) = phase x * starRingEnd ℂ (phase y) := by
  have hadd (u v : ℝ) : phase (u + v) = phase u * phase v := by
    change ((Real.fourierChar (u + v) : Circle) : ℂ) =
      ((Real.fourierChar u : Circle) : ℂ) * Real.fourierChar v
    rw [AddChar.map_add_eq_mul, Circle.coe_mul]
  have hneg (u : ℝ) : phase (-u) = starRingEnd ℂ (phase u) := by
    change ((Real.fourierChar (-u) : Circle) : ℂ) =
      starRingEnd ℂ ((Real.fourierChar u : Circle) : ℂ)
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [sub_eq_add_neg, hadd, hneg]

/-! ## Continuous mixed-difference calculus -/

/-! ## Controlled-shift higher differencing

Unlike the preceding all-positive-shifts inequality, this form permits the
shift counts and step sizes to be chosen independently at every level.  It
is the form needed for nonintegral power phases: choosing small shift counts
keeps the final derivative away from nonzero integers.
-/

/-- One controlled Weyl step with `K` translates separated by the base
spacing `d`. -/
def controlledStep (K d : ℕ) (hK : 0 < K) : RestrictedWeyl.ConductorStep where
  shiftCount := K
  stepSize := d
  shiftCount_pos := hK

/-- Repeat the same controlled shift scale a prescribed number of times. -/
def constantControlledSteps (r K d : ℕ) (hK : 0 < K) :
    List RestrictedWeyl.ConductorStep :=
  List.replicate r (controlledStep K d hK)

/-- Numerical description of one history entry generated by the constant
controlled step `(K,d)`. -/
def IsConstantControlledEntry (K d : ℕ) (h : ℕ × ℕ × ℕ) : Prop :=
  h.1 = d ∧ h.2.1 < K ∧ h.2.2 < K ∧ h.2.1 ≠ h.2.2

private theorem leaf_length_eq_add_of_constantControlledSteps
    (r K d : ℕ) (hK : 0 < K)
    (base leaf : RestrictedWeyl.History)
    (hleaf : leaf ∈ RestrictedWeyl.offDiagonalHistoryLeaves
      (constantControlledSteps r K d hK) base) :
    leaf.length = r + base.length := by
  induction r generalizing base leaf with
  | zero =>
      simp only [constantControlledSteps, List.replicate_zero,
        RestrictedWeyl.offDiagonalHistoryLeaves, Finset.mem_singleton] at hleaf
      subst leaf
      simp
  | succ r ih =>
      simp only [constantControlledSteps, List.replicate_succ,
        RestrictedWeyl.offDiagonalHistoryLeaves, Finset.mem_biUnion] at hleaf
      obtain ⟨child, hchild, hleaf⟩ := hleaf
      rw [RestrictedWeyl.offDiagonalChildren] at hchild
      obtain ⟨kl, hkl, rfl⟩ := Finset.mem_image.mp hchild
      have hlen := ih ((d, kl.1, kl.2) :: base) leaf hleaf
      simp only [List.length_cons] at hlen ⊢
      omega

/-- Every constant-step leaf has exactly one entry per Weyl step. -/
theorem leaf_length_eq_of_constantControlledSteps
    (r K d : ℕ) (hK : 0 < K) (leaf : RestrictedWeyl.History)
    (hleaf : leaf ∈ RestrictedWeyl.offDiagonalHistoryLeaves
      (constantControlledSteps r K d hK) []) :
    leaf.length = r := by
  simpa using
    leaf_length_eq_add_of_constantControlledSteps r K d hK [] leaf hleaf

private theorem leaf_entries_of_constantControlledSteps_aux
    (r K d : ℕ) (hK : 0 < K)
    (base leaf : RestrictedWeyl.History)
    (hbase : ∀ h ∈ base, IsConstantControlledEntry K d h)
    (hleaf : leaf ∈ RestrictedWeyl.offDiagonalHistoryLeaves
      (constantControlledSteps r K d hK) base) :
    ∀ h ∈ leaf, IsConstantControlledEntry K d h := by
  induction r generalizing base leaf with
  | zero =>
      simp only [constantControlledSteps, List.replicate_zero,
        RestrictedWeyl.offDiagonalHistoryLeaves, Finset.mem_singleton] at hleaf
      subst leaf
      exact hbase
  | succ r ih =>
      simp only [constantControlledSteps, List.replicate_succ,
        RestrictedWeyl.offDiagonalHistoryLeaves, Finset.mem_biUnion] at hleaf
      obtain ⟨child, hchild, hleaf⟩ := hleaf
      rw [RestrictedWeyl.offDiagonalChildren] at hchild
      obtain ⟨kl, hkl, rfl⟩ := Finset.mem_image.mp hchild
      have hkl' := RestrictedWeyl.mem_offDiagonalPairs_iff.mp hkl
      apply ih ((d, kl.1, kl.2) :: base) leaf
      · intro h hh
        simp only [List.mem_cons] at hh
        rcases hh with rfl | hh
        · exact ⟨rfl, hkl'.1, hkl'.2.1, hkl'.2.2⟩
        · exact hbase h hh
      · exact hleaf

/-- Every entry of a constant-step leaf has the prescribed base step,
off-diagonal indices, and indices below the shift count. -/
theorem leaf_entries_of_constantControlledSteps
    (r K d : ℕ) (hK : 0 < K) (leaf : RestrictedWeyl.History)
    (hleaf : leaf ∈ RestrictedWeyl.offDiagonalHistoryLeaves
      (constantControlledSteps r K d hK) []) :
    ∀ h ∈ leaf, IsConstantControlledEntry K d h := by
  apply leaf_entries_of_constantControlledSteps_aux r K d hK [] leaf
  · simp
  · exact hleaf

private theorem natPairStep_lower_of_constantControlledEntry
    {K d : ℕ} {h : ℕ × ℕ × ℕ}
    (hh : IsConstantControlledEntry K d h) :
    (d : ℝ) ≤ MixedDifference.natPairStep h := by
  rcases h with ⟨d', k, l⟩
  change d' = d ∧ k < K ∧ l < K ∧ k ≠ l at hh
  rcases hh with ⟨hd, hk, hl, hne⟩
  subst d'
  simp only [MixedDifference.natPairStep]
  have habs : (1 : ℝ) ≤ |(k : ℝ) - l| := by
    rcases lt_or_gt_of_ne hne with hkl | hlk
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hkl.le))]
      have hc : (k : ℝ) + 1 ≤ l := by
        exact_mod_cast (Nat.add_one_le_iff.mpr hkl)
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlk.le))]
      have hc : (l : ℝ) + 1 ≤ k := by
        exact_mod_cast (Nat.add_one_le_iff.mpr hlk)
      linarith
  calc
    (d : ℝ) = d * 1 := by ring
    _ ≤ d * |(k : ℝ) - l| :=
      mul_le_mul_of_nonneg_left habs (by positivity)

private theorem pow_length_le_prod_natHistorySteps
    (K d : ℕ) (leaf : RestrictedWeyl.History)
    (hentries : ∀ h ∈ leaf, IsConstantControlledEntry K d h) :
    (d : ℝ) ^ leaf.length ≤ (MixedDifference.natHistorySteps leaf).prod := by
  induction leaf with
  | nil => simp [MixedDifference.natHistorySteps]
  | cons h leaf ih =>
      have hh := natPairStep_lower_of_constantControlledEntry
        (hentries h (by simp))
      have htail : ∀ t ∈ leaf, IsConstantControlledEntry K d t := by
        intro t ht
        exact hentries t (by simp [ht])
      have hi := ih htail
      have hprod0 : 0 ≤ (MixedDifference.natHistorySteps leaf).prod := by
        apply List.prod_nonneg
        intro t ht
        obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp ht
        unfold MixedDifference.natPairStep
        positivity
      simp only [List.length_cons, MixedDifference.natHistorySteps,
        List.map_cons, List.prod_cons, pow_succ]
      calc
        (d : ℝ) ^ leaf.length * d ≤
            (MixedDifference.natHistorySteps leaf).prod *
              MixedDifference.natPairStep h :=
          mul_le_mul hi hh (by positivity) hprod0
        _ = MixedDifference.natPairStep h *
            (MixedDifference.natHistorySteps leaf).prod := by ring

/-- Every constant-step leaf gains at least one factor `d` in every
positive mixed-difference step. -/
theorem pow_le_historySteps_prod_of_constantControlledSteps
    (r K d : ℕ) (hK : 0 < K) (leaf : RestrictedWeyl.History)
    (hleaf : leaf ∈ RestrictedWeyl.offDiagonalHistoryLeaves
      (constantControlledSteps r K d hK) []) :
    (d : ℝ) ^ r ≤
      (MixedDifference.historySteps (MixedDifference.realHistory leaf)).prod := by
  rw [MixedDifference.historySteps_realHistory]
  rw [← leaf_length_eq_of_constantControlledSteps r K d hK leaf hleaf]
  exact pow_length_le_prod_natHistorySteps K d leaf
    (leaf_entries_of_constantControlledSteps r K d hK leaf hleaf)

private theorem natPairBase_add_step_le_of_constantControlledEntry
    {K d : ℕ} {h : ℕ × ℕ × ℕ}
    (hh : IsConstantControlledEntry K d h) :
    MixedDifference.natPairBase h + MixedDifference.natPairStep h ≤
      (K : ℝ) * d := by
  rcases h with ⟨d', k, l⟩
  change d' = d ∧ k < K ∧ l < K ∧ k ≠ l at hh
  rcases hh with ⟨hd, hk, hl, hne⟩
  subst d'
  simp only [MixedDifference.natPairBase, MixedDifference.natPairStep]
  by_cases hkl : k ≤ l
  · rw [min_eq_left hkl,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hkl))]
    have hlK : (l : ℝ) ≤ K := by exact_mod_cast hl.le
    calc
      (d : ℝ) * k + d * (-((k : ℝ) - l)) = d * l := by ring
      _ ≤ d * K := mul_le_mul_of_nonneg_left hlK (by positivity)
      _ = (K : ℝ) * d := by ring
  · have hlk : l ≤ k := le_of_not_ge hkl
    rw [min_eq_right hlk,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlk))]
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk.le
    calc
      (d : ℝ) * l + d * ((k : ℝ) - l) = d * k := by ring
      _ ≤ d * K := mul_le_mul_of_nonneg_left hkK (by positivity)
      _ = (K : ℝ) * d := by ring

private theorem natPairStep_upper_of_constantControlledEntry
    {K d : ℕ} {h : ℕ × ℕ × ℕ}
    (hh : IsConstantControlledEntry K d h) :
    MixedDifference.natPairStep h ≤ (K : ℝ) * d := by
  have hsum := natPairBase_add_step_le_of_constantControlledEntry hh
  have hbase : 0 ≤ MixedDifference.natPairBase h := by
    unfold MixedDifference.natPairBase
    positivity
  linarith

private theorem prod_natHistorySteps_le_pow_length
    (K d : ℕ) (leaf : RestrictedWeyl.History)
    (hentries : ∀ h ∈ leaf, IsConstantControlledEntry K d h) :
    (MixedDifference.natHistorySteps leaf).prod ≤
      ((K : ℝ) * d) ^ leaf.length := by
  induction leaf with
  | nil => simp [MixedDifference.natHistorySteps]
  | cons h leaf ih =>
      have hh := natPairStep_upper_of_constantControlledEntry
        (hentries h (by simp))
      have htail : ∀ t ∈ leaf, IsConstantControlledEntry K d t := by
        intro t ht
        exact hentries t (by simp [ht])
      have hi := ih htail
      have hprod0 : 0 ≤ (MixedDifference.natHistorySteps leaf).prod := by
        apply List.prod_nonneg
        intro t ht
        obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp ht
        unfold MixedDifference.natPairStep
        positivity
      simp only [List.length_cons, MixedDifference.natHistorySteps,
        List.map_cons, List.prod_cons, pow_succ]
      calc
        MixedDifference.natPairStep h *
              (MixedDifference.natHistorySteps leaf).prod ≤
            ((K : ℝ) * d) * (((K : ℝ) * d) ^ leaf.length) :=
          mul_le_mul hh hi hprod0 (by positivity)
        _ = ((K : ℝ) * d) ^ leaf.length * ((K : ℝ) * d) := by ring

/-- Every positive mixed-difference step is at most `K*d`, so a depth-`r`
constant-step leaf has product at most `(K*d)^r`. -/
theorem historySteps_prod_le_pow_of_constantControlledSteps
    (r K d : ℕ) (hK : 0 < K) (leaf : RestrictedWeyl.History)
    (hleaf : leaf ∈ RestrictedWeyl.offDiagonalHistoryLeaves
      (constantControlledSteps r K d hK) []) :
    (MixedDifference.historySteps
        (MixedDifference.realHistory leaf)).prod ≤
      ((K : ℝ) * d) ^ r := by
  rw [MixedDifference.historySteps_realHistory,
    ← leaf_length_eq_of_constantControlledSteps r K d hK leaf hleaf]
  exact prod_natHistorySteps_le_pow_length K d leaf
    (leaf_entries_of_constantControlledSteps r K d hK leaf hleaf)

private theorem natHistoryBase_add_steps_sum_le
    (K d : ℕ) (leaf : RestrictedWeyl.History)
    (hentries : ∀ h ∈ leaf, IsConstantControlledEntry K d h) :
    MixedDifference.natHistoryBase leaf +
        (MixedDifference.natHistorySteps leaf).sum ≤
      (leaf.length : ℝ) * K * d := by
  induction leaf with
  | nil => simp [MixedDifference.natHistoryBase, MixedDifference.natHistorySteps]
  | cons h leaf ih =>
      have hh := natPairBase_add_step_le_of_constantControlledEntry
        (hentries h (by simp))
      have htail : ∀ t ∈ leaf, IsConstantControlledEntry K d t := by
        intro t ht
        exact hentries t (by simp [ht])
      have hi := ih htail
      simp only [MixedDifference.natHistoryBase,
        MixedDifference.natHistorySteps, List.map_cons, List.sum_cons,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        MixedDifference.natPairBase h +
              (List.map MixedDifference.natPairBase leaf).sum +
            (MixedDifference.natPairStep h +
              (List.map MixedDifference.natPairStep leaf).sum) =
            (MixedDifference.natPairBase h + MixedDifference.natPairStep h) +
              ((List.map MixedDifference.natPairBase leaf).sum +
                (List.map MixedDifference.natPairStep leaf).sum) := by ring
        _ ≤ (K : ℝ) * d + (leaf.length : ℝ) * K * d :=
          add_le_add hh hi
        _ = ((leaf.length : ℝ) + 1) * K * d := by ring

/-- The total base translation plus all positive step lengths of a leaf is
bounded by `r*K*d`. -/
theorem historyBase_add_steps_sum_le_of_constantControlledSteps
    (r K d : ℕ) (hK : 0 < K) (leaf : RestrictedWeyl.History)
    (hleaf : leaf ∈ RestrictedWeyl.offDiagonalHistoryLeaves
      (constantControlledSteps r K d hK) []) :
    MixedDifference.historyBase (MixedDifference.realHistory leaf) +
        (MixedDifference.historySteps (MixedDifference.realHistory leaf)).sum ≤
      (r : ℝ) * K * d := by
  rw [MixedDifference.historyBase_realHistory,
    MixedDifference.historySteps_realHistory,
    ← leaf_length_eq_of_constantControlledSteps r K d hK leaf hleaf]
  exact natHistoryBase_add_steps_sum_le K d leaf
    (leaf_entries_of_constantControlledSteps r K d hK leaf hleaf)

/-- A real translate-pair difference with translations `k*d` and `l*d`. -/
def pairDifference (f : ℕ → ℝ) (d k l x : ℕ) : ℝ :=
  f (x + k * d) - f (x + l * d)

/-- Iterated real translate-pair differences, in the history convention of
`RestrictedIntervalWeyl.iteratedPairCorrelation`. -/
def iteratedPairDifference (f : ℕ → ℝ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℝ
  | [], x => f x
  | (d, k, l) :: hs, x =>
      pairDifference (iteratedPairDifference f hs) d k l x

/-- The phase-side recursion is definitionally the natural mixed-difference
recursion analyzed in `MixedDifference`. -/
theorem iteratedPairDifference_eq_iteratedNatPairDifference
    (f : ℕ → ℝ) (hs : List (ℕ × ℕ × ℕ)) (x : ℕ) :
    iteratedPairDifference f hs x =
      MixedDifference.iteratedNatPairDifference f hs x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
      rcases h with ⟨d, k, l⟩
      simp only [iteratedPairDifference,
        MixedDifference.iteratedNatPairDifference, pairDifference, ih]

theorem iteratedPairDifference_unitIncrement_eq_mixedNatUnitIncrement
    (f : ℝ → ℝ) (hs : List (ℕ × ℕ × ℕ)) (x : ℕ) :
    iteratedPairDifference (fun n ↦ f n) hs (x + 1) -
        iteratedPairDifference (fun n ↦ f n) hs x =
      MixedDifference.mixedNatUnitIncrement f hs x := by
  simp only [iteratedPairDifference_eq_iteratedNatPairDifference,
    MixedDifference.mixedNatUnitIncrement]

/-- A uniform localized derivative window controls every normalized leaf
increment in a finite prefix. -/
theorem normalizedNatUnitIncrement_bounds_on_Icc_for_range
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hs : List (ℕ × ℕ × ℕ)) (P : ℕ)
    (A B L U : ℝ) (hF : F 0 = f)
    (hA : A ≤ MixedDifference.historyBase (MixedDifference.realHistory hs))
    (hB : (P : ℝ) + MixedDifference.historyBase
        (MixedDifference.realHistory hs) +
      (MixedDifference.historySteps (MixedDifference.realHistory hs)).sum ≤ B)
    (hsmooth : ∀ j <
        (MixedDifference.historySteps (MixedDifference.realHistory hs)).length + 1,
      ∀ y ∈ Set.Icc A B, HasDerivAt (F j) (F (j + 1) y) y)
    (hfinal : ∀ y ∈ Set.Icc A B,
      L ≤ F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 1) y ∧
        F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 1) y ≤ U) :
    ∀ k < P,
      L * (MixedDifference.historySteps (MixedDifference.realHistory hs)).prod ≤
          MixedDifference.normalizedNatUnitIncrement f hs k ∧
        MixedDifference.normalizedNatUnitIncrement f hs k ≤
          U * (MixedDifference.historySteps
            (MixedDifference.realHistory hs)).prod := by
  intro k hk
  let steps := MixedDifference.historySteps (MixedDifference.realHistory hs)
  let base := MixedDifference.historyBase (MixedDifference.realHistory hs)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkP : ((k : ℝ) + 1) ≤ P := by exact_mod_cast (Nat.add_one_le_iff.mpr hk)
  have hxA : A ≤ (k : ℝ) + base := by
    dsimp only [base]
    linarith
  have hxB : (k : ℝ) + base + 1 + steps.sum ≤ B := by
    dsimp only [steps, base] at ⊢
    linarith
  have hb := MixedDifference.iteratedRealPositiveDifference_unitIncrement_bounds_on_Icc
    F steps A B L U ((k : ℝ) + base)
      (MixedDifference.historySteps_nonneg (MixedDifference.realHistory hs))
      hxA hxB (by simpa only [steps] using hsmooth)
      (by simpa only [steps] using hfinal)
  simpa only [MixedDifference.normalizedNatUnitIncrement, steps, base, hF] using hb

/-- A nonpositive derivative one order beyond the terminal increment bound
makes the normalized increments antitone on the natural prefix. -/
theorem normalizedNatUnitIncrement_antitoneOn_Iio_of_finalDerivative_nonpos_on_Icc
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hs : List (ℕ × ℕ × ℕ)) (N : ℕ)
    (A B L U : ℝ) (hF : F 0 = f)
    (hA : A ≤ MixedDifference.historyBase (MixedDifference.realHistory hs))
    (hB : (N : ℝ) + MixedDifference.historyBase
        (MixedDifference.realHistory hs) + 1 +
      (MixedDifference.historySteps (MixedDifference.realHistory hs)).sum ≤ B)
    (hU : U ≤ 0)
    (hsmooth : ∀ j <
        (MixedDifference.historySteps (MixedDifference.realHistory hs)).length + 2,
      ∀ y ∈ Set.Icc A B, HasDerivAt (F j) (F (j + 1) y) y)
    (hfinal : ∀ y ∈ Set.Icc A B,
      L ≤ F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 2) y ∧
        F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 2) y ≤ U) :
    AntitoneOn (MixedDifference.normalizedNatUnitIncrement f hs)
      (Set.Iio N) := by
  let steps := MixedDifference.historySteps (MixedDifference.realHistory hs)
  let base := MixedDifference.historyBase (MixedDifference.realHistory hs)
  have hm := MixedDifference.antitoneOn_unitIncrement_of_finalDerivative_nonpos_on_Icc
    F steps A B base ((N : ℝ) + base) L U
      (MixedDifference.historySteps_nonneg (MixedDifference.realHistory hs))
      (by simpa only [base] using hA)
      (by simpa only [steps, base, add_assoc] using hB)
      hU (by simpa only [steps] using hsmooth)
      (by simpa only [steps] using hfinal)
  intro x hx y hy hxy
  have hxr : (x : ℝ) + base ∈ Set.Icc base ((N : ℝ) + base) := by
    constructor
    · have hx0 : (0 : ℝ) ≤ x := by positivity
      linarith
    · have hxN : (x : ℝ) ≤ N := by exact_mod_cast hx.le
      linarith
  have hyr : (y : ℝ) + base ∈ Set.Icc base ((N : ℝ) + base) := by
    constructor
    · have hy0 : (0 : ℝ) ≤ y := by positivity
      linarith
    · have hyN : (y : ℝ) ≤ N := by exact_mod_cast hy.le
      linarith
  have hxy' : (x : ℝ) + base ≤ (y : ℝ) + base := by
    have hxy'' : (x : ℝ) ≤ y := by exact_mod_cast hxy
    linarith
  have hanti := hm hxr hyr hxy'
  simpa only [MixedDifference.normalizedNatUnitIncrement, steps, base, hF,
    Nat.cast_add, Nat.cast_one] using hanti

/-- Exact compatibility of the full controlled correlation history with
iterated real pair differences. -/
theorem iteratedPairCorrelation_phase_eq
    (f : ℕ → ℝ) (hs : List (ℕ × ℕ × ℕ)) (x : ℕ) :
    RestrictedWeyl.iteratedPairCorrelation
        (fun n ↦ phase (f n)) hs x =
      phase (iteratedPairDifference f hs x) := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
      rcases h with ⟨d, k, l⟩
      simp only [RestrictedWeyl.iteratedPairCorrelation,
        RestrictedWeyl.translatedPairCorrelation,
        iteratedPairDifference, pairDifference, ih]
      rw [phase_sub]

/-- Fully explicit controlled-shift higher-differencing theorem.

Every leaf is an iterated real pair difference using exactly the prescribed
small shifts.  A first-derivative estimate such as Kusmin--Landau supplies
`hterminal`; all diagonal, off-diagonal, and finite-interval boundary losses
are then accounted for by `finiteHistoryEnvelope`. -/
theorem norm_phaseSum_le_controlledHistoryEnvelope
    (f : ℕ → ℝ) (P : ℕ)
    (steps : List RestrictedWeyl.ConductorStep)
    {terminal : ℝ} (hterminal_nonneg : 0 ≤ terminal)
    (hterminal : ∀ leaf ∈
        RestrictedWeyl.offDiagonalHistoryLeaves
          steps [],
      ‖∑ x ∈ Finset.range P,
          phase (iteratedPairDifference f leaf x)‖ ≤ terminal) :
    ‖∑ x ∈ Finset.range P, phase (f x)‖ ≤
      RestrictedWeyl.finiteHistoryEnvelope
        P terminal steps := by
  apply
    RestrictedWeyl.norm_rawPrefix_le_finiteHistoryEnvelope
      (fun n ↦ phase (f n)) (fun n ↦ (norm_phase (f n)).le) P steps
        hterminal_nonneg
  intro leaf hleaf
  simpa only [iteratedPairCorrelation_phase_eq] using
    hterminal leaf hleaf

/-- Shifted-interval version of the controlled history theorem. -/
theorem norm_phaseSum_add_le_controlledHistoryEnvelope
    (f : ℕ → ℝ) (a P : ℕ)
    (steps : List RestrictedWeyl.ConductorStep)
    {terminal : ℝ} (hterminal_nonneg : 0 ≤ terminal)
    (hterminal : ∀ leaf ∈
        RestrictedWeyl.offDiagonalHistoryLeaves
          steps [],
      ‖∑ x ∈ Finset.range P,
          phase (iteratedPairDifference (fun n ↦ f (a + n)) leaf x)‖ ≤
        terminal) :
    ‖∑ x ∈ Finset.range P, phase (f (a + x))‖ ≤
      RestrictedWeyl.finiteHistoryEnvelope
        P terminal steps := by
  exact norm_phaseSum_le_controlledHistoryEnvelope
    (fun n ↦ f (a + n)) P steps hterminal_nonneg hterminal

/-- The two orientations of the terminal first-difference hypothesis used
by Kusmin--Landau.  Pair differencing may reverse orientation, so retaining
both cases avoids an artificial ordering convention on every Weyl leaf. -/
def TerminalIncrementCondition (g : ℕ → ℝ) (N : ℕ) (lam : ℝ) : Prop :=
  ((∀ k < N, lam ≤ g (k + 1) - g k ∧ g (k + 1) - g k ≤ 1 - lam) ∧
      (MonotoneOn (fun k : ℕ ↦ g (k + 1) - g k) (Set.Iio N) ∨
        AntitoneOn (fun k : ℕ ↦ g (k + 1) - g k) (Set.Iio N))) ∨
    ((∀ k < N, -1 + lam ≤ g (k + 1) - g k ∧
        g (k + 1) - g k ≤ -lam) ∧
      (MonotoneOn (fun k : ℕ ↦ g (k + 1) - g k) (Set.Iio N) ∨
        AntitoneOn (fun k : ℕ ↦ g (k + 1) - g k) (Set.Iio N)))

/-- The complementary orientation transfer for antitone normalized
increments. -/
theorem terminalIncrementCondition_of_normalized_antitone
    (f : ℝ → ℝ) (hs : List (ℕ × ℕ × ℕ)) (N : ℕ) (lam : ℝ)
    (hbounds : ∀ k < N,
      lam ≤ MixedDifference.normalizedNatUnitIncrement f hs k ∧
        MixedDifference.normalizedNatUnitIncrement f hs k ≤ 1 - lam)
    (hanti : AntitoneOn (MixedDifference.normalizedNatUnitIncrement f hs)
      (Set.Iio N)) :
    TerminalIncrementCondition
      (iteratedPairDifference (fun n ↦ f n) hs) N lam := by
  rcases MixedDifference.historyOrientation_eq_one_or_neg_one
    (MixedDifference.realHistory hs) with hor | hor
  · left
    constructor
    · intro k hk
      have hb := hbounds k hk
      rw [iteratedPairDifference_unitIncrement_eq_mixedNatUnitIncrement,
        MixedDifference.mixedNatUnitIncrement_eq_orientation_mul, hor, one_mul]
      exact hb
    · right
      intro i hi j hj hij
      change
        iteratedPairDifference (fun n ↦ f n) hs (j + 1) -
            iteratedPairDifference (fun n ↦ f n) hs j ≤
          iteratedPairDifference (fun n ↦ f n) hs (i + 1) -
            iteratedPairDifference (fun n ↦ f n) hs i
      rw [iteratedPairDifference_unitIncrement_eq_mixedNatUnitIncrement,
        iteratedPairDifference_unitIncrement_eq_mixedNatUnitIncrement,
        MixedDifference.mixedNatUnitIncrement_eq_orientation_mul,
        MixedDifference.mixedNatUnitIncrement_eq_orientation_mul, hor,
        one_mul, one_mul]
      exact hanti hi hj hij
  · right
    constructor
    · intro k hk
      have hb := hbounds k hk
      rw [iteratedPairDifference_unitIncrement_eq_mixedNatUnitIncrement,
        MixedDifference.mixedNatUnitIncrement_eq_orientation_mul, hor,
        neg_one_mul]
      constructor <;> linarith
    · left
      intro i hi j hj hij
      change
        iteratedPairDifference (fun n ↦ f n) hs (i + 1) -
            iteratedPairDifference (fun n ↦ f n) hs i ≤
          iteratedPairDifference (fun n ↦ f n) hs (j + 1) -
            iteratedPairDifference (fun n ↦ f n) hs j
      rw [iteratedPairDifference_unitIncrement_eq_mixedNatUnitIncrement,
        iteratedPairDifference_unitIncrement_eq_mixedNatUnitIncrement,
        MixedDifference.mixedNatUnitIncrement_eq_orientation_mul,
        MixedDifference.mixedNatUnitIncrement_eq_orientation_mul, hor,
        neg_one_mul, neg_one_mul]
      exact neg_le_neg (hanti hi hj hij)

/-- Antitone-normalized counterpart of
`terminalIncrementCondition_of_derivBounds_on_Icc`. -/
theorem terminalIncrementCondition_of_derivBounds_on_Icc_of_antitone
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hs : List (ℕ × ℕ × ℕ)) (N : ℕ)
    (A B L U lam : ℝ) (hF : F 0 = f)
    (hA : A ≤ MixedDifference.historyBase (MixedDifference.realHistory hs))
    (hB : (N : ℝ) + MixedDifference.historyBase
        (MixedDifference.realHistory hs) +
      (MixedDifference.historySteps (MixedDifference.realHistory hs)).sum ≤ B)
    (hsmooth : ∀ j <
        (MixedDifference.historySteps (MixedDifference.realHistory hs)).length + 1,
      ∀ y ∈ Set.Icc A B, HasDerivAt (F j) (F (j + 1) y) y)
    (hfinal : ∀ y ∈ Set.Icc A B,
      L ≤ F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 1) y ∧
        F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 1) y ≤ U)
    (hlower : lam ≤
      L * (MixedDifference.historySteps (MixedDifference.realHistory hs)).prod)
    (hupper : U *
        (MixedDifference.historySteps (MixedDifference.realHistory hs)).prod ≤
      1 - lam)
    (hanti : AntitoneOn (MixedDifference.normalizedNatUnitIncrement f hs)
      (Set.Iio N)) :
    TerminalIncrementCondition
      (iteratedPairDifference (fun n ↦ f n) hs) N lam := by
  apply terminalIncrementCondition_of_normalized_antitone f hs N lam
  · intro k hk
    have hb := normalizedNatUnitIncrement_bounds_on_Icc_for_range
      F f hs N A B L U hF hA hB hsmooth hfinal k hk
    exact ⟨hlower.trans hb.1, hb.2.trans hupper⟩
  · exact hanti

/-- Nonpositive next derivative counterpart of
`terminalIncrementCondition_of_derivBounds_and_next_nonneg_on_Icc`; here the
normalized terminal increments are antitone. -/
theorem terminalIncrementCondition_of_derivBounds_and_next_nonpos_on_Icc
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hs : List (ℕ × ℕ × ℕ)) (N : ℕ)
    (A B L U Lnext Unext lam : ℝ) (hF : F 0 = f)
    (hA : A ≤ MixedDifference.historyBase (MixedDifference.realHistory hs))
    (hB : (N : ℝ) + MixedDifference.historyBase
        (MixedDifference.realHistory hs) + 1 +
      (MixedDifference.historySteps (MixedDifference.realHistory hs)).sum ≤ B)
    (hsmooth : ∀ j <
        (MixedDifference.historySteps (MixedDifference.realHistory hs)).length + 2,
      ∀ y ∈ Set.Icc A B, HasDerivAt (F j) (F (j + 1) y) y)
    (hterminal : ∀ y ∈ Set.Icc A B,
      L ≤ F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 1) y ∧
        F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 1) y ≤ U)
    (hnext : ∀ y ∈ Set.Icc A B,
      Lnext ≤ F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 2) y ∧
        F ((MixedDifference.historySteps
          (MixedDifference.realHistory hs)).length + 2) y ≤ Unext)
    (hUnext : Unext ≤ 0)
    (hlower : lam ≤
      L * (MixedDifference.historySteps (MixedDifference.realHistory hs)).prod)
    (hupper : U *
        (MixedDifference.historySteps (MixedDifference.realHistory hs)).prod ≤
      1 - lam) :
    TerminalIncrementCondition
      (iteratedPairDifference (fun n ↦ f n) hs) N lam := by
  apply terminalIncrementCondition_of_derivBounds_on_Icc_of_antitone
    F f hs N A B L U lam hF hA
  · linarith
  · intro j hj y hy
    exact hsmooth j (by omega) y hy
  · exact hterminal
  · exact hlower
  · exact hupper
  · exact normalizedNatUnitIncrement_antitoneOn_Iio_of_finalDerivative_nonpos_on_Icc
      F f hs N A B Lnext Unext hF hA hB hUnext hsmooth hnext

/-- Terminal Kusmin--Landau bound in the local phase notation. -/
theorem norm_phaseSum_le_inv_of_terminalIncrementCondition
    (g : ℕ → ℝ) (N : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hlamhalf : lam ≤ 1 / 2)
    (hg : TerminalIncrementCondition g N lam) :
    ‖∑ k ∈ Finset.range N, phase (g k)‖ ≤ 1 / lam := by
  rcases hg with ⟨hinc, hmono | hanti⟩ | ⟨hinc, hmono | hanti⟩
  · simpa only [phase, Erdos587.phase, zero_add] using
      norm_sum_phase_add_range_le_inv g 0 N lam hlam hlamhalf
        (by simpa only [zero_add] using hinc) (by simpa only [zero_add] using hmono)
  · simpa only [phase, Erdos587.phase, zero_add] using
      norm_sum_phase_add_range_le_inv_of_antitone_pos g 0 N lam hlam hlamhalf
        (by simpa only [zero_add] using hinc) (by simpa only [zero_add] using hanti)
  · simpa only [phase, Erdos587.phase, zero_add] using
      norm_sum_phase_add_range_le_inv_of_monotone_neg g 0 N lam hlam hlamhalf
        (by simpa only [zero_add] using hinc) (by simpa only [zero_add] using hmono)
  · simpa only [phase, Erdos587.phase, zero_add] using
      norm_sum_phase_add_range_le_inv_of_antitone g 0 N lam hlam hlamhalf
        (by simpa only [zero_add] using hinc) (by simpa only [zero_add] using hanti)

/-- Controlled finite higher-derivative test with the terminal analytic
hypotheses stated explicitly.  In monomial applications the mixed
mean-value theorem above verifies `hleaf`; the conclusion then follows from
finite Weyl differencing and Kusmin--Landau with no asymptotic gap. -/
theorem norm_phaseSum_add_le_controlled_of_terminalIncrements
    (f : ℕ → ℝ) (a P : ℕ)
    (steps : List RestrictedWeyl.ConductorStep)
    (lam : ℝ) (hlam : 0 < lam) (hlamhalf : lam ≤ 1 / 2)
    (hleaf : ∀ leaf ∈
        RestrictedWeyl.offDiagonalHistoryLeaves
          steps [],
      TerminalIncrementCondition
        (iteratedPairDifference (fun n ↦ f (a + n)) leaf) P lam) :
    ‖∑ x ∈ Finset.range P, phase (f (a + x))‖ ≤
      RestrictedWeyl.finiteHistoryEnvelope
        P (1 / lam) steps := by
  apply norm_phaseSum_add_le_controlledHistoryEnvelope
    f a P steps (by positivity)
  intro leaf hleafMem
  exact norm_phaseSum_le_inv_of_terminalIncrementCondition
    _ P lam hlam hlamhalf (hleaf leaf hleafMem)

end HigherDerivative

end

/-! ### Upstream module `ErdosProblems/Erdos1149/PowerDiscrepancy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Power discrepancy estimates for Erdős Problem 1149

This file specializes the finite higher-derivative and Erdős--Turán
machinery to the monomial phases `a * n ^ γ`.  The point of the
specialization is that the derivative order must vary with the size of the
coefficient `a`, but only through a bounded finite set when
`a ≤ X ^ A`.

The elementary parameter-selection and derivative estimates are kept here,
separate from the general analytic inequalities.
-/

/-- The real monomial whose fractional parts are counted below. -/
noncomputable def monomialValue (γ a : ℝ) (n : ℕ) : ℝ :=
  a * (n : ℝ) ^ γ

/-- The number of `n` in the half-open integer interval `[u,v)` for which
the fractional part of `a * n ^ γ` belongs to `[0,b)`. -/
noncomputable def monomialIntervalCount
    (γ a b : ℝ) (u v : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico u v).filter fun n ↦
    Int.fract (monomialValue γ a n) < b).card

/-- Signed discrepancy of the monomial fractional parts on `[u,v)` from
the expected count `b * (v-u)`. -/
noncomputable def monomialIntervalError
    (γ a b : ℝ) (u v : ℕ) : ℝ :=
  (monomialIntervalCount γ a b u v : ℝ) - b * (v - u : ℕ)

lemma monomialIntervalCount_le_length
    (γ a b : ℝ) (u v : ℕ) :
    monomialIntervalCount γ a b u v ≤ v - u := by
  classical
  unfold monomialIntervalCount
  exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico u v)

/-- The elementary bound used to absorb finitely many small dyadic
blocks in a power-saving estimate. -/
lemma abs_monomialIntervalError_le_length
    (γ a b : ℝ) (u v : ℕ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |monomialIntervalError γ a b u v| ≤ (v - u : ℕ) := by
  have hcountNat := monomialIntervalCount_le_length γ a b u v
  have hcount : (monomialIntervalCount γ a b u v : ℝ) ≤ (v - u : ℕ) := by
    exact_mod_cast hcountNat
  have hcount0 : (0 : ℝ) ≤ monomialIntervalCount γ a b u v := by
    positivity
  have hmain0 : 0 ≤ b * (v - u : ℕ) := mul_nonneg hb0 (by positivity)
  have hmain : b * (v - u : ℕ) ≤ (v - u : ℕ) := by
    have hlen : (0 : ℝ) ≤ ((v - u : ℕ) : ℝ) := Nat.cast_nonneg _
    simpa using mul_le_mul_of_nonneg_right hb1 hlen
  rw [monomialIntervalError, abs_le]
  constructor <;> linarith

/-- Exact additivity of the interval count at an intermediate integer. -/
lemma monomialIntervalCount_add
    (γ a b : ℝ) {u m v : ℕ} (hum : u ≤ m) (hmv : m ≤ v) :
    monomialIntervalCount γ a b u m + monomialIntervalCount γ a b m v =
      monomialIntervalCount γ a b u v := by
  classical
  unfold monomialIntervalCount
  let P : ℕ → Prop := fun n ↦ Int.fract (monomialValue γ a n) < b
  have hinterval : Finset.Ico u m ∪ Finset.Ico m v = Finset.Ico u v := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisjoint : Disjoint (Finset.Ico u m) (Finset.Ico m v) := by
    rw [Finset.disjoint_left]
    intro n hnum hnmv
    simp only [Finset.mem_Ico] at hnum hnmv
    omega
  have hfdisjoint : Disjoint
      ((Finset.Ico u m).filter fun n ↦ Int.fract (monomialValue γ a n) < b)
      ((Finset.Ico m v).filter fun n ↦ Int.fract (monomialValue γ a n) < b) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    omega
  rw [← Finset.card_union_of_disjoint hfdisjoint]
  congr 1
  rw [← Finset.filter_union, hinterval]

/-- Signed discrepancies add exactly across adjacent intervals. -/
lemma monomialIntervalError_add
    (γ a b : ℝ) {u m v : ℕ} (hum : u ≤ m) (hmv : m ≤ v) :
    monomialIntervalError γ a b u m + monomialIntervalError γ a b m v =
      monomialIntervalError γ a b u v := by
  rw [monomialIntervalError, monomialIntervalError, monomialIntervalError]
  have hcount := monomialIntervalCount_add γ a b hum hmv
  have hlength : (m - u) + (v - m) = v - u := by omega
  have hcountR :
      (monomialIntervalCount γ a b u m : ℝ) +
          monomialIntervalCount γ a b m v =
        monomialIntervalCount γ a b u v := by
    exact_mod_cast hcount
  rw [← hcountR, ← hlength]
  push_cast
  ring

/-- A coefficient lies in the `s`th multiplicative `X`-scale.  Real powers
are used deliberately, even though `s` is a natural number, because this is
the normalization used by the derivative estimates. -/
noncomputable def IsCoefficientScale (X a : ℝ) (s : ℕ) : Prop :=
  X ^ (s : ℝ) ≤ a ∧
    a < X ^ ((s : ℝ) + 1)

/-- The derivative order attached to the coefficient scale `s`.  If
`X^s ≤ a < X^(s+1)`, this order makes the derivative of `a*x^γ` have
size between powers `X^(-2)` and `X^0`, uniformly in `s`. -/
noncomputable def adaptiveDerivativeOrder (γ : ℝ) (s : ℕ) : ℕ :=
  s + ⌊γ⌋₊ + 2

/-- The derivative order used at the terminal Kusmin--Landau leaf.

It is one larger than `adaptiveDerivativeOrder`.  This extra derivative is
essential: if `γ = m + ρ`, with `0 < ρ < 1`, and `X^s ≤ a < X^(s+1)`,
then the `terminalDerivativeOrder`th derivative of `a*x^γ` is between fixed
multiples of `X^(ρ-3)` and `X^(ρ-2)`.  Thus its exponent stays strictly on
one side of the balancing threshold used to choose the finite-difference
step. -/
noncomputable def terminalDerivativeOrder (γ : ℝ) (s : ℕ) : ℕ :=
  s + ⌊γ⌋₊ + 3

/-- The number of controlled Weyl-differencing levels preceding the final
first-derivative estimate. -/
noncomputable def monomialDifferencingDepth (γ : ℝ) (s : ℕ) : ℕ :=
  terminalDerivativeOrder γ s - 1

/-- Fractional part of a positive exponent, expressed using the natural
floor (which agrees with the integer floor in this range). -/
noncomputable def monomialFractionalExponent (γ : ℝ) : ℝ :=
  γ - (⌊γ⌋₊ : ℝ)

lemma monomialFractionalExponent_pos_lt_one
    {γ : ℝ} (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) :
    0 < monomialFractionalExponent γ ∧
      monomialFractionalExponent γ < 1 := by
  have hfloor : (⌊γ⌋₊ : ℝ) < γ := by
    rw [natCast_floor_eq_intCast_floor hγ.le]
    exact Int.floor_lt_self_iff.mpr hγint
  have hceil : γ < ((⌊γ⌋₊ + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one γ
  constructor
  · simpa [monomialFractionalExponent, sub_pos] using hfloor
  · simp only [monomialFractionalExponent]
    push_cast at hceil
    linarith

/-- Absolute coefficient of the terminal derivative on coefficient scale
`s`. -/
noncomputable def terminalDerivativeCoefficient (γ : ℝ) (s : ℕ) : ℝ :=
  |(descPochhammer ℝ (terminalDerivativeOrder γ s)).eval γ|

/-- Ratio between the terminal derivative at `5*X` and at `X`. -/
noncomputable def terminalDerivativeDilationRatio (γ : ℝ) (s : ℕ) : ℝ :=
  5 ^ (γ - (terminalDerivativeOrder γ s : ℝ))

/-- Lower and upper extrema used for the terminal derivative on the
enlarged window `[X,5X]`. -/
noncomputable def terminalDerivativeLower
    (γ a X : ℝ) (s : ℕ) : ℝ :=
  terminalDerivativeCoefficient γ s * a *
    (5 * X) ^ (γ - (terminalDerivativeOrder γ s : ℝ))

noncomputable def terminalDerivativeUpper
    (γ a X : ℝ) (s : ℕ) : ℝ :=
  terminalDerivativeCoefficient γ s * a *
    X ^ (γ - (terminalDerivativeOrder γ s : ℝ))

lemma terminalDerivativeDilationRatio_pos (γ : ℝ) (s : ℕ) :
    0 < terminalDerivativeDilationRatio γ s := by
  exact Real.rpow_pos_of_pos (by norm_num) _

lemma terminalDerivativeOrder_eq_adaptive_add_one (γ : ℝ) (s : ℕ) :
    terminalDerivativeOrder γ s = adaptiveDerivativeOrder γ s + 1 := by
  simp [terminalDerivativeOrder, adaptiveDerivativeOrder]

lemma monomialDifferencingDepth_eq (γ : ℝ) (s : ℕ) :
    monomialDifferencingDepth γ s = s + ⌊γ⌋₊ + 2 := by
  simp [monomialDifferencingDepth, terminalDerivativeOrder]

lemma two_le_monomialDifferencingDepth (γ : ℝ) (s : ℕ) :
    2 ≤ monomialDifferencingDepth γ s := by
  simp [monomialDifferencingDepth_eq]

/-- An explicit derivative tower for the monomial.  Writing the tower this
way, instead of repeatedly unfolding `deriv`, makes the hypotheses of the
mixed mean-value theorem completely transparent. -/
noncomputable def monomialDerivativeFamily
    (γ a : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  a * (descPochhammer ℝ j).eval γ * x ^ (γ - (j : ℝ))

/-- Consecutive members of the explicit derivative tower are derivatives
of one another at every nonzero point. -/
lemma hasDerivAt_monomialDerivativeFamily
    {γ a x : ℝ} (j : ℕ) (hx : x ≠ 0) :
    HasDerivAt (monomialDerivativeFamily γ a j)
      (monomialDerivativeFamily γ a (j + 1) x) x := by
  have h :=
    (Real.hasDerivAt_rpow_const (p := γ - (j : ℝ)) (Or.inl hx)).const_mul
      (a * (descPochhammer ℝ j).eval γ)
  change HasDerivAt
    (fun y : ℝ ↦ a * (descPochhammer ℝ j).eval γ * y ^ (γ - (j : ℝ)))
    (a * (descPochhammer ℝ (j + 1)).eval γ *
      x ^ (γ - ((j + 1 : ℕ) : ℝ))) x
  simpa only [descPochhammer_succ_eval, Nat.cast_add, Nat.cast_one,
    sub_sub, mul_assoc] using h

/-- Derivative tower after translating the integer interval to start at
zero. -/
noncomputable def shiftedMonomialDerivativeFamily
    (γ a : ℝ) (u : ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  monomialDerivativeFamily γ a j ((u : ℝ) + x)

lemma hasDerivAt_shiftedMonomialDerivativeFamily
    {γ a : ℝ} (u j : ℕ) {x : ℝ} (hx : (u : ℝ) + x ≠ 0) :
    HasDerivAt (shiftedMonomialDerivativeFamily γ a u j)
      (shiftedMonomialDerivativeFamily γ a u (j + 1) x) x := by
  change HasDerivAt
    (fun y : ℝ ↦ monomialDerivativeFamily γ a j ((u : ℝ) + y))
    (monomialDerivativeFamily γ a (j + 1) ((u : ℝ) + x)) x
  exact
    (hasDerivAt_monomialDerivativeFamily (γ := γ) (a := a) j hx).comp_const_add
      (u : ℝ) x

/-- A constant sign normalization of the translated derivative tower. -/
noncomputable def signedShiftedMonomialDerivativeFamily
    (ε γ a : ℝ) (u : ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  ε * shiftedMonomialDerivativeFamily γ a u j x

lemma hasDerivAt_signedShiftedMonomialDerivativeFamily
    {ε γ a : ℝ} (u j : ℕ) {x : ℝ} (hx : (u : ℝ) + x ≠ 0) :
    HasDerivAt (signedShiftedMonomialDerivativeFamily ε γ a u j)
      (signedShiftedMonomialDerivativeFamily ε γ a u (j + 1) x) x := by
  unfold signedShiftedMonomialDerivativeFamily
  exact (hasDerivAt_shiftedMonomialDerivativeFamily u j hx).const_mul ε

lemma HigherDerivative.iteratedPairDifference_neg
    (f : ℕ → ℝ) (hs : List (ℕ × ℕ × ℕ)) (x : ℕ) :
    HigherDerivative.iteratedPairDifference (fun n ↦ -f n) hs x =
      -HigherDerivative.iteratedPairDifference f hs x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
      rcases h with ⟨d, k, l⟩
      simp only [HigherDerivative.iteratedPairDifference,
        HigherDerivative.pairDifference, ih]
      ring

/-- The four-branch terminal Kusmin--Landau condition is invariant under
negating the phase. -/
lemma HigherDerivative.TerminalIncrementCondition.neg
    {g : ℕ → ℝ} {N : ℕ} {lam : ℝ}
    (h : HigherDerivative.TerminalIncrementCondition g N lam) :
    HigherDerivative.TerminalIncrementCondition (fun n ↦ -g n) N lam := by
  rcases h with ⟨hb, hm | ha⟩ | ⟨hb, hm | ha⟩
  · right
    refine ⟨?_, Or.inr ?_⟩
    · intro k hk
      have hbk := hb k hk
      constructor <;> dsimp only <;> linarith
    · intro i hi j hj hij
      dsimp only
      convert neg_le_neg (hm hi hj hij) using 1 <;> ring
  · right
    refine ⟨?_, Or.inl ?_⟩
    · intro k hk
      have hbk := hb k hk
      constructor <;> dsimp only <;> linarith
    · intro i hi j hj hij
      dsimp only
      convert neg_le_neg (ha hi hj hij) using 1 <;> ring
  · left
    refine ⟨?_, Or.inr ?_⟩
    · intro k hk
      have hbk := hb k hk
      constructor <;> dsimp only <;> linarith
    · intro i hi j hj hij
      dsimp only
      convert neg_le_neg (hm hi hj hij) using 1 <;> ring
  · left
    refine ⟨?_, Or.inl ?_⟩
    · intro k hk
      have hbk := hb k hk
      constructor <;> dsimp only <;> linarith
    · intro i hi j hj hij
      dsimp only
      convert neg_le_neg (ha hi hj hij) using 1 <;> ring

/-- Nonintegrality is exactly what prevents a descending Pochhammer
coefficient, of any order, from vanishing. -/
lemma descPochhammer_eval_ne_zero_of_nonint
    (γ : ℝ) (hγ : γ ∉ Set.range ((↑) : ℤ → ℝ)) (l : ℕ) :
    (descPochhammer ℝ l).eval γ ≠ 0 := by
  rw [descPochhammer_eval_eq_prod_range]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj hzero
  have hγj : γ = (j : ℝ) := sub_eq_zero.mp hzero
  apply hγ
  exact ⟨(j : ℤ), by simp [hγj]⟩

lemma terminalDerivativeCoefficient_pos
    {γ : ℝ} (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) (s : ℕ) :
    0 < terminalDerivativeCoefficient γ s := by
  exact abs_pos.mpr (descPochhammer_eval_ne_zero_of_nonint γ hγint _)

/-- Uniform positive lower constant for all terminal derivatives in the
finitely many coefficient scales `s ≤ S`. -/
noncomputable def uniformTerminalLowerConstant (γ : ℝ) (S : ℕ) : ℝ :=
  (Finset.range (S + 1)).inf' (by simp)
    (fun s ↦ terminalDerivativeCoefficient γ s *
      terminalDerivativeDilationRatio γ s)

/-- Uniform positive lower bound for the fixed-dilation ratio. -/
noncomputable def uniformTerminalRatioConstant (γ : ℝ) (S : ℕ) : ℝ :=
  (Finset.range (S + 1)).inf' (by simp)
    (terminalDerivativeDilationRatio γ)

/-- A convenient uniform upper bound for all terminal Pochhammer
coefficients in scales `s ≤ S`. -/
noncomputable def uniformTerminalUpperConstant (γ : ℝ) (S : ℕ) : ℝ :=
  1 + ∑ s ∈ Finset.range (S + 1), terminalDerivativeCoefficient γ s

lemma uniformTerminalLowerConstant_pos
    {γ : ℝ} (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) (S : ℕ) :
    0 < uniformTerminalLowerConstant γ S := by
  unfold uniformTerminalLowerConstant
  apply Finset.inf'_mem {x : ℝ | 0 < x}
  · intro x hx y hy
    change 0 < x at hx
    change 0 < y at hy
    exact lt_min hx hy
  · intro s hs
    exact mul_pos (terminalDerivativeCoefficient_pos hγint s)
      (terminalDerivativeDilationRatio_pos γ s)

lemma uniformTerminalRatioConstant_pos (γ : ℝ) (S : ℕ) :
    0 < uniformTerminalRatioConstant γ S := by
  unfold uniformTerminalRatioConstant
  apply Finset.inf'_mem {x : ℝ | 0 < x}
  · intro x hx y hy
    change 0 < x at hx
    change 0 < y at hy
    exact lt_min hx hy
  · intro s hs
    exact terminalDerivativeDilationRatio_pos γ s

lemma uniformTerminalUpperConstant_pos (γ : ℝ) (S : ℕ) :
    0 < uniformTerminalUpperConstant γ S := by
  unfold uniformTerminalUpperConstant
  have hsum : 0 ≤ ∑ s ∈ Finset.range (S + 1),
      terminalDerivativeCoefficient γ s := by
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

lemma uniformTerminalLowerConstant_le
    (γ : ℝ) {S s : ℕ} (hs : s ≤ S) :
    uniformTerminalLowerConstant γ S ≤
      terminalDerivativeCoefficient γ s *
        terminalDerivativeDilationRatio γ s := by
  unfold uniformTerminalLowerConstant
  apply Finset.inf'_le
  simp only [Finset.mem_range]
  omega

lemma uniformTerminalRatioConstant_le
    (γ : ℝ) {S s : ℕ} (hs : s ≤ S) :
    uniformTerminalRatioConstant γ S ≤
      terminalDerivativeDilationRatio γ s := by
  unfold uniformTerminalRatioConstant
  apply Finset.inf'_le
  simp only [Finset.mem_range]
  omega

lemma terminalDerivativeCoefficient_le_uniformUpper
    (γ : ℝ) {S s : ℕ} (hs : s ≤ S) :
    terminalDerivativeCoefficient γ s ≤
      uniformTerminalUpperConstant γ S := by
  unfold uniformTerminalUpperConstant
  have hmem : s ∈ Finset.range (S + 1) := by simp; omega
  have hle : terminalDerivativeCoefficient γ s ≤
      ∑ t ∈ Finset.range (S + 1), terminalDerivativeCoefficient γ t := by
    apply Finset.single_le_sum
    · intro i hi
      exact abs_nonneg _
    · exact hmem
  linarith

/-- For a positive noninteger exponent, the chosen adaptive order is
strictly larger than the exponent. -/
lemma lt_adaptiveDerivativeOrder
    {γ : ℝ} (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) (s : ℕ) :
    γ < (adaptiveDerivativeOrder γ s : ℝ) := by
  have hfloor : (⌊γ⌋₊ : ℝ) < γ := by
    rw [natCast_floor_eq_intCast_floor hγ.le]
    exact Int.floor_lt_self_iff.mpr hγint
  have hceil : γ < ((⌊γ⌋₊ + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one γ
  have hceil' : γ < (⌊γ⌋₊ : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using hceil
  rw [adaptiveDerivativeOrder]
  push_cast
  calc
    γ < (⌊γ⌋₊ : ℝ) + 1 := hceil'
    _ ≤ (s : ℝ) + (⌊γ⌋₊ : ℝ) + 2 := by
      have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith

/-- The exponent left after differentiating at the adaptive order lies
strictly between `-(s+2)` and `-(s+1)`. -/
lemma adaptiveDerivativeExponent_bounds
    {γ : ℝ} (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) (s : ℕ) :
    -((s : ℝ) + 2) < γ - (adaptiveDerivativeOrder γ s : ℝ) ∧
      γ - (adaptiveDerivativeOrder γ s : ℝ) < -((s : ℝ) + 1) := by
  have hfloor : (⌊γ⌋₊ : ℝ) < γ := by
    rw [natCast_floor_eq_intCast_floor hγ.le]
    exact Int.floor_lt_self_iff.mpr hγint
  have hceil : γ < ((⌊γ⌋₊ + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one γ
  have hceil' : γ < (⌊γ⌋₊ : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using hceil
  rw [adaptiveDerivativeOrder]
  push_cast
  constructor
  · linarith
  · linarith

/-- At the terminal order the remaining power lies between `-(s+3)` and
`-(s+2)`. -/
lemma terminalDerivativeExponent_bounds
    {γ : ℝ} (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) (s : ℕ) :
    -((s : ℝ) + 3) < γ - (terminalDerivativeOrder γ s : ℝ) ∧
      γ - (terminalDerivativeOrder γ s : ℝ) < -((s : ℝ) + 2) := by
  have h := adaptiveDerivativeExponent_bounds hγ hγint s
  rw [terminalDerivativeOrder_eq_adaptive_add_one]
  push_cast
  constructor <;> linarith [h.1, h.2]

lemma lt_terminalDerivativeOrder
    {γ : ℝ} (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) (s : ℕ) :
    γ < (terminalDerivativeOrder γ s : ℝ) := by
  have h := lt_adaptiveDerivativeOrder hγ hγint s
  rw [terminalDerivativeOrder_eq_adaptive_add_one]
  push_cast
  linarith

/-- Scale cancellation at the terminal order for an arbitrary positive
dilation factor. -/
lemma terminal_dilation_power_identity
    {γ X C : ℝ} {s : ℕ} (hX : 0 < X) (hC : 0 ≤ C) :
    let l := terminalDerivativeOrder γ s
    let q := γ - (l : ℝ)
    X ^ (s : ℝ) * (C * X) ^ q =
      C ^ q * X ^ (γ - (⌊γ⌋₊ : ℝ) - 3) := by
  dsimp only
  rw [Real.mul_rpow hC hX.le]
  calc
    X ^ (s : ℝ) *
        (C ^ (γ - (terminalDerivativeOrder γ s : ℝ)) *
          X ^ (γ - (terminalDerivativeOrder γ s : ℝ))) =
        C ^ (γ - (terminalDerivativeOrder γ s : ℝ)) *
          (X ^ (s : ℝ) *
            X ^ (γ - (terminalDerivativeOrder γ s : ℝ))) := by ring
    _ = C ^ (γ - (terminalDerivativeOrder γ s : ℝ)) *
          X ^ ((s : ℝ) +
            (γ - (terminalDerivativeOrder γ s : ℝ))) := by
          rw [Real.rpow_add hX]
    _ = _ := by
      rw [terminalDerivativeOrder]
      push_cast
      congr 2
      ring

/-- Scale cancellation at the terminal derivative order, upper endpoint. -/
lemma terminal_upper_power_identity
    {γ X : ℝ} {s : ℕ} (hX : 0 < X) :
    let l := terminalDerivativeOrder γ s
    let q := γ - (l : ℝ)
    X ^ ((s : ℝ) + 1) * X ^ q =
      X ^ (γ - (⌊γ⌋₊ : ℝ) - 2) := by
  dsimp only
  rw [← Real.rpow_add hX]
  rw [terminalDerivativeOrder]
  push_cast
  congr 1
  ring

/-- Every positive coefficient has a unique logarithmic scale when the
base is greater than one.  Only existence is needed by the analytic
specialization. -/
lemma exists_coefficientScale
    {X a : ℝ} (hX : 1 < X) (ha : 1 ≤ a) :
    ∃ s : ℕ, IsCoefficientScale X a s := by
  let t : ℝ := Real.log a / Real.log X
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha
  have ht : 0 ≤ t := div_nonneg hloga hlogX.le
  let s : ℕ := ⌊t⌋₊
  refine ⟨s, ?_⟩
  have hsle : (s : ℝ) ≤ t := by
    dsimp [s]
    exact Nat.floor_le ht
  have hslt : t < (s : ℝ) + 1 := by
    dsimp [s]
    simpa using Nat.lt_floor_add_one t
  have hXa : X ^ (s : ℝ) ≤ a := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hX)]
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one ha)]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hsle hlogX.le
    rw [div_mul_cancel₀ _ hlogX.ne'] at hmul
    simpa [mul_comm] using hmul
  have haX : a < X ^ ((s : ℝ) + 1) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hX)]
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one ha)]
    apply Real.exp_lt_exp.mpr
    have hmul := mul_lt_mul_of_pos_right hslt hlogX
    rw [div_mul_cancel₀ _ hlogX.ne'] at hmul
    simpa [mul_comm] using hmul
  exact ⟨hXa, haX⟩

/-- If `a ≤ X^A`, the logarithmic scale index is bounded by every
natural `S` with `A ≤ S`.  This is the finiteness input for taking a
uniform minimum over the finitely many derivative orders. -/
lemma coefficientScale_index_le
    {X a A : ℝ} {s S : ℕ}
    (hX : 1 < X) (hscale : IsCoefficientScale X a s)
    (haA : a ≤ X ^ A) (hAS : A ≤ S) :
    s ≤ S := by
  by_contra hnot
  have hSs : S + 1 ≤ s := Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hnot)
  have hpowSS : X ^ ((S : ℝ) + 1) ≤ X ^ (s : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hX.le
    exact_mod_cast hSs
  have hpowA : X ^ A < X ^ ((S : ℝ) + 1) := by
    apply Real.rpow_lt_rpow_of_exponent_lt hX
    exact lt_of_le_of_lt hAS (by exact_mod_cast Nat.lt_succ_self S)
  have ha_lt : a < X ^ (s : ℝ) :=
    haA.trans_lt (hpowA.trans_le hpowSS)
  exact (not_lt_of_ge hscale.1) ha_lt

/-- Under a polynomial coefficient envelope, one may choose the scale
index from the fixed finite set `{0,…,ceil A}`. -/
lemma exists_coefficientScale_le_natCeil
    {X a A : ℝ} (hX : 1 < X) (ha : 1 ≤ a)
    (haA : a ≤ X ^ A) :
    ∃ s : ℕ, s ≤ ⌈A⌉₊ ∧ IsCoefficientScale X a s := by
  obtain ⟨s, hscale⟩ := exists_coefficientScale hX ha
  refine ⟨s, coefficientScale_index_le hX hscale haA (Nat.le_ceil A), hscale⟩

/-- The same derivative window on an arbitrary fixed dilation `[X,C*X]`.
The monomial application below uses `C = 4` to accommodate both the
original dyadic interval and all controlled translations. -/
lemma abs_monomialDerivativeFamily_dilation_bounds
    {γ a X C x : ℝ} {l : ℕ}
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ))
    (hX : 0 < X) (hXx : X ≤ x) (hxCX : x ≤ C * X)
    (ha : 0 < a) (hq : γ - (l : ℝ) < 0) :
    let c := |(descPochhammer ℝ l).eval γ|
    let q := γ - (l : ℝ)
    c * a * (C * X) ^ q ≤ |monomialDerivativeFamily γ a l x| ∧
      |monomialDerivativeFamily γ a l x| ≤ c * a * X ^ q := by
  dsimp only
  let c := |(descPochhammer ℝ l).eval γ|
  let q := γ - (l : ℝ)
  have hx : 0 < x := hX.trans_le hXx
  have hc : 0 < c := abs_pos.mpr
    (descPochhammer_eval_ne_zero_of_nonint γ hγint l)
  rw [monomialDerivativeFamily, abs_mul, abs_mul, abs_of_pos ha]
  rw [abs_of_pos (Real.rpow_pos_of_pos hx q)]
  change c * a * (C * X) ^ q ≤ a * c * x ^ q ∧
    a * c * x ^ q ≤ c * a * X ^ q
  constructor
  · have hpow : (C * X) ^ q ≤ x ^ q :=
      Real.rpow_le_rpow_of_nonpos hx hxCX hq.le
    calc
      c * a * (C * X) ^ q ≤ c * a * x ^ q := by gcongr
      _ = a * c * x ^ q := by ring
  · have hpow : x ^ q ≤ X ^ q :=
      Real.rpow_le_rpow_of_nonpos hX hXx hq.le
    calc
      a * c * x ^ q ≤ a * c * X ^ q := by gcongr
      _ = c * a * X ^ q := by ring

/-- The exact derivative extrema satisfy the uniform hypotheses of the
rounded analytic parameter-selection theorem. -/
lemma terminalDerivative_parameter_bounds
    {γ a X : ℝ} {s S : ℕ}
    (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ))
    (hX : 0 < X) (ha : 0 < a) (hscale : IsCoefficientScale X a s)
    (hsS : s ≤ S) :
    let ρ := monomialFractionalExponent γ
    let l := terminalDerivativeOrder γ s
    let c := terminalDerivativeCoefficient γ s
    let q := γ - (l : ℝ)
    let Dlow := c * a * (5 * X) ^ q
    let Dup := c * a * X ^ q
    let cL := uniformTerminalLowerConstant γ S
    let cU := uniformTerminalUpperConstant γ S
    let cRatio := uniformTerminalRatioConstant γ S
    0 < Dup ∧
      Dup ≤ cU * X ^ (ρ - 2) ∧
      cL * X ^ (ρ - 3) ≤ Dlow ∧
      cRatio * Dup ≤ Dlow ∧ Dlow ≤ Dup := by
  dsimp only
  let ρ := monomialFractionalExponent γ
  let l := terminalDerivativeOrder γ s
  let c := terminalDerivativeCoefficient γ s
  let q := γ - (l : ℝ)
  let Dlow := c * a * (5 * X) ^ q
  let Dup := c * a * X ^ q
  let cL := uniformTerminalLowerConstant γ S
  let cU := uniformTerminalUpperConstant γ S
  let cRatio := uniformTerminalRatioConstant γ S
  have hc : 0 < c := terminalDerivativeCoefficient_pos hγint s
  have hq : q < 0 := by
    dsimp only [q, l]
    have h := (terminalDerivativeExponent_bounds hγ hγint s).2
    have hs0 : (0 : ℝ) ≤ s := by positivity
    linarith
  have hDup : 0 < Dup := by
    dsimp only [Dup]
    exact mul_pos (mul_pos hc ha) (Real.rpow_pos_of_pos hX _)
  have hpow0 (z : ℝ) : 0 ≤ X ^ z := Real.rpow_nonneg hX.le _
  have hcU : c ≤ cU := terminalDerivativeCoefficient_le_uniformUpper γ hsS
  have hupperIdentity : X ^ ((s : ℝ) + 1) * X ^ q = X ^ (ρ - 2) := by
    simpa only [l, q, ρ, monomialFractionalExponent] using
      (terminal_upper_power_identity (γ := γ) (X := X) (s := s) hX)
  have hDupUpper : Dup ≤ cU * X ^ (ρ - 2) := by
    calc
      Dup = c * a * X ^ q := rfl
      _ ≤ c * X ^ ((s : ℝ) + 1) * X ^ q := by
        gcongr
        exact hscale.2.le
      _ = c * (X ^ ((s : ℝ) + 1) * X ^ q) := by ring
      _ = c * X ^ (ρ - 2) := by rw [hupperIdentity]
      _ ≤ cU * X ^ (ρ - 2) := by gcongr
  have hratioS : cRatio ≤ terminalDerivativeDilationRatio γ s :=
    uniformTerminalRatioConstant_le γ hsS
  have hlowerS : cL ≤ c * terminalDerivativeDilationRatio γ s :=
    uniformTerminalLowerConstant_le γ hsS
  have hlowerIdentity : X ^ (s : ℝ) * (5 * X) ^ q =
      terminalDerivativeDilationRatio γ s * X ^ (ρ - 3) := by
    simpa only [l, q, ρ, monomialFractionalExponent,
      terminalDerivativeDilationRatio] using
      (terminal_dilation_power_identity (γ := γ) (X := X) (C := 5)
        (s := s) hX (by norm_num))
  have hDlowLower : cL * X ^ (ρ - 3) ≤ Dlow := by
    calc
      cL * X ^ (ρ - 3) ≤
          (c * terminalDerivativeDilationRatio γ s) * X ^ (ρ - 3) := by
        gcongr
      _ = c * (X ^ (s : ℝ) * (5 * X) ^ q) := by
        rw [hlowerIdentity]
        ring
      _ ≤ c * (a * (5 * X) ^ q) := by gcongr; exact hscale.1
      _ = Dlow := by dsimp only [Dlow]; ring
  have hratioIdentity : terminalDerivativeDilationRatio γ s * Dup = Dlow := by
    dsimp only [terminalDerivativeDilationRatio, Dup, Dlow, q, l]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hX.le]
    ring
  have hRatio : cRatio * Dup ≤ Dlow := by
    calc
      cRatio * Dup ≤ terminalDerivativeDilationRatio γ s * Dup := by gcongr
      _ = Dlow := hratioIdentity
  have h4ratio : terminalDerivativeDilationRatio γ s ≤ 1 := by
    dsimp only [terminalDerivativeDilationRatio]
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) hq.le
  have hDlowDup : Dlow ≤ Dup := by
    rw [← hratioIdentity]
    exact mul_le_of_le_one_left hDup.le h4ratio
  exact ⟨hDup, hDupUpper, hDlowLower, hRatio, hDlowDup⟩

/-- Terminal derivative bounds after translating a dyadic interval to
start at zero.  The calculus window `[0,3X]` maps into `[X,5X]`. -/
lemma abs_shifted_terminalDerivative_bounds_on_Icc
    {γ a : ℝ} {X u s : ℕ}
    (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ))
    (hX : 1 ≤ X) (hXu : X ≤ u) (hu2X : u ≤ 2 * X) (ha : 0 < a) :
    ∀ y ∈ Set.Icc (0 : ℝ) (3 * X),
      terminalDerivativeLower γ a X s ≤
          |shiftedMonomialDerivativeFamily γ a u
            (terminalDerivativeOrder γ s) y| ∧
        |shiftedMonomialDerivativeFamily γ a u
            (terminalDerivativeOrder γ s) y| ≤
          terminalDerivativeUpper γ a X s := by
  intro y hy
  have hXR : 0 < (X : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hX)
  have hleft : (X : ℝ) ≤ (u : ℝ) + y := by
    have hXuR : (X : ℝ) ≤ u := by exact_mod_cast hXu
    linarith [hy.1]
  have hright : (u : ℝ) + y ≤ 5 * X := by
    have huR : (u : ℝ) ≤ 2 * X := by exact_mod_cast hu2X
    linarith [hy.2]
  have hb := abs_monomialDerivativeFamily_dilation_bounds
    (l := terminalDerivativeOrder γ s) hγint hXR hleft hright ha
      (sub_neg.mpr (lt_terminalDerivativeOrder hγ hγint s))
  simpa only [terminalDerivativeLower, terminalDerivativeUpper,
    terminalDerivativeCoefficient, shiftedMonomialDerivativeFamily] using hb

/-- The rounded terminal inequalities imply the four-branch
Kusmin--Landau condition at every controlled Weyl leaf. -/
lemma monomialLeafTerminalIncrementCondition
    {γ a lam : ℝ} {X u P s K d : ℕ}
    (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ))
    (hX : 1 ≤ X) (hXu : X ≤ u) (hu2X : u ≤ 2 * X)
    (hP : P ≤ X) (ha : 0 < a)
    (hK : 0 < K)
    (htranslate : (monomialDifferencingDepth γ s : ℝ) * K * d ≤ X)
    (hlower : lam ≤ (d : ℝ) ^ monomialDifferencingDepth γ s *
      terminalDerivativeLower γ a X s)
    (hupper : (K : ℝ) ^ monomialDifferencingDepth γ s *
      (d : ℝ) ^ monomialDifferencingDepth γ s *
        terminalDerivativeUpper γ a X s ≤ 1 / 2)
    (hlamhalf : lam ≤ 1 / 2)
    (leaf : RestrictedWeyl.History)
    (hleaf : leaf ∈ RestrictedWeyl.offDiagonalHistoryLeaves
      (HigherDerivative.constantControlledSteps
        (monomialDifferencingDepth γ s) K d hK) []) :
    HigherDerivative.TerminalIncrementCondition
      (HigherDerivative.iteratedPairDifference
        (fun n ↦ monomialValue γ a (u + n)) leaf) P lam := by
  let r := monomialDifferencingDepth γ s
  let l := terminalDerivativeOrder γ s
  let p : ℝ := (descPochhammer ℝ l).eval γ
  let ε : ℝ := if 0 < p then 1 else -1
  let F : ℕ → ℝ → ℝ :=
    signedShiftedMonomialDerivativeFamily ε γ a u
  let f : ℝ → ℝ := fun y ↦ ε * (a * ((u : ℝ) + y) ^ γ)
  let Dlow := terminalDerivativeLower γ a X s
  let Dup := terminalDerivativeUpper γ a X s
  let Nup : ℝ :=
    |(descPochhammer ℝ (l + 1)).eval γ| * a *
      (X : ℝ) ^ (γ - ((l + 1 : ℕ) : ℝ))
  have hp0 : p ≠ 0 := by
    dsimp only [p, l]
    exact descPochhammer_eval_ne_zero_of_nonint γ hγint _
  have hεabs : |ε| = 1 := by
    dsimp only [ε]
    split <;> norm_num
  have hεp : 0 < ε * p := by
    dsimp only [ε]
    split_ifs with hp
    · simpa using hp
    · have hpneg : p < 0 := lt_of_le_of_ne (le_of_not_gt hp) hp0
      simpa using neg_pos.mpr hpneg
  have hq : γ - (l : ℝ) < 0 := by
    dsimp only [l]
    have h := (terminalDerivativeExponent_bounds hγ hγint s).2
    have hs0 : (0 : ℝ) ≤ s := by positivity
    linarith
  have hr2 : 2 ≤ r := by
    dsimp only [r]
    exact two_le_monomialDifferencingDepth γ s
  have hrl : r + 1 = l := by
    dsimp only [r, l]
    rw [monomialDifferencingDepth_eq, terminalDerivativeOrder]
  have hleafLength := HigherDerivative.leaf_length_eq_of_constantControlledSteps
    r K d hK leaf hleaf
  have hstepsLength :
      (MixedDifference.historySteps (MixedDifference.realHistory leaf)).length = r := by
    rw [MixedDifference.length_historySteps, MixedDifference.length_realHistory,
      hleafLength]
  have hbudget :=
    HigherDerivative.historyBase_add_steps_sum_le_of_constantControlledSteps
      r K d hK leaf hleaf
  have hbudget' :
      (P : ℝ) + MixedDifference.historyBase (MixedDifference.realHistory leaf) + 1 +
          (MixedDifference.historySteps (MixedDifference.realHistory leaf)).sum ≤
        3 * X := by
    have hPR : (P : ℝ) ≤ X := by exact_mod_cast hP
    have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have htranslate' : (r : ℝ) * K * d ≤ X := by simpa only [r] using htranslate
    nlinarith [htranslate']
  have hbase0 : (0 : ℝ) ≤
      MixedDifference.historyBase (MixedDifference.realHistory leaf) := by
    rw [MixedDifference.historyBase_realHistory]
    unfold MixedDifference.natHistoryBase
    apply List.sum_nonneg
    intro z hz
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hz
    unfold MixedDifference.natPairBase
    positivity
  have hFzero : F 0 = f := by
    funext y
    simp [F, f, signedShiftedMonomialDerivativeFamily,
      shiftedMonomialDerivativeFamily, monomialDerivativeFamily]
  have hsmooth : ∀ j <
      (MixedDifference.historySteps (MixedDifference.realHistory leaf)).length + 2,
      ∀ y ∈ Set.Icc (0 : ℝ) (3 * X),
        HasDerivAt (F j) (F (j + 1) y) y := by
    intro j hj y hy
    apply hasDerivAt_signedShiftedMonomialDerivativeFamily
    have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hX.trans hXu
    linarith [hy.1]
  have habsTerminal := abs_shifted_terminalDerivative_bounds_on_Icc
    (γ := γ) (a := a) (X := X) (u := u) (s := s)
    hγ hγint hX hXu hu2X ha
  have hterminal : ∀ y ∈ Set.Icc (0 : ℝ) (3 * X),
      Dlow ≤ F
        ((MixedDifference.historySteps (MixedDifference.realHistory leaf)).length + 1) y ∧
      F ((MixedDifference.historySteps (MixedDifference.realHistory leaf)).length + 1) y ≤
        Dup := by
    intro y hy
    have habs := habsTerminal y hy
    have hindex :
        (MixedDifference.historySteps (MixedDifference.realHistory leaf)).length + 1 = l := by
      rw [hstepsLength, hrl]
    have hpos : 0 < F l y := by
      dsimp only [F, signedShiftedMonomialDerivativeFamily,
        shiftedMonomialDerivativeFamily, monomialDerivativeFamily]
      have hxy : 0 < (u : ℝ) + y := by
        have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hX.trans hXu
        linarith [hy.1]
      rw [show ε * (a * p * ((u : ℝ) + y) ^ (γ - (l : ℝ))) =
          (ε * p) * a * ((u : ℝ) + y) ^ (γ - (l : ℝ)) by ring]
      exact mul_pos (mul_pos hεp ha) (Real.rpow_pos_of_pos hxy _)
    have habsF : |F l y| =
        |shiftedMonomialDerivativeFamily γ a u l y| := by
      dsimp only [F, signedShiftedMonomialDerivativeFamily]
      rw [abs_mul, hεabs, one_mul]
    rw [hindex]
    rw [← habsF] at habs
    simpa only [abs_of_pos hpos, Dlow, Dup] using habs
  have hnext : ∀ y ∈ Set.Icc (0 : ℝ) (3 * X),
      -Nup ≤ F
        ((MixedDifference.historySteps (MixedDifference.realHistory leaf)).length + 2) y ∧
      F ((MixedDifference.historySteps (MixedDifference.realHistory leaf)).length + 2) y ≤ 0 := by
    intro y hy
    have hindex :
        (MixedDifference.historySteps (MixedDifference.realHistory leaf)).length + 2 =
          l + 1 := by
      rw [hstepsLength]
      omega
    have hxy : 0 < (u : ℝ) + y := by
      have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hX.trans hXu
      linarith [hy.1]
    have hpnext : ε * (descPochhammer ℝ (l + 1)).eval γ < 0 := by
      rw [descPochhammer_succ_eval]
      have ht := mul_neg_of_pos_of_neg hεp hq
      simpa only [mul_assoc] using ht
    have hneg : F (l + 1) y < 0 := by
      dsimp only [F, signedShiftedMonomialDerivativeFamily,
        shiftedMonomialDerivativeFamily, monomialDerivativeFamily]
      rw [show ε * (a * (descPochhammer ℝ (l + 1)).eval γ *
          ((u : ℝ) + y) ^ (γ - ((l + 1 : ℕ) : ℝ))) =
          (ε * (descPochhammer ℝ (l + 1)).eval γ) * a *
            ((u : ℝ) + y) ^ (γ - ((l + 1 : ℕ) : ℝ)) by ring]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpnext ha)
        (Real.rpow_pos_of_pos hxy _)
    have hXR : 0 < (X : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hX)
    have hleft : (X : ℝ) ≤ (u : ℝ) + y := by
      have hXuR : (X : ℝ) ≤ u := by exact_mod_cast hXu
      linarith [hy.1]
    have hright : (u : ℝ) + y ≤ 5 * X := by
      have huR : (u : ℝ) ≤ 2 * X := by exact_mod_cast hu2X
      linarith [hy.2]
    have habs := abs_monomialDerivativeFamily_dilation_bounds
      (l := l + 1) hγint hXR hleft hright ha (by
        push_cast
        linarith)
    have habsF : |F (l + 1) y| =
        |monomialDerivativeFamily γ a (l + 1) ((u : ℝ) + y)| := by
      dsimp only [F, signedShiftedMonomialDerivativeFamily,
        shiftedMonomialDerivativeFamily]
      rw [abs_mul, hεabs, one_mul]
    have hupp : |F (l + 1) y| ≤ Nup := by
      rw [habsF]
      exact habs.2
    rw [hindex]
    constructor
    · linarith [neg_abs_le (F (l + 1) y)]
    · exact hneg.le
  have hprodLower :=
    HigherDerivative.pow_le_historySteps_prod_of_constantControlledSteps
      r K d hK leaf hleaf
  have hprodUpper :=
    HigherDerivative.historySteps_prod_le_pow_of_constantControlledSteps
      r K d hK leaf hleaf
  have hDlow0 : 0 ≤ Dlow := by
    dsimp only [Dlow, terminalDerivativeLower,
      terminalDerivativeCoefficient]
    positivity
  have hDup0 : 0 ≤ Dup := by
    dsimp only [Dup, terminalDerivativeUpper,
      terminalDerivativeCoefficient]
    positivity
  have hlowerLeaf : lam ≤ Dlow *
      (MixedDifference.historySteps (MixedDifference.realHistory leaf)).prod := by
    calc
      lam ≤ (d : ℝ) ^ r * Dlow := by simpa only [r] using hlower
      _ = Dlow * (d : ℝ) ^ r := by ring
      _ ≤ Dlow *
          (MixedDifference.historySteps (MixedDifference.realHistory leaf)).prod := by
        gcongr
  have hupperLeaf : Dup *
      (MixedDifference.historySteps (MixedDifference.realHistory leaf)).prod ≤
        1 - lam := by
    calc
      Dup * (MixedDifference.historySteps (MixedDifference.realHistory leaf)).prod ≤
          Dup * (((K : ℝ) * d) ^ r) := by gcongr
      _ = (K : ℝ) ^ r * (d : ℝ) ^ r * Dup := by rw [mul_pow]; ring
      _ ≤ 1 / 2 := by simpa only [r] using hupper
      _ ≤ 1 - lam := by linarith
  have hcond : HigherDerivative.TerminalIncrementCondition
      (HigherDerivative.iteratedPairDifference (fun n ↦ f n) leaf) P lam := by
    apply HigherDerivative.terminalIncrementCondition_of_derivBounds_and_next_nonpos_on_Icc
      F f leaf P 0 (3 * X) Dlow Dup (-Nup) 0 lam hFzero hbase0 hbudget'
      hsmooth hterminal hnext (by norm_num) hlowerLeaf hupperLeaf
  let g : ℕ → ℝ := fun n ↦ a * ((u : ℝ) + n) ^ γ
  have hg : g = fun n ↦ monomialValue γ a (u + n) := by
    funext n
    simp [g, monomialValue, Nat.cast_add]
  by_cases hp : 0 < p
  · have hε : ε = 1 := by simp [ε, hp]
    have hcond' : HigherDerivative.TerminalIncrementCondition
        (HigherDerivative.iteratedPairDifference g leaf) P lam := by
      simpa only [f, hε, one_mul, g] using hcond
    simpa only [hg] using hcond'
  · have hε : ε = -1 := by simp [ε, hp]
    have hcond' : HigherDerivative.TerminalIncrementCondition
        (HigherDerivative.iteratedPairDifference (fun n ↦ -g n) leaf) P lam := by
      simpa only [f, hε, neg_one_mul, g] using hcond
    have hnegcond := hcond'.neg
    have hcancel (n : ℕ) :
        -HigherDerivative.iteratedPairDifference (fun n ↦ -g n) leaf n =
          HigherDerivative.iteratedPairDifference g leaf n := by
      rw [HigherDerivative.iteratedPairDifference_neg]
      simp
    have horig : HigherDerivative.TerminalIncrementCondition
        (HigherDerivative.iteratedPairDifference g leaf) P lam := by
      simpa only [hcancel] using hnegcond
    simpa only [hg] using horig

/-- Uniform saving exponent after at most `R` controlled differencing
levels. -/
noncomputable def monomialExponentialSavingExponent (ρ : ℝ) (R : ℕ) : ℝ :=
  AnalyticParameters.shiftCountExponent ρ R / (2 : ℝ) ^ R

/-- Uniform envelope constant over all differencing depths `r ≤ R`. -/
noncomputable def monomialEnvelopeBoundConstant (cL : ℝ) (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (R + 1),
    AnalyticParameters.envelopeConstant
      (2 + 8 * (2 * Real.sqrt (cL⁻¹)) ^ 2) 1 r

lemma monomialEnvelopeBoundConstant_nonneg (cL : ℝ) (R : ℕ) :
    0 ≤ monomialEnvelopeBoundConstant cL R := by
  unfold monomialEnvelopeBoundConstant
  apply Finset.sum_nonneg
  intro r hr
  apply AnalyticParameters.envelopeConstant_nonneg
  · positivity
  · positivity

lemma envelopeConstant_le_monomialEnvelopeBoundConstant
    {cL : ℝ} {R r : ℕ} (hrR : r ≤ R) :
    AnalyticParameters.envelopeConstant
        (2 + 8 * (2 * Real.sqrt (cL⁻¹)) ^ 2) 1 r ≤
      monomialEnvelopeBoundConstant cL R := by
  unfold monomialEnvelopeBoundConstant
  apply Finset.single_le_sum
  · intro j hj
    apply AnalyticParameters.envelopeConstant_nonneg
    · positivity
    · positivity
  · simp only [Finset.mem_range]
    omega

/-- Large-scale exponential-sum estimate after all analytic parameters
have been selected. -/
theorem norm_monomial_phase_sum_range_le_large
    {γ a : ℝ} {X u P s S R : ℕ}
    (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ))
    (hXu : X ≤ u) (hu2X : u ≤ 2 * X) (hP : P ≤ X)
    (ha : 1 ≤ a) (hscale : IsCoefficientScale X a s) (hsS : s ≤ S)
    (hrR : monomialDifferencingDepth γ s ≤ R)
    (hlarge : AnalyticParameters.IsLargeMonomialScale
      (monomialFractionalExponent γ)
      (uniformTerminalRatioConstant γ S)
      (uniformTerminalUpperConstant γ S) R X)
    (htranslationScale :
      2 * Real.sqrt ((uniformTerminalLowerConstant γ S)⁻¹) * R ≤
        (X : ℝ) ^ AnalyticParameters.roundingLossExponent
          (monomialFractionalExponent γ)) :
    ‖∑ n ∈ Finset.range P,
        HigherDerivative.phase (monomialValue γ a (u + n))‖ ≤
      monomialEnvelopeBoundConstant (uniformTerminalLowerConstant γ S) R *
        (X : ℝ) ^ (1 - monomialExponentialSavingExponent
          (monomialFractionalExponent γ) R) := by
  let ρ := monomialFractionalExponent γ
  let r := monomialDifferencingDepth γ s
  let cL := uniformTerminalLowerConstant γ S
  let cU := uniformTerminalUpperConstant γ S
  let cRatio := uniformTerminalRatioConstant γ S
  let Dlow := terminalDerivativeLower γ a X s
  let Dup := terminalDerivativeUpper γ a X s
  let K := AnalyticParameters.monomialShiftCount ρ R X
  let d := AnalyticParameters.monomialStepSize ρ Dup X r
  let τ := AnalyticParameters.terminalScaleExponent ρ
  let σ := AnalyticParameters.roundingLossExponent ρ
  let κ := AnalyticParameters.shiftCountExponent ρ R
  let theta : ℝ := 3 * ρ / 8
  let lam : ℝ := (X : ℝ) ^ (-(τ + σ))
  have hρ := monomialFractionalExponent_pos_lt_one hγ hγint
  have hcL : 0 < cL := uniformTerminalLowerConstant_pos hγint S
  have hcU : 0 < cU := uniformTerminalUpperConstant_pos γ S
  have hcRatio : 0 < cRatio := uniformTerminalRatioConstant_pos γ S
  have hr2 : 2 ≤ r := by
    dsimp only [r]
    exact two_le_monomialDifferencingDepth γ s
  have hR2 : 2 ≤ R := hr2.trans hrR
  have hR0 : 0 < R := by omega
  have hX1 : 1 ≤ X := hlarge.1
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXR0 : 0 < (X : ℝ) := zero_lt_one.trans_le hXR
  have hderiv := terminalDerivative_parameter_bounds hγ hγint hXR0
    (lt_of_lt_of_le zero_lt_one ha) hscale hsS
  change 0 < Dup ∧
      Dup ≤ cU * (X : ℝ) ^ (ρ - 2) ∧
      cL * (X : ℝ) ^ (ρ - 3) ≤ Dlow ∧
      cRatio * Dup ≤ Dlow ∧ Dlow ≤ Dup at hderiv
  have hparam := AnalyticParameters.monomialParameters_leaf_bounds
    hρ.1 hρ.2 hcRatio hcL hr2 hrR hlarge hderiv.1 hderiv.2.1
      hderiv.2.2.1 hderiv.2.2.2.1 hderiv.2.2.2.2
  change 0 < K ∧ 0 < d ∧
      (K : ℝ) ^ r * (d : ℝ) ^ r * Dup ≤ 1 / 2 ∧
      lam ≤ (d : ℝ) ^ r * Dlow ∧ lam ≤ 1 / 2 ∧
      (K : ℝ) * d ≤ 2 * Real.sqrt (cL⁻¹) * (X : ℝ) ^ (1 - σ) at hparam
  have htranslate : (r : ℝ) * K * d ≤ X :=
    AnalyticParameters.monomialTranslation_le hX1 hrR htranslationScale hparam.2.2.2.2.2
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hXR0 _
  have hphase := HigherDerivative.norm_phaseSum_add_le_controlled_of_terminalIncrements
    (monomialValue γ a) u P
      (HigherDerivative.constantControlledSteps r K d hparam.1)
      lam hlam0 hparam.2.2.2.2.1 (by
        intro leaf hleaf
        exact monomialLeafTerminalIncrementCondition hγ hγint hX1 hXu hu2X hP
          (lt_of_lt_of_le zero_lt_one ha) hparam.1 htranslate hparam.2.2.2.1
          hparam.2.2.1 hparam.2.2.2.2.1 leaf hleaf)
  have hκ0 : 0 < κ := by
    dsimp only [κ, AnalyticParameters.shiftCountExponent]
    exact div_pos (by simpa only [ρ] using hρ.1) (by positivity)
  have hκtheta : κ ≤ theta := by
    dsimp only [κ, theta, AnalyticParameters.shiftCountExponent]
    have hRreal : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    have hρ0 : 0 < ρ := by simpa only [ρ] using hρ.1
    rw [show 3 * ρ / 8 = ρ / (8 / 3) by ring]
    apply (div_le_div_iff_of_pos_left hρ0
      (by positivity : (0 : ℝ) < 32 * R) (by norm_num : (0 : ℝ) < 8 / 3)).2
    nlinarith
  have hκsigma : κ ≤ 2 * σ := by
    dsimp only [κ, σ, AnalyticParameters.shiftCountExponent,
      AnalyticParameters.roundingLossExponent]
    have hRreal : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    have hρ0 : 0 < ρ := by simpa only [ρ] using hρ.1
    rw [show 2 * (ρ / 8) = ρ / 4 by ring]
    apply (div_le_div_iff_of_pos_left hρ0
      (by positivity : (0 : ℝ) < 32 * R) (by norm_num : (0 : ℝ) < 4)).2
    nlinarith
  have hKlower : (X : ℝ) ^ κ ≤ (K : ℝ) := by
    dsimp only [K, AnalyticParameters.monomialShiftCount]
    exact Nat.le_ceil _
  have hterminalEq : 1 / lam = (X : ℝ) ^ (1 - theta) := by
    dsimp only [lam, τ, σ, theta,
      AnalyticParameters.terminalScaleExponent,
      AnalyticParameters.roundingLossExponent]
    rw [one_div, ← Real.rpow_neg hXR0.le]
    congr 1
    ring
  have henvelope := AnalyticParameters.finiteHistoryEnvelope_replicate_le_rpow
    X P K d r κ σ theta (2 * Real.sqrt (cL⁻¹)) 1 (1 / lam)
      hX1 hP hparam.1 hκ0 (by positivity) (by norm_num) hκtheta hκsigma
      hKlower hparam.2.2.2.2.2 (by positivity) (by rw [hterminalEq]; simp)
  have hconst := envelopeConstant_le_monomialEnvelopeBoundConstant
    (cL := cL) hrR
  have hexp : 1 - κ / (2 : ℝ) ^ r ≤
      1 - monomialExponentialSavingExponent ρ R := by
    have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ R :=
      pow_le_pow_right₀ (by norm_num) hrR
    have hposr : 0 < (2 : ℝ) ^ r := by positivity
    have hposR : 0 < (2 : ℝ) ^ R := by positivity
    have hdiv : κ / (2 : ℝ) ^ R ≤ κ / (2 : ℝ) ^ r := by
      exact div_le_div_of_nonneg_left hκ0.le hposr hpow
    dsimp only [monomialExponentialSavingExponent]
    linarith
  have hpowExp : (X : ℝ) ^ (1 - κ / (2 : ℝ) ^ r) ≤
      (X : ℝ) ^ (1 - monomialExponentialSavingExponent ρ R) :=
    Real.rpow_le_rpow_of_exponent_le hXR hexp
  calc
    ‖∑ n ∈ Finset.range P,
        HigherDerivative.phase (monomialValue γ a (u + n))‖ ≤
      RestrictedWeyl.finiteHistoryEnvelope P (1 / lam)
        (HigherDerivative.constantControlledSteps r K d hparam.1) := hphase
    _ ≤ AnalyticParameters.envelopeConstant
        (2 + 8 * (2 * Real.sqrt (cL⁻¹)) ^ 2) 1 r *
          (X : ℝ) ^ (1 - κ / (2 : ℝ) ^ r) := by
      simpa only [HigherDerivative.constantControlledSteps,
        HigherDerivative.controlledStep] using henvelope
    _ ≤ monomialEnvelopeBoundConstant cL R *
        (X : ℝ) ^ (1 - monomialExponentialSavingExponent ρ R) := by
      exact mul_le_mul hconst hpowExp (Real.rpow_nonneg hXR0.le _)
        (monomialEnvelopeBoundConstant_nonneg cL R)

/-- Uniform power saving for a translated finite monomial exponential
sum. -/
def MonomialRangeExponentialPowerSaving (γ A eta C : ℝ) : Prop :=
  ∀ (X u P : ℕ) (a : ℝ),
    2 ≤ X → X ≤ u → u ≤ 2 * X → P ≤ X →
    1 ≤ a → a ≤ (X : ℝ) ^ A →
    ‖∑ n ∈ Finset.range P,
        HigherDerivative.phase (monomialValue γ a (u + n))‖ ≤
      C * (X : ℝ) ^ (1 - eta)

/-- Unconditional uniform exponential-sum power saving for nonintegral
positive powers and polynomially growing positive coefficients. -/
theorem exists_monomialRangeExponentialPowerSaving
    {γ A : ℝ} (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) : 0 ≤ A →
    ∃ eta C : ℝ, 0 < eta ∧ eta < 1 ∧ 0 ≤ C ∧
      MonomialRangeExponentialPowerSaving γ A eta C := by
  intro hA
  let S : ℕ := ⌈A⌉₊
  let R : ℕ := S + ⌊γ⌋₊ + 2
  let ρ := monomialFractionalExponent γ
  let cL := uniformTerminalLowerConstant γ S
  let cU := uniformTerminalUpperConstant γ S
  let cRatio := uniformTerminalRatioConstant γ S
  let eta := monomialExponentialSavingExponent ρ R
  let Cexp := monomialEnvelopeBoundConstant cL R
  have hρ := monomialFractionalExponent_pos_lt_one hγ hγint
  have hcL : 0 < cL := uniformTerminalLowerConstant_pos hγint S
  have hcU : 0 < cU := uniformTerminalUpperConstant_pos γ S
  have hcRatio : 0 < cRatio := uniformTerminalRatioConstant_pos γ S
  have hR2 : 2 ≤ R := by dsimp only [R]; omega
  have hR0 : 0 < R := by omega
  obtain ⟨Xlarge, hXlarge⟩ :=
    AnalyticParameters.exists_largeMonomialScale_threshold hρ.1 hρ.2
      hcRatio hR0
  obtain ⟨Xtrans, hXtrans⟩ :=
    AnalyticParameters.exists_monomialTranslation_threshold hρ.1
      (R := R)
  let X0 : ℕ := max 2 (max Xlarge Xtrans)
  have heta0 : 0 < eta := by
    dsimp only [eta, monomialExponentialSavingExponent,
      AnalyticParameters.shiftCountExponent]
    exact div_pos
      (div_pos (by simpa only [ρ] using hρ.1)
        (mul_pos (by norm_num) (by exact_mod_cast hR0))) (by positivity)
  have heta1 : eta < 1 := by
    have hRreal : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
    dsimp only [eta, monomialExponentialSavingExponent,
      AnalyticParameters.shiftCountExponent]
    have hρ1 : ρ < 1 := by simpa only [ρ] using hρ.2
    have hden : 1 ≤ 32 * (R : ℝ) * (2 : ℝ) ^ R := by nlinarith
    rw [div_div]
    apply (div_lt_one (by positivity : (0 : ℝ) < 32 * (R : ℝ) * (2 : ℝ) ^ R)).2
    calc
      ρ < 1 := hρ1
      _ ≤ 32 * (R : ℝ) * (2 : ℝ) ^ R := hden
  have hCexp : 0 ≤ Cexp := monomialEnvelopeBoundConstant_nonneg cL R
  refine ⟨eta, Cexp + X0, heta0, heta1, by positivity, ?_⟩
  intro X u P a hX2 hXu hu2X hP ha haA
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  by_cases hXX0 : X0 ≤ X
  · have hXlargeX : Xlarge ≤ X :=
      (le_max_left Xlarge Xtrans).trans
        ((le_max_right 2 (max Xlarge Xtrans)).trans hXX0)
    have hXtransX : Xtrans ≤ X :=
      (le_max_right Xlarge Xtrans).trans
        ((le_max_right 2 (max Xlarge Xtrans)).trans hXX0)
    have hlarge : AnalyticParameters.IsLargeMonomialScale ρ cRatio cU R X :=
      hXlarge X hXlargeX
    have htrans : 2 * Real.sqrt (cL⁻¹) * R ≤
        (X : ℝ) ^ AnalyticParameters.roundingLossExponent ρ :=
      hXtrans X hXtransX
    obtain ⟨s, hsS, hscale⟩ :=
      exists_coefficientScale_le_natCeil (show (1 : ℝ) < X by exact_mod_cast hX2)
        ha haA
    have hsS' : s ≤ S := by simpa only [S] using hsS
    have hrR : monomialDifferencingDepth γ s ≤ R := by
      rw [monomialDifferencingDepth_eq]
      dsimp only [R, S]
      omega
    have hmain := norm_monomial_phase_sum_range_le_large
      hγ hγint hXu hu2X hP ha hscale hsS' hrR hlarge htrans
    calc
      ‖∑ n ∈ Finset.range P,
          HigherDerivative.phase (monomialValue γ a (u + n))‖ ≤
        Cexp * (X : ℝ) ^ (1 - eta) := by simpa only [Cexp, cL, eta, ρ] using hmain
      _ ≤ (Cexp + X0) * (X : ℝ) ^ (1 - eta) := by
        gcongr
        exact le_add_of_nonneg_right (Nat.cast_nonneg X0)
  · have hXlt : X < X0 := lt_of_not_ge hXX0
    have hnorm : ‖∑ n ∈ Finset.range P,
        HigherDerivative.phase (monomialValue γ a (u + n))‖ ≤ P := by
      calc
        _ ≤ ∑ n ∈ Finset.range P,
            ‖HigherDerivative.phase (monomialValue γ a (u + n))‖ :=
          norm_sum_le _ _
        _ = P := by simp
    have hPX0 : (P : ℝ) ≤ X0 := by exact_mod_cast hP.trans (Nat.le_of_lt hXlt)
    have hpow1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - eta) :=
      Real.one_le_rpow hXR (by linarith)
    calc
      ‖∑ n ∈ Finset.range P,
          HigherDerivative.phase (monomialValue γ a (u + n))‖ ≤ P := hnorm
      _ ≤ (X0 : ℝ) := hPX0
      _ ≤ (Cexp + X0) * (X : ℝ) ^ (1 - eta) := by
        have hCX : (X0 : ℝ) ≤ Cexp + X0 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ Cexp + X0)]

/-- The integer Fourier mode in the Erdős--Turán sum is exactly the real
Fourier phase used by the higher-derivative estimate. -/
lemma norm_exponentialSum_monomial_Ico_eq_phase_sum_range
    (γ a : ℝ) (u v : ℕ) (h : ℤ) :
    ‖ErdosTuran.exponentialSum (Finset.Ico u v) (monomialValue γ a) h‖ =
      ‖∑ n ∈ Finset.range (v - u),
        HigherDerivative.phase ((h : ℝ) * a * ((u + n : ℕ) : ℝ) ^ γ)‖ := by
  unfold ErdosTuran.exponentialSum
  rw [Finset.sum_Ico_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  unfold monomialValue HigherDerivative.phase
  rw [fourier_coe_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- Reversing the sign of a real Fourier phase complex-conjugates the sum
and hence does not change its norm. -/
lemma norm_sum_phase_neg (s : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ n ∈ s, HigherDerivative.phase (-f n)‖ =
      ‖∑ n ∈ s, HigherDerivative.phase (f n)‖ := by
  have hneg (x : ℝ) :
      HigherDerivative.phase (-x) =
        starRingEnd ℂ (HigherDerivative.phase x) := by
    change ((Real.fourierChar (-x) : Circle) : ℂ) =
      starRingEnd ℂ ((Real.fourierChar x : Circle) : ℂ)
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  simp_rw [hneg]
  rw [← map_sum]
  exact norm_star _

/-- The norm of a monomial phase sum at an integer frequency depends only
on the absolute value of the frequency. -/
lemma norm_sum_phase_int_mul_eq_natAbs
    (s : Finset ℕ) (h : ℤ) (a γ : ℝ) (m : ℕ → ℕ) :
    ‖∑ n ∈ s, HigherDerivative.phase
        ((h : ℝ) * a * ((m n : ℕ) : ℝ) ^ γ)‖ =
      ‖∑ n ∈ s, HigherDerivative.phase
        ((h.natAbs : ℝ) * a * ((m n : ℕ) : ℝ) ^ γ)‖ := by
  have hnabs : (h.natAbs : ℝ) = |(h : ℝ)| := by
    simp
  by_cases hh : 0 ≤ h
  · have hhR : (0 : ℝ) ≤ h := by exact_mod_cast hh
    have heq : (h.natAbs : ℝ) = (h : ℝ) := by
      rw [hnabs, abs_of_nonneg hhR]
    rw [heq]
  · have hhR : (h : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hh)
    have heq : (h : ℝ) = -(h.natAbs : ℝ) := by
      rw [hnabs, abs_of_neg hhR]
      ring
    rw [heq]
    calc
      ‖∑ n ∈ s, HigherDerivative.phase
          (-(h.natAbs : ℝ) * a * ((m n : ℕ) : ℝ) ^ γ)‖ =
          ‖∑ n ∈ s, HigherDerivative.phase
            (-((h.natAbs : ℝ) * a * ((m n : ℕ) : ℝ) ^ γ))‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        congr 2
        ring
      _ =
          ‖∑ n ∈ s, HigherDerivative.phase
            ((h.natAbs : ℝ) * a * ((m n : ℕ) : ℝ) ^ γ)‖ :=
        norm_sum_phase_neg s
          (fun n => (h.natAbs : ℝ) * a * ((m n : ℕ) : ℝ) ^ γ)

/-- A uniform bound for all nonzero Fourier modes in the truncated window
gives a convenient coarse form of Erdős--Turán. -/
lemma abs_monomialIntervalError_le_of_uniform_exponentialSum
    (γ a b B δ : ℝ) (u v H : ℕ)
    (hH : 1 ≤ H) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hExp : ∀ h ∈ ErdosTuran.nonzeroFrequencyWindow H,
      ‖ErdosTuran.exponentialSum (Finset.Ico u v) (monomialValue γ a) h‖ ≤ B) :
    |monomialIntervalError γ a b u v| ≤
      (δ + 4 / (δ * H)) * (Finset.Ico u v).card + 16 * H * B := by
  classical
  have hone : (1 : ℤ) ∈ ErdosTuran.nonzeroFrequencyWindow H := by
    simp [ErdosTuran.nonzeroFrequencyWindow, ErdosTuran.frequencyWindow, hH]
  have hB : 0 ≤ B :=
    (norm_nonneg (ErdosTuran.exponentialSum
      (Finset.Ico u v) (monomialValue γ a) 1)).trans (hExp 1 hone)
  have hET := ErdosTuran.erdosTuran_fract_count
    (Finset.Ico u v) (monomialValue γ a) H δ b hH hδ hδ1 hb0 hb1
  rw [show
    |(((Finset.Ico u v).filter fun n =>
        Int.fract (monomialValue γ a n) < b).card : ℝ) -
          b * (Finset.Ico u v).card| =
      |monomialIntervalError γ a b u v| by
        simp [monomialIntervalError, monomialIntervalCount, Nat.card_Ico]] at hET
  refine hET.trans ?_
  have hterm : ∀ h ∈ ErdosTuran.nonzeroFrequencyWindow H,
      8 / |(h : ℝ)| *
          ‖ErdosTuran.exponentialSum (Finset.Ico u v) (monomialValue γ a) h‖ ≤
        8 * B := by
    intro h hh
    have hh0 : h ≠ 0 := Finset.ne_of_mem_erase hh
    have habs : (1 : ℝ) ≤ |(h : ℝ)| := by
      exact_mod_cast Int.one_le_abs hh0
    have habs0 : 0 < |(h : ℝ)| := lt_of_lt_of_le zero_lt_one habs
    have hcoeff : 8 / |(h : ℝ)| ≤ (8 : ℝ) := by
      rw [div_le_iff₀ habs0]
      nlinarith
    calc
      8 / |(h : ℝ)| *
            ‖ErdosTuran.exponentialSum (Finset.Ico u v) (monomialValue γ a) h‖
          ≤ 8 * ‖ErdosTuran.exponentialSum
              (Finset.Ico u v) (monomialValue γ a) h‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ ≤ 8 * B := by gcongr; exact hExp h hh
  have hsum :
      (∑ h ∈ ErdosTuran.nonzeroFrequencyWindow H,
        8 / |(h : ℝ)| *
          ‖ErdosTuran.exponentialSum (Finset.Ico u v) (monomialValue γ a) h‖) ≤
        (ErdosTuran.nonzeroFrequencyWindow H).card * (8 * B) := by
    calc
      _ ≤ ∑ _h ∈ ErdosTuran.nonzeroFrequencyWindow H, 8 * B := by
        exact Finset.sum_le_sum fun h hh => hterm h hh
      _ = (ErdosTuran.nonzeroFrequencyWindow H).card * (8 * B) := by simp
  have hcardNat :
      (ErdosTuran.nonzeroFrequencyWindow H).card ≤ 2 * H := by
    simp [ErdosTuran.nonzeroFrequencyWindow, ErdosTuran.frequencyWindow,
      Int.card_Icc]
    omega
  have hcard :
      ((ErdosTuran.nonzeroFrequencyWindow H).card : ℝ) ≤ 2 * H := by
    exact_mod_cast hcardNat
  have htail :
      ((ErdosTuran.nonzeroFrequencyWindow H).card : ℝ) * (8 * B) ≤
        16 * H * B := by
    calc
      ((ErdosTuran.nonzeroFrequencyWindow H).card : ℝ) * (8 * B) ≤
          (2 * H) * (8 * B) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) hB)
      _ = 16 * H * B := by ring
  exact add_le_add (le_refl _) (hsum.trans htail)

/-- Uniform dyadic interval discrepancy with a power saving.  The
coefficient may grow like `X^A`; the constants and saving depend only on
`γ` and `A`. -/
def MonomialIntervalPowerSaving (γ A η C : ℝ) : Prop :=
  ∀ (X u v : ℕ) (a b : ℝ),
    2 ≤ X → X ≤ u → u ≤ v → v ≤ 2 * X →
    1 ≤ a → a ≤ (X : ℝ) ^ A →
    0 ≤ b → b ≤ 1 →
    |monomialIntervalError γ a b u v| ≤
      C * (X : ℝ) ^ (1 - η)

/-- Erdős--Turán, with a power-sized frequency cutoff, upgrades the
uniform monomial exponential-sum estimate to a uniform discrepancy
estimate on every dyadic subinterval. -/
theorem exists_monomialIntervalPowerSaving
    {γ A : ℝ} (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) (hA : 0 ≤ A) :
    ∃ eta C : ℝ, 0 < eta ∧ eta < 1 ∧ 0 ≤ C ∧
      MonomialIntervalPowerSaving γ A eta C := by
  obtain ⟨etaExp, Cexp, hetaExp0, hetaExp1, hCexp,
      hExp⟩ := exists_monomialRangeExponentialPowerSaving
        hγ hγint (show 0 ≤ A + 1 by linarith)
  let eta : ℝ := etaExp / 8
  have heta0 : 0 < eta := by dsimp only [eta]; positivity
  have heta1 : eta < 1 := by dsimp only [eta]; linarith
  have htwoeta : 2 * eta < 1 := by dsimp only [eta]; linarith
  have hpowGap : 1 - etaExp + 2 * eta ≤ 1 - eta := by
    dsimp only [eta]
    linarith
  have ht : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ eta)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop heta0).comp tendsto_natCast_atTop_atTop
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1
    (ht.eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  let C : ℝ := 9 + 16 * Cexp + X0
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨eta, C, heta0, heta1, hC, ?_⟩
  intro X u v a b hX2 hXu huv hv2X ha haA hb0 hb1
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXR0 : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hXR
  have hP : v - u ≤ X := by omega
  by_cases hXX0 : X0 ≤ X
  · let H : ℕ := ⌊(X : ℝ) ^ (2 * eta)⌋₊
    let delta : ℝ := (X : ℝ) ^ (-eta)
    let B : ℝ := Cexp * (X : ℝ) ^ (1 - etaExp)
    have hXeta2 : 2 ≤ (X : ℝ) ^ eta := hX0 X hXX0
    have hXtwoeta : 2 ≤ (X : ℝ) ^ (2 * eta) := by
      rw [show 2 * eta = eta + eta by ring, Real.rpow_add hXR0]
      nlinarith
    have hH : 1 ≤ H := by
      apply (Nat.floor_pos).2
      exact hXtwoeta.trans' (by norm_num)
    have hHlower : (X : ℝ) ^ (2 * eta) / 2 ≤ (H : ℝ) := by
      exact AnalyticParameters.half_le_natFloor hXtwoeta
    have hHupper : (H : ℝ) ≤ (X : ℝ) ^ (2 * eta) := by
      exact Nat.floor_le (Real.rpow_nonneg hXR0.le _)
    have hdelta0 : 0 < delta := by
      dsimp only [delta]
      positivity
    have hdelta1 : delta ≤ 1 := by
      dsimp only [delta]
      exact Real.rpow_le_one_of_one_le_of_nonpos hXR (by linarith)
    have hdeltaHlower : (X : ℝ) ^ eta / 2 ≤ delta * H := by
      calc
        (X : ℝ) ^ eta / 2 =
            (X : ℝ) ^ (-eta) * ((X : ℝ) ^ (2 * eta) / 2) := by
          rw [show 2 * eta = eta + eta by ring,
            Real.rpow_add hXR0, Real.rpow_neg hXR0.le]
          field_simp
        _ ≤ (X : ℝ) ^ (-eta) * H := by
          gcongr
        _ = delta * H := by rfl
    have hdeltaH0 : 0 < delta * H :=
      mul_pos hdelta0 (by exact_mod_cast (show 0 < H by omega))
    have htailCoeff : 4 / (delta * H) ≤ 8 * (X : ℝ) ^ (-eta) := by
      have hhalf0 : 0 < (X : ℝ) ^ eta / 2 := by positivity
      calc
        4 / (delta * H) ≤ 4 / ((X : ℝ) ^ eta / 2) :=
          div_le_div_of_nonneg_left (by norm_num) hhalf0 hdeltaHlower
        _ = 8 * (X : ℝ) ^ (-eta) := by
          rw [Real.rpow_neg hXR0.le]
          field_simp
          ring
    have hcoeff : delta + 4 / (delta * H) ≤
        9 * (X : ℝ) ^ (-eta) := by
      dsimp only [delta]
      linarith
    have hcard : ((Finset.Ico u v).card : ℝ) ≤ X := by
      simp only [Nat.card_Ico]
      exact_mod_cast hP
    have hfirst :
        (delta + 4 / (delta * H)) * (Finset.Ico u v).card ≤
          9 * (X : ℝ) ^ (1 - eta) := by
      calc
        (delta + 4 / (delta * H)) * (Finset.Ico u v).card ≤
            (9 * (X : ℝ) ^ (-eta)) * X := by
          exact mul_le_mul hcoeff hcard (by positivity) (by positivity)
        _ = 9 * (X : ℝ) ^ (1 - eta) := by
          rw [show 1 - eta = -eta + 1 by ring,
            Real.rpow_add hXR0, Real.rpow_one]
          ring
    have hmode : ∀ h ∈ ErdosTuran.nonzeroFrequencyWindow H,
        ‖ErdosTuran.exponentialSum (Finset.Ico u v)
          (monomialValue γ a) h‖ ≤ B := by
      intro h hh
      have hh0 : h ≠ 0 := Finset.ne_of_mem_erase hh
      have hhnat1 : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hh0
      have hhnatH : h.natAbs ≤ H :=
        (ErdosTuran.mem_frequencyWindow_iff H h).mp (Finset.mem_of_mem_erase hh)
      let ah : ℝ := (h.natAbs : ℝ) * a
      have hah1 : 1 ≤ ah := by
        dsimp only [ah]
        nlinarith [show (1 : ℝ) ≤ h.natAbs by exact_mod_cast hhnat1]
      have hhHreal : (h.natAbs : ℝ) ≤ H := by exact_mod_cast hhnatH
      have hahH : ah ≤ (X : ℝ) ^ (2 * eta) * (X : ℝ) ^ A := by
        dsimp only [ah]
        exact mul_le_mul (hhHreal.trans hHupper) haA (by linarith)
          (Real.rpow_nonneg hXR0.le _)
      have hAexp : A + 2 * eta ≤ A + 1 := by linarith
      have hah : ah ≤ (X : ℝ) ^ (A + 1) := by
        calc
          ah ≤ (X : ℝ) ^ (2 * eta) * (X : ℝ) ^ A := hahH
          _ = (X : ℝ) ^ (A + 2 * eta) := by
            rw [← Real.rpow_add hXR0]
            congr 1
            ring
          _ ≤ (X : ℝ) ^ (A + 1) :=
            Real.rpow_le_rpow_of_exponent_le hXR hAexp
      rw [norm_exponentialSum_monomial_Ico_eq_phase_sum_range]
      rw [norm_sum_phase_int_mul_eq_natAbs
        (Finset.range (v - u)) h a γ (fun n => u + n)]
      simpa only [B, ah, monomialValue, mul_assoc] using
        hExp X u (v - u) ah hX2 hXu (huv.trans hv2X) hP hah1 hah
    have hET := abs_monomialIntervalError_le_of_uniform_exponentialSum
      γ a b B delta u v H hH hdelta0 hdelta1 hb0 hb1 hmode
    have hsecond : 16 * H * B ≤
        16 * Cexp * (X : ℝ) ^ (1 - eta) := by
      have hB0 : 0 ≤ B := by dsimp only [B]; positivity
      have hraw : 16 * (H : ℝ) * B ≤
          16 * (X : ℝ) ^ (2 * eta) *
            (Cexp * (X : ℝ) ^ (1 - etaExp)) := by
        gcongr
      calc
        16 * H * B ≤ 16 * (X : ℝ) ^ (2 * eta) *
            (Cexp * (X : ℝ) ^ (1 - etaExp)) := hraw
        _ = 16 * Cexp * (X : ℝ) ^ (1 - etaExp + 2 * eta) := by
          rw [Real.rpow_add hXR0]
          ring
        _ ≤ 16 * Cexp * (X : ℝ) ^ (1 - eta) := by
          gcongr
    calc
      |monomialIntervalError γ a b u v| ≤
          (delta + 4 / (delta * H)) * (Finset.Ico u v).card +
            16 * H * B := hET
      _ ≤ (9 + 16 * Cexp) * (X : ℝ) ^ (1 - eta) := by
        calc
          _ ≤ 9 * (X : ℝ) ^ (1 - eta) +
              16 * Cexp * (X : ℝ) ^ (1 - eta) :=
            add_le_add hfirst hsecond
          _ = _ := by ring
      _ ≤ C * (X : ℝ) ^ (1 - eta) := by
        apply mul_le_mul_of_nonneg_right
        · dsimp only [C]
          linarith
        · positivity
  · have hXlt : X < X0 := lt_of_not_ge hXX0
    have htriv := abs_monomialIntervalError_le_length γ a b u v hb0 hb1
    have hlen : ((v - u : ℕ) : ℝ) ≤ X0 := by
      exact_mod_cast hP.trans (Nat.le_of_lt hXlt)
    have hpow1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - eta) :=
      Real.one_le_rpow hXR (by linarith)
    calc
      |monomialIntervalError γ a b u v| ≤ (v - u : ℕ) := htriv
      _ ≤ X0 := hlen
      _ ≤ C * (X : ℝ) ^ (1 - eta) := by
        have hX0C : (X0 : ℝ) ≤ C := by
          dsimp only [C]
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hpow1 hC]

/-- Prefix discrepancy in the positive range `[1,N)`. -/
def MonomialPrefixPowerSaving (γ A η C : ℝ) : Prop :=
  ∀ (N : ℕ) (a b : ℝ),
    2 ≤ N → 1 ≤ a → a ≤ (N : ℝ) ^ A →
    0 ≤ b → b ≤ 1 →
    |monomialIntervalError γ a b 1 N| ≤
      C * (N : ℝ) ^ (1 - η)

/-- Quantitative halving lemma behind the dyadic-to-prefix reduction.

The recursion stops as soon as `a > M^B`.  At that point the whole
remaining prefix has length at most `2 * a^(1/B)`.  Otherwise the last
half is a legal dyadic interval and the induction continues. -/
lemma prefix_error_le_of_intervalPowerSaving_aux
    {γ B η C : ℝ}
    (hB : 0 < B) (hη0 : 0 < η) (hη1 : η < 1) (hC : 0 ≤ C)
    (hinterval : MonomialIntervalPowerSaving γ B η C) :
    ∀ (N : ℕ) (a b : ℝ), 1 ≤ a → 0 ≤ b → b ≤ 1 →
      |monomialIntervalError γ a b 1 N| ≤
        2 * a ^ B⁻¹ +
          (C / (((3 / 2 : ℝ) ^ (1 - η)) - 1)) *
            (N : ℝ) ^ (1 - η) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro a b ha hb0 hb1
      let r : ℝ := 1 - η
      let q : ℝ := (3 / 2 : ℝ) ^ r
      let K : ℝ := C / (q - 1)
      have hr0 : 0 < r := by dsimp [r]; linarith
      have hq1 : 1 < q := by
        dsimp [q]
        exact Real.one_lt_rpow (by norm_num) hr0
      have hK0 : 0 ≤ K := div_nonneg hC (sub_nonneg.mpr hq1.le)
      by_cases hN : N < 4
      · have htriv := abs_monomialIntervalError_le_length γ a b 1 N hb0 hb1
        have hroot : 1 ≤ a ^ B⁻¹ :=
          Real.one_le_rpow ha (inv_nonneg.mpr hB.le)
        have hpowN : 0 ≤ (N : ℝ) ^ r :=
          Real.rpow_nonneg (Nat.cast_nonneg N) r
        change |monomialIntervalError γ a b 1 N| ≤
          2 * a ^ B⁻¹ + K * (N : ℝ) ^ r
        have hlen : ((N - 1 : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast (show N - 1 ≤ 2 by omega)
        exact htriv.trans (by nlinarith)
      · have hN4 : 4 ≤ N := by omega
        let M : ℕ := (N + 1) / 2
        have hM2 : 2 ≤ M := by dsimp [M]; omega
        have hMN : M ≤ N := by dsimp [M]; omega
        have hMltN : M < N := by dsimp [M]; omega
        have hN2M : N ≤ 2 * M := by dsimp [M]; omega
        have hratioNat : 3 * M ≤ 2 * N := by dsimp [M]; omega
        by_cases hscale : a ≤ (M : ℝ) ^ B
        · have hfirst := ih M hMltN a b ha hb0 hb1
          have hlast := hinterval M M N a b hM2 le_rfl hMN hN2M
            ha hscale hb0 hb1
          have hadd := monomialIntervalError_add γ a b
            (u := 1) (m := M) (v := N) (by omega) hMN
          have hratio : (3 / 2 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
            have hratioReal : (3 : ℝ) * M ≤ 2 * N := by
              exact_mod_cast hratioNat
            linarith
          have hpowRatio : q * (M : ℝ) ^ r ≤ (N : ℝ) ^ r := by
            have hp := Real.rpow_le_rpow (by positivity) hratio hr0.le
            rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg M)] at hp
            exact hp
          have hKC : K + C = K * q := by
            dsimp [K]
            field_simp [sub_ne_zero.mpr hq1.ne']
            ring
          have hcontract : (K + C) * (M : ℝ) ^ r ≤
              K * (N : ℝ) ^ r := by
            rw [hKC, mul_assoc]
            exact mul_le_mul_of_nonneg_left hpowRatio hK0
          change |monomialIntervalError γ a b 1 N| ≤
            2 * a ^ B⁻¹ + K * (N : ℝ) ^ r
          change |monomialIntervalError γ a b 1 M| ≤
            2 * a ^ B⁻¹ + K * (M : ℝ) ^ r at hfirst
          change |monomialIntervalError γ a b M N| ≤
            C * (M : ℝ) ^ r at hlast
          calc
            |monomialIntervalError γ a b 1 N| =
                |monomialIntervalError γ a b 1 M +
                  monomialIntervalError γ a b M N| := by rw [hadd]
            _ ≤ |monomialIntervalError γ a b 1 M| +
                |monomialIntervalError γ a b M N| := abs_add_le _ _
            _ ≤ (2 * a ^ B⁻¹ + K * (M : ℝ) ^ r) +
                C * (M : ℝ) ^ r := add_le_add hfirst hlast
            _ = 2 * a ^ B⁻¹ + (K + C) * (M : ℝ) ^ r := by ring
            _ ≤ 2 * a ^ B⁻¹ + K * (N : ℝ) ^ r := by gcongr
        · have hMa : (M : ℝ) < a ^ B⁻¹ := by
            have hMBa : (M : ℝ) ^ B < a := lt_of_not_ge hscale
            have hp := Real.rpow_lt_rpow (by positivity) hMBa
              (inv_pos.mpr hB)
            rw [← Real.rpow_mul (Nat.cast_nonneg M)] at hp
            have hBB : B * B⁻¹ = 1 := mul_inv_cancel₀ hB.ne'
            rw [hBB, Real.rpow_one] at hp
            exact hp
          have htriv := abs_monomialIntervalError_le_length γ a b 1 N hb0 hb1
          have hlenN : ((N - 1 : ℕ) : ℝ) ≤ 2 * M := by
            exact_mod_cast (show N - 1 ≤ 2 * M by omega)
          have hpowN : 0 ≤ (N : ℝ) ^ r :=
            Real.rpow_nonneg (Nat.cast_nonneg N) r
          change |monomialIntervalError γ a b 1 N| ≤
            2 * a ^ B⁻¹ + K * (N : ℝ) ^ r
          exact htriv.trans (by nlinarith)

/-- A dyadic interval power saving, with a slightly larger coefficient
growth allowance, gives a power saving for the whole positive prefix.

The exponent `2*A+1` is a convenient fixed choice.  The stopped initial
piece has size `O(N^(A/(2*A+1)))`, while the dyadic pieces retain the
original saving. -/
theorem exists_monomialPrefixPowerSaving_of_interval
    {γ A η C : ℝ}
    (hA : 0 ≤ A) (hη0 : 0 < η) (hη1 : η < 1) (hC : 0 ≤ C)
    (hinterval : MonomialIntervalPowerSaving γ (2 * A + 1) η C) :
    ∃ η' C' : ℝ, 0 < η' ∧ η' < 1 ∧ 0 ≤ C' ∧
      MonomialPrefixPowerSaving γ A η' C' := by
  let B : ℝ := 2 * A + 1
  have hB : 0 < B := by dsimp [B]; linarith
  let δ : ℝ := 1 - A / B
  have hδ0 : 0 < δ := by
    dsimp [δ]
    rw [sub_pos, div_lt_one hB]
    dsimp [B]
    linarith
  let η' : ℝ := min η δ
  have hη'0 : 0 < η' := lt_min hη0 hδ0
  have hη'1 : η' < 1 :=
    (min_le_left η δ).trans_lt hη1
  let r : ℝ := 1 - η
  let q : ℝ := (3 / 2 : ℝ) ^ r
  let K : ℝ := C / (q - 1)
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hq1 : 1 < q := by
    dsimp [q]
    exact Real.one_lt_rpow (by norm_num) hr0
  have hK0 : 0 ≤ K := div_nonneg hC (sub_nonneg.mpr hq1.le)
  refine ⟨η', 2 + K, hη'0, hη'1, by positivity, ?_⟩
  intro N a b hN ha haN hb0 hb1
  have haux := prefix_error_le_of_intervalPowerSaving_aux
    hB hη0 hη1 hC hinterval N a b ha hb0 hb1
  change |monomialIntervalError γ a b 1 N| ≤
    2 * a ^ B⁻¹ + K * (N : ℝ) ^ r at haux
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hroot : a ^ B⁻¹ ≤ (N : ℝ) ^ (A / B) := by
    have hp := Real.rpow_le_rpow (by linarith) haN (inv_nonneg.mpr hB.le)
    rw [← Real.rpow_mul (Nat.cast_nonneg N)] at hp
    convert hp using 1
    field_simp [hB.ne']
  have hAexp : A / B ≤ 1 - η' := by
    have hη'δ : η' ≤ δ := min_le_right _ _
    dsimp [δ] at hη'δ
    linarith
  have hreta : r ≤ 1 - η' := by
    have hη'η : η' ≤ η := min_le_left _ _
    dsimp [r]
    linarith
  have hroot' : a ^ B⁻¹ ≤ (N : ℝ) ^ (1 - η') :=
    hroot.trans (Real.rpow_le_rpow_of_exponent_le hN1 hAexp)
  have hrpow : (N : ℝ) ^ r ≤ (N : ℝ) ^ (1 - η') :=
    Real.rpow_le_rpow_of_exponent_le hN1 hreta
  have htarget_nonneg : 0 ≤ (N : ℝ) ^ (1 - η') :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc
    |monomialIntervalError γ a b 1 N| ≤
        2 * a ^ B⁻¹ + K * (N : ℝ) ^ r := haux
    _ ≤ 2 * (N : ℝ) ^ (1 - η') +
        K * (N : ℝ) ^ (1 - η') := by gcongr
    _ = (2 + K) * (N : ℝ) ^ (1 - η') := by ring

/-- Every positive nonintegral monomial has a uniform prefix discrepancy
power saving, uniformly for coefficients of any fixed polynomial growth. -/
theorem exists_monomialPrefixPowerSaving
    {γ A : ℝ} (hγ : 0 < γ)
    (hγint : γ ∉ Set.range ((↑) : ℤ → ℝ)) (hA : 0 ≤ A) :
    ∃ eta C : ℝ, 0 < eta ∧ eta < 1 ∧ 0 ≤ C ∧
      MonomialPrefixPowerSaving γ A eta C := by
  obtain ⟨eta, C, heta0, heta1, hC, hinterval⟩ :=
    exists_monomialIntervalPowerSaving hγ hγint
      (show 0 ≤ 2 * A + 1 by linarith)
  exact exists_monomialPrefixPowerSaving_of_interval
    hA heta0 heta1 hC hinterval

end

/-! ### Upstream module `ErdosProblems/Erdos1149/FloorBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Floor and divisibility bridges for Erdős Problem 1149

This file turns the divisibility condition on `⌊n ^ α⌋` into the
fractional-part condition used in the analytic part of the proof.  It also
records the exact finite reindexing `n = d * m`.
-/

/-- For a nonnegative real, the integer floor and the natural floor have the
same value after coercion to `ℝ`. -/
lemma intFloor_cast_eq_natFloor_cast (x : ℝ) (hx : 0 ≤ x) :
    (⌊x⌋ : ℝ) = (⌊x⌋₊ : ℝ) := by
  exact_mod_cast (Int.natCast_floor_eq_floor hx).symm

/-- The exact interval test for divisibility of a natural floor.  The
strictness of the right endpoint distinguishes remainder zero from all
positive remainders. -/
lemma dvd_natFloor_iff_fract_div_lt (x : ℝ) (hx : 0 ≤ x)
    (d : ℕ) (hd : 0 < d) :
    d ∣ ⌊x⌋₊ ↔ Int.fract (x / (d : ℝ)) < (d : ℝ)⁻¹ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hxdiv : 0 ≤ x / (d : ℝ) := div_nonneg hx hdR.le
  have hfloorDiv : (⌊x / (d : ℝ)⌋ : ℝ) = (⌊x⌋₊ / d : ℕ) := by
    rw [intFloor_cast_eq_natFloor_cast _ hxdiv]
    rw [Nat.floor_div_natCast]
  rw [← Int.self_sub_floor (x / (d : ℝ)), hfloorDiv]
  constructor
  · intro hdiv
    have hq : ⌊x⌋₊ / d * d = ⌊x⌋₊ := Nat.div_mul_cancel hdiv
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [← hq] at hlt
    push_cast at hlt
    rw [inv_eq_one_div]
    apply (sub_lt_iff_lt_add).2
    apply (div_lt_iff₀ hdR).2
    rw [add_mul, div_mul_cancel₀ _ hdR.ne']
    simpa [mul_comm, add_comm] using hlt
  · intro hfract
    rw [inv_eq_one_div] at hfract
    have hlt : x < ((⌊x⌋₊ / d : ℕ) : ℝ) * d + 1 := by
      have h := (sub_lt_iff_lt_add).1 hfract
      have h := (div_lt_iff₀ hdR).1 h
      rw [add_mul, div_mul_cancel₀ _ hdR.ne'] at h
      simpa [add_comm] using h
    have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hnatlt : ⌊x⌋₊ < ⌊x⌋₊ / d * d + 1 := by
      exact_mod_cast (lt_of_le_of_lt hfloor_le hlt)
    have hle : ⌊x⌋₊ ≤ ⌊x⌋₊ / d * d := by omega
    have heq : ⌊x⌋₊ / d * d = ⌊x⌋₊ :=
      Nat.le_antisymm (Nat.div_mul_le_self _ _) hle
    exact (Nat.dvd_iff_div_mul_eq _ _).2 heq

/-- Exact normalization of the phase after writing `n = d * m`. -/
lemma rpow_mul_div_nat (d m : ℕ) (hd : 0 < d) (α : ℝ) :
    Real.rpow ((d * m : ℕ) : ℝ) α / (d : ℝ) =
      Real.rpow (d : ℝ) (α - 1) * Real.rpow (m : ℝ) α := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmul : Real.rpow ((d : ℝ) * (m : ℝ)) α =
      Real.rpow (d : ℝ) α * Real.rpow (m : ℝ) α := by
    simpa only [Real.rpow_eq_pow] using
      Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg m) (z := α)
  have hsub : Real.rpow (d : ℝ) (α - 1) =
      Real.rpow (d : ℝ) α / (d : ℝ) := by
    simpa only [Real.rpow_eq_pow, Real.rpow_one] using
      Real.rpow_sub hdR α 1
  calc
    Real.rpow ((d * m : ℕ) : ℝ) α / (d : ℝ) =
        Real.rpow ((d : ℝ) * (m : ℝ)) α / (d : ℝ) := by norm_num
    _ = (Real.rpow (d : ℝ) α * Real.rpow (m : ℝ) α) / (d : ℝ) := by
      rw [hmul]
    _ = (Real.rpow (d : ℝ) α / (d : ℝ)) * Real.rpow (m : ℝ) α := by
      ring
    _ = Real.rpow (d : ℝ) (α - 1) * Real.rpow (m : ℝ) α := by
      rw [hsub]

/-- The monomial form of `dvd_natFloor_iff_fract_div_lt` after the
substitution `n = d * m`. -/
lemma dvd_natFloor_rpow_mul_iff_fract (d m : ℕ) (hd : 0 < d) (α : ℝ) :
    d ∣ ⌊Real.rpow ((d * m : ℕ) : ℝ) α⌋₊ ↔
      Int.fract
          (Real.rpow (d : ℝ) (α - 1) * Real.rpow (m : ℝ) α) <
        (d : ℝ)⁻¹ := by
  apply (dvd_natFloor_iff_fract_div_lt _
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) d hd).trans
  have harg := rpow_mul_div_nat d m hd α
  have hfract : Int.fract (((d * m : ℕ) : ℝ) ^ α / (d : ℝ)) =
      Int.fract ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) := by
    simpa only [Real.rpow_eq_pow] using congrArg Int.fract harg
  rw [hfract]
  simp only [Real.rpow_eq_pow]

end

/-! ### Upstream module `ErdosProblems/Erdos1149/SuperlinearSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The superlinear sieve reduction for Erdős Problem 1149

This file separates the finite combinatorics of the large-prime sieve from
the analytic discrepancy estimate.  In particular, it records the union
bound and the hyperbola split in a form that does not depend on the precise
constants furnished by the monomial-discrepancy theorem.
-/

section

open _root_.Filter
/-- The gcd whose value has to be one in Erdős Problem 1149. -/
noncomputable def powerFloorGCD (α : ℝ) (n : ℕ) : ℕ :=
  Nat.gcd n ⌊Real.rpow (n : ℝ) α⌋₊

/-- A prime window version of `largePrimeEvent`.  Unlike
`largePrimeEvent`, it has a finite witness range and is therefore directly
suited to a finite union bound. -/
def primeWindowEvent (ξ : ℕ → ℕ) (D U n : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℕ, p.Prime ∧ D < p ∧ p ≤ U ∧ p ∣ ξ n

noncomputable instance primeWindowEvent.instDecidable
    (ξ : ℕ → ℕ) (D U n : ℕ) : Decidable (primeWindowEvent ξ D U n) :=
  Classical.propDecidable _

noncomputable instance largePrimeEvent.instDecidable
    (ξ : ℕ → ℕ) (D n : ℕ) : Decidable (largePrimeEvent ξ D n) :=
  Classical.propDecidable _

/-- The primes in the half-open numerical window `(D,U]`. -/
def primeWindow (D U : ℕ) : Finset ℕ :=
  (Finset.range (U + 1)).filter fun p ↦ p.Prime ∧ D < p

lemma mem_primeWindow {D U p : ℕ} :
    p ∈ primeWindow D U ↔ p.Prime ∧ D < p ∧ p ≤ U := by
  simp only [primeWindow, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  aesop

/-- The reciprocal-square mass of any prime window `(D,U]` is at most
`1/D`.  Primality is not used: this is the elementary telescoping
reciprocal-square tail. -/
lemma sum_primeWindow_inv_sq_le_inv (D U : ℕ) (hD : D ≠ 0) :
    (∑ p ∈ primeWindow D U, ((p : ℝ) ^ 2)⁻¹) ≤ (D : ℝ)⁻¹ := by
  classical
  have hsubset : primeWindow D U ⊆ Finset.Ioc D (max D U) := by
    intro p hp
    have hp' := mem_primeWindow.mp hp
    simp only [Finset.mem_Ioc]
    exact ⟨hp'.2.1, hp'.2.2.trans (le_max_right _ _)⟩
  calc
    (∑ p ∈ primeWindow D U, ((p : ℝ) ^ 2)⁻¹)
        ≤ ∑ p ∈ Finset.Ioc D (max D U), ((p : ℝ) ^ 2)⁻¹ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun _ _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
    _ ≤ (D : ℝ)⁻¹ - ((max D U : ℕ) : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub hD (le_max_left _ _)
    _ ≤ (D : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Union bound for a finite prime window. -/
theorem prefixCount_primeWindowEvent_le_sum_local (ξ : ℕ → ℕ)
    (D U N : ℕ) :
    prefixCount (primeWindowEvent ξ D U) N ≤
      ∑ p ∈ primeWindow D U, prefixCount (localDivisorEvent ξ p) N := by
  classical
  simp_rw [prefixCount_eq_ncard]
  let A : Set ℕ := {n | primeWindowEvent ξ D U n} ∩ Set.Iio N
  let B : ℕ → Set ℕ := fun p ↦ {n | localDivisorEvent ξ p n} ∩ Set.Iio N
  have hsub : A ⊆ ⋃ p ∈ (primeWindow D U : Set ℕ), B p := by
    rintro n ⟨hn, hnN⟩
    obtain ⟨hn0, p, hp, hDp, hpU, hpdvd⟩ := hn
    refine Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact (mem_primeWindow.mpr ⟨hp, hDp, hpU⟩)
    · exact ⟨⟨hn0, hpdvd⟩, hnN⟩
  have hfinite : (⋃ p ∈ (primeWindow D U : Set ℕ), B p).Finite := by
    apply (Set.finite_Iio N).subset
    intro n hn
    simp only [Set.mem_iUnion] at hn
    obtain ⟨p, hp⟩ := hn
    obtain ⟨hpwin, hnB⟩ := hp
    exact hnB.2
  calc
    A.ncard ≤ (⋃ p ∈ (primeWindow D U : Set ℕ), B p).ncard :=
      Set.ncard_le_ncard hsub hfinite
    _ ≤ ∑ p ∈ primeWindow D U, (B p).ncard := by
      simpa [Set.biUnion_insert, B] using
        (Finset.set_ncard_biUnion_le (primeWindow D U) B)

/-- Normalized real-valued union bound for a finite prime window. -/
theorem prefixRatio_primeWindowEvent_le_sum_local (ξ : ℕ → ℕ)
    (D U N : ℕ) :
    prefixRatio (primeWindowEvent ξ D U) N ≤
      ∑ p ∈ primeWindow D U, prefixRatio (localDivisorEvent ξ p) N := by
  rw [prefixRatio]
  have hnat := prefixCount_primeWindowEvent_le_sum_local ξ D U N
  have hreal : (prefixCount (primeWindowEvent ξ D U) N : ℝ) ≤
      ∑ p ∈ primeWindow D U,
        (prefixCount (localDivisorEvent ξ p) N : ℝ) := by
    exact_mod_cast hnat
  calc
    (prefixCount (primeWindowEvent ξ D U) N : ℝ) / N
        ≤ (∑ p ∈ primeWindow D U,
          (prefixCount (localDivisorEvent ξ p) N : ℝ)) / N :=
      div_le_div_of_nonneg_right hreal (Nat.cast_nonneg N)
    _ = ∑ p ∈ primeWindow D U,
          prefixRatio (localDivisorEvent ξ p) N := by
      simp_rw [prefixRatio, Finset.sum_div]

/-- For a sequence whose values divide their indices, every prime witness in
the prefix `[0,N)` is at most `N`.  Thus the unbounded large-prime event is
already the finite window `(D,N]`. -/
lemma filter_largePrimeEvent_eq_filter_primeWindowEvent
    (ξ : ℕ → ℕ) (hξ : ∀ n, ξ n ∣ n) (D N : ℕ) :
    (Finset.range N).filter (largePrimeEvent ξ D) =
      (Finset.range N).filter (primeWindowEvent ξ D N) := by
  classical
  apply Finset.ext
  intro n
  simp only [Finset.mem_filter, Finset.mem_range, largePrimeEvent,
    primeWindowEvent]
  constructor
  · rintro ⟨hnN, hn, p, hp, hDp, hpξ⟩
    have hpn : p ∣ n := hpξ.trans (hξ n)
    have hp0 : 0 < p := hp.pos
    have hple : p ≤ n := Nat.le_of_dvd hn hpn
    exact ⟨hnN, hn, p, hp, hDp, hple.trans hnN.le, hpξ⟩
  · rintro ⟨hnN, hn, p, hp, hDp, hpN, hpξ⟩
    exact ⟨hnN, hn, p, hp, hDp, hpξ⟩

lemma powerFloorGCD_dvd_index (α : ℝ) (n : ℕ) :
    powerFloorGCD α n ∣ n := by
  exact Nat.gcd_dvd_left _ _

/-- Number just beyond the last positive multiplier `m` for which
`d*m < N`. -/
def multipleIndexCutoff (N d : ℕ) : ℕ :=
  (N - 1) / d + 1

lemma tendsto_multipleIndexCutoff_atTop (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N ↦ multipleIndexCutoff N d) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨B * d + 1, ?_⟩
  intro N hN
  have hmul : B * d ≤ N - 1 := by omega
  have hdiv : B ≤ (N - 1) / d :=
    (Nat.le_div_iff_mul_le hd).mpr hmul
  simp only [multipleIndexCutoff]
  omega

/-- The number of positive multiples of `d` in `[0,N)` is asymptotic to
`N/d`.  This elementary quotient lemma is kept explicit because it is the
endpoint correction in every fixed-divisor density. -/
lemma tendsto_positiveMultipleCount_div (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ (((N - 1) / d : ℕ) : ℝ) / N) atTop
      (nhds (d : ℝ)⁻¹) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ < ε :=
    hinv.eventually (Iio_mem_nhds hε)
  apply Filter.eventually_atTop.1
  filter_upwards [hevent, eventually_gt_atTop (0 : ℕ)] with N hNinv hN
  let q := (N - 1) / d
  have hqd : q * d ≤ N - 1 := Nat.div_mul_le_self (N - 1) d
  have hNqd : N ≤ (q + 1) * d := by
    have hlt : N - 1 < (q + 1) * d := by
      apply (Nat.div_lt_iff_lt_mul hd).mp
      exact Nat.lt_succ_self q
    omega
  have hqdN : q * d ≤ N := hqd.trans (Nat.sub_le N 1)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hupper : (q : ℝ) / N ≤ (d : ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hNr hdr).mpr
    simpa using (show (q : ℝ) * d ≤ (N : ℝ) by exact_mod_cast hqdN)
  have hlower : (d : ℝ)⁻¹ - (N : ℝ)⁻¹ ≤ (q : ℝ) / N := by
    rw [inv_eq_one_div, inv_eq_one_div]
    have hNqdR : (N : ℝ) ≤ ((q + 1) * d : ℕ) := by exact_mod_cast hNqd
    field_simp
    push_cast at hNqdR ⊢
    nlinarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
  have hbound : (d : ℝ)⁻¹ - (q : ℝ) / N ≤ (N : ℝ)⁻¹ := by linarith
  simpa only [neg_sub] using hbound.trans_lt hNinv

/-- Exact finite reindexing of a local gcd-divisor count by its multiplier.
The sole arithmetic input `hbridge` is the floor/fractional-part bridge;
the rest of the statement is finite combinatorics. -/
theorem powerFloorGCD_local_prefixCount_eq_monomialIntervalCount_of_bridge
    (α : ℝ) (d N : ℕ) (hd : 0 < d)
    (hbridge : ∀ m : ℕ, 0 < m →
      (d ∣ ⌊Real.rpow ((d * m : ℕ) : ℝ) α⌋₊ ↔
        Int.fract ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) < (d : ℝ)⁻¹)) :
    prefixCount (localDivisorEvent (powerFloorGCD α) d) N =
      monomialIntervalCount α ((d : ℝ) ^ (α - 1)) (d : ℝ)⁻¹
        1 (multipleIndexCutoff N d) := by
  classical
  unfold prefixCount monomialIntervalCount
  apply Finset.card_bij (fun n _ ↦ n / d)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, localDivisorEvent,
      powerFloorGCD, Nat.dvd_gcd_iff] at hn
    rcases hn with ⟨hnN, hn0, hdn, hdfloor⟩
    have hdnle : d ≤ n := Nat.le_of_dvd hn0 hdn
    have hq0 : 0 < n / d := Nat.div_pos hdnle hd
    have hnle : n ≤ N - 1 := by omega
    have hqle : n / d ≤ (N - 1) / d := Nat.div_le_div_right hnle
    have hphase :
        Int.fract ((d : ℝ) ^ (α - 1) * (n / d : ℕ) ^ α) < (d : ℝ)⁻¹ := by
      rw [← (hbridge (n / d) hq0)]
      simpa [Nat.mul_div_cancel' hdn]
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hq0, by simp [multipleIndexCutoff]; omega⟩, hphase⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter, Finset.mem_range, localDivisorEvent,
      powerFloorGCD, Nat.dvd_gcd_iff] at hn₁ hn₂
    have hd1 : d ∣ n₁ := hn₁.2.2.1
    have hd2 : d ∣ n₂ := hn₂.2.2.1
    calc
      n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hd1).symm
      _ = d * (n₂ / d) := by rw [heq]
      _ = n₂ := Nat.mul_div_cancel' hd2
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    rcases hm with ⟨⟨hm0, hmcut⟩, hmphase⟩
    have hmle : m ≤ (N - 1) / d := by
      change m < (N - 1) / d + 1 at hmcut
      omega
    have hmul_le : m * d ≤ N - 1 :=
      (Nat.le_div_iff_mul_le hd).mp hmle
    have hN : 0 < N := by
      have hprod : 0 < m * d := Nat.mul_pos hm0 hd
      omega
    have hdmN : d * m < N := by
      rw [Nat.mul_comm]
      exact (Nat.le_sub_one_iff_lt hN).mp hmul_le
    have hfloor : d ∣ ⌊Real.rpow ((d * m : ℕ) : ℝ) α⌋₊ :=
      (hbridge m hm0).mpr hmphase
    refine ⟨d * m, ?_⟩
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range, localDivisorEvent,
        powerFloorGCD, Nat.dvd_gcd_iff]
      exact ⟨hdmN, Nat.mul_pos hd hm0, dvd_mul_right d m, hfloor⟩
    · simpa [Nat.mul_comm] using Nat.mul_div_left m hd

/-- A normalized monomial discrepancy tending to zero gives the fixed-`d`
local density `1/d²`.  The main term uses only the elementary asymptotic
for the number of positive multiples below `N`. -/
theorem powerFloorGCD_local_tendsto_of_bridge_and_error
    (α : ℝ) (d : ℕ) (hd : 0 < d)
    (hbridge : ∀ m : ℕ, 0 < m →
      (d ∣ ⌊Real.rpow ((d * m : ℕ) : ℝ) α⌋₊ ↔
        Int.fract ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) < (d : ℝ)⁻¹))
    (herror : Tendsto (fun N : ℕ ↦
      monomialIntervalError α ((d : ℝ) ^ (α - 1)) (d : ℝ)⁻¹
        1 (multipleIndexCutoff N d) / N) atTop (nhds 0)) :
    Tendsto (prefixRatio (localDivisorEvent (powerFloorGCD α) d)) atTop
      (nhds ((d : ℝ)⁻¹ ^ 2)) := by
  have hmain : Tendsto (fun N : ℕ ↦
      (d : ℝ)⁻¹ * ((((N - 1) / d : ℕ) : ℝ) / N)) atTop
      (nhds ((d : ℝ)⁻¹ * (d : ℝ)⁻¹)) :=
    tendsto_const_nhds.mul (tendsto_positiveMultipleCount_div d hd)
  have hsum := herror.add hmain
  convert hsum using 1
  · funext N
    rw [prefixRatio,
      powerFloorGCD_local_prefixCount_eq_monomialIntervalCount_of_bridge
        α d N hd hbridge]
    unfold monomialIntervalError
    have hcut : multipleIndexCutoff N d - 1 = (N - 1) / d := by
      simp [multipleIndexCutoff]
    rw [hcut]
    ring_nf
  · ring_nf

/-- A prefix power-saving discrepancy estimate has negligible normalized
error along the multiplier cutoffs occurring in a fixed divisor count. -/
theorem monomial_error_div_tendsto_zero_of_prefixPowerSaving
    (α : ℝ) (hα : 1 < α) (d : ℕ) (hd : 0 < d)
    (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (hdisc : MonomialPrefixPowerSaving α (α - 1) η C) :
    Tendsto (fun N : ℕ ↦
      monomialIntervalError α ((d : ℝ) ^ (α - 1)) (d : ℝ)⁻¹
        1 (multipleIndexCutoff N d) / N) atTop (nhds 0) := by
  have hKtop := tendsto_multipleIndexCutoff_atTop d hd
  have hKreal : Tendsto
      (fun N : ℕ ↦ (multipleIndexCutoff N d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hKtop
  have hpow : Tendsto
      (fun N : ℕ ↦ (multipleIndexCutoff N d : ℝ) ^ (-η)) atTop
      (nhds 0) := (tendsto_rpow_neg_atTop hη).comp hKreal
  have hmajor : Tendsto
      (fun N : ℕ ↦ C * (multipleIndexCutoff N d : ℝ) ^ (-η)) atTop
      (nhds 0) := by simpa using hpow.const_mul C
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmajorE : ∀ᶠ N : ℕ in atTop,
      C * (multipleIndexCutoff N d : ℝ) ^ (-η) < ε :=
    hmajor.eventually (Iio_mem_nhds hε)
  have hKE : ∀ᶠ N : ℕ in atTop,
      max d 2 ≤ multipleIndexCutoff N d :=
    hKtop.eventually (Ici_mem_atTop (max d 2))
  apply Filter.eventually_atTop.1
  filter_upwards [hmajorE, hKE, eventually_gt_atTop (0 : ℕ)] with N hmaj hK hN
  let K := multipleIndexCutoff N d
  have hK2 : 2 ≤ K := (le_max_right d 2).trans hK
  have hdK : d ≤ K := (le_max_left d 2).trans hK
  have hK0 : 0 < (K : ℝ) := by positivity
  have hA : 0 ≤ α - 1 := sub_nonneg.mpr hα.le
  have ha1 : 1 ≤ (d : ℝ) ^ (α - 1) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num)
        (show (1 : ℝ) ≤ d by exact_mod_cast hd) hA
  have haK : (d : ℝ) ^ (α - 1) ≤ (K : ℝ) ^ (α - 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hdK) hA
  have hb0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  have hb1 : (d : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have herr := hdisc K ((d : ℝ) ^ (α - 1)) (d : ℝ)⁻¹
    hK2 ha1 haK hb0 hb1
  have hKN : K ≤ N := by
    have hq : (N - 1) / d ≤ N - 1 := Nat.div_le_self _ _
    simp only [K, multipleIndexCutoff]
    omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpow_id : (K : ℝ) ^ (1 - η) = (K : ℝ) * (K : ℝ) ^ (-η) := by
    rw [show 1 - η = 1 + (-η) by ring, Real.rpow_add hK0,
      Real.rpow_one]
  have hnorm :
      |monomialIntervalError α ((d : ℝ) ^ (α - 1)) (d : ℝ)⁻¹ 1 K / N| ≤
        C * (K : ℝ) ^ (-η) := by
    rw [abs_div, abs_of_pos hNr]
    calc
      |monomialIntervalError α ((d : ℝ) ^ (α - 1)) (d : ℝ)⁻¹ 1 K| / (N : ℝ)
          ≤ (C * (K : ℝ) ^ (1 - η)) / N :=
        div_le_div_of_nonneg_right herr hNr.le
      _ = C * (K : ℝ) ^ (-η) * ((K : ℝ) / N) := by
        rw [hpow_id]
        ring
      _ ≤ C * (K : ℝ) ^ (-η) * 1 := by
        apply mul_le_mul_of_nonneg_left
        · exact (div_le_one hNr).mpr (by exact_mod_cast hKN)
        · exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg K) (-η))
      _ = C * (K : ℝ) ^ (-η) := mul_one _
  rw [Real.dist_eq, sub_zero]
  exact hnorm.trans_lt hmaj

/-- Fixed local divisor density derived directly from a prefix monomial
power saving and the floor/fractional-part bridge. -/
theorem powerFloorGCD_local_tendsto_of_prefixPowerSaving
    (α : ℝ) (hα : 1 < α) (d : ℕ) (hd : 0 < d)
    (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (hdisc : MonomialPrefixPowerSaving α (α - 1) η C)
    (hbridge : ∀ m : ℕ, 0 < m →
      (d ∣ ⌊Real.rpow ((d * m : ℕ) : ℝ) α⌋₊ ↔
        Int.fract ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) < (d : ℝ)⁻¹)) :
    Tendsto (prefixRatio (localDivisorEvent (powerFloorGCD α) d)) atTop
      (nhds ((d : ℝ)⁻¹ ^ 2)) :=
  powerFloorGCD_local_tendsto_of_bridge_and_error α d hd hbridge
    (monomial_error_div_tendsto_zero_of_prefixPowerSaving
      α hα d hd η C hη hC hdisc)

/-- Unconditional arithmetic specialization of
`powerFloorGCD_local_tendsto_of_prefixPowerSaving`: the bridge is supplied
by `dvd_natFloor_rpow_mul_iff_fract`. -/
theorem powerFloorGCD_local_tendsto_of_monomialPrefixPowerSaving
    (α : ℝ) (hα : 1 < α) (d : ℕ) (hd : 0 < d)
    (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (hdisc : MonomialPrefixPowerSaving α (α - 1) η C) :
    Tendsto (prefixRatio (localDivisorEvent (powerFloorGCD α) d)) atTop
      (nhds ((d : ℝ)⁻¹ ^ 2)) := by
  apply powerFloorGCD_local_tendsto_of_prefixPowerSaving
    α hα d hd η C hη hC hdisc
  intro m hm
  exact dvd_natFloor_rpow_mul_iff_fract d m hd α

/-- Quantitative local-divisor bound in the square-root range.  The
multiplier length is at most `2N/p`, while `p² ≤ N` ensures that the
coefficient `p^(α-1)` is covered by the prefix discrepancy hypothesis. -/
theorem powerFloorGCD_local_prefixRatio_le
    (α : ℝ) (hα : 1 < α) (p N : ℕ) (hp : p.Prime) (hN : 0 < N)
    (hpSq : p ^ 2 ≤ N) (η C : ℝ) (_hη0 : 0 < η) (hη1 : η < 1)
    (hC : 0 ≤ C) (hdisc : MonomialPrefixPowerSaving α (α - 1) η C) :
    prefixRatio (localDivisorEvent (powerFloorGCD α) p) N ≤
      ((p : ℝ) ^ 2)⁻¹ +
        C * ((2 : ℝ) * N / p) ^ (1 - η) / N := by
  let K := multipleIndexCutoff N p
  have hp0 : 0 < p := hp.pos
  have hpN : p ≤ N := by
    have hp1 : 1 ≤ p := hp.one_le
    nlinarith
  have hpmul : (p - 1) * p ≤ N - 1 := by
    have hpp : p * p ≤ N := by simpa [pow_two] using hpSq
    rw [Nat.sub_mul, one_mul]
    omega
  have hpK : p ≤ K := by
    have hdiv : p - 1 ≤ (N - 1) / p :=
      (Nat.le_div_iff_mul_le hp0).mpr hpmul
    simp only [K, multipleIndexCutoff]
    omega
  have hK2 : 2 ≤ K := hp.two_le.trans hpK
  have hKpN : K * p ≤ 2 * N := by
    have hqmul := Nat.div_mul_le_self (N - 1) p
    have hKmul : K * p ≤ (N - 1) + p := by
      change (((N - 1) / p + 1) * p) ≤ (N - 1) + p
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right hqmul p
    exact hKmul.trans (by omega)
  have hKr : (K : ℝ) ≤ (2 : ℝ) * N / p := by
    apply (le_div_iff₀ (by exact_mod_cast hp0)).mpr
    exact_mod_cast hKpN
  have hK0r : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hA0 : 0 ≤ α - 1 := by linarith
  have ha1 : 1 ≤ (p : ℝ) ^ (α - 1) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num)
      (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le) hA0
  have haK : (p : ℝ) ^ (α - 1) ≤ (K : ℝ) ^ (α - 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast hpK) hA0
  have hb0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hb1 : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
  have herr := hdisc K ((p : ℝ) ^ (α - 1)) (p : ℝ)⁻¹
    hK2 ha1 haK hb0 hb1
  have herrorUpper : monomialIntervalError α ((p : ℝ) ^ (α - 1))
      (p : ℝ)⁻¹ 1 K ≤ C * (K : ℝ) ^ (1 - η) :=
    (le_abs_self _).trans herr
  have hpowMono : (K : ℝ) ^ (1 - η) ≤
      ((2 : ℝ) * N / p) ^ (1 - η) := by
    exact Real.rpow_le_rpow hK0r hKr (sub_nonneg.mpr hη1.le)
  have hcountEq :=
    powerFloorGCD_local_prefixCount_eq_monomialIntervalCount_of_bridge
      α p N hp0 (fun m _ ↦ dvd_natFloor_rpow_mul_iff_fract p m hp0 α)
  have hmainNat : (K - 1) * p ≤ N := by
    have hqmul := Nat.div_mul_le_self (N - 1) p
    have hkm : K - 1 = (N - 1) / p := by simp [K, multipleIndexCutoff]
    rw [hkm]
    exact hqmul.trans (Nat.sub_le N 1)
  have hmain : (p : ℝ)⁻¹ * (K - 1 : ℕ) / N ≤ ((p : ℝ) ^ 2)⁻¹ := by
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    have hpr : 0 < (p : ℝ) := by exact_mod_cast hp0
    rw [inv_eq_one_div, inv_eq_one_div]
    field_simp
    exact_mod_cast (by simpa [Nat.mul_comm] using hmainNat)
  rw [prefixRatio, hcountEq]
  unfold monomialIntervalError at herrorUpper
  have hlen : K - 1 = (N - 1) / p := by simp [K, multipleIndexCutoff]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    (monomialIntervalCount α ((p : ℝ) ^ (α - 1)) (p : ℝ)⁻¹ 1 K : ℝ) / N
        ≤ ((p : ℝ)⁻¹ * (K - 1 : ℕ) + C * (K : ℝ) ^ (1 - η)) / N := by
          apply div_le_div_of_nonneg_right _ hNr.le
          norm_num at herrorUpper ⊢
          simpa [add_comm] using herrorUpper
    _ = ((p : ℝ)⁻¹ * (K - 1 : ℕ)) / N +
          C * (K : ℝ) ^ (1 - η) / N := by ring
    _ ≤ ((p : ℝ) ^ 2)⁻¹ + C * (K : ℝ) ^ (1 - η) / N := by
          gcongr
    _ ≤ ((p : ℝ) ^ 2)⁻¹ + C * ((2 : ℝ) * N / p) ^ (1 - η) / N := by
          gcongr

/-- A rectangular box of swapped `(p,m)` variables.  It contains every
large-prime witness `n=p*m` after primality and the product condition have
been discarded, which is precisely the hyperbola switch used in the
superlinear tail. -/
noncomputable def swappedPrimeBox (α : ℝ) (Y U N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Ioc Y U).product
    (Finset.Ico 1 (multipleIndexCutoff N (Y + 1)))).filter fun z ↦
      Int.fract (monomialValue (α - 1) ((z.2 : ℝ) ^ α) z.1) <
        ((Y + 1 : ℕ) : ℝ)⁻¹

private noncomputable def selectedPrime
    (ξ : ℕ → ℕ) (D U n : ℕ) : ℕ := by
  classical
  exact if h : primeWindowEvent ξ D U n then Classical.choose h.2 else 0

private lemma selectedPrime_spec {ξ : ℕ → ℕ} {D U n : ℕ}
    (h : primeWindowEvent ξ D U n) :
    (selectedPrime ξ D U n).Prime ∧ D < selectedPrime ξ D U n ∧
      selectedPrime ξ D U n ≤ U ∧ selectedPrime ξ D U n ∣ ξ n := by
  classical
  unfold selectedPrime
  rw [dif_pos h]
  exact Classical.choose_spec h.2

/-- Hyperbola-switch injection.  Each integer with a common prime divisor
in `(Y,U]` is injected into its selected factorization `n=p*m`; the target
is a monomial discrepancy box in the prime variable. -/
theorem powerFloorGCD_primeWindow_prefixCount_le_swappedPrimeBox
    (α : ℝ) (Y U N : ℕ) :
    prefixCount (primeWindowEvent (powerFloorGCD α) Y U) N ≤
      (swappedPrimeBox α Y U N).card := by
  classical
  unfold prefixCount
  let P : ℕ → ℕ := fun n ↦ selectedPrime (powerFloorGCD α) Y U n
  let f : ℕ → ℕ × ℕ := fun n ↦ (P n, n / P n)
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    change n ∈ (Finset.range N).filter
      (primeWindowEvent (powerFloorGCD α) Y U) at hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rcases hn with ⟨hnN, hnEvent⟩
    have hP := selectedPrime_spec hnEvent
    change (P n).Prime ∧ Y < P n ∧ P n ≤ U ∧
      P n ∣ powerFloorGCD α n at hP
    have hP0 : 0 < P n := hP.1.pos
    have hPdvdG : P n ∣ powerFloorGCD α n := hP.2.2.2
    have hPdvdN : P n ∣ n := hPdvdG.trans (powerFloorGCD_dvd_index α n)
    have hn0 : 0 < n := hnEvent.1
    have hPn : P n ≤ n := Nat.le_of_dvd hn0 hPdvdN
    have hm0 : 0 < n / P n := Nat.div_pos hPn hP0
    have hmul : P n * (n / P n) = n := Nat.mul_div_cancel' hPdvdN
    have hYleP : Y + 1 ≤ P n := by omega
    have hmulY : (n / P n) * (Y + 1) ≤ N - 1 := by
      have hprod : (Y + 1) * (n / P n) ≤ n := by
        calc
          (Y + 1) * (n / P n) ≤ P n * (n / P n) :=
            Nat.mul_le_mul_right (n / P n) hYleP
          _ = n := hmul
      have hnle : n ≤ N - 1 := by omega
      simpa [Nat.mul_comm] using hprod.trans hnle
    have hmle : n / P n ≤ (N - 1) / (Y + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hmulY
    have hmcut : n / P n < multipleIndexCutoff N (Y + 1) := by
      simp only [multipleIndexCutoff]
      omega
    have hPfloor : P n ∣ ⌊Real.rpow (n : ℝ) α⌋₊ := by
      exact (Nat.dvd_gcd_iff.mp hPdvdG).2
    have hPfloor' :
        P n ∣ ⌊Real.rpow (((P n) * (n / P n) : ℕ) : ℝ) α⌋₊ := by
      simpa only [hmul] using hPfloor
    have hphaseP := (dvd_natFloor_rpow_mul_iff_fract
      (P n) (n / P n) hP0 α).mp hPfloor'
    have hinv : ((P n : ℕ) : ℝ)⁻¹ ≤ ((Y + 1 : ℕ) : ℝ)⁻¹ := by
      exact inv_anti₀ (by positivity) (by exact_mod_cast hYleP)
    have hphase :
        Int.fract (monomialValue (α - 1) (((n / P n : ℕ) : ℝ) ^ α) (P n)) <
          ((Y + 1 : ℕ) : ℝ)⁻¹ := by
      have heq : monomialValue (α - 1) (((n / P n : ℕ) : ℝ) ^ α) (P n) =
          ((P n : ℕ) : ℝ) ^ (α - 1) * ((n / P n : ℕ) : ℝ) ^ α := by
        simp only [monomialValue]
        ring
      rw [heq]
      exact hphaseP.trans_le hinv
    change f n ∈ (↑(swappedPrimeBox α Y U N) : Set (ℕ × ℕ))
    simp only [Finset.mem_coe]
    change (P n, n / P n) ∈ swappedPrimeBox α Y U N
    unfold swappedPrimeBox
    rw [Finset.mem_filter]
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_Ioc.mpr ⟨hP.2.1, hP.2.2.1⟩
      · exact Finset.mem_Ico.mpr ⟨hm0, hmcut⟩
    · simpa using hphase
  · intro n₁ hn₁ n₂ hn₂ heq
    change n₁ ∈ (Finset.range N).filter
      (primeWindowEvent (powerFloorGCD α) Y U) at hn₁
    change n₂ ∈ (Finset.range N).filter
      (primeWindowEvent (powerFloorGCD α) Y U) at hn₂
    simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
    have hP1 := selectedPrime_spec hn₁.2
    have hP2 := selectedPrime_spec hn₂.2
    have hdvd1 : P n₁ ∣ n₁ := hP1.2.2.2.trans
      (powerFloorGCD_dvd_index α n₁)
    have hdvd2 : P n₂ ∣ n₂ := hP2.2.2.2.trans
      (powerFloorGCD_dvd_index α n₂)
    have hpEq : P n₁ = P n₂ := congrArg Prod.fst heq
    have hmEq : n₁ / P n₁ = n₂ / P n₂ := congrArg Prod.snd heq
    have hmEq' : n₁ / P n₂ = n₂ / P n₂ := by simpa [hpEq] using hmEq
    calc
      n₁ = P n₁ * (n₁ / P n₁) := (Nat.mul_div_cancel' hdvd1).symm
      _ = P n₂ * (n₁ / P n₂) := by rw [hpEq]
      _ = P n₂ * (n₂ / P n₂) := by rw [hmEq']
      _ = n₂ := Nat.mul_div_cancel' hdvd2

/-- The swapped box is the sum of monomial fractional-part counts over the
short multiplier range.  This is the exact finite form to which interval
power discrepancy is applied. -/
theorem swappedPrimeBox_card_eq_sum_monomialIntervalCount
    (α : ℝ) (Y U N : ℕ) :
    (swappedPrimeBox α Y U N).card =
      ∑ m ∈ Finset.Ico 1 (multipleIndexCutoff N (Y + 1)),
        monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
          ((Y + 1 : ℕ) : ℝ)⁻¹ (Y + 1) (U + 1) := by
  classical
  unfold swappedPrimeBox
  calc
    (((Finset.Ioc Y U).product
        (Finset.Ico 1 (multipleIndexCutoff N (Y + 1)))).filter fun z ↦
      Int.fract (monomialValue (α - 1) ((z.2 : ℝ) ^ α) z.1) <
        ((Y + 1 : ℕ) : ℝ)⁻¹).card =
        ∑ z ∈ (Finset.Ioc Y U).product
            (Finset.Ico 1 (multipleIndexCutoff N (Y + 1))),
          (if Int.fract
              (monomialValue (α - 1) ((z.2 : ℝ) ^ α) z.1) <
                ((Y + 1 : ℕ) : ℝ)⁻¹ then 1 else 0 : ℕ) := by
      rw [Finset.sum_boole]
      norm_cast
    _ = ∑ p ∈ Finset.Ioc Y U,
          ∑ m ∈ Finset.Ico 1 (multipleIndexCutoff N (Y + 1)),
            (if Int.fract (monomialValue (α - 1) ((m : ℝ) ^ α) p) <
              ((Y + 1 : ℕ) : ℝ)⁻¹ then 1 else 0 : ℕ) := by
      simpa using (Finset.sum_product'
        (Finset.Ioc Y U) (Finset.Ico 1 (multipleIndexCutoff N (Y + 1)))
        (fun p m ↦ (if Int.fract
          (monomialValue (α - 1) ((m : ℝ) ^ α) p) <
            ((Y + 1 : ℕ) : ℝ)⁻¹ then 1 else 0 : ℕ)))
    _ = ∑ m ∈ Finset.Ico 1 (multipleIndexCutoff N (Y + 1)),
          ∑ p ∈ Finset.Ioc Y U,
            (if Int.fract (monomialValue (α - 1) ((m : ℝ) ^ α) p) <
              ((Y + 1 : ℕ) : ℝ)⁻¹ then 1 else 0 : ℕ) := by
      rw [Finset.sum_comm]
    _ = ∑ m ∈ Finset.Ico 1 (multipleIndexCutoff N (Y + 1)),
        monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
          ((Y + 1 : ℕ) : ℝ)⁻¹ (Y + 1) (U + 1) := by
      apply Finset.sum_congr rfl
      intro m hm
      unfold monomialIntervalCount
      rw [Finset.sum_boole]
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hpY, hpU⟩, hphase⟩
        exact ⟨⟨by omega, by omega⟩, hphase⟩
      · rintro ⟨⟨hpY, hpU⟩, hphase⟩
        exact ⟨⟨by omega, by omega⟩, hphase⟩

/-- Fully expanded hyperbola-switch bound, ready for termwise interval
power discrepancy in the `p` variable. -/
theorem powerFloorGCD_primeWindow_prefixCount_le_swappedMonomialSum
    (α : ℝ) (Y U N : ℕ) :
    prefixCount (primeWindowEvent (powerFloorGCD α) Y U) N ≤
      ∑ m ∈ Finset.Ico 1 (multipleIndexCutoff N (Y + 1)),
        monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
          ((Y + 1 : ℕ) : ℝ)⁻¹ (Y + 1) (U + 1) := by
  exact (powerFloorGCD_primeWindow_prefixCount_le_swappedPrimeBox
    α Y U N).trans_eq (swappedPrimeBox_card_eq_sum_monomialIntervalCount
      α Y U N)

/-- Sum a family of pointwise local bounds over a small-prime window.  The
main reciprocal-square mass is collapsed to `1/D`. -/
theorem sum_local_prefixRatio_le_inv_add_remainder
    (ξ : ℕ → ℕ) (D U N : ℕ) (hD : D ≠ 0) (R : ℕ → ℝ)
    (hlocal : ∀ p ∈ primeWindow D U,
      prefixRatio (localDivisorEvent ξ p) N ≤ ((p : ℝ) ^ 2)⁻¹ + R p) :
    (∑ p ∈ primeWindow D U,
      prefixRatio (localDivisorEvent ξ p) N) ≤
      (D : ℝ)⁻¹ + ∑ p ∈ primeWindow D U, R p := by
  calc
    (∑ p ∈ primeWindow D U,
        prefixRatio (localDivisorEvent ξ p) N)
        ≤ ∑ p ∈ primeWindow D U, (((p : ℝ) ^ 2)⁻¹ + R p) := by
      exact Finset.sum_le_sum fun p hp ↦ hlocal p hp
    _ = (∑ p ∈ primeWindow D U, ((p : ℝ) ^ 2)⁻¹) +
          ∑ p ∈ primeWindow D U, R p := by
      rw [Finset.sum_add_distrib]
    _ ≤ (D : ℝ)⁻¹ + ∑ p ∈ primeWindow D U, R p := by
      gcongr
      exact sum_primeWindow_inv_sq_le_inv D U hD

/-- Integral-test estimate for the power sum that occurs after adding the
uniform local discrepancies. -/
lemma sum_range_succ_rpow_eta_sub_one_le
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (Y : ℕ) (hY : 1 ≤ Y) :
    (∑ j ∈ Finset.range Y, ((j + 1 : ℕ) : ℝ) ^ (η - 1)) ≤
      1 + ((Y : ℝ) ^ η - 1) / η := by
  let f : ℝ → ℝ := fun x ↦ x ^ (η - 1)
  have hf : AntitoneOn f (Set.Icc ((1 : ℕ) : ℝ) (Y : ℝ)) := by
    exact (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono
      (by
        intro x hx
        norm_num at hx ⊢
        exact zero_lt_one.trans_le hx.1)
  have htail := AntitoneOn.sum_le_integral_Ico (f := f) hY hf
  have hsum :
      (∑ j ∈ Finset.range Y, ((j + 1 : ℕ) : ℝ) ^ (η - 1)) =
        1 + ∑ j ∈ Finset.Ico 1 Y, ((j + 1 : ℕ) : ℝ) ^ (η - 1) := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Y ≠ 0)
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
    (∑ j ∈ Finset.Ico 1 Y, ((j + 1 : ℕ) : ℝ) ^ (η - 1))
        ≤ ∫ x in (1 : ℝ)..(Y : ℝ), x ^ (η - 1) := by
          simpa [f] using htail
    _ = ((Y : ℝ) ^ η - 1) / η := by
      rw [integral_rpow]
      · norm_num
      · left
        linarith

/-- The same power-sum estimate over an arbitrary subset of `[1,Y]`. -/
lemma sum_subset_Icc_rpow_eta_sub_one_le
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (s : Finset ℕ) (Y : ℕ)
    (hs : s ⊆ Finset.Icc 1 Y) (hY : 1 ≤ Y) :
    (∑ p ∈ s, (p : ℝ) ^ (η - 1)) ≤
      1 + ((Y : ℝ) ^ η - 1) / η := by
  calc
    (∑ p ∈ s, (p : ℝ) ^ (η - 1))
        ≤ ∑ p ∈ Finset.Icc 1 Y, (p : ℝ) ^ (η - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs
            (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = ∑ j ∈ Finset.range Y, ((j + 1 : ℕ) : ℝ) ^ (η - 1) := by
      symm
      apply Finset.sum_bij (fun j _ ↦ j + 1)
      · intro j hj
        exact Finset.mem_Icc.mpr
          ⟨by omega, by simpa using Finset.mem_range.mp hj⟩
      · intro i hi j hj hij
        omega
      · intro p hp
        have hpI := Finset.mem_Icc.mp hp
        exact ⟨p - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rfl
    _ ≤ 1 + ((Y : ℝ) ^ η - 1) / η :=
      sum_range_succ_rpow_eta_sub_one_le η hη0 hη1 Y hY

/-- The total normalized discrepancy error for primes up to `sqrt N` has a
uniform `N^(-η/2)` majorant. -/
lemma sum_sqrtWindow_localRemainder_le
    (D N : ℕ) (hN : 0 < N) (η C : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hC : 0 ≤ C) :
    (∑ p ∈ primeWindow D N.sqrt,
        C * ((2 : ℝ) * N / p) ^ (1 - η) / N) ≤
      C * (2 : ℝ) ^ (1 - η) * (1 + η⁻¹) *
        (N : ℝ) ^ (-(η / 2)) := by
  have hY : 1 ≤ N.sqrt := by
    exact Nat.sqrt_pos.2 hN
  have hs : primeWindow D N.sqrt ⊆ Finset.Icc 1 N.sqrt := by
    intro p hp
    have hp' := mem_primeWindow.mp hp
    exact Finset.mem_Icc.mpr ⟨hp'.1.one_le, hp'.2.2⟩
  have hsum := sum_subset_Icc_rpow_eta_sub_one_le
    η hη0 hη1 (primeWindow D N.sqrt) N.sqrt hs hY
  have hY0r : (0 : ℝ) ≤ N.sqrt := Nat.cast_nonneg _
  have hYpow1 : (1 : ℝ) ≤ (N.sqrt : ℝ) ^ η := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num)
      (show (1 : ℝ) ≤ N.sqrt by exact_mod_cast hY) hη0.le
  have hsum' : (∑ p ∈ primeWindow D N.sqrt, (p : ℝ) ^ (η - 1)) ≤
      (1 + η⁻¹) * (N.sqrt : ℝ) ^ η := by
    calc
      (∑ p ∈ primeWindow D N.sqrt, (p : ℝ) ^ (η - 1))
          ≤ 1 + ((N.sqrt : ℝ) ^ η - 1) / η := hsum
      _ ≤ (1 + η⁻¹) * (N.sqrt : ℝ) ^ η := by
        rw [div_eq_mul_inv]
        have hηinv : 0 ≤ η⁻¹ := inv_nonneg.mpr hη0.le
        nlinarith
  have hterm : ∀ p ∈ primeWindow D N.sqrt,
      C * ((2 : ℝ) * N / p) ^ (1 - η) / N =
        (C * ((2 : ℝ) * N) ^ (1 - η) / N) *
          (p : ℝ) ^ (η - 1) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by
      exact_mod_cast (mem_primeWindow.mp hp).1.pos
    have hpPow : ((p : ℝ) ^ (1 - η))⁻¹ = (p : ℝ) ^ (η - 1) := by
      rw [← Real.rpow_neg hp0.le]
      congr 1
      ring
    rw [Real.div_rpow (by positivity) hp0.le]
    simp only [div_eq_mul_inv, hpPow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hpref : 0 ≤ C * ((2 : ℝ) * N) ^ (1 - η) / N := by positivity
  calc
    (C * ((2 : ℝ) * N) ^ (1 - η) / N) *
          ∑ p ∈ primeWindow D N.sqrt, (p : ℝ) ^ (η - 1)
        ≤ (C * ((2 : ℝ) * N) ^ (1 - η) / N) *
            ((1 + η⁻¹) * (N.sqrt : ℝ) ^ η) :=
          mul_le_mul_of_nonneg_left hsum' hpref
    _ ≤ (C * ((2 : ℝ) * N) ^ (1 - η) / N) *
            ((1 + η⁻¹) * (N : ℝ) ^ (η / 2)) := by
      gcongr
      have hsqrt : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact_mod_cast (show N.sqrt ^ 2 ≤ N by
          simpa [pow_two] using Nat.sqrt_le N)
      calc
        (N.sqrt : ℝ) ^ η ≤ Real.sqrt (N : ℝ) ^ η :=
          Real.rpow_le_rpow hY0r hsqrt hη0.le
        _ = (N : ℝ) ^ (η / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1
          ring
    _ = C * (2 : ℝ) ^ (1 - η) * (1 + η⁻¹) *
          (N : ℝ) ^ (-(η / 2)) := by
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hNr.le]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      calc
        C * (2 ^ (1 - η) * (N : ℝ) ^ (1 - η)) * (N : ℝ) ^ (-(1 : ℝ)) *
              ((1 + η⁻¹) * (N : ℝ) ^ (η / 2)) =
            C * 2 ^ (1 - η) * (1 + η⁻¹) *
              (((N : ℝ) ^ (1 - η) * (N : ℝ) ^ (η / 2)) *
                (N : ℝ) ^ (-(1 : ℝ))) := by ring
        _ = C * 2 ^ (1 - η) * (1 + η⁻¹) *
              (N : ℝ) ^ (-(η / 2)) := by
          rw [← Real.rpow_add hNr, ← Real.rpow_add hNr]
          congr 2
          ring

/-- Small-prime square-root-range estimate obtained by summing the prefix
power saving. -/
theorem powerFloorGCD_smallPrime_sum_le
    (α : ℝ) (hα : 1 < α) (D N : ℕ) (hD : D ≠ 0) (hN : 0 < N)
    (η C : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hC : 0 ≤ C)
    (hdisc : MonomialPrefixPowerSaving α (α - 1) η C) :
    (∑ p ∈ primeWindow D N.sqrt,
        prefixRatio (localDivisorEvent (powerFloorGCD α) p) N) ≤
      (D : ℝ)⁻¹ +
        C * (2 : ℝ) ^ (1 - η) * (1 + η⁻¹) *
          (N : ℝ) ^ (-(η / 2)) := by
  let R : ℕ → ℝ := fun p ↦ C * ((2 : ℝ) * N / p) ^ (1 - η) / N
  have hlocal : ∀ p ∈ primeWindow D N.sqrt,
      prefixRatio (localDivisorEvent (powerFloorGCD α) p) N ≤
        ((p : ℝ) ^ 2)⁻¹ + R p := by
    intro p hp
    have hp' := mem_primeWindow.mp hp
    have hpSq : p ^ 2 ≤ N := calc
      p ^ 2 ≤ N.sqrt ^ 2 := Nat.pow_le_pow_left hp'.2.2 2
      _ ≤ N := by simpa [pow_two] using Nat.sqrt_le N
    exact powerFloorGCD_local_prefixRatio_le α hα p N hp'.1 hN hpSq
      η C hη0 hη1 hC hdisc
  calc
    (∑ p ∈ primeWindow D N.sqrt,
        prefixRatio (localDivisorEvent (powerFloorGCD α) p) N)
        ≤ (D : ℝ)⁻¹ + ∑ p ∈ primeWindow D N.sqrt, R p :=
          sum_local_prefixRatio_le_inv_add_remainder
            (powerFloorGCD α) D N.sqrt N hD R hlocal
    _ ≤ (D : ℝ)⁻¹ +
          C * (2 : ℝ) ^ (1 - η) * (1 + η⁻¹) *
            (N : ℝ) ^ (-(η / 2)) := by
      gcongr
      exact sum_sqrtWindow_localRemainder_le D N hN η C hη0 hη1 hC

/-- The small-prime hypothesis required by the abstract hyperbola assembly,
with the canonical cutoff `sqrt N`. -/
theorem powerFloorGCD_smallPrime_hyperbola_of_prefixPowerSaving
    (α : ℝ) (hα : 1 < α) (η C : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hC : 0 ≤ C) (hdisc : MonomialPrefixPowerSaving α (α - 1) η C) :
    ∀ ε > 0, ∃ D₀, ∀ D ≥ D₀,
      ∀ᶠ N : ℕ in atTop,
        (∑ p ∈ primeWindow D N.sqrt,
          prefixRatio (localDivisorEvent (powerFloorGCD α) p) N) < ε := by
  intro ε hε
  have hinv : Tendsto (fun D : ℕ ↦ (D : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinvE : ∀ᶠ D : ℕ in atTop, (D : ℝ)⁻¹ < ε / 2 :=
    hinv.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.1 hinvE
  refine ⟨max 1 D₀, fun D hD ↦ ?_⟩
  have hD1 : 1 ≤ D := (le_max_left 1 D₀).trans hD
  have hDinv : (D : ℝ)⁻¹ < ε / 2 :=
    hD₀ D ((le_max_right 1 D₀).trans hD)
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(η / 2))) atTop
      (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < η / 2)).comp
      tendsto_natCast_atTop_atTop
  have hmajor : Tendsto (fun N : ℕ ↦
      C * (2 : ℝ) ^ (1 - η) * (1 + η⁻¹) *
        (N : ℝ) ^ (-(η / 2))) atTop (nhds 0) := by
    simpa using hpow.const_mul
      (C * (2 : ℝ) ^ (1 - η) * (1 + η⁻¹))
  have hmajorE : ∀ᶠ N : ℕ in atTop,
      C * (2 : ℝ) ^ (1 - η) * (1 + η⁻¹) *
        (N : ℝ) ^ (-(η / 2)) < ε / 2 :=
    hmajor.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hmajorE, eventually_gt_atTop (0 : ℕ)] with N hmaj hN
  have hbound := powerFloorGCD_smallPrime_sum_le α hα D N
    (Nat.ne_of_gt hD1) hN η C hη0 hη1 hC hdisc
  exact hbound.trans_lt (by linarith)

/-- One dyadic large-prime block after the hyperbola switch.  If
`N ≤ (P+1)²`, interval power discrepancy for exponent `α-1` gives the
normalized bound `1/(P+1) + C(P+1)^(-η)`. -/
theorem powerFloorGCD_dyadicBlock_prefixRatio_le
    (α : ℝ) (hα : 1 < α) (P N : ℕ) (hP : 1 ≤ P) (hN : 0 < N)
    (hNP : N ≤ (P + 1) ^ 2) (η C : ℝ) (hC : 0 ≤ C)
    (hdisc : MonomialIntervalPowerSaving (α - 1) (α + 1) η C) :
    prefixRatio (primeWindowEvent (powerFloorGCD α) P (2 * P)) N ≤
      ((P + 1 : ℕ) : ℝ)⁻¹ + C * ((P + 1 : ℕ) : ℝ) ^ (-η) := by
  let K := multipleIndexCutoff N (P + 1)
  let B : ℝ := ((P + 1 : ℕ) : ℝ)⁻¹ * P +
    C * ((P + 1 : ℕ) : ℝ) ^ (1 - η)
  have hcountNat := powerFloorGCD_primeWindow_prefixCount_le_swappedMonomialSum
    α P (2 * P) N
  have hterm : ∀ m ∈ Finset.Ico 1 K,
      (monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
        ((P + 1 : ℕ) : ℝ)⁻¹ (P + 1) (2 * P + 1) : ℝ) ≤ B := by
    intro m hm
    have hmI := Finset.mem_Ico.mp hm
    have hmleq : m ≤ (N - 1) / (P + 1) := by
      change 1 ≤ m ∧ m < (N - 1) / (P + 1) + 1 at hmI
      omega
    have hqleP : (N - 1) / (P + 1) ≤ P + 1 := by
      have hqmul := Nat.div_mul_le_self (N - 1) (P + 1)
      have hcalc : (N - 1) / (P + 1) * (P + 1) ≤
          (P + 1) * (P + 1) := calc
        (N - 1) / (P + 1) * (P + 1) ≤ N - 1 := hqmul
        _ ≤ N := Nat.sub_le N 1
        _ ≤ (P + 1) ^ 2 := hNP
        _ = (P + 1) * (P + 1) := by ring
      exact Nat.le_of_mul_le_mul_right hcalc (by omega)
    have hmP : m ≤ P + 1 := hmleq.trans hqleP
    have hm0r : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hmI.1
    have hα0 : 0 ≤ α := by linarith
    have ha1 : 1 ≤ (m : ℝ) ^ α := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num) hm1r hα0
    have hpowBase : (m : ℝ) ^ α ≤ ((P + 1 : ℕ) : ℝ) ^ α :=
      Real.rpow_le_rpow hm0r (by exact_mod_cast hmP) hα0
    have hpowExp : ((P + 1 : ℕ) : ℝ) ^ α ≤
        ((P + 1 : ℕ) : ℝ) ^ (α + 1) := by
      exact Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ ((P + 1 : ℕ) : ℝ) by
          exact_mod_cast (show 1 ≤ P + 1 by omega)) (by linarith)
    have hb0 : 0 ≤ ((P + 1 : ℕ) : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hb1 : ((P + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀
        (show (1 : ℝ) ≤ ((P + 1 : ℕ) : ℝ) by
          exact_mod_cast (show 1 ≤ P + 1 by omega))
    have herr := hdisc (P + 1) (P + 1) (2 * P + 1)
      ((m : ℝ) ^ α) ((P + 1 : ℕ) : ℝ)⁻¹
      (by omega) (le_rfl) (by omega) (by omega) ha1
      (hpowBase.trans hpowExp) hb0 hb1
    have hupper : monomialIntervalError (α - 1) ((m : ℝ) ^ α)
        ((P + 1 : ℕ) : ℝ)⁻¹ (P + 1) (2 * P + 1) ≤
        C * ((P + 1 : ℕ) : ℝ) ^ (1 - η) :=
      (le_abs_self _).trans herr
    unfold monomialIntervalError at hupper
    have hlen : 2 * P + 1 - (P + 1) = P := by omega
    rw [hlen] at hupper
    change (monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
        ((P + 1 : ℕ) : ℝ)⁻¹ (P + 1) (2 * P + 1) : ℝ) ≤ B
    dsimp only [B]
    norm_num at hupper ⊢
    simpa [add_comm] using hupper
  have hsumReal :
      (∑ m ∈ Finset.Ico 1 K,
        monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
          ((P + 1 : ℕ) : ℝ)⁻¹ (P + 1) (2 * P + 1) : ℝ) ≤
        ((Finset.Ico 1 K).card : ℝ) * B := by
    calc
      (∑ m ∈ Finset.Ico 1 K,
          monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
            ((P + 1 : ℕ) : ℝ)⁻¹ (P + 1) (2 * P + 1) : ℝ)
          = ∑ m ∈ Finset.Ico 1 K,
              (monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
                ((P + 1 : ℕ) : ℝ)⁻¹ (P + 1) (2 * P + 1) : ℝ) := by norm_num
      _ ≤ ∑ _m ∈ Finset.Ico 1 K, B := Finset.sum_le_sum hterm
      _ = ((Finset.Ico 1 K).card : ℝ) * B := by simp
  have hcountReal :
      (prefixCount (primeWindowEvent (powerFloorGCD α) P (2 * P)) N : ℝ) ≤
        ((Finset.Ico 1 K).card : ℝ) * B := by
    have hcast : (prefixCount
        (primeWindowEvent (powerFloorGCD α) P (2 * P)) N : ℝ) ≤
        (∑ m ∈ Finset.Ico 1 K,
          monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
            ((P + 1 : ℕ) : ℝ)⁻¹ (P + 1) (2 * P + 1) : ℕ) := by
      exact_mod_cast hcountNat
    push_cast at hcast
    have hsumReal' :
        (∑ m ∈ Finset.Ico 1 K,
          (monomialIntervalCount (α - 1) ((m : ℝ) ^ α)
            ((P : ℝ) + 1)⁻¹ (P + 1) (2 * P + 1) : ℝ)) ≤
          ((Finset.Ico 1 K).card : ℝ) * B := by
      simpa only [Nat.cast_add, Nat.cast_one] using hsumReal
    exact hcast.trans hsumReal'
  have hcard : (Finset.Ico 1 K).card = (N - 1) / (P + 1) := by
    simp [K, multipleIndexCutoff]
  have hcardRatio : ((Finset.Ico 1 K).card : ℝ) / N ≤
      ((P + 1 : ℕ) : ℝ)⁻¹ := by
    rw [hcard]
    have hmul := Nat.div_mul_le_self (N - 1) (P + 1)
    have hmulN : ((N - 1) / (P + 1)) * (P + 1) ≤ N :=
      hmul.trans (Nat.sub_le N 1)
    apply (div_le_iff₀ (by exact_mod_cast hN)).mpr
    rw [mul_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀
      (show (0 : ℝ) < (P + 1 : ℕ) by positivity)).mpr
        (by exact_mod_cast hmulN)
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hBbound : B ≤ 1 + C * ((P + 1 : ℕ) : ℝ) ^ (1 - η) := by
    dsimp only [B]
    gcongr
    rw [inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr
      (by exact_mod_cast (show P ≤ P + 1 by omega))
  rw [prefixRatio]
  calc
    (prefixCount (primeWindowEvent (powerFloorGCD α) P (2 * P)) N : ℝ) / N
        ≤ (((Finset.Ico 1 K).card : ℝ) * B) / N :=
      div_le_div_of_nonneg_right hcountReal (by positivity)
    _ = (((Finset.Ico 1 K).card : ℝ) / N) * B := by ring
    _ ≤ ((P + 1 : ℕ) : ℝ)⁻¹ * B :=
      mul_le_mul_of_nonneg_right hcardRatio hB0
    _ ≤ ((P + 1 : ℕ) : ℝ)⁻¹ *
        (1 + C * ((P + 1 : ℕ) : ℝ) ^ (1 - η)) := by
      gcongr
    _ = ((P + 1 : ℕ) : ℝ)⁻¹ +
        C * ((P + 1 : ℕ) : ℝ) ^ (-η) := by
      have hbase : 0 < ((P + 1 : ℕ) : ℝ) := by positivity
      rw [show 1 - η = 1 + (-η) by ring, Real.rpow_add hbase,
        Real.rpow_one]
      field_simp

/-- Left endpoint of the dyadic block containing `p`, scaled so that every
block begins at or above the moving cutoff `Y`. -/
def scaledDyadicBase (Y p : ℕ) : ℕ :=
  Y * 2 ^ Nat.log 2 ((p - 1) / Y)

/-- Scaled dyadic blocks occupied by a finite set. -/
def scaledDyadicKeys (Y : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image (scaledDyadicBase Y)

/-- A point strictly above a positive cutoff lies in its scaled dyadic
block. -/
lemma mem_Ioc_scaledDyadicBase_two_mul
    {Y p : ℕ} (hY : 0 < Y) (hpY : Y < p) :
    p ∈ Finset.Ioc (scaledDyadicBase Y p) (2 * scaledDyadicBase Y p) := by
  let q := (p - 1) / Y
  have hYle : Y ≤ p - 1 := by omega
  have hq0 : 0 < q := Nat.div_pos hYle hY
  have hbase_le : 2 ^ Nat.log 2 q ≤ q :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt hq0)
  have hq_lt : q < 2 ^ (Nat.log 2 q).succ :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two q
  have hq_succ : q + 1 ≤ 2 * 2 ^ Nat.log 2 q := by
    rw [pow_succ] at hq_lt
    omega
  have hYq : Y * q ≤ p - 1 := by
    simpa [q, Nat.mul_comm] using Nat.div_mul_le_self (p - 1) Y
  have hp_lt : p - 1 < (q + 1) * Y := by
    exact (Nat.div_lt_iff_lt_mul hY).mp (Nat.lt_succ_self q)
  rw [Finset.mem_Ioc]
  constructor
  · dsimp only [scaledDyadicBase]
    change Y * 2 ^ Nat.log 2 q < p
    have : Y * 2 ^ Nat.log 2 q ≤ p - 1 :=
      (Nat.mul_le_mul_left Y hbase_le).trans hYq
    omega
  · dsimp only [scaledDyadicBase]
    change p ≤ 2 * (Y * 2 ^ Nat.log 2 q)
    have hp_le : p ≤ (q + 1) * Y := by omega
    calc
      p ≤ (q + 1) * Y := hp_le
      _ ≤ (2 * 2 ^ Nat.log 2 q) * Y := Nat.mul_le_mul_right Y hq_succ
      _ = 2 * (Y * 2 ^ Nat.log 2 q) := by ring

/-- A set below `U` occupies at most `1+log₂(U-1)` scaled dyadic blocks. -/
lemma card_scaledDyadicKeys_le_log
    (Y : ℕ) {s : Finset ℕ} {U : ℕ} (hU : ∀ p ∈ s, p ≤ U) :
    (scaledDyadicKeys Y s).card ≤ Nat.log 2 (U - 1) + 1 := by
  classical
  let exponents : Finset ℕ :=
    s.image (fun p ↦ Nat.log 2 ((p - 1) / Y))
  have hkeys : scaledDyadicKeys Y s =
      exponents.image (fun j ↦ Y * 2 ^ j) := by
    ext P
    simp only [scaledDyadicKeys, scaledDyadicBase, exponents, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Nat.log 2 ((p - 1) / Y), ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨j, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hexponents : exponents ⊆ Finset.range (Nat.log 2 (U - 1) + 1) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]
    have hsub : p - 1 ≤ U - 1 := Nat.sub_le_sub_right (hU p hp) 1
    have hdiv : (p - 1) / Y ≤ U - 1 :=
      (Nat.div_le_self _ _).trans hsub
    exact Nat.lt_succ_of_le (Nat.log_mono_right hdiv)
  calc
    (scaledDyadicKeys Y s).card =
        (exponents.image (fun j ↦ Y * 2 ^ j)).card := by rw [hkeys]
    _ ≤ exponents.card := Finset.card_image_le
    _ ≤ (Finset.range (Nat.log 2 (U - 1) + 1)).card :=
      Finset.card_le_card hexponents
    _ = Nat.log 2 (U - 1) + 1 := Finset.card_range _

/-- Union bound after the scaled dyadic decomposition of a prime window. -/
theorem prefixRatio_primeWindowEvent_le_sum_scaledDyadic
    (ξ : ℕ → ℕ) (Y U N : ℕ) (hY : 0 < Y) :
    prefixRatio (primeWindowEvent ξ Y U) N ≤
      ∑ P ∈ scaledDyadicKeys Y (primeWindow Y U),
        prefixRatio (primeWindowEvent ξ P (2 * P)) N := by
  classical
  unfold prefixRatio prefixCount
  let keys := scaledDyadicKeys Y (primeWindow Y U)
  let A := (Finset.range N).filter (primeWindowEvent ξ Y U)
  let B : ℕ → Finset ℕ := fun P ↦
    (Finset.range N).filter (primeWindowEvent ξ P (2 * P))
  have hsub : A ⊆ keys.biUnion B := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    rcases hn'.2 with ⟨hn0, p, hp, hpY, hpU, hpdvd⟩
    have hpwin : p ∈ primeWindow Y U :=
      mem_primeWindow.mpr ⟨hp, hpY, hpU⟩
    let P := scaledDyadicBase Y p
    have hPkey : P ∈ keys := by
      exact Finset.mem_image.mpr ⟨p, hpwin, rfl⟩
    have hpblock := Finset.mem_Ioc.mp
      (mem_Ioc_scaledDyadicBase_two_mul hY hpY)
    refine Finset.mem_biUnion.mpr ⟨P, hPkey, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨hn'.1, ⟨hn0, p, hp, hpblock.1, hpblock.2, hpdvd⟩⟩
  have hcard : A.card ≤ ∑ P ∈ keys, (B P).card := calc
    A.card ≤ (keys.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ P ∈ keys, (B P).card := Finset.card_biUnion_le
  have hreal : (A.card : ℝ) ≤ ∑ P ∈ keys, ((B P).card : ℝ) := by
    exact_mod_cast hcard
  calc
    (A.card : ℝ) / N ≤ (∑ P ∈ keys, ((B P).card : ℝ)) / N :=
      div_le_div_of_nonneg_right hreal (Nat.cast_nonneg N)
    _ = ∑ P ∈ keys, ((B P).card : ℝ) / N := by rw [Finset.sum_div]

/-- Quantitative high-prime estimate after scaled dyadic decomposition. -/
theorem powerFloorGCD_largePrime_sqrt_prefixRatio_le
    (α : ℝ) (hα : 1 < α) (N : ℕ) (hN : 0 < N)
    (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (hdisc : MonomialIntervalPowerSaving (α - 1) (α + 1) η C) :
    prefixRatio (primeWindowEvent (powerFloorGCD α) N.sqrt N) N ≤
      (Nat.log 2 (N - 1) + 1 : ℕ) *
        (((N.sqrt + 1 : ℕ) : ℝ)⁻¹ +
          C * ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)) := by
  let keys := scaledDyadicKeys N.sqrt (primeWindow N.sqrt N)
  have hY : 0 < N.sqrt := Nat.sqrt_pos.2 hN
  have hcover := prefixRatio_primeWindowEvent_le_sum_scaledDyadic
    (powerFloorGCD α) N.sqrt N N hY
  have hkey : ∀ P ∈ keys, N.sqrt ≤ P := by
    intro P hP
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
    dsimp only [scaledDyadicBase]
    simpa using Nat.le_mul_of_pos_right N.sqrt
      (by positivity : 0 < 2 ^ Nat.log 2 ((p - 1) / N.sqrt))
  have hterm : ∀ P ∈ keys,
      prefixRatio (primeWindowEvent (powerFloorGCD α) P (2 * P)) N ≤
        (((N.sqrt + 1 : ℕ) : ℝ)⁻¹ +
          C * ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)) := by
    intro P hPmem
    have hYP := hkey P hPmem
    have hP1 : 1 ≤ P := hY.trans_le hYP
    have hNP : N ≤ (P + 1) ^ 2 := by
      have hsqrt := Nat.lt_succ_sqrt' N
      have hs : N.sqrt + 1 ≤ P + 1 := Nat.add_le_add_right hYP 1
      exact hsqrt.le.trans (Nat.pow_le_pow_left hs 2)
    have hblock := powerFloorGCD_dyadicBlock_prefixRatio_le
      α hα P N hP1 hN hNP η C hC hdisc
    have hbase : ((N.sqrt + 1 : ℕ) : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hYP 1
    have hinv : ((P + 1 : ℕ) : ℝ)⁻¹ ≤ ((N.sqrt + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hbase
    have hrpow : ((P + 1 : ℕ) : ℝ) ^ (-η) ≤
        ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η) := by
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    exact hblock.trans (add_le_add hinv (mul_le_mul_of_nonneg_left hrpow hC))
  have hsum :
      (∑ P ∈ keys,
        prefixRatio (primeWindowEvent (powerFloorGCD α) P (2 * P)) N) ≤
        (keys.card : ℝ) *
          (((N.sqrt + 1 : ℕ) : ℝ)⁻¹ +
            C * ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)) := by
    calc
      (∑ P ∈ keys,
          prefixRatio (primeWindowEvent (powerFloorGCD α) P (2 * P)) N)
          ≤ ∑ _P ∈ keys,
              (((N.sqrt + 1 : ℕ) : ℝ)⁻¹ +
                C * ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)) :=
            Finset.sum_le_sum hterm
      _ = (keys.card : ℝ) *
            (((N.sqrt + 1 : ℕ) : ℝ)⁻¹ +
              C * ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
  have hcardNat : keys.card ≤ Nat.log 2 (N - 1) + 1 := by
    apply card_scaledDyadicKeys_le_log N.sqrt
    intro p hp
    exact (mem_primeWindow.mp hp).2.2
  have hcard : (keys.card : ℝ) ≤ (Nat.log 2 (N - 1) + 1 : ℕ) := by
    exact_mod_cast hcardNat
  have hfactor0 : 0 ≤ (((N.sqrt + 1 : ℕ) : ℝ)⁻¹ +
      C * ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)) := by positivity
  exact hcover.trans (hsum.trans (mul_le_mul_of_nonneg_right hcard hfactor0))

/-- A logarithmic number of square-root-scale dyadic blocks times any fixed
negative power of their left endpoint tends to zero. -/
lemma tendsto_natLog_mul_sqrtSucc_rpow_neg
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦
      (Nat.log 2 (N - 1) + 1 : ℕ) *
        (((N.sqrt + 1 : ℕ) : ℝ) ^ (-η))) atTop (nhds 0) := by
  let δ : ℝ := η / 4
  let K : ℝ := (δ * Real.log 2)⁻¹ + 1
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : Tendsto (fun N : ℕ ↦ K * (N : ℝ) ^ (-δ)) atTop
      (nhds 0) := by
    have := (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa using this.const_mul K
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun N ↦ by positivity
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNm1 : 0 < N - 1 := by omega
    have hNm1N : (N - 1 : ℕ) ≤ N := Nat.sub_le N 1
    have hlogMono : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
      exact Real.log_le_log (by positivity) (by exact_mod_cast hNm1N)
    have hnatlog : (Nat.log 2 (N - 1) : ℝ) ≤
        Real.log (N : ℝ) / Real.log 2 := by
      calc
        (Nat.log 2 (N - 1) : ℝ) ≤
            Real.logb (2 : ℝ) (((N - 1 : ℕ) : ℝ)) :=
          Real.natLog_le_logb (N - 1) 2
        _ = Real.log ((N - 1 : ℕ) : ℝ) / Real.log 2 := by rw [Real.logb]
        _ ≤ Real.log (N : ℝ) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogMono hlog2.le
    have hlogPow := Real.log_natCast_le_rpow_div N hδ
    have hnatlogPow : (Nat.log 2 (N - 1) : ℝ) ≤
        (δ * Real.log 2)⁻¹ * (N : ℝ) ^ δ := by
      calc
        (Nat.log 2 (N - 1) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := hnatlog
        _ ≤ ((N : ℝ) ^ δ / δ) / Real.log 2 := by
          gcongr
        _ = (δ * Real.log 2)⁻¹ * (N : ℝ) ^ δ := by field_simp
    have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num)
        (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)) hδ.le
    have hcount : ((Nat.log 2 (N - 1) + 1 : ℕ) : ℝ) ≤
        K * (N : ℝ) ^ δ := by
      push_cast
      dsimp only [K]
      nlinarith [mul_nonneg (inv_nonneg.mpr
        (mul_nonneg hδ.le hlog2.le))
          (Real.rpow_nonneg (Nat.cast_nonneg N) δ)]
    have hsqrt : Real.sqrt (N : ℝ) ≤ ((N.sqrt + 1 : ℕ) : ℝ) :=
      by simpa only [Nat.cast_add, Nat.cast_one] using
        (Real.real_sqrt_lt_nat_sqrt_succ (a := N)).le
    have hsqrt0 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hrpow : (((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)) ≤
        (N : ℝ) ^ (-(η / 2)) := by
      calc
        (((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)) ≤
            Real.sqrt (N : ℝ) ^ (-η) :=
          Real.rpow_le_rpow_of_nonpos hsqrt0 hsqrt (by linarith)
        _ = (N : ℝ) ^ (-(η / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1
          ring
    have hleft0 : 0 ≤ ((Nat.log 2 (N - 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpref0 : 0 ≤ K * (N : ℝ) ^ δ :=
      mul_nonneg hK0 (Real.rpow_nonneg (Nat.cast_nonneg N) δ)
    calc
      ((Nat.log 2 (N - 1) + 1 : ℕ) : ℝ) *
            ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η)
          ≤ (K * (N : ℝ) ^ δ) * (N : ℝ) ^ (-(η / 2)) := by
            exact mul_le_mul hcount hrpow
              (Real.rpow_nonneg (by positivity) _) hpref0
      _ = K * (N : ℝ) ^ (-δ) := by
        have hNr : (0 : ℝ) < N := by positivity
        rw [mul_assoc, ← Real.rpow_add hNr]
        congr 2
        dsimp only [δ]
        ring
  · exact hpow

/-- The high-prime square-root tail tends to zero under interval power
saving for the switched monomial. -/
theorem powerFloorGCD_largePrime_sqrt_tendsto_of_intervalPowerSaving
    (α : ℝ) (hα : 1 < α) (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (hdisc : MonomialIntervalPowerSaving (α - 1) (α + 1) η C) :
    Tendsto (fun N ↦ prefixRatio
      (primeWindowEvent (powerFloorGCD α) N.sqrt N) N)
      atTop (nhds 0) := by
  have hone := tendsto_natLog_mul_sqrtSucc_rpow_neg 1 (by norm_num)
  have heta := tendsto_natLog_mul_sqrtSucc_rpow_neg η hη
  have hmajor : Tendsto (fun N : ℕ ↦
      (Nat.log 2 (N - 1) + 1 : ℕ) *
        (((N.sqrt + 1 : ℕ) : ℝ)⁻¹ +
          C * ((N.sqrt + 1 : ℕ) : ℝ) ^ (-η))) atTop (nhds 0) := by
    have hscaled := heta.const_mul C
    convert hone.add hscaled using 1
    · funext N
      rw [Real.rpow_neg_one]
      ring
    · simp
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun N ↦ by
      unfold prefixRatio
      positivity
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact powerFloorGCD_largePrime_sqrt_prefixRatio_le
      α hα N hN η C hη hC hdisc
  · exact hmajor

/-- Split a prime-window event at an arbitrary hyperbola cutoff. -/
lemma primeWindowEvent_subset_split (ξ : ℕ → ℕ) (D Y U : ℕ) :
    {n | primeWindowEvent ξ D U n} ⊆
      {n | primeWindowEvent ξ D Y n} ∪
        {n | primeWindowEvent ξ Y U n} := by
  rintro n ⟨hn, p, hp, hDp, hpU, hpdvd⟩
  by_cases hpY : p ≤ Y
  · exact Or.inl ⟨hn, p, hp, hDp, hpY, hpdvd⟩
  · exact Or.inr ⟨hn, p, hp, lt_of_not_ge hpY, hpU, hpdvd⟩

/-- Cardinal form of the hyperbola split. -/
theorem prefixCount_primeWindowEvent_le_split (ξ : ℕ → ℕ)
    (D Y U N : ℕ) :
    prefixCount (primeWindowEvent ξ D U) N ≤
      prefixCount (primeWindowEvent ξ D Y) N +
        prefixCount (primeWindowEvent ξ Y U) N := by
  classical
  unfold prefixCount
  let A := (Finset.range N).filter (primeWindowEvent ξ D U)
  let B := (Finset.range N).filter (primeWindowEvent ξ D Y)
  let C := (Finset.range N).filter (primeWindowEvent ξ Y U)
  have hsub : A ⊆ B ∪ C := by
    intro n hnA
    simp only [A, Finset.mem_filter] at hnA
    rcases primeWindowEvent_subset_split ξ D Y U hnA.2 with hnB | hnC
    · change primeWindowEvent ξ D Y n at hnB
      exact Finset.mem_union_left C (by simp [B, hnA.1, hnB])
    · change primeWindowEvent ξ Y U n at hnC
      exact Finset.mem_union_right B (by simp [C, hnA.1, hnC])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le B C)

/-- Ratio form of the hyperbola split. -/
theorem prefixRatio_primeWindowEvent_le_split (ξ : ℕ → ℕ)
    (D Y U N : ℕ) :
    prefixRatio (primeWindowEvent ξ D U) N ≤
      prefixRatio (primeWindowEvent ξ D Y) N +
        prefixRatio (primeWindowEvent ξ Y U) N := by
  rw [prefixRatio, prefixRatio, prefixRatio]
  have hnat := prefixCount_primeWindowEvent_le_split ξ D Y U N
  have hreal : (prefixCount (primeWindowEvent ξ D U) N : ℝ) ≤
      (prefixCount (primeWindowEvent ξ D Y) N : ℝ) +
        prefixCount (primeWindowEvent ξ Y U) N := by
    exact_mod_cast hnat
  calc
    (prefixCount (primeWindowEvent ξ D U) N : ℝ) / N
        ≤ ((prefixCount (primeWindowEvent ξ D Y) N : ℝ) +
          prefixCount (primeWindowEvent ξ Y U) N) / N :=
      div_le_div_of_nonneg_right hreal (Nat.cast_nonneg N)
    _ = (prefixCount (primeWindowEvent ξ D Y) N : ℝ) / N +
          (prefixCount (primeWindowEvent ξ Y U) N : ℝ) / N := by ring

/-- Abstract hyperbola-tail assembly.  The first input controls the sum of
local divisor counts below `Y N`; the second controls all witnesses above
`Y N`.  This is the exact interface delivered by the two applications of
uniform monomial discrepancy in the superlinear proof. -/
theorem largePrime_tail_of_hyperbola_bounds
    (ξ : ℕ → ℕ) (hξ : ∀ n, ξ n ∣ n) (Y : ℕ → ℕ)
    (hsmall : ∀ ε > 0, ∃ D₀, ∀ D ≥ D₀,
      ∀ᶠ N : ℕ in atTop,
        (∑ p ∈ primeWindow D (Y N),
          prefixRatio (localDivisorEvent ξ p) N) < ε)
    (hlarge : Tendsto
      (fun N ↦ prefixRatio (primeWindowEvent ξ (Y N) N) N)
      atTop (nhds 0)) :
    ∀ ε > 0, ∃ D₀, ∀ D ≥ D₀,
      ∀ᶠ N : ℕ in atTop, prefixRatio (largePrimeEvent ξ D) N < ε := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨D₀, hD₀⟩ := hsmall (ε / 2) hhalf
  refine ⟨D₀, fun D hD ↦ ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop,
      prefixRatio (primeWindowEvent ξ (Y N) N) N < ε / 2 := by
    exact hlarge.eventually (Iio_mem_nhds hhalf)
  filter_upwards [hD₀ D hD, hL] with N hS hL
  have hfinite : prefixRatio (largePrimeEvent ξ D) N =
      prefixRatio (primeWindowEvent ξ D N) N := by
    unfold prefixRatio prefixCount
    rw [filter_largePrimeEvent_eq_filter_primeWindowEvent ξ hξ D N]
  rw [hfinite]
  calc
    prefixRatio (primeWindowEvent ξ D N) N
        ≤ prefixRatio (primeWindowEvent ξ D (Y N)) N +
            prefixRatio (primeWindowEvent ξ (Y N) N) N :=
      prefixRatio_primeWindowEvent_le_split ξ D (Y N) N N
    _ ≤ (∑ p ∈ primeWindow D (Y N),
          prefixRatio (localDivisorEvent ξ p) N) +
            prefixRatio (primeWindowEvent ξ (Y N) N) N := by
      gcongr
      exact prefixRatio_primeWindowEvent_le_sum_local ξ D (Y N) N
    _ < ε := by linarith

/-- The final superlinear sieve assembly once the fixed-divisor
equidistribution and the two hyperbola estimates have been proved by the
monomial-discrepancy module. -/
theorem superlinear_exactOne_tendsto_of_discrepancy_inputs
    (α : ℝ)
    (hlocal : ∀ d, 0 < d →
      Tendsto (prefixRatio (localDivisorEvent (powerFloorGCD α) d)) atTop
        (nhds ((d : ℝ)⁻¹ ^ 2)))
    (Y : ℕ → ℕ)
    (hsmall : ∀ ε > 0, ∃ D₀, ∀ D ≥ D₀,
      ∀ᶠ N : ℕ in atTop,
        (∑ p ∈ primeWindow D (Y N),
          prefixRatio (localDivisorEvent (powerFloorGCD α) p) N) < ε)
    (hlarge : Tendsto
      (fun N ↦ prefixRatio
        (primeWindowEvent (powerFloorGCD α) (Y N) N) N)
      atTop (nhds 0)) :
    Tendsto (prefixRatio (exactOneEvent (powerFloorGCD α))) atTop
      (nhds (6 / Real.pi ^ 2)) := by
  apply exactOne_tendsto_of_localDivisor_and_largePrime (powerFloorGCD α) hlocal
  exact largePrime_tail_of_hyperbola_bounds (powerFloorGCD α)
    (powerFloorGCD_dvd_index α) Y hsmall hlarge

/-- Complete superlinear sieve theorem from the two uniform monomial
power-saving inputs.  Prefix discrepancy for exponent `α` controls local
divisors up to `sqrt N`; interval discrepancy for exponent `α-1` controls
the hyperbola-switched dyadic blocks above `sqrt N`. -/
theorem superlinear_exactOne_tendsto_of_powerSaving
    (α : ℝ) (hα : 1 < α)
    (η₁ C₁ : ℝ) (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1) (hC₁ : 0 ≤ C₁)
    (hprefix : MonomialPrefixPowerSaving α (α - 1) η₁ C₁)
    (η₂ C₂ : ℝ) (hη₂ : 0 < η₂) (hC₂ : 0 ≤ C₂)
    (hinterval : MonomialIntervalPowerSaving (α - 1) (α + 1) η₂ C₂) :
    Tendsto (prefixRatio (exactOneEvent (powerFloorGCD α))) atTop
      (nhds (6 / Real.pi ^ 2)) := by
  apply superlinear_exactOne_tendsto_of_discrepancy_inputs α
    (Y := fun N ↦ N.sqrt)
  · intro d hd
    exact powerFloorGCD_local_tendsto_of_monomialPrefixPowerSaving
      α hα d hd η₁ C₁ hη₁0 hC₁ hprefix
  · exact powerFloorGCD_smallPrime_hyperbola_of_prefixPowerSaving
      α hα η₁ C₁ hη₁0 hη₁1 hC₁ hprefix
  · exact powerFloorGCD_largePrime_sqrt_tendsto_of_intervalPowerSaving
      α hα η₂ C₂ hη₂ hC₂ hinterval

end

end

/-! ### Upstream module `ErdosProblems/Erdos48/PrimeChains.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prime-chain combinatorics for Erdős 48

The analytic Ford--Konyagin--Luca estimate counts the finite target set
defined here.  This file records the order and closure facts independently
of that estimate.
-/

namespace Erdos48

/-! ## A finite-state contraction lemma

The Ford--Konyagin--Luca proof encodes links in a prime chain by a
nonnegative matrix indexed by reduced residue classes.  The source uses the
maximum row sum rather than Perron--Frobenius theory.  The following generic
recursion is that argument, separated from the arithmetic evaluation of the
row sum. -/

/-! ## The sifted link matrix -/

/-! ## Splitting a p-series into small-prime and rough parts -/

/-! ## Uniform contraction of the sifted link matrix -/

/-! ## Expanding matrix powers into labelled multiplier paths -/

end Erdos48

end

/-! ### Upstream module `ErdosProblems/Erdos48/BadRootMass.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Reciprocal mass of prefix-sparse bad roots

FLP's few-bad-moduli lemma is uniform in the upper endpoint.  This file
turns that prefix cardinal estimate into the reciprocal and weighted masses
consumed by the prime-chain closure theorem.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10WeightedChebyshev.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The weighted Chebyshev estimate in GS Lemma 2.4

The second secondary term is estimated by summing its distinguished
generalized-Mangoldt variable first.  This file records the exact elementary
input: uniformly for `0 ≤ alpha ≤ 1/2`, the partial sum of
`Λ(n) n⁻ᵅ` is `O(K^(1-α))`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Pretentious.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite pretentious distances

This file defines the finite squared pretentious distance

`sum_{p ≤ x} (1 - Re (f(p) * conj (g(p)))) / p`

and the Dirichlet--Archimedean twist occurring in Tao's logarithmically averaged Elliott
theorem.  The definitions are deliberately finite: no convergence theorem is needed to state
the non-asymptotic Elliott estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogElliott.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The finitary logarithmically averaged Elliott statement

This file records the exact, fully quantified non-asymptotic proposition used in Tao's proof of
the Erdős discrepancy theorem.  It is a `Prop`, not an assumed theorem: the subsequent analytic
development is responsible for proving it.

We also develop the elementary finite infrastructure around logarithmic windows.  The window is
represented without rounding ambiguity by `X < W * n`, which for `W > 0` is equivalent to
`X / W < n`.
-/

namespace Erdos67

noncomputable section

/-! ## Logarithmic windows and correlations -/

/-! ## Finite logarithmic probability weights -/

/-! ## Pointwise shift and dilation comparison -/

/-! ## Exact theorem statements -/

end

end Erdos67

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Sobolev.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

open _root_.Real _root_.Complex _root_.MeasureTheory _root_.Filter _root_.Topology BoundedContinuousFunction SchwartzMap  BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

end W1

namespace W21

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

end W21

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Fourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Defs.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

end

/-! ### Upstream module `PrimeNumberTheoremAnd/SmoothExistence.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Wiener.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

set_option lang.lemmaCmd true
set_option backward.isDefEq.respectTransparency false

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open _root_.Real BigOperators _root_.ArithmeticFunction _root_.MeasureTheory _root_.Filter _root_.Set FourierTransform LSeries
  Asymptotics SchwartzMap
variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

attribute [fun_prop] Real.continuous_fourierChar

@[continuity]
lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩

set_option backward.isDefEq.respectTransparency false in
@[continuity, fun_prop] lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Consequences.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRT.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The modulated short-interval input of Matomäki--Radziwiłł--Tao

This file isolates the one deep short-interval estimate used in Tao's proof of the
logarithmically averaged Elliott theorem.  The estimate itself is recorded below as the
proposition `MRTModulatedShortIntervalInput`; it is a proposition to be proved, not an assumed
declaration.  Everything after its statement is unconditional finite infrastructure used in the
published proof: typical-factorisation sets, the corrected Ramaré identity, and its bilinear and
Dirichlet-polynomial expansions.

The correction in the denominator of Ramaré's identity is important.  If `n = p * m`, then the
number of primes from the selected block dividing `n` is

`1_{p ∤ m} + #{q in the block : q ∣ m}`,

not always `1 + #{q : q ∣ m}`.
-/

namespace Erdos67

noncomputable section

/-! ## The exact finite input used by logarithmic Elliott -/

/-! ## Typical factorisations -/

/-! ## The corrected Ramaré identity -/

/-! ## Dirichlet-polynomial form -/

/-! ## Bridges to the existing sieve and PNT libraries -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/FourierReduction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The finite Fourier reduction in Tao's proof of the Erdős discrepancy theorem

This file proves the vector-valued finite Fourier identities used in Section 2 of Tao's
proof.  We deliberately index Fourier coefficients by the full Pontryagin dual
`AddChar G ℂ`; this avoids choosing coordinates or a noncanonical self-duality of the finite
abelian group `G`.

The transform is left unnormalised.  Thus, if `F : G → E` takes values on the unit sphere and
`N = Fintype.card G`, the quantities `‖rawCoeff F ψ‖² / N²` are probability weights.  The last
theorem below is exactly the spectral identity needed to turn an average of translated vector
sums into the second moment of a random character sum.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/FiniteFourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Normalized finite Fourier transform for the Erdős discrepancy proof

This file packages the finite Fourier calculation in the normalization used in Tao's Section 2.
The results hold for every finite abelian group and are specialized at the end to `(ZMod M)^r`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRTMajorArc.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Major arcs and the Matomäki--Radziwiłł mean-square boundary

This file records source-near finite infrastructure for the major-arc part of the
Matomäki--Radziwiłł--Tao short-interval estimate.  There are three layers.

* `ScaledRationalApproximation` and `RationalApproximation` give an interface to Mathlib's
  Dirichlet approximation theorem with an integral numerator and a positive natural
  denominator.
* periodic weights on `ZMod q` are expanded exactly into additive characters.  In particular,
  a rational additive phase is a periodic weight of this kind.
* `MRComplexNonpretentiousMeanSquareInput` is the exact discrete complex mean-square theorem
  which the analytic part must prove.  Its quantitative nonpretentiousness hypothesis is
  essential: the unrestricted complex statement is false for `f(n)=n^{it}`.  It is a
  proposition, not an assumption or declaration.  The final lemmas show unconditionally how a
  proof of this proposition supplies the required first-moment bound.

All sums are finite.  Thus the only non-elementary dependency boundary in this file is the
explicit proposition `MRComplexNonpretentiousMeanSquareInput`.
-/

namespace Erdos67

noncomputable section

/-! ## Rational approximation -/

/-! ## Rational phases and exact additive-character decomposition -/

/-! ## Finite `L²` to `L¹` inequalities -/

/-! ## The Matomäki--Radziwiłł dependency boundary -/

end

end Erdos67

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert/Basic.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

namespace CosecantHilbert

/-! The matrix and row conventions below are those of equations (3.1)--(3.9):
`K r s = csc (pi (x r - x s))` off the diagonal and `H = I • K`.
-/

/-! Exposing this finite reindexing lemma keeps all erase conventions explicit
for the source-cancellation module; no diagonal term is hidden by notation.
-/
end CosecantHilbert

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert/FiniteExpansion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite Montgomery--Vaughan expansion

This file formalizes the finite square expansion through equation (3.5) and states the
trigonometric identity (3.6) used in Montgomery--Vaughan's sharp cosecant Hilbert inequality.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert/FiniteCancellation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite Montgomery--Vaughan cancellation

This file formalizes the `S_3`, `S_4`, and `S_5` cancellation in equations (3.7)--(3.9) of
Montgomery--Vaughan's proof of the sharp cosecant Hilbert inequality.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert/Spectral.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard.CosecantHilbert

/-! This file contains the finite-dimensional spectral reduction behind
Montgomery--Vaughan (3.1).  The remaining eigenvalue estimate is supplied by
the separately audited pointwise and circle-packing modules (SEM-447).
-/

/-! This bridge exposes the exact hypothesis consumed by the later
Montgomery--Vaughan cancellation proof, without asserting an analytic bound. -/
end BoundedGaps.Maynard.CosecantHilbert

end
end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert/EigenvectorCancellation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert/TrigonometricIdentity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The separated Montgomery--Vaughan trigonometric identity

This file derives every off-diagonal non-pole fact from positive circle
separation and proves equation (3.6) on real frequency lifts. See SEM-447.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CircleReciprocalSquarePacking.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Reciprocal-square packing on the unit circle

This file independently proves the strict packing estimate used on printed
p. 80 of MontgomeryVaughanHilbert1974. Centered representatives split the
off-diagonal points into two half-circles, and an injective binning compares
each side with the Basel series. See SEM-446.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantPointwise.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The pointwise Montgomery--Vaughan cosecant majorant

This file proves the finite-valued content of Lemma 1 of
MontgomeryVaughanHilbert1974, Section 2, p. 76.
The argument uses a fresh calculus proof of the required quartic cosine
bound and keeps the formal finite-valued non-pole restriction explicit. See SEM-445.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert/AnalyticEstimate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The coefficient-one analytic estimate

This file combines the SEM-445 pointwise majorant with the SEM-446 circle
packing theorem. The factors `3 / pi^2` and `pi^2 / 3` cancel exactly, closing
the normalized eigenvalue estimate in MontgomeryVaughanHilbert1974, p. 80.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Montgomery--Vaughan's coefficient-one cosecant Hilbert inequality

This file exposes Theorem 1, equation (1.2), from
MontgomeryVaughanHilbert1974, printed p. 73 and proved on pp. 79--80. The
kernel uses chosen real lifts; circle points occur only in the spacing
hypothesis. See SEM-447.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRMeanSquareProof.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The Matomäki--Radziwiłł mean-square proof

This file begins the unconditional proof of
`MRComplexNonpretentiousMeanSquareInput`.  The first step is the exact finite autocorrelation
expansion of the uncentered short-interval second moment, together with the twist-distance
identity which transfers the global MRT hypothesis to every bounded-conductor Dirichlet
twist.  Keeping these identities explicit isolates the finite layer from the remaining
Dirichlet-polynomial estimates.
-/

namespace Erdos67

noncomputable section

/-! ## Finite logarithmic Dirichlet polynomials -/

/-! ## The continuous Dirichlet-polynomial mean-value bound -/

/-! ## Pretentious distance under Dirichlet twists -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszBands.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prime-band and finite mean-square helpers for the cheap Halasz argument

The cheap proof of Halasz's theorem splits every integer into factors whose
prime factors lie in disjoint bands.  This file records that splitting at the
level of `Nat.factorization`; in particular it does not appeal to a
factorisation choice or to unique choice.

It also packages the finite logarithmic-polynomial mean-square estimate in
the weighted form used for a truncated Dirichlet series.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszOrdinaryBands.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prime-band convolution for ordinary multiplicative coefficients

The cheap Halász decomposition does not require complete
multiplicativity: factors supported on complementary prime bands are
coprime.  This module upgrades the existing canonical band algebra to the
exact coefficient class occurring in the complex MR theorem.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Statement.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Bombieri--Vinogradov statement surface

This Mathlib-only file is the independent trust surface for Packet D. It
formalizes Maynard2013v3, equation `eq:LevelOfDistribution` (source lines
56--60), at natural endpoints. The final definition is a proposition only;
this file asserts no axiom or theorem proving Bombieri--Vinogradov.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/WeightedStatement.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Weighted Bombieri--Vinogradov statement layer

This file records the natural-endpoint von Mangoldt interface selected in
`Vaughan1980` and cross-checked against `DavenportMNTCh28BV1980`. It defines
only finite sums, discrepancies, and a proposition contract. It proves no
Siegel--Walfisz, large-sieve, or Bombieri--Vinogradov theorem.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CharacterOrthogonality.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Character orthogonality for weighted progression sums

This file implements the finite algebraic bridge reviewed in SEM-413. It
expresses a von Mangoldt progression sum as an average of complex character
twists. It contains no character-sum estimate or asymptotic theorem.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveCharacterReduction.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive-character restriction of finite twists

This file implements the finite conductor bridge reviewed in SEM-414. It
proves the original character vanishes on the non-coprime remainder and
identifies the primitive character's exact correction. It proves no bound for
that correction and no primitive-character mean-value estimate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimePowerCorrection.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prime-power support of the imprimitive correction

This file implements the finite support rewrite reviewed in SEM-415. It
rewrites the primitive character's non-coprime correction using Mathlib's
von Mangoldt formula and records the resulting least-prime-factor divisibility.
It proves no conductor-dependent estimate or divisor-count bound.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimePowerCorrectionBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Logarithmic bound for the imprimitive correction

This file implements the finite estimate reviewed in SEM-416 and sourced from
`AkbaryHambrook2013v2`, Section 7, p. 24. It reindexes the correction by prime
base and positive exponent, bounds each base's contribution by `log x`, and
proves the source bound `(log (q * x)) ^ 2`. It proves no character mean-value
or Bombieri--Vinogradov estimate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CenteredCharacterReduction.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Centered character reduction

This file formalizes the finite `psi'` normalization and the pointwise
primitive-character reduction on Akbary--Hambrook2013v2, Section 7, p. 24.
The squared-log correction comes from SEM-416. The later conductor reindex,
reciprocal-totient estimate, and character mean-value theorem are deliberately
not included here.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletLZeroDivisor.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The zero divisor of a nontrivial Dirichlet L-function

For a nontrivial Dirichlet character, Mathlib's continued `LFunction` is
entire and is nonzero at `s = 2`. Its divisor therefore records every ordinary
zero with its exact finite analytic multiplicity, and has finite support on a
closed disk.

This is intentionally the divisor of the ordinary L-function: it includes
trivial zeros and zeros introduced by imprimitive Euler factors. Identifying a
filtered part of it with completed primitive nontrivial zeros is a later
bridge.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 112--114,
zero conventions and Lemma 11.4(a)--(b). Convention checks:
`ElkiesM229PNTAP2018`, p. 1, and `ElkiesM229NearlyZeroFree2018`, pp. 2--3.
Semantic review: `SEM-470`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaCandidateSingularities.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula candidate singularities

`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 115, moves the
modified explicit-formula contour across the ordinary zeros of `L(s, chi)` and
the pole at one when `chi` is principal. This file collects the distinct
candidate locations in a closed rectangle and proves that the set is finite.

The ordinary-zero branch retains Mathlib's exact analyticity guard at the
principal pole. Multiplicity, boundary avoidance, disk selection, and contour
composition remain separate. Semantic review: `SEM-502`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/InducingEulerProduct.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The inducing Dirichlet Euler product

The L-function of a character is the L-function of its inducing primitive
character times an exact finite product over the prime divisors of the
original modulus. Inactive conductor-prime factors are retained as factors
equal to one.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110,
equation (11.2), and printed pp. 112--113. Semantic review: `SEM-506`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/InducingEulerProductZeroGeometry.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Zero geometry of the inducing Euler product

Every zero of the finite product from SEM-506 lies on the imaginary axis.
Consequently, a zero in a closed unit ordinate window lies in the closed
radius-three disk used by SEM-508.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110,
equation (11.2), and printed pp. 112--113. Semantic review: `SEM-509`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveGaussSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Gauss sums on `ZMod`

This file proves the finite Fourier and Gauss-sum prerequisites for
DavenportMNTCh23PV1980, printed pp. 135--136. In particular, the Gauss norm
proof works for composite moduli and does not use Mathlib's field-only Gauss
sum product theorem.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveFunctionalEquation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet functional equation

This file rewrites Mathlib's completed primitive functional equation as an
exact identity for the ordinary Dirichlet `LFunction` on `Re s <= 1/2`.
The source normalization is Koukoulopoulos, printed p. 111, equation (11.3)
and Theorem 11.1; see semantic review SEM-475.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaVerticalEdges.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Nonvanishing on the prescribed Dirichlet explicit-formula vertical edges

The contour in `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 115,
has real edges `-N-1/2` and `1+1/log x`. This file proves that the actual
level-character L-function is nonzero on both lines. The half-integer left
edge avoids parity-dependent primitive trivial zeros and the imaginary-axis
zeros of the finite inducing product.

Candidate-set interior conversion and horizontal-edge composition remain
separate. Semantic review: `SEM-514`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/FarRightLFunctionCenter.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-! # Far-right Dirichlet L-function center bound

The proofs of `KoukoulopoulosDistributionPrimesPrelim2022`, Lemma 8.2
(printed p. 91) and Lemma 11.4 (printed p. 114), use a uniform reciprocal
bound at the far-right center `2+it`. Semantic review: `SEM-473`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletLFunctionAbelContinuation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Abel continuation for nonprincipal Dirichlet L-functions

This Mathlib-only module continues the Abel integral of a Dirichlet character
from the half-plane of absolute convergence to `0 < re s`, assuming a uniform
bound on its natural partial sums. The project-facing specializations are
reviewed in `SEM-474` and `SEM-544`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/StandardAddCharInterval.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Standard additive characters on translated integer intervals

This file proves the geometric-series and reciprocal-sine steps in
DavenportMNTCh23PV1980, printed p. 136. The sharp sum over all nonzero
frequencies remains a separate theorem.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveCharacterInterval.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive character sums on translated integer intervals

This file composes the audited primitive Fourier expansion with the translated
standard-character interval estimate. The sharp reciprocal-sine aggregate is
left to a later owner.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ReciprocalSineAggregate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The sharp reciprocal-sine aggregate

This file proves the finite reciprocal-sine estimate used in DavenportMNTCh23PV1980,
printed p. 136. Sine symmetry and Jordan's inequality reduce the estimate to
sharp elementary bounds for harmonic numbers.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitivePolyaVinogradov.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Polya--Vinogradov interval bound

This is the direct composition of the audited pre-aggregate envelope and the
strict reciprocal-sine estimate in DavenportMNTCh23PV1980, printed p. 136.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanConvolutionIdentity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's convolution identity

This file formalizes the finite arithmetic-function core of the four-term
Vaughan decomposition in Akbary--Hambrook2013v2, Section 6, pp. 18--19. The
explicit pair and triple source-index expansions remain separate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanSourceReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan source reindexing

This file expands the third and fourth convolution terms from SEM-429 into
the exact finite sums displayed in Akbary--Hambrook2013v2, Section 6,
pp. 18--19. It contains no character or analytic estimate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanTwistedDecomposition.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's character-twisted decomposition

This file lifts the four source-shaped Vaughan coefficients from
Akbary--Hambrook2013v2, Section 6, pp. 18--19 through a complex Dirichlet
character and the finite natural endpoint sum. It contains no character-sum
estimate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanSecondTermReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's second-term factor reindex

This file reindexes the second twisted Vaughan term from its endpoint and
factor-antidiagonal form to `AkbaryHambrook2013v2`, Section 6, p. 19.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanSecondTermReduction.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's second-term finite reduction

This file formalizes `AkbaryHambrook2013v2`, Section 6, pp. 19--20,
equation (6.8), at natural endpoints. It stops before Pólya--Vinogradov.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanSecondTermPolyaVinogradov.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Polya--Vinogradov bound for Vaughan's second term

This file transfers the primitive interval theorem to SEM-433's natural
interval convention and proves AkbaryHambrook2013v2, equation (6.9). The raw
modulus-one estimate and the aggregate equation (6.10) remain separate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionCentralStrip.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet L-functions in the central strip

For a primitive character of level greater than one, this file continues the
Abel integral for its Dirichlet series to the positive half-plane and derives
a coarse explicit bound on `1 / 2 ≤ re s ≤ 2`.

Sources: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110 for
conditional convergence, printed p. 113 for Lemma 11.2 and its proof, printed
p. 13 for partial summation (1.8)--(1.9), and printed pp. 106--107 for the
Polya--Vinogradov inequality, Theorem 10.6. Semantic review: `SEM-474`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/FixedStripGammaRatio.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Fixed-strip Dirichlet Gamma-factor ratio

This file proves the absolute polynomial bound for the Gamma-factor quotient
used in the primitive functional equation. The source comparison is
Koukoulopoulos, printed p. 24, Exercise 1.12(a), and printed p. 114,
Lemma 11.4; see semantic review SEM-476.

The proof uses an eleven-step reciprocal-Gamma recurrence and Euler's Beta
integral. This retains Mathlib's totalized values at the classical Gamma
poles instead of imposing a nonzero denominator hypothesis.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionFixedStrip.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet L-functions on a fixed left strip

This file combines the primitive central-strip estimate, the exact ordinary-L
functional equation, and the fixed-strip Gamma-factor bound. It gives an
explicit polynomial-growth realization of Koukoulopoulos, printed p. 114,
Lemma 11.4. The natural exponent `12` is a conservative local consequence,
not an exponent printed in the source. See semantic review SEM-477.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionRadiusTwelve.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet L-functions on radius-twelve spheres

This file turns fixed-strip polynomial growth into the relative boundary
growth used by the fixed-disk logarithmic-derivative argument. The center is
`2+it`, the inner radius is `3`, and the growth sphere has radius `12`.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 89--91,
Lemmas 8.5--8.6, and printed p. 114, Lemma 11.4. The natural exponents are
conservative project consequences, not source-printed constants. Semantic
review: `SEM-478`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaAbel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# An Abel representation for regularized zeta

Euler--Maclaurin summation represents zeta on the positive half-plane by a
pole term and an absolutely convergent fractional-part integral. Multiplying
away the pole gives an analytic identity for Mathlib's entire
`riemannZeta₁`.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 14--15,
Theorem 1.10, and printed p. 55, equation (5.7). Semantic review: `SEM-482`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaRadiusFour.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Regularized zeta growth on radius-four spheres

The fixed-disk argument for the principal pole needs only the strip
`1 <= re(s) <= 2`. We therefore use inner radius one, selected radius two,
and outer radius four around `2+it`. The right half-plane is controlled by
the Abel representation, while the left half-plane uses the completed-zeta
functional equation and the audited Gamma-factor quotient.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 55,
equation (5.7), printed p. 61, equations (6.1)--(6.2), and printed
pp. 89--91, Lemmas 8.5--8.6. Semantic review: `SEM-482`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletLocalDivisorMass.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Local divisor-mass bounds for Dirichlet L-functions

This file applies pinned Mathlib's Jensen inequality to the relative growth
bounds already proved for primitive Dirichlet L-functions and regularized
zeta. The resulting closed-disk divisor masses conservatively dominate the
local nontrivial-zero counts in `KoukoulopoulosDistributionPrimesPrelim2022`,
printed p. 84, Lemma 8.2(a), pp. 90--91, Lemma 8.6(b), and printed p. 114,
Lemma 11.4(a).

Both results count the full ordinary analytic divisor, including
multiplicity and closed-disk boundary zeros. Semantic review: `SEM-504`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DivisorSupportCardinality.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Cardinality of analytic divisor support

This file converts the complete multiplicity-weighted divisor mass of an
analytic function on a compact set into a bound for its distinct divisor
support. Finiteness is established before using `Set.ncard`, and analyticity
excludes negative pole coefficients.

Semantic review: `SEM-508`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletLocalDivisorSupport.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Local divisor-support bounds for Dirichlet L-functions

This file converts the multiplicity-weighted Jensen bounds from SEM-504 into
bounds for the number of distinct divisor locations. Finiteness and positivity
are explicit: `Set.ncard` alone would give zero for an infinite support, and a
general meromorphic divisor could contain negative pole coefficients.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 84,
Lemma 8.2(a), pp. 90--91, Lemma 8.6(b), and printed p. 114,
Lemma 11.4(a). Semantic review: `SEM-505`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/InducingEulerProductLocalDivisorMass.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Local divisor mass of the inducing Euler product

This file applies pinned Mathlib's Jensen inequality directly to the finite
Euler product from SEM-506. After the separately reviewed factor-zero geometry
bridge, the resulting radius-three divisor mass will control the additional
imprimitive zeros near a later contour height, with multiplicity.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110,
equation (11.2), and printed pp. 112--113. The exact Euclidean-disk bound and
constant are project-derived. Semantic review: `SEM-507`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/InducingEulerProductLocalDivisorSupport.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Local divisor support of the inducing Euler product

This file converts SEM-507's complete radius-three divisor mass into a bound
for the number of distinct supported divisor locations. It does not classify
the product zeros or project them to their ordinates.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110,
equation (11.2), and printed pp. 112--113. The exact support bound is
project-derived. Semantic review: `SEM-508`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/InducingEulerProductZeroOrdinates.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Ordinates of inducing Euler-product zeros

Zeros of the finite inducing product in a closed unit ordinate window inject
into the radius-three divisor support counted in SEM-508. This gives both
finiteness and the same modulus-logarithmic bound for distinct ordinates.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110,
equation (11.2), and printed pp. 112--113. The exact count is project-derived.
Semantic review: `SEM-510`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletTwoSidedBadHeights.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Two-sided bad heights for a Dirichlet contour

This file combines primitive-inducer or regularized-zeta divisor ordinates
with inducing-product zero ordinates at both horizontal signs. It only builds
and counts the finite forbidden-height inventory; height selection is a
separate successor.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84--86 and
110--115. The two-sign arbitrary-character count is project-derived.
Semantic review: `SEM-511`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletGoodHeightSelector.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Quantitative good-height selection

This file applies a finite grid argument to SEM-511's two-sided candidate
inventory. It selects a height in a closed unit interval with uniform
conductor-height clearance. Classification of ordinary L-function zeros into
the inventory is a separate successor.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 85--86 and
114--115. The arbitrary-character conductor-height scale is project-derived.
Semantic review: `SEM-512`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/FixedDiskLogDerivative.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-! # Fixed-disk logarithmic derivative

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 90--91,
Lemma 8.6(a). Semantic review: `SEM-472`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionFixedDisk.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet L-functions on a fixed disk

This file specializes the fixed-disk logarithmic-derivative theorem to the
center `2+it` and radii `3`, `6`, and `12`. The selected radius-six divisor is
the ordinary L-function divisor, so it includes trivial zeros when they lie in
the disk.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 90--92,
Lemma 8.6(a) and the proof of Lemma 8.2(b), and printed pp. 112--114,
Lemma 11.4 and its zero conventions. Semantic review: `SEM-479`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionSelectedSubdivisor.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Selected subdivisors of primitive Dirichlet L-functions

This file turns the full ordinary radius-six zero sum into a one-sided bound
for every finite submultiset dominated by analytic multiplicity. It does not
identify the selected points as nontrivial zeros.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 90--91,
Lemma 8.6(a), pp. 112--114, Lemma 11.4 and its zero conventions, and
pp. 119--120, Lemma 12.2. Semantic review: `SEM-480`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionNontrivialSelection.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet L-function nontrivial-zero selections

This file identifies primitive completed zeros with ordinary L-function zeros
in the open critical strip, then embeds every multiplicity-bounded local-height
selection into the ordinary radius-six subdivisor interface from SEM-480.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 111--114,
equation (11.3), Theorem 11.1, and Lemma 11.4, and printed pp. 119--120,
Lemma 12.2. Semantic review: `SEM-481`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaHeightPole.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The arbitrary-height zeta pole estimate

The fixed-disk theorem is applied to the entire function `riemannZeta₁` with
inner radius one. Every zero in its closed radius-two divisor lies strictly
left of `Re(s)=1`, so the divisor sum has nonnegative real part throughout
the evaluation strip and can be discarded. The remaining identity exposes
the exact complex pole `1/(s-1)`.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 84,
Lemma 8.2, printed pp. 89--91, Lemma 8.6 and its specialization, and printed
pp. 119--120, Lemma 12.2 and equation (12.5). Semantic review: `SEM-482`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaSelectedSubdivisor.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Selected radius-two divisors of regularized zeta

This module retains an arbitrary finite submultiset of the ordinary
radius-two divisor that SEM-482 previously discarded. It does not claim that
the radius-two disk contains every local-height nontrivial zeta zero.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 84,
Lemma 8.2(b), printed pp. 89--91, Lemmas 8.5--8.6, and printed p. 119,
Lemma 12.2. Semantic review: `SEM-490`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/FarRightLogDerivative.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Far-right logarithmic-derivative domination

On `Re(s) > 1`, the negative logarithmic derivative of a Dirichlet L-series
is absolutely dominated by the positive untwisted von Mangoldt series at
`Re(s)`. The second theorem transports the result to Mathlib's analytically
continued Dirichlet L-function for a positive modulus.

Source: `DavenportMNTCh14ZeroFree1980`, printed p. 88, with the positive-series
majorization cross-checked against `KoukoulopoulosPNTAP2013`, Lemma 4.3,
Case 1. The norm inequality is an independently reconstructed consequence of
the source identity. Semantic review: `SEM-466`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrincipalZetaPole.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Coefficient-one principal-zeta pole bound

The positive von Mangoldt series is bounded on `1 < sigma < 2` by
`(sigma - 1)⁻¹ + C` with leading coefficient exactly one. The proof factors
the zeta pole through Mathlib's entire `riemannZeta₁` and bounds the remaining
logarithmic derivative on the compact real interval `[1, 2]`.

The final two theorems combine this estimate with SEM-466 to give one
constant uniform over every modulus, character, and imaginary part.

Source: `DavenportMNTCh14ZeroFree1980`, printed p. 89. The regularized-zeta
proof is independently reconstructed from pinned Mathlib. Semantic review:
`SEM-468`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ThreeFourOne.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Phase-retaining three-four-one positivity

Davenport's `3-4-1` argument retains the phase of a Dirichlet character and
combines the principal character, the character itself, and its square. This
file proves the exact logarithmic-derivative inequality and then replaces only
the principal first term by the larger full-zeta term.

Source: `DavenportMNTCh14ZeroFree1980`, printed p. 88, equation (1), and the
principal-to-zeta comparison on p. 89. Semantic review: `SEM-469`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ZeroFreeRegionArithmetic.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Arithmetic for logarithmic zero-free regions

Elementary height-scale and reciprocal-gap inequalities shared by the
square-nonprincipal and square-principal branches of the Dirichlet
L-function zero-free region.

Sources: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 119--121,
especially (12.2)--(12.3), and `ElkiesM229NearlyZeroFree2018`, pp. 1--3.
Semantic reviews: `SEM-484` and `SEM-486`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaZeroFree.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Quantitative Riemann-zeta zero-free region

This module is the zeta-only predecessor of the principal-character and
product branches. It combines the same-height selected radius-two divisor,
the all-zeta `3-4-1` inequality, and a separate small-height neighborhood
argument.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84 and
86--88, Lemma 8.2(b), Theorem 8.3, and equation (8.6). Semantic review:
`SEM-491`.
-/

noncomputable section

namespace BoundedGaps.Maynard

/-! The quantitative theorem is below; its constants are chosen after the two
height branches and are deliberately not exposed. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrincipalLFunctionZeroTransport.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Principal-character zero transport

Away from the pole, Mathlib factors the principal Dirichlet L-function as
Riemann zeta times the finite Euler product over primes dividing the modulus.
Every factor is nonzero in the open right half-plane, so principal-character
zeros there are exactly zeta zeros. The quantitative zeta zero-free region
therefore transfers with no modulus-dependent loss.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110,
equation (11.2), and printed p. 119, the start of the proof of Theorem 12.3.
Semantic review: `SEM-492`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletGoodHeightZeroCoverage.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Ordinary-zero coverage for a quantitative good height

This file proves that the two midpoint windows counted in SEM-511 cover every
guarded ordinary L-function zero capable of approaching either horizontal
edge. It then combines that classification with SEM-512's selector to obtain
clearance from both signed zero ordinates.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84--86 and
110--115. The arbitrary-character product split and two-sign correction are
project-derived. Semantic review: `SEM-513`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaCandidateInterior.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Interior containment at a selected Dirichlet explicit-formula height

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115, selects a
horizontal height and moves the contour with real edges `-N-1/2` and
`1+1/log x` across ordinary L-function zeros and the separate principal pole.
This file combines SEM-502, SEM-513, and SEM-514 to put every candidate
strictly inside that same selected rectangle while retaining the quantitative
horizontal clearance.

Common-radius selection and circle consumption remain separate. Semantic
review: `SEM-515`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula kernel

`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 114, Theorem 11.3 /
equation (11.5), uses `(x^rho - 1) / rho` for each nonzero nontrivial zero.
The modified Perron integrand passes through the origin, where totalized division
has the wrong value. This file uses Mathlib's `dslope` for the entire extension:
at zero it is `log x`; away from zero it matches the quotient for `x > 0`.

Semantic review: `SEM-496`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/LocalLogarithmicResidue.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Local logarithmic residues

A finite-order analytic germ factors as `(z - rho) ^ m * g z`, where `g` is
analytic and nonzero at `rho`. On a deleted neighborhood this gives the exact
logarithmic-derivative term `m / (z - rho)`, and its logarithmic residue is
`m`. The final declarations specialize these facts to Mathlib's ordinary
continued Dirichlet L-function.

This is a qualitative local result. It neither constructs a zero sum nor
proves a conductor/height-uniform remainder.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 114,
Lemma 11.4(b), for the positive zero-term sign and multiplicity convention;
`ElkiesM229PNTAP2018`, p. 1, equations (2)--(3), and
`ElkiesM229NearlyZeroFree2018`, p. 2. Semantic review: `SEM-471`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaZeroResidue.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula zero residues

`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 98, equation (9.6),
and printed pp. 114--115, Theorem 11.3 / equation (11.5), use the integrand
`-(L'/L)(s) * (x^s-1)/s`. This file combines SEM-471's exact logarithmic
multiplicity with SEM-496's entire kernel. A zero of order `m` has grouped
local residue `-m * K_x(rho)`, including the analytic value at `rho=0`.

This is a local result. It does not construct a zero sum, move a contour, or
handle the principal pole at one. Semantic review: `SEM-497`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaZeroCircleIntegral.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula zero circle integral

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115,
Theorem 11.3 / equation (11.5), obtains zero contributions by moving the
contour for `-(L'/L)(s) * (x^s-1)/s`. This file converts SEM-497's exact local
coefficient into the corresponding positively oriented circle integral when
the punctured closed disk contains no other L-function zero.

This is only the local excision identity. It does not choose isolated disks,
sum zeros, move a rectangle, or handle the principal pole. Semantic review:
`SEM-499`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaPrincipalPoleResidue.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula principal pole residue

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115,
Theorem 11.3 / equation (11.5), moves the modified integrand
`-(L'/L)(s) * (x^s-1)/s` across the principal pole at one. Its exact local
residue is `K_x(1)`, hence `x-1` for positive `x`. The later replacement by
the displayed main term `x` requires a separate one-unit error absorption.

This file proves only that local pole residue. Semantic review: `SEM-498`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaPrincipalCircleIntegral.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula principal circle integral

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115,
Theorem 11.3 / equation (11.5), collects the principal pole while moving the
contour for `-(L'/L)(s) * (x^s-1)/s`. This file turns SEM-498's exact local
coefficient `K_x(1)` into its positively oriented circle integral.

The result assumes that the punctured closed disk contains no ordinary
principal-L zero. It does not construct such a disk, move a rectangle, or
replace the exact positive-base residue `x-1` by the later error-absorbed main
term `x`. Semantic review: `SEM-500`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaPrincipalZeroCircleIntegral.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula principal zero circle integral

`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 115, moves the
modified integrand across the ordinary zeros of every Dirichlet L-function and
separately across the principal pole at one. SEM-499 treats nonprincipal
characters, while SEM-500 treats only the principal pole. This file supplies
the missing ordinary principal-zero circle away from one.

The closed disk explicitly excludes the pole because Mathlib's totalized
principal `LFunction` value at one does not detect that analytic singularity.
No radius, finite zero set, or rectangle is constructed. Semantic review:
`SEM-501`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaCandidateCircleContribution.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula candidate circle contribution

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115,
crosses ordinary Dirichlet-L zeros and the principal pole separately while
moving the modified explicit-formula contour. This file supplies the local
composition that attaches the correct residue coefficient to every selected
candidate disk. Semantic review: `SEM-517`.

The radius, rectangle interior, and pairwise-disjoint disks are hypotheses.
This theorem does not select a radius or perform a global contour shift.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaCandidateCircleSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula candidate circle sum

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115, sums the
ordinary-zero and principal-pole contributions crossed by the modified
explicit-formula contour. This file converts SEM-502's finite candidate set to
a `Finset` and sums SEM-517's positively oriented local circle identities.
Semantic review: `SEM-518`.

Multiplicity remains inside each grouped ordinary-zero contribution. The
clockwise orientation of holes in a later perforated rectangle is not asserted
here.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ImprimitiveLFunctionTransport.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Imprimitive Dirichlet L-function transport

The L-function of a nonprincipal character is its inducing primitive
L-function times a finite Euler product. The extra factors are nonzero on
`Re(s) > 0`, preserve open-strip zero multiplicities, and cost at most
`log q` in logarithmic derivative on `Re(s) >= 1`.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110,
equation (11.2), pp. 112--114, and p. 119, equation (12.1) and Lemma 12.2.
Semantic review: `SEM-483`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletNontrivialZeroTransport.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Transport of Dirichlet nontrivial zeros

Before moving the explicit-formula contour,
`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 115, equation
(11.7), replaces an arbitrary character by its primitive inducer. The finite
inducing Euler product has no zeros in the open right half-plane, so this
replacement preserves every nontrivial-zero location and its analytic
multiplicity.

Zeros on `Re(s)=0`, including zeros introduced by imprimitive Euler factors,
are trivial in the source and are intentionally absent here. Semantic review:
`SEM-524`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPrimitiveShallowZeros.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet zeros in the shallow left strip

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 112--113,
classifies the parity-dependent trivial zeros of primitive Dirichlet
L-functions. On `-1/2 < Re(s) <= 0`, the only possible ordinary zero is the
origin for an even nonprincipal character, and that zero is simple.

The source's cited Theorem 12.8 covers only real characters. The simplicity
proof here instead uses Mathlib's all-complex-character nonvanishing theorem
at one. Semantic reviews: `SEM-525` and `SEM-530`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaPrimitiveShallowCandidates.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive shallow explicit-formula candidates

After the primitive reduction in equation (11.7),
`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115, moves the
modified-kernel contour across the principal pole, nontrivial zeros, and
parity-dependent trivial zeros. This file makes the project-selected
`Re(s) = -1/2` candidate inventory exact.

The only exceptional zero inside this shallow rectangle is the simple origin
zero of an even nonprincipal primitive character. Edge estimates and the
contour shift remain separate. Semantic review: `SEM-525`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaPerforatedRegularity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula perforated regularity

`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 115, moves the
modified Dirichlet contour across ordinary zeros and the principal pole. This
file proves that SEM-497's integrand is complex differentiable at every
rectangle point outside SEM-502's guarded candidate set and hence on the
rectangle with open candidate balls removed.

Open balls are removed so their boundary circles remain available for the
later finite-excision theorem. No contour identity or orientation is asserted
here. Semantic review: `SEM-519`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaRemovableRemainder.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula removable remainder

`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 98, equation (9.6),
and printed pp. 112--115, Theorem 11.3 / equations (11.5)--(11.7), move the
modified logarithmic-derivative contour across multiplicity-counted ordinary
zeros and the separate principal pole.
After subtracting their exact finite principal parts, this file fills the
resulting removable singularities and proves differentiability on the whole
rectangle.

The extension is existential because totalized division gives the raw
remainder the wrong values at its centers. No contour identity or estimate is
asserted here. Semantic review: `SEM-522`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RectangleReciprocalWedgeIntegral.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Reciprocal integrals on rectangle boundaries

This file evaluates the positively oriented `Complex.wedgeIntegral` boundary
of the simple principal part `c / (s - p)` when `p` is strictly inside an
ordered rectangle. The proof uses only real logarithm and arctangent
antiderivatives from pinned Mathlib.

The result is a generic component for a later finite principal-part
subtraction argument. It defines no residue and proves no finite-hole theorem.
Semantic review: `SEM-520`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RectangleFinitePrincipalPartSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite principal-part sums on rectangle boundaries

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 58--59, equation
(5.13), evaluates a positively oriented rectangle boundary by the enclosed
residue sum. This file extends SEM-520's independently proved one-principal-
part identity to a finite set of distinct interior locations.

The theorem is generic and unnormalized. It does not define a residue or
construct the later removable Dirichlet remainder. Semantic review: `SEM-521`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaRectangleBoundary.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula rectangle boundary

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 58--59,
equation (5.13), fixes the positive rectangle-boundary normalization. Printed
pp. 112--115 use that contour for the modified logarithmic derivative.

This file combines SEM-522's removable finite remainder with Mathlib's
rectangle Cauchy theorem and SEM-521's finite principal-part integral. It does
not classify zeros, estimate an edge, or replace the exact principal-pole
coefficient by the later main term. Semantic review: `SEM-523`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaContourEdges.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit-formula contour edges

The positive rectangle identity in `KoukoulopoulosDistributionPrimesPrelim2022`,
printed pp. 58--59, equation (5.13), and pp. 114--115, solves for the upward
right edge as the sum of the crossed singularity contributions and the other
three edges. This file records that exact normalization and a common
source-shaped bound for the normalized remainder.

It does not classify primitive candidates, select a height, or identify the
right edge with an arithmetic sum. Semantic review: `SEM-532`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaShallowCorrection.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Shallow explicit-formula correction absorption

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115,
Theorem 11.3 and equation (11.5), display the optional principal main term `x`
and the nontrivial-zero sum. SEM-525's exact modified-kernel contour
contribution instead has principal term `x - 1` and, for an even nonprincipal
primitive character, the additional origin contribution `-log x`.

This file packages those mutually exclusive additive corrections and absorbs
them into the source scale `x * log(x*q)^2 / T` under `x >= T >= 2`. It does
not estimate a contour edge or assert the explicit formula. Semantic review:
`SEM-526`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaHorizontalKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Horizontal modified-Perron kernel estimates

`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 115, uses the
modified kernel `(x^s-1)/s` on a rectangle with right edge
`1+1/log x`, but leaves the edge estimates as an exercise. This file proves
the elementary horizontal kernel bound and reduces a horizontal integrand
estimate to a supplied logarithmic-derivative majorant.

It does not prove that majorant, edge integrability, or the complete contour
estimate. Semantic review: `SEM-527`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaZeroShell.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Selected-height Dirichlet zero shells

The proof of Koukoulopoulos Theorem 11.3 first moves the contour at a good
height selected in `[T,T+1]`, then returns the nontrivial-zero sum to the
requested cutoff `T`. The exact intervening shell is open at `T` and closed at
the selected height.

This file owns the finite shell algebra and elementary modified-kernel bound.
The multiplicity estimates for the primitive and modulus-one branches remain
in separate files. Semantic review: `SEM-531`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/FiniteDivisorSubmassBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite divisor submass bounds

This file records the elementary comparison between a finite natural-valued
submass and two complete finite nonnegative integer masses.

Semantic review: `SEM-531`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionZeroShell.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet zero-shell mass

For a primitive nonprincipal character, the positive and negative halves of
the selected-height zero shell lie in the complete ordinary radius-six
divisors centered at `2+i*T` and `2-i*T`. Their combined multiplicity is
therefore logarithmically bounded without invoking zero conjugation.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115,
Lemma 11.4(a) and Theorem 11.3. Semantic review: `SEM-531`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaRadiusTwelve.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Regularized zeta on radius-twelve spheres

This file supplies the boundary growth needed to apply the fixed-disk
logarithmic-derivative theorem with radii `3`, `6`, and `12`. The right half-
plane uses the Abel representation of `riemannZeta₁`; the left half-plane uses
its reflection identity after a separate compact neighborhood of zero.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 55,
equation (5.7), printed p. 62, equations (6.1)--(6.2), printed pp. 66--67,
and printed pp. 89--92, Lemmas 8.5--8.6. Semantic review: `SEM-529`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaFixedDisk.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Regularized zeta on the radius-three fixed disk

The entire function `riemannZeta₁` has a nonnegative analytic divisor. This
file records its reusable divisor API and applies the generic fixed-disk
theorem at radii `3`, `6`, and `12`. It also extends the exact zeta pole
identity from the right half-plane to every point away from the pole and
ordinary zeros.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84 and
89--92, Lemmas 8.2 and 8.6. Semantic review: `SEM-529`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaRadiusSixDivisorMass.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Radius-six regularized-zeta divisor mass

Jensen's inequality converts the radius-twelve relative growth bound into a
height-logarithmic bound for the complete regularized-zeta divisor in the
closed radius-six disk. Boundary zeros and analytic multiplicity are retained.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 84,
Lemma 8.2(a), and printed pp. 89--92, Lemma 8.6(b). Semantic review:
`SEM-529`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaZeroShell.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Modulus-one Dirichlet zero-shell mass

The primitive conductor-one branch of the Dirichlet explicit formula is the
Riemann zeta function. Away from its pole, the entire regularization
`riemannZeta₁` has the same analytic zero order. Its two signed radius-six
divisors therefore control the selected-height zero shell with multiplicity.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 85--86 and
114--115, Lemma 8.2(a) and Theorems 5.1 and 11.3. Semantic review: `SEM-531`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaSelectedHeight.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Selected-height zero-sum transfer

This file closes the final good-height step in the proof of Koukoulopoulos
Theorem 11.3. After equation (11.7) has reduced to a primitive character, the
nontrivial-zero sum at a selected `U in [T,T+1]` is returned to the requested
height `T` at the explicit-formula error scale.

The selected-height clearance used on horizontal contour edges is not needed
for this finite shell estimate. Semantic review: `SEM-531`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/FiniteDivisorReciprocalBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite divisor reciprocal bounds

This file records the elementary norm estimate for a finite nonnegative
integer divisor with uniform separation from an evaluation point.

Semantic review: `SEM-530`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionHorizontalLogDerivative.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive nonprincipal horizontal logarithmic derivatives

This file combines the primitive radius-six ordinary-divisor estimate with a
two-sided selected-height clearance. It bounds the full logarithmic derivative
on both shallow horizontal lines while preserving the selected contour height.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84--86,
90--92, and 114--115, especially Lemmas 8.2 and 11.4 and Theorem 11.3. The
last paragraph on printed p. 115 reverses those lemma references: Lemma 11.4
is the primitive nonprincipal input. Semantic review: `SEM-528`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionHorizontalEdge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive nonprincipal horizontal edge integrals

Two-sided selected-height clearance makes the primitive nonprincipal modified
explicit-formula integrand continuous on both shallow horizontal lines. The
pointwise logarithmic-derivative theorem and modified-Perron kernel estimate
then give the source-scale bound for each edge.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84--86 and
114--115, especially Lemmas 8.2 and 11.4 and Theorem 11.3. Semantic review:
`SEM-528`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaLeftKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Fixed-left-edge modified-Perron kernel estimates

On the project-fixed line `Re(s) = -1/2`, the modified kernel has an
integrable reciprocal-height majorant. This file also evaluates that majorant
and gives a generic interval reduction under an explicit logarithmic-
derivative bound and genuine integrability.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 115, proof of
Theorem 11.3. The source leaves the edge estimate as an exercise. Semantic
review: `SEM-530`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveLFunctionLeftEdge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive nonprincipal fixed-left-edge estimates

The complete radius-six divisor and its fixed-disk residual control `L'/L` on
the project-fixed line `Re(s) = -1/2`. Half-unit separation from every
primitive ordinary zero removes any dependence on the selected horizontal
clearance.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 112--115,
especially Lemma 11.4 and the proof of Theorem 11.3. The source leaves this
edge estimate as an exercise. Semantic review: `SEM-530`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaHorizontalLogDerivative.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Principal modulus-one horizontal logarithmic derivatives

This file combines the radius-six regularized-zeta divisor mass, the
radius-three fixed-disk residual, two-sided selected-height clearance, and the
exact zeta pole term. The result controls both shallow horizontal lines for
the unique Dirichlet character modulo one.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84--86,
89--92, and 114--115, especially Lemmas 8.2 and 8.6 and Theorem 11.3.
Semantic review: `SEM-529`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaHorizontalEdge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Principal modulus-one horizontal edge integrals

Two-sided selected-height clearance makes the modulus-one principal modified
explicit-formula integrand continuous on both shallow horizontal lines. The
pointwise logarithmic-derivative theorem and modified Perron kernel estimate
then give the source-scale bound for both edges.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84--86 and
114--115, especially Lemma 8.2 and Theorem 11.3. Semantic review: `SEM-529`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaLeftEdge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Principal modulus-one fixed-left-edge estimates

The entire regularization `riemannZeta₁` supplies a complete radius-six
divisor and fixed-disk residual on `Re(s) = -1/2`. This file restores the zeta
pole explicitly and derives the modulus-one left-edge integral bound.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 84--86 and
114--115, especially Lemma 8.2 and the proof of Theorem 11.3. The source
leaves this edge estimate as an exercise. Semantic review: `SEM-530`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormulaSelectedContour.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Selected-height Dirichlet explicit-formula contour

`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 114--115, moves the
modified logarithmic-derivative integral to a height selected uniformly before
the Perron endpoint. This file composes the exact shallow rectangle, the two
horizontal estimates, the fixed left-edge estimate, the shallow candidate
correction, and the selected/requested zero shell.

It does not identify the normalized right edge with a prime-counting sum.
That modified Perron inversion is the separate SEM-533 milestone. Semantic
review: `SEM-532`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPerronKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The finite Dirichlet Perron kernel

This file defines the vertically parametrized scalar kernel from
`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 71, Lemma 7.1, and
evaluates its natural-cutoff endpoint exactly. The half weight is retained;
conversion to an inclusive arithmetic sum occurs only later.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletSineRemainder.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A sharp finite Dirichlet sine remainder

This file proves the coefficient-one finite remainder used in the
Bombieri--Vinogradov product cutoff.  The analytic proof is a direct
Laplace/Fubini argument; all integrals in the public statements are finite.

Source: `AkbaryHambrook2013v2`, Section 6, p. 17, specialized to zero phase.
Semantic review: `SEM-450`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPerronCentral.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The central Dirichlet Perron kernel

For a base between one half and two, the regularized SEM-496 kernel may be
moved from the Perron line to the imaginary axis. There it is a finite Fourier
integral, so SEM-450 supplies the step approximation. This is an independent
proof of the central case of `KoukoulopoulosDistributionPrimesPrelim2022`,
printed p. 71, Lemma 7.1.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPerronCentralNatural.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The central Perron kernel at natural indices

This file turns the oriented sinc primitive in the central scalar theorem into
the exact strict/half/zero weight at a natural cutoff. The endpoint itself is
excluded here and remains owned by `DirichletPerronKernel`.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPerronLowBase.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The low-base Dirichlet Perron kernel

For `0<y<=1/2`, the quotient `y^s/s` has no pole to the right of the Perron
line. Moving a finite rectangle rightward and then taking its limit proves the
outer zero-weight case of the truncated kernel estimate.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPerronHighBase.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The high-base Dirichlet Perron kernel

For `2 <= y`, moving the Perron line leftward crosses the simple principal
part at zero. The entire explicit-formula kernel contributes no rectangle
boundary integral, while SEM-520 evaluates the reciprocal contribution as
exactly `2 * pi * I`. Letting the left edge tend to minus infinity gives the
outer weight-one estimate.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPerronOneTerm.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A uniform natural-index Perron kernel estimate

This file combines the endpoint, strict central, and closed outer estimates for
the scalar Perron kernel. The near-diagonal term explicitly excludes the jump
`n = x`; that index is controlled by the exact arctangent calculation.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPerronSeries.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Countable Perron inversion for an absolutely convergent L-series

This file sums the scalar estimate of `DirichletPerronOneTerm`.  The zero
index is suppressed explicitly: Mathlib's `LSeries.term` vanishes there even
when the supplied coefficient sequence does not.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPerronVonMangoldt.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Von Mangoldt bounds for the modified Perron bridge

This file specializes the generic Perron error terms to character-twisted von
Mangoldt coefficients. The near-diagonal contribution is finite and bounded
by two harmonic sums; the absolute coefficient mass is dominated by the
coefficient-one zeta series from SEM-468.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletModifiedPerron.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The modified Perron bridge

The explicit-formula right edge uses `(x^s - 1) / s`. This file identifies it
exactly with the ordinary twisted Perron integral at base `x` minus the same
integral at base one, then proves the source-shaped arithmetic approximation.
The additive `log x` term is retained until the selected-height corollary.

Semantic review: `SEM-533`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletPrimitiveExplicitFormula.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive Dirichlet explicit formula

This file composes the independently audited selected-height contour estimate
and modified Perron inversion into the primitive natural-endpoint
specialization of `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 11.3.
The selected height is chosen before the arithmetic endpoint and disappears
from the source-facing conclusion. Semantic review: `SEM-534`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExplicitFormula.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet explicit formula

This file completes the arbitrary-character natural-endpoint specialization
of `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 11.3. Equations
(11.6)--(11.7) reduce the arithmetic sum to the primitive inducer; SEM-524
transports the complete multiplicity-weighted nontrivial-zero sum. Semantic
review: `SEM-535`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SquareNonprincipalZeroFreeRegion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Square-nonprincipal Dirichlet zero-free region

The phase-retaining `3-4-1` inequality rules out a zero close to one when the
square of the character is nonprincipal. The selected-zero estimate is used
once with the given zero and once with an empty selection for the squared
character.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 119--121,
Theorem 12.3 and equations (12.2)--(12.6), square-nonprincipal branch.
Independent comparison: `ElkiesM229NearlyZeroFree2018`, pp. 1--3.
Semantic review: `SEM-484`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletLFunctionConjugation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Conjugation symmetry of Dirichlet L-functions

Complex conjugation exchanges the L-functions of a nonprincipal character
and its inverse. For a character whose square is principal, this gives the
conjugate-pair symmetry used in the real-character branch of the classical
zero-free region.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 110 and
119--121, especially the conjugate-zero step on p. 121. Independent
comparison: `ElkiesM229NearlyZeroFree2018`, p. 3. Semantic review: `SEM-485`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrincipalLFunctionHeightPole.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The arbitrary-height principal-character pole estimate

Mathlib factors the principal Dirichlet L-function at level `q` as zeta times
the finite Euler product over primes dividing `q`. On the closed half-plane
`Re(s) >= 1`, each Euler-factor logarithmic derivative has norm at most
`log p`; their sum is at most `log q`. Combining this exact correction with
the regularized-zeta fixed-disk estimate retains the coefficient-one complex
pole at every height.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 119,
equation (12.1) and Lemma 12.2, and printed p. 120, equation (12.5).
Semantic review: `SEM-482`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SquarePrincipalNonreal.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Excluding nonreal near-one zeros of square-principal characters

The principal doubled-height pole is small when the zero has sufficiently
large height. At small nonzero height, the conjugate zero supplies a second
selected reciprocal whose coefficient-four contribution absorbs that pole.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 119--121,
with the p. 121 conjugate denominator corrected from `gamma^2` to
`4*gamma^2`. Independent comparison: `ElkiesM229NearlyZeroFree2018`, pp. 2--3.
Semantic review: `SEM-486`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SquarePrincipalRealMultiplicity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Simplicity of real near-one zeros of square-principal characters

If a real nonprincipal zero had analytic order at least two, selecting two
copies of it in the local logarithmic-derivative estimate would contradict
the `3-4-1` upper bound. The principal doubled-height pole is exactly the
same-height pole because the zero has imaginary part zero.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 119--121,
especially equations (12.2)--(12.6). Independent comparison:
`ElkiesM229NearlyZeroFree2018`, pp. 2--3. Semantic review: `SEM-486`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SquarePrincipalRealSimple.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Real and simple near-one zeros of square-principal characters

This module combines the absolute witnesses for nonreal-zero exclusion and
real-zero simplicity. Enlarging the natural witness only narrows the near-one
region, so their maximum satisfies both conclusions.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 119--121,
Theorem 12.3 and equations (12.2)--(12.6). Independent comparison:
`ElkiesM229NearlyZeroFree2018`, pp. 2--3. Semantic review: `SEM-486`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SquarePrincipalRealUniqueness.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Uniqueness of a real near-one zero for one character

Two distinct real zeros of one square-principal character contribute one
selected reciprocal each. Their sum has the same lower bound as the
multiplicity-two case, contradicting the `3-4-1` upper bound.

This fills a case omitted between the multiple-real-zero and
different-character arguments in
`KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 120--121.
Semantic review: `SEM-487`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SquarePrincipalFixedCharacter.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Fixed-character uniqueness in the square-principal near-one region

This module combines the absolute reality and real-pair uniqueness witnesses.
It fills the same-character two-distinct-real-zero case omitted before the
different-character argument on printed p. 121 of
`KoukoulopoulosDistributionPrimesPrelim2022`. Semantic review: `SEM-487`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CrossCharacterPositivity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Four-factor positivity for two square-principal characters

The negative logarithmic derivative of the Landau product formed from the
principal character, two square-principal characters, and their product has
nonnegative coefficients. Enlarging the principal-character term to the full
zeta term gives the exact cross-character inequality used for exceptional-zero
uniqueness.

Source: `ElkiesM229NearlyZeroFree2018`, printed p. 4, equation (4), as an
exact replacement for the misprinted pretentious-distance argument in
`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 121, equation (12.7).
Semantic review: `SEM-488`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SquarePrincipalCharacterUniqueness.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Cross-character uniqueness for square-principal near-one zeros

The exact four-factor positivity inequality combines lower bounds from one
selected zero of each input character with an empty-selection lower bound for
their product. Distinct square-principal characters have nonprincipal product,
so the resulting lower bound contradicts the coefficient-one zeta pole bound.

Source: `ElkiesM229NearlyZeroFree2018`, printed p. 4, equation (4), as an
exact replacement for the corrected cross-character step in
`KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 121. Semantic review:
`SEM-488`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/NonprincipalExceptionalZero.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Structure and uniqueness of nonprincipal exceptional zeros

This module composes the square-nonprincipal exclusion with the separately
audited square-principal reality, simplicity, fixed-character uniqueness, and
cross-character uniqueness theorems. It states only the nonprincipal
constituent-zero conclusion, not uniqueness of an analytic zero of the full
product over characters.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 119--121,
Theorem 12.3. Independent comparison: `ElkiesM229NearlyZeroFree2018`, printed
pp. 3--4. Semantic review: `SEM-489`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RegularizedLFunctionProduct.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Regularized product of Dirichlet L-functions

The pointwise product over all Dirichlet characters has a principal factor
whose analytic continuation has a pole at one. Replacing that factor by
Mathlib's pole-removed entire function gives an entire finite product. Away
from one, the regularized product is exactly `(s - 1)` times the pointwise
product; at one, it is nonzero.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 110,
equation (11.2), and printed p. 119, Theorem 12.3. Nonvanishing at one uses
the stronger pinned-Mathlib theorem for every nonprincipal character.
Semantic review: `SEM-493`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RegularizedProductExceptionalZero.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Exceptional zeros of the regularized character product

This file composes the principal zero-free region, the nonprincipal
constituent structure and uniqueness theorem, and the regularized finite
product. Every near-one product zero is carried by one unique real
square-principal nonprincipal character and has analytic order one. At a
fixed modulus, there is at most one such product-zero point.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 119--121,
Theorem 12.3 and equation (12.2). Semantic review: `SEM-494`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletNonexceptionalZeroKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Nonexceptional Dirichlet zero-kernel bound

For a nontrivial Dirichlet-L zero, this file bounds the removable
explicit-formula kernel by the zero-free-region decay unless that zero is the
unique real, simple, square-principal exceptional zero at its modulus.

The source estimate is `KoukoulopoulosDistributionPrimesPrelim2022`, printed
pp. 121--122, equation (12.9). The explicit constant `12` is a project-derived
majorant obtained by splitting at `Re(rho) = 1 / 3` and `|Im(rho)| = 1`.
Semantic review: `SEM-536`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletZeroWindowMultiplicity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Unit-height Dirichlet zero multiplicity

This file exports the closed unit-ordinate-window form of the local zero count
in `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 114, Lemma
11.4(a). The level-one branch uses the analogous zeta count from printed
p. 84, Lemma 8.2(a).

Zeros are grouped by location and weighted by exact analytic multiplicity.
Semantic review: `SEM-537`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletZeroReciprocalSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Reciprocal-height Dirichlet zero multiplicity

The proof of `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 121--
122, sums equation (12.9) with weight `1/(1+|gamma|)` and invokes Lemma
11.4(a). This file supplies the corresponding grouped analytic-multiplicity
bound. The analogous zeta summation appears explicitly on printed p. 89.

Semantic review: `SEM-537`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletNonexceptionalZeroSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Summed nonexceptional Dirichlet zero kernels

This file combines the pointwise equation-(12.9) bound with the
multiplicity-weighted reciprocal-height estimate. The result is the squared-
log zero-sum bound used in `KoukoulopoulosDistributionPrimesPrelim2022`,
printed pp. 121--122, proof of Theorem 12.4.

The exceptional predicate retains the complete SEM-536 structure and the
modified kernel retains its denominator. Semantic review: `SEM-537`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SiegelWalfiszScale.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Scalar scales for the Siegel--Walfisz character estimate

This file formalizes the source height `exp (sqrt (log x))` and the elementary
real inequalities used to insert it into the explicit formula and the
exceptional/nonexceptional zero estimates.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, proof of Theorem 12.4,
printed p. 122. Semantic review: `SEM-564`.
-/

end

/-! ### Upstream module `BoundedGaps/PrimeNumberTheorem/Analytic/StrongChebyshev.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Strong Chebyshev estimate

This file specializes the local Dirichlet explicit formula and zero-sum
estimate to the unique character modulo one. It implements the natural-
endpoint estimate in the proof of `KoukoulopoulosDistributionPrimesPrelim2022`,
Theorem 8.1, printed p. 89. Semantic review: `SEM-579`.
-/

end

/-! ### Upstream module `BoundedGaps/PrimeNumberTheorem/Analytic/PrimeCounting.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Chebyshev and prime-counting asymptotics

This file converts the strong natural-endpoint Chebyshev estimate of SEM-579
to the ordinary prime-counting asymptotic. Prime powers are removed with
pinned Mathlib's `psi - theta` bound, and Abel summation is consumed through
Mathlib's prime-counting remainder. Semantic review: `SEM-580`.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/PrimeMertens.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A bounded-error prime Mertens estimate

This proves the arithmetic input needed by the `kappa = 1` specialization of
GGPY2009, Lemma 4.  The von Mangoldt harmonic sum is compared with
`log (n !) / n`; the contribution from non-prime prime powers is then removed
using its summability in pinned Mathlib.
-/

end
end

/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697PrimeHarmonic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Reciprocal-prime Mertens estimate for Erdős Problem 697

The pinned analytic dependency proves Mertens' estimate with logarithmic
prime weights.  Finite Abel summation removes that logarithm here.  The
result is the bounded-error form

`∑_{p ≤ x} 1/p = log (log x) + O(1)`,

with all constants quantified and no additional assumptions.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos69/PrimeEstimates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prime-counting and Mertens estimates for Erdős problem 69

This file packages the two elementary consequences of the prime number
theorem used in Section 5 of Tao--Teräväinen's proof:

* a dyadic interval contains `≫ P / log P` primes;
* the reciprocal-prime mass of `(L,U]` differs from
  `log (log U) - log (log L)` by a fixed absolute constant.

The second result uses the bounded-error reciprocal-prime Mertens theorem
already proved in `Erdos697PrimeHarmonic`.  In particular, none of the
statements below assumes a prime-distribution hypothesis.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos69/HalaszMean.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A finite Halász--Selberg mean bound for prime-avoidance functions

The equidistributed branch of Tao--Teräväinen's correlation theorem only
needs mean control for the nonnegative, completely multiplicative functions
which vanish on a finite packet of primes and equal one on all other primes.
For such functions the required endpoint is considerably more elementary
than the full complex Halász theorem: a one-level Selberg square gives

`sum_{n ≤ X} 1_{(n, ∏ p in P p) = 1}
    ≤ X / (1 + ∑ p in P, 1/p) + 2 * #P`.

This file proves that fully finite inequality and identifies its reciprocal
prime mass with the finite pretentious distance to the constant function.
There is no asymptotic or unproved analytic input in this module.
-/

namespace Erdos69.HalaszMean

noncomputable section

/-! ## Multiplicativity and the pretentious distance -/

/-! ## Exact finite divisor averages -/

/-! ## Mertens-window specialization -/

end

end Erdos69.HalaszMean

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRIntervalSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A finite prime-avoidance sieve on arbitrary intervals

The one-level Selberg square in `Erdos69.HalaszMean` is stated on a prefix.
For the medium and large prime-band factors in the cheap Halasz argument we
need the same estimate on an arbitrary interval.  Subtracting the exact
divisor counts at the two endpoints gives an error of at most one for each
linear divisor condition and for each pair of divisor conditions.  Thus the
only new endpoint loss is quadratic in the cardinality of the prime packet.

The last theorem below is the directly usable `L^2` form: the square mass of
any one-bounded complex coefficient, restricted to integers avoiding the
packet, is bounded by the length divided by the reciprocal-prime mass, plus
the explicit endpoint loss.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszSieveBands.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Sieve square-mass bounds for complementary prime bands

An arithmetic coefficient supported on integers all of whose prime factors
lie in a band `Q` automatically avoids every prime packet disjoint from
`Q`.  Combining this observation with the arbitrary-interval Selberg bound
gives the concrete `L²` estimate used for the medium and large factors in
the cheap Halász decomposition.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszBandLSeries.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# L-series product for the three-band Halász decomposition

This module promotes the positive-coefficient complementary-band
convolution to an exact `LSeries` identity.  It then iterates the identity
to obtain the small/medium/large product used in the cheap Halász argument,
for the ordinary (coprime) multiplicativity hypothesis of the MR theorem.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszBandDistance.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Pretentious distance across the three Halász prime bands

At a prime, exactly one of the three canonical band restrictions retains
the original coefficient and the other two vanish.  Consequently the sum
of their pretentious-distance terms is the original term plus `2/p`.  In
particular a nonpretentious coefficient has at least one band carrying one
third of its distance.  This is the pigeonhole input for choosing the
`L∞` factor in the cheap Halász proof.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/PrimeMertensInterval.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The bounded prime Mertens estimate on intervals

The natural interval `w <= p <= z` is represented by subtracting primes at
most `w - 1`.  Its logarithmic main term differs from the corresponding
difference of initial logarithms by one uniformly bounded adjacent-log term.
-/

end
end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszDistanceTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Quantitative tails of pretentious distance

This file gives the moving-cutoff estimate used in the varying-scale Halasz
argument.  It is derived from the proved bounded-error Mertens theorem for
`sum (log p) / p`; no asymptotic input is left as an assumption.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszDistancePropagation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Propagating MR nonpretentiousness to lower cutoffs

This file specializes the unconditional reciprocal-prime tail estimate to the
Archimedean twists occurring in the complex Matomaki--Radziwill theorem.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/CompletelyMultiplicative.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Circle-valued completely multiplicative functions

This file supplies the elementary algebraic and topological infrastructure used in the
compactness part of Tao's proof of the Erdős discrepancy theorem.

There is a small but important modeling point. A monoid homomorphism `ℕ →* Circle` is always
trivial: the absorbing element `0` forces every value to be `1`. Completely multiplicative
unit-circle-valued functions therefore live naturally on the positive naturals `ℕ+`. Equivalently,
one may define a function on all naturals and only demand multiplicativity on nonzero inputs.

The compact parameter space used here is the product of one copy of `Circle` for every natural
prime. A point in this product extends by the usual finite prime-exponent product. Each individual
value of the extension depends on finitely many prime coordinates and is therefore continuous.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos784/Erdos784Analytic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Analytic helpers for Erdős Problem 784

This file develops the elementary Hardy--Ramanujan upper-normal-order
estimate needed for the Schinzel--Szekeres boundary construction.  It is
kept separate from `Erdos784.lean` so that the finite sieve argument can be
checked independently.
-/

namespace Erdos784.Analytic

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## A finite Turán estimate for `Ω` -/

/-! It is more economical to estimate the distinct-prime count `ω` first and
then control `Ω - ω` by the convergent tail of prime powers. -/

/-! ## Reciprocal primes in a multiplicative short interval -/

end

end Erdos784.Analytic

end

/-! ### Upstream module `ErdosProblems/Erdos67/PrimeEstimates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-
Copyright (c) 2026 The Formal Conjectures Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors
-/

/-!
# Prime estimates for Erdős Problem 67

This file gives names local to the Erdős discrepancy development for the
prime-reciprocal estimates that occur in the analytic reduction.  There are
three inputs:

* the elementary Chebyshev--Abel upper estimate from `Erdos784`;
* the prime number theorem, used for a lower bound on a dyadic prime block;
* the bounded-error reciprocal-prime Mertens theorem proved for `Erdos697`.

The last part records a finite, uniform version of the exponentially weighted
tail estimate on the first multiplicative block.  This is deliberately stated
for finite sums, which is the form used by later truncation arguments.
-/

namespace Erdos67.PrimeEstimates

noncomputable section

/-! ## A dyadic lower bound from the prime number theorem -/

/-! ## Bounded-error Mertens estimates and a finite weighted tail -/

end

end Erdos67.PrimeEstimates

end

/-! ### Upstream module `ErdosProblems/Erdos67/EulerResidue.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Euler products and residue classes for Erdős 67

This file isolates the exact (as opposed to asymptotic) analytic identities
used in Section 4 of Tao's proof.  The coefficient `h` is represented by a
zero-preserving completely multiplicative map `ℕ →*₀ ℂ`; on positive
integers it has unit norm.  For `re s > 1` we prove absolute convergence,
the Euler product, Dirichlet-character expansion of a unit residue class, and
a uniform error lemma which reduces residue equidistribution to the
principal and nonprincipal twisted-series estimates.

The last reduction is intentionally quantitative and contains no hidden
analytic hypothesis.  In the eventual Erdős 67 assembly, its two hypotheses
are discharged by the pretentious prime-sum estimates: the principal twist
is compared with the singular series and the finitely many nonprincipal
twists are bounded uniformly.
-/

namespace Erdos67.EulerResidue

noncomputable section

/-! ## The special exponent `1 + 1 / log X` -/

/-! ## Finite pretentious distance -/

/-! ## Quantitative Euler-log comparison -/

/-! ## Dirichlet twists and exact unit-residue expansion -/

/-! ## Exact gcd reduction for arbitrary residue classes -/

/-! ## Quantitative uniform reduction -/

/-! ## Quantitative estimates for arbitrary residue classes -/

end

end Erdos67.EulerResidue

end

/-! ### Upstream module `ErdosProblems/Erdos67/EulerSubpower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The subpower error in the Euler--residue argument

The Euler-product comparison in the proof of Erdos problem 67 produces an
error of size `exp (C * sqrt (log log X))`, where `C` is fixed before `X`
tends to infinity.  This file records the precise asymptotic fact needed by
the residue-class argument: that error is little-oh of `log X`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/Dyadic.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite dyadic decomposition

This file provides the natural-number dyadic partition and scale-count bound
used in Akbary--Hambrook's treatment of the large third Vaughan term.

Source: `AkbaryHambrook2013v2`, Section 6, pp. 21--22, preceding equation
(6.13). Semantic review: `SEM-456`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/PrimeEulerTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
end

/-! ### Upstream module `ErdosProblems/Erdos67/Compactness.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Compactness of circle-valued completely multiplicative functions

This file packages the compactness step used in Tao's proof of the Erdős discrepancy theorem.
Completely multiplicative unit-circle-valued functions are modeled on the positive naturals:
using all of `ℕ` would make every monoid homomorphism trivial because `0` is absorbing.

The multiplicativity equations cut out a closed subspace of the compact product
`(ℕ+ → Circle)`.  Consequently the space of probability laws on these functions is compact,
and every sequence of laws has a weakly convergent subsequence.  The finite partial-sum-square
observables used in second-moment arguments are continuous, so their expectations pass to the
weak limit.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Stochastic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Stochastic circle-character partial sums

This file fixes the concrete probability space used in Tao's stochastic
reformulation.  A random completely multiplicative circle-valued function is
represented by a probability measure on the compact prime-coordinate space
`PrimeAssignment`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section3.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Tao's Section 3: the elementary van der Corput layer

This file formalizes the elementary part of Section 3 of Tao's proof of the
Erdős discrepancy theorem.  It deliberately does not postulate the deep
logarithmically averaged Elliott theorem.  The final extraction theorem below
takes whatever pointwise correlation upper bound a future Elliott module
provides as an explicit hypothesis.
-/

namespace Erdos67

/-! ## The logarithmic Elliott interface -/

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section4Probability.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Tao's Section 4: two-scale probability bookkeeping

This file contains no new analytic input.  It applies the measurable good-set
theorem from Section 3 at the two geometric scales `Y` and `Y ^ D`, intersects
the events, and keeps both pretentious approximations attached to the same
compact character.  The final frequency comparison is exposed as the precise
deterministic conclusion to be supplied by the twist-separation argument.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ExceptionalZeroAbsorption.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Exceptional-zero exponential absorption

This file isolates the scalar real-power calculation in Davenport's
Siegel--Walfisz argument. A Siegel-shaped zero gap at a modulus bounded by a
power of `log x` forces the exceptional numerator `x ^ beta` below an
`exp (-c * sqrt (log x))` error.

It does not prove the zero gap, bound the source's additional `1 / beta`
factor, or assert Siegel--Walfisz.

Sources: `DavenportMNTCh21Siegel1980`, equations (4)--(5), and
`DavenportMNTCh22SW1980`, equations (1)--(3). Semantic review: `SEM-465`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ExceptionalZeroDenominator.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Exceptional-zero denominator control

This file closes the denominator left open by SEM-465. A zero of the entire
regularized character product in the SEM-494 near-one region is real and at
least one half, so its inverse costs at most a factor two. The final theorem
composes this bound with the Siegel-shaped scalar absorption from SEM-465.

The dominant scalar quotient in the corrected exceptional main term is
`x^beta / beta`; Koukoulopoulos Theorem 12.4 omits this denominator, while
its proof, Exercise 12.2(a), and Davenport Ch. 22 equation (5) retain it.
Semantic review: `SEM-495`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletExceptionalZeroKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Exceptional Dirichlet zero kernels

This file isolates the at-most-singleton exceptional contribution left by the
nonexceptional zero-sum bound. The exact modified kernel retains the source
denominator `(x ^ beta - 1) / beta`; a supplied globally uniform Siegel-shaped
gap then absorbs its positive majorant.

No exceptional zero or Siegel gap is asserted to exist. Semantic review:
`SEM-538`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldCrossLevelCharacters.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Cross-level characters in Goldfeld's argument

Two primitive real characters in Theorem 12.9 can have different moduli.
Mathlib's cross-level product lifts them to the least common multiple of those
moduli.  This file records the exact distinctness, quadraticity,
nonprincipality, and conductor facts used before the four-factor Dirichlet
series is formed.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 12.9, printed
pp. 125--126.  Semantic review: `SEM-549`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/DirichletLFunctionClosedStripGrowth.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dirichlet L-functions on the Goldfeld strip

This file extends the primitive fixed-strip bound through the exact inducing
Euler product.  The resulting estimate covers the generally imprimitive
cross character in Koukoulopoulos, printed p. 126, Theorem 12.9.

Source: printed p. 110, equation (11.2), and printed p. 115, Exercise 11.1.
Semantic review: `SEM-556`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldCoefficient.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's four-factor coefficient

This file reconstructs the coefficient and initial half-plane series identity
in the proof of Koukoulopoulos Theorem 12.9, printed p. 126.  The two
individual characters retain their original levels; only their product is
formed at the canonical least-common-multiple level.  The later Mellin cutoff
and contour argument are deliberately separate.

Semantic review: `SEM-551`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldMellinInversion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Smooth Mellin inversion for an absolutely convergent L-series

This file proves the generic form of Koukoulopoulos equation (7.8).  The
vertical integral is a Bochner integral over the real line, so the source
factor `1 / (2 * pi * I)` becomes `1 / (2 * pi)` after upward
parameterization.

Semantic review: `SEM-553`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldPlateauMellin.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's smooth plateau and Mellin boundary

This file freezes the fixed smooth cutoff used in the proof of
Koukoulopoulos Theorem 12.9.  The cutoff is constructed independently with
Mathlib's smooth separation theorem.  Its restriction to the nonnegative
half-line is one on `[0, 1]`, takes values in `[0, 1]`, and vanishes from `2`
onwards.  The raw Mellin transform is only used on `Re(s) > 0`; continuation
and the vertical decay estimate are represented by the explicit contract below
and are kept separate from the later sum/integral interchange.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 73--74,
80, and 125--126.  Semantic review: `SEM-552`.
-/

noncomputable section

namespace BoundedGaps.Maynard

/-! The source-facing continuation is packaged as explicit data.  The companion
Schwartz/Fourier module supplies the fixed-line decay field. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldPlateauMellinDecay.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vertical decay for the Goldfeld Mellin candidate

The logarithmic substitution in the Mellin transform turns the derivative
weight into the Fourier transform of a compactly supported smooth function.
This file is intentionally separate from the cutoff/continuation contract:
the Schwartz estimate is the only remaining analytic input in SEM-552.

Semantic review: `SEM-552`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldMellinPositiveLine.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Positive-line integrability of the Goldfeld Mellin transform

The generic inversion theorem needs the raw Mellin transform to be integrable
on its full positive vertical line.  We prove this by writing the derivative
Mellin transform as the Fourier transform of a compactly supported smooth
logarithmic kernel.

Semantic review: `SEM-553`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldSmoothedSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's smoothed four-factor sum

This file specializes smooth Mellin inversion to the shifted four-factor
coefficient in the proof of Koukoulopoulos Theorem 12.9.  It
defines the source integral `I_alpha` with the continued Mellin transform and
proves the exact initial identity `S = I_2`.

Semantic review: `SEM-553`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RiemannZetaClosedStripGrowth.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Riemann zeta on the Goldfeld strip

The existing radius-four estimate for the entire function `riemannZeta₁` is
extended to its enclosed disk by the maximum-modulus principle.  High
ordinate then transfers the result to ordinary zeta.

Source: Koukoulopoulos, printed pp. 66--67, Theorem 6.3.
Semantic review: `SEM-556`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldFourFactorClosedStrip.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's four-factor function on the contour strip

This file combines the ordinary-zeta and arbitrary-character growth bounds at
the original character levels.  In particular, the cross character remains
at level `lcm(q1,q)` and may be imprimitive.

Source: Koukoulopoulos, printed p. 126, proof of Theorem 12.9.
Semantic review: `SEM-556`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldLeftLineBounds.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld bounds on the left contour line

The shifted four-factor function is controlled at every height on
`Re(s) = -1`.  At low height ordinary zeta is recovered from its entire
regularization using the fixed distance from the pole.  Combining this with
the fixed-line Mellin decay retains the exact source factor `x⁻¹`.

Source: Koukoulopoulos, printed p. 126, proof of Theorem 12.9.
Semantic review: `SEM-558`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldLeftLineIntegral.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's complete left-line integral

The raw contour integrand is continuous and absolutely integrable on the
complete line `Re(s) = -1`.  Its normalized upward vertical integral has the
source-scale bound `C * q^A / x`.

Source: Koukoulopoulos, printed p. 126, proof of Theorem 12.9.
Semantic review: `SEM-558`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldLocalCancellation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld local cancellation and shifted-zeta residue

This file fills the canceled Mellin pole in Koukoulopoulos Theorem 12.9 with
Mathlib's divided slope. It then isolates the shifted zeta pole at
`s = 1 - beta` and proves its exact source residue. It does not move a contour
or assert that the residue is nonzero.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 55--56,
73--74, and 124--126. Semantic review: `SEM-555`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldMellinStripDecay.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Uniform Mellin decay on Goldfeld's contour strip

The logarithmic Mellin kernel has one fixed compact support for every real
part in `[-1,2]`.  Leibniz bounds its derivatives uniformly in that parameter,
and the Fourier derivative identity gives arbitrary high-ordinate decay.

Source: Koukoulopoulos, printed pp. 73--74, equations (7.6)--(7.7), and
printed p. 80, Exercise 7.2(c). Semantic review: `SEM-556`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldHorizontalEdge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld horizontal-edge decay

The closed-strip growth and Mellin estimates are combined on the real-part
interval `[-1,2]`.  The filled numerator supplies interval integrability; on
the nonzero high horizontal lines it agrees with the raw contour integrand.
The left-to-right lower integral is kept separate from the positively
oriented contour side, whose later consumer inserts a minus sign.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 58, 74,
125--127, especially (5.13), (7.9), and the proof of Theorem 12.9.
Semantic review: `SEM-557`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldContourRectangle.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's finite contour rectangle

The entire Goldfeld numerator is split at the shifted-zeta pole by Mathlib's
filled divided slope. Cauchy kills that analytic remainder, while the exact
reciprocal-rectangle theorem evaluates the retained principal part. The final
identity is stated on the raw source integrand with all four orientations
visible.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 58 and 126,
especially (5.13) and the proof of Theorem 12.9. Semantic review: `SEM-559`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldHorizontalEdgeLimit.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld horizontal-edge integral limits

This file applies the pointwise envelope only after the raw horizontal paths
have been proved genuinely interval-integrable. It then retains the source
orientation while sending the upper and lower sides to zero.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 58, 74,
125--127, especially (5.13), (7.9), and the proof of Theorem 12.9.
Semantic review: `SEM-557`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldContourLimit.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's complete contour displacement

The raw right line is proved genuinely Bochner integrable from absolute
Dirichlet-series convergence and the already established Mellin integrability.
Both finite vertical edges then converge to their complete lines, and SEM-557
sends the source-oriented horizontal edges to zero. This turns SEM-559's exact
finite rectangle into `I_2 = residue + I_(-1)`.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 73--74 and
125--126, especially (7.9) and Theorem 12.9. Semantic review: `SEM-559`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ImprimitivePolyaVinogradovPrefix.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Polya--Vinogradov for imprimitive prefixes

This file proves the all-nonprincipal natural-prefix specialization of
KoukoulopoulosDistributionPrimesPrelim2022, Theorem 10.6, needed on printed
p. 125. The explicit factor `2` comes from pairing divisors of the quotient
of the modulus by the conductor; the source states only an absolute constant.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CharacterPartialSummation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Partial summation for nonprincipal character prefixes

This file derives the finite reciprocal Cauchy estimate and weighted-prefix
estimate used before the conditional `L(1, chi)` bridge on Koukoulopoulos,
printed p. 125. The finite statements and their endpoints are reviewed in
`SEM-543`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/NonprincipalLFunctionAbel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Abel continuation and the ordered value at one

This file specializes the bounded-prefix Abel continuation to every
nonprincipal character and identifies the natural reciprocal prefixes with
the analytic value `L(1, chi)`. The series is conditionally convergent, so the
statement deliberately uses finite prefixes and `Tendsto`, not an
unconditional infinite-sum interface. Semantic review: `SEM-544`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/NearOneLFunction.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Nonprincipal Dirichlet L-functions near one

The all-character Polya--Vinogradov prefix bound controls the Abel integral
after splitting it at the modulus.  A Cauchy circle then gives the explicit
real-axis derivative estimate needed for the weak real-zero gap.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 113,
Lemma 11.2, and printed p. 124, equation (12.11).  Semantic review:
`SEM-548`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticLValueCutoff.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Explicit cutoff arithmetic for the quadratic L-value bound

This file chooses a natural smoothing cutoff at the source scale
`q * (log q)^4` and proves the numerical inequalities used in Theorem 12.8.
All numerals are project-derived.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 124--125.
Semantic review: `SEM-547`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticZetaEulerMaclaurin.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The finite Euler--Maclaurin cutoff

This file proves the exact fractional-part identity used in the smoothed
quadratic-character calculation.  The source is Koukoulopoulos, preliminary
version, Theorem 1.10 (p. 15), specialized in the proof of Theorem 12.8
(pp. 124--125).  The real cutoff is kept explicit; no totalized division at
zero is used.

Semantic review: `SEM-545`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticZetaConvolutionSquare.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Quadratic zeta-convolution coefficients at squares

For a square-principal Dirichlet character, every even prime-power
coefficient of `1 * chi` is at least one. Multiplicativity then gives the same
lower bound at every positive square.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 124, proof of
Theorem 12.8. Semantic review: `SEM-539`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticZetaSmoothedSquareLower.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A smoothed quadratic convolution lower bound

For a square-principal Dirichlet character, the linearly smoothed finite sum
of the coefficients of `1 * chi` is bounded below by its bare square weights.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 124--125,
proof of Theorem 12.8. Semantic review: `SEM-540`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveConductorFibers.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive-character conductor fibers

This file formalizes the finite conductor classification used after the
centered `psi'` estimate in Akbary--Hambrook2013v2, Section 7, p. 25. A
positive-level character is partitioned by its conductor, and each conductor
fiber is equivalent to the primitive characters at that conductor. The later
`1 / phi (k * d)` weighting, least-prime cutoff, and analytic mean value are
deliberately outside this finite module.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PositiveDivisorPairReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Positive divisor-pair reindexing

This file isolates the finite index change on Akbary--Hambrook2013v2,
Section 7, p. 25. A positive modulus and one of its divisors are reindexed by
the ordered pair `(d,k)` with modulus `d*k`. The first coordinate is reserved
for the future primitive conductor. The centered character sum, its
conductor-one vanishing, the totient weight, and the least-prime-factor cutoff
are deliberately not built into this generic finite layer.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticZetaDirectEulerRemainder.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Direct Euler remainder for the quadratic zeta cutoff

The finite divisor reindex and the source-facing Euler--Maclaurin identity are
proved separately from the later swapped-integral estimate.  This keeps the
positive-factor endpoint and every complex/real coercion visible.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 12.8,
pp. 124--125.  Semantic review: `SEM-545`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticZetaSwappedEulerRemainder.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Swapping the fractional-part Euler remainder

The direct finite sum of integrals from SEM-545 is rewritten as one integral
over `(0,X]`.  The source cutoff is `min X floor(X/t)` for positive `t`; the
representative at zero is arbitrary because the integration set is `Ioc 0 X`.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 124--125.
Semantic review: `SEM-546`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticZetaLFunctionComparison.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Comparison with the ordered value at one

The direct Euler expansion and the ordered reciprocal-prefix estimate give a
quantitative comparison with `L(1, chi)`.  The theorem leaves the swapped
Euler remainder as an explicit hypothesis; this is the bridge consumed by the
later analytic lower-bound route.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 124--125.
Semantic review: `SEM-546`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticZetaSquareScaleLower.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Square-root scale of the smoothed square sum

The bare square weights in the linearly smoothed quadratic convolution have
an explicit square-root lower bound. The constant is sharp on the stated
natural-endpoint range.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 125, proof
of Theorem 12.8. Semantic review: `SEM-541`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticLValueLowerBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Effective lower bound for quadratic L-values at one

The positive smoothed quadratic convolution is compared with its
`L(1, chi)` main term at the explicit cutoff from `QuadraticLValueCutoff`.
This gives a weak but fully effective lower bound, uniformly for primitive
and imprimitive square-principal nonprincipal characters.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 124--125,
Theorem 12.8. Semantic review: `SEM-547`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/QuadraticRealZeroGap.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Effective real-zero gap for quadratic Dirichlet L-functions

The near-one derivative estimate is integrated along the real axis and
combined with the effective positive lower bound for `L(1, chi)`.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed pp. 124--125,
equations (12.11)--(12.12) and Theorem 12.8.  Semantic review: `SEM-548`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldLValueUpper.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The equation-(12.11) L-value upper bound

The near-one mean-value estimate and the all-nonprincipal value estimate are
combined into one source-shaped bound valid for every real zero at or below
one.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 124,
equation (12.11). Semantic review: `SEM-550`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldMellinPositiveBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld Mellin transform on the positive real axis

The fixed plateau is supported in `[0, 2]` and bounded by one.  Integrating
the resulting power majorant gives the quantitative estimate used in
Goldfeld's proof of Koukoulopoulos Theorem 12.9.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 126.
Semantic review: `SEM-560`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldSmoothedSumLowerBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's smoothed-sum lower bound

This file proves the elementary positivity step in Koukoulopoulos Theorem
12.9, printed p. 126.  The cutoff makes the sum finite, every summand is
nonnegative, and the summand at one is exactly one.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 12.9, printed
p. 126.

Semantic review: `SEM-554`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldQuantitativeResidue.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Quantitative bounds for Goldfeld's contour residue

The exact contour identity first gives a lower bound for the residue after the
left line is made small.  The residue's four explicit factors then give the
matching upper bound used in Koukoulopoulos Theorem 12.9.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 126.
Semantic review: `SEM-560`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldDistinctLValueLower.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's distinct-character L-value lower bound

One global scale choice makes the complete left line smaller than one half.
Combining the resulting residue lower bound with its explicit upper bound
gives the pairwise quantitative L-value estimate used in the proof of
Koukoulopoulos Theorem 12.9.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, printed p. 126.
Semantic review: `SEM-560`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GoldfeldExceptionalCharacter.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Goldfeld's global exceptional character

Primitive real nonprincipal characters at varying moduli are packaged in one
dependent type.  The quantitative pairwise bounds from SEM-550 and SEM-560
then show that, for each positive exponent, at most one such character has a
zero in the corresponding near-one region.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 12.9, printed
pp. 125--127. Semantic review: `SEM-561`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SiegelZeroFreeRegion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Siegel's real-character zero-free region

The optional primitive exception from Goldfeld's argument is a single fixed
character.  Its explicit weak zero gap therefore removes it after a
noncomputable shrinking of the common constant.  Equation (11.2) then
transports the result from primitive conductors to arbitrary character levels.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 12.10, printed
p. 127, and equation (11.2), printed p. 110. Semantic review: `SEM-562`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SiegelExceptionalZeroKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Siegel control of the exceptional zero kernel

Siegel's real-character zero-free region supplies the uniform strict gap
required by the exceptional-kernel estimate. The constant is halved before
contraposition so that the nonvanishing region gives the strict zero bound
consumed by the kernel argument.

Source: `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 12.10, printed
p. 127, and Theorem 12.4, printed pp. 121--122. Semantic review: `SEM-563`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SiegelWalfisz.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Siegel--Walfisz for nonprincipal character twists

This file composes the arbitrary-character explicit formula, the complete
exceptional/nonexceptional zero partition, and Siegel's exceptional-kernel
bound at the source height `exp (sqrt (log x))`.

Sources: `KoukoulopoulosDistributionPrimesPrelim2022`, Theorems 11.3, 12.4,
and 12.10, and `DavenportMNTCh22SW1980`, equations (2)--(3). Semantic review:
`SEM-564`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/TwistSeparation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Separation of bounded-conductor character twists

This file isolates the finite analytic statement used in the frequency-reduction step of
Tao's proof of the Erdős discrepancy theorem.  Everything below is a finite sum.  In
particular, no infinite Euler product is hidden in the definitions.

For characters `χ` and `χ'` and a real frequency difference `v`, the relevant correlation is

`sum_{p ≤ Y} Re (χ(p) * conj (χ'(p)) * p^(-i v)) / p`.

The corresponding squared pretentious distance is exactly the reciprocal-prime mass minus
this correlation.  The lemmas in this file prove that identity, its compatibility with the
twists defined in `Pretentious.lean`, and the complete finite deduction of twist separation
from a uniform upper bound for the correlation.

The imported BoundedGaps development supplies de la Vallée Poussin zero-free regions,
Dirichlet explicit formulas, and Siegel--Walfisz.  Tao's polynomial-height range additionally
requires the Vinogradov--Korobov-strength upper bound recorded by
`PolynomialHeightPrimeCorrelationBound` below.  We deliberately define that proposition but
do not claim it as a theorem here: the point of the interface is to identify the exact analytic
statement still requiring proof, without introducing an assumption into any declaration.
-/

namespace Erdos67

noncomputable section

/-! ## The finite correlation and distance -/

/-! ## Putting two characters at a common level -/

/-! ## Removing the higher prime powers from an Euler factor -/

/-! ## Removing the harmless real damping -/

/-! ## A unit-disk triangle inequality -/

/-! ## Compatibility with the pretentious-distance definitions -/

/-! ## Mertens normalization -/

/-! ## The exact two-scale deterministic consumer -/

/-! ## Exact polynomial-height analytic interface -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/TwistSeparationAnalytic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Analytic reductions for polynomial-height twist separation

This file records the exact algebraic reductions used before the high-height
Dirichlet-series estimate.  In particular, it removes the coprimality side
condition from the quotient-character identity: at a prime dividing either
level, both sides vanish.
-/

namespace Erdos67

noncomputable section

/-! ## Finite Euler-logarithm reduction -/

/-! ## Removing the small real shift -/

/-! ## The exact remaining high-height estimate -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/TruncatedEulerLSeries.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Truncated Euler logarithms and Dirichlet L-functions

This file gives the exact comparison between the finite Euler logarithm used
in the polynomial-height twist-separation argument and the full Euler
product for a Dirichlet L-function.  The comparison is valid uniformly in
the character, endpoint, and height.  It isolates the sole remaining
elementary tail estimate as an explicit, absolutely convergent `tsum`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/EulerQuantitative.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Quantitative principal and nonprincipal Euler products

This file compares the Euler logarithm of a unit-valued completely
multiplicative function with the corresponding Dirichlet-character Euler
logarithm.  The comparison is uniform at the real exponents used in Tao's
argument.  Combined with the boundedness of a fixed nonprincipal Dirichlet
`L`-function, it is the analytic input for residue equidistribution.
-/

namespace Erdos67.EulerQuantitative

noncomputable section

/-! ## Uniform same-scale nonprincipal package -/

end

end Erdos67.EulerQuantitative

end

/-! ### Upstream module `ErdosProblems/Erdos67/HalaszCpowDeficit.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Complex powers in the Halász Euler deficit

This file records the exact factorization of the smoothed complex prime
weight on the line `s = σ + it`.  It also gives the elementary lower bound
which compares the smoothing factor at `σ = 1 + 1 / log X` with the
unsmoothed pretentious prime weight.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/HalaszLocalEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The local Euler estimate in Halasz's argument

This file extracts the pointwise real-part estimate which turns the logarithm
of a local Euler factor into its first prime term.  Its only analytic input is
the quadratic Taylor remainder already proved in `EulerResidue`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Euler-product suppression for the complex Halász argument

This file proves the Euler-product half of the complex Halász mean-value
theorem.  The key quantity is the loss in the real part of the linear Euler
term, relative to the zeta Euler product.  A finite amount of such loss on
the primes up to `X` suppresses the complete Dirichlet series by the
exponential of that loss, with an absolute prime-square error.

All statements below are unconditional consequences of the Euler product;
there is no mean-value theorem packaged as an assumption.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRMultiplicativeEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Euler suppression for merely multiplicative one-bounded coefficients

The complex MR theorem is stated for multiplicative functions, not only
completely multiplicative ones.  This file supplies the corresponding Euler
product estimate.  Higher prime powers are retained in each local factor and
cost an absolutely summable quadratic error.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszThreeBandEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Euler suppression in one of three prime bands

This is the quantitative pigeonhole step in the three-factor version of
the cheap Halász argument.  At every frequency at least one of the three
canonical prime-band factors inherits one third of the nonpretentious
distance of the original coefficient.  The ordinary-multiplicative Euler
estimate can therefore be applied to that factor, with no complete
multiplicativity assumption.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszThreeBandEnergy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Integrating a frequency-dependent three-band choice

The small Euler factor in the three-band argument can vary with the
frequency.  This file removes any measurable-selection issue: pointwise,
the square of the triple product is bounded by the sum of the three
pair-product squares, multiplied by the common `L∞` bound squared.  The
inequality is then integrated on a vertical segment.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszBands.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite three-band algebra for Halasz's theorem

The complete Euler product is used only for the prime band which supplies
the nonpretentious `L^∞` saving.  The other two bands are cut off at a
finite height.  This file proves that this operation does not alter any
coefficient below that height.  Thus a compactly supported Mellin window
may be estimated using one genuine Euler factor and two genuinely finite
Dirichlet polynomials, without comparing a complete `LSeries` with one of
its tails.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRAppendixLargeValues.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The prime-polynomial large-values mechanism in Appendix A

This file formalizes the finite combinatorial heart of Lemma 8 in
Matomäki--Radziwiłł, *Multiplicative functions in short intervals*, which is
also the large-values input used in Appendix A.3 of
Matomäki--Radziwiłł--Tao, *An averaged form of Chowla's conjecture*.

If a Dirichlet polynomial supported on primes is raised to the `k`-th
power, its coefficient at `n` is a sum over ordered prime `k`-tuples with
product `n`.  Unique factorization implies that every such fiber has at
most `k!` elements.  Cauchy--Schwarz then bounds the coefficient square
mass by `k!` times the `k`-th power of the original square mass.  Combining
this with the already proved continuous Montgomery--Vaughan theorem gives
an unconditional high-moment estimate.

There is no analytic proposition or mean-value assumption in this file.
-/

namespace Erdos67

noncomputable section

/-! ## The power identity for logarithmic Dirichlet polynomials -/

/-! ## The continuous high-moment estimate -/

/-! ## Weighted prime-polynomial specialization -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaChainRatio.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The beta-100 ratio along a Rosser stopping chain

This file isolates the real-variable inequality behind the least-prime
estimate for a beta-100 boundary chain.  The proof is most transparent in
terms of the unused stopping ``budget``

`B j = S * L - ∑ i < j, a i`.

Moving backwards by two places adds at most twice the earlier logarithm to
the budget.  A passing prefix says that this new budget is at least `101`
times that logarithm.  Thus the factor lost at each backwards two-step is
exactly `101 / 99`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/RosserCore.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The finite Buchstab core of the Rosser sieve

This file isolates the exact combinatorial recursion behind upper and lower
Rosser weights.  It is independent of primes and of asymptotic estimates.
An ordered list is viewed as a descending list of possible sieve primes.
`buchstabChildren l` records every possible next selected prime together with
the smaller primes which may follow it.

At an upper node we may discard children which fail a stopping predicate; at
a lower node all children are retained.  The two evaluators alternate.  The
finite Buchstab identity then proves that the resulting lower evaluator is at
most the full Euler product and the upper evaluator is at least it.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaSieveTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Numerical tails for the beta-sieve fundamental lemma

This file contains no sieve combinatorics.  It packages the numerical step
used after the boundary-chain argument: if chains of length `r` have normalized
mass at most `A * C^r / r!`, then the contribution of all chains beginning at
a sufficiently large depth is arbitrarily small.

For the application to Erdős problem 851 we fix beta to `100` and dimension at
most two.  The factor `200` in `beta100ChainMajorant` is therefore
`beta * kappa`; the remaining natural parameter `c` is the constant furnished
by the dimension estimate and the lower bound for the least prime in a
boundary chain.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/BrunSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Lower-bound sieve infrastructure for Erdős problem 387

Mathlib's `SelbergSieve` file supplies the upper-bound half of the abstract
sieve but does not define lower Möbius weights.  This file proves the exact
dual inequality.  It also records the elementary Bonferroni calculation
behind the odd Brun truncation.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaSieveFundamental.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite beta-sieve weights

This file turns the recursive Buchstab evaluators in `RosserCore` into
explicit finite coefficient lists.  It is the algebraic layer needed before
the quantitative Rosser boundary estimate is applied.
-/

namespace Erdos851

namespace BetaSieveFundamental

/-! ### Explicit first-failure chains and the quantitative bridge -/

end BetaSieveFundamental

end Erdos851

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaSieveFailureCombinatorics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Combinatorics of beta-sieve first-failure chains

This file contains the purely finite facts needed to pass from the explicit
`upperFailureTerms` and `lowerFailureTerms` lists to elementary-symmetric
majorants.  No density or product-ratio assumption occurs here.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/FiniteCombinatorialSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A finite combinatorial lower sieve

This file isolates the stopping identity behind the lower half of the
Rosser--Iwaniec combinatorial sieve.  The list of local factors is written in
increasing order.  Thus the prefixes of the usual decreasing chain are the
suffixes of a selected sublist.
-/

namespace Erdos851.FiniteCombinatorialSieve

/-! ## The mirrored upper combinatorial sieve -/

end Erdos851.FiniteCombinatorialSieve

end

/-! ### Upstream module `UnitFractions/ForMathlib/IntegralRPow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
This file is mostly a compatibility layer for the old Lean 3 `for_mathlib/integral_rpow` file.
All of the main half-line `rpow` lemmas are now available in Mathlib 4 under standard names.
-/

end
end

/-! ### Upstream module `UnitFractions/ForMathlib/Misc.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

open _root_.Real in
lemma _root_.Real.le_rpow_self_of_one_le {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) :
    x ≤ x ^ r :=
  self_le_rpow_of_one_le hx hr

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

end

/-! ### Upstream module `UnitFractions/ForMathlib/BasicEstimates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
noncomputable section

open _root_.Asymptotics _root_.Filter _root_.Finset _root_.MeasureTheory _root_.Real _root_.Set
open scoped _root_.Chebyshev Nat.Prime _root_.Topology

/-!
This file contains the Lean 4 statement port of the old Lean 3
`for_mathlib/basic_estimates` file.

When a result already exists upstream in Mathlib 4, this file prefers the
Mathlib version instead of reintroducing a duplicate local theorem.
-/

theorem tendsto_log_coe_at_top : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_log_log_coe_at_top : Tendsto (fun x : ℕ => log (log (x : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_coe_at_top

theorem log_le_log_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log x ≤ log y :=
  Real.strictMonoOn_log.monotoneOn (by simpa) (by simpa using lt_of_lt_of_le hx hxy) hxy

theorem trivial_divisor_bound {n : ℕ} : (ArithmeticFunction.sigma 0 n : ℝ) ≤ n := by
  exact_mod_cast (show ArithmeticFunction.sigma 0 n ≤ n by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact Nat.card_divisors_le_self n)

lemma exp_sub_mul {x c : ℝ} {hc : 0 ≤ c} : c - c * log c ≤ exp x - c * x := by
  rcases eq_or_lt_of_le hc with rfl | hc
  · simp [(Real.exp_pos _).le]
  suffices hmain : Real.exp (Real.log c) - c * Real.log c ≤ Real.exp x - c * x by
    rwa [Real.exp_log hc] at hmain
  have h₁ : Differentiable ℝ (fun x ↦ Real.exp x - c * x) :=
    Real.differentiable_exp.sub (differentiable_id.const_mul _)
  have h₂ : ∀ t, deriv (fun y ↦ Real.exp y - c * y) t = Real.exp t - c := by
    intro t
    change deriv (Real.exp - fun y : ℝ ↦ c * y) t = Real.exp t - c
    simpa using ((Real.hasDerivAt_exp t).sub ((hasDerivAt_id t).const_mul c)).deriv
  cases le_total (Real.log c) x with
  | inl hx =>
      have hmono : MonotoneOn (fun y ↦ Real.exp y - c * y) (Icc (Real.log c) x) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (Real.log c) x) h₁.continuous.continuousOn
          h₁.differentiableOn fun y hy => by
            rw [interior_Icc] at hy
            rw [h₂, sub_nonneg, ← Real.log_le_iff_le_exp hc]
            exact hy.1.le
      exact hmono (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
  | inr hx =>
      have hanti : AntitoneOn (fun y ↦ Real.exp y - c * y) (Icc x (Real.log c)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x (Real.log c)) h₁.continuous.continuousOn
          h₁.differentiableOn fun y hy => by
            rw [interior_Icc] at hy
            rw [h₂, sub_nonpos, ← Real.le_log_iff_exp_le hc]
            exact hy.2.le
      exact hanti (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx

lemma div_bound_aux1 (n : ℝ) (r : ℕ) (K : ℝ) (h1 : 2 ^ K ≤ n) (h2 : 0 < K) :
  (r : ℝ) + 1 ≤ n ^ ((r : ℝ) / K) := by
  transitivity (2 : ℝ) ^ (r : ℝ)
  · have hpow : (1 + (1 : ℝ)) ^ r = (2 : ℝ) ^ (r : ℝ) := by
      norm_num
    rw [← hpow, add_comm]
    simpa using (one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num : -2 ≤ (1 : ℝ)) r)
  · have hnonneg : 0 ≤ (2 : ℝ) ^ K := by
      positivity
    refine le_trans ?_ (Real.rpow_le_rpow hnonneg h1 ?_)
    · rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_div_cancel₀ _ h2.ne']
    · exact div_nonneg (Nat.cast_nonneg _) h2.le

lemma bernoulli_aux (x : ℝ) : x + 1 / 2 ≤ 2 ^ x := by
  have h : (0 : ℝ) < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have h₁ :
      1 / Real.log 2 - 1 / Real.log 2 * Real.log (1 / Real.log 2) ≤
        Real.exp (Real.log 2 * x) - 1 / Real.log 2 * (Real.log 2 * x) := by
    apply exp_sub_mul
    simp only [one_div, inv_nonneg]
    exact h.le
  rw [Real.rpow_def_of_pos zero_lt_two, ← le_sub_iff_add_le']
  rw [← mul_assoc, div_mul_cancel₀ _ h.ne', one_mul] at h₁
  apply le_trans ?_ h₁
  rw [one_div (Real.log 2), Real.log_inv]
  simp only [one_div, mul_neg, sub_neg_eq_add]
  suffices h2 : Real.log 2 / 2 - 1 ≤ Real.log (Real.log 2) by
    field_simp [h]
    linarith
  transitivity (-1 / 2 : ℝ)
  · linarith [Real.log_two_lt_d9]
  · have hlog : (-1 : ℝ) ≤ 2 * Real.log (Real.log 2) := by
      simpa [Real.log_rpow h] using
        (Real.le_log_iff_exp_le (Real.rpow_pos_of_pos h _)).2 (by
          apply Real.exp_neg_one_lt_d9.le.trans
          apply le_trans _ (Real.rpow_le_rpow (by positivity) Real.log_two_gt_d9.le zero_le_two)
          · rw [Real.rpow_two]
            norm_num)
    nlinarith

lemma div_bound_aux2 (n : ℝ) (r : ℕ) (K : ℝ) (h1 : 2 ≤ n) (h2 : 2 ≤ K) :
  (r : ℝ) + 1 ≤ n ^ ((r : ℝ) / K) * K := by
  have h4 : ((r : ℝ) + 1) / K ≤ 2 ^ ((r : ℝ) / K) := by
    transitivity (r : ℝ) / K + 1 / 2
    · rw [add_div]
      simp only [one_div, add_le_add_iff_left]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 h2
    · exact bernoulli_aux _
  have hK0 : 0 < K := by
    positivity
  transitivity (2 : ℝ) ^ ((r : ℝ) / K) * K
  · rwa [← div_le_iff₀ hK0]
  · apply mul_le_mul_of_nonneg_right _ hK0.le
    exact Real.rpow_le_rpow (by positivity) h1 (div_nonneg (Nat.cast_nonneg _) hK0.le)

lemma divisor_function_exact {n : ℕ} :
  n ≠ 0 → ArithmeticFunction.sigma 0 n = n.factorization.prod (fun _ k ↦ k + 1) := by
  intro hn
  change ArithmeticFunction.sigma 0 n = n.primeFactors.prod (fun p ↦ n.factorization p + 1)
  simpa [ArithmeticFunction.sigma_zero_apply] using (Nat.card_divisors hn)

lemma divisor_function_div_pow_eq {n : ℕ} (K : ℝ) (hn : n ≠ 0) :
  (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) ^ K⁻¹ =
    n.factorization.prod (fun p k ↦ (k + 1) / ((p : ℝ) ^ ((k : ℝ) / K))) := by
  change
      (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) ^ K⁻¹ =
        n.primeFactors.prod
          (fun p ↦ (n.factorization p + 1) / ((p : ℝ) ^ ((n.factorization p : ℝ) / K)))
  rw [div_eq_mul_inv]
  have hsigma : (ArithmeticFunction.sigma 0 n : ℝ) =
      n.primeFactors.prod (fun p ↦ (n.factorization p + 1 : ℝ)) := by
    exact_mod_cast (divisor_function_exact (n := n) hn)
  rw [hsigma]
  have hpow : (n : ℝ) ^ K⁻¹ =
      n.primeFactors.prod (fun p ↦ (p : ℝ) ^ ((n.factorization p : ℝ) / K)) := by
    calc
      (n : ℝ) ^ K⁻¹ = (((n.factorization.prod fun p k => p ^ k : ℕ) : ℕ) : ℝ) ^ K⁻¹ := by
        rw [Nat.prod_factorization_pow_eq_self hn]
      _ = (n.primeFactors.prod fun p ↦ ((p : ℕ) : ℝ) ^ (n.factorization p)) ^ K⁻¹ := by
        simp [Finsupp.prod]
      _ = n.primeFactors.prod (fun p ↦ (((p : ℕ) : ℝ) ^ (n.factorization p)) ^ K⁻¹) := by
        symm
        exact Real.finsetProd_rpow _ (fun p => ((p : ℕ) : ℝ) ^ (n.factorization p))
          (by intro p hp; positivity) _
      _ = n.primeFactors.prod (fun p ↦ (p : ℝ) ^ ((n.factorization p : ℝ) / K)) := by
        congr with p
        rw [← Real.rpow_natCast, ← Real.rpow_mul, div_eq_mul_inv]
        positivity
  rw [hpow]
  simpa [div_eq_mul_inv] using (show
    n.primeFactors.prod (fun p ↦ (n.factorization p + 1 : ℝ)) *
        n.primeFactors.prod (fun p ↦ ((p : ℝ) ^ ((n.factorization p : ℝ) / K))⁻¹) =
      n.primeFactors.prod
        (fun p ↦ (n.factorization p + 1 : ℝ) * ((p : ℝ) ^ ((n.factorization p : ℝ) / K))⁻¹) by
      rw [← Finset.prod_mul_distrib])

lemma anyk_divisor_bound (n : ℕ) {K : ℝ} (hK : 2 ≤ K) :
  (ArithmeticFunction.sigma 0 n : ℝ) ≤ (n : ℝ) ^ (1 / K) * K ^ ((2 : ℝ) ^ K) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [ArithmeticFunction.sigma_apply, Nat.divisors_zero, Nat.cast_zero, pow_zero]
    rw [zero_rpow]
    · simp
    · simpa [one_div] using inv_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_two hK))
  rw [show (n : ℝ) ^ (1 / K) = (n : ℝ) ^ K⁻¹ by rw [one_div], mul_comm]
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)]
  rw [divisor_function_div_pow_eq _ hn.ne']
  let s : Finset ℕ := n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ K)
  have hsubset : s ⊆ n.primeFactors := Finset.filter_subset _ _
  refine (Finset.prod_le_prod_of_subset_of_le_one hsubset ?_ ?_).trans ?_
  · intro i hi
    exact div_nonneg (Nat.cast_add_one_pos _).le (by positivity)
  · intro p hp hp'
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpbound : (2 : ℝ) ^ K ≤ p := by
      apply le_of_not_gt
      intro hlt
      exact hp' (by simp [s, hp, hlt])
    rw [div_le_iff₀]
    · simpa using div_bound_aux1 (p : ℝ) (n.factorization p) K hpbound (by linarith)
    · exact Real.rpow_pos_of_pos (by exact_mod_cast hpprime.pos) _
  refine (Finset.prod_le_prod ?_ ?_).trans ((Finset.prod_const K).trans_le ?_)
  · intro i hi
    exact div_nonneg (Nat.cast_add_one_pos _).le (by positivity)
  · intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors (hsubset hp)
    rw [div_le_iff₀]
    · simpa [mul_comm] using
        div_bound_aux2 (p : ℝ) (n.factorization p) K
          (by exact_mod_cast hpprime.two_le) hK
    · exact Real.rpow_pos_of_pos (by exact_mod_cast hpprime.pos) _
  · rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hsIcc : s ⊆ Finset.Icc 1 ⌊((2 : ℝ) ^ K)⌋₊ := by
      intro p hp
      have hp' : p ∈ n.primeFactors ∧ (p : ℝ) < (2 : ℝ) ^ K := by
        simpa [s] using hp
      rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_mem_primeFactors hp'.1, ?_⟩
      rw [Nat.le_floor_iff (by positivity)]
      exact hp'.2.le
    have hsle : s.card ≤ ⌊((2 : ℝ) ^ K)⌋₊ := by
      calc
        s.card ≤ (Finset.Icc 1 ⌊((2 : ℝ) ^ K)⌋₊).card := Finset.card_le_card hsIcc
        _ = ⌊((2 : ℝ) ^ K)⌋₊ := by
          rw [Nat.card_Icc]
          omega
    exact le_trans (by exact_mod_cast hsle) (Nat.floor_le (by positivity))

lemma log_log_mul_log_div_rpow {ε : ℝ} (hε : 0 < ε) :
  Tendsto (fun x : ℝ ↦ log (log x) * log x / x ^ ε) atTop (𝓝 0) := by
  refine IsLittleO.tendsto_div_nhds_zero ?_
  refine ((isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).mul_isBigO
    (isBigO_refl _ _)).trans ?_
  refine ((isLittleO_log_rpow_atTop (half_pos hε)).pow two_pos).congr' ?_ ?_
  · filter_upwards with x using by simp [sq]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_two, ← Real.rpow_mul hx, div_mul_cancel₀ ε two_ne_zero]

lemma divisor_bound₁ {ε : ℝ} (hε1 : 0 < ε) (hε2 : ε ≤ 1) :
  ∀ᶠ (n : ℕ) in atTop,
      (ArithmeticFunction.sigma 0 n : ℝ) ≤
        n ^ (Real.log 2 / log (log (n : ℝ)) * (1 + ε)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop := tendsto_log_coe_at_top
  have hx :
      Tendsto
        (fun n : ℕ =>
          2 * (log (log (log (n : ℝ))) * log (log (n : ℝ)) / log (n : ℝ) ^ (ε / 3)))
        atTop (𝓝 0) := by
    simpa using
      ((log_log_mul_log_div_rpow (div_pos hε1 zero_lt_three)).comp hl).const_mul 2
  have hε : 0 < Real.log 2 * ε / 2 := by
    exact half_pos (mul_pos (Real.log_pos one_lt_two) hε1)
  filter_upwards
    [tendsto_log_log_coe_at_top (eventually_ge_atTop ((Real.log 2 * (1 + ε / 2))⁻¹)),
      tendsto_log_log_coe_at_top (eventually_gt_atTop (0 : ℝ)),
      hl (eventually_gt_atTop (0 : ℝ)),
      tendsto_log_log_coe_at_top (eventually_ge_atTop (2 * Real.log 2 * (1 + ε / 2))),
      h (eventually_gt_atTop (0 : ℝ)),
      hx (Metric.closedBall_mem_nhds 0 hε)] with
    n hlln' hlln hln hlln'' hn hx'
  dsimp at hlln hlln' hln hlln'' hn
  set K : ℝ := log (log (n : ℝ)) / (Real.log 2 * (1 + ε / 2)) with hK
  have hpowK_pos : 0 < (2 : ℝ) ^ K := Real.rpow_pos_of_pos zero_lt_two _
  have hε' : 0 < Real.log 2 * (1 + ε / 2) := by
    exact mul_pos (Real.log_pos one_lt_two) (by linarith)
  have hpowK : (2 : ℝ) ^ K ≤ Real.log n ^ (1 - ε / 3) := by
    refine (Real.log_le_log_iff hpowK_pos (Real.rpow_pos_of_pos hln _)).mp ?_
    rw [Real.log_rpow zero_lt_two,
      Real.log_rpow hln, hK, mul_comm (Real.log 2), ← div_div,
      div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', div_le_iff₀]
    · have hfactor : 1 ≤ (1 - ε / 3) * (1 + ε / 2) := by
        nlinarith [hε1, hε2]
      have hmain :
          log (log (n : ℝ)) ≤
            ((1 - ε / 3) * (1 + ε / 2)) * log (log (n : ℝ)) :=
        le_mul_of_one_le_left hlln.le hfactor
      nlinarith [hmain]
    · linarith
  have hlogK : log K ≤ 2 * log (log (Real.log n)) := by
    have haux : log ((Real.log 2 * (1 + ε / 2))⁻¹) ≤ log (log (Real.log n)) := by
      exact log_le_log_of_le (inv_pos.2 hε') hlln'
    rw [hK, div_eq_mul_inv, Real.log_mul hlln.ne' (inv_ne_zero (ne_of_gt hε')), two_mul]
    linarith
  have hK₂ : 2 ≤ K := by
    rwa [le_div_iff₀ hε', ← mul_assoc]
  have hK₀ : 0 < K := zero_lt_two.trans_le hK₂
  have hK' : 0 < K ^ ((2 : ℝ) ^ K) := Real.rpow_pos_of_pos hK₀ _
  refine (anyk_divisor_bound n hK₂).trans ?_
  refine (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hn _) hK')
    (Real.rpow_pos_of_pos hn _)).mp ?_
  rw [
    Real.log_mul (Real.rpow_pos_of_pos hn _).ne' hK'.ne', Real.log_rpow hn, Real.log_rpow hK₀,
    Real.log_rpow hn]
  have hmul :
      (2 : ℝ) ^ K * log K ≤
        Real.log n ^ (1 - ε / 3) * (2 * log (log (log (n : ℝ)))) :=
    mul_le_mul hpowK hlogK (Real.log_nonneg (one_le_two.trans hK₂)) (Real.rpow_nonneg hln.le _)
  have hsum :
      1 / K * log (n : ℝ) + (2 : ℝ) ^ K * log K ≤
        1 / K * log (n : ℝ) +
          Real.log n ^ (1 - ε / 3) * (2 * log (log (log (n : ℝ)))) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      add_le_add_left hmul (1 / K * log (n : ℝ))
  refine hsum.trans ?_
  rw [hK, one_div_div, ← div_mul_eq_mul_div]
  suffices hs :
      Real.log n ^ (1 - ε / 3) * (2 * log (log (log (n : ℝ)))) ≤
        Real.log 2 / log (log (n : ℝ)) * (ε / 2) * log (n : ℝ) by
    linarith
  suffices hs' :
      2 * (log (log (log (n : ℝ))) * log (log (n : ℝ)) / (log (n : ℝ) ^ (ε / 3))) ≤
        Real.log 2 * ε / 2 by
    rw [Real.rpow_sub hln, div_eq_mul_one_div, Real.rpow_one, div_mul_eq_mul_div,
      mul_comm _ (log (n : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hln.le
    rw [le_div_iff₀ hlln]
    field_simp at hs' ⊢
    simpa [mul_assoc] using hs'
  have hx'' :
      |2 * (log (log (log (n : ℝ))) * log (log (n : ℝ)) / log (n : ℝ) ^ (ε / 3))| ≤
        Real.log 2 * ε / 2 := by
    simpa [mem_closedBall_zero_iff, norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by positivity),
      abs_of_pos (Real.rpow_pos_of_pos hln _)] using hx'
  exact le_of_abs_le hx''

lemma divisor_bound {ε : ℝ} (hε1 : 0 < ε) :
  ∀ᶠ (n : ℕ) in atTop,
      (ArithmeticFunction.sigma 0 n : ℝ) ≤
        n ^ (Real.log 2 / log (log (n : ℝ)) * (1 + ε)) := by
  rcases le_total ε 1 with hε2 | hε2
  · exact divisor_bound₁ hε1 hε2
  · filter_upwards
      [divisor_bound₁ zero_lt_one le_rfl,
        tendsto_log_log_coe_at_top (eventually_ge_atTop (0 : ℝ)),
        eventually_ge_atTop (1 : ℕ)] with n hn hn' hn''
    refine hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn'') ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.log_nonneg one_le_two) hn')

lemma weak_divisor_bound (ε : ℝ) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in atTop, (ArithmeticFunction.sigma 0 n : ℝ) ≤ (n : ℝ)^ε := by
  rcases le_total (1 : ℝ) ε with hε1 | hε1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine trivial_divisor_bound.trans ?_
    exact Real.le_rpow_self_of_one_le (by exact_mod_cast hn) hε1
  · have hx : Tendsto (fun n : ℕ => Real.log 2 * 2 * (log (log (n : ℝ)))⁻¹) atTop (𝓝 0) := by
      simpa [mul_assoc] using
        (tendsto_log_log_coe_at_top.inv_tendsto_atTop).const_mul (Real.log 2 * 2)
    filter_upwards
      [divisor_bound zero_lt_one,
        eventually_ge_atTop (1 : ℕ),
        hx (Metric.closedBall_mem_nhds 0 hε)] with n hn hn' hx'
    have hx'' : |Real.log 2 * 2 * (log (log (n : ℝ)))⁻¹| ≤ ε := by
      simpa [mem_closedBall_zero_iff, norm_eq_abs] using hx'
    refine hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') ?_)
    rw [div_mul_eq_mul_div, div_eq_mul_inv]
    simpa [one_add_one_eq_two, mul_assoc, mul_left_comm, mul_comm] using le_of_abs_le hx''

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

end
end

/-! ### Upstream module `ErdosProblems/Erdos851/LocalEulerProducts.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Local Euler products for Erdős problem 851

This file verifies the local-density and sieve-dimension estimates used for
the one- and two-shift rough-residual sieves.  The one-shift local density is
`1 / p`.  For two shifts separated by `h`, it is `1 / p` when `p ∣ h` and
`2 / p` otherwise.

The inverse two-shift Euler product is bounded by the square of the one-shift
product times a uniformly bounded second-order correction.  The latter is a
`p⁻²` Euler product; comparison with all integers makes it telescope to a
quantity below `2`.  Combining this with the weak upper and lower forms of
Mertens' third theorem in `UnitFractions.ForMathlib.BasicEstimates` gives the
dimension-one and dimension-two product-ratio bounds required by the beta
sieve.
-/

namespace Erdos851

/-! ## Uniform second-order correction -/

/-! ## Mertens product ratios and sieve dimension -/

end Erdos851

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaStoppingGeometry.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Arithmetic geometry of Rosser first-failure chains

`RosserCore` builds selected prime chains in decreasing order.  In contrast,
`FiniteCombinatorialSieve.rosserStoppingPredicate` is stated on an increasing
chain, with its head (the smallest selected prime) receiving exponent
`beta + 1`.  This file supplies the reversal adapter and records the elementary
arithmetic consequences needed by the quantitative beta-sieve bridge.
-/

namespace Erdos851.BetaSieveFundamental

/-! ## Smallest-prime and two-step geometry -/

/-! ## Euler-product bounds at a logarithmic cutoff -/

/-! ## Concrete product-ratio depth estimates -/

end Erdos851.BetaSieveFundamental

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaChainLogBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# From Rosser stopping decisions to a logarithmic cutoff

This file instantiates `BetaChainRatio.terminal_ratio` on the logarithms of a
finite decreasing prime chain.  In particular, it supplies the conversion
between the natural-number stopping product and the real stopping functional;
the latter is deliberately kept out of the combinatorial recursion.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/EulerLogBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Logarithmic bounds for finite sieve products

The beta-sieve boundary estimate needs the elementary comparison between
the sum of local densities and the logarithm of the corresponding inverse
Euler product.  This file keeps that real-analysis bookkeeping independent
of the ordered-chain combinatorics.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaProductRatioDepth.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Product ratios imply beta-sieve depth bounds

This file supplies the missing finite bridge between an actual inverse
Euler-product estimate on a prefix of the ordered prime list and the mass of
the explicit first-failure terms at one depth.  In particular, the exported
theorems do not assume `HasDepthProductRatio`; they prove its pointwise
content from a product-ratio inequality.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/FiniteRecursiveBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The finite/recursive Rosser bridge

This file identifies the finite alternating sublist sums with the recursive
Buchstab evaluators.  The finite list is read in increasing order, while the
recursive evaluator reads its reverse.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/GeometricBetaTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The geometric tail in the beta-100 boundary-chain estimate

This file isolates the numerical part of the beta-sieve argument.  The actual
boundary-chain estimate has the shape

`A * c^(κ*r) * (log A + κ*r*log c)^r / r!`,

where `κ ≤ 2`.  The same-parity Rosser stopping rule contributes `101/99`
over a two-position advance (and hence is covered by `(100/99)^2`), but this
helper deliberately uses the stronger, parity-free inflation
`c = (β+1)/(β-1) = 101/99` at every depth.  Unlike a fixed-constant
exponential-series bound, the base inside the `r`-th power grows linearly in
`r`.  The factorial still wins: the elementary lower bound implicit in the
exponential series leaves the geometric base

`c^2 * 3 * log c * exp 1 < 1/4`.

The results below give eventual termwise domination by `A * (1/4)^r`,
summability, explicit finite and infinite shifted-tail bounds, and tails below
an arbitrary positive tolerance.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/RosserBoundaryEstimate.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# From Rosser boundary errors to beta-sieve main terms

This file records the last algebraic step of the finite fundamental lemma.
The combinatorial sieve gives exact identities

`lowerMainTerm = V - lowerBoundaryError` and
`upperMainTerm = V + upperBoundaryError`.

Consequently a bound for either boundary error after division by the positive
Euler product `V` immediately gives the usual multiplicative main-term
estimate.  We also package the application of the numerical beta-100 tail,
and record the elementary fact that a failed stopping chain at level
`D = y^S` has length greater than `S - beta`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/ConcreteBetaCutoff.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Concrete cutoff prefixes for the beta-100 sieve

The beta-chain ratio selects, at each depth, an initial segment of the
decreasing prime list.  This file constructs that segment and proves its
one- and two-dimensional inverse Euler-product estimates.
-/

namespace Erdos851.BetaSieveFundamental

/-! ### Finite ascending-list formulation -/

end Erdos851.BetaSieveFundamental

end

/-! ### Upstream module `ErdosProblems/Erdos851/FiniteBetaProductRatio.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite beta-sieve main terms from prefix product ratios

This is the final reversal adapter: the concrete prefix Euler-product
hypotheses proved in `BetaProductRatioDepth` are transported to the increasing
list convention of `FiniteCombinatorialSieve`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/FiniteSieveApplication.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Applying the finite combinatorial sieve

This file performs the finite coefficient and remainder bookkeeping needed
to apply the stopped lower and upper inclusion--exclusion sums to a weighted
finite set.  It is deliberately independent of the analytic estimate for
the beta-sieve boundary.
-/

namespace Erdos851.FiniteSieveApplication

/-! ## Bounding the accumulated remainder by the square of the level -/

/-! ## Specialization to `BoundingSieve` -/

end Erdos851.FiniteSieveApplication

end

/-! ### Upstream module `ErdosProblems/Erdos387/BrunMainTerm.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Quantitative finite Euler products for Brun's sieve

The qualitative proof uses an odd Brun truncation whose depth is allowed to
grow (while `k` remains fixed).  This file isolates the elementary finite
probability estimate behind that argument: truncating the subset expansion of
an Euler product has an error bounded by the positive tail, and a powers-of-two
moment bounds that tail.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/CoverAlgebra.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Algebraic interface for the BNPZ covering construction

The analytic part of Bui--Naprienko--Pratt--Zaharescu constructs integers
`g i` dividing the consecutive factors `n - i`, with product `k!`.  This
file records, without any analytic assumptions, the exact consequence needed
for the binomial coefficient: after dividing the `i`-th factor by `g i`, the
remaining factors multiply to `n.choose k`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/AnalyticInputs.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Analytic inputs for the BNPZ covering theorem

This module derives the fixed-modulus estimates needed by the public BNPZ
covering construction from the repository's proof of the prime number theorem
in arithmetic progressions.  No result in this file is postulated.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/CoverLemma.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The fixed-parameter BNPZ covering lemma

Ported from the public `slavanaprienko/erdos-387` formalization and adapted to
the axiom-free `Erdos387.ANT.PNT_fixed_modulus` proved in
`AnalyticInputs.lean`.  The original two local heartbeat increases are not
used: this module checks under the repository's default limits.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/CoverBPZPrelude.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# BNPZ cover infrastructure before the uniform analytic input

This is the axiom-free prefix of the public `CoverBPZ.lean` development,
ported to Lean/Mathlib 4.33.  It contains the cover/certificate structures and
all construction and arithmetic lemmas preceding
`wideCoverBuildData_exists`, the first theorem that invokes the presently
missing growing-parameter shifted Siegel--Walfisz estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/QualitativeCover.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The unconditional fixed-parameter cover

The quantitative BNPZ theorem needs a cover whose weight grows with `k` and
whose constants are uniform in `k`.  Erdős Problem 387 itself only needs a
counterexample for each *fixed* endpoint.  The axiom-free covering lemma in
`CoverLemma.lean` is therefore already strong enough: after fixing the weight
`m`, it supplies arbitrarily large `k` and an exact absorber factorization on
an infinite arithmetic progression.

This file records that qualitative interface separately from the stronger
uniform cover in `CoverBPZConditional.lean`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/LocalDensity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Local sieve density for binomial coefficients

For a prime `p > k`, the denominator `k!` is invertible modulo `p`.
Consequently `p ∣ n.choose k` exactly when `n` lies in one of the `k`
classes `0, ..., k - 1` modulo `p`.  This is the exact local-density input in
BNPZ Proposition 6.1.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/CoverBPZConditional.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Conditional completion of the public BNPZ cover

Every theorem here is proved.  The sole unsolved analytic dependency is an
explicit argument `hSW : ShiftedSiegelWalfiszLower`; no declaration in this
module postulates that proposition.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/Section6Bridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Bridge from the public BPZ cover to the divisor-analysis interface

This file converts `BPZSection6Input` into the elementary
`CoverFactorization` consumed by the final Erdős 387 reduction.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/Section6Counting.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Exact finite counting interface for BNPZ Section 6

The analytic part of Sections 6--10 compares a sifted set `S` with its subset
`E` of integers whose binomial coefficient has a divisor in `(n / B, n]`.
This file gives those sets literal finite-set definitions and proves that the
strict cardinality inequality `E.card < S.card` supplies the exact
counterexample needed by Erdős Problem 387.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/SieveInstantiation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Instantiating the lower sieve on the covered binomial progression

This file constructs the literal `BoundingSieve` whose support consists of
the binomial coefficients attached to the unsifted progression candidates.
Its local density at a sieving prime is `k / p`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/QualitativeSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The fixed-parameter sieve on an unconditional absorber progression

The quantitative BNPZ argument needs estimates uniform while `k` grows.  For
Erdős Problem 387 we may instead freeze one unconditional absorber cover and
let only its progression parameter grow.  This file records the exact local
density and endpoint-error interface for that qualitative sieve.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Basic definitions for Erdős problem 851

This file isolates the source-faithful representation set so that the
arithmetic, sieve, and density layers can all use it without import cycles.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/Elementary.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Elementary tools for Erdős problem 851

This file contains the finite and density-theoretic part of the proof.  The
analytic sieve estimates can be supplied later as hypotheses to these lemmas.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/ShiftCandidates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-! Basic shifted products and sifted candidate sets used by both moments and sieves. -/

end

/-! ### Upstream module `ErdosProblems/Erdos851/SieveSpecialization.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# One- and two-shift interval sieves for Erdős problem 851

This file instantiates Mathlib's `BoundingSieve` on the dyadic interval
`(X, 2X]`.  A point `a` is represented by the product of its shifted
residuals.  For a squarefree divisor `d`, divisibility of that product is a
union of exactly `nuClasses shifts d` residue classes modulo `d`.

The interval has length exactly `X`.  We retain the sharp endpoint estimate
with error at most one per residue class; this is the finite input required
for both the one-shift and two-shift moment sieves.
-/

namespace Erdos851

namespace ShiftSieve

/-! ### A sharp interval-counting lemma -/

/-! ### `BoundingSieve` specialization -/

/-! ### Named one- and two-shift constructors -/

/-! ### Finite lower- and upper-sieve cardinality interfaces -/

end ShiftSieve

end Erdos851

end

/-! ### Upstream module `ErdosProblems/Erdos851/EndpointBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Endpoint alignment for the Erdős 851 sieve

The finite combinatorial sieve inherited from Erdős 387 uses primes in the
open interval `(z,Y)`.  The local Euler-product layer uses primes in the
half-open interval `(z,y]`.  Taking `Y = y + 1` makes these sets literally
equal.  This file records that equality and the resulting one- and two-shift
Euler-product identities.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/ConcreteBetaCardinality.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Concrete finite beta-sieve cardinality estimates

This module joins the concrete beta-100 main-term bounds to the finite
one- and two-shift interval sieves.  It aligns the ascending prime list with
the local Euler product, verifies Rosser support below `y ^ S`, controls the
CRT remainder by `(y ^ S) ^ 2`, and concludes estimates for the actual
finite candidate sets.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRTDensity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Density of the typical-factorisation set

This file contains the finite counting layer in the Matomäki--Radziwiłł--Tao
typical-factorisation argument.  It separates the elementary reduction from the analytic
sieve estimate: an integer is atypical exactly when it misses one of the selected prime
blocks, hence the atypical set is a finite union of sifted sets.  For one block we also identify
the sifted set with integers coprime to the product of the primes in that block and give the
standard complete-period upper bound in terms of Euler's totient.
-/

namespace Erdos67

noncomputable section

/-! ## Missing blocks and the finite union bound -/

/-! ## A missing block as a sifted set -/

/-! ## Transfer of the concrete beta sieve -/

/-! ## Source-style indexed prime blocks -/

/-! ## An interval `BoundingSieve` -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos438/Fourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Elementary finite Fourier analysis for Erdős problem 438

The character in this file is the literal exponential
`exp (2 * π * I * t * x / T)`.  Residues are used only internally to prove
orthogonality; in particular, no ring homomorphism `ZMod T → ℂ` is introduced.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/PrimeFourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Fourth moments of prime exponential sums

This file isolates the elementary finite-Fourier input needed in the prime
averaging part of the logarithmically averaged Elliott argument.  The central
identity is exact: the fourth moment of an unnormalised exponential sum is the
modulus times the number of ordered additive quadruples.  A no-wrap hypothesis
then turns congruence modulo the Fourier modulus into equality in `ℕ`.

The resulting estimate

`sum_t |sum_{p ≤ X} e_T(tp)|^4 ≤ T * pi(X)^3`

is deliberately elementary.  It is not the deeper restriction estimate used
to obtain sharp logarithmic savings, but it provides the fully checked
diagonal/additive-energy layer on top of which that analytic estimate must be
built.
-/

namespace Erdos67

noncomputable section

/-! ## Ordered additive quadruples -/

/-! ## Modular quadruples and no wrap-around -/

/-! ## Exact fourth-moment expansion -/

/-! ## Weighted fourth moments -/

/-! ## Prime specialization -/

/-! ## Prime-block restriction bounds

The prime averages in the entropy-decrement and Ramaré steps are supported
on intervals of primes rather than on prime prefixes.  The following
specializations package the general weighted estimate in exactly that form.
-/

/-! ## PNT-sized prime restriction endpoints -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffBlockTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Geometric block tails for Romanoff's series

This file isolates the elementary real-variable step in Romanoff's
convergence argument.  A fifth-moment estimate for the mass of all indices
whose order is at most `X` implies a geometric estimate for the weighted
mass in the order block `[32^j, 32^(j+1))`.  The base `32 = 2^5` makes the
fifth-root calculation algebraic.

All statements are finite.  They can therefore be applied before passing to
an infinite sum, without any countability or local-finiteness assumptions.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffSeries.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The order function in Romanoff's series

This file develops the elementary multiplicative-order interface used in the
Romanoff-series estimate for Erdős problem 851.  For an odd modulus `q`,
`twoOrder q` is the multiplicative order of `2` modulo `q`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffEulerBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A divisor Euler-product bound for Erdős problem 851

An odd squarefree divisor of a positive integer `D` is determined by a subset
of `D.primeFactors`.  Euler's product formula therefore bounds the sum of the
reciprocals of the totients of any finite collection of such divisors by the
full Euler product over `D.primeFactors`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffProductBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A finite Euler-product bound for Erdős problem 851

We prove the elementary estimate

`(∏ p ∈ P, p / (p - 1)) ^ 5 ≤ 8 * |P| ^ 2`

for every nonempty finite set of odd primes.  The proof inducts on the largest
prime.  Its only counting input is an injection that compresses the odd primes
below `a` into `Finset.range (a / 3)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffPartialSum.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A finite container for the initial Romanoff sum

If the order of `2` modulo an odd integer `q` is at most `X`, then `q`
divides the single integer

`D_X = ∏_{1 ≤ r ≤ X} (2^r - 1)`.

This file records that elementary observation and the polynomial bound
`ω(D_X) ≤ X²`.  Thus any estimate for squarefree divisors of one fixed
integer can be applied uniformly to all moduli in the initial segment of the
Romanoff series.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffConvergence.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Convergence of Romanoff's series

This file combines the finite Euler-product estimate with the geometric
order-block argument.  The result is the summability, with a quantitative
order tail, of

`1 / (phi(q) * ord_q(2))`

over odd squarefree moduli.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/SingularProductExpansion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Expansion of the truncated singular product

The Euler product `singularFactor h z y` expands over the squarefree products
of primes in the sieve interval `(z,y]`.  This file records the expansion in
the form needed when the factor is averaged over the difference `h`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRTSieveAdapter.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A consecutive-integer average for the two-prime singular factor

This is the small Euler-product estimate needed when the four-prime
representation count is grouped by the two prime differences.  It is kept
separate from the Erdős 851 power-of-two average: here the parameters range
over consecutive integers, so elementary counting of multiples gives a
uniform second moment.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/Scales.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Discrete dyadic scales for Erdős problem 851

Using powers of two throughout makes the level-of-distribution and roughness
inequalities literal inequalities between natural-number powers.  The beta
sieve will use `distributionLevel J = 2^(J/4)` and will remove primes below
`roughCutoff S J = 2^(J/(8*S))` (apart from a fixed initial segment).
-/

end

/-! ### Upstream module `ErdosProblems/Erdos851/EulerMass.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Euler-product mass at the roughness scale

The dimension-one Mertens estimate bounds the inverse one-shift Euler
product.  This file records the elementary inversion step that turns that
estimate into a lower bound for the first-moment scale
`J * localEulerProduct oneShiftDensity z Y`.

For the cutoff `Y = roughCutoff S J`, its logarithm is at most
`J * log 2 / (8*S)`.  Once `J` exceeds an explicit threshold depending on
the fixed lower endpoint `z`, the cutoff is also at least `z`.  Consequently
the first-moment Euler mass is eventually bounded below by a positive
quantity growing linearly in `S`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRTFourPrimeBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The four-prime upper-bound-sieve estimate

This file develops the representation-count input in (3.3) of
Matomäki--Radziwiłł--Tao.  The first part is entirely finite: additive
quadruples are regrouped by their (unsigned) prime differences, and prime
pairs are embedded in the two-shift sieve from `Erdos851`.
-/

namespace Erdos67

noncomputable section

/-! ## Difference fibres -/

/-! ## A fixed signed four-prime difference is bounded by energy -/

/-! ## Embedding a prime-pair fibre in the two-shift sieve -/

/-! ## The analytic factors in the pair sieve -/

/-! ## Summing the pair bound -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos69/MinorArc.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite minor-arc estimates

This file records the elementary Diophantine part of the minor-arc argument in
Tao--Teräväinen, Section 3.5.  Their fourth-moment expansion leads to sums of

`min (M / P) (1 / ‖α * n‖)`.

Here `‖x‖` denotes distance to the nearest integer.  At an integer the usual
geometric-sum estimate is the interval length, rather than Lean's value of
`0⁻¹`; `cappedInvDist` therefore treats distance zero separately.

The main estimates below are deliberately finite.  In particular, multiplication
by a numerator coprime to `q` merely permutes the `q` rational phases, and one
complete block costs at most the cap plus twice `q` times a harmonic sum.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRTVinogradov.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The finite Vinogradov minor-arc sum

This file packages the elementary Diophantine estimate used after the
fourth-moment expansion in the Matomäki--Radziwiłł--Tao argument.  An initial
interval is enlarged to a whole number of residue blocks modulo `q`; on each
block coprimality permutes the residues, while a rational approximation with
small total drift costs only a factor two in the harmonic tails.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRTMinorArc.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite minor-arc reductions for the MRT short-interval estimate

This file continues the corrected Ramaré expansion in `MRT.lean` through the
elementary finite part of Section 3 of Matomäki--Radziwiłł--Tao,
*An averaged form of Chowla's conjecture* (arXiv:1503.05121v3).

The proved results below cover four steps used there:

* an exact decomposition of a prime window into disjoint dyadic blocks;
* the finite Hölder reduction from an `ℓ¹` sum to a fourth moment;
* the exact expansion of that fourth moment into prime quadruples; and
* the geometric-progression bound for the remaining cofactor sum.

The remaining sections package the upper-bound-sieve and Vinogradov-lemma
estimate in equation (3.3) of the cited paper.
-/

namespace Erdos67

noncomputable section

/-! ## Disjoint dyadic blocks -/

/-! ## Finite Hölder and fourth-moment reduction -/

/-! ## Geometric sums -/

/-! ## The phase carried by one expanded prime quadruple -/

/-! ## The remaining analytic estimate -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRTTypicalReduction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Removing the atypical integers from an MRT short sum

This file proves the elementary exceptional-set reduction used before the Ramaré expansion.
Every omitted summand is charged to an atypical integer.  After averaging over starting points,
each atypical integer is charged at most once for each of the `H` possible shifts.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRMeanSquareTypical.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The typical-factorisation reduction for the complex MR mean square

The corrected complex Matomäki--Radziwiłł input concerns merely
multiplicative functions, whereas the convenient bilinear identity in
`MRTTypicalReduction` was stated for completely multiplicative functions.
This file supplies the two finite reductions needed before applying the
Dirichlet-polynomial estimates:

* an `L²` typical/atypical decomposition whose left-hand side is exactly
  `uncenteredShortIntervalMeanSquare`; and
* the corrected Ramaré expansion for a merely multiplicative function.  The
  latter keeps the terms `p ∣ n / p` as a separate prime-square error and
  factors `f (p * k)` only on the coprime main terms.

Both results are unconditional finite identities/inequalities.
-/

namespace Erdos67

noncomputable section

/-! ## The `L²` exceptional-set reduction -/

/-! ## Corrected Ramaré factorisation for multiplicative functions -/

/-! ## The prime-square error is sparse -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRCommonDenominator.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The cofactor denominator for merely multiplicative coefficients

The exact Ramaré identity for a merely multiplicative function has a
prime-square branch.  Away from that branch its denominator depends only on
the cofactor.  This file makes that replacement under the exact one-bounded
hypotheses of `MRComplexNonpretentiousMeanSquareInput`, and controls its
square-mean cost by the reciprocal-square tail of the selected primes.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRCofactorPerron.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Denominator-weighted Ramaré cofactor series

The denominator in the merely-multiplicative Ramaré identity is not an
innocent truncation of the original `LSeries`: its cofactor coefficient is
`f(k) / (1 + omega_P(k))`.  This file records the correct beta-average
representation.  Scaling the values at the selected primes by `u in [0,1]`
preserves ordinary multiplicativity, and

`1 / (1 + omega_P(k)) = integral u in 0..1, u ^ omega_P(k)`.

This gives an unconditional bridge from the denominator-weighted cofactor
factor to the Euler suppression estimates already proved for merely
multiplicative one-bounded coefficients.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRCofactorBlock.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Uniform selected-prime loss for a Ramaré block

The beta-average representation of the common Ramaré denominator scales
the coefficient at every selected prime.  Its pretentious-distance loss
is the reciprocal mass of those primes.  This file proves that the loss is
an absolute constant when the block lies between `L` and `(L-1)^2`,
independently of the ambient cutoff.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRPowerBlockDensity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A single power-sized block with explicit exceptional density

For the first Ramaré block `[L,(L-1)^K]`, the Mertens main term in the
beta-sieve estimate is exactly a constant divided by `K`.  This packages
that parameter choice while retaining the finite, eventually vanishing
sieve remainder.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRMeanSquareCommonReduction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Reduction of the complex MR input to the common-denominator energy

This file composes the typical/atypical decomposition with the exact
merely-multiplicative prime-square correction.  After this composition,
the only analytic quantity left is the square energy of the
common-denominator Ramaré sum.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRCommonCoefficient.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A single arithmetic coefficient for the common-denominator Ramaré sum

Although the cofactor presentation has a prime-dependent finite support,
it can be regrouped coefficientwise.  This file identifies the resulting
global arithmetic coefficient and shows that `commonRamareMeanSquare` is
an ordinary uncentered short-interval mean square of its restriction to the
typical set.  This is the exact input shape needed by a Mellin/Perron
Lemma-14 reduction.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszPerron.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A truncated Perron bridge for dyadic means

This file records the part of the Halász argument which passes from a
uniform bound for an absolutely convergent `LSeries` on a finite vertical
line to a bound for a dyadic coefficient sum.  The truncation errors are the
explicit errors from the BoundedGaps Dirichlet--Perron theorem; in particular,
no mean-value estimate is hidden in an interface proposition.

The result is a global dyadic-mean estimate.  It is useful in the major-arc
analysis, but is strictly weaker than the short-interval second-moment
statement `MRComplexNonpretentiousMeanSquareInput`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRShortIntervalFourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A finite Fourier majorant for short-interval second moments

The Matomaki--Radziwill argument applies large-value estimates to a product
of two finite Fourier polynomials.  This file supplies the exact finite
bridge.  We first prove Parseval for the ``forward-shift'' convolution on an
arbitrary finite abelian group.  We then embed the interval in a cyclic group
whose modulus is larger than every integer which occurs.  Consequently there
is no wraparound on the starting points in `(X,2X]`.
-/

namespace Erdos67

noncomputable section

/-! ## A no-wrap cyclic model of short intervals -/

/-! ## Continuous additive-polynomial form -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A finite Lemma-14 vertical mean-square reduction

This file isolates the Parseval/Perron-shaped reduction used in Lemma 14 of
Matomäki--Radziwiłł.  Everything here is finite.  The coefficient polynomial
is supported on one dyadic interval, and its vertical mean square is split
exactly into a central segment and finitely many dyadic shells.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRamarePerronProjection.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Mellin--Perron projection for the denominator-corrected Ramaré coefficient

The common-denominator Ramaré expression is the short sum of a single
Dirichlet-convolution coefficient.  This file identifies its complete
`LSeries` with the product of the selected-prime polynomial and the
denominator-weighted cofactor series.  It then applies the explicit Perron
theorem to the coefficient after the Mellin shift `n ^ (-1-it)`.  Thus the
finite polynomial on `(X,2X]` which occurs in `MRLemma14` is obtained from
the rectangular product on the shifted vertical line, with the exact
countable Perron error and endpoint correction exposed.
-/

namespace Erdos67

noncomputable section

/-! ## Mellin translation -/

/-! ## One-bounded common Ramaré coefficient -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRamareMeanSquare.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A finite Ramaré mean-square reduction

This file combines the corrected Ramaré identity with the continuous
mean-value theorem for finite Dirichlet polynomials.  The result is an
explicit, unconditional estimate for a Dirichlet polynomial supported on
integers having a prime divisor in a selected block.  The corrected
Ramaré denominator remains visible in the coefficient square mass.
-/

namespace Erdos67

noncomputable section

/-! ## A finite Cauchy--Schwarz reduction under the integral -/

/-! ## Corrected Ramaré rows -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteRamareFactorization.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite Ramaré factorisation on a dyadic interval

The complete-`LSeries` factorisation is not the finite factorisation used
in the Matomäki--Radziwiłł mean-value argument.  Here the coefficient on
`(Z,2Z]` is written as an exact prime--cofactor sum.  Enlarging the
prime-dependent cofactor supports to one common rectangle produces the
finite product to which a Dirichlet-polynomial mean-value theorem applies;
the only difference is an explicit boundary polynomial.

For a prime block `I=(L,U)` the common cofactor rectangle is

`Z/U < k ≤ 2Z/L`.

Thus its length has the required scale `Z/L`, rather than the length `Z`
of an unrestricted cofactor series.
-/

namespace Erdos67

noncomputable section

/-! ## Narrow subblocks with the full denominator retained -/

/-! ## Quantitative endpoint support and restricted coefficients -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteRamareLargeValues.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite large values for a denominator-corrected Ramaré rectangle

The complete cofactor `LSeries` is the wrong object for the finite
Matomäki--Radziwiłł large-values argument: its absolute tail loses the
crucial inverse long scale.  This file works only with finite supports.

The corrected common denominator gives an especially economical version
of the argument.  The coefficient of the first prime--cofactor product has
norm at most `1/n`.  The remaining prime factors are then added with the
finite `l¹ * l²` Young inequality.  Consequently the square coefficient
mass retains the inverse square of the lower product scale.
-/

namespace Erdos67

noncomputable section

/-! ## Finite multiplicative convolution -/

/-! ## Polynomial grouping and mean value -/

/-! ## The line-one Ramaré rectangle -/

/-! ## Vertical energy with the long scale retained -/

/-! ## Connection with the finite Ramaré factorisation API -/

/-! ## Bad-frequency restriction -/

/-! ## Integrated finite-cofactor mean value -/

/-! ## Good/bad product energy without a pointwise cofactor bound -/

/-! ## Recombination over a finite prime partition -/

/-! ## Removing a typical-support restriction near the Halász bands -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszBandL2.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite local square means for Halasz prime-band factors

The two non-selected factors in the finite Halasz decomposition have no
constant coefficient.  On a dyadic factor interval `(L,U]`, their harmonic
coefficients have square mass `L⁻²` times the Selberg-sieve square mass.
The finite Dirichlet-polynomial mean-value theorem then gives a completely
finite vertical `L²` estimate.  No complete L-series or tail occurs here.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszFixedBand.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A fixed finite-Halasz Euler band

Frequency-dependent selection among three Euler factors cannot be inserted
inside a smoothing integral.  Instead, take the selected band to contain
every prime up to a lower cutoff `Y`.  Its pretentious distance at `Y` is
then exactly the distance of the original coefficient, uniformly in the
frequency.  Distance propagation from `X` supplies the Euler suppression,
while both complementary finite factors avoid this same large prime packet
and therefore receive the strong missing-block sieve saving.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszSmoothing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Compact logarithmic smoothing for a finite Halasz polynomial

This file gives a genuinely finite Mellin--Fourier smoothing device.  A
normalised smooth bump of radius `delta` is convolved with the indicator of
the log interval `[A + delta, B - delta]`.  The resulting window is smooth,
compactly supported, and exactly one on the smaller interval
`[A + 2 * delta, B - 2 * delta]`.  Its Fourier transform is a Schwartz
function, so in particular it is an honest integrable kernel.

The final identity applies Fourier inversion term by term to a finite
logarithmic Dirichlet polynomial.  There is no complete `LSeries`, no tail,
and no hidden convergence assertion.
-/

namespace Erdos67.MRFiniteHalaszSmoothing

noncomputable section

/-! ## Exponentially tilted compact windows

The tilt below is the finite Mellin correction which changes a polynomial
on the line `Re s = 1 + rho` back to the line `Re s = 1`.  Compact support
is essential: multiplication by the exponential does not introduce any
new coefficients. -/

end

end Erdos67.MRFiniteHalaszSmoothing

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszCountableSmoothing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Mellin smoothing of one complete finite-Halasz factor

The selected prime band must remain a complete Euler factor in order to use
nonpretentious Euler suppression.  This file extends the finite smoothing
identity to an absolutely convergent L-series.  The interchange is justified
directly by summability of the L-series terms and integrability of the
Schwartz kernel.  Compact support of the inverse transform means the final
coefficient sum is nevertheless finite on every bounded logarithmic window;
there is no comparison between a complete series and a truncated tail.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszProductSmoothing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Exact compact smoothing of the finite Halasz three-band product

The selected prime band is kept as a complete, absolutely convergent Euler
factor, while the two complementary bands are positive finite prefixes.  The
coefficient of their convolution is the original multiplicative coefficient
exactly when both complementary prime bands occur, and is zero otherwise.

Compact support of the logarithmic window turns the countable smoothing
identity into a genuinely finite sum.  Thus the product identity below makes
no comparison between a complete L-series and a finite tail.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos448/HalberstamLean.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
A fully proved finite Euler-product layer toward the Halberstam--Richert
mean-value estimate used by Erdős--Tenenbaum.  The theorem proved here is the
Rankin/Euler-product bound with exact constant `1`.  Its missing factor
`1 / log x` is precisely the genuinely sieve-theoretic part of the classical
Halberstam--Richert lemma.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos448/PrimePowerConvolution448.lean` -/

/-! ### Upstream module `ErdosProblems/Erdos448/PrimePowerMassLinear448.lean` -/

/-! ### Upstream module `ErdosProblems/Erdos448/HalberstamComplete448.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGranvilleSoundararajanHR.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The Halberstam--Richert input in Granville--Soundararajan Lemma 7.1

For a multiplicative coefficient `f`, let `g = f * μ`.  The proof of
Granville--Soundararajan Lemma 7.1 applies Halberstam--Richert to `|g|`.
This file supplies that input without an analytic premise: it proves the
prime-power identity

`g (p^(j+1)) = f (p^(j+1)) - f (p^j)`

and deduces the explicit finite Halberstam--Richert bound from the existing
axiom-free Erdos448 engine.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14Smoothing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The moving-window identity in the Matomäki--Radziwiłł Lemma 14

The high-frequency part of the source proof does not estimate the two
Perron endpoints separately.  It first averages a common moving endpoint
over `w ∈ [h,3h]`.  Subtracting the two averages cancels that moving endpoint
exactly and recovers the original endpoint difference.  This file isolates
that algebraic identity in a form that can be reused before the subsequent
change of variables and logarithmic Plancherel estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section3UnitCircle.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Section 3 from the unit-circle Elliott specialization

The off-diagonal terms in the interval-energy expansion are translated
correlations.  This file removes the translation by a finite change of
variables and an explicit boundary estimate.  Consequently Tao's Section 3
needs only `UnitCircleLogElliott`, rather than the general two-affine-form
statement.
-/

namespace Erdos67

noncomputable section

/-! ## Unit-circle Elliott endpoint -/

/-! ## Absorbing the finite translation error -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/BCC.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The finitary Borwein--Choi--Coons construction

This file contains the finite cyclic identities used in the generalized
Borwein--Choi--Coons argument in Tao's proof of the Erdős discrepancy problem.
The modulus of the ambient cyclic group is kept separate from the conductor of
the Dirichlet character; this is important when the construction is applied at
several different scales.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/WeightedTransfer.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The weighted transfer in the Borwein--Choi--Coons argument

This file isolates the finite, quantitative part of the transfer used in
Section 4 of Tao's proof of the Erdős discrepancy theorem.  In particular,
none of the statements below hides an asymptotic estimate.

* Prime-coordinate functions are split exactly into a modified character, an
  Archimedean factor, and a correction factor.
* The Archimedean factor is removed on a short interval by an explicit Taylor
  bound.  A specialization records the customary choice `X = Y ^ D`.
* A uniform stochastic second-moment bound is transferred to any finite
  nonnegative weighted average.
* Good residue classes are represented by a finite set, and a union
  bound counts the exceptional classes.
* Tao's shifted residue convolution is kept intact until the uniform
  `EulerResidue` estimate replaces every residue series by its common main
  term, giving a scale-free prefix-energy bound.

No analytic Euler-product estimate is postulated as a declaration.  The
The corrected final medium-energy theorem consumes the proved
principal/nonprincipal decomposition from `EulerResidue` and has a bound
independent of `q`, `k`, and `H`.
-/

namespace Erdos67

noncomputable section

/-! ## Exact factorization in prime coordinates -/

/-! ## Removing the Archimedean twist on a finite short interval -/

/-! ## Uniform stochastic bounds and finite weighted averages -/

/-! ## Good residue classes and their exceptional-set count -/

/-! ## Cauchy and the Euler-residue dependency boundary -/

/-! ## Discharging the residue input with `EulerResidue` -/

/-! ## The shifted convolution in Tao's equation (15) -/

/-! ## Correct nonunit good-residue endpoint -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/CharacterTransport.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Transport between the two models of a circle character

The compactness argument represents a completely multiplicative circle-valued
function as a closed subspace of the product over positive naturals.  The
analytic argument instead uses its values at the primes as coordinates.  This
file proves that these models are canonically homeomorphic and transports
probability laws and their partial-sum moments across that homeomorphism.
-/

namespace Erdos67

noncomputable section

/-! ## A zero-preserving all-natural-number model -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/CorrectionTransport.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Weighted-transfer bridges for transported character laws

This file connects the canonical character/prime-coordinate transport to the
local increments and the correction assignment used by the weighted
Borwein--Choi--Coons argument.
-/

namespace Erdos67

noncomputable section

/-! ## The correction assignment as an Euler-product coefficient -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/BCCDecomposition.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The good-residue divisor decomposition

This file proves the exact arithmetic identity that converts a unit-circle-valued
completely multiplicative function agreeing with a Dirichlet character away from
the conductor into the scaled-character family used by the BCC argument.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/BCCPrefix.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The finite prefix consumer for the generalized BCC argument

This file connects the normalized good-residue estimate in Tao's equation
(17) to the exact `q`-power Fourier energy calculation in `BCC`.  It records
the exceptional-residue loss explicitly: after normalization by `q ^ k`, the
loss is at most `2 * H * omega(q) / 2 ^ k` times a pointwise energy bound.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/CharacterPrimePatch.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Patching the bad prime coordinates of a Dirichlet character

A Dirichlet character vanishes at the primes dividing its level, whereas
the Euler-product form of Halász's argument is most convenient for a
completely multiplicative coefficient of norm one at every positive
integer.  This file contains the dependency-light prime-coordinate patch
used by both Section 4 and the Halász argument.

The patch changes a character only at the finitely many primes dividing its
level, where its value is replaced by `1`.  The resulting prime assignment
therefore still takes values in the circle and has a canonical
zero-preserving completely multiplicative extension to all naturals.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/BCCApplication.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The actual full-divisor BCC application

This file instantiates the generalized BCC Fourier argument with the divisor
decomposition of a completely multiplicative unit-circle-valued function.
The good residue classes are translated by `+ 1`, exactly as required by
`fullDivisorPrefix_eq_primeExtensionPrefix_Icc`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section4ParameterHierarchy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The acyclic Section 4 BCC parameter hierarchy

This file makes the elementary, post-Elliott parameter choices used by the
full-divisor BCC contradiction.  The conductor cutoff `Q` and the normalized
good-residue energy bound `B` are inputs.  In this order we choose

* a number `L` of selected power layers;
* a prefix cutoff `H` containing every selected `q`-power for `q ≤ Q`;
* an exponent `k` suppressing the explicit bad-residue term; and
* a Taylor cutoff `D ≥ 32 H²`.

In particular, `D` is chosen after `H`; there is no fixed separation exponent
hidden in this package.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section4Assembly.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Assembly of Tao's Section 4 parameter hierarchy

This file performs the deterministic parameter choices and the final
probability-space sample selection which sit between the two-scale
pretentiousness theorem and the weighted BCC argument.  The analytic inputs
remain visible as theorem arguments: an eventual two-scale twist-separation
theorem is consumed here, while the output records the actual character and
frequency witnesses attached to one and the same compact character.
-/

namespace Erdos67

noncomputable section

/-! ## Explicit parameters -/

/-! ## Prime-coordinate factorization data -/

/-! ## Direct weighted-transfer consumer -/

/-! ## Probability and correlation arithmetic -/

/-! ## Unit-circle Elliott at two scales -/

/-! ## Selection of one common sample -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/ArchimedeanPrimeExtension.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prime extension of the Archimedean twist

The prime-coordinate assignment `p ↦ p^(it)` extends to the expected
completely multiplicative function `n ↦ n^(it)` on positive naturals.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/ModifiedAssignmentPeriodicity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Periodicity of a modified character on good residue classes

An assignment which agrees with a Dirichlet character away from its
conductor is not periodic on all natural numbers: its values at conductor
primes are arbitrary.  It is, however, periodic modulo `q ^ k` after one
excludes integers divisible by `p ^ k` for a conductor prime `p`.  This is
the precise pointwise statement needed when the Section 4 weighted sum is
grouped by residue classes.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/EulerPrincipal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The principal Dirichlet twist

This file evaluates the principal-character Euler product attached to a
completely multiplicative function.  The principal character deletes exactly
the Euler factors at the primes dividing its modulus.  We then specialize the
identity to moduli dividing a power of `q`, when the function is assumed to be
one at every prime dividing `q`.
-/

namespace Erdos67.EulerResidue

noncomputable section

/-! ## A hypothesis-free principal error term -/

end

end Erdos67.EulerResidue

end

/-! ### Upstream module `ErdosProblems/Erdos67/EulerLower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Lower bound for the singular series

Finite pretentious distance from `h` to `1` prevents the singular Euler
product from losing more than a fixed multiplicative constant relative to
zeta.  This file proves the resulting lower bound of order `log X` at Tao's
exponent.
-/

namespace Erdos67.EulerLower

noncomputable section

/-! ## The same-scale comparison used in Section 4

The compactness/pretentiousness argument only controls the distance through
the particular scale `X` selected later in the proof.  The primes above `X`
cannot be discarded, since `singularSeries` is the complete Euler product.
At Tao's exponent their total weight is nevertheless bounded by the absolute
constant `shiftedEulerTailConstant`. -/

end

end Erdos67.EulerLower

end

/-! ### Upstream module `ErdosProblems/Erdos67/EulerResidueBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Unconditional Euler bounds at Tao's exponent

This module packages the principal and nonprincipal estimates in exactly the
uniform-over-divisors form used by `WeightedTransfer`.
-/

namespace Erdos67.EulerResidueBounds

noncomputable section

/-! ## Uniform same-scale transfer package -/

end

end Erdos67.EulerResidueBounds

end

/-! ### Upstream module `ErdosProblems/Erdos67/PrimitiveCharacterReduction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Reduction to the primitive character inducing an Elliott witness

The character supplied by the logarithmic Elliott theorem is allowed to be
imprimitive.  The Fourier-support statement used in the BCC argument is not:
it needs a primitive character at its actual conductor.  This file makes the
standard inducing-character reduction explicit.

There are two points which are easy to conflate.

* Replacing `chi` by `chi.primitiveCharacter` changes no prime value away
  from the *old* level.  At the finitely many primes dividing the old level it
  can increase the finite pretentious distance by at most their reciprocal
  harmonic mass.
* The modified character and its correction must then be rebuilt with the
  conductor, rather than merely relabelling the old level.  This gives exact
  agreement with the primitive character away from its conductor and keeps
  the factorization and conductor-prime normalization literal.
-/

namespace Erdos67

noncomputable section

/-! ## The finite loss at primes dividing the old level -/

/-! ## Canonical conductor data attached to a Section 4 witness -/

/-! ## Direct conductor-level BCC consumer -/

/-! ## Nonlegacy shifted-convolution consumer at the conductor -/

/-! ## The conductor-one branch -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section4EulerBCC.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The final Euler-to-BCC bridge in Section 4

The finite-scale Euler package already converts Tao's shifted-convolution
estimate into the normalized cyclic-good prefix energy.  This file connects
that result directly to the stored BCC parameter contradiction, including the
conductor-one branch.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section4WeightedSample.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Selecting the weighted Section 4 sample

This file formalizes the probability step which Tao uses immediately before
the deterministic Borwein--Choi--Coons calculation.  A bounded stochastic
prefix law controls the finite weighted average of every translated local
sum.  Markov's inequality can then be intersected with any previously chosen
two-scale pretentious event, so the factorization witnesses and the weighted
energy estimate belong to one and the same sample.

The residue-series grouping is kept in a separate finite/infinite transfer
module.  In particular, this file does not use the incorrect linear expression
`sum_a L_h(a) * |A(a)|^2`: Tao's equation (15) contains the squared norm of a
shifted convolution `sum_m u(a+m) * L_h(a+m)`.
-/

namespace Erdos67

noncomputable section

/-! ## Deterministic removal of a slowly varying unit phase -/

/-! ## Pointwise medium weighted local energy -/

/-! ## Expected bound and Markov selection -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/ShiftedResidueSeries.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Shifting a residue-class Dirichlet series

This file formalizes the deterministic shift estimate used in Tao's
equation (15).  Absolute convergence holds for an arbitrary complex
exponent in the half-plane `re s > 1`.  The uniform `O(m)` comparison is
stated for a real exponent, as in Tao's application (`s = 1 + 1 / log X`).
This restriction is essential: with unbounded imaginary part the change of
phase between `n ^ (-s)` and `(n+m) ^ (-s)` has no uniform `O(m)` bound.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/WeightedCauchyGrouping.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Weighted Cauchy and grouping by residue classes

This file records two elementary finite identities used when passing from a
logarithmically weighted average to the residue-class sums in Tao's Section 4.
They are deliberately independent of the analytic estimates in the rest of
the Erdős discrepancy development.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section4ConvolutionBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# From a selected weighted sample to Tao's shifted convolution

This module contains the deterministic bridge from the finite weighted local
energy selected by Markov's inequality to the aggregate shifted-convolution
hypothesis used by the Euler/BCC transfer.  The genuinely scale-dependent
inputs are explicit: a uniform residue-fibre mass bound and a uniform tail
bound comparing the chosen finite Dirichlet sum with its infinite shifted
series.
-/

namespace Erdos67

noncomputable section

/-! ## Specialization to the selected primitive-character data -/

/-! ## Bundling the Markov certificate with the two-scale sample -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/Entropy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite Shannon entropy

This file provides the finite information-theoretic objects needed in the entropy-decrement
part of the logarithmically averaged Elliott argument.  A finite probability vector is Mathlib's
closed standard simplex.  All entropies use natural logarithms.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/FinitePinsker.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite Pinsker inequality

An explicit finite proof of Pinsker's inequality for the probability vectors used by entropy
decrement.  The proof first establishes the sharp Bernoulli inequality by convexity, and then
coarse-grains along the positive part of `p - q`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/CRTHoeffding.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite CRT independence and Hoeffding concentration

This file isolates the finite probability calculation used after entropy decrement in the
logarithmically averaged Elliott argument.  If `a i` are pairwise coprime moduli, the CRT map

`ZMod (∏ i, a i) → ((i : ι) → ZMod (a i))`

pushes the uniform law forward to the product of the uniform coordinate laws.  Consequently the
coordinate residues are independent, both in the product model and when sampled from the single
CRT residue ring.

The second half applies Mathlib's `HasSubgaussianMGF` version of Hoeffding's lemma.  It gives a
two-sided concentration bound for sums of bounded independent variables and specializes it to
finite bilinear coordinate observables.  The final theorem transports that estimate back to one
uniform residue modulo the product, without any loss in probability.
-/

namespace Erdos67

noncomputable section

/-! ## Uniform finite laws and the CRT pushforward -/

/-! ## Coordinate independence -/

/-! ## Bounded independent sums -/

/-! ## Bilinear observables on residue products -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogCRTConcentration.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Logarithmic-window transfer for CRT concentration

This file bridges the two probability representations used in the Elliott argument.  Entropy
decrement works with `FiniteEntropy.FinProb` (instantiated downstream by `logProbFiniteLaw`), while
the CRT/Hoeffding estimate is stated for the uniform measure on a residue ring.  We identify the
uniform finite law with that measure and transfer an exceptional-event estimate with an explicit
loss equal to the `L¹` distance between the given residue law and the uniform law.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogProbability.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite logarithmic probability

This file packages the elementary probability law behind logarithmically averaged
arguments.  On a nonempty interval of positive integers, the point `n` has mass
proportional to `1 / n`.  Everything here is finite and non-asymptotic.

There are two useful ways to express the change-of-variables property of logarithmic
measure.  Pure dilation is exact on the sampled lattice.  An affine change
`n \mapsto q * n + r` differs from pure dilation only by the explicit Radon--Nikodym
factor `q*n/(q*n+r)`, whose distance from one is at most `r/(q*L+r)` on a window
starting at `L`.  Translation is the case `q = 1`.
-/

namespace Erdos67

noncomputable section

/-! ## The harmonic law on a finite interval -/

/-! ## Finite change of variables -/

/-! ## The associated real finite probability vector -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogResidueUniformity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Uniformity of residues under finite logarithmic probability

This file proves the elementary residue-equidistribution estimate needed by the
CRT concentration step.  For the normalized harmonic law on a finite interval,
the pushforward modulo a fixed positive modulus is close in `L¹` to the uniform
law.  The proof is finite Abel summation applied to centered residue indicators.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/Section4ConcreteWeightWindow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The concrete finite Dirichlet window in Tao's Section 4

The centers used for Archimedean phase removal start at `Y ^ 2`.  This
means that their finite Dirichlet sum does **not** converge to the full
shifted residue series: there is a fixed low-cutoff contribution.  The
lemmas below keep that contribution separate from the genuinely vanishing
high truncation tail.
-/

namespace Erdos67

noncomputable section

/-! ## Arithmetic-progression mass bounds -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRPerronProjectionErrorBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Quantitative decay of the Mellin--Perron projection error

At Mellin real part one, a one-bounded coefficient has size at most `1/n`.
The near-diagonal Perron kernel is therefore bounded by a reciprocal-distance
sum, while the absolute coefficient mass on the translated line is bounded
by the positive real zeta series.  This file makes both bounds finite and
explicit for the two endpoints `X` and `2X`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRestrictedPerronErrorBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Quantitative Perron error for a dyadically supported coefficient

This file bounds the explicit error term left by the finite Lemma-14 Perron
reduction.  A one-bounded coefficient supported on `(Y,2Y]` has coefficient
mass at most `H_(2Y)` on the line `sigma = 1`.  At truncation height `X / 2`,
the reciprocal-distance estimate gives a pointwise harmonic bound at both
endpoints of every interval `(x,x+H]` with `X < x <= 2X` and `H <= X`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14TwoLengthLow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The low-frequency cancellation in the two-length Lemma 14 reduction

The source Lemma 14 compares two normalized short averages.  On the low
vertical segment their Perron kernels have the same leading term.  This
file records that cancellation with an explicit finite bound; in particular
the estimate does not use a pointwise absolute Perron truncation error.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRCofactorBadFrequency.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Bad-frequency energy for the corrected Ramaré cofactor

This file combines the finite denominator-weighted cofactor polynomial with
the unconditional high-moment estimate for its prime factor.  The exact
height-zero truncation tail is retained, so the final result does not assume
an abstract cofactor bound.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRPrimeBlockSquareMass.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Square mass of a weighted prime block

The high-moment term in the Ramaré bad-frequency estimate contains the
square mass of `f(p) p^{-sigma}`.  For `sigma >= 1`, the whole block is
bounded by the elementary tail of `sum n^{-2}`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRPowerBlockProductEnergy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The complete good/bad energy bound for one Ramaré power block

This file performs the frequency split for the *finite rectangular product*
which occurs after the denominator-corrected Ramaré decomposition.  On the
good set the prime factor is small and the cofactor is bounded by the
beta-averaged Halász estimate.  On the complementary set we use the proved
prime-polynomial high-moment bound from `MRCofactorBadFrequency`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRamarePerronProjectionL2.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# L2 bounds for the Ramaré Mellin--Perron projector

This file keeps the exact Perron kernel, including its denominator, while
passing from the pointwise projection in `MRRamarePerronProjection` to a
vertical mean-square estimate.  A finite-cofactor version is then compared
with `ramareTruncationProductEnergy`, the quantity estimated by
`MRPowerBlockProductEnergy`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14TwoLengthHigh.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source high-frequency smoothing for MR Lemma 14

This file records the two exact changes of variables in the source proof
and the logarithmic Plancherel estimate for the resulting fixed smoothing
parameter.  The important point is that the normalized increment is kept
intact until after the moving-endpoint average; no two large Perron
endpoints are estimated separately.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14TwoLengthSplit.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Splitting the endpoint-corrected two-length Perron model

This is the finite algebraic join between the low-frequency cancellation
and the source high-frequency smoothing estimate.  The truncation height
`U` is kept arbitrary, so a high-frequency estimate uniform in `U` may be
combined with the proved `U → ∞` Perron limit.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14TwoLengthHighAssembly.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Assembly of the source high-frequency smoothing estimate

This file connects the source-normalized smoothing estimates in
`MRLemma14TwoLengthHigh` to the actual two-length Perron segment used by
the finite-`U`/Perron-limit join.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14ContinuousSchur.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The continuous Schur estimate in source Lemma 14

The discrete logarithmic large-sieve estimate has an interval-length term
which cannot be summed over arbitrarily high dyadic shells.  The source
proof instead expands the square before integrating in the spatial
variable.  The Fourier transform of the smooth spatial cutoff is bounded
by a constant multiple of the Cauchy kernel
`(1 + (t₁ - t₂)^2)⁻¹`.  This file isolates the exact Schur estimate which
turns that double integral into vertical `L²` energy, uniformly in the
length of the vertical interval.
-/

namespace Erdos67

noncomputable section

/-! ## A concrete smooth spatial Fourier kernel -/

/-! ## A nonnegative compact logarithmic cutoff -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealEndpointMeanSquare.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Embedding the discrete short-interval mean square into a real endpoint integral

The source proof of Lemma 14 performs its high-frequency argument after
integrating the starting point continuously.  A discrete short sum based at
`n` is embedded as a step function on the unit cell `[n,n+1)`.  The cells are
disjoint and have volume one, so this loses no constant at all.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14ContinuousHigh.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Continuous-endpoint high-frequency estimate for Lemma 14

This file joins the source-correct continuous Schur estimate to the Mellin
monomial that occurs in Perron's formula.  The logarithmic change of
variables costs only the expected cubic spatial scale and, crucially, no
term depending on the length of the vertical band.
-/

namespace Erdos67

noncomputable section

/-! ## A universal logarithmic cutoff -/

/-! ## Specialization to the source smoothing multiplier -/

/-! ## A globally continuous spatial extension for Fubini -/

/-! ## The left moving-endpoint source average -/

/-! ## The shifted right moving-endpoint source average -/

/-! ## Recombination into the finite Perron segment -/

/-! ## Explicit source-weighted Perron segment bounds -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFatouNormSq.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A Fatou lemma for complex square norms

This file packages the precise lower-semicontinuity statement used when a
finite Perron integral converges pointwise to a short sum.  Keeping it
separate makes the continuous Perron-limit passage independent of the
number-theoretic definitions.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14ContinuousAdapter.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Continuous Perron-limit adapter for MR Lemma 14

This file passes from the finite continuous-endpoint Perron estimates to the
actual step-function short sum.  The first ingredient is Perron inversion at
an arbitrary positive real endpoint away from its jump set.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14SingleLengthSplit.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Single-length Perron limit and frequency split

The source Lemma 14 comparison leaves one longer normalized short average.
This module gives that term the same endpoint-corrected, infinite-Perron
treatment as the two-length difference.  In particular, no pointwise
absolute Perron error (and hence no spurious logarithmic loss) remains.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14UncenteredJoin.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Recovering an uncentered short sum from the two-length estimate

Source Lemma 14 controls the difference of two normalized averages.  This
file records the exact finite algebra which recovers the shorter uncentered
sum once the longer normalized average has been estimated.  The two costs
remain separate, as required by the quantitative MR parameter hierarchy.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRDyadicCover.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Two-dyadic cover of the short-interval coefficient support

For starting points in `(X,2X]` and lengths `H ≤ X`, every sampled
coefficient lies in `(X,3X]`.  The two restrictions `(X,2X]` and
`(2X,4X]` therefore recover the short sum exactly.  This removes a support
bookkeeping gap when applying the dyadic Lemma-14 polynomial.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14TwoLengthSplitAt.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Spatially decoupled two-length Lemma 14 join

The exact two-dyadic cover has spatial starting points in `(X,2X]`, but
its second coefficient polynomial is restricted at scale `Y = 2X`.
This file supplies the missing `Y`/`X`-decoupled versions of the corrected
Perron limit, low-frequency estimate, and uncentered recovery.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealCenteredTwoLength.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Centered two-length recovery for the real Matomäki--Radziwiłł theorem

The source real-valued theorem does not estimate the longer normalized
average absolutely.  It compares that average with the reference mean on
`(X,2X]`.  This file records the exact finite algebra needed for that
comparison.  The two-length difference is unchanged by centering, so the
compiled Perron/Fatou estimate applies without modification.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealMeanStabilityReduction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Prefix-mean reduction for the real MR long average

The Lipschitz lemma used in the real-valued Matomäki--Radziwiłł argument is
proved in the source in two stages.  Its analytic stage is the uniform
stability of positive prefix means on a fixed multiplicative scale (equation
(13) there), with a `log X ^ (-1/4)` error.  The elementary stage subtracts
two such prefixes across an interval of length at least
`X / log X ^ (1/5)`, losing one factor `log X ^ (1/5)`.

This file formalizes that elementary stage without an asymptotic or a hidden
local-mean hypothesis.  Thus the remaining analytic input is exactly the
Granville--Soundararajan prefix-mean comparison, rather than the desired
short-interval conclusion.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGranvilleSoundararajanVariation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite Granville--Soundararajan prefix variation

This file proves the exact convolution-and-floor step behind the
Granville--Soundararajan slow-variation argument. For `g = f * μ`, a normalized
prefix mean is a finite sum of `g(d) * ⌊N/d⌋/N`. Comparing two prefix lengths
therefore costs at most `2/X` times the ordinary partial sum of `|g|`. The final
theorem composes this identity with the existing proved Halberstam--Richert
estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwistedEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The pretentious Euler exponent in the GS near-twist case

The Halberstam--Richert variation bound is useful for a function which is
close to `n ↦ n^(it)`.  This file applies it to the untwisted coefficient
`f(n) * conj (n^(it))`.  Cauchy--Schwarz bounds the linear prime discrepancy
in its Euler exponent by the square root of the pretentious distance times
the reciprocal-prime mass.  The prime-power tail is bounded absolutely.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwoBlockDeletion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The two-block deletion algebra in the corrected GS argument

For the two prime blocks used by the finite Halasz typical coefficient, the
inclusion--exclusion sum has just four terms.  This file records those four
terms as genuine multiplicative prime-band restrictions.  It also proves the
source inequality (A.3): deleting any collection of primes can reduce the
pretentious distance by at most a factor of two.

These statements are finite and coefficientwise.  In particular they do not
postulate the analytic prefix estimate (A.9).
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszBandUnion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Products of two disjoint prime-band factors

The three-band Halasz argument repeatedly keeps two of its disjoint prime
bands and omits the third.  This file identifies the product of the two
corresponding complete `LSeries` with the single prime-band series on their
union.  The result is coefficientwise and uses only ordinary multiplicativity:
the two band-supported factors are coprime.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9LowHigh.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The low/high Euler split in the GS A.9 argument

The contour identity (A.10) separates every deletion coefficient into a
low-prime factor, which depends on the deleted block, and a common high-prime
factor.  This file records that separation exactly, before any contour or
norm estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9GeneralizedMangoldt.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Generalized Mangoldt coefficients for the GS A.10 identity

For an arithmetic function `a` with invertible constant coefficient, its
generalized Mangoldt coefficient is

`(a · log) * a⁻¹`.

The identities below are the exact Dirichlet-convolution algebra used in
equation (A.10) of the Granville--Soundararajan appendix.  They do not use an
Euler product or an analytic continuation: those estimates belong to the
subsequent contour step.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10GeneralizedMangoldtSupport.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Prime-power support of generalized Mangoldt coefficients

For a multiplicative arithmetic function `a`, its logarithmic derivative
`(a · log) * a⁻¹` is supported on prime powers.  This is the structural fact
needed before estimating the two generalized-Mangoldt factors in the finite
GS A.10 identity.  The proof is purely finite Dirichlet-convolution algebra.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10HighMangoldtSupport.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Support of the high-prime generalized Mangoldt coefficient

This specializes prime-power support to the common high factor in GS A.10.
In particular its generalized Mangoldt coefficient vanishes at every index
at most the low/high splitting point `y`, which is the exact fact needed to
replace the full coefficient by the finite Mangoldt window on prefixes of
length `X`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10Coefficient.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite coefficient identities behind the GS A.10 contour formula

This module extracts the purely finite part of the many-convolutions
argument.  In particular, it removes the `m = 1` endpoint from
`Λ_a * a = a·log`; after division by `log n` this is the coefficient
identity used in GS Lemma 2.1.  No convergence or contour interchange is
used here.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10Shift.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Real shifts of arithmetic functions for the A.10 contour integrand

The two auxiliary integrations in the many-convolutions argument repeatedly
replace `LSeries a s` by `LSeries a (s + ρ)`.  This module packages the
corresponding coefficient shift and proves the equality term by term,
including the value at zero required by `ArithmeticFunction`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TailoredCoefficient.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The tailored four-fold coefficient in the GS A.10 integral

After the change of variable `z = s - α - β` in source equation
(A.10), the four Dirichlet factors have shifts `0`, `α+2β`, `α`, and
`α+2β`.  This file defines their Dirichlet convolution and proves that
its L-series is exactly the product in the contour integrand.  The two
generalized-Mangoldt factors are cut to the finite source range
`y < n < X/y` before any convergence argument.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10LambdaWindowExact.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Exactness of the finite GS A.10 Mangoldt window

The two generalized-Mangoldt indices in the A.10 coefficient are both
strictly larger than the low/high splitting point `y`.  If their product is
at most `X` and `y^2 ≤ X`, each is automatically strictly smaller than
`X / y`.  Thus the source window `y < n < X / y` loses no coefficient in a
prefix of length `X`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10ExponentialAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Exponential averages in the GS A.10 coefficient identity

After expanding the tailored A.10 coefficient at a fixed factorization, its
dependence on the two auxiliary variables is

`exp (-alpha * x) * exp (-(alpha + 2 * beta) * y)`.

This file evaluates the resulting rectangular integral exactly.  The
statement is kept over `ℂ`, matching the arithmetic-function coefficients
used in the Perron argument.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10Perron.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Quantitative Perron projection for the tailored A.10 coefficient

This is the first analytic step of source equation (A.10).  It applies the
already formalized countable truncated Perron theorem to the exact four-fold
coefficient and exposes, without an interface proposition, both Perron error
terms.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10Reconstruction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Coefficientwise reconstruction of the two-block A.10 input

The low/high split used in the Granville--Soundararajan contour argument is
needed coefficientwise, not merely after applying `LSeries`.  This file
packages the alternating low factor as one arithmetic function and proves
that its single convolution with the common high factor is exactly the
two-block typical coefficient.  Thus all four deletion terms remain inside
one broad coefficient before Perron is applied.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FullIntegralIdentity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The finite two-parameter identity in GS Lemma 2.2

This file proves the coefficient-side identity preceding the A.10 contour
estimate.  All prefix sums are finite.  In particular, differentiating in
the two auxiliary real variables and applying the fundamental theorem of
calculus requires no interchange with an infinite Dirichlet series.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9FiniteEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite Euler products for the low factor in GS A.9

Because the small factor is supported on primes at most `y`, its complete
Dirichlet series is an exactly finite Euler product.  This is the rigorous
finite-product form needed for the inclusion--exclusion estimate (A.11).
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9FiniteEulerPositiveLine.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite Euler products on the positive half-plane

The low factor in the Granville--Soundararajan A.10 contour is supported on
integers composed of a fixed finite set of primes.  Consequently its
Dirichlet series converges absolutely already on `re s > 0`, rather than only
on the generic half-plane `re s > 1`.  This file records that strengthened
summability and the corresponding finite Euler-product identity.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9AlternatingEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Alternating Euler products in the two-block A.9 argument

The four low-prime deletion series factor exactly into the product over the
primes outside both blocks and one `EulerProduct - 1` factor for each block.
This is the exact finite algebra behind the first two lines of (A.11).
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PositiveLine.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Positive-line convergence for the A.10 alternating low factor

The A.10 contour uses the four-term inclusion--exclusion low factor at
points whose real part is positive but can be below one.  Each summand is a
finite-prime Euler factor, so the whole alternating arithmetic function is
absolutely summable there.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SpecializedPerron.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The specialized two-block A.10 Perron input

This file instantiates the generic four-fold Perron coefficient with the
actual alternating low factor, common high-prime factor, and its generalized
Mangoldt coefficient.  All convergence hypotheses are discharged from the
natural inequalities on the shifted contour.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogPhaseSum.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Elementary estimates for the logarithmic phase

This file isolates calculus facts about the phase `x ↦ x⁻ⁱᵗ`.  They are
intended as input to a finite van der Corput argument.  In particular, the
continuous integral has size `O((a+b)/|t|)`, uniformly at polynomial height.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSPowerSumFinal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A uniform power-sum input for Granville--Soundararajan Lemma 7.1

The elementary power sum in the convolution proof needs a uniform
sum--integral estimate for `x ↦ x^(it)`.  A first-derivative comparison loses
`|t| log X`; the source-uniform estimate instead follows from the trapezoidal
rule because the second derivative is summable.  This file develops that
second-order comparison for complex-valued functions.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSShiftedTrapezoid.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A shifted composite-trapezoid identity

This file records the exact telescoping identity needed to apply the
one-cell complex trapezoidal estimate only after an arbitrary natural
cutoff.  It is deliberately independent of the logarithmic phase and of
the analytic estimates used later.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSPowerSumLinear.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A linear-height logarithmic power-sum error

The second-order trapezoidal estimate is split at `ceil |t|`.  The initial
segment is bounded trivially, while the inverse-square error on the remaining
cells is summable with a gain from the split point.  This produces an
`O(1 + |t|)` error rather than the global quadratic-height envelope.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSLemma71.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The finite convolution step in Granville--Soundararajan Lemma 7.1

This file rewrites a twisted prefix sum using `g = f * μ`.  It is the exact
finite identity to which the uniform logarithmic-phase power sum is applied;
there are no asymptotic or mean-value hypotheses.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGranvilleSoundararajanReal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The real Granville--Soundararajan Euler discrepancy

For a real-valued coefficient in the closed unit disk, the first local
coefficient in the Granville--Soundararajan convolution is exactly the
zero-frequency pretentious deficit.  The remaining prime-power terms have
uniformly bounded total mass.  This is the deterministic comparison used in
the slow-variation side of the real Halasz dichotomy.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealMeanSignDichotomy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The real-sign step in Granville--Soundararajan mean stability

For real multiplicative functions, the source proof of slow variation first
compares a mean with a small Archimedean rotation of another mean.  If the
two real means have opposite signs, that comparison forces both means to be
small.  If they have the same sign, slow variation of their absolute values
is already slow variation of the means themselves.  This file records that
purely algebraic dichotomy.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGranvilleSoundararajanRealPrefixStability.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Real prefix stability from the Granville--Soundararajan variation estimate

This file packages the slow-variation half of the real Halasz dichotomy in
the exact normalization used by the centered long-average reduction.  The
comparison mean is the prefix mean at the left endpoint.  Thus no desired
short-interval estimate occurs among the hypotheses.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSLemma71RealPrefix.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The GS near-twist estimate for an ordinary real prefix

This file specializes the finite factorized form of Granville--Soundararajan
Lemma 7.1 to the untwisted coefficient `f(n)n^(-it)`.  The logarithmic phase
then cancels exactly, leaving the ordinary positive prefix sum of `f`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSLemma71PrefixRenormalization.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Prefix form of the finite GS renormalization

The convolution statement in `MRGSLemma71` initially produces a reciprocal
Möbius main term.  The same finite convolution identity at twist zero shows
that this reciprocal main differs from the ordinary normalized prefix by at
most one Halberstam--Richert partial sum divided by the prefix length.
Combining the two estimates gives the exact prefix-to-prefix form of the GS
renormalization on the currently formalized range `|t| ≤ 1`.

This is the finite algebraic part of source equation (A.8).  Extending the
range to `|t| ≤ log(X)^(1/16)` requires the sharper logarithmic power-sum
estimate from GS Lemma 7.1 and is deliberately not asserted here.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSLemma71PrefixRenormalizationLinear.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Linear-height GS prefix renormalization

This is the source-range version of the finite Granville--Soundararajan
renormalization.  The power-sum error is retained as `O(1 + |t|)`, so the
result remains useful on the growing central window of Appendix A.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwoBlockPrefixRenormalization.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Two-block GS prefix renormalization

This module composes the exact four-term deletion identity with the finite
prefix form of GS Lemma 7.1.  The result is the two-block version of the
renormalization step (A.8), with all four Halberstam--Richert errors displayed
and no assumed analytic proposition.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwoBlockPrefixRenormalizationLinear.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Two-block GS renormalization on the growing central window

This module applies the linear-height form of GS Lemma 7.1 to each of the
four terms in the exact two-block inclusion--exclusion identity.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszBandLocalMass.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prime-band-local Euler mass

The coarse three-band Euler estimate charges the full zeta mass to each
candidate band.  Here we retain the actual mass of the selected prime band.
This is the form which cancels against the missing-band density in the
finite Halasz argument.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwoBlockEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Local GS Euler exponent after deleting a prime block

This is the quantitative Euler-exponent calculation used in the proof of
source equation (A.8).  Deleted primes contribute their reciprocal mass;
the remaining primes are controlled by Cauchy--Schwarz using only the
remaining reciprocal mass and the original pretentious distance.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwoBlockA8Scalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar envelope for the deleted terms in GS equation (A.8)

The `7/8` Euler exponent and Mertens' estimate turn each deleted-term
Halberstam--Richert remainder into `O((1+|u|) log(N)^(-1/8))`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSArchimedeanFactorDecay.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Decay of the GS Archimedean prefix factor

The factor in equation (A.8) has modulus comparable to
`(1 + |u|)⁻¹`.  This module records a convenient explicit upper bound and
the elementary norm bridge used after the central A.9 estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwoBlockA8Pointwise.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Pointwise consequence of two-block A.8 and a central A.9 bound

This is the final elementary bridge between the completed A.8
renormalization and the still-separate central A.9 estimate.  It includes
the zero displacement exactly.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LSeriesLogPhaseBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# From logarithmic-phase block sums to Dirichlet-series blocks

This file is the finite, lossless summation-by-parts bridge used in the
high-height Dirichlet-series argument.  Its analytic input is deliberately
local: a bound for every raw prefix of one interval.  No assertion about
oscillatory sums is packaged as an unproved global proposition.

The final section separates a periodic Dirichlet character by its residue
classes.  Thus a uniform logarithmic-phase estimate in each residue class
immediately supplies the raw prefix estimate required by Abel summation.
-/

namespace Erdos67.LSeriesLogPhaseBridge

noncomputable section

/-! ## Separating a Dirichlet character into residue classes -/

/-! ## Identification with Dirichlet-series terms -/

/-! ## Passage from finite blocks to an absolutely convergent L-series -/

end

end Erdos67.LSeriesLogPhaseBridge

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszAbel.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Abel reduction for the finite Halasz polynomial

The near-frequency input in Appendix A, Proposition A.3 is a bound for the
finite dyadic polynomial on `Re s = 1`.  This file isolates the lossless
finite reduction from raw partial sums of the twisted coefficient.  It does
not replace the Halasz estimate: it records the exact form in which that
estimate is consumed downstream.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszCoreTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Core--tail estimate for the compact finite-Halasz smoothing kernel

This file supplies the analytic inequality used after the exact product
smoothing identity.  On a bounded frequency core it is the usual
`L∞ × L² × L²` estimate.  Outside the core all three factors are
bounded by their concrete absolute Dirichlet masses, while the integrable
Schwartz kernel supplies a tail tending to zero.
-/

namespace Erdos67.MRHalaszBands

noncomputable section

/-! ## Concrete masses for the finite three-band product -/

end

end Erdos67.MRHalaszBands

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszDyadicEndpoint.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A direct finite dyadic Halasz endpoint on `Re s = 1`

The Euler-product estimate is naturally available on the absolutely
convergent line `Re s = sigma > 1`.  This file uses the exponentially
tilted compact logarithmic window to move the *finite coefficient side*
back to `Re s = 1`.  The passage is an exact Fourier identity: there is no
comparison of a complete L-series with a finite tail.
-/

namespace Erdos67.MRHalaszBands

noncomputable section

/-! ## Extraction of the sharp dyadic polynomial -/

end

end Erdos67.MRHalaszBands

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszTypicalDyadic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Sharp dyadic composition of the finite three-band Halasz endpoint

This module combines the exact tilted three-band estimate with the finite
boundary-ramp extraction.  Its right side retains the two complementary
band masses and the explicit missing-prime-block core bound.
-/

namespace Erdos67.MRHalaszBands

noncomputable section

/-! ## `L²` transfer back to the unrestricted dyadic polynomial -/

end

end Erdos67.MRHalaszBands

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszTypicalSetBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Bridge between the finite Halasz and MRT typical sets

The finite Halasz factorization describes two selected prime bands as the
complementary predicates `not P₁ and P₂` and `not P₁ and not P₂`.  The MRT
reduction instead uses `typicalFactorizationSet` for a finite set of closed
prime intervals.  This file identifies the two descriptions exactly.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSPrefixToDyadic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# From GS normalized prefixes to the dyadic vertical polynomial

The A.8--A.9 argument controls every normalized prefix between `X` and
`2X`.  This module takes the difference of the two relevant prefixes and
then applies the existing finite Abel transform.  The explicit loss is only
the harmless factor three.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszNearMediumEnergy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Elementary near/medium Halasz energy integrals

The complex Halasz bound has two frequency regimes around a minimizing
frequency: a constant exponentially small bound on a central interval and a
reciprocal-distance bound on the adjacent intervals.  This file evaluates
the latter square integral exactly and packages both estimates for the
finite-polynomial proof of Appendix A, Proposition A.3.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSPointwiseEnergy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Square-energy consequence of the Granville--Soundararajan pointwise bound

This file packages the elementary integration step needed after the source
estimate of the shape

`‖F(t)‖ ≤ K exp (-M / 2) / (1 + |t - c|) + D`.

The analytic production of that pointwise estimate is deliberately kept
separate.  In particular, the exponential saving is not attributed to any
individual Euler factor.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14ContinuousCentralEnergy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Central-band energy for the continuous Perron endpoint

The source-correct continuous Perron/Fatou reduction leaves one central
Perron integral.  On that bounded band the normalized increment has norm at
most one, so two applications of Cauchy--Schwarz reduce it directly to the
vertical square energy of the original finite Dirichlet polynomial.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRLemma14ContinuousMixed.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Mixed central/far input for the continuous Perron reduction

The source argument estimates the central and medium frequencies on the
original typical coefficient, but replaces that polynomial by its finite
Ramaré factorisation only on the far bands.  This file records the exact
analytic glue.  The arithmetic comparison between the two polynomials is
left explicit as a second safe-weighted tail.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwoLengthComposition.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Two-length continuous Perron composition for the GS pointwise estimate

This module inserts the source-form Granville--Soundararajan pointwise
estimate into the exact two-length continuous Perron endpoint.  The medium,
common, and discrepancy energies remain separate for the later arithmetic
schedule.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSTwoBlockA9Energy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Lossless two-block A.9 to dyadic energy

This file inserts one central A.9 estimate for the entire two-deleted-block
coefficient into A.8, the prefix-to-dyadic bridge, and the GS reciprocal
energy estimate.  In particular, there is no decomposition into a finite
family of gaps and no Cauchy--Schwarz loss depending on its cardinality.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10ToA9Central.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# From the whole A.10 reconstruction to the A.9 central input

The A.10 contour argument acts on one convolution of the alternating low
coefficient with the common high coefficient.  The coefficientwise
reconstruction theorem identifies that convolution with the actual
two-block typical coefficient away from zero.  This file records the exact
prefix-mean transfer required by `MRGSTwoBlockA9Energy`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10GlobalSecondary.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The single global secondary error in the GS A.10 reconstruction

The finite identity in `MRGSA10FullIntegralIdentity` reconstructs the whole
low--high prefix from one rectangular average and two secondary sums.  The
source contour uses finite generalized-Mangoldt windows, so we also keep the
single rectangular full-to-windowed discrepancy.  This file packages all
three contributions into one explicit coefficient-side scalar.  No prefix
bound, L-series bound, or desired conclusion occurs among its hypotheses.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10GlobalWindowExact.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Exactness of the global-to-windowed A.10 coefficient

The full A.10 coefficient contains two copies of the high generalized
Mangoldt factor.  Since every nonzero index of that factor is strictly
larger than `y`, a product contributing below `X` forces both indices into
the finite window `y < n < X / y`.  Thus the third term in the packaged
global secondary error vanishes exactly.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRShiuGlobalMean.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A finite global Shiu mean-value bound

This is the `q = 1` mean-value estimate used in source Lemma 2.4 of the
Granville--Soundararajan argument.  The first prime coefficient is retained
exactly, while all higher prime powers are put into the summable quadratic
Euler tail.  This is the form needed after shifting the high-prime factor by
`eta = 1 / log y`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGlobalExpWeightedPrimeTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A global exponentially weighted prime tail

The first-square-block estimate in `PrimeEstimates` is iterated over the
blocks `(y^(j+1), y^(j+2)]`.  On the `j`-th block the original weight
`p^(-1/log y)` is at most `exp (-(j+1))`, hence at most `2^(-(j+1))`.
The resulting geometric series removes the upper cutoff completely.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRShiuShiftedEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalarizing the shifted Shiu Euler exponent

This file is the finite scalar bridge from the generic global Shiu theorem
to the low/high split in source Lemma 2.4.  Low primes contribute their
ordinary reciprocal mass, shifted high primes contribute the uniformly
bounded exponential tail, and all higher prime powers contribute the fixed
quadratic Euler constant.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10ShiuMajorant.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The multiplicative Shiu weight for the A.10 low/high split

The source secondary sums are majorized by a single nonnegative
multiplicative function: retain the complete prime power above `y`, and
shift it by `eta`.  This file records the arithmetic of that weight before
the actual A.10 coefficient comparison.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10ShiuMean.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The unconditional Shiu mean bound for the A.10 weight

This specializes the generic finite Halberstam--Richert theorem and the
shifted Euler scalar to the exact multiplicative majorant used by the two
source Lemma 2.4 secondary sums.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrefixIntegralMajorant.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Generic prefix and interval majorants for GS A.10

These two elementary estimates are the aggregation step used after the
coefficientwise Shiu majorants.  They are deliberately independent of the
special A.10 coefficients: the alternating low coefficient is kept whole by
the caller, and this file introduces no deletion-by-deletion estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SecondaryCoefficientMajorant.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Coefficient majorants for the two A.10 secondary sums

The four deletion terms are never estimated separately.  Their alternating
low coefficient is supported on the low prime band, so complementary-band
uniqueness extracts one common shifted high factor from the entire
convolution.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10AlternatingLowNorm.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The two-block alternating low coefficient is one-bounded

On integers supported on primes at most `y`, the alternating low coefficient
from the A.10 reconstruction is exactly the original two-block typical
coefficient.  The proof keeps the alternating coefficient intact: after
convolution with the complementary high coefficient, unique low/high prime
factorization says that only the divisor pair `(n, 1)` contributes.

This is the support estimate needed to count the higher-prime-power part of
the second A.10 secondary term without expanding the alternating coefficient
into four deletion terms.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10HighGeneralizedMangoldt.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The actual high-factor generalized Mangoldt coefficient

For the completely multiplicative coefficients used by the E69 source
specialization, the generalized Mangoldt coefficient of the high-prime
factor is exactly the ordinary von Mangoldt function times that factor.
This gives both the sharp norm majorant and the support above the splitting
point required by the two Shiu secondary sums.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SecondSecondaryChebyshevReduction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Chebyshev reduction of the second GS A.10 secondary

The distinguished generalized-Mangoldt variable is summed before either
of the other two convolution variables.  This preserves the cutoff
`k ≤ X / (mn)` and hence the factor `X^(1-alpha)` used in source Lemma 2.4.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10GeneralizedMangoldtBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A geometric prime-power bound for generalized Mangoldt coefficients

For an arbitrary one-bounded multiplicative coefficient the generalized
Mangoldt coefficient need not equal `a(n) * Λ(n)` at higher prime powers.
The finite convolution identity nevertheless gives the sharp elementary
majorant `(2^k - 1) log p` at `p^k`.  The factor `2^k` is precisely the
geometric loss absorbed by the doubled real shift in the second GS A.10
secondary term.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10GeneralizedMangoldtSplit.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Prime and higher-prime-power parts of generalized Mangoldt coefficients

The squarefree part of the generalized Mangoldt coefficient of an ordinary
multiplicative function is the familiar exact prime term.  All failure of
the completely multiplicative formula is confined to prime powers of
exponent at least two.  This is the split used in the second GS A.10 Shiu
secondary estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SecondSecondaryPrimeChebyshev.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Weighted-Chebyshev reduction for the prime part of the second A.10 secondary

The earlier weighted-Chebyshev reduction was phrased for a completely
multiplicative coefficient.  For an ordinary multiplicative coefficient,
the generalized Mangoldt coefficient still agrees with the expected
`a(p) log p` at primes.  We therefore apply weighted Chebyshev to that exact
prime part only.  The higher-prime-power part is handled separately by
`MRGSA10SecondSecondaryHigherPrimePower`.

The final theorem below preserves the source-critical factor
`X ^ (1 - alpha)` and leaves the two finite norm-Dirichlet masses explicit.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SecondSecondaryIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Integrated Chebyshev reduction for the second GS A.10 secondary

The generalized-Mangoldt variable has already been summed in
`MRGSA10SecondSecondaryChebyshevReduction`.  Here the remaining
`X^(1-alpha)` is integrated exactly.  This is the source-faithful step which
produces `X / log X`, rather than the weaker interval-length bound.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SecondSecondarySplit.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Prime/higher-prime-power split of the second A.10 secondary term

The generalized Mangoldt coefficient of a merely multiplicative function
is split into its exact prime part and its higher-prime-power remainder
before either term is estimated.  This file proves that the finite prefix
and the auxiliary interval integral preserve that split exactly.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10HigherPrimePowerMass.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The higher-prime-power mass in GS A.10

The generalized Mangoldt coefficient of an ordinary multiplicative
function can lose a factor `2^k` at `p^k`.  This file proves the finite
geometric estimate which makes that loss harmless: after the prefix-count
factor `p^{-k}`, all exponents `k ≥ 2` have total mass `O(p^{-2})`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SecondSecondaryHigherPrimePower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The higher-prime-power part of the second A.10 secondary sum

For a merely multiplicative coefficient, its generalized Mangoldt function
need not equal `f(n) Λ(n)` at higher prime powers.  This file keeps that
part separate, reindexes the finite convolution prefix, and charges it to
the geometric mass proved in `MRGSA10HigherPrimePowerMass`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9OutsideEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The outside Euler-product bound in GS A.11

This controls the factors outside the two deleted blocks, keeping their
linear real parts and charging only the absolutely summable prime-square
error.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSExponentialCosine.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The elementary exponential--cosine inequality in the GS argument

This is the real-variable inequality used in the maximum-modulus step of
the Granville--Soundararajan proof.  Complex normalizations are recorded
separately below.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9BlockFactor.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The prime-block factor in the GS A.9 argument

This packages the exact consequence of source inequality (A.12) used in
equation (A.11): the hyperbolic-sine factor of a complex block sum is
cancelled by the exponential of its absolute reciprocal mass.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9ActualBlockFactor.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Actual Euler factors in the GS A.11 block estimate

The elementary hyperbolic-sine estimate in `MRGSA9BlockFactor` applies to
the linear prime sum.  Here we compare the genuine local Euler factors with
that linear sum.  The contribution of every higher prime power is quadratic
in the Euler variable, so it is absorbed by a universal multiple of the
prime-square mass.
-/

namespace Erdos67.MRHalaszBands

noncomputable section

/-! ## Direct small-Euler-variable forms

The A.10 contour moves the finite low-prime factor slightly to the left of
`Re s = 1`.  The arguments above only use `Re s ≥ 1` to obtain the local
bound `‖p⁻ˢ‖ ≤ 1/3`.  The following public forms expose that actual analytic
hypothesis, so sufficiently large prime blocks remain available on the
shifted line.
-/

end

end Erdos67.MRHalaszBands

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A13Composition.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The finite Euler-product composition used in GS A.13

This file combines the exact alternating low-factor identity, the ordinary
outside Euler-product bound, and the two actual block-factor estimates.  Its
conclusion is the complete finite Euler inequality inserted into the contour
identity before the maximum-modulus step.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A14FullSeries.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The full-series A.13--A.14 composition

This file combines the two genuine block-factor estimates with the common
high-prime factor.  The outside low-prime factor is kept exact; in
particular, no logarithmic estimate at the prime `2` is required.  Positive
prime-band series then recombine to the Riemann zeta function.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FiniteHighMass.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The finite high-prime Dirichlet mass in GS A.10

The high factor in the second secondary sum is evaluated at
`1 + 2 / log y`.  Its positive Euler product is uniformly bounded: the
prime-linear part is the globally summable exponentially weighted tail,
and the higher-power part is charged to `primeQuadraticConstant`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A14Shifted.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The shifted A.13--A.14 Euler comparison

The A.10 contour evaluates the finite low-prime factor to the left of the
absolutely convergent high-prime factor.  This file records the elementary
cost of that displacement.  The cost is the horizontal gap times the
Chebyshev--Mertens sum `sum (log p) / p`; in the source contour this is an
absolute constant because the gap is `O(1 / log X)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A13ShiftedFinite.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A shifted-line finite A.13 estimate

After the finitely many small primes have been removed, every Euler variable
on the left A.10 line has norm at most one third.  This file packages the
finite A.11 argument in a form which can then be shifted horizontally without
a loss proportional to the number of primes.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A13SourceShift.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source-shaped horizontal displacement for A.13

The low line in the A.10 rectangle may lie just to the left of `Re s = 1`.
The elementary displacement estimate below therefore retains the actual
left-line weight instead of replacing it prematurely by `1 / p`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9SmallPrimeDeletion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Removing the finitely many small Euler factors in A.9

The horizontal product comparison is applied only at primes at least `23`.
This file records that deleting all smaller primes does not alter any of
those local factors, and packages the corresponding nonpretentiousness loss.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A13ShiftedThreeBlock.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Three-block source-line A.13

This combines the finite squared A.13 estimate with the source-shaped
horizontal shift for the outside block and the two deletion blocks.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9SourceRadius.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Automatic source-line radius and displacement hypotheses for A.13

After primes below `23` have been deleted, the source A.10 left line
`sigmaLow ≥ 1/2` puts every remaining Euler variable in the closed ball of
radius `1/3`.  This file also restricts the already-proved complete radial
displacement bound to arbitrary finite subblocks of the primes through `y`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FiniteMassScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite Euler masses in the second GS A.10 secondary

This file scalarizes the two finite norm-Dirichlet masses left by the
distinguished-prime Chebyshev reduction.  The low mass is shifted as one
whole finite Euler product; the high mass uses the exponentially shifted
prime tail.  Both positive majorants are cut off at the actual finite
prefix, avoiding a false infinite-support Euler identity.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9ZetaMajorant.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A zeta majorant for ordinary bounded coefficients
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSRiemannZetaUpper.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# An explicit upper bound for zeta immediately to the right of one

The post-contour scalar estimate in the GS argument uses only the elementary
integral-test bound `ζ(1 + σ) ≤ 1 + 1 / σ`.  This file records that bound
with the exact real-axis normalization used by the existing Euler modules.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FiniteLowMassScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar bound for the finite low-prime mass in GS A.10

The low norm-Dirichlet mass is first dominated coefficientwise by the
positive low-prime Euler product.  The finitely many primes below `23` are
absorbed absolutely.  On all remaining primes, the source horizontal-shift
estimate moves `1-alpha` to `1+1/log y` at constant cost.  The latter product
is bounded by the pole-size estimate for zeta, leaving exactly `O(log y)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10RpowAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The decaying real-power average in the second A.10 secondary
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SecondSecondaryPrimeIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The ordinary-multiplicative prime secondary in GS A.10

The generalized Mangoldt coefficient attached to an ordinary multiplicative
function is split into its prime and higher-prime-power parts.  This file
integrates the source-sharp weighted-Chebyshev estimate for the prime part.
The factor `X^(1-alpha)` is retained until the final integration, producing
the required `X / log X` rather than an interval-length loss.

The last theorem recombines this prime estimate with the separately bounded
higher-prime-power part.  No complete-multiplicativity hypothesis is used.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10DoubleIntegralMajorant.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Double interval-integral majorants for GS A.10

This file records the elementary Bochner-integral estimate used after the
pointwise tailored Perron bound.  It is deliberately independent of the
arithmetic integrand.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10DoubleIntegralMajorantOn.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Rectangle-local double interval-integral majorants

The moving Perron line used in GS A.10 is regular on the source rectangle,
but it need not be regular after the two source parameters are continued to
all of `ℝ × ℝ`.  This file localizes the elementary double-integral
majorant accordingly.  The proof projects both parameters back to the closed
source interval and applies the global lemma to that continuous extension.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10DoubleIntegralMonoOn.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-! Rectangle-local monotonicity for two nested interval integrals. -/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A14SourceRecombine.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source-shaped A.14 recombination after small-prime deletion
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A13A14Source.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source-shaped A.13--A.14 after fixed small-prime deletion

This module packages the exact four-term low Euler factor over the large
primes, applies the source-window horizontal shift, and recombines the high
factor into the full deleted L-series and zeta.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9A10Window.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The exact A.10 alpha--beta window for A.13--A.14

This specializes the shifted source estimate to
`sigmaLow = c₀ - alpha - beta` and `sigmaHigh = c₀ + beta`, where
`c₀ = 1 + 1 / log X` and `alpha,beta ∈ [0,1/log y]`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TailoredPrefixPerron.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# From the inclusive A.10 prefix to its tailored Perron integral

The countable Perron theorem is naturally stated for the starred partial
sum, whereas the finite A.10 reconstruction uses the inclusive positive
prefix.  This file records the exact half-endpoint correction and then
specializes it to the two-block tailored coefficient.  In particular, no
prefix estimate or desired contour bound is assumed.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TailoredPerronWindow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The A.9 source window inside the tailored A.10 Perron line

This file identifies, pointwise in all three contour variables, the exact
A.9 product occurring in the four-factor tailored Perron series.  The two
finite generalized-Mangoldt factors are bounded by their explicit Perron
coefficient masses.  No supremum, prefix estimate, or desired contour bound
is assumed.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10LambdaWindowMass.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Absolute mass of the finite A.10 Mangoldt window

The two auxiliary L-series in the tailored Perron integrand are finite
windows of the high generalized-Mangoldt coefficient.  For completely
multiplicative one-bounded coefficients their absolute masses are bounded
directly by weighted Chebyshev, uniformly through the critical exponent.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10LambdaWindowMassScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar source-line bound for the A.10 Mangoldt windows

The joint absolute-mass estimate for the two finite generalized-Mangoldt
windows contains the exponent

`1 - min (taoExponent X - beta) 1`.

On the source rectangle this is at most `beta`, and hence at most
`1 / log y`.  This file records that scalar simplification, including the
small-prime-deleted specialization used in the A.10 contour.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PerronErrorSchedule.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The source-height Perron error in GS A.10

The A.10 contour is truncated at `T₀ = (log X)²`.  This file makes that
choice in the exact two-block tailored Perron theorem and normalizes by
`X`.  The near-diagonal mass, absolute coefficient mass, and endpoint
coefficient remain concrete; the only scalar simplification is the uniform
bound

`X ^ (taoExponent X - alpha - beta) ≤ exp 2 * X`.

Thus this module does not replace the two generalized-Mangoldt window
factors by pointwise absolute masses in the contour integral.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TailoredPerronContour.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The source A.10 tailored Perron contour

This file inserts the lossless A.9 source-window product into the truncated
Perron integral.  The only analytic input retained is the shifted high-line
charge.  The two finite generalized-Mangoldt factors are discharged by their
proved coefficient-mass bound; no contour or prefix conclusion is assumed.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9SourceRadiusWide.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The widened source line for the beta-dependent A.10 contour

Choosing the Perron parameter `c beta = taoExponent X - beta` keeps the
high factor on the Halasz line.  Its low factor can then lie as far left as
`1 - 3 / log y`.  This file records the corresponding elementary prime
monomial, horizontal-displacement, and quadratic-mass estimates.  The
constants are still absolute: `exp 3` replaces `exp 2`, and `exp 6`
replaces `exp 4`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9LeftLine.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Explicit left-line bound for the GS A.9 maximum-modulus step

The arithmetic input on the left side of the A.9 rectangle is the ordinary
Euler bound at `1 + 1 / log X`.  This file removes the logarithm of zeta from
that bound using the elementary real-axis pole estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9SourceHalaszPoint.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source A.13--A.14 at the Halász point

The fixed-small-prime deletion loses only half of the original
nonpretentiousness threshold.  This file applies the ordinary Halász-point
Euler bound and absorbs the real zeta pole, leaving the contour-ready
logarithmic prefactor and exponential saving.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9SourceHalaszPointWide.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A.9 at the widened low line and fixed Halasz high line

This is the source A.13--A.14 estimate needed by the beta-dependent A.10
Perron line.  The high factor remains exactly at `taoExponent X + it`; only
the finite low Euler factor moves as far left as `1 - 3 / log y`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9SmallPrimeRestore.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Restoring the fixed small-prime Euler factors

The source-sharp horizontal comparison is applied after deleting the
finitely many primes below `23`.  For the two-block coefficient these
primes all lie in the common outside band, so the original alternating low
series is exactly the deleted alternating low series multiplied by one
fixed finite Euler product.  This file records that exact restoration and
its uniform norm bound.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRIntervalBetaSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A beta sieve on arbitrary integer intervals

The concrete beta sieve used by `MRTDensity` is packaged on `[1,X]` (or,
equivalently, on a translated dyadic interval).  The finite Halasz argument
also needs the same dimension-one estimate on an arbitrary interval
`(L,U]`.  This file changes only the interval model: the Rosser main-term
estimate is reused verbatim, while exact floor counting gives remainder at
most one for every sieve divisor.  Consequently the final level remainder
is still exactly `(Q^S)^2`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10ShortPrimeIntervalBeta.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A beta-sieve upper bound for primes in a short interval

The vertical mean-value lemma used in the Granville--Soundararajan form of
finite Halasz needs a genuinely short-interval prime estimate.  The global
Chebyshev bound is not sufficient.  This file records the first arithmetic
step of that estimate: primes in `(L,U]`, when `Q < L`, are contained in the
integers coprime to the product of the primes in `[3,Q]`.  The arbitrary-
interval beta sieve therefore gives a short-interval upper bound, with its
finite level remainder left explicit.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszGaussianMean.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A Gaussian local-pair mean square for finite Halasz polynomials

The uniform-spacing Montgomery--Vaughan estimate loses the largest
frequency in the support.  For the positive prime-band factors in the
finite Halasz argument this is too expensive.  The source proof instead
uses a band-limited majorant, which sees only pairs whose logarithms are
close.  A Gaussian gives an equally useful, and completely explicit,
finite version: after expanding the square, the interaction of two
frequencies is suppressed by

`exp (-(freq r - freq s)^2 / (4 b))`.

Everything in this file is a finite sum.  In particular, the theorem does
not pass from a complete `LSeries` to a finite tail.
-/

namespace Erdos67.MRHalaszBands

noncomputable section

/-! ## Logarithmic-polynomial specialization -/

/-! ## Reassembling dyadic coefficient shells -/

end

end Erdos67.MRHalaszBands

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszGaussianLocalPair.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Local-pair Gaussian bounds for finite Halasz factors

This module replaces the global `cardinality × square-mass` estimate in
the first Gaussian implementation by a row-wise close-pair estimate.  The
key point is that a Gaussian row only sees an interval of length `O(U/T)`
inside `(0,U]`; the arbitrary-interval beta sieve therefore cancels the
outer Gaussian factor `T`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszGaussianSchur.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A Schur bound for the finite Gaussian Halasz majorant

The Gaussian mean-square identity retains the decay between distinct
logarithmic coefficient shells.  This file records a finite block Schur
test and then specializes it to dyadic logarithmic shells.  In contrast
to pointwise triangle inequality, the resulting loss is a universal row
sum, not the square of the number of shells.
-/

namespace Erdos67.MRHalaszBands

noncomputable section

/-! ## Dyadic logarithmic shell kernel -/

/-! ## Actual shell support -/

end

end Erdos67.MRHalaszBands

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeGaussianNearRow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The near part of a Mangoldt-prime Gaussian row

For a fixed prime `n`, primes `m` with `n/4 < m ≤ 4n` have weight
`log m / m ≤ 4 log X / n`.  The already formalized additive Gaussian
bucket estimate, applied to a prime block lying below the Lambda window,
then supplies the source-sharp `1/T` row contribution.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10GaussianSchurWeighted.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Weighted Schur reduction for the Gaussian mean value

GHS Lemma 2.6 is obtained by combining a local prime-mass estimate with a
weighted Schur test.  This file isolates the purely analytic finite-sum
part.  It is deliberately stated for arbitrary nonnegative weights: the
arithmetic specialization uses

`q(n) = Λ(n) n^(1-2σ)` and `w(n) = Λ(n)/n`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeLambdaL2.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# GHS-type vertical mean square for the prime Lambda window

This module combines the short-prime Gaussian row with a weighted Schur
test.  The result is the finite, ordinary-multiplicative prime part of the
GHS Lemma 2.6 input used in GS Appendix A.10.  The final weighted diagonal
sum is intentionally kept explicit; this is the source form
`sum n |a(n)|^2 Lambda(n)` and is scalarized only after pairing the two
opposite real shifts.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRFiniteHalaszSchurGeometric.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Uniform geometric bound for the finite Halász Schur shells

At the shifted line `sigma > 1`, the dyadic Schur shells form a genuine
geometric series.  This file retains that decay instead of paying the number
of shells.  The resulting bound is uniform in the finite prefix and can
therefore be passed through the countable positive-pair limit.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeLambdaDiagonal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar diagonal bounds for the prime Lambda window

This module scalarizes only the diagonal sum left by the weighted Schur
mean-square theorem.  The two opposite real shifts are kept paired, as in
GHS Lemma 2.6; no pointwise bound for the Lambda polynomial is introduced.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10VerticalCauchy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A consumer form of vertical Cauchy--Schwarz for GS A.10

The GHS window estimate naturally exports two numerical second-moment
bounds.  This file turns those bounds directly into the corresponding
three-factor contour estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeVerticalCauchy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Vertical Cauchy bound for the prime Lambda pair

This module is the contour-facing composition of the two weighted-Schur
second moments.  It deliberately retains the common finite beta-sieve row
bound, so later parameter choices can be made independently of the
multiplicative coefficient and of the Archimedean threshold.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10CoefficientMassConvolution.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Absolute Perron masses of Dirichlet convolutions

The coefficient-mass error in the GS A.10 Perron formula factorizes across
Dirichlet convolution.  This file records that general inequality and the
exact behavior under the real coefficient shifts used by the tailored
four-factor coefficient.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10LambdaWindowMassOrdinary.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Absolute A.10 Mangoldt-window mass for ordinary multiplicative functions

For an ordinary multiplicative coefficient the generalized Mangoldt
function need not be bounded by the classical von Mangoldt function at
higher prime powers.  We split it into its exact prime part and the
geometrically bounded higher-prime-power part.  This supplies the absolute
coefficient mass needed by the truncated Perron error without assuming
complete multiplicativity.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10LambdaVerticalSplit.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Exact vertical split of the finite A.10 Lambda window

The actual generalized-Mangoldt window is split before any norm is taken.
Its prime part is exactly the polynomial controlled by the GHS weighted
Schur estimate; the remaining polynomial contains only higher prime powers.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10LambdaVerticalContour.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The actual finite A.10 Lambda-window contour bound

This module combines the prime-window weighted-Schur estimate with the exact
prime/higher-prime-power split.  The reflection `t ↦ -t` is kept explicit:
the finite `LSeries` convention produces the prime polynomials at frequency
`-t`, while the Schur theorem was stated at frequency `t`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourcePerronEnvelope.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The source-shaped A.13--A.14 Perron envelope

This file keeps the beta-shifted full deleted L-series and the genuine
Perron denominator visible.  In particular, it does not replace the
A.13--A.14 factor by the fixed-height Halasz scalar.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRectangleMaximumModulus.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Maximum modulus on a closed rectangle

This small wrapper packages the form of the maximum-modulus principle used
in the finite Halasz contour argument.  The analytic function is controlled
separately on the four sides of an open rectangle; the conclusion holds on
the corresponding closed rectangle.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceMaximumModulus.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Maximum modulus for the beta-shifted A.10 source envelope

The analytic function is `L(g,s) / s^2`, with `g` obtained by deleting the
fixed primes below `23`.  The left edge uses nonpretentiousness, the remote
right edge and the two horizontal edges use the zeta majorant, and the
interior point keeps the source shift `beta` visible.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9SourceHalaszPointWideLocal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Pointwise source A.9 at the Halász point

The global `MRArchimedeanNonpretentious` hypothesis in the original source
wrapper is stronger than the Euler argument needs.  This file records the
pointwise version.  It is useful when a minimizer dichotomy supplies a
distance lower bound only on the central Perron window.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceMaximumModulusLocalHeight.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source maximum modulus from a local height distance hypothesis

The source rectangle only needs pretentious separation on its actual
vertical range.  This module records that local-height form, retaining the
same source maximum-modulus scalar as the global `MRArch` wrapper.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10BetaSourceSchedule.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A fixed-depth beta-sieve schedule for GS A.10

For a beta-sieve constant `Cβ`, this module chooses a fixed admissible depth
and the source cutoff

`Q(y) = ceil (exp (log y / (16 S)))`.

The depth depends only on `Cβ`; all subsequent thresholds are therefore
eventual only in `y`.  The factor `16` leaves the finite-level remainder at
the fixed power scale `y^(1/8)` after squaring `Q^S`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeLambdaNonuniformSchur.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Row-dependent weighted Schur bounds for the A.10 prime polynomial

The uniform Schur bound loses the dependence of the Gaussian row on its
base prime.  This module keeps the row majorant `R n` inside the diagonal
sum.  In particular, a local beta-sieve density of size `1 / log n` is not
replaced by its worst value at the bottom of the prime window.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeLocalRow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Row-local beta sieve for the A.10 prime Gaussian kernel

Unlike the uniform estimate in `MRGSA10PrimeGaussianNearRow`, the sieve
cutoff in this file is allowed to depend on the row centre `n`.  It is only
required to lie below `n / 4`, hence below every prime in the near window.
The logarithmic weight is also kept local, as `log (4n)`, rather than being
enlarged to `log X`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeLogHarmonicShell.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Logarithmic prime mass on multiplicative shells

The uniform bounded-error prime-log Mertens estimate immediately controls the
logarithmically weighted prime mass of `(A,B]`.  This file packages that
subtraction argument, its factor-four specialization, and subset forms that
can be applied directly inside `gsA10PrimeWindow`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeGaussianFarShell.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A uniform Gaussian row bound from logarithmic prime shells

The fixed-gap estimate in `MRGSA10PrimeGaussianNearRow` pays the entire
prime-log harmonic mass after extracting just one Gaussian factor.  Here we
retain all of the Gaussian decay.  We put each prime `m` in its unique dyadic
shell `(2^k,2^(k+1)]`; the two-sided prime Mertens estimate gives a uniform
bound for the weighted mass of every shell, while the existing Gaussian
dyadic-shell theorem has a uniformly bounded row sum.

Although motivated by the far part, the resulting argument bounds the entire
prime row.  In particular the far row is bounded by the same universal
constant, independently of `X`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeLambdaBetaDiagonal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Beta-sensitive fixed-high prime-Lambda diagonals

The auxiliary fixed-high A.10 windows lie on the real lines `c₀ - 2β` and
`c₀`.  The old scalar diagonal bound discarded the weight `(n/N)^(4β)` on
the left line and therefore paid the full harmonic mass.  Dyadic Chebyshev
summation retains this weight and replaces that left mass by `O(1 + 1/β)`.

For the two *separate* L² diagonals this gives the paired square-root scale

`N^(2β) * sqrt (H(X) * min (H(X), C * (1 + 1/β)))`.

This is the strongest conclusion available from the *fixed-high* separate
diagonals: the unshifted right diagonal still has harmonic size `H(X)`.

The actual source windows are symmetric, on `c₀ - β` and `c₀ + β`.  For
that pair the same shell argument gives beta decay on the right as well as
beta growth on the left.  We therefore also prove the contour-facing bound

`N^β * min (H(X), C * (1 + 1/β))`

for the product of the two diagonal square roots, with `β = 0` handled by
the original harmonic budget.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FixedHighVerticalContour.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Fixed-high A.10 vertical contour

The moving-Perron reconstruction uses the two Lambda-window lines
`c₀ - 2β` and `c₀`, not the symmetric lines `c₀ - β` and `c₀ + β`.
This module specializes the generic prime mean square separately at shifts
`2β` and `0`, then adds the exact higher-prime-power correction.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingPerronHigh.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Fixing the A.10 high factor by moving the Perron line

The norm of a complex Dirichlet series is not monotone when its real part
is increased, so the beta-shifted high charge cannot be deduced from its
value at beta zero.  The source-correct contour instead chooses the Perron
parameter `c beta = taoExponent X - beta`.  Then the high factor is exactly
at the Halasz point, while the finite low factor is evaluated at
`taoExponent X - alpha - 2 * beta`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FixedHighTailoredVertical.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The fixed-high vertical bound for the actual tailored A.10 coefficient

This module joins the pointwise A.9 bound for the low/high factor to the
weighted-Schur estimate for the two finite Mangoldt windows.  The two window
lines are the source-correct fixed-high lines `c₀ - 2β` and `c₀`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FixedHighVerticalScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar higher-prime-power correction on the fixed-high contour

The two actual Mangoldt-window lines are `c₀ - 2β` and `c₀`.  Thus the
right line has no absolute-mass growth, while all three higher-prime-power
corrections on the left are covered by the single source factor
`X ^ (2 / log y)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FixedHighTailoredVerticalScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar higher-prime-power error for the tailored fixed-high contour

This is the clean handoff from the exact A.9/weighted-Schur contour theorem
to the eventual parameter schedule: the prime-energy term remains exact,
while the higher-prime-power correction is an explicit scalar.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingPerronContour.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The undeleted A.10 contour on the beta-dependent Perron line
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingPerronIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The A.10 Perron integral on the beta-dependent line

The Perron parameter is moved from `c₀` to `c₀ - beta`.  Consequently
the common high-prime factor remains exactly at the Halasz point `c₀ + it`,
while the actual Perron line is `c₀ - alpha - 2 beta`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingKernelRpow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The exact moving Perron-kernel power

The fixed-high A.10 contour may keep the exact moving real power
`X^(taoExponent X - alpha - 2 beta)`.  The only loss in the Perron
denominator is the factor two coming from the lower bound `Re s ≥ 1/2`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10WeightedVerticalCauchy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Perron-weighted vertical Cauchy--Schwarz

This file retains one power of the Perron denominator in each square
energy.  A dyadic shell argument converts a cumulative symmetric energy
bound `E₀ + E₁ R` into an explicit logarithmic number of shell costs.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRTFiniteThreshold.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Uniformizing finitely many Matomäki--Radziwiłł thresholds

The analytic theorem naturally returns a threshold `X₀(H)` after `H` has
been fixed.  Downstream, `H` ranges over a fixed finite interval.  Taking the
finite supremum therefore produces a single threshold without changing the
source-level quantifier order.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceYSchedule.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# An explicit source cutoff for GS A.10

The source proof of GS Lemma A.10 needs a natural cutoff which grows faster
than every fixed power of `log X`, but remains subpolynomial in `X`.  We use

`y(X) = ceil (exp (sqrt (log X)))`.

Keeping the ceiling in the definition is useful downstream: its lower bound
is exact, while its additive upper error costs only `log 2` after taking a
logarithm.  This file records both the structural inequalities and the
vanishing scalar errors used by the A.10 parameter schedule.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeLambdaSourceCumulative.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source-scheduled cumulative prime-Lambda energy

This downstream leaf packages the analytic assembly after a prime Gaussian
row has been written in the affine form `A / R + B`.  The inverse-radius
term becomes the height-independent energy `E₀`, while only `B` is charged
to the dyadic-shell coefficient `E₁`.

The source-local row supplies `1536 * Csrc / R`; the multiplicative-shell
far theorem supplies another universal `80 * M / R`.  Thus both enter
`E₀`.  Only the source-small density tail and finite-level remainder enter
`E₁`, so the dyadic shell count never multiplies a large `log X` term.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourcePrimeVerticalContour.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Ordinary vertical prime-pair estimate on the source A.10 lines

The maximum-modulus estimate for `L(g,s) / s^2` absorbs the Perron
denominator.  Consequently the remaining source vertical integral uses the
ordinary (rather than reciprocal-weighted) prime-Lambda second moments.
This file packages their beta-sensitive symmetric square-root product.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SymmetricVerticalScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Higher-prime-power correction on the symmetric source lines

For the genuine A.10 pair `c₀-beta`, `c₀+beta`, the right line has no
absolute-mass growth and the left line costs only `(X/y)^beta`.  Retaining
this exact factor is essential: it cancels against the beta decay in the
Perron power before the auxiliary integration.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/DyadicGeometric.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Summing dyadic power-saving blocks

This elementary lemma packages the geometric summation used by the
fixed-depth Weyl argument.  A norm bound `C X⁻ᵟ` for every interval
`(X,B]`, `B ≤ 2X`, gives the same order of bound for an arbitrary tail,
with the exact geometric factor `(1 - 2⁻ᵟ)⁻¹`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrimeLambdaBetaDiagonalScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar form of the symmetric beta-sensitive prime-Lambda diagonal

The source-symmetric diagonal budget is the minimum of a logarithmic bound
and a reciprocal-beta bound.  This file packages the elementary interpolation
between those two estimates in the form needed by the A.10 contour:

`B(X, beta) <= C / ((log X)⁻¹ + beta)`.

All constants are explicit and independent of `X` and `beta`.  The endpoint
`beta = 0` is handled through the logarithmic branch of the definition rather
than by a limiting argument.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceFullVerticalContour.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Full source-line vertical contour after maximum modulus

This module keeps the genuine lines `c₀-beta` and `c₀+beta`.  It combines
the ordinary symmetric prime energies with the explicit higher-prime-power
split.  The common factor `((X / y) : ℝ)^beta` is retained in both terms.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceFullVerticalContourLocalHeight.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source A.10 vertical contour from local-height separation

This is the local-window counterpart of the source affine vertical estimate.
It retains the existing vertical budget verbatim, but needs distance only for
the frequencies actually integrated.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceContourLocalEnvelope.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A continuous source-rectangle envelope for the fixed A.10 contour
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceContourLocalEnvelopeLocalHeight.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source contour envelope from local-height separation
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9RpowIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The elementary power integral in the GS A.9 contour estimate

After the contour and maximum-modulus estimates, the remaining real integral
is the integral of `σ⁻³ᐟ²` over a positive interval.  We record both its exact
value and the one-sided bound used by the quantitative argument.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceBetaIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The source alpha--beta contour integral

On the original A.10 lines the Perron power and the symmetric prime-window
diagonal contain the product

`X^(c₀-alpha-beta) * (X/y)^beta`.

The beta powers cancel before integration.  The remaining beta singularity
has order `3/2`, so its integral is `O(sqrt (log X))`; the alpha integral
contributes `X / log X`.  This file records that scalar calculation without
any analytic L-series input.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceHPPBetaIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The square-root beta pole in the source HPP contour term

The higher-prime-power correction has only
`sqrt (((log X)⁻¹ + beta)⁻¹)`.  This file records the corresponding source
alpha--beta rectangle bound, retaining the additional factor `eta`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceContourLocalIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-! Scalar integration of the continuous fixed-source contour envelope. -/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceTailoredPerronContinuousOn.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Local continuity of the source A.10 Perron integral

The source contour uses the fixed Perron parameter `c₀`.  Thus its low
line is `c₀ - alpha - beta`, while its high and Mangoldt lines are
`c₀ + beta` and `c₀ ± beta`.  The denominator may vanish outside the
source rectangle, so the correct statement is local `ContinuousOn`, not
global continuity.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceContourLocalizedLocalHeight.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Localized fixed-source contour from local-height separation
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceContourRow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The source affine prime row at one contour height

This is the direct row interface consumed by the full A.10 contour theorem.
It combines the row-local beta sieve with the inverse-radius far shell,
without passing through a cumulative or weighted-energy wrapper.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRPerronNearProgression.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The Perron near kernel on a multiplicative progression

After the two generalized-Mangoldt variables in A.10 are fixed, the
remaining coefficient index runs through multiples of their product.  The
two multiples adjacent to the Perron endpoint cost at most one each; all
other multiples retain a reciprocal factor of the progression modulus.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRPerronNearTripleConvolution.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A three-factor Perron near-mass bound

This is the finite hyperbola reindexing needed after the low--high A.10
coefficient has been grouped as one factor and the two generalized-Mangoldt
windows as the other two factors.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TailoredNearMass.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A lossless near-mass bound for the tailored A.10 coefficient

The two finite generalized-Mangoldt windows are kept distinguished.  The
remaining low--high coefficient is bounded by the single whole Shiu weight;
there is no four-deletion triangle inequality and no global coefficient-mass
loss.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10NearWeightAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The two-shift positive exponential average in A.10

This is the real, nonnegative version of the exact complex exponential
average.  It is used after taking norms in the Perron near-mass term: the
two auxiliary integrations recover one reciprocal logarithm of the product
and one reciprocal logarithm of the second distinguished factor.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10JointHighAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The joint high-factor average in the A.10 rectangle

The two Mangoldt factors must be averaged together with the shifted high
factor.  At a fixed high integer `H`, the alpha integral produces
`1 / log H`, while the beta integral produces `1 / (2 log (H / a))`.
The two von-Mangoldt divisor identities cancel these denominators exactly.
This is the finite joint estimate which is lost if the two distinguished
prime-power variables are estimated separately.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10JointTailoredAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The actual tailored coefficient is controlled by the joint high average

The alternating low coefficient is kept intact.  Complementary prime
support extracts it at the low part of `n`; the remaining three high
factors are bounded by `gsA10JointHighMajorant` at the high part of `n`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10JointNearProjection.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Joint A.10 near-mass and half-endpoint projection error

The coefficientwise joint rectangle estimate is commuted through the finite
Perron near kernel.  Thus the arithmetic near mass is reduced to the scalar
coefficient-one kernel mass, with no separate loss for each Mangoldt pair.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TwoBlockAtypicalScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A source-scale atypical-set bound for two prime blocks

This file specializes the finite beta-sieve density theorem to the two
blocks used in the A.10 centered decomposition.  It also fixes a canonical
pair corresponding to the half-open source intervals

`(3, 2^K]` and `(2^K, 2^(K^2)]`.

Since `primesInBlock` uses closed natural intervals, these are encoded as
`(4, 2^K)` and `(2^K + 1, 2^(K^2))`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TwoBlockAtypicalLargeScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Canonical A.10 blocks with the small primes removed

The moving A.10 contour treats every prime below `23` as part of the
outside factor.  Accordingly, this file replaces the first canonical
block `(3,2^K]` by `(23,2^K]`.  Since `primesInBlock` uses a closed
natural interval, the latter is encoded by `(24,2^K)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingPerronCanonicalBlocks.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Moving A.10 contour for prime blocks above the fixed small-prime cutoff

This is the source-facing specialization used after narrowing the first
canonical prime block to begin at `23`.  The two `hlarge` hypotheses of the
Euler comparison are discharged definitionally from the block endpoints.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10CoefficientMassSourceScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source-line scalar bounds for the A.10 coefficient mass

The absolute Perron mass of the alternating low factor is majorized by the
positive low Euler series, while the common high factor is majorized by the
positive high Euler series.  The large-prime part of the low series is then
shifted to the fixed Tao line and recombined with the high series.  This
retains only one zeta pole, rather than paying separate `log y` and
`log X / log y` bounds.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10CoefficientMassBaseScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Logarithmic scalar for the ordinary A.10 window mass

The ordinary-multiplicative Mangoldt window has a prime contribution of
order `Nat.log 2 X` and an explicit higher-prime-power contribution.  Once
the source cutoff satisfies `log(X)^4 <= y`, the latter is smaller than one
logarithmic unit, so the whole mass is `O(log X)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PerronRpowAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The moving-line power saving in the GS A.10 Perron error

The lower generalized-Mangoldt window on the A.10 Perron line can cost the
factor `X ^ (1 - min (c - beta) 1)`.  It must be combined with the original
Perron power before the auxiliary variables are bounded.  The `beta` growth
then cancels, leaving the decaying alpha average `X ^ (1 - alpha)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PerronMassAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Averaging a source-line Perron mass envelope

The coefficient-mass error in GS A.10 carries the moving Perron power
`X^(c-alpha-beta)`.  Its lower auxiliary line may contribute the opposite
growth `X^(1-min (c-beta) 1)`.  This file packages the elementary fact that
an additional nonnegative constant factor may be retained while the two
powers are averaged over the source square.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingPerronProjection.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Projection onto the moving A.10 Perron line

The beta-dependent Perron parameter `c = taoExponent X - beta` keeps the
high Euler factor at the fixed Halasz point.  This file records the exact
prefix projection at height `log(X)^2` and scalarizes only the complete
coefficient-mass term.  The genuinely local near-diagonal mass and the
half-endpoint correction remain explicit.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TailoredNearMassOrdinary.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Ordinary-multiplicative near mass for the A.10 tailored coefficient

For an ordinary multiplicative coefficient, the generalized Mangoldt
coefficient agrees with the classical prime contribution only at primes.
This module retains the exact higher-prime-power part in two explicit,
nonnegative hyperbola weights.  Its reciprocal mass is controlled by the
already formalized geometric higher-prime-power estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10HalfEndpointOrdinary.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Ordinary-multiplicative half-endpoint error in the A.10 Perron formula

The half-jump in the finite Perron formula is a single coefficient, not a
vertical coefficient mass.  For an ordinary multiplicative function its two
generalized-Mangoldt factors are split into their exact prime parts and their
higher-prime-power corrections.  The prime--prime contribution retains the
classical `log(X)^2` pointwise bound.  All failure of the completely
multiplicative estimate is isolated in one explicit, nonnegative divisor
remainder with the strict source window still present.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10HalfEndpointOrdinaryScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar ordinary-multiplicative A.10 half-endpoint bound

The fixed endpoint divisor triples are reindexed before estimation.  Once
divided by `X`, every distinguished pair is bounded by the product of its
two reciprocal masses; hence no divisor-count loss occurs.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TailoredNearMassScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalarization of the tailored A.10 near mass

The constant part of the hyperbola is summed one distinguished variable
at a time.  The reciprocal part separates into the square of the weighted
Chebyshev mass.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10HighPrimePairCount.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Counting the two high-prime factors in the A.10 near term

After the alpha--beta exponential average, the prime--prime part of the
near mass is reduced to counting pairs of primes above the source cutoff.
This file records the elementary Chebyshev bound for that count.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10NearPrimeAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Averaging the prime--prime part of the A.10 near mass

The sharp finite Lambda-window weight retains both real shifts.  Averaging
their product over the auxiliary rectangle cancels the two logarithmic
prime weights, leaving at most one unit per ordered high-prime pair.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10NearHPPAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Averaging the higher-prime-power part of the A.10 near mass

This module is the ordinary-multiplicative companion to
`MRGSA10NearPrimeAverage`.  It separates the three terms containing at
least one higher-prime-power Lambda coefficient.  The real shifts are kept
exactly: each pair is a fixed zero-shift coefficient times the same
two-variable exponential occurring in the prime--prime term.

The final lemmas give both the sharp reciprocal-logarithm average and a
uniform zero-shift envelope.  The latter is designed to be summed using
`gsA10HigherPrimePowerGeometricMass`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10CoefficientInterchange.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite coefficient interchange for the GS A.10 auxiliary averages

The tailored A.10 coefficient is a four-fold Dirichlet convolution.  This
file expands one coefficient into three nested divisor sums, commutes those
finite sums with the two auxiliary interval integrals, and evaluates the
three resulting real coefficient shifts.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10OrdinaryMovingProjectionAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Averaged ordinary-multiplicative moving Perron projection

This module combines the three source-correct projection errors only after
the alpha--beta average: the local near kernel is split into its prime and
higher-prime-power parts, the moving complete mass uses its existing
rectangle estimate, and the half endpoint uses the ordinary scalar bound.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FixedHighTailoredPerron.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Fixed-high Perron contour for the source-deleted A.10 coefficient

The weighted-Schur vertical theorem controls the two Mangoldt windows.  This
module inserts the genuine Perron kernel before applying that theorem.  Thus
no pointwise absolute-value bound is taken on either Mangoldt window.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10GlobalSecondaryShiu.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The source-size GS A.10 global secondary

The two source Lemma 2.4 secondary terms are bounded together here.  The
first term uses the direct Shiu majorant.  For the integrated generalized-
Mangoldt term, Chebyshev is applied to its distinguished prime-power
variable before integration; the remaining two finite Euler masses are the
whole alternating low factor and the whole high factor.  Thus no deletion-
block triangle inequality or cardinality loss is introduced.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TailoredPerronRectangle.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The complete tailored A.10 source rectangle

The pointwise source-window Perron bound is integrated over the auxiliary
alpha--beta square without continuity or cardinality loss.  The resulting
prefix-mean theorem exposes only the shifted-high-line charge and the exact
Perron near-mass/coefficient-mass/endpoint error.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FixedHighRestoredPerron.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The fixed-high A.10 Perron contour after restoring the small Euler factors

The weighted-Schur argument in `MRGSA10FixedHighTailoredPerron` was first
packaged for the coefficient with all primes below `23` deleted.  For the
large canonical two-block schedule those primes lie in the common outside
band.  We may therefore restore their single finite Euler product on the
joined low/high factor, while retaining the two generalized-Mangoldt windows
inside one vertical Cauchy estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10JointProjectionSource.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Joint source projection onto the moving A.10 line

The near-diagonal mass and the half endpoint are averaged jointly before
absolute values are discarded.  The coefficient-mass rectangle is then
added using its already proved moving-power estimate.  Nothing in this
module depends on a particular choice of the two selected prime blocks.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10FixedSourceProjection.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Joint projection onto the fixed source A.10 contour

This is the fixed-line counterpart of `MRGSA10JointProjectionSource`.
It matches the contour in `MRGSA10SourceFullVerticalContour`: the Perron
parameter is `taoExponent X`, the low line is `c-alpha-beta`, and the two
finite Mangoldt windows lie on `c-beta` and `c+beta`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourcePerronIntegratedNorm.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Norm of the integrated fixed-source Perron contour

The analytic contour theorem controls the double integral of the pointwise
norm.  This module turns that bound into the norm of the actual integrated
Perron expression using only continuity on the source rectangle.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourcePerronIntegratedRawScheduleLocalHeight.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Raw scheduled source Perron norm from local-height separation
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA9ContourScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Scalar absorption after the GS A.9 contour estimate

The analytic part of the A.9 argument leaves a factor
`X / L * (sqrt L * exp (-M / 2) + 1)` multiplying an integral of size at
most `2 * sqrt L`, together with an `X / sqrt L` error.  This file records
the elementary normalized consequence separately from the contour proof.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceMaximumModulusScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Scalar form of the A.10 maximum-modulus envelope

This file separates the elementary normalization in `log X` and the loss
from the natural-number halving of the Archimedean distance parameter.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRHalaszMinimizer.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A minimizing Archimedean frequency

The squared pretentious distance is a finite continuous function of the
Archimedean frequency.  Consequently it attains its minimum on every
compact frequency interval.  This is the compactness step used when the
near and medium vertical ranges in the Halasz argument are centered at a
minimizing frequency.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealPrefixNormToSigned.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# From norm stability to signed stability for real prefix means

Real prefix means can change sign only by crossing zero.  Their adjacent
increments are `O(1/N)`, so uniform stability of their absolute values on
an integer interval already gives uniform stability of the means themselves.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/TwistSeparationEdges.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Elementary endpoint cases of the polynomial-height correlation bound

These cases do not use an analytic prime-correlation estimate: their quantified
frequency window is empty.  They are kept separate from `TwistSeparation.lean`
so that the analytic development can import them at its chosen layer.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/TwistSeparationLFunction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# From Dirichlet L-function bounds to the finite Euler logarithm

This file isolates the exact infinite-to-finite Euler-product comparison used
in the polynomial-height twist estimate.  The analytic input controlling the
size of the L-function is deliberately kept separate from the elementary
Euler-product bookkeeping.
-/

namespace Erdos67

noncomputable section

/-! ## Consuming a high-height L-series estimate -/

/-! ## The weaker little-oh endpoint -/

end

end Erdos67

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealCompactTwistSeparation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Compact opposite-twist separation

On a fixed annulus away from the pole, the Riemann zeta function is bounded.
The existing finite/full Euler-log comparison then shows that the reciprocal-
prime distance between opposite Archimedean twists grows like `log log X`,
uniformly on that annulus.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealPretentiousSymmetry.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Pretentious symmetry for real-valued coefficients

For a real-valued one-bounded function, proximity to the Archimedean
twist `n^(it)` forces the two opposite twists `n^(it)` and `n^(-it)` to
be close.  This is the deterministic reduction used in the real-valued
Matomäki--Radziwiłł argument away from the central frequency.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogFourierPhase.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The logarithmic twist as a real Fourier phase

This is the exact normalization adapter between the complex-power notation
used for Dirichlet series and the `e(x) = exp(2πix)` notation used by the
finite higher-derivative estimates.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogDerivativeTower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The derivative tower of a logarithmic phase

This file records, uniformly in the natural derivative order, the elementary
calculus facts for the real phase `x ↦ a * log x`.  For positive derivative
order `j`, its `j`-th derivative is

`a * (-1)^(j - 1) * (j - 1)! * x^(-j)`.

The final lemmas package the exact absolute value and its upper and lower
bounds on a positive dyadic interval.  These are the hypotheses needed by
finite derivative tests for exponential sums.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogPhaseHigherDerivative.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A finite higher-derivative test for the logarithmic phase

This file connects the elementary derivative tower of `a * log x` with the
controlled Weyl--Kusmin--Landau machinery.  The statement is deliberately
finite: for every off-diagonal leaf generated by `s` identical controlled
Weyl steps, explicit lower and upper derivative inequalities imply the exact
terminal increment condition.

The alternating sign of the logarithmic derivatives is harmless.  We
multiply the whole derivative tower by `(-1)^s`, apply the nonpositive-next-
derivative form of the finite derivative test, and then remove this global
sign from the terminal condition.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/ResidueLogPhase.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Residue-class logarithmic sums as consecutive real-shifted phases

This file gives the exact reindexing needed to apply a consecutive-interval
Weyl estimate to one residue class modulo a positive integer.  The first
integer in the residue class at or above the left endpoint is selected by
well-ordering; the selected terms are then an initial range with common
difference the modulus.

After passing to real logarithms, that common difference contributes only a
constant Fourier phase of norm one.  Consequently the norm of the residue
class sum is *equal* to the norm of a consecutive logarithmic-phase sum with
a positive real starting point.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/VanDerCorput.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite van der Corput differencing

This file contains a finite, quantitative form of the first differencing step
in van der Corput's method.  The abstract version applies to any family of
representatives of the same finite sum.  The additive-group version rewrites
the result in terms of the usual correlations

`sum x, a x * conj (a (x + r))`.

Taking the finite additive group to be a sufficiently large cyclic group and
extending an interval-supported sequence by zero gives the standard interval
form without boundary terms wrapping around.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/IntervalVanDerCorput.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The interval form of finite van der Corput differencing

This file specializes the abstract finite-family inequality to translates of
an interval-supported complex sequence.  The translating ambient interval is
`range (N + H)`, so every displayed correlation is an ordinary, non-cyclic
correlation and no wrap-around convention is hidden in the statement.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogSecondDerivative.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# One-step van der Corput for a logarithmic phase

This file treats the height band which corresponds to one classical
second-derivative step.  For the phase `a * log (N+n)`, a lag `r` produces
the singleton controlled-Weyl history `[(r,1,0)]`.  Its terminal increment
has size comparable to `a*r/N^2`; the finite Kusmin--Landau theorem therefore
bounds the lag correlation by `9*N^2/(a*r)`.  Summing over the lags gives the
usual harmonic loss.
-/

namespace Erdos67.LogSecondDerivative

noncomputable section

/-! ## Real starts and arbitrary prefixes -/

/-! ## A uniform power-saving specialization -/

end

end Erdos67.LogSecondDerivative

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogSecondDerivativeReal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# One-step logarithmic-phase estimates with a real starting point

Residue-class decomposition changes the beginning of a dyadic block from an
integer to a positive real number.  This file proves the one-step van der
Corput estimate directly for that real start and for an arbitrary prefix
length.  No rounding loss is hidden in the statement.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogWeylParameters.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Numerical parameters for Weyl differencing of a logarithmic phase

On a dyadic block of length `N`, suppose that the height `T` lies between
`N^r` and `N^(r+1)`.  We use `s = r+1` Weyl steps.  The derivative of order
`s+1` has size comparable to `T * s! / N^(s+1)`.  The step size below
normalizes its upper bound, while the (much smaller) shift-count exponent
leaves room for both a Kusmin--Landau terminal saving and the boundary loss.

This file contains only the numerical argument.  The derivative identities
and the verification of the terminal increment condition belong in the
logarithmic-phase file which consumes these parameters.
-/

namespace Erdos67.LogWeylParameters

noncomputable section

/-! ## The rounded logarithmic-phase parameters -/

/-! ## Closing the numerical controlled-Weyl envelope -/

end

end Erdos67.LogWeylParameters

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogControlledWeyl.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A finite controlled-Weyl estimate for a logarithmic phase

This module closes the finite higher-derivative argument on one dyadic
height band.  It combines the explicit logarithmic leaf condition with the
rounded parameters and the exact finite-history Weyl envelope.

The saving here is the ordinary repeated-Weyl saving `2⁻ˢ`.  The theorem is
therefore a rigorous finite building block, but it is not by itself the
Vinogradov--Korobov estimate when the derivative order grows with the
height.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogFixedDepth.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Eventual fixed-depth logarithmic Weyl bounds

At a fixed height-band index `r`, both auxiliary scale restrictions in the
finite controlled-Weyl theorem are eventually automatic.  This is the form
needed by the epsilon proof: one first chooses a finite depth cutoff and only
then sends the main height to infinity.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogControlledWeylRealStart.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Real-start adapter for logarithmic Weyl sums

Residue classes turn a logarithmic sum over natural numbers into a consecutive
sum whose starting point is a positive real number.  This file transports the
integer-scale controlled-Weyl parameters to that real starting point.  The
effective height

`a * (X / U)^(s+1)`

has exactly the same normalized derivatives at the integer comparison scale
`X` as `a * log (U+x)` has at `U`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogBandCoverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Coverage of the transition between the first two logarithmic bands

The one-step estimate applies while `8 H a ≤ U²`.  On its complement,
provided the lag budget grows more slowly than `X^(1/4)`, the height is
already large enough for the robust depth-two controlled-Weyl boundary.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/ResidueLogPhaseBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Real-start bounds after residue-class decomposition

This file packages the elementary geometry of a residue class in a closed
dyadic interval and applies the real-start second-derivative estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogBandSelector.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Selecting a fixed logarithmic height band

For a fixed maximal derivative depth, all but the separated second-derivative
region fall into one of finitely many ordinary-Weyl bands.  The only boundary
case is just below `a = X^2`: failure of the second-derivative separation
forces enough lower height there to make the `r = 2` raw step scale at most
`X^(3/4)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LogBandDecay.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-! # Uniform decay across finitely many logarithmic Weyl bands -/

end

/-! ### Upstream module `ErdosProblems/Erdos67/UniformResidueLogPhase.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A uniform finite-depth residue-prefix estimate

The finitely many logarithmic height bands are combined here.  Short
residue prefixes are bounded trivially; every longer prefix lies either in
the separated second-derivative region or in one of the controlled-Weyl
bands selected at fixed depth.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LSeriesLowCutoff.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The elementary low-frequency part of a high L-value

The fixed-depth Weyl argument starts only after a small cutoff.  Below that
cutoff no cancellation is needed: the absolute value of the Dirichlet-series
polynomial is bounded by the corresponding harmonic sum.  Keeping this
estimate exact is useful in the epsilon argument, where the cutoff is chosen
near `|t|^(1/R)` and hence its logarithm costs only `log |t| / R`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LSeriesHighSegment.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-! # Absolute control of a bounded-ratio high segment -/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LSeriesHeightTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
end

/-! ### Upstream module `ErdosProblems/Erdos67/LSeriesFiniteDecomposition.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-! # Finite interval bookkeeping for the high-height L-series split -/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LSeriesSublinearGeometry.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Eventual cutoff geometry for the sublinear L-series bound

This file isolates the rounding and growth facts used by the global
fixed-depth assembly.  The depth assumption is `2 ≤ R`: for `R = 1` the
assertion `Q² ceil(T^(1/R)) ≤ floor(T/16)` is false for general positive
`Q`, while every application chooses a large fixed depth.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/ResidueFixedDepthEpsilon.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-! # Uniform epsilon bound for a fixed finite set of logarithmic bands -/

end

/-! ### Upstream module `ErdosProblems/Erdos67/LSeriesSublinear.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Bounded-conductor sublinear bounds for high Dirichlet L-series

This is the global fixed-depth assembly.  A small initial segment is paid
for harmonically, the middle range is split into dyadic blocks and estimated
by the uniform residue-class cancellation theorem, the remaining
bounded-ratio high segment is absolute, and the infinite tail is controlled
by the height-tail estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealTwistSeparationQuantitative.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# An explicit all-height opposite-twist lower bound

This file retains the Riemann-zeta value in the finite Euler comparison.
Unlike the compact-annulus specialization, the theorem is uniform in the
height and has no asymptotic or desired-distance hypothesis.  It identifies
the exact quantitative zeta bound needed for a moving `c log log X`
separation threshold.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealPrefixMinimizerDichotomy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The real prefix minimizer dichotomy

This file selects an attained Archimedean minimizer and separates the four
branches used in the real Granville--Soundararajan argument: full Halasz
nonpretentiousness, a genuine near nonzero twist, a noncentral low-distance
obstruction, or the already-compiled zero-frequency slow-variation branch.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealPrefixMovingCutoff.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Moving the real-prefix nonpretentious cutoff

The real minimizer dichotomy supplies Archimedean nonpretentiousness at
`3X`, whereas an ordinary sharp-prefix estimate at `Z ∈ [X,3X]` naturally
uses cutoff `Z`.  The proved prime-tail estimate transfers the hypothesis
uniformly, at the cost of only one unit of the moving distance threshold.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceMovingBaseSubOneScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Two-scale moving-threshold maximum-modulus decay

The minimizer dichotomy is based at `X`, while its sharp prefixes range over
`Z ∈ [X,3X]`.  After the one-unit distance-tail loss, the fixed source
contour therefore uses `realPrefixMovingThreshold X - 1` at scale `Z`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TwoBlockAtypicalSourceScale.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Source-scale canonical A.10 blocks

The maximal diagonal block exponent used by the first canonical schedule
makes `log y / log Z` a fixed positive constant.  For the ordinary-prefix
A.10 argument we instead take one more square root.  Thus the upper cutoff
`y = 2^(K^2)` has logarithm of square-root size, while the two-block
exceptional density still has a fixed negative logarithmic power.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10TwoBlockAtypicalSmallPowerScale.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A small-power A.10 block schedule

For the final weak logarithmic exponent it is advantageous to take the
selected block exponent to be only `(log₂ Z)^(1/1000)`.  The atypical density
is still `O(log^(-1/1000))`, while the reciprocal A.10 window costs only
`log^(1/500)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceSmallPowerRowScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The affine source row at the small-power A.10 cutoff

The final source schedule uses `y = 2^(K^2)` with
`K = floor ((log₂ X)^(1/1000))`.  The already-proved structural estimate
`log(X)^4 ≤ y` is enough to bound the affine row at height `log(X)^2` by
a constant depending only on the fixed beta-sieve constant.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SmallPowerHPPScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The higher-prime-power source scalar at the small-power schedule

The fixed source contour leaves one higher-prime-power correction.  The
fourth-power structural cutoff used by the prime row is not quite enough for
this term by itself.  At the actual small-power block schedule the cutoff
eventually dominates the sixth power of `log X`; this makes the complete HPP
rectangle factor uniformly bounded.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10RestoredPerronScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The restored fixed-high Perron contour at the source scales

This file makes the choices
`eta = (log y)⁻¹` and `T = (log X)^2` in the restored A.10 contour.
After division by `X`, the factor `X` in the Perron kernel cancels exactly.
The resulting bound displays the source saving `(log y)⁻²`, while retaining
the already scalar prime Schur energies and the geometric higher-prime-power
mass.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceSmallPowerContourBaseSubOneScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Two-scale scalar for the fixed source contour

The minimizer dichotomy is based at `X`, while the contour is evaluated at
each `Z ∈ [X,3X]`.  This is the exact small-power contour scalar after the
one-unit distance loss at the base scale.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceContourSmallPowerBaseIntegratedLocalHeight.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Small-power source contour from a local `log^2` distance window
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10PrefixUnrestriction.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Removing the canonical two-block restriction from an A.10 prefix bound

The A.10 reconstruction controls the coefficient restricted to integers
having a prime factor in each selected block.  This file returns to the
ordinary sharp prefix by charging the omitted summands once to the genuine
MRT atypical set.  The loss is its density, with no block-count factor.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10RealOrdinaryPrefixFixedSource.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Ordinary prefixes from the fixed source A.10 contour

The contour input below is the fixed-`taoExponent` source contour used by
the affine-row/maximum-modulus argument.  Joint near mass, the half endpoint,
the coefficient-mass rectangle, the global secondary, and atypical
unrestriction are all discharged separately.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10RealOrdinaryPrefixFixedSourceLocalDistance.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Ordinary prefixes from the local-height fixed source contour
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceContourLocalizedFinal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Localized fixed-source contour integral

This replaces the global-continuity formulation by a direct comparison on
the source rectangle.  The analytic pointwise envelope and its scalar
integral are kept in separate compiled leaves, so elaboration stays within
the repository's default resource limits.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourcePerronIntegratedRawSchedule.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Raw scheduled norm bound for the fixed-source Perron contour

Unlike the convenient exponentially-expanded scheduled endpoint, this
wrapper retains `gsA10SourceMaximumModulusSqrtScalar / sqrt(log X)`.  That is
the exact form used by the final real-prefix cutoff-transfer scalar.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceContourSmallPowerBaseIntegrated.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Two-scale small-power bound for the integrated fixed-source contour
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealTwistDistanceZetaTwoSided.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The reverse finite Euler comparison near the zeta pole

The twist-separation files use the upper finite-Euler comparison, which turns
an upper bound for `ζ` into a lower bound for a twist distance.  Close to the
pole one also needs the reverse comparison: a lower bound for `ζ` gives an
upper bound for the distance from the zero twist.  This file proves that
reverse inequality with the same absolute finite-Euler errors.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealCentralWindowDistance.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Real pretentious distance on the central Perron window

This is the shrinking-frequency bridge needed by the fixed-high A.10
contour.  It combines the real opposite-twist inequality away from the zeta
pole with a reverse finite-Euler comparison inside the pole window.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingRpowRestoredPerron.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Restored fixed-high Perron contour with the moving power retained

This is the source-correct moving-power variant of the restored fixed-high
Perron theorem.  The norm of the Perron kernel is kept as
`2 * X^(c₀-alpha-2 beta)`; it is not replaced by a rectangle-uniform
multiple of `X` before the auxiliary average.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingRpowAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Averaging the exact moving Perron power

The left prime-window energy contributes `(X / y)^(2 beta)` after taking
its square root.  Keeping the exact Perron power cancels this beta growth
before integration; the alpha integral then contributes `X / log X`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10MovingRpowRestoredIntegrated.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Averaged restored Perron bound with the moving power retained

This module performs only the exact alpha--beta power cancellation.  It
does not apply the nonfinal fixed-height source schedule: the common prime
energy and the higher-prime-power correction remain visible.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealPrefixFarA10Central.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# The real large-zero branch on the moving A.10 contour

The real prefix dichotomy retains a large pretentious distance at the zero
twist.  The shrinking-pole argument in `MRRealCentralWindowDistance` turns
this into the pointwise distance lower bound on the complete fixed-high A.10
window.  This file inserts that conclusion into the restored moving-power
Perron theorem.  In particular, the remote minimizing twist is not needed
for the central contour estimate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10RealOrdinaryPrefixJointSource.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Real ordinary prefixes with the joint A.10 projection discharged

This module is generic in the two selected prime blocks.  The joint
near-diagonal/endpoint estimate and the coefficient-mass rectangle remove
the former projection premise.  In the eventual real specialization the
only remaining analytic quantity on the right is the normalized
moving-power contour scalar.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SourceScaleNoncontourScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Non-contour A.10 errors at the source-scale blocks

This file packages the joint projection, global Shiu secondary, and
source-window mass into one fixed negative logarithmic power.  The moving
Perron rectangle is deliberately kept separate.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10SmallPowerNoncontourScalar.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Non-contour scalars at the small-power A.10 schedule
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10RealOrdinaryPrefixSmallPowerFixedSource.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Real ordinary prefixes from the small-power fixed source contour

This closes the fixed-source contour, projection, Shiu secondary, and
canonical two-block unrestriction at every prefix in `[X,3X]`.  Complete
multiplicativity is retained explicitly because the current global-secondary
identity uses it.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRGSA10RealOrdinaryPrefixLargeZeroFixedSource.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Ordinary real prefixes in the retained large-zero-distance branch
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealPrefixCompleteStabilityAdapter.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Complete-multiplicative real prefix stability adapter

The current source A.10 global-secondary identity is proved for completely
multiplicative coefficients.  This adapter retains that honest hypothesis
while reusing the real minimizer dichotomy, whose split itself only needs
ordinary multiplicativity.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos67/MRRealPrefixCompleteStability.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Unconditional common-prefix stability for real complete multiplicative functions

This file combines the source A.10 estimate in the Archimedean-
nonpretentious branch with its retained-large-zero counterpart.  The signed
prefix adapter handles the remaining near-twist branch and produces one
common centre for every prefix in `[X,3X]`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos239.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 239.
https://www.erdosproblems.com/forum/thread/239

Informal authors:
- Eduard Wirsing

Statement authors:
- Formal Conjectures authors

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos239.md
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/239.lean
-/
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev, OpenAI Codex
-/

/-!
# Erdős Problem 239

Every real-valued multiplicative function taking only the values `-1` and `1`
has a Cesàro mean.  This is the Erdős--Wintner conjecture, proved by Wirsing
in 1967 and subsequently generalized by Halász.

The statement below intentionally agrees with the statement in the
`google-deepmind/formal-conjectures` repository.  In particular,
multiplicativity is required only for coprime arguments.
-/

open _root_.Filter
open scoped BigOperators _root_.Topology

namespace Erdos239

/-! ## Reduction to complete multiplicativity

The value of a multiplicative function at a prime power need not be the
corresponding power of its value at the prime.  We first replace `f` by the
completely multiplicative function with the same prime values.  The
difference will later be recovered by an absolutely summable convolution
supported on squarefull integers.
-/

/-! ## Finite prime avoidance and the divergent branch

For a finite set `P` of negative primes, inclusion--exclusion is most
conveniently organized recursively.  Removing multiples of a new prime `p`
replaces an avoidance sum at `X` by the old sum at `X` minus `c(p)` times
the old sum at `X / p`.  At endpoints divisible by the product of `P`, this
recursion has no floor errors.
-/

/-! ## An elementary Euler-product summability criterion -/

/-! ## The Wintner summable-convolution lemma

This is the soft half of Wirsing's dichotomy.  If an arithmetic function is
the Dirichlet convolution of `g` with the constant-one arithmetic function,
and `∑ |g(n)| / n` converges, then its Cesàro mean is `∑ g(n) / n`.
-/

open scoped ArithmeticFunction.zeta

/-- For fixed positive `d`, the density of multiples of `d` in an initial
interval tends to `1 / d`. -/
lemma tendsto_natDiv_div (d : ℕ) (_hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop
      (𝓝 ((d : ℝ)⁻¹)) := by
  have h := tendsto_nat_floor_mul_div_atTop
    (R := ℝ) (a := (d : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg d))
  have h' := h.comp tendsto_natCast_atTop_atTop
  refine h'.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply]
  rw [show (d : ℝ)⁻¹ * (N : ℝ) = (N : ℝ) / (d : ℝ) by
    simp [div_eq_mul_inv, mul_comm]]
  rw [Nat.floor_div_eq_div]

/-- Wintner's averaging lemma, in the exact `Finset.Ioc 0 N` convention used
by Mathlib's summatory-convolution identity. -/
theorem tendsto_mean_dirichlet_mul_zeta (g : ArithmeticFunction ℝ)
    (hg : Summable fun n : ℕ => |g n| / (n : ℝ)) :
    Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Ioc 0 N, (g * ζ) n) / (N : ℝ))
      atTop (𝓝 (∑' n : ℕ, g n / (n : ℝ))) := by
  let a : ℕ → ℕ → ℝ := fun N n =>
    if n ∈ Finset.Ioc 0 N then
      g n * (((N / n : ℕ) : ℝ) / (N : ℝ))
    else 0
  have ha_lim : ∀ n : ℕ,
      Tendsto (fun N : ℕ => a N n) atTop (𝓝 (g n / (n : ℝ))) := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [a]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hevent : ∀ᶠ N : ℕ in atTop, n ∈ Finset.Ioc 0 N :=
        eventually_atTop.2 ⟨n, fun N hN => Finset.mem_Ioc.mpr ⟨hnpos, hN⟩⟩
      change Tendsto (fun N : ℕ => a N n) atTop (𝓝 (g n * (n : ℝ)⁻¹))
      refine (tendsto_const_nhds.mul (tendsto_natDiv_div n hnpos)).congr' ?_
      filter_upwards [hevent] with N hN
      dsimp [a]
      rw [if_pos hN]
  have ha_bound : ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, ‖a N n‖ ≤ |g n| / (n : ℝ) := by
    filter_upwards [eventually_atTop.2 ⟨1, fun _ h => h⟩] with N hN
    intro n
    by_cases hmem : n ∈ Finset.Ioc 0 N
    · have hnpos : 0 < n := (Finset.mem_Ioc.mp hmem).1
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
      have hratio_nonneg :
          0 ≤ ((N / n : ℕ) : ℝ) / (N : ℝ) := by positivity
      have hratio : ((N / n : ℕ) : ℝ) / (N : ℝ) ≤ (n : ℝ)⁻¹ := by
        calc
          ((N / n : ℕ) : ℝ) / (N : ℝ)
              ≤ ((N : ℝ) / (n : ℝ)) / (N : ℝ) := by
                exact div_le_div_of_nonneg_right Nat.cast_div_le hNpos.le
          _ = (n : ℝ)⁻¹ := by
                field_simp
      simp only [a, if_pos hmem, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg hratio_nonneg]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
    · simp only [a, if_neg hmem, norm_zero]
      positivity
  have htannery := tendsto_tsum_of_dominated_convergence hg ha_lim ha_bound
  convert htannery using 1
  · ext N
    rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
    rw [Finset.sum_div]
    simp only [a]
    rw [tsum_eq_sum (s := Finset.Ioc 0 N)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [hn, mul_div_assoc]
    · intro n hn
      simp [hn]

end Erdos239

end

/-! ### Upstream module `ErdosProblems/Erdos1149/Sublinear.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The sublinear case of Erdős Problem 1149

For `0 < α < 1`, the function `floor (n ^ α)` is constant on the exact
blocks bounded by the ceilings of consecutive `1 / α` powers.  This file
uses those blocks, finite Möbius inversion, and partial summation to prove the
required density without any equidistribution theorem.
-/

section

open _root_.Filter
noncomputable section

/-- Left endpoint of the block on which `floor (n ^ α)` equals `m`. -/
def powerBlockStart (α : ℝ) (m : ℕ) : ℕ :=
  ⌈(m : ℝ) ^ α⁻¹⌉₊

lemma powerBlockStart_zero {α : ℝ} (hα : 0 < α) : powerBlockStart α 0 = 0 := by
  simp [powerBlockStart, Real.zero_rpow (inv_ne_zero (ne_of_gt hα))]

lemma floor_rpow_eq_iff_mem_powerBlock {α : ℝ}
    (hα : 0 < α) (n m : ℕ) :
    ⌊(n : ℝ) ^ α⌋₊ = m ↔
      powerBlockStart α m ≤ n ∧ n < powerBlockStart α (m + 1) := by
  have hαne : α ≠ 0 := ne_of_gt hα
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hfloor :
      ⌊(n : ℝ) ^ α⌋₊ = m ↔
        (m : ℝ) ≤ (n : ℝ) ^ α ∧
          (n : ℝ) ^ α < (m : ℝ) + 1 :=
    Nat.floor_eq_iff (Real.rpow_nonneg (Nat.cast_nonneg n) α)
  rw [hfloor]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · rw [powerBlockStart, Nat.ceil_le]
      calc
        (m : ℝ) ^ α⁻¹ ≤ ((n : ℝ) ^ α) ^ α⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hl hinv.le
        _ = n := by rw [Real.rpow_rpow_inv (Nat.cast_nonneg n) hαne]
    · rw [powerBlockStart, Nat.lt_ceil]
      calc
        (n : ℝ) = ((n : ℝ) ^ α) ^ α⁻¹ := by
          rw [Real.rpow_rpow_inv (Nat.cast_nonneg n) hαne]
        _ < (((m + 1 : ℕ) : ℝ) ^ α⁻¹) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) α)
            (by simpa using hu) hinv
  · rintro ⟨hl, hu⟩
    constructor
    · rw [powerBlockStart, Nat.ceil_le] at hl
      calc
        (m : ℝ) = ((m : ℝ) ^ α⁻¹) ^ α := by
          rw [Real.rpow_inv_rpow (Nat.cast_nonneg m) hαne]
        _ ≤ (n : ℝ) ^ α :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg m) α⁻¹)
            hl hα.le
    · rw [powerBlockStart, Nat.lt_ceil] at hu
      calc
        (n : ℝ) ^ α < ((((m + 1 : ℕ) : ℝ) ^ α⁻¹) ^ α) :=
          Real.rpow_lt_rpow (Nat.cast_nonneg n) hu hα
        _ = (m : ℝ) + 1 := by
          rw [Real.rpow_inv_rpow (Nat.cast_nonneg (m + 1)) hαne]
          norm_num

/-- Multiples of `d` in a prefix.  The extra term records the multiple zero
at the left endpoint and the possible incomplete final period. -/
lemma card_filter_dvd_range (b d : ℕ) (hd : 0 < d) :
    ((Finset.range b).filter (d ∣ ·)).card =
      b / d + if 0 < b % d then 1 else 0 := by
  have hset : (Finset.range b).filter (d ∣ ·) =
      (Finset.range b).filter (fun n ↦ n ≡ 0 [MOD d]) := by
    ext n
    simp [Nat.modEq_zero_iff_dvd]
  calc
    ((Finset.range b).filter (d ∣ ·)).card =
        ((Finset.range b).filter (fun n ↦ n ≡ 0 [MOD d])).card :=
      congrArg Finset.card hset
    _ = b / d + if 0 < b % d then 1 else 0 := by
      have h := Nat.count_modEq_card b hd 0
      rw [Nat.count_eq_card_filter_range] at h
      convert h using 1
      simp only [Nat.zero_mod]
      split_ifs with hh <;> simp [hh]

/-- The real prefix count of multiples differs from `b / d` by at most one. -/
lemma abs_card_filter_dvd_range_sub_div_le_one (b d : ℕ) (hd : 0 < d) :
    |(((Finset.range b).filter (d ∣ ·)).card : ℝ) - (b : ℝ) / d| ≤ 1 := by
  rw [card_filter_dvd_range b d hd]
  have hcastdiv : ((b / d : ℕ) : ℝ) ≤ (b : ℝ) / d := Nat.cast_div_le
  have hlt : (b : ℝ) / d < (b / d : ℕ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (b / d)))
  split_ifs with hrem
  · rw [Nat.cast_add, Nat.cast_one]
    rw [abs_le]
    constructor <;> linarith
  · norm_num
    rw [abs_le]
    constructor <;> linarith

/-- Multiples in a half-open integer interval have the expected length
divided by the modulus, with an absolute endpoint error at most two. -/
lemma abs_card_filter_dvd_Ico_sub_div_le_two (a b d : ℕ)
    (hab : a ≤ b) (hd : 0 < d) :
    |(((Finset.Ico a b).filter (d ∣ ·)).card : ℝ) -
        ((b - a : ℕ) : ℝ) / d| ≤ 2 := by
  have hunion : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdis : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro n hna hnIco
    simp only [Finset.mem_range] at hna
    exact (not_lt_of_ge (Finset.mem_Ico.mp hnIco).1) hna
  have hdisf :
      Disjoint ((Finset.range a).filter (d ∣ ·))
        ((Finset.Ico a b).filter (d ∣ ·)) :=
    hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcount :
      ((Finset.range a).filter (d ∣ ·)).card +
          ((Finset.Ico a b).filter (d ∣ ·)).card =
        ((Finset.range b).filter (d ∣ ·)).card := by
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisf]
  have hcountR :
      (((Finset.range a).filter (d ∣ ·)).card : ℝ) +
          (((Finset.Ico a b).filter (d ∣ ·)).card : ℝ) =
        (((Finset.range b).filter (d ∣ ·)).card : ℝ) := by
    exact_mod_cast hcount
  have ha := abs_card_filter_dvd_range_sub_div_le_one a d hd
  have hb := abs_card_filter_dvd_range_sub_div_le_one b d hd
  rw [abs_le] at ha hb ⊢
  have hdiv : ((b - a : ℕ) : ℝ) / d =
      (b : ℝ) / d - (a : ℝ) / d := by
    rw [Nat.cast_sub hab]
    ring
  constructor
  · rw [hdiv]
    linarith
  · rw [hdiv]
    linarith

lemma powerBlockStart_mono {α : ℝ} (hα : 0 < α) :
    Monotone (powerBlockStart α) := by
  intro a b hab
  apply Nat.ceil_le_ceil
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab)
    (inv_nonneg.mpr hα.le)

/-- Cardinality of the coprime integers in one complete power block. -/
def coprimePowerBlockCount (α : ℝ) (m : ℕ) : ℕ :=
  ((Finset.Ico (powerBlockStart α m) (powerBlockStart α (m + 1))).filter
    (fun n ↦ n.Coprime m)).card

/-- The normalized totient value, written in its Möbius form. -/
def mobiusCoprimeMean (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / d

lemma coprimePowerBlockCount_eq_mobius_sum {α : ℝ} {m : ℕ}
    (hm : 0 < m) :
    (coprimePowerBlockCount α m : ℝ) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (((Finset.Ico (powerBlockStart α m)
          (powerBlockStart α (m + 1))).filter (d ∣ ·)).card : ℝ) := by
  classical
  unfold coprimePowerBlockCount
  calc
    ((((Finset.Ico (powerBlockStart α m)
        (powerBlockStart α (m + 1))).filter
          (fun n ↦ n.Coprime m)).card : ℕ) : ℝ) =
        ∑ n ∈ Finset.Ico (powerBlockStart α m)
          (powerBlockStart α (m + 1)),
            (if n.Coprime m then 1 else 0 : ℝ) := by
      rw [Finset.sum_boole]
    _ = ∑ n ∈ Finset.Ico (powerBlockStart α m)
          (powerBlockStart α (m + 1)),
            ∑ d ∈ m.divisors.filter (fun d ↦ d ∣ n),
              (ArithmeticFunction.moebius d : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact finite_sieve_indicator_mobius hm.ne'
    _ = ∑ n ∈ Finset.Ico (powerBlockStart α m)
          (powerBlockStart α (m + 1)),
            ∑ d ∈ m.divisors,
              (ArithmeticFunction.moebius d : ℝ) *
                (if d ∣ n then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> simp_all
    _ = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (((Finset.Ico (powerBlockStart α m)
          (powerBlockStart α (m + 1))).filter (d ∣ ·)).card : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.mul_sum, Finset.sum_boole]

/-- One complete block differs from its Möbius main term by at most twice
the number of divisors of its label. -/
lemma abs_coprimePowerBlockCount_sub_main_le {α : ℝ}
    (hα : 0 < α) {m : ℕ} (hm : 0 < m) :
    |(coprimePowerBlockCount α m : ℝ) -
        ((powerBlockStart α (m + 1) - powerBlockStart α m : ℕ) : ℝ) *
          mobiusCoprimeMean m| ≤ 2 * m.divisors.card := by
  classical
  rw [coprimePowerBlockCount_eq_mobius_sum hm]
  unfold mobiusCoprimeMean
  rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ d ∈ m.divisors,
        ((ArithmeticFunction.moebius d : ℝ) *
          (((Finset.Ico (powerBlockStart α m)
            (powerBlockStart α (m + 1))).filter (d ∣ ·)).card : ℝ) -
        ((powerBlockStart α (m + 1) - powerBlockStart α m : ℕ) : ℝ) *
          ((ArithmeticFunction.moebius d : ℝ) / d))| ≤
        ∑ d ∈ m.divisors,
          |(ArithmeticFunction.moebius d : ℝ)| * 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos
        (Nat.dvd_of_mem_divisors hd) hm
      have herr := abs_card_filter_dvd_Ico_sub_div_le_two
        (powerBlockStart α m) (powerBlockStart α (m + 1)) d
        (powerBlockStart_mono hα (Nat.le_succ m)) hdpos
      rw [show
        (ArithmeticFunction.moebius d : ℝ) *
              (((Finset.Ico (powerBlockStart α m)
                (powerBlockStart α (m + 1))).filter (d ∣ ·)).card : ℝ) -
            ((powerBlockStart α (m + 1) - powerBlockStart α m : ℕ) : ℝ) *
              ((ArithmeticFunction.moebius d : ℝ) / d) =
          (ArithmeticFunction.moebius d : ℝ) *
            ((((Finset.Ico (powerBlockStart α m)
              (powerBlockStart α (m + 1))).filter (d ∣ ·)).card : ℝ) -
              ((powerBlockStart α (m + 1) - powerBlockStart α m : ℕ) : ℝ) / d) by
          ring, abs_mul]
      exact mul_le_mul_of_nonneg_left herr (abs_nonneg _)
    _ ≤ ∑ _d ∈ m.divisors, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ)]
    _ = 2 * m.divisors.card := by simp [mul_comm]

/-- The arithmetic function `μ(n)/n`, with the mandated value zero at
zero. -/
def mobiusOverId : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else (ArithmeticFunction.moebius n : ℝ) / n,
    by simp⟩

@[simp] lemma mobiusOverId_apply_of_pos {n : ℕ} (hn : 0 < n) :
    mobiusOverId n = (ArithmeticFunction.moebius n : ℝ) / n := by
  simp [mobiusOverId, hn.ne']

lemma mobiusOverId_mul_zeta_apply {n : ℕ} (hn : 0 < n) :
    (mobiusOverId * ArithmeticFunction.zeta) n = mobiusCoprimeMean n := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  unfold mobiusCoprimeMean
  apply Finset.sum_congr rfl
  intro d hd
  exact mobiusOverId_apply_of_pos
    (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn)

lemma mobiusOverId_summable :
    Summable (fun n : ℕ ↦ |mobiusOverId n| / (n : ℝ)) := by
  apply mobius_abs_div_sq_summable.congr
  intro n
  rcases n with _ | n
  · simp [mobiusOverId, ArithmeticFunction.moebius]
  · simp only [mobiusOverId_apply_of_pos (Nat.succ_pos n), abs_div,
      pow_two]
    have hnabs : |(((n + 1 : ℕ) : ℝ))| = (n + 1 : ℕ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [hnabs]
    ring

lemma mobiusOverId_tsum :
    ∑' n : ℕ, mobiusOverId n / (n : ℝ) = 6 / Real.pi ^ 2 := by
  have hs : HasSum (fun n : ℕ ↦ mobiusOverId n / (n : ℝ))
      (6 / Real.pi ^ 2) :=
    HasSum.congr_fun mobius_div_sq_hasSum (fun n ↦ by
      rcases n with _ | n
      · simp [mobiusOverId, ArithmeticFunction.moebius]
      · simp only [mobiusOverId_apply_of_pos (Nat.succ_pos n), pow_two]
        ring)
  exact hs.tsum_eq

/-- Cesàro mean of the normalized totient/Möbius factor. -/
theorem tendsto_mobiusCoprimeMean_average_Ioc :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Ioc 0 N, mobiusCoprimeMean n) / (N : ℝ))
      atTop (nhds (6 / Real.pi ^ 2)) := by
  have h := Erdos239.tendsto_mean_dirichlet_mul_zeta mobiusOverId
    mobiusOverId_summable
  rw [mobiusOverId_tsum] at h
  convert h using 1
  ext N
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact (mobiusOverId_mul_zeta_apply (Finset.mem_Ioc.mp hn).1).symm

/-- Cesàro mean in the zero-based `range` convention.  The zeroth term is
zero, and a one-step shift only changes the normalizing denominator by a
factor tending to one. -/
theorem tendsto_mobiusCoprimeMean_average_range :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, mobiusCoprimeMean n) / (N : ℝ))
      atTop (nhds (6 / Real.pi ^ 2)) := by
  let L : ℝ := 6 / Real.pi ^ 2
  have hratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / (N + 1 : ℕ)) atTop (nhds 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ))
  have hprod := tendsto_mobiusCoprimeMean_average_Ioc.mul hratio
  have hshift : Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.range (N + 1), mobiusCoprimeMean n) / (N + 1 : ℕ))
      atTop (nhds L) := by
    convert hprod using 1
    · ext N
      have hsets : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
        omega
      rw [hsets, Finset.sum_insert]
      · have hzero : mobiusCoprimeMean 0 = 0 := by
          simp [mobiusCoprimeMean]
        rw [hzero, zero_add]
        rcases N with _ | N
        · simp
        · field_simp
      · simp
    · simp [L]
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa [L] using hshift)

/-- Smooth real length of the `m`th inverse-power block. -/
def smoothPowerBlockWeight (α : ℝ) (m : ℕ) : ℝ :=
  (m + 1 : ℕ) ^ α⁻¹ - (m : ℝ) ^ α⁻¹

lemma smoothPowerBlockWeight_nonneg {α : ℝ} (hα : 0 < α) (m : ℕ) :
    0 ≤ smoothPowerBlockWeight α m := by
  unfold smoothPowerBlockWeight
  exact sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg m)
    (by norm_num) (inv_nonneg.mpr hα.le))

lemma smoothPowerBlockWeight_mono {α : ℝ} (hα : 0 < α) (hαone : α < 1) :
    Monotone (smoothPowerBlockWeight α) := by
  have hbeta : 1 ≤ α⁻¹ := one_le_inv_iff₀.mpr ⟨hα, hαone.le⟩
  apply monotone_nat_of_le_succ
  intro m
  have hslope := (convexOn_rpow hbeta).slope_mono_adjacent
    (x := (m : ℝ)) (y := (m + 1 : ℕ)) (z := (m + 2 : ℕ))
    (by simp) (by
      change (0 : ℝ) ≤ (m + 2 : ℕ)
      exact_mod_cast (Nat.zero_le (m + 2))) (by norm_num) (by norm_num)
  unfold smoothPowerBlockWeight
  norm_num at hslope ⊢
  have heq : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
  rw [heq]
  linarith

/-- Rounding both endpoints of a real block to natural ceilings costs at
most two in its length. -/
lemma abs_powerBlockLength_sub_smooth_le_two {α : ℝ}
    (hα : 0 < α) (m : ℕ) :
    |((powerBlockStart α (m + 1) - powerBlockStart α m : ℕ) : ℝ) -
        smoothPowerBlockWeight α m| ≤ 2 := by
  have hmono := powerBlockStart_mono hα (Nat.le_succ m)
  have hx0 : 0 ≤ (m : ℝ) ^ α⁻¹ := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hy0 : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ α⁻¹ :=
    Real.rpow_nonneg (Nat.cast_nonneg (m + 1)) _
  have hxlo : (m : ℝ) ^ α⁻¹ ≤ (powerBlockStart α m : ℕ) := by
    exact Nat.le_ceil _
  have hxhi : (powerBlockStart α m : ℕ) < (m : ℝ) ^ α⁻¹ + 1 := by
    exact Nat.ceil_lt_add_one hx0
  have hylo : ((m + 1 : ℕ) : ℝ) ^ α⁻¹ ≤
      (powerBlockStart α (m + 1) : ℕ) := by
    exact Nat.le_ceil _
  have hyhi : (powerBlockStart α (m + 1) : ℕ) <
      ((m + 1 : ℕ) : ℝ) ^ α⁻¹ + 1 := by
    exact Nat.ceil_lt_add_one hy0
  rw [Nat.cast_sub hmono, abs_le]
  unfold smoothPowerBlockWeight
  constructor <;> linarith

/-- Finite summation by parts in the zero-based convention. -/
lemma sum_range_mul_eq_boundary_add_differences_real
    (w f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, w n * f n) =
      w N * (∑ n ∈ Finset.range N, f n) +
        ∑ n ∈ Finset.range N,
          (w n - w (n + 1)) *
            (∑ j ∈ Finset.range (n + 1), f j) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have hsum : (∑ n ∈ Finset.range (N + 1), f n) =
          (∑ n ∈ Finset.range N, f n) + f N := by
        rw [Finset.sum_range_succ]
      rw [hsum]
      ring

lemma sum_smoothPowerBlockWeight (α : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, smoothPowerBlockWeight α m =
      (N : ℝ) ^ α⁻¹ - (0 : ℝ) ^ α⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      unfold smoothPowerBlockWeight
      norm_num

lemma sum_smoothPowerBlockWeight_differences {α : ℝ} (N : ℕ) :
    ∑ m ∈ Finset.range N,
        (smoothPowerBlockWeight α (m + 1) - smoothPowerBlockWeight α m) =
      smoothPowerBlockWeight α N - smoothPowerBlockWeight α 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

lemma smoothPowerBlockWeight_le_deriv {α : ℝ}
    (hα : 0 < α) (hαone : α < 1) (N : ℕ) :
    smoothPowerBlockWeight α N ≤
      α⁻¹ * ((N + 1 : ℕ) : ℝ) ^ (α⁻¹ - 1) := by
  have hbeta : 1 ≤ α⁻¹ := one_le_inv_iff₀.mpr ⟨hα, hαone.le⟩
  have hslope := (convexOn_rpow hbeta).slope_le_of_hasDerivAt
    (x := (N : ℝ)) (y := ((N + 1 : ℕ) : ℝ))
    (by simp) (by
      change (0 : ℝ) ≤ (N + 1 : ℕ)
      exact_mod_cast Nat.zero_le (N + 1)) (by norm_num)
    (Real.hasDerivAt_rpow_const (Or.inr hbeta))
  unfold smoothPowerBlockWeight
  simpa [slope, div_eq_mul_inv] using hslope

/-- Summation by parts with the last weight, rather than the first unused
weight, as boundary term. -/
lemma sum_range_succ_mul_eq_last_boundary_sub_differences
    (w f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), w n * f n) =
      w N * (∑ n ∈ Finset.range (N + 1), f n) -
        ∑ n ∈ Finset.range N,
          (w (n + 1) - w n) *
            (∑ j ∈ Finset.range (n + 1), f j) := by
  have hsign :
      (∑ n ∈ Finset.range N,
          (w n - w (n + 1)) * (∑ j ∈ Finset.range (n + 1), f j)) =
        -(∑ n ∈ Finset.range N,
          (w (n + 1) - w n) * (∑ j ∈ Finset.range (n + 1), f j)) := by
    calc
      _ = ∑ n ∈ Finset.range N,
          -((w (n + 1) - w n) * (∑ j ∈ Finset.range (n + 1), f j)) := by
            apply Finset.sum_congr rfl
            intro n hn
            ring
      _ = -(∑ n ∈ Finset.range N,
          (w (n + 1) - w n) * (∑ j ∈ Finset.range (n + 1), f j)) := by
            rw [Finset.sum_neg_distrib]
  rw [Finset.sum_range_succ, Finset.sum_range_succ,
    sum_range_mul_eq_boundary_add_differences_real, hsign]
  ring

lemma succ_mul_smoothPowerBlockWeight_div_rpow_le {α : ℝ}
    (hα : 0 < α) (hαone : α < 1) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) * smoothPowerBlockWeight α N /
        ((N + 1 : ℕ) : ℝ) ^ α⁻¹ ≤ α⁻¹ := by
  have hw := smoothPowerBlockWeight_le_deriv hα hαone N
  have hbase : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hpow : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ α⁻¹ :=
    Real.rpow_pos_of_pos hbase _
  calc
    ((N + 1 : ℕ) : ℝ) * smoothPowerBlockWeight α N /
        ((N + 1 : ℕ) : ℝ) ^ α⁻¹ ≤
      ((N + 1 : ℕ) : ℝ) *
          (α⁻¹ * ((N + 1 : ℕ) : ℝ) ^ (α⁻¹ - 1)) /
        ((N + 1 : ℕ) : ℝ) ^ α⁻¹ := by
          gcongr
    _ = α⁻¹ := by
      rw [Real.rpow_sub_one hbase.ne']
      field_simp

/-- Abel transfer: the ordinary Cesàro mean of the Möbius factor remains
unchanged after weighting by the smooth inverse-power block lengths. -/
theorem tendsto_smoothPowerBlockWeighted_mobiusCoprimeMean {α : ℝ}
    (hα : 0 < α) (hαone : α < 1) :
    Tendsto
      (fun N : ℕ ↦
        (∑ m ∈ Finset.range N,
          smoothPowerBlockWeight α m * mobiusCoprimeMean m) /
            ((N : ℝ) ^ α⁻¹))
      atTop (nhds (6 / Real.pi ^ 2)) := by
  let L : ℝ := 6 / Real.pi ^ 2
  let e : ℕ → ℝ := fun n ↦ mobiusCoprimeMean n - L
  let A : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, e n
  let w : ℕ → ℝ := smoothPowerBlockWeight α
  have hmean := tendsto_mobiusCoprimeMean_average_range
  have hcenter : Tendsto (fun N : ℕ ↦ A N / (N : ℝ)) atTop (nhds 0) := by
    have hsub : Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.range N, mobiusCoprimeMean n) / (N : ℝ) - L)
        atTop (nhds 0) := by
      simpa [L] using hmean.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ L) atTop (nhds L))
    apply hsub.congr'
    filter_upwards [eventually_atTop.2 ⟨1, fun N hN ↦ hN⟩] with N hN
    simp only [A, e]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    simp only [nsmul_eq_mul]
    field_simp
  have hwmono : Monotone w := smoothPowerBlockWeight_mono hα hαone
  have hw0 : ∀ n, 0 ≤ w n := smoothPowerBlockWeight_nonneg hα
  have hden : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ α⁻¹)
      atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hα)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hshift : Tendsto
      (fun N : ℕ ↦
        (∑ m ∈ Finset.range (N + 1), w m * mobiusCoprimeMean m) /
          (((N + 1 : ℕ) : ℝ) ^ α⁻¹))
      atTop (nhds L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbeta : 0 < α⁻¹ := inv_pos.mpr hα
    let δ : ℝ := ε / (4 * (α⁻¹ + 1))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    obtain ⟨K, hKraw⟩ := (Metric.tendsto_atTop.1 hcenter) δ hδ
    have hK : ∀ N ≥ K, |A N / (N : ℝ)| < δ := by
      intro N hN
      simpa only [Real.dist_eq, sub_zero, abs_div] using hKraw N hN
    let C : ℝ := ∑ n ∈ Finset.range K,
      (w (n + 1) - w n) * |A (n + 1)|
    have hC : 0 ≤ C := by
      apply Finset.sum_nonneg
      intro n hn
      exact mul_nonneg (sub_nonneg.mpr (hwmono (Nat.le_succ n))) (abs_nonneg _)
    have hCevent : ∀ᶠ N : ℕ in atTop,
        C / (((N + 1 : ℕ) : ℝ) ^ α⁻¹) < ε / 2 := by
      have ht : Tendsto
          (fun N : ℕ ↦ C / (((N + 1 : ℕ) : ℝ) ^ α⁻¹))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hden
      obtain ⟨K', hK'⟩ := (Metric.tendsto_atTop.1 ht) (ε / 2) (half_pos hε)
      refine eventually_atTop.2 ⟨K', fun N hN ↦ ?_⟩
      have hpowpos : (0 : ℝ) < (((N + 1 : ℕ) : ℝ) ^ α⁻¹) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hval := hK' N hN
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hC,
        abs_of_pos hpowpos] at hval
      exact hval
    obtain ⟨K', hK'⟩ := eventually_atTop.1 hCevent
    refine ⟨max K K', fun N hN ↦ ?_⟩
    have hNK : K ≤ N := (le_max_left K K').trans hN
    have hCN := hK' N ((le_max_right K K').trans hN)
    have hNK' : K ≤ N + 1 := hNK.trans (Nat.le_succ N)
    have hAN : |A (N + 1)| < δ * (N + 1 : ℕ) := by
      have hraw := hK (N + 1) hNK'
      have hpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      rw [abs_div, abs_of_pos hpos] at hraw
      exact (div_lt_iff₀ hpos).mp hraw
    have hsum :
        ∑ n ∈ Finset.range N,
            (w (n + 1) - w n) * |A (n + 1)| ≤
          C + δ * (N + 1 : ℕ) * w N := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
        (fun n ↦ n < K)]
      apply add_le_add
      · dsimp [C]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
          exact hn.2
        · intro n hnN hnnot
          exact mul_nonneg (sub_nonneg.mpr (hwmono (Nat.le_succ n))) (abs_nonneg _)
      · calc
          ∑ n ∈ (Finset.range N).filter (fun n ↦ ¬n < K),
              (w (n + 1) - w n) * |A (n + 1)| ≤
            ∑ n ∈ (Finset.range N).filter (fun n ↦ ¬n < K),
              (w (n + 1) - w n) * (δ * (N + 1 : ℕ)) := by
                apply Finset.sum_le_sum
                intro n hn
                have hnK : K ≤ n + 1 := by
                  simp only [Finset.mem_filter, Finset.mem_range] at hn
                  omega
                have hraw := hK (n + 1) hnK
                have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
                rw [abs_div, abs_of_pos hnpos] at hraw
                have hAn : |A (n + 1)| ≤ δ * (N + 1 : ℕ) := by
                  have hlt : |A (n + 1)| < δ * (n + 1 : ℕ) :=
                    (div_lt_iff₀ hnpos).mp hraw
                  have hnle : (n + 1 : ℕ) ≤ N := by
                    simpa using (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
                  have : δ * (n + 1 : ℕ) ≤ δ * (N + 1 : ℕ) := by
                    gcongr
                    exact_mod_cast (Nat.le_succ n).trans hnle
                  exact hlt.le.trans this
                exact mul_le_mul_of_nonneg_left hAn
                  (sub_nonneg.mpr (hwmono (Nat.le_succ n)))
          _ ≤ δ * (N + 1 : ℕ) *
              (∑ n ∈ Finset.range N, (w (n + 1) - w n)) := by
                calc
                  _ = δ * (N + 1 : ℕ) *
                      (∑ n ∈ (Finset.range N).filter (fun n ↦ ¬n < K),
                        (w (n + 1) - w n)) := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro n hn
                          ring
                  _ ≤ δ * (N + 1 : ℕ) *
                      (∑ n ∈ Finset.range N, (w (n + 1) - w n)) := by
                        apply mul_le_mul_of_nonneg_left
                        · apply Finset.sum_le_sum_of_subset_of_nonneg
                          · exact Finset.filter_subset _ _
                          · intro n hn hnnot
                            exact sub_nonneg.mpr (hwmono (Nat.le_succ n))
                        · positivity
          _ ≤ δ * (N + 1 : ℕ) * w N := by
                rw [sum_smoothPowerBlockWeight_differences]
                dsimp [w]
                have hwzero := smoothPowerBlockWeight_nonneg hα 0
                gcongr
                linarith
    have habel := sum_range_succ_mul_eq_last_boundary_sub_differences w e N
    have hcenterBound :
        |(∑ n ∈ Finset.range (N + 1), w n * e n)| ≤
          2 * δ * (N + 1 : ℕ) * w N + C := by
      rw [habel]
      calc
        |w N * A (N + 1) -
            ∑ n ∈ Finset.range N,
              (w (n + 1) - w n) * A (n + 1)| ≤
          w N * |A (N + 1)| +
            ∑ n ∈ Finset.range N,
              (w (n + 1) - w n) * |A (n + 1)| := by
                calc
                  _ ≤ |w N * A (N + 1)| +
                      |∑ n ∈ Finset.range N,
                        (w (n + 1) - w n) * A (n + 1)| := abs_sub _ _
                  _ ≤ w N * |A (N + 1)| +
                      ∑ n ∈ Finset.range N,
                        (w (n + 1) - w n) * |A (n + 1)| := by
                          rw [abs_mul, abs_of_nonneg (hw0 N)]
                          gcongr
                          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                          apply Finset.sum_le_sum
                          intro n hn
                          rw [abs_mul, abs_of_nonneg
                            (sub_nonneg.mpr (hwmono (Nat.le_succ n)))]
        _ ≤ w N * (δ * (N + 1 : ℕ)) +
            (C + δ * (N + 1 : ℕ) * w N) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left hAN.le (hw0 N)) hsum
        _ = 2 * δ * (N + 1 : ℕ) * w N + C := by ring
    have hdenpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ α⁻¹ :=
      Real.rpow_pos_of_pos (by positivity) _
    have hratioBound :
        |(∑ n ∈ Finset.range (N + 1), w n * e n)| /
            (((N + 1 : ℕ) : ℝ) ^ α⁻¹) < ε := by
      calc
        _ ≤ (2 * δ * (N + 1 : ℕ) * w N + C) /
            (((N + 1 : ℕ) : ℝ) ^ α⁻¹) :=
          div_le_div_of_nonneg_right hcenterBound hdenpos.le
        _ = 2 * δ *
              (((N + 1 : ℕ) : ℝ) * w N /
                (((N + 1 : ℕ) : ℝ) ^ α⁻¹)) +
            C / (((N + 1 : ℕ) : ℝ) ^ α⁻¹) := by ring
        _ ≤ 2 * δ * α⁻¹ +
            C / (((N + 1 : ℕ) : ℝ) ^ α⁻¹) := by
              gcongr
              exact succ_mul_smoothPowerBlockWeight_div_rpow_le hα hαone N
        _ < ε := by
              dsimp [δ] at *
              have hbetapos : 0 < α⁻¹ := inv_pos.mpr hα
              have hfrac : 2 * (ε / (4 * (α⁻¹ + 1))) * α⁻¹ ≤ ε / 2 := by
                have heq :
                    2 * (ε / (4 * (α⁻¹ + 1))) * α⁻¹ =
                      (ε / 2) * (α⁻¹ / (α⁻¹ + 1)) := by
                  field_simp
                  ring
                rw [heq]
                apply mul_le_of_le_one_right (by positivity)
                exact (div_le_one (by positivity)).mpr (by linarith)
              linarith
    rw [Real.dist_eq]
    have hsumw : ∑ m ∈ Finset.range (N + 1), w m =
        (((N + 1 : ℕ) : ℝ) ^ α⁻¹) := by
      dsimp [w]
      rw [sum_smoothPowerBlockWeight]
      simp [Real.zero_rpow (inv_ne_zero (ne_of_gt hα))]
    have hrewrite :
        (∑ m ∈ Finset.range (N + 1), w m * mobiusCoprimeMean m) /
              (((N + 1 : ℕ) : ℝ) ^ α⁻¹) - L =
          (∑ m ∈ Finset.range (N + 1), w m * e m) /
              (((N + 1 : ℕ) : ℝ) ^ α⁻¹) := by
      simp only [e, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsumw]
      field_simp
    rw [hrewrite, abs_div, abs_of_pos hdenpos]
    exact hratioBound
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa [w, L] using hshift)

lemma abs_mobiusCoprimeMean_le_divisors (m : ℕ) :
    |mobiusCoprimeMean m| ≤ m.divisors.card := by
  classical
  rcases m with _ | m
  · simp [mobiusCoprimeMean]
  · unfold mobiusCoprimeMean
    calc
      |∑ d ∈ (m + 1).divisors,
          (ArithmeticFunction.moebius d : ℝ) / d| ≤
        ∑ d ∈ (m + 1).divisors,
          |(ArithmeticFunction.moebius d : ℝ) / d| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (m + 1).divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos
          (Nat.dvd_of_mem_divisors hd) (Nat.succ_pos m)
        have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
        have hdabs : |(d : ℝ)| = (d : ℝ) := abs_of_pos hdposR
        rw [abs_div, hdabs]
        apply (div_le_one hdposR).mpr
        calc
          |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          _ ≤ d := by exact_mod_cast hdpos
      _ = ((m + 1).divisors.card : ℕ) := by simp

/-- The exact coprime count on one inverse-power block differs from its
smooth Möbius model by at most four times the divisor count. -/
lemma abs_coprimePowerBlockCount_sub_smooth_main_le {α : ℝ}
    (hα : 0 < α) (m : ℕ) :
    |(coprimePowerBlockCount α m : ℝ) -
        smoothPowerBlockWeight α m * mobiusCoprimeMean m| ≤
      4 * m.divisors.card := by
  rcases m with _ | m
  · simp [coprimePowerBlockCount, powerBlockStart,
      smoothPowerBlockWeight, mobiusCoprimeMean,
      Real.zero_rpow (inv_ne_zero (ne_of_gt hα))]
  · let B : ℝ :=
      ((powerBlockStart α (m + 1 + 1) - powerBlockStart α (m + 1) : ℕ) : ℝ)
    let q : ℝ := mobiusCoprimeMean (m + 1)
    have hblock := abs_coprimePowerBlockCount_sub_main_le
      hα (m := m + 1) (Nat.succ_pos m)
    have hround := abs_powerBlockLength_sub_smooth_le_two hα (m + 1)
    have hq := abs_mobiusCoprimeMean_le_divisors (m + 1)
    calc
      |(coprimePowerBlockCount α (m + 1) : ℝ) -
          smoothPowerBlockWeight α (m + 1) * mobiusCoprimeMean (m + 1)| ≤
        |(coprimePowerBlockCount α (m + 1) : ℝ) - B * q| +
          |(B - smoothPowerBlockWeight α (m + 1)) * q| := by
            calc
              _ ≤ |(coprimePowerBlockCount α (m + 1) : ℝ) - B * q| +
                  |B * q - smoothPowerBlockWeight α (m + 1) * q| :=
                    abs_sub_le _ _ _
              _ = _ := by rw [← sub_mul]
      _ ≤ 2 * (m + 1).divisors.card +
          2 * (m + 1).divisors.card := by
            apply add_le_add hblock
            rw [abs_mul]
            exact mul_le_mul hround hq (abs_nonneg _)
              (by positivity)
      _ = 4 * (m + 1).divisors.card := by ring

/-- A fixed positive power smaller than `β - 1` bounds the total divisor
error by `o(N^β)`. -/
theorem tendsto_sum_divisors_div_rpow_zero {β : ℝ} (hβ : 1 < β) :
    Tendsto
      (fun N : ℕ ↦
        (∑ m ∈ Finset.range N, (m.divisors.card : ℝ)) / (N : ℝ) ^ β)
      atTop (nhds 0) := by
  let γ : ℝ := (β - 1) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hdiv : ∀ᶠ m : ℕ in atTop,
      (m.divisors.card : ℝ) ≤ (m : ℝ) ^ γ := by
    simpa [ArithmeticFunction.sigma_zero_apply] using weak_divisor_bound γ hγ
  obtain ⟨K, hK⟩ := eventually_atTop.1 hdiv
  let C : ℝ := ∑ m ∈ Finset.range K, (m.divisors.card : ℝ)
  have hbound : ∀ N ≥ K,
      (∑ m ∈ Finset.range N, (m.divisors.card : ℝ)) ≤
        C + (N : ℝ) * (N : ℝ) ^ γ := by
    intro N hNK
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun m ↦ m < K)]
    apply add_le_add
    · dsimp [C]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        exact hm.2
      · intro m hmN hmnot
        positivity
    · calc
        ∑ m ∈ (Finset.range N).filter (fun m ↦ ¬m < K),
            (m.divisors.card : ℝ) ≤
          ∑ _m ∈ (Finset.range N).filter (fun m ↦ ¬m < K),
            (N : ℝ) ^ γ := by
              apply Finset.sum_le_sum
              intro m hm
              have hmK : K ≤ m := by
                simpa only [Finset.mem_filter, Finset.mem_range,
                  not_lt] using (Finset.mem_filter.mp hm).2
              exact (hK m hmK).trans (Real.rpow_le_rpow
                (Nat.cast_nonneg m)
                (by exact_mod_cast (Nat.le_of_lt
                  (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))) hγ.le)
        _ ≤ (N : ℝ) * (N : ℝ) ^ γ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              gcongr
              have hc : ((Finset.range N).filter (fun m ↦ ¬m < K)).card ≤ N := by
                simpa using (Finset.card_filter_le (Finset.range N)
                  (fun m ↦ ¬m < K))
              exact_mod_cast hc
  have hexp : 1 + γ - β < 0 := by dsimp [γ]; linarith
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 + γ - β))
      atTop (nhds 0) := by
    have heta : 0 < β - 1 - γ := by linarith
    convert (tendsto_rpow_neg_atTop heta).comp tendsto_natCast_atTop_atTop using 1
    ext N
    congr 1
    linarith
  have hC : Tendsto (fun N : ℕ ↦ C / (N : ℝ) ^ β) atTop (nhds 0) := by
    exact tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by linarith : 0 < β)).comp
        tendsto_natCast_atTop_atTop)
  have hupper : Tendsto
      (fun N : ℕ ↦ C / (N : ℝ) ^ β + (N : ℝ) ^ (1 + γ - β))
      atTop (nhds 0) := by simpa using hC.add hpow
  refine squeeze_zero' (g := fun N : ℕ ↦
    C / (N : ℝ) ^ β + (N : ℝ) ^ (1 + γ - β)) ?_ ?_ hupper
  · exact Filter.Eventually.of_forall fun N ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · filter_upwards [eventually_atTop.2 ⟨max K 1, fun N hN ↦ hN⟩] with N hN
    have hNK : K ≤ N := (le_max_left K 1).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast
      ((le_max_right K 1).trans hN)
    calc
      (∑ m ∈ Finset.range N, (m.divisors.card : ℝ)) / (N : ℝ) ^ β ≤
          (C + (N : ℝ) * (N : ℝ) ^ γ) / (N : ℝ) ^ β :=
        div_le_div_of_nonneg_right (hbound N hNK)
          (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = C / (N : ℝ) ^ β + (N : ℝ) ^ (1 + γ - β) := by
        rw [add_div]
        rw [show (N : ℝ) * (N : ℝ) ^ γ = (N : ℝ) ^ (1 + γ) by
          rw [Real.rpow_add hNpos, Real.rpow_one]]
        rw [← Real.rpow_sub hNpos]

/-- The total rounding-and-sieving error in complete blocks is negligible
on the natural inverse-power scale. -/
theorem tendsto_coprimeBlock_error_div_rpow_zero {α : ℝ}
    (hα : 0 < α) (hαone : α < 1) :
    Tendsto
      (fun N : ℕ ↦
        ((∑ m ∈ Finset.range N, (coprimePowerBlockCount α m : ℝ)) -
          ∑ m ∈ Finset.range N,
            smoothPowerBlockWeight α m * mobiusCoprimeMean m) /
          (N : ℝ) ^ α⁻¹)
      atTop (nhds 0) := by
  have hβ : 1 < α⁻¹ := (one_lt_inv₀ hα).mpr hαone
  have hdiv := (tendsto_sum_divisors_div_rpow_zero hβ).const_mul 4
  have habs : Tendsto
      (fun N : ℕ ↦
        |((∑ m ∈ Finset.range N, (coprimePowerBlockCount α m : ℝ)) -
          ∑ m ∈ Finset.range N,
            smoothPowerBlockWeight α m * mobiusCoprimeMean m) /
          (N : ℝ) ^ α⁻¹|)
      atTop (nhds 0) := by
    apply squeeze_zero' (g := fun N : ℕ ↦
      4 * ((∑ m ∈ Finset.range N, (m.divisors.card : ℝ)) /
        (N : ℝ) ^ α⁻¹))
    · exact Filter.Eventually.of_forall fun N ↦ abs_nonneg _
    · exact Filter.Eventually.of_forall fun N ↦ by
        rw [abs_div]
        rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
        calc
          |(∑ m ∈ Finset.range N, (coprimePowerBlockCount α m : ℝ)) -
              ∑ m ∈ Finset.range N,
                smoothPowerBlockWeight α m * mobiusCoprimeMean m| /
                (N : ℝ) ^ α⁻¹ ≤
            (4 * ∑ m ∈ Finset.range N, (m.divisors.card : ℝ)) /
                (N : ℝ) ^ α⁻¹ := by
              apply div_le_div_of_nonneg_right
              · rw [← Finset.sum_sub_distrib]
                calc
                  |∑ m ∈ Finset.range N,
                      ((coprimePowerBlockCount α m : ℝ) -
                        smoothPowerBlockWeight α m * mobiusCoprimeMean m)| ≤
                    ∑ m ∈ Finset.range N,
                      |(coprimePowerBlockCount α m : ℝ) -
                        smoothPowerBlockWeight α m * mobiusCoprimeMean m| :=
                          Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ m ∈ Finset.range N, 4 * (m.divisors.card : ℝ) := by
                    apply Finset.sum_le_sum
                    intro m hm
                    exact abs_coprimePowerBlockCount_sub_smooth_main_le hα m
                  _ = 4 * ∑ m ∈ Finset.range N, (m.divisors.card : ℝ) := by
                    rw [Finset.mul_sum]
              · exact Real.rpow_nonneg (Nat.cast_nonneg N) _
          _ = 4 * ((∑ m ∈ Finset.range N, (m.divisors.card : ℝ)) /
              (N : ℝ) ^ α⁻¹) := by ring
    · simpa only [Function.comp_apply, mul_zero] using hdiv
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  change Tendsto
    (fun N : ℕ ↦
      |((∑ m ∈ Finset.range N, (coprimePowerBlockCount α m : ℝ)) -
        ∑ m ∈ Finset.range N,
          smoothPowerBlockWeight α m * mobiusCoprimeMean m) /
        (N : ℝ) ^ α⁻¹|) atTop (nhds 0)
  exact habs

/-- Complete inverse-power blocks have the claimed normalized density. -/
theorem tendsto_coprimePowerBlockCount_div_rpow {α : ℝ}
    (hα : 0 < α) (hαone : α < 1) :
    Tendsto
      (fun N : ℕ ↦
        (∑ m ∈ Finset.range N, (coprimePowerBlockCount α m : ℝ)) /
          (N : ℝ) ^ α⁻¹)
      atTop (nhds (6 / Real.pi ^ 2)) := by
  have hmain := tendsto_smoothPowerBlockWeighted_mobiusCoprimeMean hα hαone
  have herr := tendsto_coprimeBlock_error_div_rpow_zero hα hαone
  have hadd := herr.add hmain
  convert hadd using 1
  · ext N
    rw [sub_div]
    ring_nf
  · ring_nf

lemma exactOneEvent_powerFloorGCD_iff_coprime_on_block {α : ℝ}
    (hα : 0 < α) {m n : ℕ}
    (hn : n ∈ Finset.Ico (powerBlockStart α m)
      (powerBlockStart α (m + 1))) :
    exactOneEvent (powerFloorGCD α) n ↔ n.Coprime m := by
  have hfloor : ⌊(n : ℝ) ^ α⌋₊ = m :=
    (floor_rpow_eq_iff_mem_powerBlock hα n m).mpr (Finset.mem_Ico.mp hn)
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨hnpos, hone⟩
    simpa [powerFloorGCD, hfloor] using hone
  · intro hcop
    have hnpos : 0 < n := by
      by_contra hnnot
      have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnnot
      have hmzero : m = 0 := by
        exact (by simpa [hnzero, Real.zero_rpow (ne_of_gt hα)] using hfloor.symm)
      subst n
      subst m
      simp at hcop
    refine ⟨hnpos, ?_⟩
    simpa [powerFloorGCD, hfloor] using hcop

lemma prefixCount_powerFloorGCD_block_succ {α : ℝ}
    (hα : 0 < α) (m : ℕ) :
    prefixCount (exactOneEvent (powerFloorGCD α)) (powerBlockStart α (m + 1)) =
      prefixCount (exactOneEvent (powerFloorGCD α)) (powerBlockStart α m) +
        coprimePowerBlockCount α m := by
  classical
  let P : ℕ → Prop := exactOneEvent (powerFloorGCD α)
  let : DecidablePred P := Classical.decPred P
  have hmono := powerBlockStart_mono hα (Nat.le_succ m)
  have hmono' : powerBlockStart α m ≤ powerBlockStart α (m + 1) := by
    simpa only [Nat.succ_eq_add_one] using hmono
  have hunion : Finset.range (powerBlockStart α (m + 1)) =
      Finset.range (powerBlockStart α m) ∪
        Finset.Ico (powerBlockStart α m) (powerBlockStart α (m + 1)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdis : Disjoint
      (Finset.range (powerBlockStart α m))
      (Finset.Ico (powerBlockStart α m) (powerBlockStart α (m + 1))) := by
    rw [Finset.disjoint_left]
    intro n hnrange hnIco
    exact (not_lt_of_ge (Finset.mem_Ico.mp hnIco).1)
      (Finset.mem_range.mp hnrange)
  have hdisf : Disjoint
      ((Finset.range (powerBlockStart α m)).filter P)
      ((Finset.Ico (powerBlockStart α m)
        (powerBlockStart α (m + 1))).filter P) :=
    hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hblock :
      ((Finset.Ico (powerBlockStart α m)
        (powerBlockStart α (m + 1))).filter P).card =
        coprimePowerBlockCount α m := by
    unfold coprimePowerBlockCount
    congr 1
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hP⟩
      exact ⟨hn, (exactOneEvent_powerFloorGCD_iff_coprime_on_block hα hn).mp hP⟩
    · rintro ⟨hn, hcop⟩
      exact ⟨hn, (exactOneEvent_powerFloorGCD_iff_coprime_on_block hα hn).mpr hcop⟩
  unfold prefixCount
  dsimp [P] at hdisf hblock
  rw [hunion, Finset.filter_union]
  calc
    _ = ((Finset.range (powerBlockStart α m)).filter
          (exactOneEvent (powerFloorGCD α))).card +
        ((Finset.Ico (powerBlockStart α m)
          (powerBlockStart α (m + 1))).filter
            (exactOneEvent (powerFloorGCD α))).card :=
      Finset.card_union_of_disjoint hdisf
    _ = _ := by rw [hblock]

/-- The sum of the complete block counts is exactly the prefix count at the
right endpoint. -/
lemma sum_coprimePowerBlockCount_eq_prefixCount {α : ℝ}
    (hα : 0 < α) (N : ℕ) :
    ∑ m ∈ Finset.range N, coprimePowerBlockCount α m =
      prefixCount (exactOneEvent (powerFloorGCD α)) (powerBlockStart α N) := by
  induction N with
  | zero => simp [powerBlockStart_zero hα, prefixCount]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih,
        prefixCount_powerFloorGCD_block_succ hα]

lemma tendsto_powerBlockStart_div_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun N : ℕ ↦ (powerBlockStart α N : ℝ) / (N : ℝ) ^ α⁻¹)
      atTop (nhds 1) := by
  exact tendsto_nat_ceil_div_atTop.comp
    ((tendsto_rpow_atTop (inv_pos.mpr hα)).comp tendsto_natCast_atTop_atTop)

/-- Density along the complete inverse-power block endpoints. -/
theorem tendsto_prefixRatio_powerBlockStart {α : ℝ}
    (hα : 0 < α) (hαone : α < 1) :
    Tendsto
      (fun N : ℕ ↦ prefixRatio (exactOneEvent (powerFloorGCD α))
        (powerBlockStart α N))
      atTop (nhds (6 / Real.pi ^ 2)) := by
  have hblocks := tendsto_coprimePowerBlockCount_div_rpow hα hαone
  have hceil := tendsto_powerBlockStart_div_rpow hα
  have hquot := hblocks.div hceil (by norm_num : (1 : ℝ) ≠ 0)
  have hquot' : Tendsto
      ((fun N : ℕ ↦
        (∑ m ∈ Finset.range N, (coprimePowerBlockCount α m : ℝ)) /
          (N : ℝ) ^ α⁻¹) /
        (fun N : ℕ ↦ (powerBlockStart α N : ℝ) / (N : ℝ) ^ α⁻¹))
      atTop (nhds (6 / Real.pi ^ 2)) := by simpa using hquot
  apply hquot'.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hpowpos : (0 : ℝ) < (N : ℝ) ^ α⁻¹ :=
    Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hsumcast :
      (∑ m ∈ Finset.range N, (coprimePowerBlockCount α m : ℝ)) =
        (prefixCount (exactOneEvent (powerFloorGCD α))
          (powerBlockStart α N) : ℝ) := by
    exact_mod_cast sum_coprimePowerBlockCount_eq_prefixCount hα N
  rw [prefixRatio]
  change
    ((∑ m ∈ Finset.range N, (coprimePowerBlockCount α m : ℝ)) /
      (N : ℝ) ^ α⁻¹) /
      ((powerBlockStart α N : ℝ) / (N : ℝ) ^ α⁻¹) =
    (prefixCount (exactOneEvent (powerFloorGCD α))
      (powerBlockStart α N) : ℝ) / (powerBlockStart α N : ℝ)
  rw [hsumcast]
  field_simp

lemma tendsto_powerBlockStart_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (powerBlockStart α) atTop atTop := by
  exact tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (inv_pos.mpr hα)).comp
      tendsto_natCast_atTop_atTop)

/-- An abstract squeeze between adjacent endpoints of an asymptotically
dense increasing scale. -/
theorem tendsto_of_tendsto_on_adjacent_endpoints
    {a j : ℕ → ℕ} {c : ℕ → ℝ} {L : ℝ}
    (haTop : Tendsto a atTop atTop)
    (hjTop : Tendsto j atTop atTop)
    (hbracket : ∀ N, a (j N) ≤ N ∧ N < a (j N + 1))
    (hc : Monotone c)
    (hendpoint : Tendsto (fun m ↦ c (a m) / (a m : ℝ)) atTop (nhds L))
    (hlowerRatio : Tendsto (fun N ↦ (a (j N) : ℝ) / (N : ℝ)) atTop (nhds 1))
    (hupperRatio : Tendsto (fun N ↦ (a (j N + 1) : ℝ) / (N : ℝ)) atTop (nhds 1)) :
    Tendsto (fun N ↦ c N / (N : ℝ)) atTop (nhds L) := by
  have hjSuccTop : Tendsto (fun N ↦ j N + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hjTop
  have haLowerTop : Tendsto (fun N ↦ a (j N)) atTop atTop :=
    haTop.comp hjTop
  have haUpperTop : Tendsto (fun N ↦ a (j N + 1)) atTop atTop :=
    haTop.comp hjSuccTop
  have hlower :
      Tendsto (fun N ↦ c (a (j N)) / (N : ℝ)) atTop (nhds L) := by
    have h := (hendpoint.comp hjTop).mul hlowerRatio
    have h' : Tendsto
        (fun N ↦ (c (a (j N)) / (a (j N) : ℝ)) *
          ((a (j N) : ℝ) / (N : ℝ))) atTop (nhds L) := by
      simpa only [Function.comp_apply, mul_one] using h
    exact h'.congr' (by
      filter_upwards [haLowerTop.eventually_gt_atTop 0] with N hN
      have hne : (a (j N) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp)
  have hupper :
      Tendsto (fun N ↦ c (a (j N + 1)) / (N : ℝ)) atTop (nhds L) := by
    have h := (hendpoint.comp hjSuccTop).mul hupperRatio
    have h' : Tendsto
        (fun N ↦ (c (a (j N + 1)) / (a (j N + 1) : ℝ)) *
          ((a (j N + 1) : ℝ) / (N : ℝ))) atTop (nhds L) := by
      simpa only [Function.comp_apply, mul_one] using h
    exact h'.congr' (by
      filter_upwards [haUpperTop.eventually_gt_atTop 0] with N hN
      have hne : (a (j N + 1) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_le_div_of_nonneg_right (hc (hbracket N).1)
      (by positivity : (0 : ℝ) ≤ N)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_le_div_of_nonneg_right (hc (hbracket N).2.le)
      (by positivity : (0 : ℝ) ≤ N)

lemma tendsto_floor_rpow_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ ⌊(N : ℝ) ^ α⌋₊) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)

lemma tendsto_floor_rpow_inv_div_nat {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun N : ℕ ↦
        ((⌊(N : ℝ) ^ α⌋₊ : ℝ) ^ α⁻¹) / (N : ℝ))
      atTop (nhds 1) := by
  let x : ℕ → ℝ := fun N ↦ (N : ℝ) ^ α
  have hxTop : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hfloorRatio :
      Tendsto (fun N ↦ (⌊x N⌋₊ : ℝ) / x N) atTop (nhds 1) :=
    tendsto_nat_floor_div_atTop.comp hxTop
  have hrpowRatio :
      Tendsto (fun N ↦ (((⌊x N⌋₊ : ℝ) / x N) ^ α⁻¹))
        atTop (nhds 1) := by
    simpa using hfloorRatio.rpow tendsto_const_nhds (Or.inl one_ne_zero)
  apply hrpowRatio.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hxpos : 0 < x N := Real.rpow_pos_of_pos hNpos α
  rw [Real.div_rpow (Nat.cast_nonneg _) hxpos.le]
  have hxpow : (x N) ^ α⁻¹ = (N : ℝ) := by
    dsimp [x]
    rw [Real.rpow_rpow_inv (Nat.cast_nonneg N) (ne_of_gt hα)]
  rw [hxpow]

lemma tendsto_powerBlockStart_floor_rpow_div_nat {α : ℝ}
    (hα : 0 < α) :
    Tendsto
      (fun N : ℕ ↦
        (powerBlockStart α ⌊(N : ℝ) ^ α⌋₊ : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
  let y : ℕ → ℝ := fun N ↦ ((⌊(N : ℝ) ^ α⌋₊ : ℝ) ^ α⁻¹)
  have hyTop : Tendsto y atTop atTop := by
    have hfloorTop : Tendsto
        (fun N : ℕ ↦ (⌊(N : ℝ) ^ α⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_floor_rpow_atTop hα)
    exact (tendsto_rpow_atTop (inv_pos.mpr hα)).comp hfloorTop
  have hceilRatio :
      Tendsto (fun N ↦ (⌈y N⌉₊ : ℝ) / y N) atTop (nhds 1) :=
    tendsto_nat_ceil_div_atTop.comp hyTop
  have hyRatio : Tendsto (fun N ↦ y N / (N : ℝ)) atTop (nhds 1) := by
    simpa [y] using tendsto_floor_rpow_inv_div_nat hα
  have hprod : Tendsto
      (fun N ↦ ((⌈y N⌉₊ : ℝ) / y N) * (y N / (N : ℝ)))
        atTop (nhds 1) := by
    simpa only [mul_one] using hceilRatio.mul hyRatio
  exact hprod.congr' (by
    filter_upwards [hyTop.eventually_gt_atTop 0] with N hN
    have hyne : y N ≠ 0 := ne_of_gt hN
    dsimp [powerBlockStart]
    change ((⌈y N⌉₊ : ℝ) / y N) * (y N / (N : ℝ)) =
      (⌈y N⌉₊ : ℝ) / (N : ℝ)
    field_simp)

lemma tendsto_powerBlockStart_succ_floor_rpow_div_nat {α : ℝ}
    (hα : 0 < α) :
    Tendsto
      (fun N : ℕ ↦
        (powerBlockStart α (⌊(N : ℝ) ^ α⌋₊ + 1) : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
  let z : ℕ → ℝ := fun N ↦
    (((⌊(N : ℝ) ^ α⌋₊ + 1 : ℕ) : ℝ) ^ α⁻¹)
  have hbaseRatio : Tendsto
      (fun N : ℕ ↦ (((⌊(N : ℝ) ^ α⌋₊ + 1 : ℕ) : ℝ) /
        ((N : ℝ) ^ α))) atTop (nhds 1) := by
    have hfloorRatio := tendsto_nat_floor_div_atTop.comp
      ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
    have hone : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) ^ α))
        atTop (nhds 0) := tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
    have hsum : Tendsto
        (fun N : ℕ ↦ (⌊(N : ℝ) ^ α⌋₊ : ℝ) / ((N : ℝ) ^ α) +
          (1 : ℝ) / ((N : ℝ) ^ α)) atTop (nhds 1) := by
      simpa only [Function.comp_apply, add_zero] using hfloorRatio.add hone
    exact hsum.congr' (by
      filter_upwards with N
      push_cast
      ring)
  have hpowRatio : Tendsto
      (fun N : ℕ ↦ ((((⌊(N : ℝ) ^ α⌋₊ + 1 : ℕ) : ℝ) /
        ((N : ℝ) ^ α)) ^ α⁻¹)) atTop (nhds 1) := by
    simpa using hbaseRatio.rpow tendsto_const_nhds (Or.inl one_ne_zero)
  have hzRatio : Tendsto (fun N ↦ z N / (N : ℝ)) atTop (nhds 1) := by
    exact hpowRatio.congr' (by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      change ((((⌊(N : ℝ) ^ α⌋₊ + 1 : ℕ) : ℝ) /
        ((N : ℝ) ^ α)) ^ α⁻¹) = z N / (N : ℝ)
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hNpos.le _)]
      dsimp [z]
      rw [Real.rpow_rpow_inv hNpos.le (ne_of_gt hα)])
  have hzTop : Tendsto z atTop atTop := by
    exact (tendsto_rpow_atTop (inv_pos.mpr hα)).comp
      (tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat 1).comp (tendsto_floor_rpow_atTop hα)))
  have hceilRatio : Tendsto (fun N ↦ (⌈z N⌉₊ : ℝ) / z N) atTop (nhds 1) :=
    tendsto_nat_ceil_div_atTop.comp hzTop
  have hprod : Tendsto
      (fun N ↦ ((⌈z N⌉₊ : ℝ) / z N) * (z N / (N : ℝ)))
        atTop (nhds 1) := by
    simpa only [mul_one] using hceilRatio.mul hzRatio
  exact hprod.congr' (by
    filter_upwards [hzTop.eventually_gt_atTop 0] with N hN
    have hzne : z N ≠ 0 := ne_of_gt hN
    dsimp [powerBlockStart]
    change ((⌈z N⌉₊ : ℝ) / z N) * (z N / (N : ℝ)) =
      (⌈z N⌉₊ : ℝ) / (N : ℝ)
    field_simp)

lemma prefixCount_mono (P : ℕ → Prop) : Monotone (prefixCount P) := by
  classical
  intro M N hMN
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨hn.1.trans_le hMN, hn.2⟩

/-- Interpolation from complete inverse-power blocks to every prefix. -/
theorem tendsto_prefixRatio_of_powerBlock_endpoints
    {α L : ℝ} (hα : 0 < α) (P : ℕ → Prop)
    (hendpoint : Tendsto
      (fun m ↦ prefixRatio P (powerBlockStart α m)) atTop (nhds L)) :
    Tendsto (prefixRatio P) atTop (nhds L) := by
  unfold prefixRatio at hendpoint ⊢
  apply tendsto_of_tendsto_on_adjacent_endpoints
    (tendsto_powerBlockStart_atTop hα)
    (tendsto_floor_rpow_atTop hα)
    (fun N ↦ (floor_rpow_eq_iff_mem_powerBlock hα N _).mp rfl)
    (fun _ _ h ↦ by exact_mod_cast prefixCount_mono P h)
    hendpoint
    (tendsto_powerBlockStart_floor_rpow_div_nat hα)
    (tendsto_powerBlockStart_succ_floor_rpow_div_nat hα)

/-- Erdős 1149 in the sublinear range, proved by exact inverse-power blocks
and Möbius summation. -/
theorem sublinear_exactOne_tendsto (α : ℝ) (hα : 0 < α) (hαone : α < 1) :
    Tendsto (prefixRatio (exactOneEvent (powerFloorGCD α))) atTop
      (nhds (6 / Real.pi ^ 2)) := by
  exact tendsto_prefixRatio_of_powerBlock_endpoints hα
    (exactOneEvent (powerFloorGCD α))
    (tendsto_prefixRatio_powerBlockStart hα hαone)

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos1149.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 1149.
https://www.erdosproblems.com/forum/thread/1149

Informal authors:
- Vitaly Bergelson
- Florian Karl Richter

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos1149.md
-/
/-
Erdős Problem 1149, resolved by Bergelson and Richter (2017).

Problem page: https://www.erdosproblems.com/1149
Source: V. Bergelson and F. K. Richter,
"On the density of coprime tuples of the form
(n, floor(f_1(n)), ..., floor(f_k(n)))", arXiv:1611.08044.

The detailed mathematical proof and the formalization map are in
`tex/1149.tex`.
-/

section

open _root_.Filter

/-- The positive integers appearing in Erdős Problem 1149. -/
def coprimePowerFloorSet (α : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ Nat.Coprime n ⌊Real.rpow (n : ℝ) α⌋₊}

/-- Rewrite the repository's natural-density quotient as a filtered prefix
cardinality. -/
lemma partialDensity_eq_card_filter_range (S : Set ℕ)
    [DecidablePred (· ∈ S)] (N : ℕ) :
    S.partialDensity Set.univ N =
      (((Finset.range N).filter fun n ↦ n ∈ S).card : ℝ) / N := by
  classical
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio_nat]
  have hset : S ∩ Set.Iio N =
      ↑((Finset.range N).filter fun n ↦ n ∈ S) := by
    ext n
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

/-- Prefix-card convergence is exactly `Set.HasDensity` on `ℕ`. -/
lemma hasDensity_iff_tendsto_card_filter_range (S : Set ℕ)
    [DecidablePred (· ∈ S)] (d : ℝ) :
    S.HasDensity d ↔
      Tendsto
        (fun N ↦ (((Finset.range N).filter fun n ↦ n ∈ S).card : ℝ) / N)
        atTop (nhds d) := by
  rw [Set.HasDensity]
  exact tendsto_congr' (Eventually.of_forall fun N ↦
    partialDensity_eq_card_filter_range S N)

/-- Transfer the normalized exact-one count supplied by the sieve modules
to the repository's set-density formulation. -/
theorem hasDensity_of_powerFloorGCD_exactOne_tendsto (α : ℝ)
    (h : Tendsto (prefixRatio (exactOneEvent (powerFloorGCD α))) atTop
      (nhds (6 / Real.pi ^ 2))) :
    (coprimePowerFloorSet α).HasDensity (6 / Real.pi ^ 2) := by
  classical
  rw [hasDensity_iff_tendsto_card_filter_range]
  convert h using 1
  funext N
  rw [prefixRatio]
  unfold prefixCount
  congr 1

/-- The density theorem in the elementary inverse-power-block regime. -/
theorem erdos_1149_of_lt_one (α : ℝ) (hα_pos : 0 < α) (hα_one : α < 1) :
    (coprimePowerFloorSet α).HasDensity (6 / Real.pi ^ 2) := by
  exact hasDensity_of_powerFloorGCD_exactOne_tendsto α
    (sublinear_exactOne_tendsto α hα_pos hα_one)

/-- The density theorem in the superlinear regime, expressed through the
two quantitative monomial-discrepancy estimates constructed below. -/
theorem erdos_1149_of_one_lt_of_powerSaving
    (α : ℝ) (hα_one : 1 < α)
    (η₁ C₁ : ℝ) (hη₁_pos : 0 < η₁) (hη₁_one : η₁ < 1) (hC₁ : 0 ≤ C₁)
    (hprefix : MonomialPrefixPowerSaving α (α - 1) η₁ C₁)
    (η₂ C₂ : ℝ) (hη₂_pos : 0 < η₂) (hC₂ : 0 ≤ C₂)
    (hinterval : MonomialIntervalPowerSaving (α - 1) (α + 1) η₂ C₂) :
    (coprimePowerFloorSet α).HasDensity (6 / Real.pi ^ 2) := by
  exact hasDensity_of_powerFloorGCD_exactOne_tendsto α
    (superlinear_exactOne_tendsto_of_powerSaving α hα_one
      η₁ C₁ hη₁_pos hη₁_one hC₁ hprefix
      η₂ C₂ hη₂_pos hC₂ hinterval)

/-- A noninteger real exponent lies strictly on one side of `1`. -/
lemma lt_one_or_one_lt_of_not_integer (α : ℝ)
    (hα : α ∉ Set.range ((↑) : ℤ → ℝ)) : α < 1 ∨ 1 < α := by
  have hne : α ≠ 1 := by
    intro h
    apply hα
    exact ⟨(1 : ℤ), by simpa using h.symm⟩
  exact lt_or_gt_of_ne hne

/-- Subtracting one preserves the property of not being an integer. -/
lemma sub_one_not_integer {α : ℝ}
    (hα : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    α - 1 ∉ Set.range ((↑) : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  apply hα
  refine ⟨z + 1, ?_⟩
  calc
    (((z + 1 : ℤ) : ℝ)) = (z : ℝ) + 1 := by push_cast; ring
    _ = (α - 1) + 1 := by rw [hz]
    _ = α := by ring

/-- Erdős Problem 1149 (Bergelson--Richter, 2017): for every positive
noninteger real exponent, the integers `n ≥ 1` coprime to `⌊n^α⌋` have
natural density `6 / π²`. -/
theorem erdos_1149 (α : ℝ) (hα_pos : 0 < α)
    (hα_nonint : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    (coprimePowerFloorSet α).HasDensity (6 / Real.pi ^ 2) := by
  rcases lt_one_or_one_lt_of_not_integer α hα_nonint with hα_one | hα_one
  · exact erdos_1149_of_lt_one α hα_pos hα_one
  · have hA_prefix : 0 ≤ α - 1 := by linarith
    obtain ⟨η₁, C₁, hη₁_pos, hη₁_one, hC₁, hprefix⟩ :=
      exists_monomialPrefixPowerSaving hα_pos hα_nonint hA_prefix
    have hβ_pos : 0 < α - 1 := sub_pos.mpr hα_one
    have hβ_nonint : α - 1 ∉ Set.range ((↑) : ℤ → ℝ) :=
      sub_one_not_integer hα_nonint
    have hA_interval : 0 ≤ α + 1 := by linarith
    obtain ⟨η₂, C₂, hη₂_pos, _hη₂_one, hC₂, hinterval⟩ :=
      exists_monomialIntervalPowerSaving hβ_pos hβ_nonint hA_interval
    exact erdos_1149_of_one_lt_of_powerSaving α hα_one
      η₁ C₁ hη₁_pos hη₁_one hC₁ hprefix
      η₂ C₂ hη₂_pos hC₂ hinterval

end

end

#print axioms erdos_1149
-- 'Erdos1149.erdos_1149' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1149
