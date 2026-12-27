import Mathlib

namespace Erdos542

/-
# Erdős Problem 542

Is it true that if $A\subseteq\{1,\ldots,n\}$ is a set such that $[a,b]>n$ for all $a\neq b$, where
$[a,b]$ is the least common multiple, then
\[\sum_{a\in A}\frac{1}{a}\leq \frac{31}{30}?\]
Is it true that there must be $\gg n$ many $m\leq n$ which do not divide any $a\in A$?

The answer to the first question is **yes** and to the second **no**, by Schinzel and Szekeres:
`erdos_542` proves the bound $\frac{31}{30}$, attained by $\{2,3,5\}$, and gives sets $A$ for which
the proportion of $m \leq n$ divisible by no element of $A$ tends to $0$, while their reciprocal
sums tend to $1$. The site's wording of the second question says the $m$ "do not divide any $a \in
A$"; that reading is trivially false (take $A = (n/2, n]$), and the one formalised here is the one
Schinzel and Szekeres answered.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos542.lean`), with Codex and GPT-5.6
Sol as formal authors; the 5 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_542` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos49/PNT/EulerMaclaurin.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-! We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating
integrals. -/

end

/-! ### Upstream module `ErdosProblems/Erdos49/PNT/IEANTN/Mertens.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace Mertens

open _root_.Real _root_.Finset _root_.Filter _root_.Asymptotics _root_.Topology
open _root_.ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact
      intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x
    := by
    grind

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind),
      deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x
      := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg
    tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg
    tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq
    log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _
    (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^
    k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ)
    := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈
    Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]

theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) :=
        by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_
    tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume :=
      by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log
      x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using
        1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

theorem sum_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M +
    E₂p x := by
    ring

theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp
    [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) /
    log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ←
    sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) =
    ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter,
      sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl))
        (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem sum_prime_div_eq_log_log : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [sum_prime_div_eq]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by apply log_pos; norm_num
        linarith [E₁.nonneg]

end Mertens

end

/-! ### Upstream module `ErdosProblems/Erdos542/Erdos542Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

/-!
# Erdős Problem 542

Schinzel and Szekeres proved the sharp reciprocal-sum bound `31 / 30` for
finite subsets of `[1,n]` whose distinct members have least common multiple
larger than `n`.  They also constructed admissible sets whose uncovered
multiples have density tending to zero, disproving the second assertion in
the problem.

The detailed mathematics and the correspondence with this formalization are
in `tex/542.tex`.
-/

/-- The exact LCM condition in Problem 542, including `A ⊆ {1,...,n}`. -/
def PairwiseLCMExceeds (n : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b

/-- The reciprocal sum, first in `ℚ` so all finite certificates are exact. -/
def reciprocalSumRat (A : Finset ℕ) : ℚ :=
  ∑ a ∈ A, (1 : ℚ) / a

/-- The real-valued reciprocal sum appearing in the problem. -/
noncomputable def reciprocalSum (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, (1 : ℝ) / a

/-- Integers in `[1,n]` which are not divisible by any member of `A`. -/
def uncovered (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m => ∀ a ∈ A, ¬a ∣ m

/-! ## Definitions and the Schinzel--Szekeres rational certificate -/

/-- The thirteen nonzero entries of the Schinzel--Szekeres certificate. -/
def certificate : ℕ → ℚ
  | 1 => 1
  | 2 => 1 / 2
  | 3 => 1 / 6
  | 4 => 1 / 6
  | 6 => 2 / 15
  | 10 => 31 / 420
  | 15 => 2021 / 45045
  | 16 => 2021 / 45045
  | 22 => 3565609 / 116396280
  | 28 => 148279331 / 6692786100
  | 35 => 17694671471 / 1504203675975
  | 36 => 104205434239 / 6016814703900
  | 58 => 77337724377074022791 / 13687446560419818786600
  | _ => 0

/-- Total certificate mass at ambient quotient `q`. -/
def certificateSum (q : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 q, certificate (q / k) / k

/-- The exceptional ambient values for the universal certificate. -/
def certificateExceptions : Finset ℕ := {13, 19, 20, 31, 32, 61, 62}

end

/-! ### Upstream module `ErdosProblems/Erdos202.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

Trust boundary, verified at the bottom with `#print axioms`:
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

namespace Erdos202

lemma card_Icc_filter_dvd_le_div (y d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 y).filter fun n => d ∣ n).card ≤ y / d := by
  classical
  calc
    ((Finset.Icc 1 y).filter fun n => d ∣ n).card
        ≤ (Finset.Icc 1 (y / d)).card := by
          refine Finset.card_le_card_of_injOn
            (s := (Finset.Icc 1 y).filter fun n => d ∣ n)
            (t := Finset.Icc 1 (y / d))
            (fun n : ℕ => n / d) ?_ ?_
          · intro n hn
            have hn' : n ∈ (Finset.Icc 1 y).filter fun n => d ∣ n := by
              simpa using hn
            rw [Finset.mem_filter] at hn'
            have hnIcc := Finset.mem_Icc.mp hn'.1
            have hdn : d ∣ n := hn'.2
            have htarget : n / d ∈ Finset.Icc 1 (y / d) := by
              rw [Finset.mem_Icc]
              refine ⟨?_, Nat.div_le_div_right hnIcc.2⟩
              exact Nat.succ_le_of_lt (Nat.div_pos (Nat.le_of_dvd hnIcc.1 hdn) hd)
            simpa using htarget
          · intro a ha b hb hab
            have ha' : a ∈ (Finset.Icc 1 y).filter fun n => d ∣ n := by
              simpa using ha
            have hb' : b ∈ (Finset.Icc 1 y).filter fun n => d ∣ n := by
              simpa using hb
            rw [Finset.mem_filter] at ha'
            rw [Finset.mem_filter] at hb'
            have hda : d ∣ a := ha'.2
            have hdb : d ∣ b := hb'.2
            have hab' : a / d = b / d := by simpa using hab
            calc
              a = a / d * d := (Nat.div_mul_cancel hda).symm
              _ = b / d * d := by rw [hab']
              _ = b := Nat.div_mul_cancel hdb
    _ = y / d := by simp

end Erdos202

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
aliases.  The current non-core trust boundary is visible through
`#print axioms Erdos202.erdos_202`: the only project-level dependency is
the Park--Pham threshold package.

Audit by uncommenting the `#print axioms` block below.
-/

namespace Erdos202

/-! ## Axiom audit

The block below audits the public theorem path.  The expected output is only
the standard Mathlib core axioms `propext`, `Classical.choice`, and
`Quot.sound`.
-/

-- #print axioms erdos202_upper_bound_from_inputs
-- #print axioms erdos_202

end Erdos202

/-! ## Axiom audit -/

-- [propext, Classical.choice, Quot.sound]
-- Classical.choice, Quot.sound]
-- Quot.sound]
-- Quot.sound]
-- Quot.sound]

end

/-! ### Upstream module `ErdosProblems/Erdos542.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 542.
https://www.erdosproblems.com/forum/thread/542

Informal authors:
- Andrzej Schinzel
- György Szekeres

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos542.md
-/

open _root_.Finset _root_.Set
open scoped BigOperators ArithmeticFunction.Omega

lemma harmonic_band_lower (L V : ℕ) (hL : 1 ≤ L) (hLV : L ≤ V) :
    Real.log (((V + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ioc L V, (1 : ℝ) / k := by
  have hposL : 0 < ((L + 1 : ℕ) : ℝ) := by positivity
  have hposV : 0 < ((V + 1 : ℕ) : ℝ) := by positivity
  calc
    Real.log (((V + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) =
        ∫ x in ((L + 1 : ℕ) : ℝ)..((V + 1 : ℕ) : ℝ), x⁻¹ := by
          have hz : 0 ∉ Set.uIcc (((L + 1 : ℕ) : ℝ)) (((V + 1 : ℕ) : ℝ)) := by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.add_le_add_right hLV 1)]
            intro hm
            exact (not_lt_of_ge hm.1) hposL
          rw [integral_inv hz]
    _ ≤ ∑ k ∈ Finset.Ico (L + 1) (V + 1), ((k : ℝ)⁻¹) := by
          exact (inv_antitoneOn_Icc_right (by positivity)).integral_le_sum_Ico
            (Nat.add_le_add_right hLV 1)
    _ = ∑ k ∈ Finset.Ioc L V, (1 : ℝ) / k := by
          rw [Finset.Ico_add_one_right_eq_Icc, Finset.Icc_add_one_left_eq_Ioc]
          simp [one_div]

lemma harmonic_band_upper (L V : ℕ) (hL : 1 ≤ L) (hLV : L ≤ V) :
    (∑ k ∈ Finset.Ioc L V, (1 : ℝ) / k) ≤
      Real.log ((V : ℝ) / (L : ℝ)) := by
  have hposL : 0 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hposV : 0 < (V : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hL.trans hLV))
  calc
    (∑ k ∈ Finset.Ioc L V, (1 : ℝ) / k) =
        ∑ i ∈ Finset.Ico L V, (((i + 1 : ℕ) : ℝ)⁻¹) := by
          induction V with
          | zero => omega
          | succ V ih =>
              by_cases h : L ≤ V
              · rw [Finset.sum_Ioc_succ_top h, Finset.sum_Ico_succ_top h,
                    ih h (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hL.trans h)))]
                simp [one_div]
              · have : L = V + 1 := by omega
                subst L
                simp
    _ ≤ ∫ x in (L : ℝ)..(V : ℝ), x⁻¹ := by
          exact (inv_antitoneOn_Icc_right (by positivity)).sum_le_integral_Ico hLV
    _ = Real.log ((V : ℝ) / (L : ℝ)) := by
          have hz : 0 ∉ Set.uIcc (L : ℝ) (V : ℝ) := by
            rw [Set.uIcc_of_le (by exact_mod_cast hLV)]
            intro hm
            exact (not_lt_of_ge hm.1) hposL
          rw [integral_inv hz]

noncomputable def logLower (j : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range 3,
    ((1 : ℝ) / (2 * j + 1)) ^ (2 * i + 1) / (2 * i + 1)

noncomputable def logUpper (j : ℕ) : ℝ :=
  2 * ((∑ i ∈ Finset.range 3,
    ((1 : ℝ) / (2 * j + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
      ((1 : ℝ) / (2 * j + 1)) ^ 7 /
        (1 - ((1 : ℝ) / (2 * j + 1)) ^ 2))

lemma log_ratio_bounds (j : ℕ) (hj : 1 ≤ j) :
    logLower j ≤ Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ∧
      Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤ logUpper j := by
  let x : ℝ := 1 / (2 * j + 1 : ℕ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one (by positivity)]
    norm_num
    omega
  have hratio : (1 + x) / (1 - x) = (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    dsimp [x]
    push_cast
    field_simp
    ring
  constructor
  · have h := Real.sum_range_le_log_div hx0 hx1 3
    rw [hratio] at h
    have h' :
        (∑ i ∈ Finset.range 3,
          ((1 : ℝ) / (2 * j + 1)) ^ (2 * i + 1) / (2 * i + 1)) ≤
            (1 : ℝ) / 2 * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
      simpa [x, Nat.cast_add, Nat.cast_mul] using h
    dsimp [logLower]
    nlinarith
  · have h := Real.log_div_le_sum_range_add hx0 hx1 3
    rw [hratio] at h
    have h' :
        (1 : ℝ) / 2 * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤
          (∑ i ∈ Finset.range 3,
            ((1 : ℝ) / (2 * j + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
              ((1 : ℝ) / (2 * j + 1)) ^ 7 /
                (1 - ((1 : ℝ) / (2 * j + 1)) ^ 2) := by
      simpa [x, Nat.cast_add, Nat.cast_mul] using h
    dsimp [logUpper]
    nlinarith

def certificateSupport : Finset ℕ := {1, 2, 3, 4, 6, 10, 15, 16, 22, 28, 35, 36, 58}

lemma certificate_log_bounds :
    (1017 : ℝ) / 1000 ≤
        ∑ j ∈ certificateSupport, (certificate j : ℝ) * logLower j ∧
      (∑ j ∈ certificateSupport, (certificate j : ℝ) * logUpper j) ≤
        (1019 : ℝ) / 1000 := by
  norm_num [certificateSupport, Erdos542.certificate, logLower, logUpper]

lemma floor_band_ratio_bounds (q j : ℕ) (hj : 1 ≤ j) (hq : 2 * (j + 1) ≤ q) :
    (((j + 1 : ℕ) : ℝ) / (j : ℝ)) /
          (1 + ((j + 1 : ℕ) : ℝ) / (q : ℝ)) ≤
        (((q / j + 1 : ℕ) : ℝ) / ((q / (j + 1) + 1 : ℕ) : ℝ)) ∧
      ((q / j : ℕ) : ℝ) / ((q / (j + 1) : ℕ) : ℝ) ≤
        (((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
          (1 + ((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ)) := by
  let L := q / (j + 1)
  let V := q / j
  have hjpos : 0 < j := by omega
  have hqpos : 0 < q := by omega
  have hdenpos : 0 < q - j - 1 := by omega
  have hLpos : 0 < L := by
    dsimp [L]
    exact Nat.div_pos (by omega) (by omega)
  have hVpos : 0 < V := by
    dsimp [V]
    exact Nat.div_pos (by omega) hjpos
  have hVmul : V * j ≤ q := by
    dsimp [V]
    exact Nat.div_mul_le_self q j
  have hqV : q < j * (V + 1) := by
    dsimp [V]
    exact Nat.lt_mul_div_succ q hjpos
  have hLmul : L * (j + 1) ≤ q := by
    dsimp [L]
    exact Nat.div_mul_le_self q (j + 1)
  have hqL : q < (j + 1) * (L + 1) := by
    dsimp [L]
    exact Nat.lt_mul_div_succ q (by omega)
  have hLplus : (L + 1) * (j + 1) ≤ q + j + 1 := by
    calc
      (L + 1) * (j + 1) = L * (j + 1) + (j + 1) := by ring
      _ ≤ q + (j + 1) := Nat.add_le_add_right hLmul _
      _ = q + j + 1 := by omega
  have hqminus : q - j - 1 ≤ (j + 1) * L := by
    have hx : q < (j + 1) * L + (j + 1) := by
      calc
        q < (j + 1) * (L + 1) := hqL
        _ = (j + 1) * L + (j + 1) := by ring
    have hqle : q ≤ (j + 1) * L + j := by omega
    omega
  have hjR : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hdenR : (0 : ℝ) < ((q - j - 1 : ℕ) : ℝ) := by exact_mod_cast hdenpos
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hLpR : (0 : ℝ) < L + 1 := by positivity
  constructor
  · have h1 : ((q : ℝ) * ((j + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) ≤
        (j : ℝ) * (((q + j + 1 : ℕ) : ℝ)) * ((V + 1 : ℕ) : ℝ) := by
      calc
        (q : ℝ) * (j + 1 : ℕ) * (L + 1 : ℕ) ≤
            (q : ℝ) * (q + j + 1 : ℕ) := by
              have := (Nat.cast_le.mpr hLplus :
                (((L + 1) * (j + 1) : ℕ) : ℝ) ≤ (q + j + 1 : ℕ))
              push_cast at this ⊢
              nlinarith
        _ ≤ (j : ℝ) * (q + j + 1 : ℕ) * (V + 1 : ℕ) := by
              have := (Nat.cast_le.mpr (Nat.le_of_lt hqV) :
                (q : ℝ) ≤ (j * (V + 1) : ℕ))
              push_cast at this ⊢
              nlinarith
    dsimp [L, V] at h1 ⊢
    push_cast at h1 ⊢
    field_simp
    nlinarith
  · have h2 : ((V : ℝ) * (j : ℝ) * ((q - j - 1 : ℕ) : ℝ)) ≤
        (q : ℝ) * ((j + 1 : ℕ) : ℝ) * (L : ℝ) := by
      calc
        (V : ℝ) * j * (q - j - 1 : ℕ) ≤
            (q : ℝ) * (q - j - 1 : ℕ) := by
              have := (Nat.cast_le.mpr hVmul : ((V * j : ℕ) : ℝ) ≤ q)
              push_cast at this ⊢
              nlinarith
        _ ≤ (q : ℝ) * (j + 1 : ℕ) * L := by
              have := (Nat.cast_le.mpr hqminus :
                ((q - j - 1 : ℕ) : ℝ) ≤ ((j + 1) * L : ℕ))
              push_cast at this ⊢
              nlinarith
    have hdenEq : (((q - j - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) = q := by
      exact_mod_cast (show (q - j - 1) + (j + 1) = q by omega)
    dsimp [L, V] at h2 ⊢
    push_cast at h2 ⊢
    dsimp [L] at hLR
    field_simp [ne_of_gt hjR, ne_of_gt hdenR, ne_of_gt hLR]
    push_cast at hdenEq
    rw [hdenEq]
    ring_nf at h2 ⊢
    linarith

noncomputable def certificateBand (q j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ioc (q / (j + 1)) (q / j), (1 : ℝ) / k

lemma certificateBand_log_bounds (q j : ℕ) (hj : 1 ≤ j) (hq : 2 * (j + 1) ≤ q) :
    Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) -
          ((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ) ≤ certificateBand q j ∧
      certificateBand q j ≤ Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) +
          ((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ) := by
  have hL : 1 ≤ q / (j + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hLV : q / (j + 1) ≤ q / j := Nat.div_le_div_left (by omega) (by omega)
  have hVR : (0 : ℝ) < (q / j : ℕ) := by
    exact_mod_cast (show 0 < q / j by exact Nat.div_pos (by omega) (by omega))
  have hLR : (0 : ℝ) < (q / (j + 1) : ℕ) := by exact_mod_cast hL
  have hratio := floor_band_ratio_bounds q j hj hq
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hdenR : (0 : ℝ) < ((q - j - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < q - j - 1 by omega)
  have hRpos : 0 < (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by positivity
  have he0 : 0 ≤ (((j + 1 : ℕ) : ℝ) / (q : ℝ)) := by positivity
  have he0' : 0 ≤ (((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ)) := by positivity
  have hsmall : ((j + 1 : ℕ) : ℝ) / (q : ℝ) ≤
      ((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ) := by
    gcongr
    exact_mod_cast (show q - j - 1 ≤ q by omega)
  constructor
  · have hH := harmonic_band_lower (q / (j + 1)) (q / j) hL hLV
    have hlogratio :
        Real.log ((((j + 1 : ℕ) : ℝ) / (j : ℝ)) /
            (1 + ((j + 1 : ℕ) : ℝ) / (q : ℝ))) ≤
          Real.log (((q / j + 1 : ℕ) : ℝ) / ((q / (j + 1) + 1 : ℕ) : ℝ)) := by
      exact Real.log_le_log (by positivity) hratio.1
    have hlogsmall : Real.log (1 + ((j + 1 : ℕ) : ℝ) / (q : ℝ)) ≤
        ((j + 1 : ℕ) : ℝ) / (q : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ((j + 1 : ℕ) : ℝ) / (q : ℝ) by positivity)
      linarith
    rw [Real.log_div hRpos.ne' (by positivity)] at hlogratio
    dsimp [certificateBand]
    linarith
  · have hH := harmonic_band_upper (q / (j + 1)) (q / j) hL hLV
    have hlogratio :
        Real.log (((q / j : ℕ) : ℝ) / ((q / (j + 1) : ℕ) : ℝ)) ≤
          Real.log ((((j + 1 : ℕ) : ℝ) / (j : ℝ)) *
            (1 + ((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ))) := by
      exact Real.log_le_log (div_pos hVR hLR) hratio.2
    have hlogsmall :
        Real.log (1 + ((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ)) ≤
          ((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ) := by
      have := Real.log_le_sub_one_of_pos
        (show 0 < 1 + ((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ) by positivity)
      linarith
    rw [Real.log_mul hRpos.ne' (by positivity)] at hlogratio
    dsimp [certificateBand]
    linarith

lemma div_eq_iff_mem_band {q k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    q / k = j ↔ k ∈ Finset.Ioc (q / (j + 1)) (q / j) := by
  rw [Finset.mem_Ioc]
  constructor
  · intro h
    constructor
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      have := Nat.lt_mul_div_succ q hk
      rw [h] at this
      nlinarith
    · rw [Nat.le_div_iff_mul_le hj]
      have := Nat.div_mul_le_self q k
      rw [h] at this
      nlinarith
  · rintro ⟨hlo, hhi⟩
    apply Nat.le_antisymm
    · rw [← Nat.lt_succ_iff]
      rw [Nat.div_lt_iff_lt_mul hk]
      rw [Nat.div_lt_iff_lt_mul (by omega)] at hlo
      simpa [mul_comm] using hlo
    · rw [Nat.le_div_iff_mul_le hk]
      rw [Nat.le_div_iff_mul_le hj] at hhi
      simpa [mul_comm] using hhi

lemma certificate_eq_support_sum (x : ℕ) :
    certificate x =
      ∑ j ∈ certificateSupport, if x = j then certificate j else 0 := by
  classical
  by_cases hx : x ∈ certificateSupport
  · rw [certificateSupport] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [certificateSupport, Erdos542.certificate]
  · have hx' := hx
    simp [certificateSupport] at hx'
    simp [certificateSupport, Erdos542.certificate, hx']

lemma certificate_support_pos {j : ℕ} (hj : j ∈ certificateSupport) : 1 ≤ j := by
  simp [certificateSupport] at hj
  omega

lemma certificateSum_cast_eq_bands (q : ℕ) :
    ((certificateSum q : ℚ) : ℝ) =
      ∑ j ∈ certificateSupport, (certificate j : ℝ) * certificateBand q j := by
  classical
  simp only [certificateSum, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast]
  calc
    (∑ x ∈ Finset.Icc 1 q, (certificate (q / x) : ℝ) / (x : ℝ)) =
        ∑ x ∈ Finset.Icc 1 q,
          (∑ j ∈ certificateSupport,
            if q / x = j then (certificate j : ℝ) else 0) / (x : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          congr 1
          rw [certificate_eq_support_sum]
          push_cast
          apply Finset.sum_congr rfl
          intro j hj
          split_ifs <;> simp_all
    _ = ∑ x ∈ Finset.Icc 1 q,
          ∑ j ∈ certificateSupport,
            (if q / x = j then (certificate j : ℝ) else 0) / (x : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_div]
    _ = ∑ j ∈ certificateSupport,
          ∑ x ∈ Finset.Icc 1 q,
            (if q / x = j then (certificate j : ℝ) else 0) / (x : ℝ) := by
          rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjpos : 0 < j := by exact certificate_support_pos hj
  simp_rw [ite_div, zero_div]
  rw [← Finset.sum_filter]
  dsimp [certificateBand]
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun k _ => k)
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hkIcc := Finset.mem_Icc.mp hk.1
    exact (div_eq_iff_mem_band (by omega) hjpos).1 hk.2
  · intro k hk
    simp
  · intro k hk
    have hkband := hk
    rw [Finset.mem_Ioc] at hkband
    have hj1 := certificate_support_pos hj
    have hkpos : 0 < k := by
      exact lt_of_le_of_lt (Nat.zero_le _) hkband.1
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_Icc]
      constructor
      · omega
      · exact (hkband.2.trans (Nat.div_le_self q j))
    · exact (div_eq_iff_mem_band hkpos hjpos).2 hk
  · intro k hk
    simp [div_eq_mul_inv]

lemma certificate_nonneg_on_support {j : ℕ} (hj : j ∈ certificateSupport) :
    0 ≤ (certificate j : ℝ) := by
  rw [certificateSupport] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Erdos542.certificate]

noncomputable def certificateError (q : ℕ) : ℝ :=
  ∑ j ∈ certificateSupport,
    (certificate j : ℝ) * (((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ))

lemma certificateError_le_lower (q : ℕ) (hq : 660 ≤ q) :
    certificateError q ≤ (17 : ℝ) / 1000 := by
  calc
    certificateError q ≤
        ∑ j ∈ certificateSupport,
          (certificate j : ℝ) *
            (((j + 1 : ℕ) : ℝ) / ((660 - j - 1 : ℕ) : ℝ)) := by
      dsimp [certificateError]
      apply Finset.sum_le_sum
      intro j hj
      have hjle : j ≤ 58 := by
        simp [certificateSupport] at hj
        omega
      have hbasepos : 0 < 660 - j - 1 := by omega
      have hden : 660 - j - 1 ≤ q - j - 1 := by omega
      apply mul_le_mul_of_nonneg_left _ (certificate_nonneg_on_support hj)
      exact div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast hbasepos) (by exact_mod_cast hden)
    _ ≤ (17 : ℝ) / 1000 := by
      norm_num [certificateSupport, certificate]

lemma certificateError_le_upper (q : ℕ) (hq : 780 ≤ q) :
    certificateError q ≤ (43 : ℝ) / 3000 := by
  calc
    certificateError q ≤
        ∑ j ∈ certificateSupport,
          (certificate j : ℝ) *
            (((j + 1 : ℕ) : ℝ) / ((780 - j - 1 : ℕ) : ℝ)) := by
      dsimp [certificateError]
      apply Finset.sum_le_sum
      intro j hj
      have hjle : j ≤ 58 := by
        simp [certificateSupport] at hj
        omega
      have hbasepos : 0 < 780 - j - 1 := by omega
      have hden : 780 - j - 1 ≤ q - j - 1 := by omega
      apply mul_le_mul_of_nonneg_left _ (certificate_nonneg_on_support hj)
      exact div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast hbasepos) (by exact_mod_cast hden)
    _ ≤ (43 : ℝ) / 3000 := by
      norm_num [certificateSupport, certificate]

lemma certificateSum_large_lower (q : ℕ) (hq : 660 ≤ q) :
    (1 : ℚ) ≤ certificateSum q := by
  have hsum :
      (∑ j ∈ certificateSupport,
          (certificate j : ℝ) *
            (logLower j - (((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ)))) ≤
        ((certificateSum q : ℚ) : ℝ) := by
    rw [certificateSum_cast_eq_bands]
    apply Finset.sum_le_sum
    intro j hj
    have hj1 := certificate_support_pos hj
    have hjle : j ≤ 58 := by
      simp [certificateSupport] at hj
      omega
    have hb := (certificateBand_log_bounds q j hj1 (by omega)).1
    have hl := (log_ratio_bounds j hj1).1
    exact mul_le_mul_of_nonneg_left (by linarith) (certificate_nonneg_on_support hj)
  have hrewrite :
      (∑ j ∈ certificateSupport,
          (certificate j : ℝ) *
            (logLower j - (((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ)))) =
        (∑ j ∈ certificateSupport, (certificate j : ℝ) * logLower j) -
          certificateError q := by
    dsimp [certificateError]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hnum : (1 : ℝ) ≤ (1017 : ℝ) / 1000 - (17 : ℝ) / 1000 := by norm_num
  have hreal : (1 : ℝ) ≤ ((certificateSum q : ℚ) : ℝ) := by
    rw [hrewrite] at hsum
    linarith [certificate_log_bounds.1, certificateError_le_lower q hq]
  exact (Rat.cast_le (K := ℝ)).mp (by norm_num; exact hreal)

lemma certificateSum_large_upper (q : ℕ) (hq : 780 ≤ q) :
    certificateSum q ≤ (31 : ℚ) / 30 := by
  have hsum :
      ((certificateSum q : ℚ) : ℝ) ≤
        ∑ j ∈ certificateSupport,
          (certificate j : ℝ) *
            (logUpper j + (((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ))) := by
    rw [certificateSum_cast_eq_bands]
    apply Finset.sum_le_sum
    intro j hj
    have hj1 := certificate_support_pos hj
    have hjle : j ≤ 58 := by
      simp [certificateSupport] at hj
      omega
    have hb := (certificateBand_log_bounds q j hj1 (by omega)).2
    have hu := (log_ratio_bounds j hj1).2
    exact mul_le_mul_of_nonneg_left (by linarith) (certificate_nonneg_on_support hj)
  have hrewrite :
      (∑ j ∈ certificateSupport,
          (certificate j : ℝ) *
            (logUpper j + (((j + 1 : ℕ) : ℝ) / ((q - j - 1 : ℕ) : ℝ)))) =
        (∑ j ∈ certificateSupport, (certificate j : ℝ) * logUpper j) +
          certificateError q := by
    dsimp [certificateError]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hnum : (1019 : ℝ) / 1000 + (43 : ℝ) / 3000 ≤ (31 : ℝ) / 30 := by norm_num
  have hreal : ((certificateSum q : ℚ) : ℝ) ≤ (31 : ℝ) / 30 := by
    rw [hrewrite] at hsum
    linarith [certificate_log_bounds.2, certificateError_le_upper q hq]
  exact (Rat.cast_le (K := ℝ)).mp (by norm_num; exact hreal)

def certificateNumerator : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 6 => 2
  | 10 => 31
  | 15 => 2021
  | 16 => 2021
  | 22 => 3565609
  | 28 => 148279331
  | 35 => 17694671471
  | 36 => 104205434239
  | 58 => 77337724377074022791
  | _ => 0

def certificateDenominator : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 6
  | 6 => 15
  | 10 => 420
  | 15 => 45045
  | 16 => 45045
  | 22 => 116396280
  | 28 => 6692786100
  | 35 => 1504203675975
  | 36 => 6016814703900
  | 58 => 13687446560419818786600
  | _ => 1

def certificateCommonDenominator : ℕ :=
  2 * 6 * 6 * 15 * 420 * 45045 * 45045 * 116396280 * 6692786100 *
    1504203675975 * 6016814703900 * 13687446560419818786600

def factorialChunk (lo hi : ℕ) : ℕ := ∏ k ∈ Finset.Ico lo hi, k

def certificateCut (q i : ℕ) : ℕ := min (20 * i + 1) (q + 1)

/-- A chunked evaluator of `q !`, for kernel-safe finite verification. -/
def certificateFactorial (q : ℕ) : ℕ :=
  ∏ i ∈ Finset.range 40,
    factorialChunk (certificateCut q i) (certificateCut q (i + 1))

def scaledCertificateTerm (q k : ℕ) : ℕ :=
  certificateNumerator (q / k) *
    (certificateCommonDenominator / certificateDenominator (q / k)) *
      (certificateFactorial q / k)

def scaledCertificateChunk (q lo hi : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico lo hi, scaledCertificateTerm q k

/-- A chunked evaluator for the exact scaled certificate.  The chunks keep
kernel reduction within Lean's ordinary recursion-depth bound. -/
def scaledCertificateSum (q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 40,
    scaledCertificateChunk q (certificateCut q i) (certificateCut q (i + 1))

def ScaledCertificateBounds (q : ℕ) : Prop :=
  certificateCommonDenominator * certificateFactorial q ≤ scaledCertificateSum q ∧
    (q ∉ certificateExceptions →
      30 * scaledCertificateSum q ≤
        31 * (certificateCommonDenominator * certificateFactorial q))

instance (q : ℕ) : Decidable (ScaledCertificateBounds q) := by
  unfold ScaledCertificateBounds
  infer_instance

lemma scaledCertificateBounds_1_19 :
    ∀ q ∈ Finset.Icc 1 19, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_20_39 :
    ∀ q ∈ Finset.Icc 20 39, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_40_59 :
    ∀ q ∈ Finset.Icc 40 59, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_60_79 :
    ∀ q ∈ Finset.Icc 60 79, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_80_99 :
    ∀ q ∈ Finset.Icc 80 99, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_100_119 :
    ∀ q ∈ Finset.Icc 100 119, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_120_139 :
    ∀ q ∈ Finset.Icc 120 139, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_140_159 :
    ∀ q ∈ Finset.Icc 140 159, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_160_179 :
    ∀ q ∈ Finset.Icc 160 179, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_180_199 :
    ∀ q ∈ Finset.Icc 180 199, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_200_219 :
    ∀ q ∈ Finset.Icc 200 219, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_220_239 :
    ∀ q ∈ Finset.Icc 220 239, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_240_259 :
    ∀ q ∈ Finset.Icc 240 259, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_260_279 :
    ∀ q ∈ Finset.Icc 260 279, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_280_299 :
    ∀ q ∈ Finset.Icc 280 299, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_300_319 :
    ∀ q ∈ Finset.Icc 300 319, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_320_339 :
    ∀ q ∈ Finset.Icc 320 339, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_340_359 :
    ∀ q ∈ Finset.Icc 340 359, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_360_379 :
    ∀ q ∈ Finset.Icc 360 379, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_380_399 :
    ∀ q ∈ Finset.Icc 380 399, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_400_419 :
    ∀ q ∈ Finset.Icc 400 419, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_420_439 :
    ∀ q ∈ Finset.Icc 420 439, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_440_459 :
    ∀ q ∈ Finset.Icc 440 459, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_460_479 :
    ∀ q ∈ Finset.Icc 460 479, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_480_499 :
    ∀ q ∈ Finset.Icc 480 499, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_500_519 :
    ∀ q ∈ Finset.Icc 500 519, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_520_539 :
    ∀ q ∈ Finset.Icc 520 539, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_540_559 :
    ∀ q ∈ Finset.Icc 540 559, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_560_579 :
    ∀ q ∈ Finset.Icc 560 579, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_580_599 :
    ∀ q ∈ Finset.Icc 580 599, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_600_619 :
    ∀ q ∈ Finset.Icc 600 619, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_620_639 :
    ∀ q ∈ Finset.Icc 620 639, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_640_659 :
    ∀ q ∈ Finset.Icc 640 659, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_660_679 :
    ∀ q ∈ Finset.Icc 660 679, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_680_699 :
    ∀ q ∈ Finset.Icc 680 699, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_700_719 :
    ∀ q ∈ Finset.Icc 700 719, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_720_739 :
    ∀ q ∈ Finset.Icc 720 739, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_740_759 :
    ∀ q ∈ Finset.Icc 740 759, ScaledCertificateBounds q := by decide
lemma scaledCertificateBounds_760_779 :
    ∀ q ∈ Finset.Icc 760 779, ScaledCertificateBounds q := by decide

lemma certificateCut_mono (q i : ℕ) :
    certificateCut q i ≤ certificateCut q (i + 1) := by
  rw [certificateCut, certificateCut]
  exact min_le_min (by omega) le_rfl

lemma sum_certificateChunks {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (q r : ℕ) :
    (∑ i ∈ Finset.range r,
      ∑ k ∈ Finset.Ico (certificateCut q i) (certificateCut q (i + 1)), f k) =
      ∑ k ∈ Finset.Ico 1 (certificateCut q r), f k := by
  induction r with
  | zero => simp [certificateCut]
  | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_Ico_consecutive f
        (by simp [certificateCut]) (certificateCut_mono q r)

lemma prod_certificateChunks {M : Type*} [CommMonoid M]
    (f : ℕ → M) (q r : ℕ) :
    (∏ i ∈ Finset.range r,
      ∏ k ∈ Finset.Ico (certificateCut q i) (certificateCut q (i + 1)), f k) =
      ∏ k ∈ Finset.Ico 1 (certificateCut q r), f k := by
  induction r with
  | zero => simp [certificateCut]
  | succ r ih =>
      rw [Finset.prod_range_succ, ih]
      exact Finset.prod_Ico_consecutive f
        (by simp [certificateCut]) (certificateCut_mono q r)

lemma certificateCut_forty {q : ℕ} (hq : q ≤ 779) :
    certificateCut q 40 = q + 1 := by
  simp [certificateCut]
  omega

lemma certificateFactorial_eq (q : ℕ) (hq : q ≤ 779) :
    certificateFactorial q = q.factorial := by
  simp only [certificateFactorial, factorialChunk]
  rw [prod_certificateChunks (fun k : ℕ => k) q 40,
    certificateCut_forty hq, Finset.prod_Ico_id_eq_factorial]

lemma scaledCertificateSum_eq_finset (q : ℕ) (hq : q ≤ 779) :
    scaledCertificateSum q =
      ∑ k ∈ Finset.Icc 1 q, scaledCertificateTerm q k := by
  simp only [scaledCertificateSum, scaledCertificateChunk]
  rw [sum_certificateChunks (scaledCertificateTerm q) q 40,
    certificateCut_forty hq, Finset.Ico_add_one_right_eq_Icc]

lemma certificate_scaled_coeff (x : ℕ) :
    ((certificateNumerator x : ℕ) : ℚ) *
        ((certificateCommonDenominator / certificateDenominator x : ℕ) : ℚ) =
      (certificateCommonDenominator : ℚ) * certificate x := by
  by_cases hx : x < 59
  · interval_cases x <;>
      norm_num [certificateNumerator, certificateDenominator,
        certificateCommonDenominator, certificate]
  · have hx1 : x ≠ 1 := by omega
    have hx2 : x ≠ 2 := by omega
    have hx3 : x ≠ 3 := by omega
    have hx4 : x ≠ 4 := by omega
    have hx6 : x ≠ 6 := by omega
    have hx10 : x ≠ 10 := by omega
    have hx15 : x ≠ 15 := by omega
    have hx16 : x ≠ 16 := by omega
    have hx22 : x ≠ 22 := by omega
    have hx28 : x ≠ 28 := by omega
    have hx35 : x ≠ 35 := by omega
    have hx36 : x ≠ 36 := by omega
    have hx58 : x ≠ 58 := by omega
    simp [certificateNumerator, certificateDenominator, certificate]

lemma scaledCertificateTerm_cast (q k : ℕ) (hq : q ≤ 779)
    (hkpos : 0 < k) (hkle : k ≤ q) :
    ((scaledCertificateTerm q k : ℕ) : ℚ) =
      ((certificateCommonDenominator * certificateFactorial q : ℕ) : ℚ) *
        (certificate (q / k) / (k : ℚ)) := by
  have hkfac : k ∣ q.factorial := Nat.dvd_factorial hkpos hkle
  rw [scaledCertificateTerm, certificateFactorial_eq q hq]
  push_cast
  rw [Nat.cast_div hkfac (by exact_mod_cast (ne_of_gt hkpos))]
  generalize hx : q / k = x
  rw [certificate_scaled_coeff x]
  ring

lemma scaledCertificateSum_cast (q : ℕ) (hq : q ≤ 779) :
    ((scaledCertificateSum q : ℕ) : ℚ) =
      ((certificateCommonDenominator * certificateFactorial q : ℕ) : ℚ) *
        certificateSum q := by
  rw [scaledCertificateSum_eq_finset q hq, certificateSum, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  simpa only [Nat.cast_mul] using
    scaledCertificateTerm_cast q k hq (by omega) hk'.2

lemma combineScaledCertificateBounds {a b c : ℕ}
    (h₁ : ∀ q ∈ Finset.Icc a b, ScaledCertificateBounds q)
    (h₂ : ∀ q ∈ Finset.Icc (b + 1) c, ScaledCertificateBounds q) :
    ∀ q ∈ Finset.Icc a c, ScaledCertificateBounds q := by
  intro q hq
  rw [Finset.mem_Icc] at hq
  by_cases hqb : q ≤ b
  · exact h₁ q (Finset.mem_Icc.mpr ⟨hq.1, hqb⟩)
  · exact h₂ q (Finset.mem_Icc.mpr ⟨by omega, hq.2⟩)

lemma scaledCertificateBounds_1_779 :
    ∀ q ∈ Finset.Icc 1 779, ScaledCertificateBounds q := by
  apply combineScaledCertificateBounds scaledCertificateBounds_1_19
  apply combineScaledCertificateBounds scaledCertificateBounds_20_39
  apply combineScaledCertificateBounds scaledCertificateBounds_40_59
  apply combineScaledCertificateBounds scaledCertificateBounds_60_79
  apply combineScaledCertificateBounds scaledCertificateBounds_80_99
  apply combineScaledCertificateBounds scaledCertificateBounds_100_119
  apply combineScaledCertificateBounds scaledCertificateBounds_120_139
  apply combineScaledCertificateBounds scaledCertificateBounds_140_159
  apply combineScaledCertificateBounds scaledCertificateBounds_160_179
  apply combineScaledCertificateBounds scaledCertificateBounds_180_199
  apply combineScaledCertificateBounds scaledCertificateBounds_200_219
  apply combineScaledCertificateBounds scaledCertificateBounds_220_239
  apply combineScaledCertificateBounds scaledCertificateBounds_240_259
  apply combineScaledCertificateBounds scaledCertificateBounds_260_279
  apply combineScaledCertificateBounds scaledCertificateBounds_280_299
  apply combineScaledCertificateBounds scaledCertificateBounds_300_319
  apply combineScaledCertificateBounds scaledCertificateBounds_320_339
  apply combineScaledCertificateBounds scaledCertificateBounds_340_359
  apply combineScaledCertificateBounds scaledCertificateBounds_360_379
  apply combineScaledCertificateBounds scaledCertificateBounds_380_399
  apply combineScaledCertificateBounds scaledCertificateBounds_400_419
  apply combineScaledCertificateBounds scaledCertificateBounds_420_439
  apply combineScaledCertificateBounds scaledCertificateBounds_440_459
  apply combineScaledCertificateBounds scaledCertificateBounds_460_479
  apply combineScaledCertificateBounds scaledCertificateBounds_480_499
  apply combineScaledCertificateBounds scaledCertificateBounds_500_519
  apply combineScaledCertificateBounds scaledCertificateBounds_520_539
  apply combineScaledCertificateBounds scaledCertificateBounds_540_559
  apply combineScaledCertificateBounds scaledCertificateBounds_560_579
  apply combineScaledCertificateBounds scaledCertificateBounds_580_599
  apply combineScaledCertificateBounds scaledCertificateBounds_600_619
  apply combineScaledCertificateBounds scaledCertificateBounds_620_639
  apply combineScaledCertificateBounds scaledCertificateBounds_640_659
  apply combineScaledCertificateBounds scaledCertificateBounds_660_679
  apply combineScaledCertificateBounds scaledCertificateBounds_680_699
  apply combineScaledCertificateBounds scaledCertificateBounds_700_719
  apply combineScaledCertificateBounds scaledCertificateBounds_720_739
  exact combineScaledCertificateBounds scaledCertificateBounds_740_759
    scaledCertificateBounds_760_779

lemma scaledCertificateBounds_small (q : ℕ) (hq1 : 1 ≤ q) (hq : q ≤ 779) :
    ScaledCertificateBounds q :=
  scaledCertificateBounds_1_779 q (Finset.mem_Icc.mpr ⟨hq1, hq⟩)

lemma certificateBounds_small (q : ℕ) (hq1 : 1 ≤ q) (hq : q ≤ 779) :
    (1 : ℚ) ≤ certificateSum q ∧
      (q ∉ certificateExceptions → certificateSum q ≤ (31 : ℚ) / 30) := by
  have hs := scaledCertificateBounds_small q hq1 hq
  have hfact := certificateFactorial_eq q hq
  have hDnat : 0 < certificateCommonDenominator * certificateFactorial q := by
    rw [hfact]
    exact Nat.mul_pos (by norm_num [certificateCommonDenominator]) (Nat.factorial_pos q)
  have hD : (0 : ℚ) <
      ((certificateCommonDenominator * certificateFactorial q : ℕ) : ℚ) := by
    exact_mod_cast hDnat
  constructor
  · have hc :
        (((certificateCommonDenominator * certificateFactorial q : ℕ) : ℕ) : ℚ) ≤
          (scaledCertificateSum q : ℕ) := by
      exact_mod_cast hs.1
    rw [scaledCertificateSum_cast q hq] at hc
    exact (le_mul_iff_one_le_right hD).mp hc
  · intro hex
    have hcNat := hs.2 hex
    have hc : ((30 * scaledCertificateSum q : ℕ) : ℚ) ≤
        (31 * (certificateCommonDenominator * certificateFactorial q) : ℕ) := by
      exact_mod_cast hcNat
    push_cast at hc
    rw [scaledCertificateSum_cast q hq] at hc
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 30)).2
    have hc' :
        ((certificateCommonDenominator * certificateFactorial q : ℕ) : ℚ) *
            (30 * certificateSum q) ≤
          ((certificateCommonDenominator * certificateFactorial q : ℕ) : ℚ) * 31 := by
      calc
        _ = 30 *
            (((certificateCommonDenominator * certificateFactorial q : ℕ) : ℚ) *
              certificateSum q) := by ring
        _ ≤ 31 *
            ((certificateCommonDenominator * certificateFactorial q : ℕ) : ℚ) := by
          simpa only [Nat.cast_mul] using hc
        _ = _ := by ring
    simpa [mul_comm] using (mul_le_mul_iff_of_pos_left hD).mp hc'

lemma certificateSum_lower (q : ℕ) (hq : 1 ≤ q) : (1 : ℚ) ≤ certificateSum q := by
  by_cases hsmall : q ≤ 659
  · exact (certificateBounds_small q hq (by omega)).1
  · exact certificateSum_large_lower q (by omega)

lemma certificateSum_upper (q : ℕ) (hq : 1 ≤ q) (hex : q ∉ certificateExceptions) :
    certificateSum q ≤ (31 : ℚ) / 30 := by
  by_cases hsmall : q ≤ 779
  · exact (certificateBounds_small q hq hsmall).2 hex
  · exact certificateSum_large_upper q (by omega)

def multiples (n a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m => a ∣ m

lemma multiples_subset (n a : ℕ) : multiples n a ⊆ Finset.Icc 1 n := by
  intro m hm
  exact (Finset.mem_filter.mp hm).1

lemma multiples_disjoint {n a b : ℕ} (hlcm : n < Nat.lcm a b) :
    Disjoint (multiples n a) (multiples n b) := by
  rw [Finset.disjoint_left]
  intro m hma hmb
  have hma' := Finset.mem_filter.mp hma
  have hmb' := Finset.mem_filter.mp hmb
  have hlcmDvd : Nat.lcm a b ∣ m := (Nat.lcm_dvd_iff).2 ⟨hma'.2, hmb'.2⟩
  have hmIcc := multiples_subset n a hma
  have hmIcc' := Finset.mem_Icc.mp hmIcc
  have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hmIcc'.1
  have hle := Nat.le_of_dvd hmpos hlcmDvd
  exact (not_lt_of_ge (hle.trans hmIcc'.2)) hlcm

lemma multiples_charge (n a : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ multiples n a, certificate (n / m) / (m : ℚ)) =
      certificateSum (n / a) / (a : ℚ) := by
  classical
  rw [certificateSum, Finset.sum_div]
  symm
  apply Finset.sum_bij (fun k _ => a * k)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [multiples, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · constructor
      · nlinarith
      · have := (Nat.le_div_iff_mul_le (by omega)).mp hk.2
        simpa [mul_comm] using this
    · exact dvd_mul_right a k
  · intro k hk l hl hkl
    exact Nat.eq_of_mul_eq_mul_left (by omega) hkl
  · intro m hm
    rw [multiples, Finset.mem_filter] at hm
    rcases hm.2 with ⟨k, rfl⟩
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_Icc] at hm ⊢
      constructor
      · have : 0 < k := by
          by_contra hk
          simp_all
        omega
      · rw [Nat.le_div_iff_mul_le (by omega)]
        simpa [mul_comm] using hm.1.2
    · rfl
  · intro k hk
    rw [Nat.div_div_eq_div_mul]
    push_cast
    field_simp

lemma certificate_nonneg_all (j : ℕ) : 0 ≤ certificate j := by
  rw [certificate_eq_support_sum]
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact_mod_cast certificate_nonneg_on_support hi
  · norm_num

lemma certificate_weight_nonneg (n m : ℕ) :
    0 ≤ certificate (n / m) / (m : ℚ) := by
  exact div_nonneg (certificate_nonneg_all _) (by positivity)

lemma reciprocalSumRat_le_certificateSum
    {n : ℕ} {A : Finset ℕ} (hA : PairwiseLCMExceeds n A) :
    reciprocalSumRat A ≤ certificateSum n := by
  classical
  by_cases hn : n = 0
  · subst n
    have hEmpty : A = ∅ := by
      ext a
      constructor
      · intro ha
        have := hA.1 a ha
        omega
      · intro ha
        simp at ha
    simp [hEmpty, reciprocalSumRat, certificateSum]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  calc
    reciprocalSumRat A ≤
        ∑ a ∈ A, certificateSum (n / a) / (a : ℚ) := by
      dsimp [reciprocalSumRat]
      apply Finset.sum_le_sum
      intro a ha
      have haBounds := hA.1 a ha
      have hq1 : 1 ≤ n / a := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        simpa using haBounds.2
      have hcert := certificateSum_lower (n / a) hq1
      have haQ : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
      exact div_le_div_of_nonneg_right hcert haQ.le
    _ = ∑ a ∈ A, ∑ m ∈ multiples n a,
          certificate (n / m) / (m : ℚ) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (multiples_charge n a (hA.1 a ha).1).symm
    _ = ∑ m ∈ A.biUnion (multiples n),
          certificate (n / m) / (m : ℚ) := by
      symm
      apply Finset.sum_biUnion
      intro a ha b hb hab
      exact multiples_disjoint (hA.2 a ha b hb hab)
    _ ≤ ∑ m ∈ Finset.Icc 1 n, certificate (n / m) / (m : ℚ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · rw [Finset.biUnion_subset_iff_forall_subset]
        intro a ha
        exact multiples_subset n a
      · intro m hm hnmem
        exact certificate_weight_nonneg n m
    _ = certificateSum n := rfl

def covered (n : ℕ) (A : Finset ℕ) : Finset ℕ := A.biUnion (multiples n)

lemma reciprocalSumRat_le_covered
    {n : ℕ} {A : Finset ℕ} (hA : PairwiseLCMExceeds n A) :
    reciprocalSumRat A ≤
      ∑ m ∈ covered n A, certificate (n / m) / (m : ℚ) := by
  classical
  dsimp [reciprocalSumRat, covered]
  calc
    (∑ a ∈ A, (1 : ℚ) / a) ≤
        ∑ a ∈ A, certificateSum (n / a) / (a : ℚ) := by
      apply Finset.sum_le_sum
      intro a ha
      have haBounds := hA.1 a ha
      have hq1 : 1 ≤ n / a := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        simpa using haBounds.2
      have hcert := certificateSum_lower (n / a) hq1
      exact div_le_div_of_nonneg_right hcert (by positivity)
    _ = ∑ a ∈ A, ∑ m ∈ multiples n a,
          certificate (n / m) / (m : ℚ) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (multiples_charge n a (hA.1 a ha).1).symm
    _ = ∑ m ∈ A.biUnion (multiples n),
          certificate (n / m) / (m : ℚ) := by
      symm
      apply Finset.sum_biUnion
      intro a ha b hb hab
      exact multiples_disjoint (hA.2 a ha b hb hab)

def exceptionPair : ℕ → ℕ × ℕ
  | 13 => (2, 3)
  | 19 => (3, 4)
  | 20 => (2, 9)
  | 31 => (3, 5)
  | 32 => (3, 5)
  | 61 => (4, 15)
  | 62 => (4, 15)
  | _ => (1, 1)

lemma exceptionPair_data : ∀ n ∈ certificateExceptions,
    let x := (exceptionPair n).1
    let y := (exceptionPair n).2
    x ∈ Finset.Icc 1 n ∧ y ∈ Finset.Icc 1 n ∧ Nat.Coprime x y ∧
      Nat.lcm x y ≤ n ∧
      certificateSum n - (31 : ℚ) / 30 ≤ certificate (n / x) / (x : ℚ) ∧
      certificateSum n - (31 : ℚ) / 30 ≤ certificate (n / y) / (y : ℚ) := by
  intro n hn
  rw [certificateExceptions] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [exceptionPair, certificateSum, certificate, sum_Icc_succ_top]

lemma one_mem_forces_singleton
    {n : ℕ} {A : Finset ℕ} (hA : PairwiseLCMExceeds n A) (h1 : 1 ∈ A) :
    A = {1} := by
  ext a
  simp only [Finset.mem_singleton]
  constructor
  · intro ha
    by_contra hne
    have hlcm := hA.2 1 h1 a ha (Ne.symm hne)
    norm_num [Nat.lcm_comm] at hlcm
    exact (not_lt_of_ge (hA.1 a ha).2) hlcm
  · rintro rfl
    exact h1

lemma exception_pair_not_both_covered
    {n : ℕ} {A : Finset ℕ} (hA : PairwiseLCMExceeds n A) (h1 : 1 ∉ A)
    {x y : ℕ} (hxpos : 0 < x) (hypos : 0 < y)
    (hc : Nat.Coprime x y) (hlxy : Nat.lcm x y ≤ n) :
    x ∉ covered n A ∨ y ∉ covered n A := by
  classical
  by_contra h
  push Not at h
  rw [covered] at h
  rcases Finset.mem_biUnion.mp h.1 with ⟨a, haA, hax⟩
  rcases Finset.mem_biUnion.mp h.2 with ⟨b, hbA, hby⟩
  have hax' := (Finset.mem_filter.mp hax).2
  have hby' := (Finset.mem_filter.mp hby).2
  by_cases hab : a = b
  · subst b
    have ha_gcd : a ∣ Nat.gcd x y := (Nat.dvd_gcd hax' hby')
    rw [hc.gcd_eq_one] at ha_gcd
    have : a = 1 := Nat.dvd_one.mp ha_gcd
    exact h1 (this ▸ haA)
  · have ha_lcmxy : a ∣ Nat.lcm x y := dvd_trans hax' (Nat.dvd_lcm_left x y)
    have hb_lcmxy : b ∣ Nat.lcm x y := dvd_trans hby' (Nat.dvd_lcm_right x y)
    have habDvd : Nat.lcm a b ∣ Nat.lcm x y := Nat.lcm_dvd ha_lcmxy hb_lcmxy
    have hpos : 0 < Nat.lcm x y := Nat.lcm_pos hxpos hypos
    have habLe : Nat.lcm a b ≤ n := (Nat.le_of_dvd hpos habDvd).trans hlxy
    exact (not_lt_of_ge habLe) (hA.2 a haA b hbA hab)

lemma covered_sum_le_sub_of_missing
    {n : ℕ} {A : Finset ℕ} {z : ℕ}
    (hzIcc : z ∈ Finset.Icc 1 n) (hz : z ∉ covered n A) :
    (∑ m ∈ covered n A, certificate (n / m) / (m : ℚ)) ≤
      certificateSum n - certificate (n / z) / (z : ℚ) := by
  have hsub : insert z (covered n A) ⊆ Finset.Icc 1 n := by
    intro m hm
    rw [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact hzIcc
    · rw [covered, Finset.mem_biUnion] at hm
      rcases hm with ⟨a, ha, hma⟩
      exact multiples_subset n a hma
  have hsum :
      (∑ m ∈ insert z (covered n A), certificate (n / m) / (m : ℚ)) ≤
        ∑ m ∈ Finset.Icc 1 n, certificate (n / m) / (m : ℚ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro m hm hnot
    exact certificate_weight_nonneg n m
  have hsum' : certificate (n / z) / (z : ℚ) +
        (∑ m ∈ covered n A, certificate (n / m) / (m : ℚ)) ≤ certificateSum n := by
    simpa [certificateSum, Finset.sum_insert hz] using hsum
  linarith

lemma reciprocalSumRat_le_on_exception
    {n : ℕ} {A : Finset ℕ} (hA : PairwiseLCMExceeds n A)
    (hnex : n ∈ certificateExceptions) :
    reciprocalSumRat A ≤ (31 : ℚ) / 30 := by
  classical
  by_cases h1 : 1 ∈ A
  · rw [one_mem_forces_singleton hA h1]
    norm_num [reciprocalSumRat]
  · let x := (exceptionPair n).1
    let y := (exceptionPair n).2
    have hd := exceptionPair_data n hnex
    dsimp only at hd
    have hmissing := exception_pair_not_both_covered hA h1
      (by have := (Finset.mem_Icc.mp hd.1).1; omega)
      (by have := (Finset.mem_Icc.mp hd.2.1).1; omega)
      hd.2.2.1 hd.2.2.2.1
    rcases hmissing with hx | hy
    · calc
        reciprocalSumRat A ≤
            ∑ m ∈ covered n A, certificate (n / m) / (m : ℚ) :=
          reciprocalSumRat_le_covered hA
        _ ≤ certificateSum n - certificate (n / x) / (x : ℚ) :=
          covered_sum_le_sub_of_missing hd.1 hx
        _ ≤ (31 : ℚ) / 30 := by linarith [hd.2.2.2.2.1]
    · calc
        reciprocalSumRat A ≤
            ∑ m ∈ covered n A, certificate (n / m) / (m : ℚ) :=
          reciprocalSumRat_le_covered hA
        _ ≤ certificateSum n - certificate (n / y) / (y : ℚ) :=
          covered_sum_le_sub_of_missing hd.2.1 hy
        _ ≤ (31 : ℚ) / 30 := by linarith [hd.2.2.2.2.2]

lemma reciprocalSumRat_le_of_not_exception
    {n : ℕ} {A : Finset ℕ} (hA : PairwiseLCMExceeds n A)
    (hnex : n ∉ certificateExceptions) :
    reciprocalSumRat A ≤ (31 : ℚ) / 30 := by
  by_cases hn : n = 0
  · subst n
    have hEmpty : A = ∅ := by
      ext a
      constructor
      · intro ha
        have := hA.1 a ha
        omega
      · intro ha
        simp at ha
    norm_num [hEmpty, reciprocalSumRat]
  exact (reciprocalSumRat_le_certificateSum hA).trans
    (certificateSum_upper n (Nat.one_le_iff_ne_zero.mpr hn) hnex)

/-- The sharp affirmative answer to the reciprocal-sum part of Problem 542. -/
theorem erdos542_reciprocal_bound
    {n : ℕ} {A : Finset ℕ} (hA : PairwiseLCMExceeds n A) :
    reciprocalSum A ≤ (31 : ℝ) / 30 := by
  have hrat : reciprocalSumRat A ≤ (31 : ℚ) / 30 := by
    by_cases hn : n ∈ certificateExceptions
    · exact reciprocalSumRat_le_on_exception hA hn
    · exact reciprocalSumRat_le_of_not_exception hA hn
  have hcast : reciprocalSum A = ((reciprocalSumRat A : ℚ) : ℝ) := by
    simp [reciprocalSum, reciprocalSumRat]
  rw [hcast]
  calc
    ((reciprocalSumRat A : ℚ) : ℝ) ≤ (((31 : ℚ) / 30 : ℚ) : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr hrat
    _ = (31 : ℝ) / 30 := by norm_num

/-- The set `{2,3,5}` at `n=5` attains the bound. -/
theorem erdos542_sharp_example :
    PairwiseLCMExceeds 5 {2, 3, 5} ∧
      reciprocalSum {2, 3, 5} = (31 : ℝ) / 30 := by
  constructor
  · norm_num [PairwiseLCMExceeds, Nat.lcm]
  · norm_num [reciprocalSum]

noncomputable def omegaPower (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else z ^ Ω n, by simp⟩

lemma omegaPower_apply {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    omegaPower z n = z ^ Ω n := by simp [omegaPower, hn]

lemma omegaPower_multiplicative (z : ℝ) : (omegaPower z).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [omegaPower]
  · intro m n hm hn hcop
    simp [omegaPower, hm, hn, mul_ne_zero hm hn,
      ArithmeticFunction.cardFactors_mul hm hn, pow_add]

noncomputable def omegaIncrement (z : ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * omegaPower z

lemma omegaIncrement_multiplicative (z : ℝ) : (omegaIncrement z).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast.mul (omegaPower_multiplicative z)

lemma omegaIncrement_mul_zeta (z : ℝ) :
    omegaIncrement z * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = omegaPower z := by
  calc
    omegaIncrement z * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
        omegaPower z * ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
      rw [omegaIncrement]
      ac_rfl
    _ = omegaPower z := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]

lemma omegaIncrement_prime_pow_succ (z : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    omegaIncrement z (p ^ (e + 1)) = (z - 1) * z ^ e := by
  have hsum (r : ℕ) :
      (∑ k ∈ Finset.range (r + 1), omegaIncrement z (p ^ k)) = z ^ r := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f (p ^ r))
      (omegaIncrement_mul_zeta z)
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp] at h
    rw [omegaPower_apply (pow_ne_zero r hp.ne_zero),
      ArithmeticFunction.cardFactors_apply_prime_pow hp] at h
    exact h
  have hnext := hsum (e + 1)
  have hprev := hsum e
  rw [Finset.sum_range_succ] at hnext
  calc
    omegaIncrement z (p ^ (e + 1)) = z ^ (e + 1) - z ^ e := by linarith
    _ = (z - 1) * z ^ e := by rw [pow_succ]; ring

lemma omegaIncrement_nonneg (z : ℝ) (hz : 1 ≤ z) (n : ℕ) :
    0 ≤ omegaIncrement z n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [(omegaIncrement_multiplicative z).multiplicative_factorization _ hn]
  apply Finset.prod_nonneg
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hePos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hePos)
  change 0 ≤ omegaIncrement z (p ^ n.factorization p)
  rw [he, omegaIncrement_prime_pow_succ z hpPrime e]
  positivity

lemma omegaPower_eq_sum_divisors (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    z ^ Ω n = ∑ d ∈ n.divisors, omegaIncrement z d := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (omegaIncrement_mul_zeta z)
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [omegaPower_apply hn] at h
  exact h.symm

lemma omega_weighted_sum_le_increment_recip (N : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (∑ m ∈ Finset.Icc 1 N, z ^ Ω m) ≤
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, omegaIncrement z d / (d : ℝ) := by
  classical
  calc
    (∑ m ∈ Finset.Icc 1 N, z ^ Ω m) =
        ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, omegaIncrement z d := by
      apply Finset.sum_congr rfl
      intro m hm
      exact omegaPower_eq_sum_divisors z (by
        have := (Finset.mem_Icc.mp hm).1
        omega)
    _ ≤ ∑ m ∈ Finset.Icc 1 N,
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ m), omegaIncrement z d := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hd' := Nat.mem_divisors.mp hd
        have hmpos : 0 < m := by omega
        exact ⟨⟨Nat.succ_le_iff.mpr (Nat.pos_of_mem_divisors hd),
          (Nat.le_of_dvd hmpos hd'.1).trans (Finset.mem_Icc.mp hm).2⟩, hd'.1⟩
      · intro d hd hnot
        exact omegaIncrement_nonneg z hz d
    _ = ∑ d ∈ Finset.Icc 1 N,
        (((Finset.Icc 1 N).filter fun m => d ∣ m).card : ℝ) * omegaIncrement z d := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / d) * omegaIncrement z d := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1
      have hcard := Erdos202.card_Icc_filter_dvd_le_div N d hdpos
      have hcardR : (((Finset.Icc 1 N).filter fun m => d ∣ m).card : ℝ) ≤
          (N : ℝ) / d := (Nat.cast_le.mpr hcard).trans Nat.cast_div_le
      exact mul_le_mul_of_nonneg_right hcardR (omegaIncrement_nonneg z hz d)
    _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, omegaIncrement z d / (d : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
      field_simp

noncomputable def incrementDiv (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else omegaIncrement z n / (n : ℝ), by simp⟩

lemma incrementDiv_apply {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    incrementDiv z n = omegaIncrement z n / (n : ℝ) := by simp [incrementDiv, hn]

lemma incrementDiv_multiplicative (z : ℝ) : (incrementDiv z).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [incrementDiv, omegaIncrement_multiplicative z |>.map_one]
  · intro m n hm hn hcop
    rw [incrementDiv_apply hm, incrementDiv_apply hn, incrementDiv_apply (mul_ne_zero hm hn),
      (omegaIncrement_multiplicative z).map_mul_of_coprime hcop]
    push_cast
    field_simp

lemma incrementDiv_prime_pow_succ (z : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    incrementDiv z (p ^ (e + 1)) =
      (z - 1) / (p : ℝ) * (z / (p : ℝ)) ^ e := by
  rw [incrementDiv_apply (pow_ne_zero _ hp.ne_zero), omegaIncrement_prime_pow_succ z hp]
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma incrementDiv_nonneg (z : ℝ) (hz : 1 ≤ z) (n : ℕ) : 0 ≤ incrementDiv z n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [incrementDiv_apply hn]
  exact div_nonneg (omegaIncrement_nonneg z hz n) (by positivity)

lemma increment_recip_le_factorial_divisors (N : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (∑ d ∈ Finset.Icc 1 N, omegaIncrement z d / (d : ℝ)) ≤
      ∑ d ∈ N.factorial.divisors, incrementDiv z d := by
  calc
    (∑ d ∈ Finset.Icc 1 N, omegaIncrement z d / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 N, incrementDiv z d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [incrementDiv_apply]
      exact Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1)
    _ ≤ ∑ d ∈ N.factorial.divisors, incrementDiv z d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        rw [Nat.mem_divisors]
        exact ⟨Nat.dvd_factorial
          (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1)
          (Finset.mem_Icc.mp hd).2,
          ne_of_gt (Nat.factorial_pos N)⟩
      · intro d hd hnot
        rw [incrementDiv_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
        exact div_nonneg (omegaIncrement_nonneg z hz d) (by positivity)

lemma factorial_divisor_sum_eq_euler (N : ℕ) (z : ℝ) :
    (∑ d ∈ N.factorial.divisors, incrementDiv z d) =
      ∏ p ∈ N.factorial.primeFactors,
        ∑ k ∈ Finset.range (N.factorial.factorization p + 1), incrementDiv z (p ^ k) := by
  let h := incrementDiv z * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  calc
    (∑ d ∈ N.factorial.divisors, incrementDiv z d) = h N.factorial := by
      change (∑ d ∈ N.factorial.divisors, incrementDiv z d) =
        (incrementDiv z * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) N.factorial
      exact ArithmeticFunction.coe_mul_zeta_apply.symm
    _ = ∏ p ∈ N.factorial.primeFactors, h (p ^ N.factorial.factorization p) := by
      rw [((incrementDiv_multiplicative z).mul
        ArithmeticFunction.isMultiplicative_zeta.natCast).multiplicative_factorization h
          (ne_of_gt (Nat.factorial_pos N))]
      rfl
    _ = ∏ p ∈ N.factorial.primeFactors,
          ∑ k ∈ Finset.range (N.factorial.factorization p + 1), incrementDiv z (p ^ k) := by
      apply Finset.prod_congr rfl
      intro p hp
      change (incrementDiv z * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
          (p ^ N.factorial.factorization p) = _
      rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow
        (Nat.prime_of_mem_primeFactors hp)]

lemma incrementDiv_euler_factor_le (z : ℝ) {p E : ℕ}
    (hz1 : 1 ≤ z) (hp : p.Prime) (hzp : z < p) :
    (∑ k ∈ Finset.range (E + 1), incrementDiv z (p ^ k)) ≤
      1 + (z - 1) / ((p : ℝ) - z) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ z / (p : ℝ) := div_nonneg (by linarith) hpR.le
  have hr1 : z / (p : ℝ) < 1 := (div_lt_one hpR).2 hzp
  rw [Finset.sum_range_succ']
  have hterms :
      (∑ k ∈ Finset.range E, incrementDiv z (p ^ (k + 1))) =
        (z - 1) / (p : ℝ) * ∑ k ∈ Finset.range E, (z / (p : ℝ)) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact incrementDiv_prime_pow_succ z hp k
  rw [hterms]
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := E) hr0 hr1
  simp only [Nat.Ico_zero_eq_range, pow_zero, one_div] at hgeom
  have hcoef : 0 ≤ (z - 1) / (p : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hgeom hcoef
  have hzero : incrementDiv z (p ^ 0) = 1 := by
    simpa using (incrementDiv_multiplicative z).map_one
  rw [hzero]
  calc
    (z - 1) / (p : ℝ) * ∑ k ∈ Finset.range E, (z / (p : ℝ)) ^ k + 1 ≤
        (z - 1) / (p : ℝ) * (1 - z / (p : ℝ))⁻¹ + 1 := by linarith
    _ = 1 + (z - 1) / ((p : ℝ) - z) := by
      field_simp
      ring

lemma small_euler_factor_le_two {p E : ℕ} (hp : p.Prime) :
    (∑ k ∈ Finset.range (E + 1), incrementDiv ((21 : ℝ) / 20) (p ^ k)) ≤ 2 := by
  have hb := incrementDiv_euler_factor_le ((21 : ℝ) / 20) (E := E)
    (by norm_num) hp (by
      have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : ((21 : ℝ) / 20 - 1) / ((p : ℝ) - 21 / 20) ≤ 1 := by
    apply (div_le_one (by linarith)).2
    linarith
  linarith

lemma large_euler_factor_le_exp {p E : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    (∑ k ∈ Finset.range (E + 1), incrementDiv ((21 : ℝ) / 20) (p ^ k)) ≤
      Real.exp ((11 : ℝ) / 200 / p) := by
  have hb := incrementDiv_euler_factor_le ((21 : ℝ) / 20) (E := E)
    (by norm_num) hp (by
      have hpR : (13 : ℝ) ≤ p := by exact_mod_cast hp13
      linarith)
  have hpR : (13 : ℝ) ≤ p := by exact_mod_cast hp13
  have hfrac : (((21 : ℝ) / 20 - 1) / ((p : ℝ) - 21 / 20)) ≤
      (11 : ℝ) / 200 / p := by
    have hpPos : (0 : ℝ) < p := by positivity
    have hden : (0 : ℝ) < (p : ℝ) - 21 / 20 := by linarith
    rw [div_le_div_iff₀ hden hpPos]
    norm_num
    nlinarith
  exact hb.trans (by linarith [hfrac, Real.add_one_le_exp ((11 : ℝ) / 200 / p)])

lemma factorial_euler_product_bound (N : ℕ) :
    (∏ p ∈ N.factorial.primeFactors,
        ∑ k ∈ Finset.range (N.factorial.factorization p + 1),
          incrementDiv ((21 : ℝ) / 20) (p ^ k)) ≤
      32 * Real.exp ((11 : ℝ) / 200 *
        ∑ p ∈ N.factorial.primeFactors, (1 : ℝ) / p) := by
  let P := N.factorial.primeFactors
  let f : ℕ → ℝ := fun p =>
    ∑ k ∈ Finset.range (N.factorial.factorization p + 1),
      incrementDiv ((21 : ℝ) / 20) (p ^ k)
  have hsplit :
      (∏ p ∈ P, f p) = (∏ p ∈ P.filter (fun p => p < 13), f p) *
        ∏ p ∈ P.filter (fun p => ¬p < 13), f p := by
    exact (Finset.prod_filter_mul_prod_filter_not P (fun p => p < 13) f).symm
  have hf0 (p : ℕ) : 0 ≤ f p := by
    dsimp [f]
    apply Finset.sum_nonneg
    intro k hk
    exact incrementDiv_nonneg ((21 : ℝ) / 20) (by norm_num) _
  rw [hsplit]
  have hsmall : (∏ p ∈ P.filter (fun p => p < 13), f p) ≤ 32 := by
    calc
      (∏ p ∈ P.filter (fun p => p < 13), f p) ≤
          ∏ p ∈ P.filter (fun p => p < 13), (2 : ℝ) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact hf0 p
        · intro p hp
          exact small_euler_factor_le_two (Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.mp hp).1)
      _ = 2 ^ (P.filter (fun p => p < 13)).card := by simp
      _ ≤ 2 ^ 5 := by
        have hsub : P.filter (fun p => p < 13) ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hpPrime := Nat.prime_of_mem_primeFactors hp'.1
          have hp2 := hpPrime.two_le
          have hple : p ≤ 12 := by omega
          interval_cases p <;> norm_num at hpPrime
          all_goals simp
        have hc := Finset.card_le_card hsub
        norm_num at hc
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc
      _ = 32 := by norm_num
  have hlarge : (∏ p ∈ P.filter (fun p => ¬p < 13), f p) ≤
      Real.exp ((11 : ℝ) / 200 * ∑ p ∈ P, (1 : ℝ) / p) := by
    calc
      (∏ p ∈ P.filter (fun p => ¬p < 13), f p) ≤
          ∏ p ∈ P.filter (fun p => ¬p < 13),
            Real.exp ((11 : ℝ) / 200 / p) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact hf0 p
        · intro p hp
          have hpnot := (Finset.mem_filter.mp hp).2
          exact large_euler_factor_le_exp
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) (by omega)
      _ = Real.exp (∑ p ∈ P.filter (fun p => ¬p < 13),
            (11 : ℝ) / 200 / p) := by rw [← Real.exp_sum]
      _ ≤ Real.exp ((11 : ℝ) / 200 * ∑ p ∈ P, (1 : ℝ) / p) := by
        apply Real.exp_le_exp.mpr
        calc
          (∑ p ∈ P.filter (fun p => ¬p < 13), (11 : ℝ) / 200 / p) ≤
              ∑ p ∈ P, (11 : ℝ) / 200 / p := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro p hp hnot
            have hpPrime := Nat.prime_of_mem_primeFactors hp
            exact div_nonneg (by norm_num) (by exact_mod_cast hpPrime.pos.le)
          _ = (11 : ℝ) / 200 * ∑ p ∈ P, (1 : ℝ) / p := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            ring
  have hnonnegLarge : 0 ≤ ∏ p ∈ P.filter (fun p => ¬p < 13), f p := by
    apply Finset.prod_nonneg
    intro p hp
    exact hf0 p
  exact (mul_le_mul hsmall hlarge hnonnegLarge (by norm_num)).trans_eq (by ring)

lemma factorial_prime_reciprocal_mertens :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ N.factorial.primeFactors, (1 : ℝ) / p) ≤
        Real.log (Real.log (N : ℝ)) + C := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨C, ?_⟩
  intro N hN
  have hM := hC (N : ℝ) (by exact_mod_cast hN)
  have hsub : N.factorial.primeFactors ⊆
      (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    rw [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · constructor
      · exact hpPrime.pos
      · rw [Nat.floor_natCast]
        exact (hpPrime.dvd_factorial).mp (Nat.dvd_of_mem_primeFactors hp)
    · exact hpPrime
  have hsum : (∑ p ∈ N.factorial.primeFactors, (1 : ℝ) / p) ≤
      ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hnot
    have hpPrime := (Finset.mem_filter.mp hp).2
    exact div_nonneg zero_le_one (by exact_mod_cast hpPrime.pos.le)
  linarith [abs_le.mp hM |>.2]

theorem omega_weighted_sum_bound :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      (∑ m ∈ Finset.Icc 1 N, ((21 : ℝ) / 20) ^ Ω m) ≤
        32 * (N : ℝ) * Real.exp ((11 : ℝ) / 200 *
          (Real.log (Real.log (N : ℝ)) + C)) := by
  obtain ⟨C, hC⟩ := factorial_prime_reciprocal_mertens
  refine ⟨C, ?_⟩
  intro N hN
  calc
    (∑ m ∈ Finset.Icc 1 N, ((21 : ℝ) / 20) ^ Ω m) ≤
        (N : ℝ) * ∑ d ∈ Finset.Icc 1 N,
          omegaIncrement ((21 : ℝ) / 20) d / (d : ℝ) :=
      omega_weighted_sum_le_increment_recip N _ (by norm_num)
    _ ≤ (N : ℝ) * ∑ d ∈ N.factorial.divisors,
          incrementDiv ((21 : ℝ) / 20) d := by
      gcongr
      exact increment_recip_le_factorial_divisors N _ (by norm_num)
    _ = (N : ℝ) * ∏ p ∈ N.factorial.primeFactors,
          ∑ k ∈ Finset.range (N.factorial.factorization p + 1),
            incrementDiv ((21 : ℝ) / 20) (p ^ k) := by
      rw [factorial_divisor_sum_eq_euler]
    _ ≤ (N : ℝ) * (32 * Real.exp ((11 : ℝ) / 200 *
          ∑ p ∈ N.factorial.primeFactors, (1 : ℝ) / p)) := by
      gcongr
      exact factorial_euler_product_bound N
    _ ≤ (N : ℝ) * (32 * Real.exp ((11 : ℝ) / 200 *
          (Real.log (Real.log (N : ℝ)) + C))) := by
      gcongr
      exact hC N hN
    _ = 32 * (N : ℝ) * Real.exp ((11 : ℝ) / 200 *
          (Real.log (Real.log (N : ℝ)) + C)) := by ring

def thresholdSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun r => n < r * r.minFac

def minimalThresholdSet (n : ℕ) : Finset ℕ :=
  (thresholdSet n).filter fun a =>
    ∀ c ∈ thresholdSet n, c ∣ a → a ∣ c

lemma threshold_minimal_cover {n r : ℕ} (hr : r ∈ thresholdSet n) :
    ∃ a ∈ minimalThresholdSet n, a ∣ r := by
  classical
  let D := (thresholdSet n).filter fun c => c ∣ r
  have hD : D.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩⟩
  let a := D.min' hD
  have haD : a ∈ D := Finset.min'_mem D hD
  have haParts := Finset.mem_filter.mp haD
  refine ⟨a, ?_, haParts.2⟩
  rw [minimalThresholdSet, Finset.mem_filter]
  refine ⟨haParts.1, ?_⟩
  intro c hc hca
  have hcr : c ∣ r := dvd_trans hca haParts.2
  have hcD : c ∈ D := Finset.mem_filter.mpr ⟨hc, hcr⟩
  have hac : a ≤ c := Finset.min'_le D c hcD
  have hcpos : 0 < c := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
    omega
  have hapos : 0 < a := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp haParts.1).1).1
    omega
  have hcaLe : c ≤ a := Nat.le_of_dvd hapos hca
  exact (Nat.le_antisymm hcaLe hac) ▸ dvd_rfl

lemma minimalThreshold_antichain {n a b : ℕ}
    (ha : a ∈ minimalThresholdSet n) (hb : b ∈ minimalThresholdSet n)
    (hab : a ≠ b) : ¬a ∣ b := by
  intro hdvd
  have hbparts := Finset.mem_filter.mp hb
  have haparts := Finset.mem_filter.mp ha
  have hba := hbparts.2 a haparts.1 hdvd
  exact hab (Nat.dvd_antisymm hdvd hba)

lemma minimalThreshold_lcm_gt_of_lt {n a b : ℕ}
    (ha : a ∈ minimalThresholdSet n) (hb : b ∈ minimalThresholdSet n)
    (hab : a < b) : n < Nat.lcm a b := by
  have haT := (Finset.mem_filter.mp ha).1
  have hbT := (Finset.mem_filter.mp hb).1
  have haIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp haT).1
  have hbIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hbT).1
  have hapos : 0 < a := by omega
  have hbpos : 0 < b := by omega
  let g := Nat.gcd a b
  let q₁ := a / g
  let q₂ := b / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b hapos
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have haeq : g * q₁ = a := by
    dsimp [q₁]
    simpa [mul_comm] using Nat.div_mul_cancel hga
  have hbeq : g * q₂ = b := by
    dsimp [q₂]
    simpa [mul_comm] using Nat.div_mul_cancel hgb
  have hq_lt : q₁ < q₂ := by
    rw [← (Nat.mul_lt_mul_left hgpos)]
    simpa [haeq, hbeq] using hab
  have hq1ne : q₁ ≠ 1 := by
    intro hq
    rw [hq, mul_one] at haeq
    have hag : a = g := haeq.symm
    have habDvd : a ∣ b := hag ▸ hgb
    exact minimalThreshold_antichain ha hb (ne_of_lt hab) habDvd
  have hq1two : 2 ≤ q₁ := by
    have hqpos : 0 < q₁ := by
      have : 0 < g * q₁ := haeq.symm ▸ hapos
      exact Nat.pos_of_mul_pos_left this
    omega
  have hq1dvd : q₁ ∣ a := ⟨g, by simpa [mul_comm] using haeq.symm⟩
  have hmin : a.minFac ≤ q₁ := Nat.minFac_le_of_dvd hq1two hq1dvd
  have hlcmEq : Nat.lcm a b = g * q₁ * q₂ := by
    have hprod := Nat.gcd_mul_lcm a b
    have hcancel : Nat.lcm a b = g * q₁ * q₂ := by
      apply Nat.eq_of_mul_eq_mul_left hgpos
      calc
        g * Nat.lcm a b = a * b := hprod
        _ = (g * q₁) * (g * q₂) := by rw [haeq, hbeq]
        _ = g * (g * q₁ * q₂) := by ring
    exact hcancel
  have haThresh : n < a * a.minFac := (Finset.mem_filter.mp haT).2
  calc
    n < a * a.minFac := haThresh
    _ ≤ a * q₁ := Nat.mul_le_mul_left a hmin
    _ < a * q₂ := (Nat.mul_lt_mul_left hapos).2 hq_lt
    _ = Nat.lcm a b := by rw [hlcmEq, ← haeq]

lemma minimalThreshold_admissible (n : ℕ) :
    PairwiseLCMExceeds n (minimalThresholdSet n) := by
  constructor
  · intro a ha
    have haT := (Finset.mem_filter.mp ha).1
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp haT).1
  · intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact minimalThreshold_lcm_gt_of_lt ha hb hlt
    · rw [Nat.lcm_comm]
      exact minimalThreshold_lcm_gt_of_lt hb ha hgt

lemma uncovered_not_threshold {n b : ℕ}
    (hb : b ∈ uncovered n (minimalThresholdSet n)) : b ∉ thresholdSet n := by
  intro hbT
  obtain ⟨a, ha, hab⟩ := threshold_minimal_cover hbT
  have hb' := Finset.mem_filter.mp hb
  exact hb'.2 a ha hab

lemma uncovered_power_bound {n b : ℕ}
    (hb : b ∈ uncovered n (minimalThresholdSet n)) :
    b ^ (2 ^ Ω b) ≤ n ^ (2 ^ Ω b - 1) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
      have hbParts := Finset.mem_filter.mp hb
      have hbIcc := Finset.mem_Icc.mp hbParts.1
      by_cases hb1 : b = 1
      · subst b
        simp
      · have hbgt : 1 < b := by omega
        let p := b.minFac
        let c := b / p
        have hpPrime : p.Prime := Nat.minFac_prime hb1
        have hp2 : 2 ≤ p := hpPrime.two_le
        have hpdvd : p ∣ b := Nat.minFac_dvd b
        have hceq : c * p = b := by
          dsimp [c]
          exact Nat.div_mul_cancel hpdvd
        have hcpos : 0 < c := by
          dsimp [c]
          exact Nat.div_pos (Nat.minFac_le (by omega)) hpPrime.pos
        have hclt : c < b := by
          dsimp [c]
          exact Nat.div_lt_self (by omega) (by omega)
        have hcIcc : c ∈ Finset.Icc 1 n := by
          rw [Finset.mem_Icc]
          exact ⟨hcpos, (Nat.le_of_dvd (by omega) ⟨p, hceq.symm⟩).trans hbIcc.2⟩
        have hcUncovered : c ∈ uncovered n (minimalThresholdSet n) := by
          rw [uncovered, Finset.mem_filter]
          refine ⟨hcIcc, ?_⟩
          intro a ha hac
          exact hbParts.2 a ha (dvd_trans hac ⟨p, hceq.symm⟩)
        have hOmega : Ω b = Ω c + 1 := by
          rw [← hceq, ArithmeticFunction.cardFactors_mul (ne_of_gt hcpos) hpPrime.ne_zero,
            ArithmeticFunction.cardFactors_apply_prime hpPrime]
        have hnotT := uncovered_not_threshold hb
        have hbp : b * p ≤ n := by
          rw [thresholdSet, Finset.mem_filter] at hnotT
          push Not at hnotT
          exact hnotT hbParts.1
        have hbSq : b ^ 2 ≤ n * c := by
          have hmul := Nat.mul_le_mul_left c hbp
          calc
            b ^ 2 = c * (b * p) := by rw [pow_two, ← hceq]; ring
            _ ≤ c * n := hmul
            _ = n * c := by ring
        have hIH := ih c hclt hcUncovered
        rw [hOmega]
        let E := 2 ^ Ω c
        have hpow := Nat.pow_le_pow_left hbSq E
        have hmulIH := Nat.mul_le_mul_left (n ^ E) hIH
        dsimp [E] at hpow hmulIH ⊢
        calc
          b ^ (2 ^ (Ω c + 1)) = (b ^ 2) ^ (2 ^ Ω c) := by
            rw [← pow_mul]
            congr 1
            rw [pow_succ]
            omega
          _ ≤ (n * c) ^ (2 ^ Ω c) := hpow
          _ = n ^ (2 ^ Ω c) * c ^ (2 ^ Ω c) := by rw [mul_pow]
          _ ≤ n ^ (2 ^ Ω c) * n ^ (2 ^ Ω c - 1) := hmulIH
          _ = n ^ (2 ^ (Ω c + 1) - 1) := by
            rw [← pow_add, pow_succ]
            congr 1
            have hpos : 0 < 2 ^ Ω c := pow_pos (by omega) _
            have : 1 ≤ 2 ^ Ω c := by omega
            omega

/-! ### The explicit sparse subsequence -/

/-- The exponent used for the ambient interval at stage `t`. -/
def constructionExponent (t : ℕ) : ℕ := 2 ^ (6 * t)

/-- The ambient endpoint at stage `t`. -/
def constructionAmbient (t : ℕ) : ℕ := 2 ^ constructionExponent t

/-- The minimal-threshold family at stage `t`. -/
def constructionFamily (t : ℕ) : Finset ℕ :=
  minimalThresholdSet (constructionAmbient t)

lemma constructionFamily_admissible (t : ℕ) :
    PairwiseLCMExceeds (constructionAmbient t) (constructionFamily t) := by
  exact minimalThreshold_admissible _

lemma pow_two_le_constructionExponent {t e : ℕ} (he : e ≤ 5 * t) :
    2 ^ t * 2 ^ e ≤ constructionExponent t := by
  calc
    2 ^ t * 2 ^ e ≤ 2 ^ t * 2 ^ (5 * t) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)
    _ = constructionExponent t := by
      rw [← pow_add]
      simp only [constructionExponent]
      congr 1
      omega

lemma lowOmega_uncovered_le {t b : ℕ}
    (hb : b ∈ uncovered (constructionAmbient t) (constructionFamily t))
    (hΩ : Ω b ≤ 5 * t) :
    b ≤ 2 ^ (constructionExponent t - 2 ^ t) := by
  have hpow := uncovered_power_bound hb
  let E := 2 ^ Ω b
  let R := constructionExponent t
  let D := 2 ^ t
  have hEpos : 0 < E := by positivity
  have hDE : D * E ≤ R := by
    exact pow_two_le_constructionExponent hΩ
  have hDR : D ≤ R := le_trans (Nat.le_mul_of_pos_right D (by positivity)) hDE
  have hexp : R * (E - 1) ≤ (R - D) * E := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_mul]
    simpa using Nat.sub_le_sub_left hDE (R * E)
  have htarget : b ^ E ≤ (2 ^ (R - D)) ^ E := by
    calc
      b ^ E ≤ (2 ^ R) ^ (E - 1) := by
        simpa [constructionAmbient, R, E] using hpow
      _ = 2 ^ (R * (E - 1)) := by rw [pow_mul]
      _ ≤ 2 ^ ((R - D) * E) := Nat.pow_le_pow_right (by omega) hexp
      _ = (2 ^ (R - D)) ^ E := by rw [pow_mul]
  simpa [D, R] using (Nat.pow_le_pow_iff_left hEpos.ne').mp htarget

def highOmegaUpTo (N K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => K < Ω m

lemma uncovered_card_le_low_add_high (t : ℕ) :
    (uncovered (constructionAmbient t) (constructionFamily t)).card ≤
      2 ^ (constructionExponent t - 2 ^ t) +
        (highOmegaUpTo (constructionAmbient t) (5 * t)).card := by
  let B := 2 ^ (constructionExponent t - 2 ^ t)
  let H := highOmegaUpTo (constructionAmbient t) (5 * t)
  have hsub : uncovered (constructionAmbient t) (constructionFamily t) ⊆
      Finset.Icc 1 B ∪ H := by
    intro b hb
    by_cases hΩ : Ω b ≤ 5 * t
    · rw [Finset.mem_union]
      exact Or.inl (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1,
          lowOmega_uncovered_le hb hΩ⟩)
    · rw [Finset.mem_union]
      exact Or.inr (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hb).1, Nat.lt_of_not_ge hΩ⟩)
  calc
    (uncovered (constructionAmbient t) (constructionFamily t)).card ≤
        (Finset.Icc 1 B ∪ H).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 B).card + H.card := Finset.card_union_le _ _
    _ = B + H.card := by simp [B]

lemma highOmega_card_weight_le (N K : ℕ) :
    ((highOmegaUpTo N K).card : ℝ) * ((21 : ℝ) / 20) ^ (K + 1) ≤
      ∑ m ∈ Finset.Icc 1 N, ((21 : ℝ) / 20) ^ Ω m := by
  calc
    ((highOmegaUpTo N K).card : ℝ) * ((21 : ℝ) / 20) ^ (K + 1) =
        ∑ m ∈ highOmegaUpTo N K, ((21 : ℝ) / 20) ^ (K + 1) := by simp
    _ ≤ ∑ m ∈ highOmegaUpTo N K, ((21 : ℝ) / 20) ^ Ω m := by
      apply Finset.sum_le_sum
      intro m hm
      exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hm).2
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ((21 : ℝ) / 20) ^ Ω m := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro m hm hnot
      positivity

lemma log_log_constructionAmbient_le (t : ℕ) :
    Real.log (Real.log (constructionAmbient t : ℝ)) ≤
      (21 : ℝ) / 5 * t := by
  have hRpos : (0 : ℝ) < constructionExponent t := by
    exact_mod_cast (show 0 < constructionExponent t by
      simp [constructionExponent])
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hloglog2 : Real.log (Real.log (2 : ℝ)) ≤ 0 :=
    Real.log_nonpos hlog2pos.le (by
      linarith [Real.log_two_lt_d9])
  have hmain : ((6 * t : ℕ) : ℝ) * Real.log (2 : ℝ) ≤
      (21 : ℝ) / 5 * t := by
    push_cast
    have ht : (0 : ℝ) ≤ t := by positivity
    nlinarith [Real.log_two_lt_d9]
  rw [constructionAmbient, Nat.cast_pow, Real.log_pow,
    Real.log_mul hRpos.ne' (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  have hRlog : Real.log (constructionExponent t : ℝ) =
      ((6 * t : ℕ) : ℝ) * Real.log (2 : ℝ) := by
    rw [constructionExponent, Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hRlog]
  linarith

lemma highOmega_density_le_geometric (C : ℝ)
    (hC : ∀ N : ℕ, 2 ≤ N →
      (∑ m ∈ Finset.Icc 1 N, ((21 : ℝ) / 20) ^ Ω m) ≤
        32 * (N : ℝ) * Real.exp ((11 : ℝ) / 200 *
          (Real.log (Real.log (N : ℝ)) + C))) (t : ℕ) :
    ((highOmegaUpTo (constructionAmbient t) (5 * t)).card : ℝ) /
        constructionAmbient t ≤
      (32 * Real.exp ((11 : ℝ) / 200 * C)) *
        (Real.exp (-(149 : ℝ) / 21000)) ^ t := by
  let N := constructionAmbient t
  let K := 5 * t + 1
  let z : ℝ := 21 / 20
  let A : ℝ := (11 : ℝ) / 200 * (Real.log (Real.log (N : ℝ)) + C)
  have hN2 : 2 ≤ N := by
    dsimp [N, constructionAmbient, constructionExponent]
    exact Nat.one_lt_pow (by positivity) (by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hN2)
  have hzpos : 0 < z := by norm_num [z]
  have hzpowpos : 0 < z ^ K := pow_pos hzpos _
  have hweighted := hC N hN2
  have hmark := highOmega_card_weight_le N (5 * t)
  have hcardWeighted :
      ((highOmegaUpTo N (5 * t)).card : ℝ) * z ^ K ≤
        32 * (N : ℝ) * Real.exp A := by
    exact hmark.trans (by simpa [z, K, A] using hweighted)
  have hraw :
      ((highOmegaUpTo N (5 * t)).card : ℝ) / (N : ℝ) ≤
        32 * Real.exp A / z ^ K := by
    apply (div_le_iff₀ hNpos).2
    calc
      ((highOmegaUpTo N (5 * t)).card : ℝ) ≤
          (32 * (N : ℝ) * Real.exp A) / z ^ K :=
        (le_div_iff₀ hzpowpos).2 hcardWeighted
      _ = (32 * Real.exp A / z ^ K) * (N : ℝ) := by ring
  have hlogz : (1 : ℝ) / 21 ≤ Real.log z := by
    dsimp [z]
    convert Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 21 / 20 by norm_num) using 1
    all_goals norm_num
  have hAexp :
      A - (K : ℝ) * Real.log z ≤
        -(149 : ℝ) / 21000 * t + (11 : ℝ) / 200 * C := by
    have hloglog := log_log_constructionAmbient_le t
    have ht : (0 : ℝ) ≤ t := by positivity
    dsimp [A, K, N]
    push_cast
    nlinarith
  calc
    ((highOmegaUpTo (constructionAmbient t) (5 * t)).card : ℝ) /
        constructionAmbient t ≤ 32 * Real.exp A / z ^ K := by
      simpa [N] using hraw
    _ = 32 * Real.exp (A - (K : ℝ) * Real.log z) := by
      rw [Real.exp_sub]
      have hzexp : Real.exp ((K : ℝ) * Real.log z) = z ^ K := by
        rw [Real.exp_nat_mul, Real.exp_log hzpos]
      rw [hzexp]
      ring
    _ ≤ 32 * Real.exp (-(149 : ℝ) / 21000 * t + (11 : ℝ) / 200 * C) := by
      gcongr
    _ = (32 * Real.exp ((11 : ℝ) / 200 * C)) *
        (Real.exp (-(149 : ℝ) / 21000)) ^ t := by
      rw [Real.exp_add]
      have hexp : Real.exp (-(149 : ℝ) / 21000 * (t : ℝ)) =
          (Real.exp (-(149 : ℝ) / 21000)) ^ t := by
        rw [mul_comm, Real.exp_nat_mul]
      rw [hexp]
      ring

lemma self_le_two_pow (t : ℕ) : t ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
      omega

lemma lowPart_density_le_geometric (t : ℕ) :
    ((2 ^ (constructionExponent t - 2 ^ t) : ℕ) : ℝ) /
        constructionAmbient t ≤ ((1 : ℝ) / 2) ^ t := by
  let R := constructionExponent t
  let D := 2 ^ t
  have hDR : D ≤ R := by
    dsimp [D, R, constructionExponent]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hR : R - D + D = R := Nat.sub_add_cancel hDR
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have heq : ((2 : ℝ) ^ (R - D)) / (2 : ℝ) ^ R = ((1 : ℝ) / 2) ^ D := by
    have hden : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - D) * (2 : ℝ) ^ D := by
      rw [← pow_add, hR]
    rw [hden, div_pow]
    field_simp
    simp
  calc
    ((2 ^ (constructionExponent t - 2 ^ t) : ℕ) : ℝ) /
        constructionAmbient t = ((1 : ℝ) / 2) ^ D := by
      simpa [constructionAmbient, R, D] using heq
    _ ≤ ((1 : ℝ) / 2) ^ t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (self_le_two_pow t)

lemma uncovered_density_le_geometric (C : ℝ)
    (hC : ∀ N : ℕ, 2 ≤ N →
      (∑ m ∈ Finset.Icc 1 N, ((21 : ℝ) / 20) ^ Ω m) ≤
        32 * (N : ℝ) * Real.exp ((11 : ℝ) / 200 *
          (Real.log (Real.log (N : ℝ)) + C))) (t : ℕ) :
    ((uncovered (constructionAmbient t) (constructionFamily t)).card : ℝ) /
        constructionAmbient t ≤
      ((1 : ℝ) / 2) ^ t +
        (32 * Real.exp ((11 : ℝ) / 200 * C)) *
          (Real.exp (-(149 : ℝ) / 21000)) ^ t := by
  have hcard := uncovered_card_le_low_add_high t
  have hcast :
      ((uncovered (constructionAmbient t) (constructionFamily t)).card : ℝ) ≤
        (2 ^ (constructionExponent t - 2 ^ t) : ℕ) +
          ((highOmegaUpTo (constructionAmbient t) (5 * t)).card : ℝ) := by
    exact_mod_cast hcard
  have hNpos : (0 : ℝ) < constructionAmbient t := by
    exact_mod_cast (show 0 < constructionAmbient t by
      simp [constructionAmbient])
  calc
    ((uncovered (constructionAmbient t) (constructionFamily t)).card : ℝ) /
        constructionAmbient t ≤
      (((2 ^ (constructionExponent t - 2 ^ t) : ℕ) : ℝ) +
        (highOmegaUpTo (constructionAmbient t) (5 * t)).card) /
          constructionAmbient t := (div_le_div_iff_of_pos_right hNpos).2 hcast
    _ = (((2 ^ (constructionExponent t - 2 ^ t) : ℕ) : ℝ) /
          constructionAmbient t) +
        (((highOmegaUpTo (constructionAmbient t) (5 * t)).card : ℝ) /
          constructionAmbient t) := by rw [add_div]
    _ ≤ ((1 : ℝ) / 2) ^ t +
        (32 * Real.exp ((11 : ℝ) / 200 * C)) *
          (Real.exp (-(149 : ℝ) / 21000)) ^ t := by
      gcongr
      · exact lowPart_density_le_geometric t
      · exact highOmega_density_le_geometric C hC t

/-- Along the explicit Schinzel--Szekeres subsequence, the proportion of integers
not dividing a selected member tends to zero. -/
theorem erdos542_uncovered_density_tendsto_zero :
    Filter.Tendsto
      (fun t : ℕ =>
        ((uncovered (constructionAmbient t) (constructionFamily t)).card : ℝ) /
          constructionAmbient t)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := omega_weighted_sum_bound
  let B : ℝ := 32 * Real.exp ((11 : ℝ) / 200 * C)
  let q : ℝ := Real.exp (-(149 : ℝ) / 21000)
  have hhalf : Filter.Tendsto (fun t : ℕ => ((1 : ℝ) / 2) ^ t)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hq0 : 0 ≤ q := Real.exp_pos _ |>.le
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    norm_num
  have hq : Filter.Tendsto (fun t : ℕ => q ^ t)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hmajorant : Filter.Tendsto
      (fun t : ℕ => ((1 : ℝ) / 2) ^ t + B * q ^ t)
      Filter.atTop (nhds 0) := by
    simpa using hhalf.add (hq.const_mul B)
  refine squeeze_zero (g := fun t : ℕ => ((1 : ℝ) / 2) ^ t + B * q ^ t) ?_ ?_ hmajorant
  · intro t
    positivity
  · intro t
    simpa only [B, q] using uncovered_density_le_geometric C hC t

lemma covered_union_uncovered (n : ℕ) (A : Finset ℕ) :
    covered n A ∪ uncovered n A = Finset.Icc 1 n := by
  classical
  ext m
  simp only [covered, uncovered, multiples, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro (⟨a, ha, hmn, hdiv⟩ | ⟨hmn, _⟩)
    · exact hmn
    · exact hmn
  · intro hmn
    by_cases h : ∃ a ∈ A, a ∣ m
    · obtain ⟨a, ha, ham⟩ := h
      exact Or.inl ⟨a, ha, hmn, ham⟩
    · exact Or.inr ⟨hmn, by simpa only [not_exists, not_and] using h⟩

lemma covered_card_le_reciprocal (n : ℕ) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 1 ≤ a) :
    ((covered n A).card : ℝ) ≤ (n : ℝ) * reciprocalSum A := by
  classical
  calc
    ((covered n A).card : ℝ) ≤
        ∑ a ∈ A, ((multiples n a).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := A) (t := multiples n))
    _ ≤ ∑ a ∈ A, (n : ℝ) / a := by
      apply Finset.sum_le_sum
      intro a ha
      have ha0 : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (hpos a ha)
      have hc := Erdos202.card_Icc_filter_dvd_le_div n a ha0
      calc
        ((multiples n a).card : ℝ) ≤ (n / a : ℕ) := by
          exact_mod_cast hc
        _ ≤ (n : ℝ) / a := Nat.cast_div_le
    _ = (n : ℝ) * reciprocalSum A := by
      rw [reciprocalSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring

lemma reciprocalSum_lower_of_uncovered {n : ℕ} {A : Finset ℕ}
    (hn : 1 ≤ n) (hA : PairwiseLCMExceeds n A) :
    1 - ((uncovered n A).card : ℝ) / n ≤ reciprocalSum A := by
  have hunion := congrArg Finset.card (covered_union_uncovered n A)
  have hcardUnion := Finset.card_union_le (covered n A) (uncovered n A)
  have hcoverNat : n ≤ (covered n A).card + (uncovered n A).card := by
    have hIcc : (Finset.Icc 1 n).card = n := by simp
    omega
  have hcoverReal : (n : ℝ) ≤
      ((covered n A).card : ℝ) + (uncovered n A).card := by
    exact_mod_cast hcoverNat
  have hcovered := covered_card_le_reciprocal n A (fun a ha => (hA.1 a ha).1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  calc
    1 - ((uncovered n A).card : ℝ) / n =
        ((n : ℝ) - (uncovered n A).card) / n := by field_simp
    _ ≤ reciprocalSum A := by
      apply (div_le_iff₀ hnR).2
      calc
        (n : ℝ) - (uncovered n A).card ≤ (covered n A).card := by linarith
        _ ≤ reciprocalSum A * (n : ℝ) := by simpa [mul_comm] using hcovered

/-- The same examples have reciprocal sum arbitrarily close to `1` from below. -/
theorem erdos542_construction_reciprocal_eventually
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in Filter.atTop,
      1 - ε < reciprocalSum (constructionFamily t) := by
  have hd := (tendsto_order.1 erdos542_uncovered_density_tendsto_zero).2 (0 + ε) (by simpa)
  filter_upwards [hd] with t ht
  have hlower := reciprocalSum_lower_of_uncovered
    (n := constructionAmbient t) (A := constructionFamily t)
    (Nat.one_le_pow _ _ (by omega)) (constructionFamily_admissible t)
  linarith

/-- A precise formalization of the failed `\gg n` assertion in Problem 542. -/
def HasUniformLinearUncoveredLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ A : Finset ℕ,
    PairwiseLCMExceeds n A → c * n ≤ ((uncovered n A).card : ℝ)

/-- The second question in Problem 542 has a negative answer. -/
theorem erdos542_no_uniform_linear_uncovered_bound :
    ¬HasUniformLinearUncoveredLowerBound := by
  rintro ⟨c, hc, hbound⟩
  have hd := (tendsto_order.1 erdos542_uncovered_density_tendsto_zero).2 c hc
  obtain ⟨t, ht⟩ := hd.exists
  have hlin := hbound (constructionAmbient t) (constructionFamily t)
    (constructionFamily_admissible t)
  have hNpos : (0 : ℝ) < constructionAmbient t := by
    exact_mod_cast (show 0 < constructionAmbient t by simp [constructionAmbient])
  have hc_le : c ≤
      ((uncovered (constructionAmbient t) (constructionFamily t)).card : ℝ) /
        constructionAmbient t := by
    exact (le_div_iff₀ hNpos).2 (by simpa [mul_comm] using hlin)
  linarith

/-- The complete formal resolution of Erdős Problem 542: the first assertion is
true with sharp constant `31/30`, while the proposed linear lower bound in the
second assertion is false.  The exhibited counterexamples also have reciprocal
sum arbitrarily close to `1`. -/
theorem erdos_542 :
    (∀ n : ℕ, ∀ A : Finset ℕ,
      PairwiseLCMExceeds n A → reciprocalSum A ≤ (31 : ℝ) / 30) ∧
    (PairwiseLCMExceeds 5 {2, 3, 5} ∧
      reciprocalSum {2, 3, 5} = (31 : ℝ) / 30) ∧
    (∀ t : ℕ, PairwiseLCMExceeds (constructionAmbient t) (constructionFamily t)) ∧
    Filter.Tendsto
      (fun t : ℕ =>
        ((uncovered (constructionAmbient t) (constructionFamily t)).card : ℝ) /
          constructionAmbient t)
      Filter.atTop (nhds 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in Filter.atTop,
      1 - ε < reciprocalSum (constructionFamily t)) ∧
    ¬(∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ A : Finset ℕ,
  Erdos542.PairwiseLCMExceeds n A → c * n ≤ ((Erdos542.uncovered n A).card : ℝ)) := by
  refine ⟨?_, erdos542_sharp_example, constructionFamily_admissible,
    erdos542_uncovered_density_tendsto_zero, ?_,
    erdos542_no_uniform_linear_uncovered_bound⟩
  · intro n A hA
    exact erdos542_reciprocal_bound hA
  · intro ε hε
    exact erdos542_construction_reciprocal_eventually hε

end

#print axioms erdos_542
-- 'Erdos542.erdos_542' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos542
