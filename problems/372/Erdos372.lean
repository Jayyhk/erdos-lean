import Mathlib

namespace Erdos372

/-
# Erdős Problem 372

Let $P(n)$ denote the largest prime factor of $n$. There are infinitely many $n$ such that
$P(n)>P(n+1)>P(n+2)$.

This is **true**, as Balog proved. `erdos_372` shows that the set of such $n$ is infinite.

Formalised by Tristan Martin in `tristan-mrtn/erdos-372-palomar` (`Solution.lean`); the 11 modules
forming its import closure are flattened here in dependency order, with the `module` and `public`
keywords removed. No mathematical content is changed.

Declarations that `erdos_372` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos372/Reduction.lean` -/

/-!
# The family `n = x² − 2`: combinatorial core and reduction (Section 3 of the article)

With `n = x² − 2`, we have `n + 1 = (x − 1)(x + 1)` and `n + 2 = x²`, hence
`P(n + 1) = max(P(x − 1), P(x + 1)) ≤ x + 1` and `P(n + 2) = P(x)`.

* **Triplet lemma**: if `x ≥ 3` is not a *peak* (`P(x) > P(x − 1)` and `P(x) > P(x + 1)`)
  and `P(x² − 2) > x + 1`, then `P(n) > P(n + 1) > P(n + 2)`.
* **Peaks are never adjacent**: `x` and `x + 1` are never both peaks. Hence a subset of
  `[3, X]` with more than `X / 2` elements contains some `x` that is not a peak.
* **Reduction**: the hypothesis `DensityHypothesis` (for infinitely many `X`, more than half of
  the `x ∈ [3, X]` have `P(x² − 2) > X + 1`) implies `erdos_372`.

`DensityHypothesis` is the analytic part of the proof (Chebyshev's argument on `∏ (x² − 2)`,
Mertens for the primes `≡ ±1 (mod 8)` and a finite sieve). It is proved in `Density.lean`; here
it is an argument of the theorem, not an axiom. The family `x² − 2` is Balog's (2001).

## References

The statement `Erdos372.erdos_372`, restated in `Challenge.lean` and proved in `Solution.lean`,
is the one of Formal Conjectures:

* The Formal Conjectures Authors,
  [*The Formal Conjectures Repository*](https://github.com/google-deepmind/formal-conjectures),
  2025;
* M. Firsching, P. Lezeau, S. Mercuri, M. Z. Horváth, Y. Dillies, C. Sönne, E. Wieser,
  F. Zhang, T. Hubert, B. Agüera y Arcas and P. Kohli, *Formal Conjectures: An Open and
  Evolving Benchmark for Verified Discovery in Mathematics*, 2026,
  [arXiv:2605.13171](https://arxiv.org/abs/2605.13171v1).

`P` is `Nat.maxPrimeFac` from Mathlib (`Mathlib/Data/Nat/MaxPrimeFac.lean`, upstreamed from
formal-conjectures). `maxPrimeFac_eq_formalConjectures` checks that it agrees with the
definition of formal-conjectures.

The other references of the article, among them Balog's paper, are in `docs/erdos-372.bib`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the answers of Claude Fable 5.2 in round 1; checked by `lake build`
and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

open _root_.Nat

/-- `x` is a *peak* of `P`: `P(x)` is strictly greater than `P(x − 1)` and `P(x + 1)`. -/
def IsPeak (x : ℕ) : Prop :=
  maxPrimeFac (x - 1) < maxPrimeFac x ∧ maxPrimeFac (x + 1) < maxPrimeFac x

/-- Two consecutive integers `≥ 2` never have the same largest prime factor. -/
lemma maxPrimeFac_ne_succ {m : ℕ} (hm : 2 ≤ m) : maxPrimeFac m ≠ maxPrimeFac (m + 1) := by
  intro h
  have hp : (maxPrimeFac m).Prime := prime_maxPrimeFac_of_one_lt (by omega)
  have h1 : maxPrimeFac m ∣ m := maxPrimeFac_dvd
  have h2 : maxPrimeFac m ∣ m + 1 := by
    rw [h]
    exact maxPrimeFac_dvd
  have h3 : maxPrimeFac m ∣ 1 := by
    exact (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- Two consecutive integers are never both peaks. -/
lemma not_isPeak_and_isPeak_succ (x : ℕ) : ¬ (IsPeak x ∧ IsPeak (x + 1)) := by
  intro h
  simp only [IsPeak] at h
  obtain ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ := h
  have h2' : maxPrimeFac x < maxPrimeFac (x + 1) := by simpa using h2
  exact lt_asymm h1 h2'

/-- **Triplet lemma.** If `x ≥ 3` is not a peak and `x² − 2` has a prime factor `> x + 1`,
then `n = x² − 2` satisfies `P(n) > P(n + 1) > P(n + 2)`. -/
theorem triplet {x : ℕ} (hx : 3 ≤ x) (hpeak : ¬ IsPeak x)
    (hbig : x + 1 < maxPrimeFac (x ^ 2 - 2)) :
    maxPrimeFac (x ^ 2 - 2) > maxPrimeFac (x ^ 2 - 2 + 1) ∧
      maxPrimeFac (x ^ 2 - 2 + 1) > maxPrimeFac (x ^ 2 - 2 + 2) := by
  have h1 : 1 ≤ x := by omega
  have h2 : 2 ≤ x ^ 2 := by
    nlinarith
  have e1 : x ^ 2 - 2 + 1 = (x - 1) * (x + 1) := by
    zify [h1, h2]
    ring
  have e2 : x ^ 2 - 2 + 2 = x ^ 2 := Nat.sub_add_cancel h2
  have hP1 : maxPrimeFac (x ^ 2 - 2 + 1) = max (maxPrimeFac (x - 1)) (maxPrimeFac (x + 1)) := by
    rw [e1]
    exact maxPrimeFac_mul (by omega) (by omega)
  have hP2 : maxPrimeFac (x ^ 2 - 2 + 2) = maxPrimeFac x := by
    rw [e2]
    exact maxPrimeFac_pow (by norm_num) x
  have hne1 : maxPrimeFac (x - 1) ≠ maxPrimeFac x := by
    have h := maxPrimeFac_ne_succ (m := x - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at h
  have hne2 : maxPrimeFac x ≠ maxPrimeFac (x + 1) := maxPrimeFac_ne_succ (by omega)
  simp only [IsPeak, not_and_or, not_lt] at hpeak
  constructor
  · rw [hP1]
    have hle1 : maxPrimeFac (x - 1) ≤ x + 1 := le_trans maxPrimeFac_le (by omega)
    have hle2 : maxPrimeFac (x + 1) ≤ x + 1 := maxPrimeFac_le
    exact lt_of_le_of_lt (max_le hle1 hle2) hbig
  · rw [hP1, hP2]
    rcases hpeak with h | h
    · exact lt_of_lt_of_le (lt_of_le_of_ne h (Ne.symm hne1)) (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_of_le_of_ne h hne2) (le_max_right _ _)

/-- A subset of `[3, X]` with more than `X / 2` elements contains an integer that is not a
peak: otherwise `x ↦ x / 2` would be injective on that subset (two peaks are never adjacent),
with values in `[1, X / 2]`. -/
lemma exists_not_isPeak {A : Finset ℕ} {X : ℕ} (hA : ∀ x ∈ A, 3 ≤ x ∧ x ≤ X)
    (hcard : X < 2 * A.card) : ∃ x ∈ A, ¬ IsPeak x := by
  by_contra hcon
  push Not at hcon
  have hmaps : ∀ x ∈ A, x / 2 ∈ Finset.Icc 1 (X / 2) := by
    intro x hx
    have hx' := hA x hx
    rw [Finset.mem_Icc]
    omega
  have hinj : Set.InjOn (fun x => x / 2) (A : Set ℕ) := by
    intro a ha b hb hab
    have hab' : a / 2 = b / 2 := hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hb' : b = a + 1 := by omega
      subst hb'
      exact not_isPeak_and_isPeak_succ a ⟨hcon a ha, hcon (a + 1) hb⟩
    · have ha' : a = b + 1 := by omega
      subst ha'
      exact not_isPeak_and_isPeak_succ b ⟨hcon b hb, hcon (b + 1) ha⟩
  have hle : A.card ≤ (Finset.Icc 1 (X / 2)).card := by
    exact Finset.card_le_card_of_injOn (fun x => x / 2) (fun x hx => hmaps x hx) hinj
  rw [Nat.card_Icc] at hle
  omega

/-- **Density hypothesis**: for infinitely many `X`, more than half of the
integers `x ∈ [3, X]` have a prime factor of `x² − 2` larger than `X + 1`.
Numerically, the proportion is about `0.70` for `X` from `10³` to `10⁶`
(`scripts/check_x2_minus_2.py`). -/
def DensityHypothesis : Prop :=
  ∀ N : ℕ, ∃ X ≥ N,
    X < 2 * ((Finset.Icc 3 X).filter (fun x => X + 1 < maxPrimeFac (x ^ 2 - 2))).card

/-- **Reduction**: `DensityHypothesis` implies `erdos_372`. -/
theorem erdos_372_of_densityHypothesis (h : DensityHypothesis) :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨X, hXN, hX⟩ := h N
  obtain ⟨x, hxA, hxpeak⟩ := exists_not_isPeak
    (A := (Finset.Icc 3 X).filter (fun x => X + 1 < maxPrimeFac (x ^ 2 - 2))) (X := X)
    (fun x hx => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      exact hx.1) hX
  rw [Finset.mem_filter, Finset.mem_Icc] at hxA
  obtain ⟨⟨hx3, hxX⟩, hbig⟩ := hxA
  have ht := triplet hx3 hxpeak (by omega)
  have hle : x ^ 2 - 2 ≤ N := @hN (x ^ 2 - 2) ht
  have hPle : maxPrimeFac (x ^ 2 - 2) ≤ x ^ 2 - 2 := maxPrimeFac_le
  omega

end Erdos372Project

/-! ### Upstream module `Erdos372/Mertens.lean` -/

/-!
# Mertens' first theorem (elementary form) (Section 4.1 of the article)

Not in Mathlib v4.33.1. We prove the two inequalities:

* `mertens_upper`: `∑_{p ≤ n} log p / p ≤ log n + log 4` for every `n`;
* `mertens_lower_pred`: `log n − 1 ≤ ∑_{p ≤ n} log p / (p − 1)` for `n ≥ 1`.

Classical proof from `log n! = ∑_{p ≤ n} v_p(n!) log p`:
* `v_p(n!) ≥ ⌊n/p⌋ ≥ n/p − 1` (Legendre's formula), `log n! ≤ n log n` and Chebyshev's bound
  `θ(n) ≤ n log 4` (Mathlib) give the upper bound;
* `v_p(n!) ≤ n/(p − 1)` (Mathlib) and Stirling's lower bound `log n! ≥ n log n − n` (Mathlib)
  give the lower bound.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app); checked by `lake build` and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

/-- `n / p − 1 ≤ ⌊n / p⌋` in `ℝ`. -/
lemma sub_one_le_nat_div (n p : ℕ) (hp : 0 < p) : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.div_add_mod n p
  have h2 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt n hp
  rw [sub_le_iff_le_add]
  rw [div_le_iff₀ hp']
  nlinarith

end Erdos372Project

/-! ### Upstream module `Erdos372/Character.lean` -/

/-!
# The character `χ₈`, its partial sums, summation by parts (Section 4.2 of the article)

Building blocks of the "mod 8" version of Mertens' theorem, entirely with finite sums:

* `chi n`: Mathlib's real character `χ₈` (`ZMod.χ₈`), seen as a function `ℕ → ℝ` (`0` on even
  numbers, `1` if `n ≡ ±1 (mod 8)`, `−1` if `n ≡ ±3 (mod 8)`), completely multiplicative;
* `abs_sum_Ioc_chi_le`: `|∑_{M < n ≤ k} χ₈(n)| ≤ 2`;
* `abel_ineq`: summation by parts, `|∑_{M < n ≤ N} c(n) a(n)| ≤ B · a(M + 1)` if the partial
  sums of `c` are bounded by `B` and `a ≥ 0` is decreasing;
* `Lchi N = ∑_{m ≤ N} χ₈(m)/m`: `Lchi_ge` (`≥ 1/3` for `N ≥ 1`, instead of `L(1, χ₈) ≠ 0`),
  `abs_Lchi_sub_le` (`|Lchi N − Lchi M| ≤ 2/(M + 1)`), `abs_Lchi_le` (`≤ 2`);
* `abs_sum_chi_log_le`: `|∑_{n ≤ N} χ₈(n) log n / n| ≤ 2`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the plan of Claude Fable 5.2 (round 2); checked by `lake build` and
`#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

open _root_.Finset

/- ### The character -/

/-- The real character `χ₈` (Mathlib: `ZMod.χ₈`), seen as a function `ℕ → ℝ`. -/
noncomputable def chi (n : ℕ) : ℝ := ((ZMod.χ₈ (n : ZMod 8) : ℤ) : ℝ)

lemma chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  simp only [chi, Nat.cast_mul, map_mul, Int.cast_mul]

lemma chi_pow (m j : ℕ) : chi (m ^ j) = chi m ^ j := by
  simp only [chi, Nat.cast_pow, map_pow, Int.cast_pow]

lemma chi_eq (n : ℕ) :
    chi n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  rw [chi, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> simp

lemma chi_mod (n : ℕ) : chi (n % 8) = chi n := by
  simp only [chi, ZMod.natCast_mod]

lemma abs_chi_le_one (n : ℕ) : |chi n| ≤ 1 := by
  rw [chi_eq]
  split_ifs <;> norm_num

/- ### Partial sums -/

/-- Value of `∑_{n < k} χ₈(n)` as a function of `k mod 8`. -/
noncomputable def chiTable (r : ℕ) : ℝ :=
  if r = 2 ∨ r = 3 then 1 else if r = 6 ∨ r = 7 then -1 else 0

lemma abs_chiTable_le (r : ℕ) : |chiTable r| ≤ 1 := by
  unfold chiTable
  split_ifs <;> norm_num

lemma chiTable_succ (k : ℕ) : chiTable (k % 8) + chi k = chiTable ((k + 1) % 8) := by
  rw [← chi_mod k]
  have hr : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hk : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
  rw [hk]
  generalize k % 8 = r at hr ⊢
  interval_cases r <;> norm_num [chiTable, chi_eq]

lemma sum_Ioc_chi {M k : ℕ} (h : M ≤ k) :
    ∑ n ∈ Ioc M k, chi n = chiTable ((k + 1) % 8) - chiTable ((M + 1) % 8) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top hk, ih]
    have := chiTable_succ (k + 1)
    linarith

/-- `|∑_{M < n ≤ k} χ₈(n)| ≤ 2`. -/
lemma abs_sum_Ioc_chi_le (M k : ℕ) : |∑ n ∈ Ioc M k, chi n| ≤ 2 := by
  rcases le_or_gt M k with h | h
  · rw [sum_Ioc_chi h]
    have h1 := abs_le.mp (abs_chiTable_le ((k + 1) % 8))
    have h2 := abs_le.mp (abs_chiTable_le ((M + 1) % 8))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [Finset.Ioc_eq_empty_of_le h.le, Finset.sum_empty, abs_zero]
    norm_num

/- ### Summation by parts -/

lemma sum_Ioc_telescope (a : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ n ∈ Ioc M N, (a n - a (n + 1)) = a (M + 1) - a (N + 1) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN, ih]
    ring

lemma abel_identity (c a : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ n ∈ Ioc M N, c n * a n =
      (∑ i ∈ Ioc M N, c i) * a (N + 1) +
        ∑ n ∈ Ioc M N, (∑ i ∈ Ioc M n, c i) * (a n - a (n + 1)) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    simp only [Finset.sum_Ioc_succ_top hN]
    rw [ih]
    ring

/-- **Summation by parts.** If `|∑_{M < n ≤ k} c(n)| ≤ B` for every `k` and `a ≥ 0` is
decreasing on `]M, ∞[`, then `|∑_{M < n ≤ N} c(n) a(n)| ≤ B · a(M + 1)`. -/
lemma abel_ineq (c a : ℕ → ℝ) (M N : ℕ) (B : ℝ)
    (hB : ∀ k, |∑ n ∈ Ioc M k, c n| ≤ B)
    (hmono : ∀ n, M < n → a (n + 1) ≤ a n) (hpos : ∀ n, M < n → 0 ≤ a n) :
    |∑ n ∈ Ioc M N, c n * a n| ≤ B * a (M + 1) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB M)
  have ha1 : 0 ≤ a (M + 1) := hpos (M + 1) (by omega)
  rcases le_or_gt M N with h | h
  · rw [abel_identity c a h]
    have haN : 0 ≤ a (N + 1) := hpos (N + 1) (by omega)
    have h1 : |(∑ i ∈ Ioc M N, c i) * a (N + 1)| ≤ B * a (N + 1) := by
      rw [abs_mul, abs_of_nonneg haN]
      exact mul_le_mul_of_nonneg_right (hB N) haN
    have h2 : |∑ n ∈ Ioc M N, (∑ i ∈ Ioc M n, c i) * (a n - a (n + 1))| ≤
        ∑ n ∈ Ioc M N, B * (a n - a (n + 1)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n hn => ?_)
      have hn' : M < n := (Finset.mem_Ioc.mp hn).1
      have hd : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (hmono n hn')
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (hB n) hd
    rw [← Finset.mul_sum, sum_Ioc_telescope a h] at h2
    calc _ ≤ |(∑ i ∈ Ioc M N, c i) * a (N + 1)| +
          |∑ n ∈ Ioc M N, (∑ i ∈ Ioc M n, c i) * (a n - a (n + 1))| := abs_add_le _ _
      _ ≤ B * a (N + 1) + B * (a (M + 1) - a (N + 1)) := add_le_add h1 h2
      _ = B * a (M + 1) := by ring
  · rw [Finset.Ioc_eq_empty_of_le h.le, Finset.sum_empty, abs_zero]
    exact mul_nonneg hB0 ha1

/- ### The sums `L(N) = ∑_{m ≤ N} χ₈(m)/m` -/

/-- `∑_{0 < m ≤ N} f(m) = ∑_{i < N} f(i + 1)`. -/
lemma sum_Ioc_zero_eq_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, f m = ∑ i ∈ range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih, Finset.sum_range_succ]

/-- `L(N) = ∑_{m ≤ N} χ₈(m)/m`, partial sums of `L(1, χ₈)`. -/
noncomputable def Lchi (N : ℕ) : ℝ := ∑ m ∈ Ioc 0 N, chi m / m

lemma abs_Lchi_sub_le {M N : ℕ} (h : M ≤ N) : |Lchi N - Lchi M| ≤ 2 / ((M : ℝ) + 1) := by
  have hsplit : Lchi N - Lchi M = ∑ m ∈ Ioc M N, chi m / m := by
    rw [Lchi, Lchi, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) h]
    ring
  have key := abel_ineq chi (fun m : ℕ => 1 / (m : ℝ)) M N 2 (abs_sum_Ioc_chi_le M)
    (fun n hn => by
      show 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact one_div_le_one_div_of_le hn0 (by push_cast; linarith))
    (fun n _ => by
      show (0 : ℝ) ≤ 1 / (n : ℝ)
      positivity)
  simp only [mul_one_div] at key
  rw [hsplit]
  refine le_trans key (le_of_eq ?_)
  norm_num

/-- `L(N) ≥ 1/3` for `N ≥ 1`: replaces `L(1, χ₈) ≠ 0`. Values `1, 1, 2/3, 2/3, 7/15, 7/15,
64/105` for `N ≤ 7`, then `L(N) ≥ L(8) − 2/9 = 64/105 − 2/9`. -/
lemma Lchi_ge {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) / 3 ≤ Lchi N := by
  rcases lt_or_ge N 8 with h | h
  · interval_cases N <;>
      norm_num [Lchi, sum_Ioc_zero_eq_range, Finset.sum_range_succ, chi_eq]
  · have h8 : Lchi 8 = 64 / 105 := by
      norm_num [Lchi, sum_Ioc_zero_eq_range, Finset.sum_range_succ, chi_eq]
    have hd := abs_Lchi_sub_le h
    rw [h8] at hd
    have h1 := (abs_le.mp hd).1
    norm_num at h1
    linarith

/- ### The sum `∑_{n ≤ N} χ₈(n) log n / n` -/

/-- `|∑_{n ≤ N} χ₈(n) log n / n| ≤ 2`: the terms `n = 1, 2` vanish and `log x / x` is
decreasing for `x ≥ 3 > e`. -/
lemma abs_sum_chi_log_le (N : ℕ) : |∑ n ∈ Ioc 0 N, chi n * (Real.log n / n)| ≤ 2 := by
  rcases le_or_gt 2 N with h | h
  · have h02 : ∑ n ∈ Ioc 0 2, chi n * (Real.log n / n) = 0 := by
      norm_num [sum_Ioc_zero_eq_range, Finset.sum_range_succ, chi_eq]
    have hsplit : ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n) =
        ∑ n ∈ Ioc 2 N, chi n * (Real.log n / n) := by
      rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 2) h, h02, zero_add]
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have key := abel_ineq chi (fun n : ℕ => Real.log n / n) 2 N 2 (abs_sum_Ioc_chi_le 2)
      (fun n hn => by
        show Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log n / n
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
        apply Real.log_div_self_antitoneOn
        · show Real.exp 1 ≤ (n : ℝ)
          linarith
        · show Real.exp 1 ≤ ((n + 1 : ℕ) : ℝ)
          push_cast
          linarith
        · push_cast
          linarith)
      (fun n hn => by
        show 0 ≤ Real.log n / n
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        exact div_nonneg (Real.log_nonneg h1) (by linarith))
    rw [hsplit]
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    calc _ ≤ 2 * (Real.log ((2 + 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ)) := key
      _ ≤ 2 := by
        norm_num
        linarith
  · have hsub : ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn1 : n = 1 := by
        rw [Finset.mem_Ioc] at hn
        omega
      subst hn1
      simp
    rw [hsub, abs_zero]
    norm_num

end Erdos372Project

/-! ### Upstream module `Erdos372/MertensMod8.lean` -/

/-!
# Mertens for the primes `≡ ±1 (mod 8)` (upper bound; Sections 4.3 and 4.4 of the article)

Lemmas 4.6 to 4.9 of the article, with finite sums, using Mathlib's von Mangoldt
function `Λ` (`ArithmeticFunction.vonMangoldt`):

* `sum_chi_log_eq` (Lemma 4.6): `∑_{n ≤ N} χ₈(n) log n / n = ∑_{d ≤ N} χ₈(d) Λ(d)/d · Lchi ⌊N/d⌋`,
  by the Dirichlet convolution `(χ₈ Λ / n) ∗ (χ₈ / n) = χ₈ log / n` and Mathlib's exchange of
  sums `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`;
* `abs_sum_fChi_le` (Lemma 4.7): `|∑_{d ≤ N} χ₈(d) Λ(d)/d| ≤ 3 (2 + 2 (log 4 + 4))`, since
  `|Lchi ⌊N/d⌋ − Lchi N| ≤ 2d/N`, `ψ(N) ≤ (log 4 + 4) N` (Mathlib) and `Lchi N ≥ 1/3`;
* `sum_vonMangoldt_div_le` (Lemma 4.8): `∑_{d ≤ N} Λ(d)/d ≤ log N + log 4 + 4` (Mertens for `Λ`, by
  `log = Λ ∗ 1`);
* `sum_one_add_chi_vonMangoldt_le` (Lemma 4.9):
  `∑_{d ≤ N} (1 + χ₈(d)) Λ(d)/d ≤ log N + 7 log 4 + 34`;
* `sum_primesLE_one_add_chi_le`: the same bound for `∑_{p ≤ N} (1 + χ₈(p)) log p / p`, where the
  weight `1 + χ₈(p)` is `2` if `p ≡ ±1 (mod 8)`, `0` if `p ≡ ±3 (mod 8)` and `1` for `p = 2`.

The constants are not optimized: only their independence of `N` matters. Numerical check done
beforehand: `scripts/check_mertens_mod8.py`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the critique of Claude Fable 5.2 (round 2); checked by `lake build`
and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

open _root_.Finset
open scoped ArithmeticFunction.vonMangoldt

/- ### The arithmetic functions `χ₈ Λ / n` and `χ₈ / n` -/

/-- `d ↦ χ₈(d) Λ(d) / d`. -/
noncomputable def fChi : ArithmeticFunction ℝ := ⟨fun n => chi n * (Λ n / n), by simp⟩

/-- `m ↦ χ₈(m) / m`. -/
noncomputable def gChi : ArithmeticFunction ℝ := ⟨fun n => chi n / n, by simp⟩

lemma fChi_apply (n : ℕ) : fChi n = chi n * (Λ n / n) := rfl

lemma gChi_apply (n : ℕ) : gChi n = chi n / n := rfl

/-- Dirichlet convolution: `(χ₈ Λ / n) ∗ (χ₈ / n) = χ₈ log / n`, since `χ₈` is completely
multiplicative and `∑_{d ∣ n} Λ(d) = log n`. -/
lemma fChi_mul_gChi (n : ℕ) : (fChi * gChi) n = chi n * (Real.log n / n) := by
  rw [ArithmeticFunction.mul_apply]
  have hterm : ∀ x ∈ n.divisorsAntidiagonal, fChi x.1 * gChi x.2 = chi n / n * Λ x.1 := by
    intro x hx
    have hx1 : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    rw [fChi_apply, gChi_apply, ← hx1, chi_mul, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ x ∈ n.divisorsAntidiagonal, Λ x.1 = ∑ d ∈ n.divisors, Λ d :=
    Nat.sum_divisorsAntidiagonal (fun a _ => Λ a)
  rw [hsum, ArithmeticFunction.vonMangoldt_sum]
  ring

/-- **Lemma 4.6** (convolution identity):
`∑_{n ≤ N} χ₈(n) log n / n = ∑_{d ≤ N} χ₈(d) Λ(d)/d · Lchi ⌊N/d⌋`. -/
lemma sum_chi_log_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n) = ∑ d ∈ Ioc 0 N, fChi d * Lchi (N / d) :=
  calc ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n) = ∑ n ∈ Ioc 0 N, (fChi * gChi) n :=
        Finset.sum_congr rfl fun n _ => (fChi_mul_gChi n).symm
    _ = ∑ d ∈ Ioc 0 N, fChi d * ∑ m ∈ Ioc 0 (N / d), gChi m :=
        ArithmeticFunction.sum_Ioc_mul_eq_sum_sum fChi gChi N
    _ = ∑ d ∈ Ioc 0 N, fChi d * Lchi (N / d) := rfl

/- ### Elementary upper bounds -/

/-- `|χ₈(d) Λ(d)/d| ≤ Λ(d)/d`. -/
lemma abs_fChi_le (d : ℕ) : |fChi d| ≤ Λ d / d := by
  have h0 : 0 ≤ Λ d / d := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  rw [fChi_apply, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left h0 (abs_chi_le_one d)

/-- Chebyshev's bound for `ψ` (Mathlib): `∑_{d ≤ N} Λ(d) ≤ (log 4 + 4) N`. -/
lemma sum_vonMangoldt_le (N : ℕ) : ∑ d ∈ Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have e : Chebyshev.psi N = ∑ d ∈ Ioc 0 N, Λ d := by
    rw [Chebyshev.psi, Nat.floor_natCast]
  rw [e] at h
  exact h

/-- `|Lchi ⌊N/d⌋ − Lchi N| ≤ 2d/N`. -/
lemma abs_Lchi_div_sub_le {N d : ℕ} (hd : 0 < d) (hN : 0 < N) :
    |Lchi (N / d) - Lchi N| ≤ 2 * d / N := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : |Lchi N - Lchi (N / d)| ≤ 2 / (((N / d : ℕ) : ℝ) + 1) :=
    abs_Lchi_sub_le (Nat.div_le_self N d)
  have h2 : (N : ℝ) ≤ (((N / d : ℕ) : ℝ) + 1) * d := by
    have h := sub_one_le_nat_div N d hd
    have h' : (N : ℝ) / d ≤ ((N / d : ℕ) : ℝ) + 1 := by linarith
    exact (div_le_iff₀ hd').mp h'
  have h3 : 2 / (((N / d : ℕ) : ℝ) + 1) ≤ 2 * d / N :=
    (div_le_div_iff₀ (by positivity) hN').mpr (by nlinarith [h2])
  calc |Lchi (N / d) - Lchi N| = |Lchi N - Lchi (N / d)| := abs_sub_comm _ _
    _ ≤ 2 * d / N := h1.trans h3

/- ### Lemma 4.7: `∑ χ₈(d) Λ(d)/d` is bounded -/

/-- **Lemma 4.7**: `|∑_{d ≤ N} χ₈(d) Λ(d)/d| ≤ 3 (2 + 2 (log 4 + 4))`.

We write `∑_{n ≤ N} χ₈(n) log n / n = Lchi N · S + E` (Lemma 4.6), with
`S = ∑_{d ≤ N} χ₈(d) Λ(d)/d` and `|E| ≤ ∑_{d ≤ N} Λ(d)/d · 2d/N = 2 ψ(N)/N ≤ 2 (log 4 + 4)`;
the left-hand side is bounded by `2` and `Lchi N ≥ 1/3`. -/
theorem abs_sum_fChi_le (N : ℕ) :
    |∑ d ∈ Ioc 0 N, fChi d| ≤ 3 * (2 + 2 * (Real.log 4 + 4)) := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    linarith
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Error made by replacing `Lchi ⌊N/d⌋` with `Lchi N`.
  have hE : |∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N)| ≤ 2 * (Real.log 4 + 4) := by
    calc |∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N)|
        ≤ ∑ d ∈ Ioc 0 N, |fChi d * (Lchi (N / d) - Lchi N)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Ioc 0 N, Λ d / d * (2 * d / N) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul]
          exact mul_le_mul (abs_fChi_le d) (abs_Lchi_div_sub_le (Finset.mem_Ioc.mp hd).1 hN)
            (abs_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
      _ = 2 / N * ∑ d ∈ Ioc 0 N, Λ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hd).1.ne'
          calc Λ d / d * (2 * d / N) = 2 / N * Λ d * ((d : ℝ) / d) := by ring
            _ = 2 / N * Λ d := by rw [div_self hd0, mul_one]
      _ ≤ 2 / N * ((Real.log 4 + 4) * N) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_le N) (by positivity)
      _ = 2 * (Real.log 4 + 4) * ((N : ℝ) / N) := by ring
      _ = 2 * (Real.log 4 + 4) := by rw [div_self hN'.ne', mul_one]
  -- `∑_{n ≤ N} χ₈(n) log n / n = Lchi N · S + E`, of absolute value at most `2`.
  have hT : ∑ n ∈ Ioc 0 N, chi n * (Real.log n / n)
      = Lchi N * (∑ d ∈ Ioc 0 N, fChi d)
        + ∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N) := by
    rw [sum_chi_log_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hTabs := abs_sum_chi_log_le N
  rw [hT] at hTabs
  -- `|Lchi N · S| ≤ |Lchi N · S + E| + |E|`.
  have hLS : |Lchi N * (∑ d ∈ Ioc 0 N, fChi d)| ≤ 2 + 2 * (Real.log 4 + 4) := by
    have h := abs_add_le (Lchi N * (∑ d ∈ Ioc 0 N, fChi d)
      + ∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N))
      (-∑ d ∈ Ioc 0 N, fChi d * (Lchi (N / d) - Lchi N))
    rw [add_neg_cancel_right, abs_neg] at h
    linarith
  -- Divide by `Lchi N ≥ 1/3`.
  have hL := Lchi_ge (by omega : 1 ≤ N)
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Lchi N)] at hLS
  have hS := abs_nonneg (∑ d ∈ Ioc 0 N, fChi d)
  nlinarith [mul_le_mul_of_nonneg_right hL hS]

/- ### Mertens for `Λ` and Lemma 4.9 -/

/-- **Mertens for `Λ`** (Lemma 4.8): `∑_{d ≤ N} Λ(d)/d ≤ log N + log 4 + 4` for `N ≥ 1`.

`∑_{d ≤ N} Λ(d) ⌊N/d⌋ = ∑_{n ≤ N} log n ≤ N log N` (since `log = Λ ∗ 1`), `⌊N/d⌋ ≥ N/d − 1` and
`ψ(N) ≤ (log 4 + 4) N`. -/
theorem sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, Λ d / d ≤ Real.log N + (Real.log 4 + 4) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  -- `∑_{d ≤ N} Λ(d) ⌊N/d⌋ = ∑_{n ≤ N} log n`.
  have h1 : ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) = ∑ n ∈ Ioc 0 N, Real.log n := by
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.vonMangoldt_sum]
  -- `∑_{n ≤ N} log n ≤ N log N`.
  have h2 : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * Real.log N := by
    calc ∑ n ∈ Ioc 0 N, Real.log n ≤ ∑ _n ∈ Ioc 0 N, Real.log N := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h := Finset.mem_Ioc.mp hn
          exact Real.log_le_log (Nat.cast_pos.mpr h.1) (Nat.cast_le.mpr h.2)
      _ = N * Real.log N := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  -- `⌊N/d⌋ ≥ N/d − 1`.
  have h3 : ∑ d ∈ Ioc 0 N, Λ d * ((N : ℝ) / d - 1) ≤ ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) :=
    Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
      (sub_one_le_nat_div N d (Finset.mem_Ioc.mp hd).1) ArithmeticFunction.vonMangoldt_nonneg
  have h4 : ∑ d ∈ Ioc 0 N, Λ d * ((N : ℝ) / d - 1)
      = (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) - ∑ d ∈ Ioc 0 N, Λ d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have h5 := sum_vonMangoldt_le N
  have key : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) ≤ N * (Real.log N + (Real.log 4 + 4)) := by
    nlinarith [h1, h2, h3, h4, h5]
  exact le_of_mul_le_mul_left key hN'

/-- **Lemma 4.9**: `∑_{d ≤ N} (1 + χ₈(d)) Λ(d)/d ≤ log N + 7 log 4 + 34` for `N ≥ 1`. -/
theorem sum_one_add_chi_vonMangoldt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, (1 + chi d) * Λ d / d ≤ Real.log N + (7 * Real.log 4 + 34) := by
  have h1 := sum_vonMangoldt_div_le hN
  have h2 := abs_sum_fChi_le N
  have h3 : ∑ d ∈ Ioc 0 N, (1 + chi d) * Λ d / d
      = (∑ d ∈ Ioc 0 N, Λ d / d) + ∑ d ∈ Ioc 0 N, fChi d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [fChi_apply]
    ring
  have h4 := le_abs_self (∑ d ∈ Ioc 0 N, fChi d)
  rw [h3]
  linarith

end Erdos372Project

/-! ### Upstream module `Erdos372/Roots.lean` -/

/-!
# Roots of `x² ≡ 2` modulo `p^j` (Section 5 of the article)

Local facts about `f(x) = x² − 2`, with `rootsUpTo X d = {x ∈ [3, X] : d ∣ x² − 2}`, of
cardinality `N_X(d)`:

* `not_four_dvd_sq_sub_two`: `4 ∤ x² − 2`; `two_dvd_of_two_dvd_sq_sub_two`: if `x² − 2` is even,
  so is `x`;
* `mod_eight_of_dvd`: an odd prime that divides `x² − 2` is `≡ ±1 (mod 8)` (`2` is then a square
  modulo `p`), hence `χ₈(p) = 1`;
* `modEq_or_dvd_add`: if `p` is an odd prime and `p^j` divides `x² − 2` and `y² − 2`, then
  `x ≡ y (mod p^j)` or `p^j ∣ x + y`: the roots lie in two classes `±x₀`;
* `card_rootsUpTo_pow_le`: `N_X(p^j) ≤ 2 (⌊X/p^j⌋ + 1)` for an odd prime `p`, and
  `card_rootsUpTo_le`: the same bound for every prime power `d` (`N_X(2) ≤ ⌊X/2⌋ + 1`,
  `N_X(2^j) = 0` for `j ≥ 2`); in particular `N_X(d) ≤ 2` if `d > X`;
* `vonMangoldt_mul_card_rootsUpTo_le` (local bound, for the Chebyshev step):
  `Λ(d) N_X(d) ≤ (1 + χ₈(d)) Λ(d) (X/d + 1)` for every `d`;
* `card_nonRoots_le` (for the sieve): if `q ≡ ±1 (mod 8)` is prime, at most `q − 2` residues
  `r ∈ [0, q)` satisfy `r² ≢ 2 (mod q)`.

Numerical check done beforehand: `scripts/check_roots.py`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the critique of Claude Fable 5.2 (round 2); checked by `lake build`
and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

open _root_.Finset
open scoped ArithmeticFunction.vonMangoldt

/-- `rootsUpTo X d = {x ∈ [3, X] : d ∣ x² − 2}`; its cardinality is `N_X(d)`. -/
def rootsUpTo (X d : ℕ) : Finset ℕ := (Icc 3 X).filter (fun x => d ∣ x ^ 2 - 2)

lemma mem_rootsUpTo {X d x : ℕ} : x ∈ rootsUpTo X d ↔ (3 ≤ x ∧ x ≤ X) ∧ d ∣ x ^ 2 - 2 := by
  simp only [rootsUpTo, Finset.mem_filter, Finset.mem_Icc]

/- ### Counting in a congruence class -/

/-- A subset of `[0, X]` whose elements are pairwise congruent modulo `m` has at most
`⌊X/m⌋ + 1` elements (`x ↦ ⌊x/m⌋` is injective on it). -/
lemma card_le_of_modEq {m X : ℕ} {T : Finset ℕ} (hX : ∀ x ∈ T, x ≤ X)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD m]) : T.card ≤ X / m + 1 := by
  have hinj : Set.InjOn (fun x : ℕ => x / m) (T : Set ℕ) := by
    intro x hx y hy hxy
    have h1 : x % m = y % m := h x hx y hy
    have h2 : x / m = y / m := hxy
    calc x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
      _ = m * (y / m) + y % m := by rw [h1, h2]
      _ = y := Nat.div_add_mod y m
  have hmaps : ∀ x ∈ T, x / m ∈ range (X / m + 1) := fun x hx =>
    mem_range.mpr (Nat.lt_add_one_of_le (Nat.div_le_div_right (hX x hx)))
  have hcard : T.card ≤ (range (X / m + 1)).card :=
    card_le_card_of_injOn (fun x => x / m) (fun x hx => hmaps x hx) hinj
  rwa [card_range] at hcard

/- ### Local facts about `x² − 2` -/

/-- `4 ∤ x² − 2`: a square is `≡ 0` or `1` modulo `4`. -/
lemma not_four_dvd_sq_sub_two {x : ℕ} (hx : 2 ≤ x) : ¬ 4 ∣ x ^ 2 - 2 := by
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have hmod : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have hr : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    generalize x % 4 = r at hr ⊢
    interval_cases r <;> decide
  omega

/-- If `x² − 2` is even, `x` is even. -/
lemma two_dvd_of_two_dvd_sq_sub_two {x : ℕ} (hx : 2 ≤ x) (h : 2 ∣ x ^ 2 - 2) : 2 ∣ x := by
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  have hmod : x ^ 2 % 2 = x % 2 := by
    have hr : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    generalize x % 2 = r at hr ⊢
    interval_cases r <;> decide
  omega

/-- For `x ≥ 2`, `q ∣ x² − 2` is equivalent to `x² ≡ 2 (mod q)`. -/
lemma dvd_sq_sub_two_iff {q x : ℕ} (hx : 2 ≤ x) : q ∣ x ^ 2 - 2 ↔ x ^ 2 ≡ 2 [MOD q] := by
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hx2]

/-- An odd prime that divides `x² − 2` is `≡ ±1 (mod 8)`: `2` is a square modulo `p`
(`ZMod.exists_sq_eq_two_iff`). -/
lemma mod_eight_of_dvd {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hx : 2 ≤ x)
    (h : p ∣ x ^ 2 - 2) : p % 8 = 1 ∨ p % 8 = 7 := by
  have := Fact.mk hp
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  have h0 : ((x ^ 2 - 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_sub hx2] at h0
  push_cast at h0
  have hsq : IsSquare (2 : ZMod p) := ⟨(x : ZMod p), by linear_combination -h0⟩
  exact (ZMod.exists_sq_eq_two_iff hp2).mp hsq

/-- `χ₈(p) = 1` if `p ≡ ±1 (mod 8)`. -/
lemma chi_eq_one_of_mod_eight {p : ℕ} (h : p % 8 = 1 ∨ p % 8 = 7) : chi p = 1 := by
  have h2 : ¬ p % 2 = 0 := by omega
  rw [chi_eq, ite_eq_right h2, ite_eq_left h]

/-- If `p` is an odd prime and `p^j` divides `x² − 2` and `y² − 2`, then `x ≡ y (mod p^j)`
or `p^j ∣ x + y`: `p^j` divides `(y − x)(y + x)`, and `p` cannot divide both factors (otherwise
`p ∣ 2y`, hence `p ∣ y`, then `p ∣ 2`). -/
lemma modEq_or_dvd_add {p j x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxd : p ^ j ∣ x ^ 2 - 2) (hyd : p ^ j ∣ y ^ 2 - 2) :
    x ≡ y [MOD p ^ j] ∨ p ^ j ∣ x + y := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · left
    rw [pow_zero]
    exact Nat.modEq_one
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  have hy2 : 2 ≤ y ^ 2 := by nlinarith
  have hxZ : (p : ℤ) ^ j ∣ (x : ℤ) ^ 2 - 2 := by
    have h := Int.natCast_dvd_natCast.mpr hxd
    rw [Nat.cast_sub hx2] at h
    push_cast at h
    exact h
  have hyZ : (p : ℤ) ^ j ∣ (y : ℤ) ^ 2 - 2 := by
    have h := Int.natCast_dvd_natCast.mpr hyd
    rw [Nat.cast_sub hy2] at h
    push_cast at h
    exact h
  have hprod : (p : ℤ) ^ j ∣ ((y : ℤ) - x) * ((y : ℤ) + x) := by
    have h := dvd_sub hyZ hxZ
    have e : ((y : ℤ) ^ 2 - 2) - ((x : ℤ) ^ 2 - 2) = ((y : ℤ) - x) * ((y : ℤ) + x) := by ring
    rwa [e] at h
  by_cases hadd : (p : ℤ) ∣ (y : ℤ) + x
  · -- `p` does not divide `y − x`
    have hsub : ¬ (p : ℤ) ∣ (y : ℤ) - x := by
      intro hsub
      have h2y : (p : ℤ) ∣ 2 * (y : ℤ) := by
        have h := dvd_add hadd hsub
        have e : ((y : ℤ) + x) + ((y : ℤ) - x) = 2 * (y : ℤ) := by ring
        rwa [e] at h
      have hp1 : (p : ℤ) ∣ (y : ℤ) ^ 2 - 2 := dvd_trans (dvd_pow_self (p : ℤ) hj.ne') hyZ
      have hpd2 : (p : ℤ) ∣ 2 := by
        rcases hpZ.dvd_or_dvd h2y with h | h
        · exact h
        · have h3 : (p : ℤ) ∣ (y : ℤ) ^ 2 := dvd_pow h two_ne_zero
          have h4 := dvd_sub h3 hp1
          rwa [sub_sub_cancel] at h4
      have hpd2' : p ∣ 2 := by exact_mod_cast hpd2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd2')
    right
    have h := hpZ.pow_dvd_of_dvd_mul_left j hsub hprod
    have h' : ((p ^ j : ℕ) : ℤ) ∣ ((x + y : ℕ) : ℤ) := by
      push_cast
      rw [add_comm]
      exact h
    exact Int.natCast_dvd_natCast.mp h'
  · left
    have h := hpZ.pow_dvd_of_dvd_mul_right j hadd hprod
    exact Nat.modEq_iff_dvd.mpr (by push_cast; exact h)

/- ### Counting the roots -/

/-- `N_X(p^j) ≤ 2 (⌊X/p^j⌋ + 1)` for an odd prime `p`: the roots `≡ x₀` on the one hand, and
the others (which satisfy `p^j ∣ x + x₀`) on the other hand, are pairwise congruent modulo
`p^j`. -/
lemma card_rootsUpTo_pow_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (X j : ℕ) :
    (rootsUpTo X (p ^ j)).card ≤ 2 * (X / p ^ j + 1) := by
  rcases (rootsUpTo X (p ^ j)).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  have hx₀' := mem_rootsUpTo.mp hx₀
  have h2x₀ : 2 ≤ x₀ := by have := hx₀'.1.1; omega
  have hle : ∀ x ∈ rootsUpTo X (p ^ j), x ≤ X := fun x hx => (mem_rootsUpTo.mp hx).1.2
  have h₁ : ((rootsUpTo X (p ^ j)).filter (fun x => x % p ^ j = x₀ % p ^ j)).card
      ≤ X / p ^ j + 1 := by
    refine card_le_of_modEq (fun x hx => hle x (mem_filter.mp hx).1) ?_
    intro x hx y hy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    show x % p ^ j = y % p ^ j
    rw [hx', hy']
  have h₂ : ((rootsUpTo X (p ^ j)).filter (fun x => ¬ x % p ^ j = x₀ % p ^ j)).card
      ≤ X / p ^ j + 1 := by
    refine card_le_of_modEq (fun x hx => hle x (mem_filter.mp hx).1) ?_
    have hadd : ∀ x ∈ (rootsUpTo X (p ^ j)).filter (fun x => ¬ x % p ^ j = x₀ % p ^ j),
        x + x₀ ≡ 0 [MOD p ^ j] := by
      intro x hx
      obtain ⟨hxR, hxne⟩ := mem_filter.mp hx
      have hxR' := mem_rootsUpTo.mp hxR
      have h2x : 2 ≤ x := by have := hxR'.1.1; omega
      rcases modEq_or_dvd_add hp hp2 h2x h2x₀ hxR'.2 hx₀'.2 with h | h
      · exact (hxne h).elim
      · exact Nat.modEq_zero_iff_dvd.mpr h
    intro x hx y hy
    exact Nat.ModEq.add_right_cancel' x₀ ((hadd x hx).trans (hadd y hy).symm)
  calc (rootsUpTo X (p ^ j)).card
      = ((rootsUpTo X (p ^ j)).filter (fun x => x % p ^ j = x₀ % p ^ j)).card
        + ((rootsUpTo X (p ^ j)).filter (fun x => ¬ x % p ^ j = x₀ % p ^ j)).card :=
        (card_filter_add_card_filter_not _).symm
    _ ≤ (X / p ^ j + 1) + (X / p ^ j + 1) := add_le_add h₁ h₂
    _ = 2 * (X / p ^ j + 1) := (two_mul _).symm

/-- `N_X(2) ≤ ⌊X/2⌋ + 1`: the roots are even. -/
lemma card_rootsUpTo_two_le (X : ℕ) : (rootsUpTo X 2).card ≤ X / 2 + 1 := by
  refine card_le_of_modEq (fun x hx => (mem_rootsUpTo.mp hx).1.2) ?_
  intro x hx y hy
  have hx' := mem_rootsUpTo.mp hx
  have hy' := mem_rootsUpTo.mp hy
  have h3x := hx'.1.1
  have h3y := hy'.1.1
  have h2x : 2 ∣ x := two_dvd_of_two_dvd_sq_sub_two (by omega) hx'.2
  have h2y : 2 ∣ y := two_dvd_of_two_dvd_sq_sub_two (by omega) hy'.2
  show x % 2 = y % 2
  omega

/-- `N_X(2^j) = 0` for `j ≥ 2`, since `4 ∤ x² − 2`. -/
lemma card_rootsUpTo_two_pow {X j : ℕ} (hj : 2 ≤ j) : (rootsUpTo X (2 ^ j)).card = 0 := by
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have hx' := mem_rootsUpTo.mp hx
  have h3x := hx'.1.1
  have h4 : 4 ∣ 2 ^ j := by
    have h := Nat.pow_dvd_pow 2 hj
    rwa [show (2 : ℕ) ^ 2 = 4 by norm_num] at h
  exact not_four_dvd_sq_sub_two (by omega) (dvd_trans h4 hx'.2)

/-- `N_X(d) ≤ 2 (⌊X/d⌋ + 1)` for every prime power `d`. -/
lemma card_rootsUpTo_le {d : ℕ} (hd : IsPrimePow d) (X : ℕ) :
    (rootsUpTo X d).card ≤ 2 * (X / d + 1) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hd
  by_cases hp2 : p = 2
  · subst hp2
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one]
      have := card_rootsUpTo_two_le X
      omega
    · rw [card_rootsUpTo_two_pow hk2]
      exact Nat.zero_le _
  · exact card_rootsUpTo_pow_le hp hp2 X k

/-- `N_X(d) ≤ 2` for every prime power `d > X`. -/
lemma card_rootsUpTo_le_two {d X : ℕ} (hd : IsPrimePow d) (hX : X < d) :
    (rootsUpTo X d).card ≤ 2 := by
  have h := card_rootsUpTo_le hd X
  rw [Nat.div_eq_of_lt hX] at h
  omega

/- ### Local bound -/

/-- **Local bound**: `Λ(d) N_X(d) ≤ (1 + χ₈(d)) Λ(d) (X/d + 1)` for every `d`.
If `d = p^k` has a root, then either `d = 2` (`χ₈(2) = 0`, `N_X(2) ≤ X/2 + 1`), or `p` is odd,
`p ≡ ±1 (mod 8)`, `χ₈(d) = 1` and `N_X(d) ≤ 2 (X/d + 1)`. -/
lemma vonMangoldt_mul_card_rootsUpTo_le (X d : ℕ) :
    Λ d * (rootsUpTo X d).card ≤ (1 + chi d) * Λ d * ((X : ℝ) / d + 1) := by
  by_cases hpp : IsPrimePow d
  swap
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    simp
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
  have hΛ : 0 ≤ Λ (p ^ k) := ArithmeticFunction.vonMangoldt_nonneg
  have hchi : 0 ≤ 1 + chi (p ^ k) := by linarith [(abs_le.mp (abs_chi_le_one (p ^ k))).1]
  have hXd : 0 ≤ (X : ℝ) / ((p ^ k : ℕ) : ℝ) + 1 := by positivity
  rcases Nat.eq_zero_or_pos (rootsUpTo X (p ^ k)).card with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hchi hΛ) hXd
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
  have hx₀' := mem_rootsUpTo.mp hx₀
  have h2x₀ : 2 ≤ x₀ := by have := hx₀'.1.1; omega
  by_cases hp2 : p = 2
  · subst hp2
    have hk1 : k = 1 := by
      by_contra hk1
      have hk2 : 2 ≤ k := by omega
      have h0 := card_rootsUpTo_two_pow (X := X) hk2
      omega
    subst hk1
    simp only [pow_one] at hΛ ⊢
    have hc : chi 2 = 0 := by
      rw [chi_eq, ite_eq_left (by norm_num : (2 : ℕ) % 2 = 0)]
    have h1 : ((rootsUpTo X 2).card : ℝ) ≤ ((X / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast card_rootsUpTo_two_le X
    have h2 : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((rootsUpTo X 2).card : ℝ) ≤ (X : ℝ) / ((2 : ℕ) : ℝ) + 1 := by linarith
    rw [hc]
    calc Λ 2 * ((rootsUpTo X 2).card : ℝ) ≤ Λ 2 * ((X : ℝ) / ((2 : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h3 hΛ
      _ = (1 + 0) * Λ 2 * ((X : ℝ) / ((2 : ℕ) : ℝ) + 1) := by ring
  · have hpdvd : p ∣ x₀ ^ 2 - 2 := dvd_trans (dvd_pow_self p hk.ne') hx₀'.2
    have hchi1 : chi (p ^ k) = 1 := by
      rw [chi_pow, chi_eq_one_of_mod_eight (mod_eight_of_dvd hp hp2 h2x₀ hpdvd), one_pow]
    have h1 : ((rootsUpTo X (p ^ k)).card : ℝ) ≤ 2 * (((X / p ^ k : ℕ) : ℝ) + 1) := by
      exact_mod_cast card_rootsUpTo_pow_le hp hp2 X k
    have h2 : ((X / p ^ k : ℕ) : ℝ) ≤ (X : ℝ) / ((p ^ k : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((rootsUpTo X (p ^ k)).card : ℝ) ≤ 2 * ((X : ℝ) / ((p ^ k : ℕ) : ℝ) + 1) := by
      linarith
    rw [hchi1]
    calc Λ (p ^ k) * ((rootsUpTo X (p ^ k)).card : ℝ)
        ≤ Λ (p ^ k) * (2 * ((X : ℝ) / ((p ^ k : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h3 hΛ
      _ = (1 + 1) * Λ (p ^ k) * ((X : ℝ) / ((p ^ k : ℕ) : ℝ) + 1) := by ring

/- ### Two roots modulo `q ≡ ±1 (mod 8)` (for the sieve) -/

/-- If `q ≡ ±1 (mod 8)` is prime, `2` has two distinct square roots `±s` modulo `q`, hence at
most `q − 2` residues `r ∈ [0, q)` satisfy `r² ≢ 2 (mod q)`. -/
lemma card_nonRoots_le {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 1 ∨ q % 8 = 7) :
    ((range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q])).card ≤ q - 2 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    omega
  have := Fact.mk hq
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr hq8
  -- the two roots `s.val` and `(-s).val`
  have ha : s.val ^ 2 ≡ 2 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq]
    exact hs.symm
  have hb : (-s).val ^ 2 ≡ 2 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, neg_sq, sq]
    exact hs.symm
  have hab : s.val ≠ (-s).val := by
    intro h
    have hss : s = -s := ZMod.val_injective q h
    have h4 : ((4 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination 2 * hs + s * hss
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp h4
    have hq4 := Nat.le_of_dvd (by norm_num) hdvd
    have hq2' := hq.two_le
    omega
  have hsub : (range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q]) ⊆
      ((range q).erase s.val).erase (-s).val := by
    intro r hr
    rw [mem_filter] at hr
    rw [mem_erase, mem_erase]
    refine ⟨?_, ?_, hr.1⟩
    · rintro rfl
      exact hr.2 hb
    · rintro rfl
      exact hr.2 ha
  have hmem_a : s.val ∈ range q := mem_range.mpr (ZMod.val_lt s)
  have hmem_b : (-s).val ∈ (range q).erase s.val :=
    mem_erase.mpr ⟨Ne.symm hab, mem_range.mpr (ZMod.val_lt (-s))⟩
  calc ((range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q])).card
      ≤ (((range q).erase s.val).erase (-s).val).card := card_le_card hsub
    _ = q - 2 := by
      rw [card_erase_of_mem hmem_b, card_erase_of_mem hmem_a, card_range]
      omega

end Erdos372Project

/-! ### Upstream module `Erdos372/Sieve.lean` -/

/-!
# Finite sieve by the Chinese remainder theorem (Section 6 of the article)

For a finite set `S` of primes `q ≡ ±1 (mod 8)`, with product `Q = ∏_{q ∈ S} q`:

* `card_goodResidues_le`: at most `∏_{q ∈ S} (q − 2)` residues `r ∈ [0, Q)` satisfy
  `r² ≢ 2 (mod q)` for every `q ∈ S` (induction on `S`: `r ↦ (r mod q, r mod Q')` is injective
  by the Chinese remainder theorem, and there are at most `q − 2` non-roots modulo `q`,
  `card_nonRoots_le` from `Roots.lean`);
* `card_sieve_le`: `#{x ∈ [3, X] : no q ∈ S divides x² − 2} ≤ (⌊X/Q⌋ + 1) ∏ (q − 2)`
  (injection `x ↦ (⌊x/Q⌋, x mod Q)`);
* `card_sieve_le_real`: the same quantity is `≤ X ∏ (1 − 2/q) + Q`;
* `prod_one_sub_le_exp`: `∏ (1 − 2/q) ≤ exp(−2 ∑ 1/q)`, hence `card_sieve_le_exp`.

Numerical check done beforehand: `scripts/check_sieve.py`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the critique and the Lean plan of Claude Fable 5.2 (round 2); checked
by `lake build` and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

open _root_.Finset

/-- Residues `r ∈ [0, Q)`, `Q = ∏_{q ∈ S} q`, such that `r² ≢ 2 (mod q)` for every `q ∈ S`. -/
def goodResidues (S : Finset ℕ) : Finset ℕ :=
  (range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, ¬ r ^ 2 ≡ 2 [MOD q])

/-- At most `∏_{q ∈ S} (q − 2)` good residues modulo `∏_{q ∈ S} q` (Chinese remainder
theorem). -/
lemma card_goodResidues_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7)) :
    (goodResidues S).card ≤ ∏ q ∈ S, (q - 2) := by
  revert hS
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    calc (goodResidues ∅).card ≤ (range (∏ q ∈ (∅ : Finset ℕ), q)).card := card_filter_le _ _
      _ = 1 := by rw [Finset.prod_empty, card_range]
  | insert q S hqS ih =>
    intro hS
    have hS' : ∀ q' ∈ S, q'.Prime ∧ (q' % 8 = 1 ∨ q' % 8 = 7) :=
      fun q' hq' => hS q' (Finset.mem_insert_of_mem hq')
    have hq := hS q (Finset.mem_insert_self q S)
    have hqpos : 0 < q := hq.1.pos
    have hQpos : 0 < ∏ q' ∈ S, q' := Finset.prod_pos fun q' hq' => (hS' q' hq').1.pos
    have hcop : Nat.Coprime q (∏ q' ∈ S, q') := Nat.Coprime.prod_right fun q' hq' =>
      (Nat.coprime_primes hq.1 (hS' q' hq').1).mpr (fun h => hqS (by rw [h]; exact hq'))
    -- `r ↦ (r mod q, r mod Q')` maps the good residues modulo `q Q'` into the product
    have hmaps : ∀ r ∈ goodResidues (insert q S), (r % q, r % (∏ q' ∈ S, q')) ∈
        ((range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q])) ×ˢ goodResidues S := by
      intro r hr
      simp only [goodResidues, mem_filter] at hr
      simp only [mem_product, goodResidues, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt r hqpos, ?_⟩, Nat.mod_lt r hQpos, ?_⟩
      · intro h
        exact hr.2 q (Finset.mem_insert_self q S) (((Nat.mod_modEq r q).pow 2).symm.trans h)
      · intro q' hq' h
        have hmod : r % (∏ q' ∈ S, q') ≡ r [MOD q'] :=
          (Nat.mod_modEq r _).of_dvd (Finset.dvd_prod_of_mem (fun q' => q') hq')
        exact hr.2 q' (Finset.mem_insert_of_mem hq') ((hmod.pow 2).symm.trans h)
    -- injectivity: Chinese remainder theorem
    have hinj : Set.InjOn (fun r => (r % q, r % (∏ q' ∈ S, q')))
        (goodResidues (insert q S) : Set ℕ) := by
      intro r hr s hs hrs
      have hrs' : (r % q, r % (∏ q' ∈ S, q')) = (s % q, s % (∏ q' ∈ S, q')) := hrs
      obtain ⟨h1, h2⟩ : r % q = s % q ∧ r % (∏ q' ∈ S, q') = s % (∏ q' ∈ S, q') :=
        Prod.mk.inj hrs'
      have hmod : r ≡ s [MOD q * ∏ q' ∈ S, q'] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      have hr1 : r ∈ goodResidues (insert q S) := hr
      have hs1 : s ∈ goodResidues (insert q S) := hs
      simp only [goodResidues, mem_filter, mem_range, Finset.prod_insert hqS] at hr1 hs1
      exact Nat.ModEq.eq_of_lt_of_lt hmod hr1.1 hs1.1
    calc (goodResidues (insert q S)).card
        ≤ (((range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q])) ×ˢ goodResidues S).card :=
          card_le_card_of_injOn (fun r => (r % q, r % (∏ q' ∈ S, q')))
            (fun r hr => hmaps r hr) hinj
      _ = ((range q).filter (fun r => ¬ r ^ 2 ≡ 2 [MOD q])).card * (goodResidues S).card :=
          card_product _ _
      _ ≤ (q - 2) * ∏ q' ∈ S, (q' - 2) :=
          Nat.mul_le_mul (card_nonRoots_le hq.1 hq.2) (ih hS')
      _ = ∏ q' ∈ insert q S, (q' - 2) :=
          (Finset.prod_insert (f := fun q' => q' - 2) hqS).symm

/-- **Finite sieve**: `#{x ∈ [3, X] : no q ∈ S divides x² − 2} ≤ (⌊X/Q⌋ + 1) ∏ (q − 2)`,
by the injection `x ↦ (⌊x/Q⌋, x mod Q)` into `[0, ⌊X/Q⌋] × goodResidues S`. -/
theorem card_sieve_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))
    (X : ℕ) :
    ((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card
      ≤ (X / (∏ q ∈ S, q) + 1) * ∏ q ∈ S, (q - 2) := by
  have hQpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).1.pos
  have hmaps : ∀ x ∈ (Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2),
      (x / (∏ q ∈ S, q), x % (∏ q ∈ S, q)) ∈ range (X / (∏ q ∈ S, q) + 1) ×ˢ goodResidues S := by
    intro x hx
    rw [mem_filter, mem_Icc] at hx
    have h2x : 2 ≤ x := le_trans (by norm_num) hx.1.1
    simp only [mem_product, goodResidues, mem_filter, mem_range]
    refine ⟨Nat.lt_add_one_of_le (Nat.div_le_div_right hx.1.2), Nat.mod_lt x hQpos, ?_⟩
    intro q hq h
    have hmod : x % (∏ q ∈ S, q) ≡ x [MOD q] :=
      (Nat.mod_modEq x _).of_dvd (Finset.dvd_prod_of_mem (fun q => q) hq)
    exact hx.2 q hq ((dvd_sq_sub_two_iff h2x).mpr ((hmod.pow 2).symm.trans h))
  have hinj : Set.InjOn (fun x => (x / (∏ q ∈ S, q), x % (∏ q ∈ S, q)))
      ((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2) : Set ℕ) := by
    intro x _ y _ hxy
    have hxy' : (x / (∏ q ∈ S, q), x % (∏ q ∈ S, q)) = (y / (∏ q ∈ S, q), y % (∏ q ∈ S, q)) :=
      hxy
    obtain ⟨h1, h2⟩ : x / (∏ q ∈ S, q) = y / (∏ q ∈ S, q) ∧
        x % (∏ q ∈ S, q) = y % (∏ q ∈ S, q) := Prod.mk.inj hxy'
    calc x = (∏ q ∈ S, q) * (x / (∏ q ∈ S, q)) + x % (∏ q ∈ S, q) := (Nat.div_add_mod x _).symm
      _ = (∏ q ∈ S, q) * (y / (∏ q ∈ S, q)) + y % (∏ q ∈ S, q) := by rw [h1, h2]
      _ = y := Nat.div_add_mod y _
  calc ((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card
      ≤ (range (X / (∏ q ∈ S, q) + 1) ×ˢ goodResidues S).card :=
        card_le_card_of_injOn (fun x => (x / (∏ q ∈ S, q), x % (∏ q ∈ S, q)))
          (fun x hx => hmaps x hx) hinj
    _ = (X / (∏ q ∈ S, q) + 1) * (goodResidues S).card := by rw [card_product, card_range]
    _ ≤ (X / (∏ q ∈ S, q) + 1) * ∏ q ∈ S, (q - 2) :=
        Nat.mul_le_mul (le_refl _) (card_goodResidues_le S hS)

/-- **Finite sieve, real version**:
`#{x ∈ [3, X] : no q ∈ S divides x² − 2} ≤ X ∏ (1 − 2/q) + Q`. -/
theorem card_sieve_le_real (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))
    (X : ℕ) :
    (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ X * ∏ q ∈ S, (1 - 2 / (q : ℝ)) + ((∏ q ∈ S, q : ℕ) : ℝ) := by
  have hQpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).1.pos
  have hQ : (0 : ℝ) < ((∏ q ∈ S, q : ℕ) : ℝ) := by exact_mod_cast hQpos
  have hP0 : (0 : ℝ) ≤ ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPQn : ∏ q ∈ S, (q - 2) ≤ ∏ q ∈ S, q :=
    Finset.prod_le_prod₀ (fun q _ => Nat.zero_le (q - 2)) (fun q _ => Nat.sub_le q 2)
  have hPQ : ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) ≤ ((∏ q ∈ S, q : ℕ) : ℝ) := Nat.cast_le.mpr hPQn
  -- `∏ (q − 2) = Q ∏ (1 − 2/q)` in `ℝ`
  have hfact : ((∏ q ∈ S, (q - 2) : ℕ) : ℝ)
      = ((∏ q ∈ S, q : ℕ) : ℝ) * ∏ q ∈ S, (1 - 2 / (q : ℝ)) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have h2 : 2 ≤ q := (hS q hq).1.two_le
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (hS q hq).1.ne_zero
    rw [Nat.cast_sub h2, one_sub_div hq0, mul_div_cancel₀ _ hq0]
    norm_num
  have hdiv : ((X / (∏ q ∈ S, q) : ℕ) : ℝ) ≤ (X : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) := Nat.cast_div_le
  have hcard : (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ (((X / (∏ q ∈ S, q) : ℕ) : ℝ) + 1) * ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) := by
    exact_mod_cast card_sieve_le S hS X
  calc (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ (((X / (∏ q ∈ S, q) : ℕ) : ℝ) + 1) * ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) := hcard
    _ = ((X / (∏ q ∈ S, q) : ℕ) : ℝ) * ((∏ q ∈ S, (q - 2) : ℕ) : ℝ)
          + ((∏ q ∈ S, (q - 2) : ℕ) : ℝ) := by ring
    _ ≤ (X : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) * ((∏ q ∈ S, (q - 2) : ℕ) : ℝ)
          + ((∏ q ∈ S, q : ℕ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hdiv hP0) hPQ
    _ = X * ∏ q ∈ S, (1 - 2 / (q : ℝ)) + ((∏ q ∈ S, q : ℕ) : ℝ) := by
        rw [hfact, ← mul_assoc, div_mul_cancel₀ _ hQ.ne']

/-- `∏ (1 − 2/q) ≤ exp(−2 ∑ 1/q)` for `q ≥ 2`, since `1 + t ≤ exp t`. -/
lemma prod_one_sub_le_exp (S : Finset ℕ) (hS : ∀ q ∈ S, 2 ≤ q) :
    ∏ q ∈ S, (1 - 2 / (q : ℝ)) ≤ Real.exp (-2 * ∑ q ∈ S, 1 / (q : ℝ)) := by
  have h : Real.exp (-2 * ∑ q ∈ S, 1 / (q : ℝ)) = ∏ q ∈ S, Real.exp (-2 * (1 / (q : ℝ))) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h]
  refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q _ => ?_)
  · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hS q hq
    have hq0 : (0 : ℝ) < q := by linarith
    have hle : 2 / (q : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hq0]
      linarith
    linarith
  · have e : 1 - 2 / (q : ℝ) = -2 * (1 / (q : ℝ)) + 1 := by ring
    rw [e]
    exact Real.add_one_le_exp _

/-- **Finite sieve, form used**:
`#{x ∈ [3, X] : no q ∈ S divides x² − 2} ≤ X exp(−2 ∑ 1/q) + Q`. -/
theorem card_sieve_le_exp (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))
    (X : ℕ) :
    (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ X * Real.exp (-2 * ∑ q ∈ S, 1 / (q : ℝ)) + ((∏ q ∈ S, q : ℕ) : ℝ) := by
  have h1 := card_sieve_le_real S hS X
  have h2 := prod_one_sub_le_exp S (fun q hq => (hS q hq).1.two_le)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
  linarith

end Erdos372Project

/-! ### Upstream module `Erdos372/ChebyshevStep.lean` -/

/-!
# Chebyshev step on `∏ (x² − 2)` (Section 7 of the article)

Notation: `f(x) = x² − 2`, `I = [3, X]`, `A_X = {x ∈ I : P(f(x)) > X + 1}` (`setA X`, the set of
`DensityHypothesis`), `N_X(d) = #{x ∈ I : d ∣ f(x)}` (`rootsUpTo X d`, `Roots.lean`).

* `smoothWeight X d = Λ(d)` if `d ≤ X + 1` or `d` is not prime, `0` otherwise; the smooth part
  `sm X x = ∑_{d ∣ f(x)} smoothWeight X d` is the logarithm of the part of `f(x)` made of the
  primes `≤ X + 1`: `sm_le_log` (`sm ≤ log f(x)`), `sm_eq_log` (equality if `x ∉ A_X`),
  `log_le_sm` (`log q ≤ sm` for every prime `q ≤ X + 1` that divides `f(x)`);
* `sum_sm_eq`: `∑_{x ∈ I} sm X x = ∑_{d ≤ X²} smoothWeight X d · N_X(d)` (exchange of sums);
* `sum_sm_le`: `∑_{x ∈ I} sm X x ≤ X log X + C X`. For `d ≤ X + 1`, the local bound of `Roots.lean`
  and Lemma 4.9; for `d > X + 1`, `d` is not prime, `N_X(d) ≤ 2` and
  `∑_{d ≤ X², d not prime} Λ(d) = ψ(X²) − θ(X²) ≤ C X` (Mathlib);
* `sum_log_ge`: `∑_{x ∈ I} log f(x) ≥ 2 X log X − 3 X` (`f(x) ≥ x²/2`, Stirling's lower bound);
* `star_inequality` (★): `X log X − C X + ∑_{x ∈ A_X} sm X x ≤ 2 log X · |A_X|`.

Numerical check done beforehand: `scripts/check_chebyshev_step.py`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the critique and the Lean plan of Claude Fable 5.2 (round 2); checked
by `lake build` and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

open _root_.Finset
open scoped ArithmeticFunction.vonMangoldt

/- ### The smooth part -/

/-- Weight of `d` in the smooth part: `Λ(d)` if `d ≤ X + 1` or `d` is not prime. -/
noncomputable def smoothWeight (X d : ℕ) : ℝ := if d ≤ X + 1 ∨ ¬ d.Prime then Λ d else 0

/-- Smooth part of `x² − 2`, as a logarithm: `∑_{d ∣ x² − 2} smoothWeight X d`. -/
noncomputable def sm (X x : ℕ) : ℝ := ∑ d ∈ (x ^ 2 - 2).divisors, smoothWeight X d

/-- `A_X = {x ∈ [3, X] : P(x² − 2) > X + 1}`, the set of `DensityHypothesis`. -/
def setA (X : ℕ) : Finset ℕ := (Icc 3 X).filter (fun x => X + 1 < Nat.maxPrimeFac (x ^ 2 - 2))

lemma smoothWeight_nonneg (X d : ℕ) : 0 ≤ smoothWeight X d := by
  unfold smoothWeight
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_refl 0

lemma sm_nonneg (X x : ℕ) : 0 ≤ sm X x := sum_nonneg fun d _ => smoothWeight_nonneg X d

/-- If `P(x² − 2) ≤ X + 1`, the smooth part is the whole of `log (x² − 2)`. -/
lemma sm_eq_log {X x : ℕ} (hx : 2 ≤ x) (h : ¬ X + 1 < Nat.maxPrimeFac (x ^ 2 - 2)) :
    sm X x = Real.log ((x ^ 2 - 2 : ℕ) : ℝ) := by
  have h4 : 4 ≤ x ^ 2 := by nlinarith
  have hne : x ^ 2 - 2 ≠ 0 := by omega
  rw [sm, ← ArithmeticFunction.vonMangoldt_sum]
  refine sum_congr rfl fun d hd => ?_
  have hcond : d ≤ X + 1 ∨ ¬ d.Prime := by
    by_cases hp : d.Prime
    · left
      have hdvd : d ∣ x ^ 2 - 2 := (Nat.mem_divisors.mp hd).1
      have := Nat.le_maxPrimeFac hne hp hdvd
      omega
    · right
      exact hp
  rw [smoothWeight, ite_eq_left hcond]

/-- `log q ≤ sm X x` for every prime `q ≤ X + 1` that divides `x² − 2`. -/
lemma log_le_sm {X x q : ℕ} (hx : 2 ≤ x) (hq : q.Prime) (hqX : q ≤ X + 1)
    (hd : q ∣ x ^ 2 - 2) : Real.log q ≤ sm X x := by
  have h4 : 4 ≤ x ^ 2 := by nlinarith
  have hne : x ^ 2 - 2 ≠ 0 := by omega
  have hmem : q ∈ (x ^ 2 - 2).divisors := Nat.mem_divisors.mpr ⟨hd, hne⟩
  have hw : smoothWeight X q = Real.log q := by
    rw [smoothWeight, ite_eq_left (Or.inl hqX : q ≤ X + 1 ∨ ¬ q.Prime),
      ArithmeticFunction.vonMangoldt_apply_prime hq]
  rw [← hw, sm]
  exact single_le_sum (fun d _ => smoothWeight_nonneg X d) hmem

/- ### Exchange of sums -/

/-- `∑_{x ∈ [3, X]} sm X x = ∑_{d ≤ X²} smoothWeight X d · N_X(d)`. -/
lemma sum_sm_eq (X : ℕ) :
    ∑ x ∈ Icc 3 X, sm X x = ∑ d ∈ Ioc 0 (X ^ 2), smoothWeight X d * (rootsUpTo X d).card := by
  -- for `x ∈ [3, X]`, the divisors of `x² − 2` are the `d ∈ ]0, X²]` that divide it
  have hdiv : ∀ x ∈ Icc 3 X,
      (x ^ 2 - 2).divisors = (Ioc 0 (X ^ 2)).filter (fun d => d ∣ x ^ 2 - 2) := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have h9 : 9 ≤ x ^ 2 := by nlinarith
    have hpos : 0 < x ^ 2 - 2 := by omega
    have hle : x ^ 2 - 2 ≤ X ^ 2 := by
      have := Nat.pow_le_pow_left hx'.2 2
      omega
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, le_trans (Nat.le_of_dvd hpos hd) hle⟩, hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨hd, hpos.ne'⟩
  calc ∑ x ∈ Icc 3 X, sm X x
      = ∑ x ∈ Icc 3 X, ∑ d ∈ Ioc 0 (X ^ 2), if d ∣ x ^ 2 - 2 then smoothWeight X d else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [sm, hdiv x hx, sum_filter]
    _ = ∑ d ∈ Ioc 0 (X ^ 2), ∑ x ∈ Icc 3 X, if d ∣ x ^ 2 - 2 then smoothWeight X d else 0 :=
        sum_comm
    _ = ∑ d ∈ Ioc 0 (X ^ 2), smoothWeight X d * (rootsUpTo X d).card := by
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, rootsUpTo]

/- ### Upper bound for `∑ sm` (Proposition 7.3) -/

/-- **Proposition 7.3**: `∑_{x ∈ [3, X]} sm X x ≤ X log X + C X`. -/
theorem sum_sm_le : ∃ C : ℝ, ∀ X : ℕ, 3 ≤ X →
    ∑ x ∈ Icc 3 X, sm X x ≤ X * Real.log X + C * X := by
  obtain ⟨C₁, hC₁⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨1 + (7 * Real.log 4 + 34) + 4 * (Real.log 4 + 4) + 2 * max C₁ 0, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX1 : X + 1 ≤ X ^ 2 := by nlinarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [sum_sm_eq, ← sum_Ioc_consecutive _ (Nat.zero_le (X + 1)) hX1]
  -- (1) the `d ≤ X + 1`: local bound and Lemma 4.9
  have h1 : ∑ d ∈ Ioc 0 (X + 1), smoothWeight X d * (rootsUpTo X d).card
      ≤ X * (Real.log ((X + 1 : ℕ) : ℝ) + (7 * Real.log 4 + 34))
        + 2 * ((Real.log 4 + 4) * ((X + 1 : ℕ) : ℝ)) := by
    have hloc : ∑ d ∈ Ioc 0 (X + 1), smoothWeight X d * (rootsUpTo X d).card
        ≤ ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d * ((X : ℝ) / d + 1) := by
      refine sum_le_sum fun d hd => ?_
      rw [smoothWeight, ite_eq_left (Or.inl (mem_Ioc.mp hd).2 : d ≤ X + 1 ∨ ¬ d.Prime)]
      exact vonMangoldt_mul_card_rootsUpTo_le X d
    have hsplit : ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d * ((X : ℝ) / d + 1)
        = X * ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d / d
          + ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      ring
    have hU := sum_one_add_chi_vonMangoldt_le (N := X + 1) (by omega)
    have hU' := mul_le_mul_of_nonneg_left hU hX0.le
    have hψ : ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d
        ≤ 2 * ((Real.log 4 + 4) * ((X + 1 : ℕ) : ℝ)) := by
      calc ∑ d ∈ Ioc 0 (X + 1), (1 + chi d) * Λ d ≤ ∑ d ∈ Ioc 0 (X + 1), 2 * Λ d := by
            refine sum_le_sum fun d _ => ?_
            have hc := (abs_le.mp (abs_chi_le_one d)).2
            have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
            nlinarith
        _ = 2 * ∑ d ∈ Ioc 0 (X + 1), Λ d := by rw [mul_sum]
        _ ≤ 2 * ((Real.log 4 + 4) * ((X + 1 : ℕ) : ℝ)) := by
            have := sum_vonMangoldt_le (X + 1)
            linarith
    linarith
  -- (2) the `d > X + 1`: `d` not prime, `N_X(d) ≤ 2`, and `ψ(X²) − θ(X²) ≤ C₁ X`
  have h2 : ∑ d ∈ Ioc (X + 1) (X ^ 2), smoothWeight X d * (rootsUpTo X d).card
      ≤ 2 * (max C₁ 0 * X) := by
    have hterm : ∀ d ∈ Ioc (X + 1) (X ^ 2), smoothWeight X d * (rootsUpTo X d).card
        ≤ 2 * (if ¬ d.Prime then Λ d else 0) := by
      intro d hd
      have hdX : X + 1 < d := (mem_Ioc.mp hd).1
      by_cases hp : d.Prime
      · have hc : ¬ (d ≤ X + 1 ∨ ¬ d.Prime) := by
          rintro (h' | h')
          · omega
          · exact h' hp
        have h0 : smoothWeight X d = 0 := by rw [smoothWeight, ite_eq_right hc]
        rw [h0, ite_eq_right (not_not.mpr hp)]
        simp
      · rw [smoothWeight, ite_eq_left (Or.inr hp : d ≤ X + 1 ∨ ¬ d.Prime), ite_eq_left hp]
        by_cases hpp : IsPrimePow d
        · have hN : ((rootsUpTo X d).card : ℝ) ≤ 2 := by
            exact_mod_cast card_rootsUpTo_le_two hpp (by omega)
          have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          calc Λ d * ((rootsUpTo X d).card : ℝ) ≤ Λ d * 2 := mul_le_mul_of_nonneg_left hN hΛ
            _ = 2 * Λ d := mul_comm _ _
        · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
          simp
    have hsub : ∑ d ∈ Ioc (X + 1) (X ^ 2), 2 * (if ¬ d.Prime then Λ d else 0)
        ≤ ∑ d ∈ Ioc 0 (X ^ 2), 2 * (if ¬ d.Prime then Λ d else 0) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro d hd
        rw [mem_Ioc] at hd ⊢
        omega
      · intro d _ _
        have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
        split_ifs <;> linarith
    have hpt : ∑ d ∈ Ioc 0 (X ^ 2), (if ¬ d.Prime then Λ d else 0)
        = Chebyshev.psi ((X ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((X ^ 2 : ℕ) : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    have hC : Chebyshev.psi ((X ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((X ^ 2 : ℕ) : ℝ)
        ≤ max C₁ 0 * X := by
      have h := hC₁ ((X ^ 2 : ℕ) : ℝ)
      have hsq : Real.sqrt ((X ^ 2 : ℕ) : ℝ) = X := by
        rw [Nat.cast_pow, Real.sqrt_sq hX0.le]
      rw [hsq] at h
      have : C₁ * X ≤ max C₁ 0 * X := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hX0.le
      linarith
    calc ∑ d ∈ Ioc (X + 1) (X ^ 2), smoothWeight X d * (rootsUpTo X d).card
        ≤ ∑ d ∈ Ioc (X + 1) (X ^ 2), 2 * (if ¬ d.Prime then Λ d else 0) := sum_le_sum hterm
      _ ≤ ∑ d ∈ Ioc 0 (X ^ 2), 2 * (if ¬ d.Prime then Λ d else 0) := hsub
      _ = 2 * (Chebyshev.psi ((X ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((X ^ 2 : ℕ) : ℝ)) := by
          rw [← mul_sum, hpt]
      _ ≤ 2 * (max C₁ 0 * X) := by linarith
  -- (3) `log (X + 1) ≤ log X + 1` and `X + 1 ≤ 2X`
  have hX2 : ((X + 1 : ℕ) : ℝ) ≤ 2 * X := by
    push_cast
    have : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    linarith
  have hlog : Real.log ((X + 1 : ℕ) : ℝ) ≤ Real.log X + 1 := by
    have h := Real.log_le_log (by positivity) hX2
    rw [Real.log_mul (by norm_num) hX0.ne'] at h
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hlog' := mul_le_mul_of_nonneg_left hlog hX0.le
  have hX2' := mul_le_mul_of_nonneg_left hX2 (by linarith : (0 : ℝ) ≤ Real.log 4 + 4)
  linarith

/- ### Lower bound for `∑ log (x² − 2)` -/

/-- `∑_{x ≤ n} log x = log n!`. -/
lemma sum_log_eq_log_factorial (n : ℕ) :
    ∑ x ∈ Ioc 0 n, Real.log x = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

/-- `∑_{x ∈ [3, X]} log (x² − 2) ≥ 2 X log X − 3 X`. -/
lemma sum_log_ge {X : ℕ} (hX : 3 ≤ X) :
    2 * X * Real.log X - 3 * X ≤ ∑ x ∈ Icc 3 X, Real.log ((x ^ 2 - 2 : ℕ) : ℝ) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  -- term by term: `log (x² − 2) ≥ 2 log x − log 2`, since `x² − 2 ≥ x²/2`
  have hterm : ∀ x ∈ Icc 3 X,
      2 * Real.log x - Real.log 2 ≤ Real.log ((x ^ 2 - 2 : ℕ) : ℝ) := by
    intro x hx
    have hx3 : 3 ≤ x := (mem_Icc.mp hx).1
    have hx2 : 2 ≤ x ^ 2 := by nlinarith
    have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx3
    have hcast : ((x ^ 2 - 2 : ℕ) : ℝ) = (x : ℝ) ^ 2 - 2 :=
      (Nat.cast_sub hx2).trans (by norm_num)
    rw [hcast]
    have h1 : (x : ℝ) ^ 2 / 2 ≤ (x : ℝ) ^ 2 - 2 := by nlinarith
    have h2 : 0 < (x : ℝ) ^ 2 / 2 := by positivity
    have h3 : Real.log ((x : ℝ) ^ 2 / 2) = 2 * Real.log x - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
      norm_num
    rw [← h3]
    exact Real.log_le_log h2 h1
  -- `∑_{x ∈ [3, X]} log x = log X! − log 2`
  have hIcc : Icc 3 X = Ioc 2 X := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  have hsplit : ∑ x ∈ Ioc 0 X, Real.log x = Real.log 2 + ∑ x ∈ Icc 3 X, Real.log x := by
    rw [hIcc, ← sum_Ioc_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ X)]
    congr 1
    norm_num [sum_Ioc_zero_eq_range, Finset.sum_range_succ]
  have hcalc : ∑ x ∈ Icc 3 X, (2 * Real.log x - Real.log 2)
      = 2 * ∑ x ∈ Icc 3 X, Real.log x - X * Real.log 2 + 2 * Real.log 2 := by
    have hcard : ((Icc 3 X).card : ℝ) = (X : ℝ) - 2 := by
      have h3X : 3 ≤ X + 1 := by omega
      rw [Nat.card_Icc, Nat.cast_sub h3X]
      push_cast
      ring
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard]
    ring
  have hsum := sum_le_sum hterm
  have hfact := sum_log_eq_log_factorial X
  have hst := Stirling.le_log_factorial_stirling (n := X) (by omega)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hXlog2 : (X : ℝ) * Real.log 2 ≤ X * 1 := mul_le_mul_of_nonneg_left hlog2 hX0.le
  linarith

/- ### The inequality (★) (Proposition 7.5) -/

/-- **(★)**: `X log X − C X + ∑_{x ∈ A_X} sm X x ≤ 2 log X · |A_X|` for `X ≥ 3`. -/
theorem star_inequality : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X →
    X * Real.log X - C * X + ∑ x ∈ setA X, sm X x ≤ 2 * Real.log X * (setA X).card := by
  obtain ⟨C, hC⟩ := sum_sm_le
  refine ⟨max C 0 + 3, by have := le_max_right C 0; linarith, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  -- `log (x² − 2) ≤ 2 log X` for `x ∈ [3, X]`
  have hlogf : ∀ x ∈ Icc 3 X, Real.log ((x ^ 2 - 2 : ℕ) : ℝ) ≤ 2 * Real.log X := by
    intro x hx
    have hx' := mem_Icc.mp hx
    have h9 : 9 ≤ x ^ 2 := by nlinarith
    have hpos : 0 < x ^ 2 - 2 := by omega
    have hle : x ^ 2 - 2 ≤ X ^ 2 := by
      have := Nat.pow_le_pow_left hx'.2 2
      omega
    have hposR : (0 : ℝ) < ((x ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hleR : ((x ^ 2 - 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by exact_mod_cast hle
    calc Real.log ((x ^ 2 - 2 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log hposR hleR
      _ = 2 * Real.log X := (Real.log_pow (X : ℝ) 2).trans (by norm_num)
  -- `∑_I log f = ∑_I sm + ∑_A (log f − sm)`: outside `A`, `sm = log f`
  have hsplit : ∑ x ∈ Icc 3 X, Real.log ((x ^ 2 - 2 : ℕ) : ℝ)
      = ∑ x ∈ Icc 3 X, sm X x + ∑ x ∈ setA X, (Real.log ((x ^ 2 - 2 : ℕ) : ℝ) - sm X x) := by
    rw [setA, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have h2x : 2 ≤ x := le_trans (by norm_num) (mem_Icc.mp hx).1
    split_ifs with h
    · ring
    · rw [sm_eq_log h2x h]
      ring
  have hA : ∑ x ∈ setA X, (Real.log ((x ^ 2 - 2 : ℕ) : ℝ) - sm X x)
      ≤ 2 * Real.log X * (setA X).card - ∑ x ∈ setA X, sm X x := by
    calc ∑ x ∈ setA X, (Real.log ((x ^ 2 - 2 : ℕ) : ℝ) - sm X x)
        ≤ ∑ x ∈ setA X, (2 * Real.log X - sm X x) := by
          refine sum_le_sum fun x hx => ?_
          have hxI : x ∈ Icc 3 X := (mem_filter.mp hx).1
          linarith [hlogf x hxI]
      _ = 2 * Real.log X * (setA X).card - ∑ x ∈ setA X, sm X x := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
          ring
  have hlow := sum_log_ge hX
  have hup := hC X hX
  have hCX : C * X ≤ max C 0 * X := mul_le_mul_of_nonneg_right (le_max_left C 0) hX0
  linarith

end Erdos372Project

/-! ### Upstream module `Erdos372/Blocks.lean` -/

/-!
# Blocks of primes `q ≡ ±1 (mod 8)` (Section 8 of the article)

We build, for every `K`, a finite set `S` of primes `q ≡ ±1 (mod 8)`, all `> K`, with
`∑_{q ∈ S} 1/q ≥ 1` (this is what the sieve of `Density.lean` needs).

* `sum_vonMangoldt_div_ge`: `∑_{d ≤ N} Λ(d)/d ≥ log N − 1` (Mertens for `Λ`, lower bound:
  `log N! = ∑_{d ≤ N} Λ(d) ⌊N/d⌋ ≤ N ∑ Λ(d)/d` and Stirling);
* `sum_block_ge`: `∑_{N < d ≤ N²} (1 + χ₈(d)) Λ(d)/d ≥ log N − (13 log 4 + 65)` (with the
  previous lower bound, Lemma 4.7 at `N²` and Lemma 4.9 at `N`);
* `sum_block_le`: the same sum is at most `4 log N ∑_{q ∈ blockPrimes N} 1/q + 2B` if
  `ψ(N²) − θ(N²) ≤ B N`: a prime `q ≡ ±1 (mod 8)` of the block weighs at most `4 log N / q`, a
  prime `q ≡ ±3 (mod 8)` weighs nothing, and the prime powers that are not prime cost at most
  `2 (ψ − θ)(N²)/N`;
* `block_ge`: `∑_{q ∈ blockPrimes N} 1/q ≥ 1/8` for `N` large enough (Mathlib:
  `ψ(x) − θ(x) ≤ C √x`);
* `exists_primeSet`: by induction, successive disjoint blocks give the set `S`.

Numerical check done beforehand: `scripts/check_blocks.py`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the critique and the Lean plan of Claude Fable 5.2 (round 2); checked
by `lake build` and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

open _root_.Finset
open scoped ArithmeticFunction.vonMangoldt

/- ### Mertens for `Λ`, lower bound -/

/-- `∑_{d ≤ N} Λ(d) ⌊N/d⌋ = ∑_{n ≤ N} log n`, since `log = Λ ∗ 1`. -/
lemma sum_vonMangoldt_mul_div_eq (N : ℕ) :
    ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) = ∑ n ∈ Ioc 0 N, Real.log n := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.vonMangoldt_sum]

/-- **Mertens for `Λ`, lower bound**: `log N − 1 ≤ ∑_{d ≤ N} Λ(d)/d` for `N ≥ 1`. -/
theorem sum_vonMangoldt_div_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ d ∈ Ioc 0 N, Λ d / d := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) ≤ N * ∑ d ∈ Ioc 0 N, Λ d / d := by
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = N * (Λ d / d) := by ring
  have h2 := sum_vonMangoldt_mul_div_eq N
  have h3 := sum_log_eq_log_factorial N
  have hst := Stirling.le_log_factorial_stirling (n := N) (by omega)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have key : (N : ℝ) * (Real.log N - 1) ≤ N * ∑ d ∈ Ioc 0 N, Λ d / d := by
    linarith
  exact le_of_mul_le_mul_left key hN'

/- ### Lower bound on a block `]N, N²]` -/

/-- **Lower bound on a block**: for `N ≥ 1`,
`log N − (13 log 4 + 65) ≤ ∑_{N < d ≤ N²} (1 + χ₈(d)) Λ(d)/d`. -/
theorem sum_block_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - (13 * Real.log 4 + 65) ≤ ∑ d ∈ Ioc N (N ^ 2), (1 + chi d) * Λ d / d := by
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h1N2 : 1 ≤ N ^ 2 := le_trans hN hNN
  have hsplit : ∑ d ∈ Ioc 0 N, (1 + chi d) * Λ d / d
      + ∑ d ∈ Ioc N (N ^ 2), (1 + chi d) * Λ d / d
      = ∑ d ∈ Ioc 0 (N ^ 2), (1 + chi d) * Λ d / d :=
    sum_Ioc_consecutive _ (Nat.zero_le N) hNN
  have hdec : ∑ d ∈ Ioc 0 (N ^ 2), (1 + chi d) * Λ d / d
      = ∑ d ∈ Ioc 0 (N ^ 2), Λ d / d + ∑ d ∈ Ioc 0 (N ^ 2), fChi d := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [fChi_apply]
    ring
  have hup := sum_one_add_chi_vonMangoldt_le hN
  have hM := sum_vonMangoldt_div_ge h1N2
  have hF := (abs_le.mp (abs_sum_fChi_le (N ^ 2))).1
  have hlog : Real.log ((N ^ 2 : ℕ) : ℝ) = 2 * Real.log N := by
    rw [Nat.cast_pow]
    exact (Real.log_pow (N : ℝ) 2).trans (by norm_num)
  linarith

/- ### Upper bound on a block -/

/-- The primes `q ≡ ±1 (mod 8)` of `]N, N²]`. -/
def blockPrimes (N : ℕ) : Finset ℕ :=
  (Ioc N (N ^ 2)).filter (fun q => q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))

lemma mem_blockPrimes {N q : ℕ} :
    q ∈ blockPrimes N ↔ (N < q ∧ q ≤ N ^ 2) ∧ q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) := by
  simp only [blockPrimes, Finset.mem_filter, Finset.mem_Ioc]

/-- For a prime `q ≠ 2`, `1 + χ₈(q)` is `2` if `q ≡ ±1 (mod 8)` and `0` otherwise. -/
lemma one_add_chi_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    1 + chi q = if q % 8 = 1 ∨ q % 8 = 7 then 2 else 0 := by
  have hodd : ¬ q % 2 = 0 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  rw [chi_eq, ite_eq_right hodd]
  split_ifs <;> norm_num

/-- Prime term of a block: `(1 + χ₈(q)) Λ(q)/q ≤ 4 log N · 1/q` if `q ≡ ±1 (mod 8)`, and `0`
otherwise (for `N ≥ 2`, so `q ≠ 2`). -/
lemma prime_term_le {N d : ℕ} (hN : 2 ≤ N) (hd : d ∈ Ioc N (N ^ 2)) :
    (if d.Prime then (1 + chi d) * Λ d / d else 0)
      ≤ 4 * Real.log N * (if d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7) then 1 / (d : ℝ) else 0) := by
  have hNd : N < d := (mem_Ioc.mp hd).1
  have hdN : d ≤ N ^ 2 := (mem_Ioc.mp hd).2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  by_cases hp : d.Prime
  · have hd2 : d ≠ 2 := by omega
    have hchi := one_add_chi_prime hp hd2
    by_cases h8 : d % 8 = 1 ∨ d % 8 = 7
    · have hc : d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7) := ⟨hp, h8⟩
      rw [ite_eq_left hp, ite_eq_left hc, hchi, ite_eq_left h8, ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlogd : Real.log d ≤ 2 * Real.log N := by
        have h1 : (d : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hdN
        calc Real.log d ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hd0 h1
          _ = 2 * Real.log N := (Real.log_pow (N : ℝ) 2).trans (by norm_num)
      have hinv : 0 ≤ 1 / (d : ℝ) := by positivity
      calc 2 * Real.log d / d = 2 * Real.log d * (1 / d) := by ring
        _ ≤ 4 * Real.log N * (1 / d) := mul_le_mul_of_nonneg_right (by linarith) hinv
    · have hc : ¬ (d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7)) := fun h => h8 h.2
      rw [ite_eq_left hp, ite_eq_right hc, hchi, ite_eq_right h8]
      simp
  · have hc : ¬ (d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7)) := fun h => hp h.1
    rw [ite_eq_right hp, ite_eq_right hc]
    simp

/-- Non-prime term of a block: `(1 + χ₈(d)) Λ(d)/d ≤ (2/N) Λ(d)` for `d > N`. -/
lemma nonprime_term_le {N d : ℕ} (hN : 2 ≤ N) (hd : d ∈ Ioc N (N ^ 2)) :
    (if ¬ d.Prime then (1 + chi d) * Λ d / d else 0)
      ≤ 2 / (N : ℝ) * (if ¬ d.Prime then Λ d else 0) := by
  by_cases hp : d.Prime
  · simp [hp]
  · rw [ite_eq_left hp, ite_eq_left hp]
    have hNd : N < d := (mem_Ioc.mp hd).1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNdR : (N : ℝ) ≤ d := by exact_mod_cast hNd.le
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hc1 := (abs_le.mp (abs_chi_le_one d)).1
    have hc2 := (abs_le.mp (abs_chi_le_one d)).2
    have h1 : (1 + chi d) * Λ d ≤ 2 * Λ d := by nlinarith
    have h2 : 0 ≤ (1 + chi d) * Λ d := mul_nonneg (by linarith) hΛ
    calc (1 + chi d) * Λ d / d ≤ (1 + chi d) * Λ d / N := div_le_div_of_nonneg_left h2 hN0 hNdR
      _ ≤ 2 * Λ d / N := div_le_div_of_nonneg_right h1 hN0.le
      _ = 2 / (N : ℝ) * Λ d := by ring

/-- `∑_{d ≤ M, d not prime} Λ(d) = ψ(M) − θ(M)` (Mathlib). -/
lemma sum_not_prime_eq (M : ℕ) :
    ∑ d ∈ Ioc 0 M, (if ¬ d.Prime then Λ d else 0)
      = Chebyshev.psi (M : ℝ) - Chebyshev.theta (M : ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]

/-- **Upper bound on a block**: if `ψ(N²) − θ(N²) ≤ B N` and `N ≥ 2`, then
`∑_{N < d ≤ N²} (1 + χ₈(d)) Λ(d)/d ≤ 4 log N ∑_{q ∈ blockPrimes N} 1/q + 2B`. -/
theorem sum_block_le {N : ℕ} (hN : 2 ≤ N) {B : ℝ}
    (hψ : Chebyshev.psi ((N ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((N ^ 2 : ℕ) : ℝ) ≤ B * N) :
    ∑ d ∈ Ioc N (N ^ 2), (1 + chi d) * Λ d / d
      ≤ 4 * Real.log N * ∑ q ∈ blockPrimes N, 1 / (q : ℝ) + 2 * B := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- prime part and non-prime part
  have hdec : ∑ d ∈ Ioc N (N ^ 2), (1 + chi d) * Λ d / d
      = ∑ d ∈ Ioc N (N ^ 2), (if d.Prime then (1 + chi d) * Λ d / d else 0)
        + ∑ d ∈ Ioc N (N ^ 2), (if ¬ d.Prime then (1 + chi d) * Λ d / d else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    by_cases hp : d.Prime
    · rw [ite_eq_left hp, ite_eq_right (not_not.mpr hp), add_zero]
    · rw [ite_eq_right hp, ite_eq_left hp, zero_add]
  have hP : ∑ d ∈ Ioc N (N ^ 2), (if d.Prime then (1 + chi d) * Λ d / d else 0)
      ≤ 4 * Real.log N * ∑ q ∈ blockPrimes N, 1 / (q : ℝ) := by
    calc ∑ d ∈ Ioc N (N ^ 2), (if d.Prime then (1 + chi d) * Λ d / d else 0)
        ≤ ∑ d ∈ Ioc N (N ^ 2),
            4 * Real.log N * (if d.Prime ∧ (d % 8 = 1 ∨ d % 8 = 7) then 1 / (d : ℝ) else 0) :=
          sum_le_sum fun d hd => prime_term_le hN hd
      _ = 4 * Real.log N * ∑ q ∈ blockPrimes N, 1 / (q : ℝ) := by
          rw [← mul_sum, blockPrimes, sum_filter]
  have hNP : ∑ d ∈ Ioc N (N ^ 2), (if ¬ d.Prime then (1 + chi d) * Λ d / d else 0)
      ≤ 2 * B := by
    calc ∑ d ∈ Ioc N (N ^ 2), (if ¬ d.Prime then (1 + chi d) * Λ d / d else 0)
        ≤ ∑ d ∈ Ioc N (N ^ 2), 2 / (N : ℝ) * (if ¬ d.Prime then Λ d else 0) :=
          sum_le_sum fun d hd => nonprime_term_le hN hd
      _ = 2 / (N : ℝ) * ∑ d ∈ Ioc N (N ^ 2), (if ¬ d.Prime then Λ d else 0) := by
          rw [mul_sum]
      _ ≤ 2 / (N : ℝ) * ∑ d ∈ Ioc 0 (N ^ 2), (if ¬ d.Prime then Λ d else 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro d hd
            rw [mem_Ioc] at hd ⊢
            omega
          · intro d _ _
            have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
            split_ifs <;> linarith
      _ = 2 / (N : ℝ) * (Chebyshev.psi ((N ^ 2 : ℕ) : ℝ)
            - Chebyshev.theta ((N ^ 2 : ℕ) : ℝ)) := by
          rw [sum_not_prime_eq]
      _ ≤ 2 / (N : ℝ) * (B * N) := mul_le_mul_of_nonneg_left hψ (by positivity)
      _ = 2 * B * ((N : ℝ) / N) := by ring
      _ = 2 * B := by rw [div_self hN0.ne', mul_one]
  rw [hdec]
  linarith

/- ### A block far enough weighs at least `1/8` -/

/-- **Blocks**: there is `N₀` such that `∑_{q ∈ blockPrimes N} 1/q ≥ 1/8` for every `N ≥ N₀`. -/
theorem block_ge : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (1 : ℝ) / 8 ≤ ∑ q ∈ blockPrimes N, 1 / (q : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hB0 : 0 ≤ max C₁ 0 := le_max_right C₁ 0
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ C = 13 * Real.log 4 + 65 + 2 * max C₁ 0 :=
    ⟨_, by linarith, rfl⟩
  refine ⟨max 2 ⌈Real.exp (2 * C)⌉₊, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hexp : Real.exp (2 * C) ≤ N := by
    have h1 := Nat.le_ceil (Real.exp (2 * C))
    have h2 : ⌈Real.exp (2 * C)⌉₊ ≤ N := le_trans (le_max_right _ _) hN
    have h2' : (⌈Real.exp (2 * C)⌉₊ : ℝ) ≤ N := by exact_mod_cast h2
    linarith
  have hlogN : 2 * C ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  -- `ψ(N²) − θ(N²) ≤ max C₁ 0 · N`
  have hψ : Chebyshev.psi ((N ^ 2 : ℕ) : ℝ) - Chebyshev.theta ((N ^ 2 : ℕ) : ℝ)
      ≤ max C₁ 0 * N := by
    have h := hC₁ ((N ^ 2 : ℕ) : ℝ)
    have hsq : Real.sqrt ((N ^ 2 : ℕ) : ℝ) = N := by
      rw [Nat.cast_pow, Real.sqrt_sq hN0.le]
    rw [hsq] at h
    have : C₁ * N ≤ max C₁ 0 * N := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hN0.le
    linarith
  have hlow := sum_block_ge (by omega : 1 ≤ N)
  have hup := sum_block_le hN2 hψ
  have hpos : 0 < Real.log N := by linarith
  have key : Real.log N * (1 / 8) ≤ Real.log N * ∑ q ∈ blockPrimes N, 1 / (q : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left key hpos

/- ### Finite set of primes for the sieve -/

/-- For all `K` and `m`, there is a finite set `S` of primes `q ≡ ±1 (mod 8)`, all `> K`, with
`∑_{q ∈ S} 1/q ≥ m/8`: we add a block `]N, N²]` beyond `K` and `S`. -/
theorem exists_primeSet_aux (K m : ℕ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧ K < q)
      ∧ (m : ℝ) / 8 ≤ ∑ q ∈ S, 1 / (q : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := block_ge
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, hsum⟩ := ih
    obtain ⟨N, hN₀N, hKN, hSN⟩ : ∃ N : ℕ, N₀ ≤ N ∧ K ≤ N ∧ ∀ q ∈ S, q ≤ N :=
      ⟨max N₀ (max K (S.sup id)), le_max_left _ _,
        le_trans (le_max_left K (S.sup id)) (le_max_right N₀ _),
        fun q hq => le_trans (Finset.le_sup (f := id) hq)
          (le_trans (le_max_right K (S.sup id)) (le_max_right N₀ _))⟩
    have hdisj : Disjoint S (blockPrimes N) := by
      rw [Finset.disjoint_left]
      intro q hqS hqB
      have h1 : N < q := (mem_blockPrimes.mp hqB).1.1
      have h2 := hSN q hqS
      omega
    refine ⟨S ∪ blockPrimes N, fun q hq => ?_, ?_⟩
    · rcases Finset.mem_union.mp hq with h | h
      · exact hS q h
      · have h' := mem_blockPrimes.mp h
        have h1 : N < q := h'.1.1
        exact ⟨h'.2.1, h'.2.2, by omega⟩
    · rw [Finset.sum_union hdisj]
      have hB := hN₀ N hN₀N
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      linarith

/-- **Set of primes for the sieve**: for every `K`, there is a finite set `S` of primes
`q ≡ ±1 (mod 8)`, all `> K`, with `∑_{q ∈ S} 1/q ≥ 1`. -/
theorem exists_primeSet (K : ℕ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧ K < q)
      ∧ 1 ≤ ∑ q ∈ S, 1 / (q : ℝ) := by
  obtain ⟨S, hS, hsum⟩ := exists_primeSet_aux K 8
  refine ⟨S, hS, ?_⟩
  have h8 : ((8 : ℕ) : ℝ) / 8 = 1 := by norm_num
  linarith

end Erdos372Project

/-! ### Upstream module `Erdos372/Density.lean` -/

/-!
# `DensityHypothesis`, then `erdos_372` without hypothesis (Section 9 of the article)

Assembly of the previous files. Let `C` be the constant of (★) (`star_inequality`), `D = 12 C + 12`,
and `S` a finite set of primes `q ≡ ±1 (mod 8)`, all `> e^D`, with `∑_{q ∈ S} 1/q ≥ 1`
(`exists_primeSet`). For `X` large enough (`X ≥ max S`, `X ≥ 12 ∏_{q ∈ S} q`, `log X ≥ D/2`),
assume `2 |A_X| ≤ X`, where `A_X = {x ∈ [3, X] : P(x² − 2) > X + 1}`:

* if some `q ∈ S` divides `x² − 2` for `x ∈ A_X`, the smooth part satisfies
  `sm X x ≥ log q > D` (`log_le_sm`);
* the other `x ∈ [3, X]` number at most `X e^{−2} + ∏ q ≤ 5X/12` (sieve, `card_sieve_le_exp`);
* (★) then gives `X log X − C X + D (|A_X| − 5X/12) ≤ 2 log X · |A_X|`, hence `D ≤ 12 C`:
  contradiction.

Hence `DensityHypothesis`, then `erdos_372` without hypothesis by the reduction of `Reduction.lean`
(`erdos_372_of_densityHypothesis`). `Solution.lean` states it under the name `Erdos372.erdos_372` of
the statement of Formal Conjectures (references in `Reduction.lean` and `docs/erdos-372.bib`).

Numerical check done beforehand: `scripts/check_density.py`.

AI usage: statements and proofs written by Claude Opus 5.5 (`claude-opus-5-5`, claude.ai, effort
set by the app), following the critique and the Lean plan of Claude Fable 5.2 (round 2); checked
by `lake build` and `#print axioms` in the CI. See the README.

Port: Lean v4.36.0, Mathlib v4.36.0 and the module system, by Claude Opus 5.5 (`claude-opus-5-5`,
Claude Code), 8 December 2026, from `tristan-mrtn/erdos-372` at commit `3a68a3e`; the paths
`docs/…` and `scripts/…` cited above refer to that repository.
-/

namespace Erdos372Project

open _root_.Finset

/-- `exp(−2) ≤ 1/3`, since `exp 2 ≥ 2 + 1`. -/
lemma exp_neg_two_le : Real.exp (-2) ≤ 1 / 3 := by
  have h2 : 3 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2
    linarith
  have hprod : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos := Real.exp_pos (-2)
  have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
  linarith

/-- **`DensityHypothesis`**: for infinitely many `X`, more than half of the integers
`x ∈ [3, X]` have a prime factor of `x² − 2` larger than `X + 1`. -/
theorem densityHypothesis_holds : DensityHypothesis := by
  obtain ⟨C, hC0, hstarC⟩ := star_inequality
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 12 * C + 12 := ⟨_, rfl⟩
  have hD0 : 0 < D := by linarith
  obtain ⟨S, hS, hsumS⟩ := exists_primeSet ⌈Real.exp D⌉₊
  have hS' : ∀ q ∈ S, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) :=
    fun q hq => ⟨(hS q hq).1, (hS q hq).2.1⟩
  -- every `q ∈ S` satisfies `log q > D`
  have hlogq : ∀ q ∈ S, D < Real.log q := by
    intro q hq
    have h1 := Nat.le_ceil (Real.exp D)
    have h2 : ((⌈Real.exp D⌉₊ : ℕ) : ℝ) < q := Nat.cast_lt.mpr (hS q hq).2.2
    have h3 : Real.exp D < q := lt_of_le_of_lt h1 h2
    have h4 := Real.log_lt_log (Real.exp_pos D) h3
    rwa [Real.log_exp] at h4
  unfold DensityHypothesis
  intro N
  -- choice of `X`
  obtain ⟨X, hXN, hX3, hXS, hXQ, hXD⟩ : ∃ X : ℕ, N ≤ X ∧ 3 ≤ X ∧ (∀ q ∈ S, q ≤ X)
      ∧ 12 * (∏ q ∈ S, q) ≤ X ∧ Real.exp (D / 2) ≤ X := by
    refine ⟨N + 3 + S.sup id + 12 * (∏ q ∈ S, q) + ⌈Real.exp (D / 2)⌉₊, by omega, by omega,
      fun q hq => ?_, by omega, ?_⟩
    · have h : q ≤ S.sup id := Finset.le_sup (f := id) hq
      omega
    · have h1 := Nat.le_ceil (Real.exp (D / 2))
      have h2 : ((⌈Real.exp (D / 2)⌉₊ : ℕ) : ℝ)
          ≤ ((N + 3 + S.sup id + 12 * (∏ q ∈ S, q) + ⌈Real.exp (D / 2)⌉₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      linarith
  refine ⟨X, hXN, ?_⟩
  show X < 2 * (setA X).card
  by_contra hcon
  have hA : 2 * (setA X).card ≤ X := not_lt.mp hcon
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlogX : D / 2 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos _) hXD
    rwa [Real.log_exp] at h
  -- `A_X ⊆ A' ∪ E`: `A'` = those whose `x² − 2` has a divisor in `S`, `E` = the sieved set
  have hsub : setA X ⊆ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)
      ∪ (Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2) := by
    intro x hx
    rw [Finset.mem_union]
    by_cases h : ∃ q ∈ S, q ∣ x ^ 2 - 2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, fun q hq hdvd => h ⟨q, hq, hdvd⟩⟩)
  have hcardA : (setA X).card ≤ ((setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)).card
      + ((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- on `A'`, the smooth part exceeds `D`
  have hD_le : ∀ x ∈ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2), D ≤ sm X x := by
    intro x hx
    obtain ⟨hxA, q, hqS, hqd⟩ := Finset.mem_filter.mp hx
    have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxA).1).1
    have hqX : q ≤ X + 1 := by
      have := hXS q hqS
      omega
    have hlog := log_le_sm (X := X) (by omega) (hS q hqS).1 hqX hqd
    linarith [hlogq q hqS]
  have hsum1 : D * (((setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ ∑ x ∈ setA X, sm X x := by
    have h1 : ∑ _x ∈ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2), D
        ≤ ∑ x ∈ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2), sm X x :=
      Finset.sum_le_sum hD_le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ x ∈ (setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2), sm X x
        ≤ ∑ x ∈ setA X, sm X x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => sm_nonneg X x)
    linarith
  -- sieve: `|E| ≤ X e^{−2} + ∏ q ≤ 5X/12`
  have hE := card_sieve_le_exp S hS' X
  have hexpS : Real.exp (-2 * ∑ q ∈ S, 1 / (q : ℝ)) ≤ 1 / 3 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) exp_neg_two_le
  have hXe := mul_le_mul_of_nonneg_left hexpS hX0.le
  have hQ : (12 : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) ≤ X := by exact_mod_cast hXQ
  -- inequalities in `ℝ`
  have hstar := hstarC X hX3
  have hA' : (2 : ℝ) * ((setA X).card : ℝ) ≤ X := by exact_mod_cast hA
  have hcardA' : ((setA X).card : ℝ)
      ≤ (((setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)).card : ℝ)
        + (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ) := by
    exact_mod_cast hcardA
  have h3 : D * (((setA X).card : ℝ)
        - (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ))
      ≤ D * (((setA X).filter (fun x => ∃ q ∈ S, q ∣ x ^ 2 - 2)).card : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have h4 : (2 * Real.log X - D) * ((setA X).card : ℝ) ≤ (2 * Real.log X - D) * ((X : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : D * (((Icc 3 X).filter (fun x => ∀ q ∈ S, ¬ q ∣ x ^ 2 - 2)).card : ℝ)
      ≤ D * (5 * (X : ℝ) / 12) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have hDX : D * X = (12 * C + 12) * X := by rw [hD]
  linarith

/-- **Erdős #372, without hypothesis**: there are infinitely many integers `n` such that
`P(n) > P(n + 1) > P(n + 2)`, where `P` is the largest prime factor. -/
theorem erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite :=
  erdos_372_of_densityHypothesis densityHypothesis_holds

end Erdos372Project

/-! ### Upstream module `Erdos372.lean` -/

/-!
# Erdős problem #372

Entry point of the library. The proof is written up, section by section, in the article
`docs/erdos-372.pdf`.

## References

The statement `Erdos372.erdos_372` comes from Formal Conjectures:

* The Formal Conjectures Authors,
  [*The Formal Conjectures Repository*](https://github.com/google-deepmind/formal-conjectures),
  2025;
* M. Firsching, P. Lezeau, S. Mercuri, M. Z. Horváth, Y. Dillies, C. Sönne, E. Wieser,
  F. Zhang, T. Hubert, B. Agüera y Arcas and P. Kohli, *Formal Conjectures: An Open and
  Evolving Benchmark for Verified Discovery in Mathematics*, 2026,
  [arXiv:2605.13171](https://arxiv.org/abs/2605.13171v1).

BibTeX entries for these and the other references of the article: `docs/erdos-372.bib`.
-/

/-! ### Upstream module `Solution.lean` -/

/-!
# Erdős Problem 372: solution

Comparator checks that `Erdos372.erdos_372` below has exactly the type of its counterpart in
`Challenge.lean` and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
The proof is `Erdos372Project.erdos_372` (`Erdos372/Density.lean`); the README summarizes it.
-/

/--
Let $P(n)$ denote the largest prime factor of $n$. There are infinitely many $n$ such that
$P(n)>P(n+1)>P(n+2)$.
-/
theorem erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite :=
  Erdos372Project.erdos_372

#print axioms erdos_372
-- 'Erdos372.erdos_372' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos372
