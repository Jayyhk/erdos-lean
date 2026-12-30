import Mathlib

namespace Erdos442

/-
# Problem Description

Erdős Problem 442. Is it true that if `A ⊆ ℕ` satisfies
`(1 / log log x) * ∑_{n ∈ A ∩ [1,x)} 1/n → ∞`, then
`(∑_{n ∈ A ∩ [1,x)} 1/n)^{-2} * ∑_{a < b ∈ A ∩ (1,x]} 1/lcm(a,b) → ∞`? `erdos_442`
disproves this.

The question is from [ErGr80, p.88]. Tao [Ta24b] showed it is false, constructing `A` with
`∑_{n ∈ A ∩ [1,x)} 1/n ≫ exp((1/2 + o(1)) √(log log x) · log log log x)` while the second
expression stays bounded. Two renderings are worth noting: `maxLogOne x = max (log x) 1`
is a truncated logarithm guarding small `x`, which does not affect the limit; and
`bddProdUpper A x` is `{y ∈ (A ∩ Icc 1 ⌊x⌋) ×ˢ (A ∩ Icc 1 ⌊x⌋) | y.1 < y.2}`, the
upper-triangular pairs. The latter includes `a = 1` where the site writes `(1, x]`; that only
enlarges the second sum, so the refuted implication is if anything harder to refute, and the
disproof below is correspondingly stronger.

The formalisation is by plby (github.com/plby/lean-proofs),
`src/latest/ErdosProblems/Erdos442.lean` together with the modules of
`src/latest/ErdosProblems/Erdos442/`. Those files are concatenated here in dependency order,
with their project-internal imports removed so that `Mathlib` is the only import, each
module's contents kept in a `section` carrying its own `open` lines, the whole wrapped once in
`namespace Erdos442`, the upstream trust-base print line and trailing `alias` removed, and the
final theorem renamed from `not_erdos_442` to `erdos_442`. No mathematical content is changed.

Declarations that `erdos_442` does not depend on have been removed.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/Util/Density.lean` -/

/-!
# Density Utilities

Original license: Apache 2.0. This file has been modified.

Definitions and elementary facts for upper, lower, and natural density relative to
locally finite ordered intervals.
-/

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos469.lean` -/

namespace Erdos469

noncomputable section

/-- The finite set of primes at or below the natural-number frontier `x`. -/
def primesThrough (x : Nat) : Finset Nat :=
  (Finset.range (x + 1)).filter Nat.Prime

/-- Membership in `primesThrough` is primality together with the frontier
bound. -/
@[simp] theorem mem_primesThrough {p x : Nat} :
    p ∈ primesThrough x ↔ Nat.Prime p ∧ p ≤ x := by
  simp [primesThrough, and_comm]

end

noncomputable section

/-- The natural frontier selected by a real number. Negative inputs map to
zero through the natural-floor convention. -/
def naturalPrimeFrontier (x : ℝ) : ℕ :=
  ⌊x⌋₊

/-- Natural floor returns a natural number at its real cast. -/
@[simp]
theorem naturalPrimeFrontier_natCast (x : ℕ) :
    naturalPrimeFrontier (x : ℝ) = x := by
  simp [naturalPrimeFrontier]

end

noncomputable section

/-- The classical logarithmic prime summand occurring in Mertens' theorem. -/
def classicalPrimeLogTerm (p : Nat) : Real :=
  Real.log (p : Real) / (p : Real)

end

noncomputable section

open ArithmeticFunction
/-- The harmonic von Mangoldt sum through a natural frontier. -/
def vonMangoldtHarmonic (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, vonMangoldt d / d

/-- The part of `Lambda(n) / n` supported on nonprimes. -/
def nonPrimeVonMangoldtTerm (n : Nat) : Real :=
  (if n.Prime then 0 else vonMangoldt n) / n

/-- The finite nonprime prime-power contribution through `n`. -/
def finiteNonPrimeVonMangoldt (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d

/-- In `ZMod 1`, the zero residue class contains every natural number. -/
theorem residueClass_zero_zmod_one (n : Nat) :
    ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n =
      vonMangoldt n := by
  have hz : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [ArithmeticFunction.vonMangoldt.residueClass, hz]

/-- The nonprime prime-power contribution is summable unconditionally. -/
theorem summable_nonPrimeVonMangoldtTerm :
    Summable nonPrimeVonMangoldtTerm := by
  change Summable (fun n : Nat => (if n.Prime then 0 else vonMangoldt n) / n)
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (a := (0 : ZMod 1))
  simpa only [residueClass_zero_zmod_one] using h

/-- A fixed finite constant controlling all nonprime prime-power partial
sums. -/
def nonPrimeVonMangoldtBound : Real :=
  ∑' n : Nat, nonPrimeVonMangoldtTerm n

/-- Every nonprime von Mangoldt term is nonnegative. -/
theorem nonPrimeVonMangoldtTerm_nonneg (n : Nat) :
    0 <= nonPrimeVonMangoldtTerm n := by
  by_cases hn : n.Prime
  · simp [nonPrimeVonMangoldtTerm, hn]
  · simp only [nonPrimeVonMangoldtTerm, hn, if_false]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

/-- The prime-power correction constant is nonnegative. -/
theorem nonPrimeVonMangoldtBound_nonneg : 0 <= nonPrimeVonMangoldtBound := by
  exact tsum_nonneg nonPrimeVonMangoldtTerm_nonneg

/-- Every finite prime-power correction is bounded by the same constant. -/
theorem finiteNonPrimeVonMangoldt_le_bound (n : Nat) :
    finiteNonPrimeVonMangoldt n <= nonPrimeVonMangoldtBound := by
  exact summable_nonPrimeVonMangoldtTerm.sum_le_tsum (Finset.Icc 1 n)
    (fun d _ => nonPrimeVonMangoldtTerm_nonneg d)

/-- Primes through `n` are the prime members of `[1,n]`. -/
theorem primesThrough_eq_filter_Icc (n : Nat) :
    primesThrough n = (Finset.Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [mem_primesThrough, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hpn⟩
    exact ⟨⟨hp.one_le, hpn⟩, hp⟩
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨hp, hpn⟩

/-- The harmonic von Mangoldt sum is the classical prime sum plus the
nonprime prime-power correction. -/
theorem vonMangoldtHarmonic_eq_classical_add_nonPrime (n : Nat) :
    vonMangoldtHarmonic n =
      (primesThrough n).sum classicalPrimeLogTerm +
        finiteNonPrimeVonMangoldt n := by
  have hsplit (d : Nat) :
      vonMangoldt d / d =
        (if d.Prime then vonMangoldt d / d else 0) +
          nonPrimeVonMangoldtTerm d := by
    by_cases hd : d.Prime <;> simp [nonPrimeVonMangoldtTerm, hd]
  rw [vonMangoldtHarmonic, finiteNonPrimeVonMangoldt]
  calc
    (∑ d ∈ Finset.Icc 1 n, vonMangoldt d / d) =
        (∑ d ∈ Finset.Icc 1 n,
          ((if d.Prime then vonMangoldt d / d else 0) +
            nonPrimeVonMangoldtTerm d)) := by
      apply Finset.sum_congr rfl
      intro d _
      exact hsplit d
    _ = (∑ d ∈ Finset.Icc 1 n,
          (if d.Prime then vonMangoldt d / d else 0)) +
        ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d := by
      rw [Finset.sum_add_distrib]
    _ = (primesThrough n).sum classicalPrimeLogTerm +
        ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d := by
      congr 1
      rw [<- Finset.sum_filter]
      rw [<- primesThrough_eq_filter_Icc]
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime
        (mem_primesThrough.mp hp).1]
      rfl

/-- The floor-weighted von Mangoldt convolution whose exact value is
`log(n!)`. -/
def vonMangoldtFloorConvolution (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, vonMangoldt d * (n / d : Nat)

/-- The divisors of `n+1` split into the proper divisors at most `n` and
the divisor `n+1` itself. -/
theorem divisors_succ_eq_insert_filter_Icc (n : Nat) :
    (n + 1).divisors =
      insert (n + 1) ((Finset.Icc 1 n).filter (· ∣ n + 1)) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hd
    rcases hd with ⟨hd, _⟩
    by_cases heq : d = n + 1
    · exact Or.inl heq
    · right
      have hdne : d ≠ 0 := by
        intro hd0
        subst d
        simp at hd
      have hdle : d <= n + 1 := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hdne, by omega⟩, hd⟩
  · rintro (rfl | ⟨_, hd⟩)
    · exact ⟨dvd_rfl, by omega⟩
    · exact ⟨hd, by omega⟩

/-- Exact factorial convolution for the von Mangoldt function. -/
theorem vonMangoldtFloorConvolution_eq_log_factorial (n : Nat) :
    vonMangoldtFloorConvolution n = Real.log (n.factorial : Real) := by
  induction n with
  | zero => simp [vonMangoldtFloorConvolution]
  | succ n ih =>
      have hnot : n + 1 ∉ (Finset.Icc 1 n).filter (· ∣ n + 1) := by
        simp
      have hcorrection :
          (∑ d ∈ Finset.Icc 1 n,
              (if d ∣ n + 1 then vonMangoldt d else 0)) +
              vonMangoldt (n + 1) = Real.log (n + 1) := by
        rw [<- Finset.sum_filter, add_comm]
        rw [<- Finset.sum_insert hnot]
        rw [<- divisors_succ_eq_insert_filter_Icc]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (ArithmeticFunction.vonMangoldt_sum (n := n + 1))
      calc
        vonMangoldtFloorConvolution (n + 1) =
            (∑ d ∈ Finset.Icc 1 n,
              vonMangoldt d * ((n / d : Nat) +
                if d ∣ n + 1 then 1 else 0)) + vonMangoldt (n + 1) := by
          rw [vonMangoldtFloorConvolution,
            Finset.sum_Icc_succ_top (show 1 <= n + 1 by omega)]
          simp only [Nat.succ_div, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
          congr 1
          · simp [Nat.div_eq_of_lt (Nat.lt_succ_self n)]
        _ = vonMangoldtFloorConvolution n +
            ((∑ d ∈ Finset.Icc 1 n,
              (if d ∣ n + 1 then vonMangoldt d else 0)) +
                vonMangoldt (n + 1)) := by
          rw [vonMangoldtFloorConvolution]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          simp only [mul_ite, mul_one, mul_zero]
          ring_nf
        _ = Real.log (n.factorial : Real) + Real.log (n + 1) := by
          rw [ih, hcorrection]
        _ = Real.log ((n + 1).factorial : Real) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul]
          · simp only [Nat.cast_add, Nat.cast_one]
            ring
          · positivity
          · positivity

/-- The finite sum of von Mangoldt values is Chebyshev's `psi`. -/
theorem sum_vonMangoldt_Icc_eq_psi (n : Nat) :
    (∑ d ∈ Finset.Icc 1 n, vonMangoldt d) = Chebyshev.psi n := by
  symm
  simp [Chebyshev.psi, <- Finset.Icc_add_one_left_eq_Ioc]

/-- Replacing every natural quotient by the corresponding real quotient can
only increase the factorial convolution. -/
theorem vonMangoldtFloorConvolution_le_mul_harmonic (n : Nat) :
    vonMangoldtFloorConvolution n <= (n : Real) * vonMangoldtHarmonic n := by
  rw [vonMangoldtFloorConvolution, vonMangoldtHarmonic, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv : ((n / d : Nat) : Real) <= (n : Real) / d :=
    Nat.cast_div_le
  calc
    vonMangoldt d * ((n / d : Nat) : Real) <=
        vonMangoldt d * ((n : Real) / d) :=
      mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
    _ = (n : Real) * (vonMangoldt d / d) := by ring

/-- A real quotient is less than one more than its natural quotient. -/
theorem real_div_lt_natDiv_add_one (n : Nat) {d : Nat} (hd : 0 < d) :
    (n : Real) / d < (n / d : Nat) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ n hd)

/-- The reverse floor comparison costs at most one copy of `psi(n)`. -/
theorem mul_harmonic_le_floorConvolution_add_psi (n : Nat) :
    (n : Real) * vonMangoldtHarmonic n <=
      vonMangoldtFloorConvolution n + Chebyshev.psi n := by
  rw [vonMangoldtHarmonic, vonMangoldtFloorConvolution, Finset.mul_sum,
    <- sum_vonMangoldt_Icc_eq_psi]
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv := (real_div_lt_natDiv_add_one n hdpos).le
  calc
    (n : Real) * (vonMangoldt d / d) =
        vonMangoldt d * ((n : Real) / d) := by ring
    _ <= vonMangoldt d * (((n / d : Nat) : Real) + 1) :=
      mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
    _ = vonMangoldt d * ((n / d : Nat) : Real) + vonMangoldt d := by ring

/-- The harmonic von Mangoldt sum is sandwiched between factorial and
Chebyshev expressions. -/
theorem log_factorial_div_le_harmonic_le {n : Nat} (hn : 0 < n) :
    Real.log (n.factorial : Real) / n <= vonMangoldtHarmonic n ∧
      vonMangoldtHarmonic n <=
        (Real.log (n.factorial : Real) + Chebyshev.psi n) / n := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  constructor
  · apply (div_le_iff₀ hnR).2
    rw [<- vonMangoldtFloorConvolution_eq_log_factorial]
    simpa [mul_comm] using vonMangoldtFloorConvolution_le_mul_harmonic n
  · apply (le_div_iff₀ hnR).2
    rw [<- vonMangoldtFloorConvolution_eq_log_factorial]
    simpa [mul_comm] using mul_harmonic_le_floorConvolution_add_psi n

/-- Stirling gives the lower factorial estimate needed here. -/
theorem mul_log_sub_self_le_log_factorial {n : Nat} (hn : 0 < n) :
    (n : Real) * Real.log n - n <= Real.log (n.factorial : Real) := by
  have hstirling := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have hlogn : 0 <= Real.log (n : Real) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hlogTwoPi : 0 <= Real.log (2 * Real.pi) := by
    exact Real.log_nonneg (by nlinarith [Real.two_le_pi])
  linarith

/-- The elementary upper factorial estimate. -/
theorem log_factorial_le_mul_log (n : Nat) :
    Real.log (n.factorial : Real) <= (n : Real) * Real.log n := by
  calc
    Real.log (n.factorial : Real) <= Real.log ((n ^ n : Nat) : Real) := by
      exact Real.log_le_log (by positivity) (by exact_mod_cast n.factorial_le_pow)
    _ = (n : Real) * Real.log n := by
      rw [Nat.cast_pow, Real.log_pow]

/-- A convenient explicit error constant for the harmonic von Mangoldt sum. -/
def vonMangoldtHarmonicErrorConstant : Real := Real.log 4 + 4

/-- The harmonic error constant is nonnegative. -/
theorem vonMangoldtHarmonicErrorConstant_nonneg :
    0 <= vonMangoldtHarmonicErrorConstant := by
  exact add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

/-- Uniform natural-frontier estimate for the harmonic von Mangoldt sum. -/
theorem abs_log_sub_vonMangoldtHarmonic_le {n : Nat} (hn : 0 < n) :
    abs (Real.log n - vonMangoldtHarmonic n) <=
      vonMangoldtHarmonicErrorConstant := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  rcases log_factorial_div_le_harmonic_le hn with ⟨hlower, hupper⟩
  have hfactorialLower : Real.log (n : Real) - 1 <=
      Real.log (n.factorial : Real) / n := by
    apply (le_div_iff₀ hnR).2
    nlinarith [mul_log_sub_self_le_log_factorial hn]
  have hfactorialUpper : Real.log (n.factorial : Real) / n <= Real.log (n : Real) := by
    apply (div_le_iff₀ hnR).2
    simpa [mul_comm] using log_factorial_le_mul_log n
  have hpsi : Chebyshev.psi n / n <= Real.log 4 + 4 := by
    apply (div_le_iff₀ hnR).2
    simpa [mul_comm, add_mul] using
      (Chebyshev.psi_le_const_mul_self (x := (n : Real)) hnR.le)
  rw [abs_le]
  constructor
  · dsimp [vonMangoldtHarmonicErrorConstant]
    have : vonMangoldtHarmonic n <=
        Real.log (n : Real) + (Real.log 4 + 4) := by
      calc
        vonMangoldtHarmonic n <=
            (Real.log (n.factorial : Real) + Chebyshev.psi n) / n := hupper
        _ = Real.log (n.factorial : Real) / n + Chebyshev.psi n / n := by ring
        _ <= Real.log (n : Real) + (Real.log 4 + 4) :=
          add_le_add hfactorialUpper hpsi
    linarith
  · dsimp [vonMangoldtHarmonicErrorConstant]
    have : Real.log (n : Real) - 1 <= vonMangoldtHarmonic n :=
      hfactorialLower.trans hlower
    have hconstant : 1 <= Real.log 4 + 4 := by
      have := Real.log_nonneg (show (1 : Real) <= 4 by norm_num)
      linarith
    linarith

/-- The finite nonprime correction is nonnegative. -/
theorem finiteNonPrimeVonMangoldt_nonneg (n : Nat) :
    0 <= finiteNonPrimeVonMangoldt n := by
  exact Finset.sum_nonneg fun d _ => nonPrimeVonMangoldtTerm_nonneg d

/-- Uniform natural-frontier estimate for the classical logarithmic prime
sum. -/
theorem abs_log_sub_classicalPrimeLogSum_le {n : Nat} (hn : 0 < n) :
    abs (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) <=
      vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound := by
  have hdecomp := vonMangoldtHarmonic_eq_classical_add_nonPrime n
  calc
    abs (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) =
        abs ((Real.log n - vonMangoldtHarmonic n) +
          finiteNonPrimeVonMangoldt n) := by
      congr 1
      linarith
    _ <= abs (Real.log n - vonMangoldtHarmonic n) +
        abs (finiteNonPrimeVonMangoldt n) := abs_add_le _ _
    _ = abs (Real.log n - vonMangoldtHarmonic n) +
        finiteNonPrimeVonMangoldt n := by
      rw [abs_of_nonneg (finiteNonPrimeVonMangoldt_nonneg n)]
    _ <= vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound :=
      add_le_add (abs_log_sub_vonMangoldtHarmonic_le hn)
        (finiteNonPrimeVonMangoldt_le_bound n)

/-- At every real frontier at least `3/2`, the natural floor is positive. -/
theorem naturalPrimeFrontier_pos {x : Real} (hx : 3 / 2 <= x) :
    0 < naturalPrimeFrontier x := by
  rw [naturalPrimeFrontier]
  exact (Nat.le_floor_iff' one_ne_zero).2 (by norm_num at hx ⊢; linarith)

/-- Passing from a real frontier to its natural floor changes the logarithm
by at most one. -/
theorem abs_log_sub_log_naturalPrimeFrontier_le_one {x : Real}
    (hx : 3 / 2 <= x) :
    abs (Real.log x - Real.log (naturalPrimeFrontier x)) <= 1 := by
  let N : Nat := naturalPrimeFrontier x
  have hNnat : 0 < N := naturalPrimeFrontier_pos hx
  have hNR : (0 : Real) < N := by exact_mod_cast hNnat
  have hxpos : 0 < x := by linarith
  have hfloor : (N : Real) <= x := by
    exact Nat.floor_le hxpos.le
  have hxlt : x < (N : Real) + 1 := by
    exact Nat.lt_floor_add_one x
  have hxtwo : x <= 2 * (N : Real) := by
    have hNone : (1 : Real) <= N := by exact_mod_cast hNnat
    linarith
  have hlogLower : Real.log (N : Real) <= Real.log x :=
    Real.log_le_log hNR hfloor
  have hlogUpper : Real.log x <= Real.log 2 + Real.log (N : Real) := by
    calc
      Real.log x <= Real.log (2 * (N : Real)) :=
        Real.log_le_log hxpos hxtwo
      _ = Real.log 2 + Real.log (N : Real) := by
        rw [Real.log_mul (by norm_num) hNR.ne']
  have hlogTwo : Real.log 2 <= 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  rw [abs_of_nonneg (sub_nonneg.mpr hlogLower)]
  linarith

/-- A closed error constant for the classical logarithmic-prime Mertens
estimate on real floor frontiers. -/
def classicalPrimeLogMertensConstant : Real :=
  1 + vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound

/-- The closed Mertens constant is nonnegative. -/
theorem classicalPrimeLogMertensConstant_nonneg :
    0 <= classicalPrimeLogMertensConstant := by
  exact add_nonneg
    (add_nonneg (by norm_num) vonMangoldtHarmonicErrorConstant_nonneg)
    nonPrimeVonMangoldtBound_nonneg

/-- Unconditional real-frontier logarithmic-prime Mertens estimate. -/
theorem realFrontier_classicalPrimeLog_error (x : Real)
    (hx : 3 / 2 <= x) :
    abs (Real.log x -
      (primesThrough (naturalPrimeFrontier x)).sum classicalPrimeLogTerm) <=
        classicalPrimeLogMertensConstant := by
  let N : Nat := naturalPrimeFrontier x
  have hN : 0 < N := naturalPrimeFrontier_pos hx
  calc
    abs (Real.log x - (primesThrough N).sum classicalPrimeLogTerm) =
        abs ((Real.log x - Real.log N) +
          (Real.log N - (primesThrough N).sum classicalPrimeLogTerm)) := by
      congr 1
      ring
    _ <= abs (Real.log x - Real.log N) +
        abs (Real.log N - (primesThrough N).sum classicalPrimeLogTerm) :=
      abs_add_le _ _
    _ <= 1 +
        (vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound) :=
      add_le_add (abs_log_sub_log_naturalPrimeFrontier_le_one hx)
        (abs_log_sub_classicalPrimeLogSum_le hN)
    _ = classicalPrimeLogMertensConstant := by
      rw [classicalPrimeLogMertensConstant]
      ring

end

noncomputable section

/-- The reciprocal-prime sum through a natural frontier. -/
def primeReciprocalSum (n : Nat) : Real :=
  (primesThrough n).sum fun p => (p : Real)⁻¹

/-- The prime-supported logarithmic summand, written on all natural numbers. -/
def classicalPrimeLogIndicator (n : Nat) : Real :=
  if n.Prime then classicalPrimeLogTerm n else 0

/-- The reciprocal logarithmic weight used in Abel summation. -/
def reciprocalLogWeight (n : Nat) : Real :=
  (Real.log (n : Real))⁻¹

/-- The nonnegative first difference of the reciprocal logarithmic weight. -/
def reciprocalLogDifference (n : Nat) : Real :=
  reciprocalLogWeight n - reciprocalLogWeight (n + 1)

/-- The prime-supported logarithmic indicator sums to the existing finite
prime sum. -/
theorem sum_range_classicalPrimeLogIndicator (n : Nat) :
    (∑ k ∈ Finset.range (n + 1), classicalPrimeLogIndicator k) =
      (primesThrough n).sum classicalPrimeLogTerm := by
  rw [primesThrough, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  simp [classicalPrimeLogIndicator]

/-- On integers at least two, multiplying the logarithmic prime summand by
the reciprocal logarithm leaves the reciprocal-prime summand. -/
theorem reciprocalLogWeight_mul_indicator {n : Nat} (hn : 2 <= n) :
    reciprocalLogWeight n * classicalPrimeLogIndicator n =
      if n.Prime then (n : Real)⁻¹ else 0 := by
  by_cases hp : n.Prime
  · have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
    have hlog : Real.log (n : Real) ≠ 0 := ne_of_gt (Real.log_pos hnR)
    have hn0 : (n : Real) ≠ 0 := by positivity
    simp only [classicalPrimeLogIndicator, hp, if_pos, reciprocalLogWeight,
      classicalPrimeLogTerm]
    field_simp
  · simp [classicalPrimeLogIndicator, hp]

/-- The weighted indicator sum on `[2,n]` is exactly the reciprocal-prime
sum. -/
theorem sum_Ico_weighted_indicator_eq_primeReciprocalSum {n : Nat}
    (_hn : 2 <= n) :
    (∑ k ∈ Finset.Ico 2 (n + 1),
      reciprocalLogWeight k * classicalPrimeLogIndicator k) =
        primeReciprocalSum n := by
  rw [primeReciprocalSum]
  calc
    (∑ k ∈ Finset.Ico 2 (n + 1),
        reciprocalLogWeight k * classicalPrimeLogIndicator k) =
        ∑ k ∈ Finset.Ico 2 (n + 1),
          if k.Prime then (k : Real)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact reciprocalLogWeight_mul_indicator (Finset.mem_Ico.mp hk).1
    _ = ∑ k ∈ (Finset.Ico 2 (n + 1)).filter Nat.Prime,
          (k : Real)⁻¹ := by
      rw [Finset.sum_filter]
    _ = ∑ k ∈ primesThrough n,
          (k : Real)⁻¹ := by
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_filter, Finset.mem_Ico, mem_primesThrough]
        constructor
        · rintro ⟨⟨_, hkn⟩, hp⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, hkn⟩
          exact ⟨⟨hp.two_le, by omega⟩, hp⟩
      · intro k _
        rfl

/-- Reciprocal logarithms decrease on the integers at least two. -/
theorem reciprocalLogDifference_nonneg {n : Nat} (hn : 2 <= n) :
    0 <= reciprocalLogDifference n := by
  have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogn : 0 < Real.log (n : Real) := Real.log_pos hnR
  have hlogs : Real.log (n : Real) <= Real.log ((n + 1 : Nat) : Real) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ n))
  exact sub_nonneg.mpr (inv_anti₀ hlogn hlogs)

/-- Abel summation expresses the reciprocal-prime sum in terms of partial
logarithmic-prime sums. -/
theorem primeReciprocalSum_eq_abel {n : Nat} (hn : 2 <= n) :
    primeReciprocalSum n =
      reciprocalLogWeight n *
          (primesThrough n).sum classicalPrimeLogTerm +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (primesThrough k).sum classicalPrimeLogTerm := by
  have hparts := Finset.sum_Ico_by_parts reciprocalLogWeight
    classicalPrimeLogIndicator (show 2 < n + 1 by omega)
  simp only [smul_eq_mul] at hparts
  rw [sum_Ico_weighted_indicator_eq_primeReciprocalSum hn] at hparts
  have htwo :
      (∑ k ∈ Finset.range 2, classicalPrimeLogIndicator k) = 0 := by
    rw [sum_range_classicalPrimeLogIndicator]
    have hempty : primesThrough 1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hptwo := (mem_primesThrough.mp hp).1.two_le
      have hple := (mem_primesThrough.mp hp).2
      omega
    rw [hempty]
    simp
  rw [htwo, mul_zero, sub_zero] at hparts
  rw [sum_range_classicalPrimeLogIndicator] at hparts
  simp only [Nat.add_sub_cancel] at hparts
  rw [hparts]
  rw [sub_eq_add_neg]
  congr 1
  rw [<- Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sum_range_classicalPrimeLogIndicator]
  simp only [reciprocalLogDifference]
  ring_nf

/-- The elementary main term produced by Abel summation. -/
def reciprocalPrimeMain (n : Nat) : Real :=
  1 + ∑ k ∈ Finset.Ico 2 n,
    (Real.log ((k + 1 : Nat) : Real) - Real.log (k : Real)) /
      Real.log ((k + 1 : Nat) : Real)

/-- A generic telescoping identity on a natural interval. -/
theorem sum_Ico_succ_sub (f : Nat -> Real) {m n : Nat} (hmn : m <= n) :
    (∑ k ∈ Finset.Ico m n, (f (k + 1) - f k)) = f n - f m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, ih]
      ring_nf

/-- The reciprocal-logarithm differences telescope. -/
theorem sum_reciprocalLogDifference {n : Nat} (hn : 2 <= n) :
    (∑ k ∈ Finset.Ico 2 n, reciprocalLogDifference k) =
      reciprocalLogWeight 2 - reciprocalLogWeight n := by
  calc
    (∑ k ∈ Finset.Ico 2 n, reciprocalLogDifference k) =
        -(∑ k ∈ Finset.Ico 2 n,
          (reciprocalLogWeight (k + 1) - reciprocalLogWeight k)) := by
      rw [<- Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [reciprocalLogDifference]
      ring_nf
    _ = -(reciprocalLogWeight n - reciprocalLogWeight 2) := by
      rw [sum_Ico_succ_sub reciprocalLogWeight hn]
    _ = reciprocalLogWeight 2 - reciprocalLogWeight n := by ring_nf

/-- The main summand is the logarithm times the reciprocal-logarithm
difference. -/
theorem log_mul_reciprocalLogDifference {n : Nat} (hn : 2 <= n) :
    Real.log (n : Real) * reciprocalLogDifference n =
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) := by
  have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogn : Real.log (n : Real) ≠ 0 := ne_of_gt (Real.log_pos hnR)
  have hlogsucc : Real.log ((n + 1 : Nat) : Real) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  simp only [reciprocalLogDifference, reciprocalLogWeight]
  field_simp

/-- Abel summation with the exact logarithm in place of its prime partial
sum gives `reciprocalPrimeMain`. -/
theorem reciprocalPrimeMain_eq_abelLog {n : Nat} (hn : 2 <= n) :
    reciprocalPrimeMain n =
      reciprocalLogWeight n * Real.log (n : Real) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k * Real.log (k : Real) := by
  have hlogn : Real.log (n : Real) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  rw [reciprocalPrimeMain]
  have hone : reciprocalLogWeight n * Real.log (n : Real) = 1 := by
    simp [reciprocalLogWeight, hlogn]
  rw [hone]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm, log_mul_reciprocalLogDifference (Finset.mem_Ico.mp hk).1]

/-- The Abel transformation inherits only a fixed multiple of the
logarithmic-prime Mertens error. -/
theorem abs_primeReciprocalSum_sub_main_le {n : Nat} (hn : 2 <= n) :
    abs (primeReciprocalSum n - reciprocalPrimeMain n) <=
      classicalPrimeLogMertensConstant / Real.log 2 := by
  have hlog2 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hweightn : 0 <= reciprocalLogWeight n := (inv_pos.mpr hlogn).le
  have herror (k : Nat) (hk : 2 <= k) :
      abs (Real.log (k : Real) -
        (primesThrough k).sum classicalPrimeLogTerm) <=
          classicalPrimeLogMertensConstant := by
    simpa using
      realFrontier_classicalPrimeLog_error (k : Real)
        ((show (3 / 2 : Real) <= 2 by norm_num).trans (by exact_mod_cast hk))
  rw [primeReciprocalSum_eq_abel hn, reciprocalPrimeMain_eq_abelLog hn]
  have hrewrite :
      reciprocalLogWeight n * (primesThrough n).sum classicalPrimeLogTerm +
          ∑ k ∈ Finset.Ico 2 n,
            reciprocalLogDifference k *
              (primesThrough k).sum classicalPrimeLogTerm -
        (reciprocalLogWeight n * Real.log n +
          ∑ k ∈ Finset.Ico 2 n,
            reciprocalLogDifference k * Real.log k) =
      -(reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring_nf
  rw [hrewrite, abs_neg]
  calc
    abs (reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) <=
        abs (reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm)) +
        abs (∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) :=
      abs_add_le _ _
    _ <= reciprocalLogWeight n * classicalPrimeLogMertensConstant +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k * classicalPrimeLogMertensConstant := by
      gcongr
      · rw [abs_mul, abs_of_nonneg hweightn]
        exact mul_le_mul_of_nonneg_left (herror n hn) hweightn
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        have hk2 := (Finset.mem_Ico.mp hk).1
        have hdiff := reciprocalLogDifference_nonneg hk2
        rw [abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (herror k hk2) hdiff
    _ = classicalPrimeLogMertensConstant / Real.log 2 := by
      rw [<- Finset.sum_mul, sum_reciprocalLogDifference hn]
      simp only [reciprocalLogWeight]
      field_simp
      ring_nf

/-- The convergent square-series constant used for all discretization and
Euler-product corrections. -/
def naturalSquareSeries : Real :=
  ∑' n : Nat, 1 / (n : Real) ^ 2

theorem summable_naturalSquareSeries :
    Summable (fun n : Nat => 1 / (n : Real) ^ 2) :=
  (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)

theorem naturalSquareSeries_nonneg : 0 <= naturalSquareSeries := by
  exact tsum_nonneg fun n => by positivity

/-- A logarithmic increment is at most the corresponding reciprocal
integer. -/
theorem log_succ_sub_log_le_inv {n : Nat} (hn : 2 <= n) :
    Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) <=
      1 / (n : Real) := by
  have hn0 : (n : Real) ≠ 0 := by positivity
  have hs0 : ((n + 1 : Nat) : Real) ≠ 0 := by positivity
  have hratio : 0 < ((n + 1 : Nat) : Real) / n := by positivity
  calc
    Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) =
        Real.log (((n + 1 : Nat) : Real) / n) := by
      rw [Real.log_div hs0 hn0]
    _ <= (((n + 1 : Nat) : Real) / n) - 1 :=
      Real.log_le_sub_one_of_pos hratio
    _ = 1 / (n : Real) := by
      push_cast
      field_simp
      ring

/-- The lower Riemann increment for `1/u` is below the exact logarithmic
increment. -/
theorem mainStep_le_logLogStep {n : Nat} (hn : 2 <= n) :
    (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) <=
      Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) := by
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogs : 0 < Real.log ((n + 1 : Nat) : Real) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  have hratio : 0 < Real.log ((n + 1 : Nat) : Real) /
      Real.log (n : Real) := div_pos hlogs hlogn
  calc
    (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) =
      1 - (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real))⁻¹ := by
      field_simp
    _ <= Real.log (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real)) := Real.one_sub_inv_le_log_of_pos hratio
    _ = Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) := by
      rw [Real.log_div hlogs.ne' hlogn.ne']

/-- The exact logarithmic increment is below the upper Riemann increment. -/
theorem logLogStep_le_upperStep {n : Nat} (hn : 2 <= n) :
    Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) <=
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log (n : Real) := by
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogs : 0 < Real.log ((n + 1 : Nat) : Real) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  have hratio : 0 < Real.log ((n + 1 : Nat) : Real) /
      Real.log (n : Real) := div_pos hlogs hlogn
  calc
    Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) =
      Real.log (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real)) := by
      rw [Real.log_div hlogs.ne' hlogn.ne']
    _ <= Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real) - 1 :=
      Real.log_le_sub_one_of_pos hratio
    _ = (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log (n : Real) := by
      field_simp

/-- The error between the exact and lower Riemann increments is bounded by
a square-series term. -/
theorem logLogStep_sub_mainStep_le_square {n : Nat} (hn : 2 <= n) :
    (Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real))) -
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) <=
      (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (n : Real) ^ 2) := by
  have hlog2 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hlogn : Real.log (2 : Real) <= Real.log (n : Real) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogs : Real.log (2 : Real) <=
      Real.log ((n + 1 : Nat) : Real) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (hn.trans (Nat.le_succ n)))
  have hdelta_nonneg : 0 <=
      Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) := by
    exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by exact_mod_cast (Nat.le_succ n)))
  have hdelta := log_succ_sub_log_le_inv hn
  have hupper := logLogStep_le_upperStep hn
  have hlogs_pos : 0 < Real.log ((n + 1 : Nat) : Real) := hlog2.trans_le hlogs
  have hlogn_pos : 0 < Real.log (n : Real) := hlog2.trans_le hlogn
  calc
    (Real.log (Real.log ((n + 1 : Nat) : Real)) -
          Real.log (Real.log (n : Real))) -
        (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log ((n + 1 : Nat) : Real) <=
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log (n : Real) -
        (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log ((n + 1 : Nat) : Real) := sub_le_sub_right hupper _
    _ = (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) ^ 2 /
        (Real.log (n : Real) * Real.log ((n + 1 : Nat) : Real)) := by
      field_simp
    _ <= (1 / (n : Real)) ^ 2 /
        (Real.log (n : Real) * Real.log ((n + 1 : Nat) : Real)) := by
      apply div_le_div_of_nonneg_right
        ((sq_le_sq₀ hdelta_nonneg (by positivity)).2 hdelta)
        (mul_nonneg hlogn_pos.le hlogs_pos.le)
    _ <= (1 / (n : Real)) ^ 2 /
        (Real.log (2 : Real) * Real.log (2 : Real)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos hlog2 hlog2)
      exact mul_le_mul hlogn hlogs hlog2.le hlogn_pos.le
    _ = (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (n : Real) ^ 2) := by
      field_simp

/-- The entire Abel main term differs from `log (log n)` by a fixed
constant. -/
theorem abs_reciprocalPrimeMain_sub_logLog_le {n : Nat} (hn : 2 <= n) :
    abs (reciprocalPrimeMain n - Real.log (Real.log (n : Real))) <=
      abs (1 - Real.log (Real.log (2 : Real))) +
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
  let step : Nat -> Real := fun k =>
    (Real.log ((k + 1 : Nat) : Real) - Real.log (k : Real)) /
      Real.log ((k + 1 : Nat) : Real)
  let exactStep : Nat -> Real := fun k =>
    Real.log (Real.log ((k + 1 : Nat) : Real)) -
      Real.log (Real.log (k : Real))
  have htel : (∑ k ∈ Finset.Ico 2 n, exactStep k) =
      Real.log (Real.log (n : Real)) -
        Real.log (Real.log (2 : Real)) := by
    simpa [exactStep] using
      sum_Ico_succ_sub (fun k => Real.log (Real.log (k : Real))) hn
  have hstep (k : Nat) (hk : k ∈ Finset.Ico 2 n) :
      0 <= exactStep k - step k := by
    exact sub_nonneg.mpr (mainStep_le_logLogStep (Finset.mem_Ico.mp hk).1)
  have hsquare (k : Nat) (hk : k ∈ Finset.Ico 2 n) :
      exactStep k - step k <=
        (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) :=
    logLogStep_sub_mainStep_le_square (Finset.mem_Ico.mp hk).1
  have hsummable : Summable (fun k : Nat =>
      (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2)) :=
    summable_naturalSquareSeries.mul_left _
  have hfinite :
      (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
    calc
      (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
          ∑ k ∈ Finset.Ico 2 n,
            (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) := by
        exact Finset.sum_le_sum fun k hk => hsquare k hk
      _ <= ∑' k : Nat,
          (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) := by
        apply hsummable.sum_le_tsum
        intro k _
        positivity
      _ = (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
        rw [naturalSquareSeries]
        rw [tsum_mul_left]
  have hfinite_nonneg : 0 <=
      ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) :=
    Finset.sum_nonneg fun k hk => hstep k hk
  have hid : reciprocalPrimeMain n - Real.log (Real.log (n : Real)) =
      (1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) := by
    rw [reciprocalPrimeMain]
    change 1 + (∑ k ∈ Finset.Ico 2 n, step k) -
        Real.log (Real.log (n : Real)) =
      (1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)
    rw [Finset.sum_sub_distrib]
    rw [htel]
    ring_nf
  rw [hid]
  calc
    abs ((1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
      abs (1 - Real.log (Real.log (2 : Real))) +
        abs (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) :=
      abs_sub _ _
    _ = abs (1 - Real.log (Real.log (2 : Real))) +
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) := by
      rw [abs_of_nonneg hfinite_nonneg]
    _ <= abs (1 - Real.log (Real.log (2 : Real))) +
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries :=
      add_le_add (le_refl _) hfinite

/-- A closed reciprocal-prime Mertens error constant. -/
def reciprocalPrimeMertensConstant : Real :=
  classicalPrimeLogMertensConstant / Real.log 2 +
    abs (1 - Real.log (Real.log (2 : Real))) +
    (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries

theorem reciprocalPrimeMertensConstant_nonneg :
    0 <= reciprocalPrimeMertensConstant := by
  have hlog2 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  exact add_nonneg
    (add_nonneg (div_nonneg classicalPrimeLogMertensConstant_nonneg hlog2.le)
      (abs_nonneg _))
    (mul_nonneg (by positivity) naturalSquareSeries_nonneg)

/-- Uniform natural-frontier reciprocal-prime Mertens estimate. -/
theorem abs_primeReciprocalSum_sub_logLog_le {n : Nat} (hn : 2 <= n) :
    abs (primeReciprocalSum n - Real.log (Real.log (n : Real))) <=
      reciprocalPrimeMertensConstant := by
  calc
    abs (primeReciprocalSum n - Real.log (Real.log (n : Real))) =
        abs ((primeReciprocalSum n - reciprocalPrimeMain n) +
          (reciprocalPrimeMain n - Real.log (Real.log (n : Real)))) := by
      congr 1
      ring_nf
    _ <= abs (primeReciprocalSum n - reciprocalPrimeMain n) +
        abs (reciprocalPrimeMain n - Real.log (Real.log (n : Real))) :=
      abs_add_le _ _
    _ <= reciprocalPrimeMertensConstant := by
      have habel := abs_primeReciprocalSum_sub_main_le hn
      have hmain := abs_reciprocalPrimeMain_sub_logLog_le hn
      dsimp [reciprocalPrimeMertensConstant]
      linarith

end

/-!
## Natural density of pseudoperfect numbers

The convergence theorem above implies that the pseudoperfect numbers have a
natural density. The following argument also proves that this density lies
strictly between zero and one.
-/

end Erdos469

/-! ### Upstream module `/tmp/plby-fresh/src/latest/ErdosProblems/Erdos442.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 442.
https://www.erdosproblems.com/forum/thread/442

Informal authors:
- Terence Tao

Statement authors:
- Formal Conjectures authors

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos442.md
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/442.lean
-/

/-!
# Erdős Problem 442

The answer is negative.  We use the elementary counterexample consisting of the
squarefree semiprimes `p * q` with `p < q`, as described in the introduction of
Tao's paper *Dense sets of natural numbers with unusually large least common
multiples* (2024).

The reciprocal-prime Mertens estimate used below is the unconditional theorem
`Erdos469.abs_primeReciprocalSum_sub_logLog_le` already proved in this repository.
-/

open Filter Set
/-- The truncated logarithm used in the upstream statement. -/
noncomputable def maxLogOne (x : ℝ) : ℝ := max x.log 1

section
variable (A : Set ℕ) (x : ℝ)

/-- The finite upper-triangular set of pairs in `A ∩ [1, x]`. -/
@[inline]
abbrev bddProdUpper : Set (ℕ × ℕ) :=
  {y ∈ (A ∩ Set.Icc 1 ⌊x⌋₊) ×ˢ (A ∩ Set.Icc 1 ⌊x⌋₊) | y.1 < y.2}

private noncomputable instance _root_.Set.boundedIccFintype : Fintype ↥(A ∩ Set.Icc 1 ⌊x⌋₊) :=
  ((Set.finite_Icc 1 ⌊x⌋₊).subset inter_subset_right).fintype

noncomputable instance : Fintype ↥(bddProdUpper A x) :=
  (((Set.finite_Icc 1 ⌊x⌋₊).prod (Set.finite_Icc 1 ⌊x⌋₊)).subset <| by
    rintro ⟨a, b⟩ hab
    exact ⟨hab.1.1.2, hab.1.2.2⟩).fintype

end

/-- Strictly upper-triangular pairs from a finite linearly ordered set. -/
def ltPairs {α : Type*} [LinearOrder α] (s : Finset α) : Finset (α × α) :=
  (s ×ˢ s).filter fun z ↦ z.1 < z.2

private def gtPairs {α : Type*} [LinearOrder α] (s : Finset α) : Finset (α × α) :=
  (s ×ˢ s).filter fun z ↦ z.2 < z.1

private lemma offDiag_eq_ltPairs_union_gtPairs {α : Type*} [LinearOrder α]
    (s : Finset α) : s.offDiag = ltPairs s ∪ gtPairs s := by
  ext z
  simp only [Finset.mem_offDiag, Finset.mem_union, ltPairs, gtPairs,
    Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨h1, h2, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
    · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
  · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hgt⟩)
    · exact ⟨h1, h2, ne_of_lt hlt⟩
    · exact ⟨h1, h2, ne_of_gt hgt⟩

private lemma disjoint_ltPairs_gtPairs {α : Type*} [LinearOrder α]
    (s : Finset α) : Disjoint (ltPairs s) (gtPairs s) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [ltPairs, gtPairs, Finset.mem_filter] at hz hz'
  exact not_lt_of_ge hz'.2.le hz.2

private lemma sum_gtPairs_eq_sum_ltPairs {α : Type*} [LinearOrder α]
    (s : Finset α) (f : α → ℝ) :
    (∑ z ∈ gtPairs s, f z.1 * f z.2) =
      ∑ z ∈ ltPairs s, f z.1 * f z.2 := by
  refine Finset.sum_bij (fun z _ ↦ (z.2, z.1)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [gtPairs, Finset.mem_filter, Finset.mem_product] at hz
    simp only [ltPairs, Finset.mem_filter, Finset.mem_product]
    aesop
  · intro a ha b hb hab
    exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  · intro b hb
    refine ⟨(b.2, b.1), ?_, rfl⟩
    simp only [ltPairs, Finset.mem_filter, Finset.mem_product] at hb
    simp only [gtPairs, Finset.mem_filter, Finset.mem_product]
    aesop
  · intro z hz
    ring

/-- The square of a finite sum splits into its diagonal and twice its upper triangle. -/
lemma two_mul_sum_ltPairs {α : Type*} [LinearOrder α]
    (s : Finset α) (f : α → ℝ) :
    2 * (∑ z ∈ ltPairs s, f z.1 * f z.2) =
      (∑ x ∈ s, f x) ^ 2 - ∑ x ∈ s, (f x) ^ 2 := by
  have hprod : (∑ z ∈ s ×ˢ s, f z.1 * f z.2) = (∑ x ∈ s, f x) ^ 2 := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  have hdiag : (∑ z ∈ s.diag, f z.1 * f z.2) = ∑ x ∈ s, (f x) ^ 2 := by
    rw [Finset.sum_diag]
    simp [pow_two]
  have hoff : (∑ z ∈ s.offDiag, f z.1 * f z.2) =
      (∑ z ∈ ltPairs s, f z.1 * f z.2) +
        ∑ z ∈ gtPairs s, f z.1 * f z.2 := by
    rw [offDiag_eq_ltPairs_union_gtPairs,
      Finset.sum_union (disjoint_ltPairs_gtPairs s)]
  have htotal :
      (∑ z ∈ s.diag, f z.1 * f z.2) +
          (∑ z ∈ s.offDiag, f z.1 * f z.2) =
        ∑ z ∈ s ×ˢ s, f z.1 * f z.2 := by
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag s),
      Finset.diag_union_offDiag]
  rw [hdiag, hoff, sum_gtPairs_eq_sum_ltPairs, hprod] at htotal
  linarith

/-- The counterexample: squarefree natural numbers with exactly two prime factors. -/
def squarefreeSemiprimes : Set ℕ :=
  {n | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q}

/-- Prime pairs whose product is at most `N`.  The ordering makes the factorization unique. -/
def primePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Erdos469.primesThrough N) ×ˢ (Erdos469.primesThrough N)).filter
    fun pq ↦ pq.1 < pq.2 ∧ pq.1 * pq.2 ≤ N

@[simp] lemma mem_primePairs {N p q : ℕ} :
    (p, q) ∈ primePairs N ↔ p.Prime ∧ q.Prime ∧ p < q ∧ p * q ≤ N := by
  rw [show (p, q) ∈ primePairs N ↔
      p.Prime ∧ p ≤ N ∧ q.Prime ∧ q ≤ N ∧ p < q ∧ p * q ≤ N by
    simp [primePairs, and_assoc]]
  constructor
  · rintro ⟨hp, -, hq, -, hpq, hprod⟩
    exact ⟨hp, hq, hpq, hprod⟩
  · rintro ⟨hp, hq, hpq, hprod⟩
    have hpN : p ≤ N := (Nat.le_mul_of_pos_right p hq.pos).trans hprod
    have hqN : q ≤ N := (Nat.le_mul_of_pos_left q hp.pos).trans
      (by simpa [mul_comm] using hprod)
    exact ⟨hp, hpN, hq, hqN, hpq, hprod⟩

/-- Ordered products of two distinct primes have unique coordinates. -/
lemma prime_product_unique {p q r s : ℕ}
    (hp : p.Prime) (_hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hrs : r < s) (hprod : p * q = r * s) :
    p = r ∧ q = s := by
  have hpdvd : p ∣ r * s := by
    rw [← hprod]
    exact dvd_mul_right p q
  rcases (hp.dvd_mul.mp hpdvd) with hpr | hps
  · have hpr' : p = r := (Nat.dvd_prime hr).mp hpr |>.resolve_left hp.ne_one
    subst r
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos hprod⟩
  · have hps' : p = s := (Nat.dvd_prime hs).mp hps |>.resolve_left hp.ne_one
    subst s
    have hqr : q = r := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      simpa [mul_comm] using hprod
    subst r
    omega

lemma primePair_product_injective (N : ℕ) :
    Set.InjOn (fun pq : ℕ × ℕ ↦ pq.1 * pq.2) (primePairs N : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  rcases a with ⟨p, q⟩
  rcases b with ⟨r, s⟩
  simp only [Finset.mem_coe, mem_primePairs] at ha hb
  obtain ⟨hpr, hqs⟩ := prime_product_unique ha.1 ha.2.1 hb.1 hb.2.1
    ha.2.2.1 hb.2.2.1 hab
  simp [hpr, hqs]

/-- The finite set of squarefree semiprimes in `[1, N]`. -/
def boundedSemiprimes (N : ℕ) : Finset ℕ :=
  (primePairs N).image fun pq ↦ pq.1 * pq.2

@[simp] lemma mem_boundedSemiprimes {N n : ℕ} :
    n ∈ boundedSemiprimes N ↔ n ∈ squarefreeSemiprimes ∧ 1 ≤ n ∧ n ≤ N := by
  constructor
  · intro hn
    simp only [boundedSemiprimes, Finset.mem_image] at hn
    rcases hn with ⟨⟨p, q⟩, hpq, rfl⟩
    simp only [mem_primePairs] at hpq
    exact ⟨⟨p, q, hpq.1, hpq.2.1, hpq.2.2.1, rfl⟩,
      Nat.mul_pos hpq.1.pos hpq.2.1.pos, hpq.2.2.2⟩
  · rintro ⟨⟨p, q, hp, hq, hpq, rfl⟩, -, hN⟩
    simp only [boundedSemiprimes, Finset.mem_image]
    exact ⟨(p, q), mem_primePairs.mpr ⟨hp, hq, hpq, hN⟩, rfl⟩

/-- The bounded semiprimes are exactly the images of the bounded prime pairs. -/
lemma boundedSemiprimes_eq_image_primePairs (N : ℕ) :
    boundedSemiprimes N = (primePairs N).image fun pq ↦ pq.1 * pq.2 := by
  rfl

/-- Reciprocal mass of the squarefree semiprimes up to a natural frontier. -/
noncomputable def semiprimeMass (N : ℕ) : ℝ :=
  ∑ n ∈ boundedSemiprimes N, (1 : ℝ) / n

/-- Reciprocal mass of the primes up to a natural frontier. -/
noncomputable abbrev primeMass (N : ℕ) : ℝ := Erdos469.primeReciprocalSum N

lemma semiprimeMass_eq_sum_primePairs (N : ℕ) :
    semiprimeMass N = ∑ pq ∈ primePairs N, (1 : ℝ) / (pq.1 * pq.2) := by
  rw [semiprimeMass, show boundedSemiprimes N =
    (primePairs N).image (fun pq ↦ pq.1 * pq.2) from boundedSemiprimes_eq_image_primePairs N]
  rw [Finset.sum_image (primePair_product_injective N)]
  simp only [Nat.cast_mul]

lemma ltPairs_primesThrough_sqrt_subset_primePairs (N : ℕ) :
    ltPairs (Erdos469.primesThrough N.sqrt) ⊆ primePairs N := by
  intro pq hpq
  rcases pq with ⟨p, q⟩
  simp only [ltPairs, Finset.mem_filter, Finset.mem_product,
    Erdos469.mem_primesThrough] at hpq
  exact mem_primePairs.mpr ⟨hpq.1.1.1, hpq.1.2.1, hpq.2,
    (Nat.mul_le_mul hpq.1.1.2 hpq.1.2.2).trans (Nat.sqrt_le N)⟩

lemma sum_primeSquares_le_primeMass (N : ℕ) :
    (∑ p ∈ Erdos469.primesThrough N, ((p : ℝ)⁻¹) ^ 2) ≤ primeMass N := by
  change (∑ p ∈ Erdos469.primesThrough N, ((p : ℝ)⁻¹) ^ 2) ≤
    ∑ p ∈ Erdos469.primesThrough N, (p : ℝ)⁻¹
  apply Finset.sum_le_sum
  intro p hp
  have hp' := (Erdos469.mem_primesThrough.mp hp).1
  have hpinv : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hple : (p : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast hp'.one_le
  nlinarith

/-- A coarse but uniform lower bound for the semiprime reciprocal mass. -/
lemma primeMass_sqrt_sq_sub_le_two_mul_semiprimeMass (N : ℕ) :
    primeMass N.sqrt ^ 2 - primeMass N.sqrt ≤ 2 * semiprimeMass N := by
  let s := Erdos469.primesThrough N.sqrt
  let small : ℝ := ∑ pq ∈ ltPairs s, (1 : ℝ) / (pq.1 * pq.2)
  have hsmall : small ≤ semiprimeMass N := by
    rw [semiprimeMass_eq_sum_primePairs]
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (ltPairs_primesThrough_sqrt_subset_primePairs N)
    intro pq hpq hnot
    positivity
  have hid : 2 * small = primeMass N.sqrt ^ 2 -
      ∑ p ∈ s, ((p : ℝ)⁻¹) ^ 2 := by
    simpa only [small, s, one_div, Nat.cast_mul, mul_inv_rev, mul_comm,
      primeMass, Erdos469.primeReciprocalSum] using
      two_mul_sum_ltPairs s (fun p : ℕ ↦ (p : ℝ)⁻¹)
  have hsquares : (∑ p ∈ s, ((p : ℝ)⁻¹) ^ 2) ≤ primeMass N.sqrt := by
    simpa only [s] using sum_primeSquares_le_primeMass N.sqrt
  linarith

/-- A divisor of a product of two primes is one of the four evident divisors. -/
lemma dvd_prime_mul_prime_cases {d p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p * q) : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  rcases Nat.dvd_mul.mp hd with ⟨a, b, ha, hb, rfl⟩
  rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> simp

/-- Divisibility between two products of distinct primes forces equality. -/
lemma prime_mul_prime_eq_of_dvd {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (_hrs : r ≠ s) (h : p * q ∣ r * s) : p * q = r * s := by
  have hp_dvd : p ∣ r * s := (Nat.dvd_mul_right p q).trans h
  have hq_dvd : q ∣ r * s := (dvd_mul_left q p).trans h
  rcases hp.dvd_mul.mp hp_dvd with hpr | hps
  · have hpr' : p = r := (Nat.dvd_prime hr).mp hpr |>.resolve_left hp.ne_one
    rcases hq.dvd_mul.mp hq_dvd with hqr | hqs
    · have hqr' : q = r := (Nat.dvd_prime hr).mp hqr |>.resolve_left hq.ne_one
      exact (hpq (hpr'.trans hqr'.symm)).elim
    · have hqs' : q = s := (Nat.dvd_prime hs).mp hqs |>.resolve_left hq.ne_one
      simp [hpr', hqs']
  · have hps' : p = s := (Nat.dvd_prime hs).mp hps |>.resolve_left hp.ne_one
    rcases hq.dvd_mul.mp hq_dvd with hqr | hqs
    · have hqr' : q = r := (Nat.dvd_prime hr).mp hqr |>.resolve_left hq.ne_one
      simp [hps', hqr', mul_comm]
    · have hqs' : q = s := (Nat.dvd_prime hs).mp hqs |>.resolve_left hq.ne_one
      exact (hpq (hps'.trans hqs'.symm)).elim

/-- The GCD of two distinct squarefree semiprimes is either one or a shared prime. -/
lemma gcd_semiprimes_le_collision_sum {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hrs : r ≠ s) (hne : p * q ≠ r * s) :
    (p * q).gcd (r * s) ≤
      1 + (if p = r then p else 0) + (if p = s then p else 0) +
        (if q = r then q else 0) + (if q = s then q else 0) := by
  rcases dvd_prime_mul_prime_cases hp hq (Nat.gcd_dvd_left (p * q) (r * s)) with
    hd | hd | hd | hd
  · rw [hd]
    omega
  · have hdrs : p ∣ r * s := by
      rw [← hd]
      exact Nat.gcd_dvd_right (p * q) (r * s)
    rcases hp.dvd_mul.mp hdrs with hpr | hps
    · have hpr' : p = r := (Nat.dvd_prime hr).mp hpr |>.resolve_left hp.ne_one
      rw [hd, hpr']
      simp
      omega
    · have hps' : p = s := (Nat.dvd_prime hs).mp hps |>.resolve_left hp.ne_one
      rw [hd, hps']
      simp
      omega
  · have hdrs : q ∣ r * s := by
      rw [← hd]
      exact Nat.gcd_dvd_right (p * q) (r * s)
    rcases hq.dvd_mul.mp hdrs with hqr | hqs
    · have hqr' : q = r := (Nat.dvd_prime hr).mp hqr |>.resolve_left hq.ne_one
      rw [hd, hqr']
      simp
      omega
    · have hqs' : q = s := (Nat.dvd_prime hs).mp hqs |>.resolve_left hq.ne_one
      rw [hd, hqs']
      simp
  · have hdiv : p * q ∣ r * s := by
      have := Nat.gcd_dvd_right (p * q) (r * s)
      rwa [hd] at this
    exact (hne (prime_mul_prime_eq_of_dvd hp hq hr hs hpq hrs hdiv)).elim

lemma one_div_lcm_eq_gcd_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (1 : ℝ) / a.lcm b = (a.gcd b : ℝ) / ((a : ℝ) * b) := by
  have hlcm : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
  have hab : (a : ℝ) * b ≠ 0 := by positivity
  have hreal : (a.gcd b : ℝ) * (a.lcm b : ℝ) = (a : ℝ) * b := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  field_simp
  nlinarith [hreal]

/-- Pointwise collision bound for the LCM reciprocal of two distinct prime pairs. -/
lemma one_div_lcm_prime_products_le {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hrs : r ≠ s) (hne : p * q ≠ r * s) :
    (1 : ℝ) / (p * q).lcm (r * s) ≤
      (1 + (if p = r then p else 0) + (if p = s then p else 0) +
        (if q = r then q else 0) + (if q = s then q else 0)) /
          ((p : ℝ) * q * ((r : ℝ) * s)) := by
  rw [one_div_lcm_eq_gcd_div (Nat.mul_pos hp.pos hq.pos) (Nat.mul_pos hr.pos hs.pos)]
  push_cast
  gcongr
  exact_mod_cast gcd_semiprimes_le_collision_sum hp hq hr hs hpq hrs hne

/-- Upper-triangular pairs of bounded semiprimes. -/
def boundedSemiprimeUpper (N : ℕ) : Finset (ℕ × ℕ) :=
  ((boundedSemiprimes N) ×ˢ (boundedSemiprimes N)).filter fun ab ↦ ab.1 < ab.2

/-- The same upper triangle in unique prime-pair coordinates. -/
def primePairUpper (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((primePairs N) ×ˢ (primePairs N)).filter fun zw ↦
    zw.1.1 * zw.1.2 < zw.2.1 * zw.2.2

@[simp] lemma mem_primePairUpper {N : ℕ} {z w : ℕ × ℕ} :
    (z, w) ∈ primePairUpper N ↔
      z ∈ primePairs N ∧ w ∈ primePairs N ∧ z.1 * z.2 < w.1 * w.2 := by
  simp only [primePairUpper, Finset.mem_filter, Finset.mem_product]
  tauto

lemma primePairPair_product_injective (N : ℕ) :
    Set.InjOn
      (fun zw : (ℕ × ℕ) × (ℕ × ℕ) ↦
        (zw.1.1 * zw.1.2, zw.2.1 * zw.2.2))
      (primePairUpper N : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
  intro zw hzw uv huv heq
  have hzw' := mem_primePairUpper.mp hzw
  have huv' := mem_primePairUpper.mp huv
  have hleft := congrArg Prod.fst heq
  have hright := congrArg Prod.snd heq
  have hz := primePair_product_injective N hzw'.1 huv'.1 hleft
  have hw := primePair_product_injective N hzw'.2.1 huv'.2.1 hright
  exact Prod.ext hz hw

lemma boundedSemiprimeUpper_eq_image_primePairUpper (N : ℕ) :
    boundedSemiprimeUpper N = (primePairUpper N).image fun zw ↦
      (zw.1.1 * zw.1.2, zw.2.1 * zw.2.2) := by
  ext ab
  rcases ab with ⟨a, b⟩
  constructor
  · intro hab
    simp only [boundedSemiprimeUpper, Finset.mem_filter, Finset.mem_product] at hab
    simp only [Finset.mem_image]
    rw [boundedSemiprimes_eq_image_primePairs] at hab
    rcases Finset.mem_image.mp hab.1.1 with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hab.1.2 with ⟨w, hw, rfl⟩
    exact ⟨(z, w), mem_primePairUpper.mpr ⟨hz, hw, hab.2⟩, rfl⟩
  · intro hab
    simp only [Finset.mem_image] at hab
    rcases hab with ⟨⟨z, w⟩, hzw, hab⟩
    injection hab with ha hb
    subst a
    subst b
    have hzw' := mem_primePairUpper.mp hzw
    simp only [boundedSemiprimeUpper, Finset.mem_filter, Finset.mem_product]
    rw [boundedSemiprimes_eq_image_primePairs]
    exact ⟨⟨Finset.mem_image.mpr ⟨z, hzw'.1, rfl⟩,
      Finset.mem_image.mpr ⟨w, hzw'.2.1, rfl⟩⟩, hzw'.2.2⟩

/-- The upper-triangular LCM energy at a natural frontier. -/
noncomputable def semiprimeEnergy (N : ℕ) : ℝ :=
  ∑ ab ∈ boundedSemiprimeUpper N, (1 : ℝ) / ab.1.lcm ab.2

lemma semiprimeEnergy_eq_sum_primePairUpper (N : ℕ) :
    semiprimeEnergy N = ∑ zw ∈ primePairUpper N,
      (1 : ℝ) / (zw.1.1 * zw.1.2).lcm (zw.2.1 * zw.2.2) := by
  rw [semiprimeEnergy, boundedSemiprimeUpper_eq_image_primePairUpper]
  rw [Finset.sum_image (primePairPair_product_injective N)]

private lemma sum_product_weight (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ s ×ˢ s, f z.1 * f z.2) = (∑ x ∈ s, f x) ^ 2 := by
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring

private lemma sum_triple_weight (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ (s ×ˢ s) ×ˢ s, f z.1.1 * f z.1.2 * f z.2) =
      (∑ x ∈ s, f x) ^ 3 := by
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_product_weight]
  ring

private lemma sum_quad_weight (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s),
      f z.1.1 * f z.1.2 * f z.2.1 * f z.2.2) = (∑ x ∈ s, f x) ^ 4 := by
  rw [Finset.sum_product]
  have hp (z : ℕ × ℕ) :
      (∑ w ∈ s ×ˢ s, f z.1 * f z.2 * f w.1 * f w.2) =
        (f z.1 * f z.2) * ∑ w ∈ s ×ˢ s, f w.1 * f w.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    ring
  simp_rw [hp]
  rw [← Finset.sum_mul, sum_product_weight]
  ring

private noncomputable def lcmBaseTerm
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  1 / ((z.1.1 : ℝ) * z.1.2 * ((z.2.1 : ℝ) * z.2.2))

private noncomputable def collision11
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  ((if z.1.1 = z.2.1 then z.1.1 else 0 : ℕ) : ℝ) /
    ((z.1.1 : ℝ) * z.1.2 * ((z.2.1 : ℝ) * z.2.2))

private noncomputable def collision12
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  ((if z.1.1 = z.2.2 then z.1.1 else 0 : ℕ) : ℝ) /
    ((z.1.1 : ℝ) * z.1.2 * ((z.2.1 : ℝ) * z.2.2))

private noncomputable def collision21
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  ((if z.1.2 = z.2.1 then z.1.2 else 0 : ℕ) : ℝ) /
    ((z.1.1 : ℝ) * z.1.2 * ((z.2.1 : ℝ) * z.2.2))

private noncomputable def collision22
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  ((if z.1.2 = z.2.2 then z.1.2 else 0 : ℕ) : ℝ) /
    ((z.1.1 : ℝ) * z.1.2 * ((z.2.1 : ℝ) * z.2.2))

private noncomputable def lcmMajorant
    (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  lcmBaseTerm z + collision11 z + collision12 z + collision21 z + collision22 z

private lemma one_div_lcm_le_lcmMajorant {z w : ℕ × ℕ}
    (hz : z ∈ primePairs N) (hw : w ∈ primePairs N)
    (hne : z.1 * z.2 ≠ w.1 * w.2) :
    (1 : ℝ) / (z.1 * z.2).lcm (w.1 * w.2) ≤ lcmMajorant (z, w) := by
  rcases z with ⟨p, q⟩
  rcases w with ⟨r, s⟩
  simp only [mem_primePairs] at hz hw
  have h := one_div_lcm_prime_products_le hz.1 hz.2.1 hw.1 hw.2.1
    (ne_of_lt hz.2.2.1) (ne_of_lt hw.2.2.1) hne
  rw [lcmMajorant, lcmBaseTerm, collision11, collision12, collision21, collision22]
  convert h using 1
  all_goals ring

private lemma sum_lcmBaseTerm (s : Finset ℕ) :
    (∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), lcmBaseTerm z) =
      (∑ p ∈ s, (p : ℝ)⁻¹) ^ 4 := by
  have hterm (p q r t : ℕ) : lcmBaseTerm ((p, q), (r, t)) =
      (p : ℝ)⁻¹ * (q : ℝ)⁻¹ * (r : ℝ)⁻¹ * (t : ℝ)⁻¹ := by
    simp only [lcmBaseTerm, one_div]
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev]
    ring
  simp_rw [hterm]
  exact sum_quad_weight s fun p ↦ (p : ℝ)⁻¹

private lemma sum_collision11 (s : Finset ℕ) (hpos : ∀ p ∈ s, 0 < p) :
    (∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), collision11 z) =
      (∑ p ∈ s, (p : ℝ)⁻¹) ^ 3 := by
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  simp only [collision11]
  have hone (p : ℕ) (hp : p ∈ s) (q t : ℕ) :
      (∑ r ∈ s, ((if p = r then p else 0 : ℕ) : ℝ) /
        ((p : ℝ) * q * ((r : ℝ) * t))) =
          (p : ℝ)⁻¹ * (q : ℝ)⁻¹ * (t : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single p]
    · simp only [if_pos]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
      field_simp
    · intro b hb hbp
      simp [hbp.symm]
    · intro hnot
      exact (hnot hp).elim
  have hinner (p : ℕ) (hp : p ∈ s) (q : ℕ) :
      (∑ r ∈ s, ∑ t ∈ s, ((if p = r then p else 0 : ℕ) : ℝ) /
        ((p : ℝ) * q * ((r : ℝ) * t))) =
          ∑ t ∈ s, (p : ℝ)⁻¹ * (q : ℝ)⁻¹ * (t : ℝ)⁻¹ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    exact hone p hp q t
  rw [show (∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, ∑ t ∈ s,
      ((if p = r then p else 0 : ℕ) : ℝ) / ((p : ℝ) * q * ((r : ℝ) * t))) =
      ∑ p ∈ s, ∑ q ∈ s, ∑ t ∈ s,
        (p : ℝ)⁻¹ * (q : ℝ)⁻¹ * (t : ℝ)⁻¹ by
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    exact hinner p hp q]
  simpa only [Finset.sum_product] using
    sum_triple_weight s fun p ↦ (p : ℝ)⁻¹

private lemma sum_collision12_eq_sum_collision11 (s : Finset ℕ) :
    (∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), collision12 z) =
      ∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), collision11 z := by
  refine Finset.sum_bij (fun z _ ↦ (z.1, (z.2.2, z.2.1))) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_product] at hz ⊢
    aesop
  · intro a ha b hb hab
    exact Prod.ext (congrArg (fun z ↦ z.1) hab)
      (Prod.ext (congrArg (fun z ↦ z.2.2) hab) (congrArg (fun z ↦ z.2.1) hab))
  · intro b hb
    refine ⟨(b.1, (b.2.2, b.2.1)), ?_, rfl⟩
    simp only [Finset.mem_product] at hb ⊢
    exact ⟨hb.1, hb.2.2, hb.2.1⟩
  · intro z hz
    simp only [collision12, collision11]
    ring

private lemma sum_collision21_eq_sum_collision11 (s : Finset ℕ) :
    (∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), collision21 z) =
      ∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), collision11 z := by
  refine Finset.sum_bij (fun z _ ↦ ((z.1.2, z.1.1), z.2)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_product] at hz ⊢
    aesop
  · intro a ha b hb hab
    exact Prod.ext
      (Prod.ext (congrArg (fun z ↦ z.1.2) hab) (congrArg (fun z ↦ z.1.1) hab))
      (congrArg (fun z ↦ z.2) hab)
  · intro b hb
    refine ⟨((b.1.2, b.1.1), b.2), ?_, rfl⟩
    simp only [Finset.mem_product] at hb ⊢
    exact ⟨⟨hb.1.2, hb.1.1⟩, hb.2⟩
  · intro z hz
    simp only [collision21, collision11]
    ring

private lemma sum_collision22_eq_sum_collision11 (s : Finset ℕ) :
    (∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), collision22 z) =
      ∑ z ∈ (s ×ˢ s) ×ˢ (s ×ˢ s), collision11 z := by
  refine Finset.sum_bij
    (fun z _ ↦ ((z.1.2, z.1.1), (z.2.2, z.2.1))) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_product] at hz ⊢
    aesop
  · intro a ha b hb hab
    exact Prod.ext
      (Prod.ext (congrArg (fun z ↦ z.1.2) hab) (congrArg (fun z ↦ z.1.1) hab))
      (Prod.ext (congrArg (fun z ↦ z.2.2) hab) (congrArg (fun z ↦ z.2.1) hab))
  · intro b hb
    refine ⟨((b.1.2, b.1.1), (b.2.2, b.2.1)), ?_, rfl⟩
    simp only [Finset.mem_product] at hb ⊢
    exact ⟨⟨hb.1.2, hb.1.1⟩, hb.2.2, hb.2.1⟩
  · intro z hz
    simp only [collision22, collision11]
    ring

private lemma lcmMajorant_nonneg (z : (ℕ × ℕ) × (ℕ × ℕ)) :
    0 ≤ lcmMajorant z := by
  simp only [lcmMajorant, lcmBaseTerm, collision11, collision12, collision21, collision22]
  positivity

private lemma sum_lcmMajorant_primesThrough (N : ℕ) :
    (∑ z ∈ ((Erdos469.primesThrough N) ×ˢ (Erdos469.primesThrough N)) ×ˢ
        ((Erdos469.primesThrough N) ×ˢ (Erdos469.primesThrough N)), lcmMajorant z) =
      primeMass N ^ 4 + 4 * primeMass N ^ 3 := by
  let s := Erdos469.primesThrough N
  have hpos : ∀ p ∈ s, 0 < p := fun p hp ↦
    (Erdos469.mem_primesThrough.mp hp).1.pos
  simp only [lcmMajorant, Finset.sum_add_distrib]
  rw [sum_lcmBaseTerm, sum_collision12_eq_sum_collision11,
    sum_collision21_eq_sum_collision11, sum_collision22_eq_sum_collision11,
    sum_collision11 s hpos]
  dsimp [s, primeMass, Erdos469.primeReciprocalSum]
  ring

/-- The semiprime LCM energy is bounded by a fourth and a third power of prime mass. -/
lemma semiprimeEnergy_le_primeMass (N : ℕ) :
    semiprimeEnergy N ≤ primeMass N ^ 4 + 4 * primeMass N ^ 3 := by
  rw [semiprimeEnergy_eq_sum_primePairUpper]
  calc
    (∑ zw ∈ primePairUpper N,
        (1 : ℝ) / (zw.1.1 * zw.1.2).lcm (zw.2.1 * zw.2.2)) ≤
        ∑ zw ∈ primePairUpper N, lcmMajorant zw := by
      apply Finset.sum_le_sum
      intro zw hzw
      have hzw' := mem_primePairUpper.mp hzw
      exact one_div_lcm_le_lcmMajorant hzw'.1 hzw'.2.1 (ne_of_lt hzw'.2.2)
    _ ≤ ∑ zw ∈ ((Erdos469.primesThrough N) ×ˢ (Erdos469.primesThrough N)) ×ˢ
        ((Erdos469.primesThrough N) ×ˢ (Erdos469.primesThrough N)), lcmMajorant zw := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro zw hzw
        have hzw' := mem_primePairUpper.mp hzw
        rcases zw with ⟨⟨p, q⟩, ⟨r, s⟩⟩
        simp only [Finset.mem_product]
        simp only [mem_primePairs] at hzw'
        exact ⟨⟨Erdos469.mem_primesThrough.mpr ⟨hzw'.1.1,
          (Nat.le_mul_of_pos_right p hzw'.1.2.1.pos).trans hzw'.1.2.2.2⟩,
          Erdos469.mem_primesThrough.mpr ⟨hzw'.1.2.1,
            (Nat.le_mul_of_pos_left q hzw'.1.1.pos).trans
              (by simpa [mul_comm] using hzw'.1.2.2.2)⟩⟩,
          ⟨Erdos469.mem_primesThrough.mpr ⟨hzw'.2.1.1,
            (Nat.le_mul_of_pos_right r hzw'.2.1.2.1.pos).trans hzw'.2.1.2.2.2⟩,
          Erdos469.mem_primesThrough.mpr ⟨hzw'.2.1.2.1,
            (Nat.le_mul_of_pos_left s hzw'.2.1.1.pos).trans
              (by simpa [mul_comm] using hzw'.2.1.2.2.2)⟩⟩⟩
      · intro zw hzw hnot
        exact lcmMajorant_nonneg zw
    _ = primeMass N ^ 4 + 4 * primeMass N ^ 3 :=
      sum_lcmMajorant_primesThrough N

/-! ## Quantitative estimates -/

lemma tendsto_natLogLog :
    Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- A deliberately coarse comparison between `log N` and `log √N`. -/
lemma log_nat_le_three_mul_log_sqrt (N : ℕ) (hN : 16 ≤ N) :
    Real.log (N : ℝ) ≤ 3 * Real.log (N.sqrt : ℝ) := by
  have hM : 4 ≤ N.sqrt := Nat.le_sqrt.mpr hN
  have hMpos : (0 : ℝ) < N.sqrt := by exact_mod_cast (lt_of_lt_of_le (by omega) hM)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  have hsqrt : N < (N.sqrt + 1) * (N.sqrt + 1) := by
    simpa [pow_two] using Nat.lt_succ_sqrt N
  have hboundNat : N ≤ 4 * (N.sqrt * N.sqrt) := by
    nlinarith
  have hbound : (N : ℝ) ≤ 4 * ((N.sqrt : ℝ) * N.sqrt) := by
    exact_mod_cast hboundNat
  calc
    Real.log (N : ℝ) ≤ Real.log (4 * ((N.sqrt : ℝ) * N.sqrt)) :=
      Real.log_le_log hNpos hbound
    _ = Real.log 4 + 2 * Real.log (N.sqrt : ℝ) := by
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
          (mul_ne_zero hMpos.ne' hMpos.ne'),
        Real.log_mul hMpos.ne' hMpos.ne']
      ring
    _ ≤ 3 * Real.log (N.sqrt : ℝ) := by
      have hlog4 : Real.log (4 : ℝ) ≤ Real.log (N.sqrt : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hM)
      linarith

/-- On a sufficiently large range, taking a square root loses at most a factor two
in the second iterated logarithm. -/
lemma half_logLog_le_logLog_sqrt (N : ℕ) (hN : 16 ≤ N)
    (hlarge : 2 * Real.log 3 ≤ Real.log (Real.log (N : ℝ))) :
    (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
      Real.log (Real.log (N.sqrt : ℝ)) := by
  have hM : 4 ≤ N.sqrt := Nat.le_sqrt.mpr hN
  have hlogMpos : 0 < Real.log (N.sqrt : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N.sqrt by omega))
  have hlogNpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by omega) hN))
  have hcmp := log_nat_le_three_mul_log_sqrt N hN
  have hlogcmp := Real.log_le_log hlogNpos hcmp
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hlogMpos.ne'] at hlogcmp
  linarith

lemma primeMass_nonneg (N : ℕ) : 0 ≤ primeMass N := by
  change 0 ≤ ∑ p ∈ Erdos469.primesThrough N, (p : ℝ)⁻¹
  positivity

/-- The repository's unconditional reciprocal-prime Mertens theorem, split into
the two inequalities used below. -/
lemma primeMass_mertens_bounds (N : ℕ) (hN : 2 ≤ N) :
    Real.log (Real.log (N : ℝ)) - Erdos469.reciprocalPrimeMertensConstant ≤
        primeMass N ∧
      primeMass N ≤ Real.log (Real.log (N : ℝ)) +
        Erdos469.reciprocalPrimeMertensConstant := by
  have h := Erdos469.abs_primeReciprocalSum_sub_logLog_le hN
  constructor <;> linarith [neg_le_abs
    (primeMass N - Real.log (Real.log (N : ℝ))),
    le_abs_self (primeMass N - Real.log (Real.log (N : ℝ)))]

/-- The quantitative estimates needed for the counterexample, with constants
chosen for easy formal arithmetic. -/
lemma semiprime_quantitative_bounds (N : ℕ) (hN : 16 ≤ N)
    (hlog3 : 2 * Real.log 3 ≤ Real.log (Real.log (N : ℝ)))
    (hMertens : 4 * Erdos469.reciprocalPrimeMertensConstant ≤
      Real.log (Real.log (N : ℝ)))
    (hlarge : 8 ≤ Real.log (Real.log (N : ℝ))) :
    let L := Real.log (Real.log (N : ℝ))
    L ^ 2 / 64 ≤ semiprimeMass N ∧
      semiprimeEnergy N ≤ 48 * L ^ 4 := by
  let L := Real.log (Real.log (N : ℝ))
  let M := N.sqrt
  have hM4 : 4 ≤ M := Nat.le_sqrt.mpr hN
  have hM2 : 2 ≤ M := hM4.trans' (by omega)
  have hhalf : (1 / 2 : ℝ) * L ≤
      Real.log (Real.log (M : ℝ)) := by
    exact half_logLog_le_logLog_sqrt N hN hlog3
  have hboundsM := primeMass_mertens_bounds M hM2
  have hboundsN := primeMass_mertens_bounds N (by omega)
  have hCnonneg := Erdos469.reciprocalPrimeMertensConstant_nonneg
  have hLnonneg : 0 ≤ L := by linarith
  have hMsqrtLower : L / 4 ≤ primeMass M := by
    dsimp [L] at hMertens ⊢
    dsimp [L, M] at hhalf hboundsM
    linarith
  have hMNupper : primeMass N ≤ 2 * L := by
    dsimp [L] at hboundsN ⊢
    linarith
  have hMsqrtTwo : 2 ≤ primeMass M := by
    calc
      (2 : ℝ) ≤ L / 4 := by linarith
      _ ≤ primeMass M := hMsqrtLower
  have hmassCore := primeMass_sqrt_sq_sub_le_two_mul_semiprimeMass N
  have hmass : L ^ 2 / 64 ≤ semiprimeMass N := by
    have hsq : (L / 4) ^ 2 ≤ primeMass M ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hMsqrtLower 2
    have hhalfSq : primeMass M ^ 2 / 2 ≤
        primeMass M ^ 2 - primeMass M := by
      nlinarith [mul_nonneg (primeMass_nonneg M) (sub_nonneg.mpr hMsqrtTwo)]
    nlinarith
  have henergyCore := semiprimeEnergy_le_primeMass N
  have hpow4 : primeMass N ^ 4 ≤ (2 * L) ^ 4 :=
    pow_le_pow_left₀ (primeMass_nonneg N) hMNupper 4
  have hpow3 : primeMass N ^ 3 ≤ (2 * L) ^ 3 :=
    pow_le_pow_left₀ (primeMass_nonneg N) hMNupper 3
  have hL3le4 : L ^ 3 ≤ L ^ 4 := by
    have h := mul_nonneg (pow_nonneg hLnonneg 3)
      (sub_nonneg.mpr (show (1 : ℝ) ≤ L by linarith))
    nlinarith
  have henergy : semiprimeEnergy N ≤ 48 * L ^ 4 := by
    calc
      semiprimeEnergy N ≤ primeMass N ^ 4 + 4 * primeMass N ^ 3 := henergyCore
      _ ≤ (2 * L) ^ 4 + 4 * (2 * L) ^ 3 := by linarith
      _ = 16 * L ^ 4 + 32 * L ^ 3 := by ring
      _ ≤ 48 * L ^ 4 := by linarith
  exact ⟨hmass, henergy⟩

lemma eventually_semiprime_quantitative_bounds :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log (Real.log (N : ℝ))
      8 ≤ L ∧ L ^ 2 / 64 ≤ semiprimeMass N ∧
        semiprimeEnergy N ≤ 48 * L ^ 4 := by
  have hlog3 := tendsto_natLogLog.eventually
    (eventually_ge_atTop (2 * Real.log 3))
  have hMertens := tendsto_natLogLog.eventually
    (eventually_ge_atTop (4 * Erdos469.reciprocalPrimeMertensConstant))
  have hlarge := tendsto_natLogLog.eventually (eventually_ge_atTop 8)
  filter_upwards [eventually_ge_atTop 16, hlog3, hMertens, hlarge] with
    N hN hlog3N hMertensN hlargeN
  exact ⟨hlargeN, semiprime_quantitative_bounds N hN hlog3N hMertensN hlargeN⟩

/-- The normalized LCM energy of the counterexample is eventually bounded by
an absolute constant. -/
lemma eventually_semiprime_normalizedEnergy_le :
    ∀ᶠ N : ℕ in atTop,
      1 / (semiprimeMass N) ^ 2 * semiprimeEnergy N ≤ 196608 := by
  filter_upwards [eventually_semiprime_quantitative_bounds] with N hN
  let L := Real.log (Real.log (N : ℝ))
  change 8 ≤ L ∧ L ^ 2 / 64 ≤ semiprimeMass N ∧
    semiprimeEnergy N ≤ 48 * L ^ 4 at hN
  rcases hN with ⟨hL, hmass, henergy⟩
  have hLpos : 0 < L := by linarith
  have hmasspos : 0 < semiprimeMass N := by
    have hsqpos : 0 < L ^ 2 / 64 := by positivity
    exact hsqpos.trans_le hmass
  have hmassSq : L ^ 4 / 4096 ≤ semiprimeMass N ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ L ^ 2 / 64) hmass 2
    nlinarith
  have henergy' : semiprimeEnergy N ≤ 196608 * semiprimeMass N ^ 2 := by
    calc
      semiprimeEnergy N ≤ 48 * L ^ 4 := henergy
      _ ≤ 196608 * semiprimeMass N ^ 2 := by nlinarith
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ (sq_pos_of_pos hmasspos)).2 henergy'

/-! ## Passage to the exact real-frontier specification -/

lemma sum_squarefreeSemiprimes_Icc_eq_semiprimeMass (x : ℝ) :
    (∑ n ∈ (squarefreeSemiprimes ∩ Icc 1 ⌊x⌋₊ : Set ℕ), (1 : ℝ) / n) =
      semiprimeMass ⌊x⌋₊ := by
  rw [semiprimeMass]
  apply Finset.sum_congr
  · ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_toFinset,
      mem_boundedSemiprimes]
  · intro n hn
    rfl

lemma sum_squarefreeSemiprime_bddProdUpper_eq_semiprimeEnergy (x : ℝ) :
    (∑ nm ∈ bddProdUpper squarefreeSemiprimes x,
      (1 : ℝ) / nm.1.lcm nm.2) = semiprimeEnergy ⌊x⌋₊ := by
  rw [semiprimeEnergy]
  apply Finset.sum_congr
  · ext nm
    rcases nm with ⟨a, b⟩
    simp only [Set.mem_toFinset, Set.mem_sep_iff, Set.mem_prod, Set.mem_inter_iff,
      Set.mem_Icc, boundedSemiprimeUpper, Finset.mem_filter, Finset.mem_product,
      mem_boundedSemiprimes]
  · intro nm hnm
    rfl

lemma tendsto_maxLogOne_maxLogOne :
    Tendsto (fun x : ℝ ↦ maxLogOne (maxLogOne x)) atTop atTop := by
  have hlogLog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine hlogLog.congr' ?_
  have hlogOne := Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  have hlogLogOne := hlogLog.eventually (eventually_ge_atTop 1)
  filter_upwards [hlogOne, hlogLogOne] with x hx hxx
  simp only [maxLogOne, max_eq_left hx, max_eq_left hxx]

/-- Comparison of the truncated iterated logarithm at a real point with the
ordinary iterated logarithm at its natural floor. -/
lemma half_maxLogOne_le_logLog_floor (x : ℝ) (hx : 2 ≤ x)
    (hlogOne : 1 ≤ Real.log x)
    (hlogLogOne : 1 ≤ Real.log (Real.log x))
    (hlogTwo : 2 * Real.log 2 ≤ Real.log x)
    (hlogLogTwo : 2 * Real.log 2 ≤ Real.log (Real.log x)) :
    (1 / 2 : ℝ) * maxLogOne (maxLogOne x) ≤
      Real.log (Real.log (⌊x⌋₊ : ℝ)) := by
  have hxpos : 0 < x := by linarith
  have hhalfpos : 0 < x / 2 := by positivity
  have hfloor : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    have hsub : x / 2 ≤ x - 1 := by linarith
    exact hsub.trans (Nat.sub_one_lt_floor x).le
  have hfloorpos : 0 < (⌊x⌋₊ : ℝ) := hhalfpos.trans_le hfloor
  have hlogFloor := Real.log_le_log hhalfpos hfloor
  have hhalfLog : (1 / 2 : ℝ) * Real.log x ≤
      Real.log (⌊x⌋₊ : ℝ) := by
    rw [Real.log_div hxpos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlogFloor
    linarith
  have hhalfLogPos : 0 < (1 / 2 : ℝ) * Real.log x := by
    have : 0 < Real.log x := by linarith [hlogTwo, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    positivity
  have hlogLogFloor := Real.log_le_log hhalfLogPos hhalfLog
  change (1 / 2 : ℝ) *
      max (Real.log (max (Real.log x) 1)) 1 ≤ _
  rw [max_eq_left hlogOne, max_eq_left hlogLogOne]
  rw [Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (ne_of_gt (show 0 < Real.log x by linarith))] at hlogLogFloor
  have hlogInvTwo : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hlogInvTwo] at hlogLogFloor
  linarith

/-- The hypothesis in the Erdős problem holds for the squarefree-semiprime
counterexample, now with exactly the real frontier and truncated logarithm of
the specification. -/
lemma tendsto_real_semiprimeMass_ratio :
    Tendsto (fun x : ℝ ↦
      1 / maxLogOne (maxLogOne x) * semiprimeMass ⌊x⌋₊)
      atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hlogLog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hfloorBounds := (tendsto_nat_floor_atTop (α := ℝ)).eventually
    eventually_semiprime_quantitative_bounds
  have hscaled : Tendsto (fun x : ℝ ↦
      (1 / 256 : ℝ) * maxLogOne (maxLogOne x)) atTop atTop :=
    tendsto_maxLogOne_maxLogOne.const_mul_atTop (by norm_num)
  have hb := hscaled.eventually (eventually_ge_atTop b)
  have hlogOne := Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  have hlogLogOne := hlogLog.eventually (eventually_ge_atTop 1)
  have hlogTwo := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2 * Real.log 2))
  have hlogLogTwo := hlogLog.eventually
    (eventually_ge_atTop (2 * Real.log 2))
  filter_upwards [eventually_ge_atTop 2, hfloorBounds, hb, hlogOne,
    hlogLogOne, hlogTwo, hlogLogTwo] with
    x hx hbounds hbX hlogOneX hlogLogOneX hlogTwoX hlogLogTwoX
  let K := maxLogOne (maxLogOne x)
  let L := Real.log (Real.log (⌊x⌋₊ : ℝ))
  change 8 ≤ L ∧ L ^ 2 / 64 ≤ semiprimeMass ⌊x⌋₊ ∧
    semiprimeEnergy ⌊x⌋₊ ≤ 48 * L ^ 4 at hbounds
  change b ≤ (1 / 256 : ℝ) * K at hbX
  have hK : (1 / 2 : ℝ) * K ≤ L := by
    exact half_maxLogOne_le_logLog_floor x hx hlogOneX hlogLogOneX
      hlogTwoX hlogLogTwoX
  have hKone : 1 ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hKone
  have hmass : K ^ 2 / 256 ≤ semiprimeMass ⌊x⌋₊ := by
    have hsq : ((1 / 2 : ℝ) * K) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (by positivity) hK 2
    nlinarith [hbounds.2.1]
  calc
    b ≤ (1 / 256 : ℝ) * K := hbX
    _ ≤ 1 / K * semiprimeMass ⌊x⌋₊ := by
      rw [show 1 / K * semiprimeMass ⌊x⌋₊ =
        semiprimeMass ⌊x⌋₊ / K by ring, le_div_iff₀ hKpos]
      nlinarith

lemma tendsto_squarefreeSemiprime_hypothesis :
    Tendsto (fun x : ℝ ↦
      1 / maxLogOne (maxLogOne x) *
        ∑ n ∈ (squarefreeSemiprimes ∩ Icc 1 ⌊x⌋₊ : Set ℕ), (1 : ℝ) / n)
      atTop atTop := by
  refine tendsto_real_semiprimeMass_ratio.congr' ?_
  filter_upwards [] with x
  rw [sum_squarefreeSemiprimes_Icc_eq_semiprimeMass]

lemma eventually_squarefreeSemiprime_normalizedEnergy_le :
    ∀ᶠ x : ℝ in atTop,
      1 / (∑ n ∈ (squarefreeSemiprimes ∩ Icc 1 ⌊x⌋₊ : Set ℕ),
          (1 : ℝ) / n) ^ 2 *
        ∑ nm ∈ bddProdUpper squarefreeSemiprimes x,
          (1 : ℝ) / nm.1.lcm nm.2 ≤ 196608 := by
  have hbounds := (tendsto_nat_floor_atTop (α := ℝ)).eventually
    eventually_semiprime_normalizedEnergy_le
  filter_upwards [hbounds] with x hx
  rw [sum_squarefreeSemiprimes_Icc_eq_semiprimeMass,
    sum_squarefreeSemiprime_bddProdUpper_eq_semiprimeEnergy]
  exact hx

lemma not_tendsto_atTop_of_eventually_le {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ᶠ x in atTop, f x ≤ C) : ¬ Tendsto f atTop atTop := by
  intro hf
  have hlarge := hf.eventually (eventually_ge_atTop (C + 1))
  rcases (hC.and hlarge).exists with ⟨x, hx, h'x⟩
  linarith

/-! ## Resolution of Erdős Problem 442 -/

/-- Erdős Problem 442 has a negative answer.  The set of squarefree semiprimes
satisfies the hypothesis, while its normalized LCM energy is eventually bounded. -/
theorem erdos_442 : ¬ ∀ (A : Set ℕ),
    Tendsto (fun x : ℝ ↦ 1 / maxLogOne (maxLogOne x) *
      ∑ n ∈ (A ∩ Icc 1 ⌊x⌋₊ : Set ℕ), (1 : ℝ) / n) atTop atTop →
    Tendsto (fun x : ℝ ↦ 1 / (∑ n ∈ (A ∩ Icc 1 ⌊x⌋₊ : Set ℕ),
      (1 : ℝ) / n) ^ 2 * ∑ nm ∈ bddProdUpper A x,
        (1 : ℝ) / nm.1.lcm nm.2) atTop atTop := by
  intro hclaimed
  have hdiverges := hclaimed squarefreeSemiprimes
    tendsto_squarefreeSemiprime_hypothesis
  exact (not_tendsto_atTop_of_eventually_le
    eventually_squarefreeSemiprime_normalizedEnergy_le) hdiverges

end

#print axioms erdos_442
-- 'Erdos442.erdos_442' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos442
