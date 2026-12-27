import Mathlib

namespace Erdos284

/-
# Erdős Problem 284

Let $f(k)$ be the maximal value of $n_1$ such that there exist $n_1<n_2<\cdots <n_k$ with
\[1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}.\]
Is it true that
\[f(k)=(1+o(1))\frac{k}{e-1}?\]

The answer is **yes**, essentially by Croot: `erdos_284` shows that $f(k)/k \to \frac{1}{e-1}$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos284.lean`), with Codex and GPT-5.6
Sol as formal authors; the 29 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_284` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos285/Basic.lean` -/

/-!
# Erdős Problem 285: elementary representation infrastructure

This file contains the definitions occurring literally in the formal-conjectures
statement, their equivalent finite-set formulation, and the elementary splitting
operation for Egyptian fractions.  The analytic and number-theoretic estimates in
Martin's theorem are intentionally kept out of this file.
-/

namespace Erdos285

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Conversion to finite sets -/

/-- The finite set of denominators occurring in an indexed family. -/
def denominatorFinset {k : ℕ} (n : Fin k.succ → ℕ) : Finset ℕ :=
  Finset.image n Finset.univ

theorem sum_denominatorFinset {k : ℕ} {n : Fin k.succ → ℕ}
    (hn : StrictMono n) :
    ∑ m ∈ denominatorFinset n, (1 : ℝ) / m = ∑ i, (1 : ℝ) / n i := by
  classical
  rw [denominatorFinset, Finset.sum_image]
  exact fun i _ j _ hij ↦ hn.injective hij

/-- Enumerate a finite set increasingly when its cardinality is `k + 1`. -/
def enumerate {k : ℕ} (A : Finset ℕ) (hA : A.card = k.succ) : Fin k.succ → ℕ :=
  A.orderEmbOfFin hA

theorem enumerate_strictMono {k : ℕ} (A : Finset ℕ) (hA : A.card = k.succ) :
    StrictMono (enumerate A hA) :=
  (A.orderEmbOfFin hA).strictMono

theorem range_enumerate {k : ℕ} (A : Finset ℕ) (hA : A.card = k.succ) :
    Set.range (enumerate A hA) = A := by
  exact A.range_orderEmbOfFin hA

@[simp] theorem denominatorFinset_enumerate {k : ℕ} (A : Finset ℕ)
    (hA : A.card = k.succ) :
    denominatorFinset (enumerate A hA) = A := by
  exact A.image_orderEmbOfFin_univ hA

theorem sum_enumerate {k : ℕ} (A : Finset ℕ) (hA : A.card = k.succ) :
    ∑ i, (1 : ℝ) / enumerate A hA i = ∑ m ∈ A, (1 : ℝ) / m := by
  calc
    ∑ i, (1 : ℝ) / enumerate A hA i =
        ∑ m ∈ denominatorFinset (enumerate A hA), (1 : ℝ) / m :=
      (sum_denominatorFinset (enumerate_strictMono A hA)).symm
    _ = ∑ m ∈ A, (1 : ℝ) / m := by
      rw [denominatorFinset_enumerate A hA]

/-! ## Splitting the largest denominator -/

end

end Erdos285

/-! ### Upstream module `ErdosProblems/Erdos285/UpperAssembly.lean` -/

/-!
# Erdős 285: Martin's upper-bound assembly

This file contains only the high-level bookkeeping in Proposition 4 of
Greg Martin's *Denser Egyptian fractions*.  The two difficult arithmetic
inputs are represented by explicit finite sets:

* `large` is the set supplied by the approximate-representation result
  (Proposition 6 in Martin's paper), and
* `correction` is the small-denominator set supplied by the exact-correction
  result (Proposition 7).

The theorem `propositionFour_upperAssembly` proves, rather than assumes, that
their union is disjoint, has the requested cardinality, has the exact
reciprocal sum, avoids zero, and has all denominators at most the chosen
cutoff.  `propositionFour_upperAssembly_eventually` is the filter-level form
used by an asymptotic proof.  The final two lemmas turn the quantitative
choice of the cutoff into convergence of its ratio to the number of terms.
-/

/-! ### Upstream module `UnitFractions/Definitions.lean` -/

namespace UnitFractions

noncomputable section
attribute [local instance] Classical.propDecidable

def rec_sum (A : Finset ℕ) : ℚ := A.sum fun n ↦ (1 : ℚ) / n

lemma rec_sum_disjoint {A B : Finset ℕ} (h : Disjoint A B) :
    rec_sum (A ∪ B) = rec_sum A + rec_sum B := by
  simpa [rec_sum] using (Finset.sum_union h (f := fun n : ℕ ↦ (1 : ℚ) / n))

end

end UnitFractions

/-! ### Upstream module `ErdosProblems/Erdos284/Basic.lean` -/

/-!
# Erdős Problem 284: elementary definitions and finite-set infrastructure

The problem maximizes the first denominator of a strictly increasing
Egyptian-fraction representation.  This file records the literal indexed
predicate, its finite-set form, and the natural-valued short-interval
interface used by the Croot construction.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A strictly increasing representation of one by exactly `k + 1` positive,
distinct unit fractions. -/
def Representation (k : ℕ) (n : Fin k.succ → ℕ) : Prop :=
  StrictMono n ∧ 0 ∉ Set.range n ∧ 1 = ∑ i, (1 : ℝ) / n i

/-- The possible first denominators of `k + 1`-term representations. -/
def FirstDenominators (k : ℕ) : Set ℕ :=
  {n 0 |
    (n : Fin k.succ → ℕ) (_ : StrictMono n) (_ : 0 ∉ Set.range n)
      (_ : 1 = ∑ i, (1 : ℝ) / n i)}

/-- `m` is the greatest possible first denominator for `k + 1` terms. -/
def IsMaximalFirstDenominator (k m : ℕ) : Prop :=
  IsGreatest (FirstDenominators k) m

@[simp] theorem mem_firstDenominators {k m : ℕ} :
    m ∈ FirstDenominators k ↔
      ∃ n : Fin k.succ → ℕ, Representation k n ∧ n 0 = m := by
  simp only [FirstDenominators, Representation, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hnmono, hnzero, hnsum, rfl⟩
    exact ⟨n, ⟨hnmono, hnzero, hnsum⟩, rfl⟩
  · rintro ⟨n, ⟨hnmono, hnzero, hnsum⟩, rfl⟩
    exact ⟨n, hnmono, hnzero, hnsum, rfl⟩

/-- The finite-set formulation used by all constructions. -/
structure FinsetRepresentation (t : ℕ) (A : Finset ℕ) : Prop where
  card_eq : A.card = t
  zero_not_mem : 0 ∉ A
  sum_eq : UnitFractions.rec_sum A = 1

/-- Increasingly enumerate a finite-set representation. -/
def enumerate {k : ℕ} (A : Finset ℕ) (hcard : A.card = k.succ) :
    Fin k.succ → ℕ :=
  Erdos285.enumerate A hcard

theorem representation_enumerate {k : ℕ} {A : Finset ℕ}
    (hA : FinsetRepresentation k.succ A) :
    Representation k (enumerate A hA.card_eq) := by
  unfold enumerate
  refine ⟨Erdos285.enumerate_strictMono A hA.card_eq, ?_, ?_⟩
  · rw [Erdos285.range_enumerate A hA.card_eq]
    simpa using hA.zero_not_mem
  · rw [Erdos285.sum_enumerate A hA.card_eq]
    have hcast := congrArg (fun q : ℚ ↦ (q : ℝ)) hA.sum_eq
    simpa [UnitFractions.rec_sum, Rat.cast_sum, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast] using hcast.symm

end

/-! ### Upstream module `UnitFractions/ForMathlib/IntegralRPow.lean` -/

noncomputable section

/-!
This file is mostly a compatibility layer for the old Lean 3 `for_mathlib/integral_rpow` file.
All of the main half-line `rpow` lemmas are now available in Mathlib 4 under standard names.
-/

end
/-! ### Upstream module `UnitFractions/ForMathlib/Misc.lean` -/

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

/-! ### Upstream module `UnitFractions/ForMathlib/BasicEstimates.lean` -/

noncomputable section

open _root_.Asymptotics _root_.Filter _root_.Finset _root_.MeasureTheory _root_.Real _root_.Set
/-!
This file contains the Lean 4 statement port of the old Lean 3
`for_mathlib/basic_estimates` file.

When a result already exists upstream in Mathlib 4, this file prefers the
Mathlib version instead of reintroducing a duplicate local theorem.
-/

theorem tendsto_log_coe_at_top : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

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
/-! ### Upstream module `UnitFractions/AuxiliaryLemmas.lean` -/

namespace UnitFractions

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

/-!
This file ports the statement surface of the old `src/aux_lemmas.lean`.

Several results from the Lean 3 file are now available directly in Mathlib 4, sometimes under
slightly different names. In particular, this file mainly re-exports or lightly repackages:

* `tendsto_mul_exp_add_div_pow_atTop`
* `tendsto_nat_ceil_atTop`
* `Nat.dvd_iff_prime_pow_dvd_dvd`
* `ArithmeticFunction.sigma_zero_apply`
* the harmonic-series asymptotics around `Real.eulerMascheroniConstant`

The remaining declarations below are included for API coverage.
-/

theorem sum_le_card_mul_real {A : Finset ℕ} {M : ℝ} {f : ℕ → ℝ}
    (h : ∀ n ∈ A, f n ≤ M) :
    A.sum f ≤ A.card * M := by
  simpa [nsmul_eq_mul] using (Finset.sum_le_card_nsmul A f M h)

theorem rec_sum_le_card_div {A : Finset ℕ} {M : ℝ} (hM : 0 < M) (h : ∀ n ∈ A, M ≤ (n : ℝ)) :
    (rec_sum A : ℝ) ≤ A.card / M := by
  have hsum : (rec_sum A : ℝ) = Finset.sum A (fun n => (1 : ℝ) / n) := by
    simp [rec_sum]
  calc
    (rec_sum A : ℝ) = Finset.sum A (fun n => (1 : ℝ) / n) := hsum
    _ ≤ A.card * (1 / M) := sum_le_card_mul_real fun n hn => by
      exact one_div_le_one_div_of_le hM (h n hn)
    _ = A.card / M := by simp [div_eq_mul_inv]

/-!
Compatibility declarations from the remainder of `src/aux_lemmas.lean`.

Theorems already available directly from Mathlib, such as `sum_pow`, `sum_pow'`, and
`sum_add_sum`, are not duplicated here.
-/

theorem exp_pol_lbound (k : ℕ) (x : ℝ) (h : 0 < x) : x ^ k < k.factorial * exp x := by
  let f : ℕ → ℝ := fun i ↦ x ^ i / i.factorial
  have hsum_nonneg : 0 ≤ Finset.sum (Finset.range k) f := by
    exact Finset.sum_nonneg fun _ _ ↦ by
      change 0 ≤ x ^ _ / _
      positivity
  have hsum_eq :
      Finset.sum (Finset.range (k + 2)) f = Finset.sum (Finset.range k) f + f k + f (k + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum :
      f k + f (k + 1) ≤ Finset.sum (Finset.range (k + 2)) f := by
    rw [hsum_eq]
    nlinarith
  have hpos : 0 < f (k + 1) := by
    change 0 < x ^ (k + 1) / (k + 1).factorial
    positivity
  have hlt :
      f k < Finset.sum (Finset.range (k + 2)) f := by
    calc
      f k < f k + f (k + 1) := by
        exact lt_add_of_pos_right (f k) hpos
      _ ≤ Finset.sum (Finset.range (k + 2)) f := hsum
  have hexp : Finset.sum (Finset.range (k + 2)) f ≤ exp x :=
    by simpa [f] using Real.sum_le_exp_of_nonneg (le_of_lt h) (k + 2)
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdiv : f k < exp x := lt_of_lt_of_le hlt hexp
  simp [f] at hdiv
  simpa [mul_comm] using (div_lt_iff₀ hfac).mp hdiv

theorem factorial_bound (t : ℕ) : ((t : ℝ) * exp (-1)) ^ t ≤ t.factorial := by
  by_cases h0 : t = 0
  · simp [h0]
  · have ht : 0 < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hlt : (t : ℝ) ^ t / exp t < t.factorial := by
      have hmain := exp_pol_lbound t t ht
      have hexp : 0 < exp (t : ℝ) := Real.exp_pos _
      rw [div_lt_iff₀ hexp]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
    have hpoweq : ((t : ℝ) * exp (-1)) ^ t = (t : ℝ) ^ t / exp t := by
      calc
        ((t : ℝ) * exp (-1)) ^ t = (t : ℝ) ^ t * (exp (-1)) ^ t := by rw [mul_pow]
        _ = (t : ℝ) ^ t * exp ((t : ℝ) * (-1)) := by
          rw [← Real.exp_nat_mul (-1) t]
        _ = (t : ℝ) ^ t / exp t := by
          rw [show ((t : ℝ) * (-1)) = -(t : ℝ) by ring, Real.exp_neg, div_eq_mul_inv]
    exact le_of_lt (hpoweq ▸ hlt)

end

end UnitFractions

/-! ### Upstream module `UnitFractions/Fourier.lean` -/

namespace UnitFractions

noncomputable section
attribute [local instance] Classical.propDecidable

/-!
This file ports the declaration surface of `src/fourier.lean`.

Mathlib 4 already provides much of the analytic API used here, especially the complex
exponential/trigonometric identities around:

* `Complex.exp_int_mul_two_pi_mul_I`
* `Complex.exp_ofReal_mul_I_re`
* `Complex.norm_exp_ofReal_mul_I`
* `Complex.two_cos`
-/

end

end UnitFractions

/-! ### Upstream module `ErdosProblems/Erdos285/PrimePowers.lean` -/

/-!
# Prime-power infrastructure for Erdős Problem 285

Martin's denominator-elimination argument measures an integer by its largest
*exact* prime-power part: if `p ^ e ∣ n` but `p ^ (e + 1) ∤ n`, the relevant
part is `p ^ e`.  Equivalently, it is a prime power `q ∣ n` for which
`q` is coprime to `n / q`.

This file packages that notion, the counting function `π⋆`, elementary linear
bounds for `π⋆`, reduced-rational denominator descent, and the exponential LCM
bound already available in the unit-fractions development.
-/

namespace Erdos285.PrimePowers

open _root_.Filter _root_.Finset
noncomputable section

/-- `lcm(1,2,...,y)`. -/
def initialLcm (y : ℕ) : ℕ :=
  (Icc 1 y).lcm id

/-- The reduced denominator of a finite unit-fraction sum divides the LCM of
its displayed denominators. -/
lemma recSum_den_dvd_lcm (A : Finset ℕ) :
    (UnitFractions.rec_sum A).den ∣ A.lcm id := by
  refine (Rat.den_sum_dvd_lcm_den A (fun n ↦ (1 : ℚ) / n)).trans ?_
  apply Finset.lcm_dvd
  intro n hn
  have hden : ((1 : ℚ) / n).den ∣ n := by
    have hdenZ : ((Rat.divInt 1 (n : ℤ)).den : ℤ) ∣ (n : ℤ) :=
      Rat.den_dvd 1 (n : ℤ)
    have heq : Rat.divInt 1 (n : ℤ) = (1 : ℚ) / n := by
      rw [Rat.divInt_eq_div]
      norm_num
    rw [heq] at hdenZ
    exact_mod_cast hdenZ
  exact hden.trans (Finset.dvd_lcm hn)

end

end Erdos285.PrimePowers

/-! ### Upstream module `ErdosProblems/Erdos285/ExactCorrection.lean` -/

/-!
# Exact finite correction and cardinality padding

This file isolates the algebraic part of Martin's exact-correction argument for
Erdős Problem 285.  All reciprocal sums here are rational.  The analytic
construction converts its error into a rational number, so this loses no
information and makes divisibility arguments available.

The final quantitative bound on the largest denominator requires Martin's
prime-power elimination lemmas.  The results below provide the exact
telescoping identity, the odd-prime inverse-pair construction, and the
displayed-fraction cancellation identities used by those lemmas.
-/

namespace Erdos285.ExactCorrection

open _root_.Finset
noncomputable section

/-- A finite version of the telescoping split.

For `m = 1` this is `unitFraction_split`.  In Martin's padding step it replaces
one denominator `n` by `m + 1` unit fractions while preserving the sum.
-/
theorem unitFraction_telescoping (n m : ℕ) (hn : 0 < n) :
    (1 : ℚ) / n = 1 / (n + m : ℕ) +
      ∑ j ∈ range m, (1 : ℚ) / ((n + j) * (n + j + 1) : ℕ) := by
  have hterm : ∀ j : ℕ,
      (1 : ℚ) / ((n + j) * (n + j + 1) : ℕ) =
        1 / (n + j : ℕ) - 1 / (n + j + 1 : ℕ) := by
    intro j
    have hj : (0 : ℚ) < n + j := by exact_mod_cast Nat.add_pos_left hn j
    have hj1 : (0 : ℚ) < n + j + 1 := by positivity
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  have htel := sum_range_sub' (fun j : ℕ ↦ (1 : ℚ) / (n + j : ℕ)) m
  simpa [Nat.add_assoc] using congrArg (fun x : ℚ ↦ 1 / (n + m : ℕ) + x) htel.symm

/-! ## The inverse-pair core of the odd-prime case -/

/-! ## Displayed-fraction cancellation -/

end

end Erdos285.ExactCorrection

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma14.lean` -/

/-!
# Martin's two-inverse lemma

This file gives the source-faithful form of Lemma 14 in Greg Martin's
*Denser Egyptian fractions*.  If the odd prime power `q = p ^ ν` is at
least five, then every residue modulo its underlying prime is a sum of the
inverses of two distinct integers in `[(q - 3) / 2, q)`.

The prime-three case is the separate explicit construction from the paper.
For primes at least five we reuse the finite pigeonhole proof in
`Erdos285.ExactCorrection`.
-/

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma15.lean` -/

/-!
# Martin's prime-power elimination lemma

This file formalizes the bounded two-term (or one-term at the prime `2`)
denominator correction used in the exact-correction stage of the proof of
Erdős Problem 285.
-/

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma16.lean` -/

/-!
# Martin's small-prime-power elimination lemma

This file formalizes the elementary LCM step used for the small prime powers
in Martin's exact correction.  If `q = p ^ e` is the largest exact
prime-power part of the reduced denominator of a rational `r`, we subtract a
single unit fraction whose denominator is `lcm(1,...,q) / a`, where
`1 ≤ a ≤ p - 1`.  The residue `a` is chosen so that reduction cancels one
additional factor of `p`; all other prime-power parts were already strictly
smaller than `q`.
-/

/-! ### Upstream module `ErdosProblems/Erdos285/LcmTelescope.lean` -/

/-!
# LCM increments and the small-prime-power telescope

For a prime power `q = p ^ e`, the least common multiple of `1, ..., q`
acquires exactly one new factor `p` at `q`.  At every other positive integer
the least common multiple is unchanged.  These two facts turn the cost of
Martin's small-prime-power eliminations into an exact telescoping sum.
-/

/-! ### Upstream module `ErdosProblems/Erdos285/RoughCounts.lean` -/

/-!
# Erdős Problem 285: rough-denominator counting

This file isolates the finite union bound in Martin's Lemma 9.  An integer whose
largest exact prime-power part exceeds `y` is a multiple of a prime power in
`(y,x]`.  Consequently its count, and its reciprocal mass in an interval bounded
away from zero, are controlled by the reciprocal mass of those prime powers.

The last section combines this finite estimate with the prime-power Mertens
estimate already proved in `UnitFractions.ForMathlib.BasicEstimates`.  It is
phrased for a general moving cutoff.  In particular it applies as soon as one
has the elementary logarithmic calculation for `y = x / log(x)^A`.
-/

namespace Erdos285.RoughCounts

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The cutoff `x / log(x)^A` -/

/-! ## A quantitative logarithmic-cutoff estimate -/

/-! ## Square tails for the exact-correction stage -/

end

end Erdos285.RoughCounts

/-! ### Upstream module `ErdosProblems/Erdos285/Proposition7.lean` -/

/-!
# Martin's Proposition 7: descent and cardinality bookkeeping

This file contains the part of Proposition 7 which is independent of the
congruence calculations in Lemmas 15 and 16.  An `EliminationStep` records the
output of either lemma.  Its new rational has a strictly smaller largest exact
prime-power part, and every denominator introduced at the step is tagged by
the part which was eliminated.  Strong induction then proves termination,
pairwise distinctness of all denominators, and the bound `2 * piStar y` on the
number of terms.

The final section proves the finite-set bookkeeping for Martin's telescoping
padding operation.  Replacing the largest denominator `n` by `m + 1` larger
denominators increases the cardinality by exactly `m`, preserves the reciprocal
sum, and gives an explicit square bound for every new denominator.
-/

namespace Erdos285.Proposition7

noncomputable section

/-! ## Strict growth of the prime-power counting function -/

/-! ## A generic Lemma 15/16 step -/

/-! ## Scheduling Lemma 15 through all large prime powers -/

/-! ## Mixed Lemma 15 / Lemma 16 recursion -/

/-! ## Telescoping padding -/

/-- The denominators in the telescoping replacement of `1/n`. -/
def paddingTerms (n m : ℕ) : Finset ℕ :=
  {n + m} ∪ (Finset.range m).image (fun j ↦ (n + j) * (n + j + 1))

lemma paddingProduct_strictMono (n : ℕ) (hn : 0 < n) :
    StrictMono (fun j : ℕ ↦ (n + j) * (n + j + 1)) := by
  intro a b hab
  nlinarith [Nat.add_pos_left hn a, Nat.add_pos_left hn b]

lemma paddingTerms_product_gt {n m j : ℕ} (hn : 0 < n) (_hj : j < m) :
    n < (n + j) * (n + j + 1) := by
  nlinarith [Nat.add_pos_left hn j]

lemma paddingTerms_product_le {n m j : ℕ} (hj : j < m) :
    (n + j) * (n + j + 1) ≤ (n + m) ^ 2 := by
  have h1 : n + j + 1 ≤ n + m := by omega
  have h2 : n + j ≤ n + m := by omega
  nlinarith

/-- The telescoping replacement has exactly `m + 1` distinct denominators.
The condition `m < n` prevents the linear denominator `n+m` from colliding
with a quadratic denominator. -/
lemma card_paddingTerms (n m : ℕ) (hn : 0 < n) (hm : m < n) :
    (paddingTerms n m).card = m + 1 := by
  have hinj : Set.InjOn (fun j : ℕ ↦ (n + j) * (n + j + 1)) (Finset.range m) :=
    (paddingProduct_strictMono n hn).injective.injOn
  have hcardImage : ((Finset.range m).image
      (fun j ↦ (n + j) * (n + j + 1))).card = m := by
    rw [Finset.card_image_iff.mpr hinj]
    simp
  have hnotmem : n + m ∉ (Finset.range m).image
      (fun j ↦ (n + j) * (n + j + 1)) := by
    intro hmem
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
    have hjm : j < m := Finset.mem_range.mp hj
    have hquad : 2 * n ≤ (n + j) * (n + j + 1) := by
      nlinarith [Nat.add_pos_left hn j]
    have hlin : n + m < 2 * n := by omega
    omega
  rw [paddingTerms, Finset.card_union_of_disjoint]
  · simp [hcardImage, Nat.add_comm]
  · simpa [Finset.disjoint_left] using hnotmem

lemma zero_not_mem_paddingTerms {n m : ℕ} (hn : 0 < n) :
    0 ∉ paddingTerms n m := by
  rw [paddingTerms, Finset.mem_union, not_or]
  refine ⟨?_, ?_⟩
  · intro h
    simp only [Finset.mem_singleton] at h
    omega
  simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro j hj
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.add_pos_left hn j) (by omega))

lemma mem_paddingTerms_le_square {n m a : ℕ} (ha : a ∈ paddingTerms n m) :
    a ≤ (n + m) ^ 2 := by
  rcases Finset.mem_union.mp ha with ha | ha
  · simp only [Finset.mem_singleton] at ha
    subst a
    nlinarith
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact paddingTerms_product_le (Finset.mem_range.mp hj)

lemma paddingTerms_above {n m a : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ha : a ∈ paddingTerms n m) : n < a := by
  rcases Finset.mem_union.mp ha with ha | ha
  · have heq : a = n + m := Finset.mem_singleton.mp ha
    omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact paddingTerms_product_gt hn (Finset.mem_range.mp hj)

/-- The reciprocal sum of all padding terms is exactly the original unit
fraction. -/
lemma rec_sum_paddingTerms (n m : ℕ) (hn : 0 < n) (hm : m < n) :
    UnitFractions.rec_sum (paddingTerms n m) = (1 : ℚ) / n := by
  have hdisj : Disjoint ({n + m} : Finset ℕ)
      ((Finset.range m).image (fun j ↦ (n + j) * (n + j + 1))) := by
    rw [Finset.disjoint_left]
    intro a ha haImage
    simp only [Finset.mem_singleton] at ha
    subst a
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp haImage
    have hjm : j < m := Finset.mem_range.mp hj
    have hquad : 2 * n ≤ (n + j) * (n + j + 1) := by
      nlinarith [Nat.add_pos_left hn j]
    have hlin : n + m < 2 * n := by omega
    omega
  rw [paddingTerms, UnitFractions.rec_sum_disjoint hdisj]
  simp only [UnitFractions.rec_sum, Finset.sum_singleton]
  have himage :
      ∑ a ∈ (Finset.range m).image (fun j ↦ (n + j) * (n + j + 1)),
          (1 : ℚ) / a =
        ∑ j ∈ Finset.range m, (1 : ℚ) / ((n + j) * (n + j + 1) : ℕ) := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    exact (paddingProduct_strictMono n hn).injective hab
  rw [himage]
  exact (ExactCorrection.unitFraction_telescoping n m hn).symm

/-- Replace the largest member of `A` by the telescoping padding set. -/
def padAt (A : Finset ℕ) (n m : ℕ) : Finset ℕ :=
  A.erase n ∪ paddingTerms n m

/--
Source-faithful exact-cardinality padding interface.

If `n` is the largest denominator of a nonempty positive finite set and the
required deficit `m` is smaller than `n`, then `padAt A n m` has exactly
`A.card + m` members, has the same reciprocal sum, remains positive, and all
its denominators are at most `(n+m)^2`.
-/
theorem padAt_spec {A : Finset ℕ} {n m : ℕ}
    (hnA : n ∈ A) (hnmax : ∀ a ∈ A, a ≤ n)
    (hzero : 0 ∉ A) (hm : m < n) :
    (padAt A n m).card = A.card + m ∧
      UnitFractions.rec_sum (padAt A n m) = UnitFractions.rec_sum A ∧
      0 ∉ padAt A n m ∧
      ∀ a ∈ padAt A n m, a ≤ (n + m) ^ 2 := by
  have hn : 0 < n := by
    have : n ≠ 0 := by
      intro hn0
      exact hzero (hn0 ▸ hnA)
    omega
  have hdisj : Disjoint (A.erase n) (paddingTerms n m) := by
    rw [Finset.disjoint_left]
    intro a haA haP
    have han : a ≤ n := hnmax a (Finset.mem_of_mem_erase haA)
    rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hmpos
    · subst m
      simp [paddingTerms] at haP
      subst a
      simp at haA
    · exact (not_lt_of_ge han) (paddingTerms_above hn hmpos haP)
  have hcardErase : (A.erase n).card = A.card - 1 := by
    rw [Finset.card_erase_of_mem hnA]
  have hsumErase : UnitFractions.rec_sum (A.erase n) + (1 : ℚ) / n =
      UnitFractions.rec_sum A := by
    simpa [UnitFractions.rec_sum] using
      (Finset.sum_erase_add (s := A) (f := fun a : ℕ ↦ (1 : ℚ) / a) hnA)
  have hcardPos : 0 < A.card := Finset.card_pos.mpr ⟨n, hnA⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [padAt, Finset.card_union_of_disjoint hdisj, hcardErase,
      card_paddingTerms n m hn hm]
    omega
  · rw [padAt, UnitFractions.rec_sum_disjoint hdisj,
      rec_sum_paddingTerms n m hn hm]
    exact hsumErase
  · rw [padAt, Finset.mem_union, not_or]
    exact ⟨fun h ↦ hzero (Finset.mem_of_mem_erase h), zero_not_mem_paddingTerms hn⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with haA | haP
    · have han : a ≤ n := hnmax a (Finset.mem_of_mem_erase haA)
      calc
        a ≤ n := han
        _ ≤ (n + m) ^ 2 := by nlinarith
    · exact mem_paddingTerms_le_square haP

/-! ## Final padding bound -/

end

end Erdos285.Proposition7

/-! ### Upstream module `ErdosProblems/Erdos284/Padding.lean` -/

/-!
# Erdős Problem 284: exact-cardinality padding

The identity used by Croot's variable-cardinality-to-all-cardinalities bridge
is already formalized in the Proposition 7 infrastructure for Erdős 285.
This file packages that operation with the lower-denominator invariant needed
for Erdős 284.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

end

/-! ### Upstream module `ErdosProblems/Erdos284/Assembly.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 284: from Croot intervals to every cardinality

This file contains the asymptotic reindexing and padding argument.  Given
Croot witnesses in `(N, X(N)]`, with `X(N) / N → e`, choose
`N = ⌊c(k+1)⌋`.  If

`1/2 < c < 1 / (e - 1)`,

then eventually the witness has at most `k+1` terms and its one-shot padding
has enough room to reach exactly `k+1` terms while retaining the lower bound
on every denominator.
-/

open _root_.Filter
noncomputable section

attribute [local instance] Classical.propDecidable

/-- The natural cutoff used to turn Croot's parameter `N` into an exact
number `k+1` of summands. -/
def lowerCutoff (c : ℝ) (k : ℕ) : ℕ :=
  ⌊c * (k + 1 : ℕ)⌋₊

theorem lowerCutoff_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (lowerCutoff c) atTop atTop := by
  exact (tendsto_nat_floor_mul_atTop c hc).comp (tendsto_add_atTop_nat 1)

theorem lowerCutoff_ratio_tendsto {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k : ℕ ↦ (lowerCutoff c k : ℝ) / (k + 1 : ℕ))
      atTop (nhds c) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  convert h using 1
  funext k
  norm_num [lowerCutoff]

end

end

/-! ### Upstream module `ErdosProblems/Erdos284/UpperBound.lean` -/

/-!
# Erdős Problem 284: the elementary upper bound

A `k + 1`-term representation with first denominator `u` is termwise bounded
above by the reciprocal sum of `u, u+1, ..., u+k`.  Telescoping logarithms
then give the sharp limiting constant `1 / (exp 1 - 1)`.
-/

namespace UpperBound

noncomputable section

private lemma strictMono_gap_forward {k : ℕ} {n : Fin (k + 1) → ℕ}
    (hn : StrictMono n) (i : ℕ) (hi : i ≤ k) :
    n 0 + i ≤ n ⟨i, Nat.lt_succ_of_le hi⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hi' : i ≤ k := by omega
      have hprev : n 0 + i ≤ n ⟨i, Nat.lt_succ_of_le hi'⟩ := ih hi'
      have hlt :
          n ⟨i, Nat.lt_succ_of_le hi'⟩ <
            n ⟨i + 1, Nat.succ_lt_succ_iff.mpr hi⟩ := by
        apply hn
        simp
      omega

private lemma one_div_nat_succ_le_log_succ_sub_log {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (m + 1 : ℕ) ≤
      Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
  have hmpos : 0 < (m : ℝ) := by positivity
  have hsuccpos : 0 < (((m + 1 : ℕ) : ℝ)) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hsuccpos hmpos)
  rw [Real.log_div hsuccpos.ne' hmpos.ne'] at h
  have hleft :
      1 - (((((m + 1 : ℕ) : ℝ)) / (m : ℝ))⁻¹) =
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    field_simp [hmpos.ne', hsuccpos.ne']
    norm_num
  calc
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) =
        1 - (((((m + 1 : ℕ) : ℝ)) / (m : ℝ))⁻¹) := hleft.symm
    _ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := h

/-- The quantitative logarithmic estimate behind the elementary half of
Erdős 284. -/
theorem first_denominator_log_bound {k : ℕ} {n : Fin (k + 1) → ℕ}
    (hn : StrictMono n) (hn0 : 0 ∉ Set.range n)
    (hsum : 1 = ∑ i, (1 : ℝ) / n i) :
    1 ≤ (1 : ℝ) / n 0 +
      Real.log (n 0 + k : ℕ) - Real.log (n 0 : ℕ) := by
  let u := n 0
  have hu : 0 < u := by
    exact Nat.pos_of_ne_zero fun hzero ↦ hn0 ⟨0, hzero⟩
  have hterm (j : Fin k) :
      (1 : ℝ) / n j.succ ≤
        Real.log (u + j.val + 1 : ℕ) - Real.log (u + j.val : ℕ) := by
    have hgap := strictMono_gap_forward hn (j.val + 1) (by omega)
    have hdenom : u + j.val + 1 ≤ n j.succ := by
      have hidx :
          (⟨j.val + 1, by omega⟩ : Fin (k + 1)) = j.succ := by
        ext
        rfl
      rw [hidx] at hgap
      simpa [u, Nat.add_assoc] using hgap
    have hpos : (0 : ℝ) < ((u + j.val + 1 : ℕ) : ℝ) := by positivity
    have hdenomR : ((u + j.val + 1 : ℕ) : ℝ) ≤ (n j.succ : ℝ) := by
      exact_mod_cast hdenom
    calc
      (1 : ℝ) / n j.succ ≤ (1 : ℝ) / (u + j.val + 1 : ℕ) := by
        simpa only using (one_div_le_one_div_of_le hpos hdenomR)
      _ ≤ Real.log (u + j.val + 1 : ℕ) - Real.log (u + j.val : ℕ) := by
        simpa [Nat.add_assoc] using
          (one_div_nat_succ_le_log_succ_sub_log (m := u + j.val) (by omega))
  have hsum_range :
      1 = (1 : ℝ) / n 0 +
        ∑ j : Fin k, (1 : ℝ) / n j.succ := by
    simpa only [Fin.sum_univ_succ] using hsum
  have hsum_le :
      (∑ j : Fin k, (1 : ℝ) / n j.succ) ≤
        ∑ j : Fin k,
          (Real.log (u + j.val + 1 : ℕ) - Real.log (u + j.val : ℕ)) := by
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  have htel :
      (∑ j : Fin k,
          (Real.log (u + j.val + 1 : ℕ) - Real.log (u + j.val : ℕ))) =
        Real.log (u + k : ℕ) - Real.log (u : ℕ) := by
    change (∑ j : Fin k,
      ((fun t : ℕ ↦ Real.log (u + t : ℕ)) (j.val + 1) -
        (fun t : ℕ ↦ Real.log (u + t : ℕ)) j.val)) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦
        (fun t : ℕ ↦ Real.log (u + t : ℕ)) (j + 1) -
          (fun t : ℕ ↦ Real.log (u + t : ℕ)) j) k]
    rw [Finset.sum_range_sub (fun t : ℕ ↦ Real.log (u + t : ℕ)) k]
    simp
  change 1 ≤ (1 : ℝ) / u + Real.log (u + k : ℕ) - Real.log (u : ℕ)
  calc
    1 = (1 : ℝ) / n 0 + ∑ j : Fin k, (1 : ℝ) / n j.succ := hsum_range
    _ ≤ (1 : ℝ) / n 0 +
        ∑ j : Fin k,
          (Real.log (u + j.val + 1 : ℕ) - Real.log (u + j.val : ℕ)) :=
      add_le_add (le_refl _) hsum_le
    _ = (1 : ℝ) / u + Real.log (u + k : ℕ) - Real.log (u : ℕ) := by
      rw [htel]
      dsimp [u]
      ring

/-- Exponentiated form of `first_denominator_log_bound`. -/
theorem first_denominator_exp_bound {k : ℕ} {n : Fin (k + 1) → ℕ}
    (hn : StrictMono n) (hn0 : 0 ∉ Set.range n)
    (hsum : 1 = ∑ i, (1 : ℝ) / n i) :
    Real.exp (1 - (1 : ℝ) / n 0) * (n 0 : ℝ) ≤ n 0 + k := by
  have hu : (0 : ℝ) < n 0 := by
    exact_mod_cast Nat.pos_of_ne_zero fun hzero ↦ hn0 ⟨0, hzero⟩
  have hlog := first_denominator_log_bound hn hn0 hsum
  have hlog' :
      1 - (1 : ℝ) / n 0 ≤
        Real.log (((n 0 + k : ℕ) : ℝ) / n 0) := by
    have hnumNat : 0 < n 0 + k := Nat.add_pos_left (by exact_mod_cast hu) k
    have hnum : (0 : ℝ) < ((n 0 + k : ℕ) : ℝ) := by exact_mod_cast hnumNat
    rw [Real.log_div hnum.ne' hu.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog'
  have hnumNat : 0 < n 0 + k := Nat.add_pos_left (by exact_mod_cast hu) k
  have hnum : (0 : ℝ) < ((n 0 + k : ℕ) : ℝ) := by exact_mod_cast hnumNat
  rw [Real.exp_log (div_pos hnum hu)] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp hu.le
  calc
    Real.exp (1 - (1 : ℝ) / n 0) * (n 0 : ℝ) ≤
        ((((n 0 + k : ℕ) : ℝ)) / n 0) * (n 0 : ℝ) := hmul
    _ = (n 0 + k : ℕ) := by field_simp [hu.ne']
    _ = (n 0 : ℝ) + k := by push_cast; ring

end

end UpperBound

/-! ### Upstream module `ErdosProblems/Erdos284/Asymptotic.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 284: the asymptotic squeeze

The lower estimate uses the exact-cardinality representations assembled from
Croot's theorem.  The upper estimate is the elementary harmonic-sum bound:
after fixing a large lower threshold for the maximal first denominator, its
exponentiated form gives a uniform coefficient converging to `e - 1`.
-/

open _root_.Filter
noncomputable section

attribute [local instance] Classical.propDecidable

/-- The constant predicted in Erdős Problem 284. -/
def erdosConstant : ℝ := 1 / (Real.exp 1 - 1)

/-- The extremal function from Erdős Problem 284.  On the finitely many
indices for which no representation exists, `Nat.sSup` takes its harmless
default value; the Croot construction proves nonemptiness eventually. -/
def erdosF (k : ℕ) : ℕ := sSup (FirstDenominators k)

theorem erdosConstant_pos : 0 < erdosConstant := by
  exact div_pos zero_lt_one
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))

theorem half_lt_erdosConstant : (1 : ℝ) / 2 < erdosConstant := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hd : 0 < Real.exp 1 - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [erdosConstant, lt_div_iff₀ hd]
  nlinarith

/-- Every possible first denominator is at most the number of terms.  This
also supplies boundedness of the set whose maximum defines `f(k)`. -/
theorem first_denominator_le_card {k : ℕ} {n : Fin (k + 1) → ℕ}
    (hn : StrictMono n) (hn0 : 0 ∉ Set.range n)
    (hsum : 1 = ∑ i, (1 : ℝ) / n i) :
    n 0 ≤ k + 1 := by
  have hu : (0 : ℝ) < n 0 := by
    exact_mod_cast Nat.pos_of_ne_zero fun hz ↦ hn0 ⟨0, hz⟩
  have hmono (i : Fin (k + 1)) : (n 0 : ℝ) ≤ n i := by
    exact_mod_cast hn.monotone (Fin.zero_le i)
  have hterm (i : Fin (k + 1)) :
      (1 : ℝ) / n i ≤ 1 / n 0 :=
    one_div_le_one_div_of_le hu (hmono i)
  have hsumle :
      (∑ i : Fin (k + 1), (1 : ℝ) / n i) ≤
        ∑ _i : Fin (k + 1), (1 : ℝ) / n 0 :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  rw [← hsum] at hsumle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsumle
  have hsumle' : (1 : ℝ) ≤ (k + 1 : ℕ) / (n 0 : ℝ) := by
    simpa [div_eq_mul_inv] using hsumle
  have hmul := (le_div_iff₀ hu).mp hsumle'
  norm_num at hmul
  exact_mod_cast hmul

theorem firstDenominators_bddAbove (k : ℕ) :
    BddAbove (FirstDenominators k) := by
  refine ⟨k + 1, ?_⟩
  intro m hm
  rw [mem_firstDenominators] at hm
  rcases hm with ⟨n, hn, rfl⟩
  exact first_denominator_le_card hn.1 hn.2.1 hn.2.2

/-- Whenever a representation exists, `erdosF` is exactly the greatest
attainable first denominator. -/
theorem erdosF_isMaximal {k : ℕ} (hk : (FirstDenominators k).Nonempty) :
    IsMaximalFirstDenominator k (erdosF k) := by
  refine ⟨?_, ?_⟩
  · exact Nat.sSup_mem hk (firstDenominators_bddAbove k)
  · intro m hm
    exact le_csSup (firstDenominators_bddAbove k) hm

/-- A finite-set representation produces a possible first denominator; if
all its terms exceed `N`, maximality forces the maximal first denominator to
exceed `N` as well. -/
theorem maximalFirstDenominator_gt_of_finset
    {k N f : ℕ} {E : Finset ℕ}
    (hE : FinsetRepresentation (k + 1) E)
    (hbelow : ∀ a ∈ E, N < a)
    (hf : IsMaximalFirstDenominator k f) :
    N < f := by
  let n : Fin (k + 1) → ℕ := enumerate E hE.card_eq
  have hn : Representation k n := by
    simpa only [Nat.succ_eq_add_one] using representation_enumerate hE
  have hnmem : n 0 ∈ FirstDenominators k := by
    rw [mem_firstDenominators]
    exact ⟨n, hn, rfl⟩
  have hnE : n 0 ∈ E := by
    unfold n enumerate
    change Erdos285.enumerate E hE.card_eq 0 ∈ (E : Set ℕ)
    rw [← Erdos285.range_enumerate E hE.card_eq]
    exact Set.mem_range_self 0
  exact (hbelow _ hnE).trans_le (hf.2 hnmem)

/-- The coefficient obtained by freezing the reciprocal error at `M+1`. -/
def frozenUpperConstant (M : ℕ) : ℝ :=
  1 / (Real.exp (1 - (1 : ℝ) / (M + 1 : ℕ)) - 1)

theorem frozenUpperConstant_tendsto :
    Tendsto frozenUpperConstant atTop (nhds erdosConstant) := by
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M + 1 : ℕ))
      atTop (nhds 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have harg : Tendsto
      (fun M : ℕ ↦ 1 - (1 : ℝ) / (M + 1 : ℕ))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hexp : Tendsto
      (fun M : ℕ ↦ Real.exp (1 - (1 : ℝ) / (M + 1 : ℕ)))
      atTop (nhds (Real.exp 1)) :=
    Real.continuous_exp.continuousAt.tendsto.comp harg
  have hdenom : Tendsto
      (fun M : ℕ ↦ Real.exp (1 - (1 : ℝ) / (M + 1 : ℕ)) - 1)
      atTop (nhds (Real.exp 1 - 1)) := hexp.sub tendsto_const_nhds
  have hne : Real.exp 1 - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)).ne'
  change Tendsto
    (fun M : ℕ ↦
      1 / (Real.exp (1 - (1 : ℝ) / (M + 1 : ℕ)) - 1))
    atTop (nhds erdosConstant)
  simpa only [erdosConstant, one_div, Nat.cast_add, Nat.cast_one] using
    hdenom.inv₀ hne

/-- The upper half of the squeeze. -/
theorem eventually_upper_ratio
    {f : ℕ → ℕ}
    (hf : ∀ᶠ k : ℕ in atTop, IsMaximalFirstDenominator k (f k))
    {b : ℝ} (hb : erdosConstant < b) :
    ∀ᶠ k : ℕ in atTop, (f k : ℝ) / (k + 1 : ℕ) < b := by
  have hbpos : 0 < b := erdosConstant_pos.trans hb
  have hfreeze : ∀ᶠ M : ℕ in atTop, frozenUpperConstant M < b :=
    (tendsto_order.1 frozenUpperConstant_tendsto).2 b hb
  obtain ⟨M, hMfreeze, hMone⟩ :
      ∃ M : ℕ, frozenUpperConstant M < b ∧ 1 ≤ M := by
    exact (hfreeze.and (eventually_ge_atTop 1)).exists
  have hsmalllim : Tendsto
      (fun k : ℕ ↦ ((M + 1 : ℕ) : ℝ) / (k + 1 : ℕ))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℕ))
        atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hsmall : ∀ᶠ k : ℕ in atTop,
      ((M + 1 : ℕ) : ℝ) / (k + 1 : ℕ) < b :=
    (tendsto_order.1 hsmalllim).2 b hbpos
  filter_upwards [hf, hsmall] with k hfk hsmallk
  by_cases hfm : f k < M + 1
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast hfm.le)
      (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))).trans_lt hsmallk
  · have hMf : M + 1 ≤ f k := Nat.le_of_not_gt hfm
    rcases (mem_firstDenominators.mp hfk.1) with ⟨n, hn, hnzero⟩
    have hexpbound := UpperBound.first_denominator_exp_bound
      hn.1 hn.2.1 hn.2.2
    rw [hnzero] at hexpbound
    let d : ℝ := Real.exp (1 - (1 : ℝ) / (M + 1 : ℕ)) - 1
    have hargpos : 0 < 1 - (1 : ℝ) / (M + 1 : ℕ) := by
      have hMreal : (2 : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ M + 1)
      have hdiv : (1 : ℝ) / (M + 1 : ℕ) ≤ 1 / 2 := by
        exact one_div_le_one_div_of_le (by norm_num) hMreal
      linarith
    have hdpos : 0 < d := by
      dsimp [d]
      exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hargpos)
    have hinvle : (1 : ℝ) / f k ≤ 1 / (M + 1 : ℕ) := by
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hMf)
    have hexple : Real.exp (1 - (1 : ℝ) / (M + 1 : ℕ)) ≤
        Real.exp (1 - (1 : ℝ) / f k) := by
      exact Real.exp_monotone (sub_le_sub_left hinvle 1)
    have hlinear : d * (f k : ℝ) ≤ k := by
      dsimp [d]
      have hfnonneg : (0 : ℝ) ≤ f k := by positivity
      have hcoef := mul_le_mul_of_nonneg_right
        (sub_le_sub_right hexple 1) hfnonneg
      nlinarith
    have hklt : (k : ℝ) < (k + 1 : ℕ) := by
      norm_num [Nat.cast_add, Nat.cast_one]
    have hratiofreeze : (f k : ℝ) / (k + 1 : ℕ) < 1 / d := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ)) hdpos]
      norm_num
      nlinarith
    exact hratiofreeze.trans (by simpa [frozenUpperConstant, d] using hMfreeze)

end

end

/-! ### Upstream module `ErdosProblems/Erdos284/FactorialEgyptian.lean` -/

/-!
# Short Egyptian expansions from factorials

The elementary mixed-radix construction in this file is the quantitative
replacement for an unrestricted greedy Egyptian-fraction expansion.  Every
integer below `L!` is a sum of at most `L - 1` distinct positive divisors of
`L!`.  Consequently every proper fraction `a / q`, with `q \mid L!`, is a
sum of at most `2 * (L - 1)` distinct unit fractions.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Every `x < L!` is a sum of at most `L - 1` distinct positive divisors of
`L!`.  This is the descending mixed-radix expansion with radices
`L, L-1, ..., 2`.
-/
theorem exists_divisor_sum_factorial :
    ∀ L x : ℕ, x < L.factorial →
      ∃ D : Finset ℕ,
        (∀ d ∈ D, 0 < d ∧ d ∣ L.factorial) ∧
        D.sum id = x ∧ D.card ≤ L - 1 := by
  intro L
  induction L with
  | zero =>
      intro x hx
      have hx0 : x = 0 := by simpa using hx
      subst x
      exact ⟨∅, by simp⟩
  | succ L ih =>
      intro x hx
      let q := x / (L + 1)
      let a := x % (L + 1)
      have hfac : (L + 1).factorial = (L + 1) * L.factorial := by
        rw [Nat.factorial_succ]
      have hq : q < L.factorial := by
        dsimp [q]
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < L + 1)]
        simpa [hfac, Nat.mul_comm] using hx
      obtain ⟨D, hDpos, hDsum, hDcard⟩ := ih q hq
      let E := D.image (fun d ↦ (L + 1) * d)
      have hinj : Set.InjOn (fun d : ℕ ↦ (L + 1) * d) D := by
        intro d hd e he hde
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < L + 1) hde
      have hEsum : E.sum id = (L + 1) * q := by
        rw [show E = D.image (fun d ↦ (L + 1) * d) by rfl,
          Finset.sum_image hinj]
        have h := congrArg (fun z : ℕ ↦ (L + 1) * z) hDsum
        simpa [Finset.mul_sum] using h
      have hEcard : E.card = D.card := by
        exact Finset.card_image_iff.mpr hinj
      have hEpos : ∀ d ∈ E, 0 < d ∧ d ∣ (L + 1).factorial := by
        intro d hd
        rw [show E = D.image (fun d ↦ (L + 1) * d) by rfl,
          Finset.mem_image] at hd
        rcases hd with ⟨e, he, rfl⟩
        refine ⟨Nat.mul_pos (by omega) (hDpos e he).1, ?_⟩
        rw [hfac]
        exact Nat.mul_dvd_mul_left (L + 1) (hDpos e he).2
      have ha_lt : a < L + 1 := by
        exact Nat.mod_lt _ (by omega)
      have hdecomp : x = (L + 1) * q + a := by
        dsimp [q, a]
        exact (Nat.div_add_mod x (L + 1)).symm
      by_cases ha0 : a = 0
      · subst a
        refine ⟨E, hEpos, ?_, ?_⟩
        · exact hEsum.trans (by omega)
        · rw [hEcard]
          omega
      · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
        have hadvd : a ∣ (L + 1).factorial := by
          rw [hfac]
          exact dvd_mul_of_dvd_right
            (Nat.dvd_factorial hapos (by omega : a ≤ L)) (L + 1)
        have haE : a ∉ E := by
          intro ha
          obtain ⟨ha_pos, _⟩ := hEpos a ha
          rw [show E = D.image (fun d ↦ (L + 1) * d) by rfl,
            Finset.mem_image] at ha
          rcases ha with ⟨d, hd, had⟩
          have hlarge : L + 1 ≤ (L + 1) * d := by
            exact Nat.le_mul_of_pos_right (L + 1) (hDpos d hd).1
          omega
        refine ⟨insert a E, ?_, ?_, ?_⟩
        · intro d hd
          rw [Finset.mem_insert] at hd
          rcases hd with rfl | hd
          · exact ⟨hapos, hadvd⟩
          · exact hEpos d hd
        · rw [Finset.sum_insert haE, hEsum]
          simp [hdecomp, add_comm]
        · rw [Finset.card_insert_of_notMem haE, hEcard]
          omega

/-- A proper fraction whose denominator is at most `L!` has a distinct
Egyptian expansion with at most `2 * (L - 1)` terms. -/
theorem exists_short_egyptian_of_le_factorial
    {L a q : ℕ} (ha : 0 < a) (haq : a < q) (hq : q ≤ L.factorial) :
    ∃ E : Finset ℕ,
      0 ∉ E ∧ UnitFractions.rec_sum E = (a : ℚ) / q ∧
        E.card ≤ 2 * (L - 1) := by
  let Q := L.factorial
  let b := a * Q / q
  let r := a * Q % q
  have hqpos : 0 < q := ha.trans haq
  have hQpos : 0 < Q := by
    exact Nat.factorial_pos L
  have hbQ : b < Q := by
    dsimp [b]
    rw [Nat.div_lt_iff_lt_mul hqpos]
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right haq hQpos
  have hrq : r < q := by
    exact Nat.mod_lt _ hqpos
  have hrQ : r < Q := hrq.trans_le hq
  obtain ⟨D, hDpos, hDsum, hDcard⟩ :=
    exists_divisor_sum_factorial L b hbQ
  obtain ⟨R, hRpos, hRsum, hRcard⟩ :=
    exists_divisor_sum_factorial L r hrQ
  let F := D.image (fun d ↦ Q / d)
  let G := R.image (fun d ↦ q * Q / d)
  have hdivInj : Set.InjOn (fun d : ℕ ↦ Q / d) D := by
    intro d hd e he hde
    have hdQ := (hDpos d hd).2
    have heQ := (hDpos e he).2
    have hcpos : 0 < Q / d := Nat.div_pos (Nat.le_of_dvd hQpos hdQ) (hDpos d hd).1
    have hmul : (Q / d) * d = (Q / e) * e := by
      rw [Nat.div_mul_cancel hdQ, Nat.div_mul_cancel heQ]
    change Q / d = Q / e at hde
    apply Nat.eq_of_mul_eq_mul_left hcpos
    exact hmul.trans (by rw [hde])
  have hqdivInj : Set.InjOn (fun d : ℕ ↦ q * Q / d) R := by
    intro d hd e he hde
    have hdQ := (hRpos d hd).2
    have heQ := (hRpos e he).2
    have hdqQ : d ∣ q * Q := hdQ.trans (Nat.dvd_mul_left Q q)
    have heqQ : e ∣ q * Q := heQ.trans (Nat.dvd_mul_left Q q)
    have hqQpos : 0 < q * Q := Nat.mul_pos hqpos hQpos
    have hcpos : 0 < q * Q / d :=
      Nat.div_pos (Nat.le_of_dvd hqQpos hdqQ) (hRpos d hd).1
    have hmul : (q * Q / d) * d = (q * Q / e) * e := by
      rw [Nat.div_mul_cancel hdqQ, Nat.div_mul_cancel heqQ]
    change q * Q / d = q * Q / e at hde
    apply Nat.eq_of_mul_eq_mul_left hcpos
    exact hmul.trans (by rw [hde])
  have hFcard : F.card = D.card := by
    exact Finset.card_image_iff.mpr hdivInj
  have hGcard : G.card = R.card := by
    exact Finset.card_image_iff.mpr hqdivInj
  have hFpos : ∀ n ∈ F, 0 < n := by
    intro n hn
    rw [show F = D.image (fun d ↦ Q / d) by rfl,
      Finset.mem_image] at hn
    rcases hn with ⟨d, hd, rfl⟩
    exact Nat.div_pos (Nat.le_of_dvd hQpos (hDpos d hd).2) (hDpos d hd).1
  have hGpos : ∀ n ∈ G, 0 < n := by
    intro n hn
    rw [show G = R.image (fun d ↦ q * Q / d) by rfl,
      Finset.mem_image] at hn
    rcases hn with ⟨d, hd, rfl⟩
    have hdvd : d ∣ q * Q := (hRpos d hd).2.trans (Nat.dvd_mul_left Q q)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hqpos hQpos) hdvd) (hRpos d hd).1
  have hFle : ∀ n ∈ F, n ≤ Q := by
    intro n hn
    rw [show F = D.image (fun d ↦ Q / d) by rfl,
      Finset.mem_image] at hn
    rcases hn with ⟨d, hd, rfl⟩
    exact Nat.div_le_self _ _
  have hGgt : ∀ n ∈ G, Q < n := by
    intro n hn
    rw [show G = R.image (fun d ↦ q * Q / d) by rfl,
      Finset.mem_image] at hn
    rcases hn with ⟨d, hd, rfl⟩
    have hdle : d ≤ r := by
      rw [← hRsum]
      exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le i) hd
    have hdq : d < q := hdle.trans_lt hrq
    obtain ⟨c, hc⟩ := (hRpos d hd).2
    have hQc : Q = d * c := by simpa [Q] using hc
    have hcpos : 0 < c := by
      by_contra hc0
      have : c = 0 := Nat.eq_zero_of_not_pos hc0
      have hQzero : Q = 0 := by simpa [this] using hQc
      exact (Nat.ne_of_gt hQpos) hQzero
    have hdiv : q * Q / d = q * c := by
      rw [hQc]
      have hrearr : q * (d * c) = d * (q * c) := by ac_rfl
      rw [hrearr]
      exact Nat.mul_div_cancel_left (q * c) (hRpos d hd).1
    rw [hdiv, hQc]
    exact Nat.mul_lt_mul_of_pos_right hdq hcpos
  have hFG : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro n hnF hnG
    exact (not_lt_of_ge (hFle n hnF)) (hGgt n hnG)
  have hFsum : UnitFractions.rec_sum F = (b : ℚ) / Q := by
    rw [UnitFractions.rec_sum]
    rw [show F = D.image (fun d ↦ Q / d) by rfl,
      Finset.sum_image hdivInj]
    calc
      (∑ d ∈ D, (1 : ℚ) / (Q / d : ℕ)) =
          ∑ d ∈ D, (d : ℚ) / Q := by
            apply Finset.sum_congr rfl
            intro d hd
            have hdQ := (hDpos d hd).2
            have hdpos := (hDpos d hd).1
            have hquotpos : 0 < Q / d :=
              Nat.div_pos (Nat.le_of_dvd hQpos hdQ) hdpos
            norm_num [div_eq_iff]
            field_simp
            exact_mod_cast (Nat.div_mul_cancel hdQ).symm
      _ = (D.sum id : ℕ) / Q := by
            rw [← Finset.sum_div]
            congr 2
            simp
      _ = (b : ℚ) / Q := by rw [hDsum]
  have hGsum : UnitFractions.rec_sum G = (r : ℚ) / (q * Q) := by
    rw [UnitFractions.rec_sum]
    rw [show G = R.image (fun d ↦ q * Q / d) by rfl,
      Finset.sum_image hqdivInj]
    calc
      (∑ d ∈ R, (1 : ℚ) / (q * Q / d : ℕ)) =
          ∑ d ∈ R, (d : ℚ) / (q * Q) := by
            apply Finset.sum_congr rfl
            intro d hd
            have hdvd : d ∣ q * Q :=
              (hRpos d hd).2.trans (Nat.dvd_mul_left Q q)
            have hdpos := (hRpos d hd).1
            have hquotpos : 0 < q * Q / d := Nat.div_pos
              (Nat.le_of_dvd (Nat.mul_pos hqpos hQpos) hdvd) hdpos
            norm_num [div_eq_iff]
            field_simp
            exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      _ = (R.sum id : ℕ) / (q * Q) := by
            rw [← Finset.sum_div]
            congr 2
            simp
      _ = (r : ℚ) / (q * Q) := by rw [hRsum]
  refine ⟨F ∪ G, ?_, ?_, ?_⟩
  · intro hzero
    rw [Finset.mem_union] at hzero
    rcases hzero with hzero | hzero
    · exact (Nat.ne_of_gt (hFpos 0 hzero)) rfl
    · exact (Nat.ne_of_gt (hGpos 0 hzero)) rfl
  · rw [UnitFractions.rec_sum_disjoint hFG, hFsum, hGsum]
    have hdecomp : a * Q = q * b + r := by
      dsimp [b, r]
      exact (Nat.div_add_mod (a * Q) q).symm
    have hqQ : (q : ℚ) * Q ≠ 0 := mul_ne_zero (by exact_mod_cast hqpos.ne')
      (by exact_mod_cast hQpos.ne')
    have hdecompQ : (a : ℚ) * Q = q * b + r := by
      exact_mod_cast hdecomp
    field_simp
    calc
      (b : ℚ) * q + r = q * b + r := by ring
      _ = a * Q := hdecompQ.symm
      _ = Q * a := by ring
  · rw [Finset.card_union_of_disjoint hFG, hFcard, hGcard]
    omega

end

/-! ### Upstream module `ErdosProblems/Erdos285/Proposition7Mass.lean` -/

/-!
# The terminal mass estimate in Martin's Proposition 7

The correction has two parts.  The large-prime-power stages have total mass
`o(1 / log y)` by the square-tail estimate in `RoughCounts`.  At a small
prime-power stage `q = p^e`, the initial least common multiple acquires exactly
the factor `p`.  Thus the costs `(p-1)/lcm(1,...,q)` telescope and their total
is strictly less than one.

This file also packages the numerical facts for Martin's choice
`lo = floor(log y)`.  The exported theorem has no hypothesis supplying a mass
bound: that bound is obtained here from the two proved estimates above.
-/

namespace Erdos285.Proposition7Mass

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

open PrimePowers RoughCounts

/-! ## The exact small-prime-power telescope -/

/-! ## Numerical facts at `lo = floor(log y)` -/

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [Real.log_four_eq]
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).2
      Real.exp_one_gt_two
  linarith

/-- The explicit Chebyshev estimate gives `psi(n) ≤ 2n` eventually. -/
theorem eventually_psi_nat_le_two_mul :
    ∀ᶠ n : ℕ in atTop, Chebyshev.psi (n : ℝ) ≤ 2 * n := by
  let ε : ℝ := (2 - Real.log 4) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith [log_four_lt_two]
  have hsmall :=
    (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound hε
  filter_upwards
    [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually hsmall]
      with n hn hlog
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ^ 2 = n := by
    rw [sq_sqrt]
    positivity
  have hlognonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hsqrtnonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt n := by
    exact (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hnormLog : ‖Real.log (n : ℝ)‖ = Real.log n :=
    Real.norm_of_nonneg hlognonneg
  have hnormSqrt : ‖(n : ℝ) ^ ((1 : ℝ) / 2)‖ = Real.sqrt n := by
    rw [hrpow, Real.norm_of_nonneg hsqrtnonneg]
  rw [hnormLog, hnormSqrt] at hlog
  have herror :
      2 * Real.sqrt (n : ℝ) * Real.log n ≤
        (2 - Real.log 4) * n := by
    calc
      2 * Real.sqrt (n : ℝ) * Real.log n ≤
          2 * Real.sqrt (n : ℝ) *
            (((2 - Real.log 4) / 2) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left (by simpa [ε] using hlog)
          (mul_nonneg (by norm_num) hsqrtnonneg)
      _ = (2 - Real.log 4) * (Real.sqrt n) ^ 2 := by ring
      _ = (2 - Real.log 4) * n := by rw [hsqrt]
  calc
    Chebyshev.psi (n : ℝ) ≤
        Real.log 4 * n + 2 * Real.sqrt n * Real.log n :=
      Chebyshev.psi_le hnR
    _ ≤ 2 * n := by linarith

/-- Consequently `lcm(1,...,n) ≤ exp(2n)` eventually. -/
theorem eventually_initialLcm_le_exp_two_mul :
    ∀ᶠ n : ℕ in atTop,
      (initialLcm n : ℝ) ≤ Real.exp (2 * n) := by
  filter_upwards [eventually_psi_nat_le_two_mul] with n hn
  have hpos : (0 : ℝ) < initialLcm n := by
    exact_mod_cast (Nat.lcmUpto_pos n)
  have hlog : Real.log (initialLcm n : ℝ) ≤ 2 * n := by
    change Real.log (Nat.lcmUpto n : ℝ) ≤ 2 * (n : ℝ)
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    exact hn
  have := Real.exp_monotone hlog
  simpa [Real.exp_log hpos] using this

/-! ## Eventual mass and exact correction -/

end

end Erdos285.Proposition7Mass

/-! ### Upstream module `ErdosProblems/Erdos284/FactorialGrowth.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A sublinear factorial cutoff

We use `ceil (n / sqrt (log n))`.  Its ratio to `n` tends to zero, whereas
its factorial eventually dominates `exp (2n)`, and hence `lcm(1,...,n)`.
-/

open _root_.Filter
noncomputable section

/-- The number of mixed-radix digits used for the correction fraction. -/
def factorialCutoff (n : ℕ) : ℕ :=
  ⌈(n : ℝ) / Real.sqrt (Real.log (n : ℝ))⌉₊

private lemma factorialScale_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))
      atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have hsqrtTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsqrtTop.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 3] with n hBn hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogle : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
  have hsqrtle : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt hlogle
  rw [le_div_iff₀ (Real.sqrt_pos.2 hlogpos)]
  calc
    B * Real.sqrt (Real.log (n : ℝ)) ≤
        Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hBn (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrtle (Real.sqrt_nonneg _)
    _ = (n : ℝ) := Real.mul_self_sqrt hnpos.le

theorem factorialCutoff_ratio_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (factorialCutoff n : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
  let s : ℕ → ℝ := fun n ↦ (n : ℝ) / Real.sqrt (Real.log (n : ℝ))
  have hsTop : Tendsto s atTop atTop := factorialScale_tendsto_atTop
  have hround : Tendsto (fun n : ℕ ↦ (⌈s n⌉₊ : ℝ) / s n)
      atTop (nhds 1) := tendsto_nat_ceil_div_atTop.comp hsTop
  have hsqrtTop : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)))
      atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_log_coe_at_top
  have hinv : Tendsto
      (fun n : ℕ ↦ (Real.sqrt (Real.log (n : ℝ)))⁻¹)
      atTop (nhds 0) := tendsto_inv_atTop_zero.comp hsqrtTop
  have hprod := hround.mul hinv
  convert hprod using 1
  · funext n
    by_cases hn : n = 0
    · simp [factorialCutoff, s, hn]
    by_cases hlog : Real.sqrt (Real.log (n : ℝ)) = 0
    · simp [factorialCutoff, s, hlog]
    simp only [factorialCutoff, s]
    field_simp
  · norm_num

private lemma eventually_sqrt_le_factorialBase :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (n : ℝ) ≤
        (factorialCutoff n : ℝ) * Real.exp (-1) := by
  have hlogdiv : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  have hsqrtzero : Tendsto
      (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
      atTop (nhds 0) := by simpa using hlogdiv.sqrt
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Real.exp 1 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 :=
    (hsqrtzero.const_mul (Real.exp 1)).eventually
      (eventually_le_nhds (by norm_num : Real.exp 1 * (0 : ℝ) < 1))
  filter_upwards [hsmall, eventually_ge_atTop 3] with n hsmalln hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrtnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hsqrtlogpos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_pos.2 hlogpos
  have hsqrtdiv :
      Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) =
        Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div hlogpos.le]
  rw [hsqrtdiv] at hsmalln
  have hbase : Real.exp 1 * Real.sqrt (Real.log (n : ℝ)) ≤
      Real.sqrt (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hsmalln hsqrtnpos.le
    field_simp at this
    simpa [mul_assoc] using this
  have hlogroot : Real.sqrt (Real.log (n : ℝ)) ≤
      Real.sqrt (n : ℝ) * Real.exp (-1) := by
    calc
      Real.sqrt (Real.log (n : ℝ)) =
          (Real.exp 1 * Real.sqrt (Real.log (n : ℝ))) * Real.exp (-1) := by
        rw [mul_assoc, mul_comm (Real.sqrt _) (Real.exp (-1)),
          ← mul_assoc, ← Real.exp_add]
        norm_num
      _ ≤ Real.sqrt (n : ℝ) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right hbase (Real.exp_pos (-1)).le
  have hsle : (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤
      (factorialCutoff n : ℝ) := by
    exact Nat.le_ceil _
  calc
    Real.sqrt (n : ℝ) =
        (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) *
          (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
      field_simp
      nlinarith [Real.sq_sqrt hnpos.le]
    _ ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hsqrtnpos).2 (by simpa [mul_comm] using hlogroot))
        (div_nonneg hnpos.le hsqrtlogpos.le)
    _ ≤ (factorialCutoff n : ℝ) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_right hsle (Real.exp_pos (-1)).le

/-- The factorial cutoff eventually exceeds the exponential LCM majorant. -/
theorem eventually_exp_two_mul_le_factorialCutoff_factorial :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (2 * n) ≤ (factorialCutoff n).factorial := by
  have hsqrtlogTop : Tendsto
      (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_log_coe_at_top
  filter_upwards [eventually_sqrt_le_factorialBase,
    hsqrtlogTop.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 3] with n hbase hroot hn
  let t := factorialCutoff n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrootpos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_pos.2 hlogpos
  have htle : (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ (t : ℝ) :=
    Nat.le_ceil _
  have hnle : (n : ℝ) ≤ (t : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    rw [div_le_iff₀ hrootpos] at htle
    simpa [mul_comm] using htle
  have hrootSq : (Real.sqrt (Real.log (n : ℝ))) ^ 2 =
      Real.log (n : ℝ) := Real.sq_sqrt hlogpos.le
  have hexponent : 2 * (n : ℝ) ≤
      Real.log (Real.sqrt (n : ℝ)) * (t : ℝ) := by
    rw [Real.log_sqrt hnpos.le]
    nlinarith
  have hsqrtpow : Real.exp (2 * (n : ℝ)) ≤
      (Real.sqrt (n : ℝ)) ^ t := by
    calc
      Real.exp (2 * (n : ℝ)) ≤
          Real.exp (Real.log (Real.sqrt (n : ℝ)) * (t : ℝ)) :=
        Real.exp_monotone hexponent
      _ = (Real.sqrt (n : ℝ)) ^ t := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.2 hnpos)]
  have hpowbase : (Real.sqrt (n : ℝ)) ^ t ≤
      ((t : ℝ) * Real.exp (-1)) ^ t := by
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbase t
  exact (hsqrtpow.trans hpowbase).trans
    (UnitFractions.factorial_bound t)

/-- The denominator-control statement used by the correction construction. -/
theorem eventually_initialLcm_le_factorialCutoff_factorial :
    ∀ᶠ n : ℕ in atTop,
      Erdos285.PrimePowers.initialLcm n ≤ (factorialCutoff n).factorial := by
  filter_upwards
    [Erdos285.Proposition7Mass.eventually_initialLcm_le_exp_two_mul,
      eventually_exp_two_mul_le_factorialCutoff_factorial]
      with n hlcm hfac
  exact_mod_cast hlcm.trans hfac

end

end

/-! ### Upstream module `ErdosProblems/Erdos284/HarmonicConstruction.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The almost-complete harmonic block

For each `N`, let `harmonicEndpoint N` be the first `M` for which the
reciprocal sum on `(N,M]` reaches one.  The block ending at `M-1` has a
positive residual of size at most `1/M`, and `M/N → e`.
-/

open _root_.Filter _root_.Finset
noncomputable section

attribute [local instance] Classical.propDecidable

theorem rec_sum_Ioc_eq_harmonic_sub (N M : ℕ) (hNM : N ≤ M) :
    UnitFractions.rec_sum (Ioc N M) = harmonic M - harmonic N := by
  rw [UnitFractions.rec_sum, harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  have hsplit : Icc 1 M = Icc 1 N ∪ Ioc N M := by
    ext x
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  rw [hsplit, Finset.sum_union]
  · simp [one_div]
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [mem_Icc] at hx
    simp only [mem_Ioc] at hy
    omega

private theorem exists_harmonic_gt (R : ℚ) :
    ∃ M : ℕ, R < harmonic M := by
  have hdiv : Tendsto
      (fun n : ℕ ↦ ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1))
      atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨M, hM⟩ :=
    (hdiv.eventually (eventually_ge_atTop ((R : ℝ) + 1))).exists
  have hsum : (∑ i ∈ range M, (1 : ℝ) / ((i : ℝ) + 1)) =
      (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    have himage : Icc 1 M = (range M).image (fun i ↦ i + 1) := by
      ext x
      simp only [mem_Icc, mem_image, mem_range]
      constructor
      · intro hx
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [himage, Finset.sum_image]
    · norm_num
    · intro a ha b hb hab
      simp only at hab
      omega
  have hR : (R : ℝ) < (harmonic M : ℝ) := by
    rw [← hsum]
    linarith [hM]
  exact ⟨M, by exact_mod_cast hR⟩

private theorem exists_crossing (N : ℕ) :
    ∃ M : ℕ, 1 ≤ UnitFractions.rec_sum (Ioc N M) := by
  obtain ⟨M, hM⟩ := exists_harmonic_gt (harmonic N + 1)
  refine ⟨max M N, ?_⟩
  rw [rec_sum_Ioc_eq_harmonic_sub N (max M N) (le_max_right _ _)]
  have hmono : harmonic M ≤ harmonic (max M N) := by
    rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hx).1,
          (Finset.mem_Icc.mp hx).2.trans (le_max_left _ _)⟩)
      (fun _ _ _ ↦ by positivity)
  linarith

/-- The first endpoint at which the harmonic tail from `N+1` reaches one. -/
def harmonicEndpoint (N : ℕ) : ℕ :=
  Nat.find (exists_crossing N)

theorem harmonicEndpoint_spec (N : ℕ) :
    1 ≤ UnitFractions.rec_sum (Ioc N (harmonicEndpoint N)) :=
  Nat.find_spec (exists_crossing N)

theorem harmonicEndpoint_gt (N : ℕ) : N < harmonicEndpoint N := by
  by_contra h
  have hle : harmonicEndpoint N ≤ N := Nat.le_of_not_gt h
  have hempty : Ioc N (harmonicEndpoint N) = ∅ := by
    ext x
    simp [Finset.mem_Ioc]
    omega
  have hs := harmonicEndpoint_spec N
  rw [hempty] at hs
  norm_num [UnitFractions.rec_sum] at hs

theorem harmonicEndpoint_prefix_lt (N : ℕ) :
    UnitFractions.rec_sum (Ioc N (harmonicEndpoint N - 1)) < 1 := by
  have hpred : harmonicEndpoint N - 1 < harmonicEndpoint N := by
    have := harmonicEndpoint_gt N
    omega
  have hnot := Nat.find_min (exists_crossing N) hpred
  exact lt_of_not_ge hnot

theorem harmonicEndpoint_sum_lt_add_inv (N : ℕ) :
    UnitFractions.rec_sum (Ioc N (harmonicEndpoint N)) <
      1 + 1 / (harmonicEndpoint N : ℚ) := by
  have hgt := harmonicEndpoint_gt N
  have hsplit : Ioc N (harmonicEndpoint N) =
      insert (harmonicEndpoint N) (Ioc N (harmonicEndpoint N - 1)) := by
    ext x
    simp only [mem_Ioc, mem_insert]
    omega
  rw [hsplit, UnitFractions.rec_sum, Finset.sum_insert]
  · change (1 : ℚ) / harmonicEndpoint N +
      UnitFractions.rec_sum (Ioc N (harmonicEndpoint N - 1)) < _
    linarith [harmonicEndpoint_prefix_lt N]
  · simp [Finset.mem_Ioc]
    omega

theorem harmonicEndpoint_tendsto_atTop :
    Tendsto harmonicEndpoint atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop B] with N hN
  exact hN.trans (harmonicEndpoint_gt N).le

theorem harmonicEndpoint_block_tendsto_one :
    Tendsto
      (fun N : ℕ ↦
        (UnitFractions.rec_sum (Ioc N (harmonicEndpoint N)) : ℝ))
      atTop (nhds 1) := by
  have hMtop := harmonicEndpoint_tendsto_atTop
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / harmonicEndpoint N)
      atTop (nhds 0) := by
    change Tendsto
      ((fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) ∘ harmonicEndpoint)
      atTop (nhds 0)
    exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hMtop
  have hlower : Tendsto (fun _N : ℕ ↦ (1 : ℝ)) atTop (nhds 1) :=
    tendsto_const_nhds
  have hupper : Tendsto
      (fun N : ℕ ↦ (1 : ℝ) + 1 / (harmonicEndpoint N : ℝ))
      atTop (nhds 1) := by simpa using tendsto_const_nhds.add hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards with N
    exact_mod_cast harmonicEndpoint_spec N
  · filter_upwards with N
    have hR := (Rat.cast_le (K := ℝ)).mpr
      (harmonicEndpoint_sum_lt_add_inv N).le
    norm_num [Rat.cast_add, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast] at hR
    simpa [one_div] using hR

/-- The crossing endpoint has the sharp asymptotic ratio `e`. -/
theorem harmonicEndpoint_ratio_tendsto :
    Tendsto
      (fun N : ℕ ↦ (harmonicEndpoint N : ℝ) / (N : ℝ))
      atTop (nhds (Real.exp 1)) := by
  have hMtop := harmonicEndpoint_tendsto_atTop
  have herrN := Real.tendsto_harmonic_sub_log
  have herrM := Real.tendsto_harmonic_sub_log.comp hMtop
  have hblock := harmonicEndpoint_block_tendsto_one
  have hlogdiff : Tendsto
      (fun N : ℕ ↦ Real.log (harmonicEndpoint N : ℝ) - Real.log (N : ℝ))
      atTop (nhds 1) := by
    have hcomb := hblock.sub herrM |>.add herrN
    convert hcomb using 1
    · funext N
      rw [rec_sum_Ioc_eq_harmonic_sub N (harmonicEndpoint N)
        (harmonicEndpoint_gt N).le]
      push_cast
      simp only [Function.comp_apply]
      ring
    · ring_nf
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlogdiff
  apply hexp.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < harmonicEndpoint N := by
    exact_mod_cast Nat.zero_lt_of_lt (harmonicEndpoint_gt N)
  change Real.exp
      (Real.log (harmonicEndpoint N : ℝ) - Real.log (N : ℝ)) = _
  rw [Real.exp_sub, Real.exp_log hMpos, Real.exp_log hNpos]

end

end

/-! ### Upstream module `ErdosProblems/Erdos284/EfficientWitness.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Efficient representations above a prescribed denominator

The pre-crossing harmonic block is completed by the short factorial
Egyptian expansion of its residual.  Positivity and the bound by `1/M`
force every correction denominator to be at least `M`, so no collision with
the harmonic block is possible.
-/

open _root_.Filter _root_.Finset
noncomputable section

attribute [local instance] Classical.propDecidable

/-- A convenient upper bound for the size of the constructed representation. -/
def constructionBound (N : ℕ) : ℕ :=
  harmonicEndpoint N - N + 2 * factorialCutoff (harmonicEndpoint N)

private theorem residual_den_dvd_initialLcm (N : ℕ) :
    (1 - UnitFractions.rec_sum
      (Ioc N (harmonicEndpoint N - 1))).den ∣
        Erdos285.PrimePowers.initialLcm (harmonicEndpoint N) := by
  let B := Ioc N (harmonicEndpoint N - 1)
  have hrec : (UnitFractions.rec_sum B).den ∣ B.lcm id :=
    Erdos285.PrimePowers.recSum_den_dvd_lcm B
  have hsub : (1 - UnitFractions.rec_sum B).den ∣
      (UnitFractions.rec_sum B).den := by
    have h := Rat.sub_den_dvd_lcm (1 : ℚ) (UnitFractions.rec_sum B)
    simpa only [Rat.den_one, Nat.lcm_one_left] using h
  have hBlcm : B.lcm id ∣
      Erdos285.PrimePowers.initialLcm (harmonicEndpoint N) := by
    apply Finset.lcm_dvd
    intro d hd
    apply Finset.dvd_lcm
    rw [Finset.mem_Icc]
    have hdI := Finset.mem_Ioc.mp hd
    constructor
    · omega
    · omega
  exact hsub.trans (hrec.trans hBlcm)

private theorem residual_pos (N : ℕ) :
    0 < 1 - UnitFractions.rec_sum
      (Ioc N (harmonicEndpoint N - 1)) := by
  linarith [harmonicEndpoint_prefix_lt N]

private theorem residual_le_inv_endpoint (N : ℕ) :
    1 - UnitFractions.rec_sum
        (Ioc N (harmonicEndpoint N - 1)) ≤
      1 / (harmonicEndpoint N : ℚ) := by
  have hgt := harmonicEndpoint_gt N
  have hsplit : Ioc N (harmonicEndpoint N) =
      insert (harmonicEndpoint N) (Ioc N (harmonicEndpoint N - 1)) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hcross := harmonicEndpoint_spec N
  rw [hsplit, UnitFractions.rec_sum, Finset.sum_insert] at hcross
  · change 1 ≤ (1 : ℚ) / harmonicEndpoint N +
      UnitFractions.rec_sum (Ioc N (harmonicEndpoint N - 1)) at hcross
    linarith
  · simp [Finset.mem_Ioc]
    omega

/-- Eventually there is a representation of one above `N` with at most
`constructionBound N` summands. -/
theorem eventually_exists_efficient_representation :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ,
      0 ∉ A ∧ UnitFractions.rec_sum A = 1 ∧
      (∀ d ∈ A, N < d) ∧ A.card ≤ constructionBound N := by
  have hfac :=
    harmonicEndpoint_tendsto_atTop.eventually
      eventually_initialLcm_le_factorialCutoff_factorial
  filter_upwards [hfac, eventually_ge_atTop 1] with N hfacN hN
  let M := harmonicEndpoint N
  let B := Ioc N (M - 1)
  let ρ : ℚ := 1 - UnitFractions.rec_sum B
  have hNM : N < M := harmonicEndpoint_gt N
  have hρpos : 0 < ρ := by
    simpa [ρ, B, M] using residual_pos N
  have hρle : ρ ≤ 1 / (M : ℚ) := by
    simpa [ρ, B, M] using residual_le_inv_endpoint N
  have hMtwo : 2 ≤ M := by omega
  have hρone : ρ < 1 := by
    have hMinv : (1 : ℚ) / M < 1 := by
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < M))]
      exact_mod_cast hMtwo
    exact hρle.trans_lt hMinv
  let a : ℕ := ρ.num.natAbs
  let q : ℕ := ρ.den
  have hqpos : 0 < q := ρ.den_pos
  have hanum : (a : ℤ) = ρ.num := by
    simpa [a] using Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hρpos.le)
  have hρeq : ρ = (a : ℚ) / q := by
    rw [show ρ = (ρ.num : ℚ) / ρ.den from (Rat.num_div_den ρ).symm]
    congr 2
    exact_mod_cast hanum.symm
  have hapos : 0 < a := by
    have : 0 < ρ.num := Rat.num_pos.mpr hρpos
    simpa [a, Int.natAbs_pos] using this.ne'
  have haq : a < q := by
    have hrat : (a : ℚ) / q < 1 := by simpa [← hρeq] using hρone
    rw [div_lt_one (by exact_mod_cast hqpos)] at hrat
    exact_mod_cast hrat
  have hqfac : q ≤ (factorialCutoff M).factorial := by
    have hqdvd : q ∣ Erdos285.PrimePowers.initialLcm M := by
      simpa [q, ρ, B, M] using residual_den_dvd_initialLcm N
    have hLpos : 0 < Erdos285.PrimePowers.initialLcm M :=
      Nat.lcmUpto_pos M
    exact (Nat.le_of_dvd hLpos hqdvd).trans hfacN
  obtain ⟨E, hEzero, hEsum, hEcard⟩ :=
    exists_short_egyptian_of_le_factorial hapos haq hqfac
  have hEsumρ : UnitFractions.rec_sum E = ρ := hEsum.trans hρeq.symm
  have hElarge : ∀ d ∈ E, M ≤ d := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hEzero (hd0 ▸ hd)
    have hterm : (1 : ℚ) / d ≤ UnitFractions.rec_sum E := by
      rw [UnitFractions.rec_sum]
      exact Finset.single_le_sum
        (fun i _ ↦ by positivity : ∀ i ∈ E, (0 : ℚ) ≤ 1 / i) hd
    have hinv : (1 : ℚ) / d ≤ 1 / M :=
      hterm.trans (hEsumρ.trans_le hρle)
    exact_mod_cast le_of_one_div_le_one_div (by exact_mod_cast hdpos) hinv
  have hBE : Disjoint B E := by
    rw [Finset.disjoint_left]
    intro d hdB hdE
    have hdBI := Finset.mem_Ioc.mp hdB
    have hdM := hElarge d hdE
    omega
  refine ⟨B ∪ E, ?_, ?_, ?_, ?_⟩
  · intro hz
    rw [Finset.mem_union] at hz
    rcases hz with hz | hz
    · have := (Finset.mem_Ioc.mp hz).1
      omega
    · exact hEzero hz
  · rw [UnitFractions.rec_sum_disjoint hBE, hEsumρ]
    simp [ρ]
  · intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hd | hd
    · exact (Finset.mem_Ioc.mp hd).1
    · exact hNM.trans_le (hElarge d hd)
  · rw [Finset.card_union_of_disjoint hBE]
    have hBcard : B.card = M - 1 - N := by simp [B]
    rw [hBcard]
    unfold constructionBound
    dsimp [M] at hEcard ⊢
    omega

theorem constructionBound_ratio_tendsto :
    Tendsto (fun N : ℕ ↦ (constructionBound N : ℝ) / (N : ℝ))
      atTop (nhds (Real.exp 1 - 1)) := by
  have hMratio := harmonicEndpoint_ratio_tendsto
  have hMtop := harmonicEndpoint_tendsto_atTop
  have hcutM := factorialCutoff_ratio_tendsto_zero.comp hMtop
  have hcorr : Tendsto
      (fun N : ℕ ↦
        (factorialCutoff (harmonicEndpoint N) : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
    have hprod := hcutM.mul hMratio
    convert hprod using 1
    · funext N
      by_cases hN : N = 0
      · simp [hN]
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      have hM0 : (harmonicEndpoint N : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt (harmonicEndpoint_gt N)))
      simp only [Function.comp_apply]
      field_simp
    · norm_num
  have hgap : Tendsto
      (fun N : ℕ ↦ ((harmonicEndpoint N - N : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds (Real.exp 1 - 1)) := by
    have hone : Tendsto (fun _N : ℕ ↦ (1 : ℝ)) atTop (nhds 1) :=
      tendsto_const_nhds
    have hsub := hMratio.sub hone
    have heq :
        (fun N : ℕ ↦ (harmonicEndpoint N : ℝ) / (N : ℝ) - 1) =ᶠ[atTop]
          (fun N : ℕ ↦ ((harmonicEndpoint N - N : ℕ) : ℝ) / (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [Nat.cast_sub (harmonicEndpoint_gt N).le]
      field_simp
    simpa using hsub.congr' heq
  have htotal := hgap.add (hcorr.const_mul 2)
  convert htotal using 1
  · funext N
    by_cases hN : N = 0
    · simp [hN, constructionBound]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    simp only [constructionBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  · norm_num

end

end

/-! ### Upstream module `ErdosProblems/Erdos284/EfficientAssembly.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Exact cardinalities from the efficient construction

Choose `N = floor (c(k+1))`, construct a representation above `N`, and pad
its cardinality to exactly `k+1`.  The construction-size limit `e-1` gives
the sharp condition `c < 1/(e-1)`.
-/

open _root_.Filter _root_.Finset
noncomputable section

private theorem representation_nonempty {A : Finset ℕ}
    (hsum : UnitFractions.rec_sum A = 1) : A.Nonempty := by
  by_contra hA
  rw [Finset.not_nonempty_iff_eq_empty] at hA
  simp [hA, UnitFractions.rec_sum] at hsum

/-- Pad any representation above `N` to `K` terms, provided `K < 2(N+1)`. -/
theorem padRepresentationToCard_of_lt_two_mul
    {N K : ℕ} {A : Finset ℕ}
    (hzero : 0 ∉ A) (hsum : UnitFractions.rec_sum A = 1)
    (hbelow : ∀ a ∈ A, N < a)
    (hcard : A.card ≤ K) (hK : K < 2 * (N + 1)) :
    ∃ E : Finset ℕ,
      FinsetRepresentation K E ∧ ∀ a ∈ E, N < a := by
  let hAne : A.Nonempty := representation_nonempty hsum
  let n : ℕ := A.max' hAne
  let m : ℕ := K - A.card
  have hnA : n ∈ A := Finset.max'_mem A hAne
  have hnmax : ∀ a ∈ A, a ≤ n := fun a ha ↦ Finset.le_max' A a ha
  have hnpos : 0 < n := by
    have := hbelow n hnA
    omega
  have hAlower : N + 1 ≤ A.card := by
    have hden : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hbound := UnitFractions.rec_sum_le_card_div (A := A)
      (M := ((N + 1 : ℕ) : ℝ)) hden (fun d hd ↦ by
        exact_mod_cast (Nat.succ_le_iff.mpr (hbelow d hd)))
    have hsumR : (UnitFractions.rec_sum A : ℝ) = 1 := by
      rw [hsum]
      norm_num
    rw [hsumR, le_div_iff₀ hden] at hbound
    norm_num at hbound
    exact_mod_cast hbound
  have hdeficit : m < n := by
    have hnlarge : N + 1 ≤ n := Nat.succ_le_iff.mpr (hbelow n hnA)
    dsimp [m]
    omega
  have hspec := Erdos285.Proposition7.padAt_spec
    hnA hnmax hzero hdeficit
  refine ⟨Erdos285.Proposition7.padAt A n m, ?_, ?_⟩
  · refine ⟨?_, hspec.2.2.1, ?_⟩
    · rw [hspec.1]
      dsimp [m]
      omega
    · simpa [m] using hspec.2.1.trans hsum
  · intro a ha
    rw [Erdos285.Proposition7.padAt, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact hbelow a (Finset.mem_of_mem_erase ha)
    · have hat : n ≤ a := by
        by_cases hm : m = 0
        · rw [hm] at ha
          simp [Erdos285.Proposition7.paddingTerms] at ha
          omega
        · exact (Erdos285.Proposition7.paddingTerms_above hnpos
            (Nat.pos_of_ne_zero hm) ha).le
      exact (hbelow n hnA).trans_le hat

/-- For every constant below the predicted extremal ratio, all sufficiently
large cardinalities have a representation whose first denominator is at
least that constant times the cardinality. -/
theorem eventually_exact_card_above
    {c : ℝ} (hcpos : 0 < c) (hchalf : (1 : ℝ) / 2 < c)
    (hctarget : c < 1 / (Real.exp 1 - 1)) :
    ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ,
      FinsetRepresentation (k + 1) E ∧
        ∀ a ∈ E, lowerCutoff c k < a := by
  let N : ℕ → ℕ := lowerCutoff c
  have hNtop : Tendsto N atTop atTop := lowerCutoff_tendsto_atTop hcpos
  have hNratio : Tendsto (fun k : ℕ ↦ (N k : ℝ) / (k + 1 : ℕ))
      atTop (nhds c) := lowerCutoff_ratio_tendsto hcpos.le
  have hboundN := constructionBound_ratio_tendsto.comp hNtop
  have hboundK : Tendsto
      (fun k : ℕ ↦ (constructionBound (N k) : ℝ) / (k + 1 : ℕ))
      atTop (nhds ((Real.exp 1 - 1) * c)) := by
    have hprod := hboundN.mul hNratio
    have heq :
        (fun k : ℕ ↦
          (((fun n : ℕ ↦ (constructionBound n : ℝ) / (n : ℝ)) ∘ N) k) *
            ((N k : ℝ) / (k + 1 : ℕ))) =ᶠ[atTop]
          (fun k : ℕ ↦ (constructionBound (N k) : ℝ) / (k + 1 : ℕ)) := by
      filter_upwards [hNtop.eventually (eventually_gt_atTop 0)] with k hNk
      have hN0 : (N k : ℝ) ≠ 0 := by exact_mod_cast hNk.ne'
      have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Function.comp_apply]
      field_simp
    simpa using hprod.congr' heq
  have hexpm1 : 0 < Real.exp 1 - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hlimit : (Real.exp 1 - 1) * c < 1 := by
    simpa [mul_comm] using (lt_div_iff₀ hexpm1).mp hctarget
  have hboundlt : ∀ᶠ k : ℕ in atTop,
      (constructionBound (N k) : ℝ) / (k + 1 : ℕ) < 1 :=
    (tendsto_order.1 hboundK).2 1 hlimit
  have hwitness : ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℕ,
      0 ∉ A ∧ UnitFractions.rec_sum A = 1 ∧
      (∀ d ∈ A, N k < d) ∧ A.card ≤ constructionBound (N k) :=
    hNtop.eventually eventually_exists_efficient_representation
  have hhalf : ∀ᶠ k : ℕ in atTop,
      (1 : ℝ) / 2 < (N k : ℝ) / (k + 1 : ℕ) :=
    (tendsto_order.1 hNratio).1 ((1 : ℝ) / 2) hchalf
  filter_upwards [hwitness, hboundlt, hhalf] with k hw hbound hhalfk
  rcases hw with ⟨A, hzero, hsum, hbelow, hAcard⟩
  have hconstruct : constructionBound (N k) < k + 1 := by
    have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have := (div_lt_one hkpos).mp hbound
    exact_mod_cast this
  have hcard : A.card ≤ k + 1 := hAcard.trans hconstruct.le
  have htwice : k + 1 < 2 * (N k + 1) := by
    have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hh := (lt_div_iff₀ hkpos).mp hhalfk
    have hreal : ((k + 1 : ℕ) : ℝ) < 2 * (N k : ℝ) := by nlinarith
    have hnat : k + 1 < 2 * N k := by exact_mod_cast hreal
    omega
  exact padRepresentationToCard_of_lt_two_mul
    hzero hsum hbelow hcard htwice

end

end

/-! ### Upstream module `ErdosProblems/Erdos284/Final.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Erdős Problem 284: unconditional conclusion

The efficient factorial construction supplies, without any additional
hypothesis, the exact-cardinality witnesses needed in the lower half of the
asymptotic squeeze.  This file combines that construction with the elementary
upper bound from `Asymptotic`.
-/

open _root_.Filter
noncomputable section

/-- The canonical extremal function is genuinely maximal for every
sufficiently large cardinality. -/
theorem eventually_erdosF_isMaximal_proved :
    ∀ᶠ k : ℕ in atTop, IsMaximalFirstDenominator k (erdosF k) := by
  let c : ℝ := ((1 : ℝ) / 2 + erdosConstant) / 2
  have hcpos : 0 < c := by
    dsimp [c]
    linarith [erdosConstant_pos]
  have hchalf : (1 : ℝ) / 2 < c := by
    dsimp [c]
    linarith [half_lt_erdosConstant]
  have hctarget : c < 1 / (Real.exp 1 - 1) := by
    change c < erdosConstant
    dsimp [c]
    linarith [half_lt_erdosConstant]
  have hexact := eventually_exact_card_above hcpos hchalf hctarget
  filter_upwards [hexact] with k hk
  rcases hk with ⟨E, hE, _hbelow⟩
  apply erdosF_isMaximal
  let n : Fin (k + 1) → ℕ := enumerate E hE.card_eq
  refine ⟨n 0, ?_⟩
  rw [mem_firstDenominators]
  exact ⟨n, by simpa only [Nat.succ_eq_add_one] using representation_enumerate hE, rfl⟩

/-- The unconditional lower half of the asymptotic squeeze. -/
theorem eventually_lower_ratio
    {f : ℕ → ℕ}
    (hf : ∀ᶠ k : ℕ in atTop, IsMaximalFirstDenominator k (f k))
    {a : ℝ} (ha : a < erdosConstant) :
    ∀ᶠ k : ℕ in atTop, a < (f k : ℝ) / (k + 1 : ℕ) := by
  let c : ℝ := (max a ((1 : ℝ) / 2) + erdosConstant) / 2
  have hmaxlt : max a ((1 : ℝ) / 2) < erdosConstant :=
    max_lt ha half_lt_erdosConstant
  have hcpos : 0 < c := by
    dsimp [c]
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hle := le_max_right a ((1 : ℝ) / 2)
    linarith [erdosConstant_pos]
  have hachalf : (1 : ℝ) / 2 < c := by
    dsimp [c]
    have hle := le_max_right a ((1 : ℝ) / 2)
    linarith
  have hca : a < c := by
    dsimp [c]
    have hle := le_max_left a ((1 : ℝ) / 2)
    linarith
  have hctarget : c < erdosConstant := by
    dsimp [c]
    linarith
  have hexact := eventually_exact_card_above hcpos hachalf hctarget
  have hcutratio := lowerCutoff_ratio_tendsto hcpos.le
  have hcutabove : ∀ᶠ k : ℕ in atTop,
      a < (lowerCutoff c k : ℝ) / (k + 1 : ℕ) :=
    (tendsto_order.1 hcutratio).1 a hca
  filter_upwards [hexact, hf, hcutabove] with k hk hfk hratio
  rcases hk with ⟨E, hE, hbelow⟩
  have hnat : lowerCutoff c k < f k :=
    maximalFirstDenominator_gt_of_finset hE hbelow hfk
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  exact hratio.trans_le (div_le_div_of_nonneg_right
    (by exact_mod_cast hnat.le) hkpos.le)

/-- Any eventually maximal choice of first denominator has the Erdős
asymptotic. -/
theorem ratio_tendsto
    {f : ℕ → ℕ}
    (hf : ∀ᶠ k : ℕ in atTop, IsMaximalFirstDenominator k (f k)) :
    Tendsto (fun k : ℕ ↦ (f k : ℝ) / (k + 1 : ℕ))
      atTop (nhds erdosConstant) := by
  rw [tendsto_order]
  exact ⟨fun a ha ↦ eventually_lower_ratio hf ha,
    fun b hb ↦ eventually_upper_ratio hf hb⟩

/-- The limit statement used by the public theorem in the main module. -/
theorem erdos_284_limit :
    Tendsto (fun k : ℕ ↦ (erdosF k : ℝ) / (k + 1 : ℕ))
      atTop (nhds erdosConstant) :=
  ratio_tendsto eventually_erdosF_isMaximal_proved

end

end

/-! ### Upstream module `ErdosProblems/Erdos284.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 284.
https://www.erdosproblems.com/forum/thread/284

Informal authors:
- Ernest S. Croot III

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos284.md
-/

/-!
# Erdős Problem 284

For a positive number `k` of terms, let `f(k)` be the greatest possible
first denominator in a strictly increasing `k`-term representation of one
as a sum of unit fractions.  This file states that definition literally and
proves

`f(k) / k → 1 / (exp 1 - 1)`.

The internal development uses `k + 1` terms in order to avoid carrying a
positivity proof through every occurrence of `Fin k`.  The bridge theorem
`originalFirstDenominators_succ` verifies that the public definition below is
exactly the shifted internal one.
-/

open _root_.Filter
noncomputable section

/-- The representation appearing verbatim in the problem, with exactly `k`
terms. -/
def OriginalRepresentation (k : ℕ) (n : Fin k → ℕ) : Prop :=
  StrictMono n ∧ 0 ∉ Set.range n ∧ 1 = ∑ i, (1 : ℝ) / n i

/-- The possible values of the first denominator in a `k`-term
representation.  For `k = 0` this set is empty. -/
def OriginalFirstDenominators (k : ℕ) : Set ℕ :=
  {m | ∃ (hk : 0 < k) (n : Fin k → ℕ),
    OriginalRepresentation k n ∧ n ⟨0, hk⟩ = m}

/-- The extremal function `f(k)` in the statement of Erdős Problem 284. -/
def originalErdosF (k : ℕ) : ℕ :=
  sSup (OriginalFirstDenominators k)

/-- The literal `k + 1`-term denominator set is the internally used set. -/
theorem originalFirstDenominators_succ (k : ℕ) :
    OriginalFirstDenominators (k + 1) = FirstDenominators k := by
  ext m
  rw [mem_firstDenominators]
  constructor
  · rintro ⟨hk, n, hn, hm⟩
    have hn' : Representation k n := by
      simpa only [OriginalRepresentation, Representation,
        Nat.succ_eq_add_one] using hn
    refine ⟨n, hn', ?_⟩
    simpa using hm
  · rintro ⟨n, hn, hm⟩
    refine ⟨Nat.zero_lt_succ k, n, ?_, ?_⟩
    · simpa only [OriginalRepresentation, Representation,
        Nat.succ_eq_add_one] using hn
    · simpa using hm

@[simp] theorem originalErdosF_succ (k : ℕ) :
    originalErdosF (k + 1) = erdosF k := by
  rw [originalErdosF, erdosF, originalFirstDenominators_succ]

/-- **Resolution of Erdős Problem 284.**  If `f(k)` is the maximal first
denominator of a strictly increasing `k`-term Egyptian-fraction
representation of one, then `f(k) / k` tends to `1 / (e - 1)`. -/
theorem erdos_284 :
    Tendsto (fun k : ℕ ↦ (originalErdosF k : ℝ) / (k : ℝ))
      atTop (nhds (1 / (Real.exp 1 - 1))) := by
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  simpa only [originalErdosF_succ, Nat.cast_add, Nat.cast_one,
    erdosConstant] using erdos_284_limit

end

end

#print axioms erdos_284
-- 'Erdos284.erdos_284' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos284
