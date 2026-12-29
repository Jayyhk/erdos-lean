import Mathlib

namespace Erdos308

/-
# Erdős Problem 308

Let $N\geq 1$. What is the smallest integer not representable as the sum of distinct unit fractions
with denominators from $\{1,\ldots,N\}$? Is it true that the set of integers representable as such
has the shape $\{1,\ldots,m\}$ for some $m$?

The answer to the second question is **yes** for all large $N$, essentially by Croot: with $m_N =
\lfloor \sum_{n \leq N} \frac{1}{n} \rfloor$, `erdos_308` shows that for all large $N$ the
representable positive integers are either $\{1,\ldots,m_N-1\}$, the smallest non-representable one
being $m_N$, or $\{1,\ldots,m_N\}$, the smallest being $m_N + 1$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos308.lean`), with Codex and GPT-5.6
Sol as formal authors; the 28 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_308` does not depend on have been removed.
-/
/-! ### Upstream module `UnitFractions/Definitions.lean` -/

namespace UnitFractions

open _root_.Filter _root_.Real _root_.Finset _root_.Nat
noncomputable section
attribute [local instance] Classical.propDecidable

def rec_sum (A : Finset ℕ) : ℚ := A.sum fun n ↦ (1 : ℚ) / n

lemma rec_sum_disjoint {A B : Finset ℕ} (h : Disjoint A B) :
    rec_sum (A ∪ B) = rec_sum A + rec_sum B := by
  simpa [rec_sum] using (Finset.sum_union h (f := fun n : ℕ ↦ (1 : ℚ) / n))

@[simp] lemma rec_sum_empty : rec_sum ∅ = 0 := by simp [rec_sum]

lemma rec_sum_nonneg {A : Finset ℕ} : 0 ≤ rec_sum A :=
  by
    simpa [rec_sum] using
      (sum_nonneg fun i (_hi : i ∈ A) ↦
        div_nonneg zero_le_one (show 0 ≤ (i : ℚ) by exact_mod_cast Nat.zero_le i))

lemma rec_sum_mono {A₁ A₂ : Finset ℕ} (h : A₁ ⊆ A₂) : rec_sum A₁ ≤ rec_sum A₂ :=
  by
    simpa [rec_sum] using
      (sum_le_sum_of_subset_of_nonneg h
        (fun i _hi _hnot ↦
          div_nonneg zero_le_one (show 0 ≤ (i : ℚ) by exact_mod_cast Nat.zero_le i)))

-- can make this stronger without 0 ∉ A but we never care about that case
/--
This is A_q in the paper.
-/
def local_part (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  A.filter fun n ↦ q ∣ n ∧ Nat.Coprime q (n / q)

lemma mem_local_part {A : Finset ℕ} {q : ℕ} (n : ℕ) :
    n ∈ local_part A q ↔ n ∈ A ∧ q ∣ n ∧ Nat.Coprime q (n / q) := by
  rw [local_part, mem_filter]

/--
This is Q_A in the paper. The definition looks a bit different, but `mem_ppowers_in_set` shows
it's the same thing.
-/
def ppowers_in_set (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun n ↦ n.divisors.filter fun q ↦ IsPrimePow q ∧ Nat.Coprime q (n / q)

@[simp] lemma ppowers_in_set_empty : ppowers_in_set ∅ = ∅ := Finset.biUnion_empty

lemma ppowers_in_set_insert_zero (A : Finset ℕ) :
    ppowers_in_set (insert 0 A) = ppowers_in_set A := by
  rw [ppowers_in_set, ppowers_in_set, Finset.biUnion_insert, Nat.divisors_zero, filter_empty,
    empty_union]

lemma mem_ppowers_in_set {A : Finset ℕ} {q : ℕ} :
    q ∈ ppowers_in_set A ↔ IsPrimePow q ∧ (local_part A q).Nonempty := by
  constructor
  · intro h
    rcases mem_biUnion.mp h with ⟨n, hnA, hq⟩
    rw [mem_filter, Nat.mem_divisors] at hq
    rcases hq with ⟨⟨hqdiv, _hn0⟩, hpp, hcop⟩
    exact ⟨hpp, ⟨n, by simpa [local_part, hnA, hqdiv, hcop]⟩⟩
  · rintro ⟨hpp, ⟨n, hnlocal⟩⟩
    rcases (mem_local_part (A := A) (q := q) n).mp hnlocal with ⟨hnA, hqdiv, hcop⟩
    have hn0 : n ≠ 0 := by
      intro hn0
      have : q = 1 := by simpa [hn0] using hcop
      exact hpp.ne_one this
    refine mem_biUnion.mpr ⟨n, hnA, ?_⟩
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hqdiv, hn0⟩, hpp, hcop⟩

namespace Nat

lemma pow_eq_one_iff {n k : ℕ} : n ^ k = 1 ↔ n = 1 ∨ k = 0 := by
  exact _root_.pow_eq_one_iff

end Nat

lemma factorization_disjoint_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Disjoint a.factorization.support b.factorization.support ↔ a.Coprime b := by
  simpa [Nat.support_factorization] using (Nat.disjoint_primeFactors ha hb)

lemma factorization_eq_iff {n p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    p ^ k ∣ n ∧ (p ^ k).Coprime (n / p ^ k) ↔ n.factorization p = k := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have hpow : p ^ k = 1 := by simpa using h₂
      exact (hk ((Nat.pow_eq_one_iff.mp hpow).resolve_left hp.ne_one)).elim
    have hp_mem : p ∈ (p ^ k).primeFactorsList := by
      rw [Nat.mem_primeFactorsList_iff_dvd (pow_ne_zero _ hp.ne_zero) hp]
      exact dvd_pow_self _ hk
    have hfac :=
      Nat.factorization_eq_of_coprime_left (a := p ^ k) (b := n / p ^ k) h₂ hp_mem
    rw [Nat.mul_div_cancel' h₁] at hfac
    rw [hfac, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  · intro hk'
    have hn : n ≠ 0 := by
      intro hn0
      simp [hn0] at hk'
      exact hk hk'.symm
    have hdvd : p ^ k ∣ n := by
      have hkle : k ≤ n.factorization p := hk'.ge
      exact (hp.pow_dvd_iff_le_factorization hn).2 hkle
    refine ⟨hdvd, ?_⟩
    have hdiv0 : n / p ^ k ≠ 0 := by
      exact Nat.ne_of_gt <| Nat.div_pos (Nat.le_of_dvd hn.bot_lt hdvd) (pow_pos hp.pos _)
    rw [← factorization_disjoint_iff (pow_ne_zero _ hp.ne_zero) hdiv0]
    rw [Nat.factorization_div hdvd, Nat.Prime.factorization_pow hp,
      Finsupp.support_single _ hk,
      disjoint_singleton_left, Finsupp.mem_support_iff, Finsupp.coe_tsub, Pi.sub_apply, ne_eq,
      tsub_eq_zero_iff_le, not_not, Finsupp.single_eq_same, hk']

lemma mem_ppowers_in_set' {A : Finset ℕ} {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    p ^ k ∈ ppowers_in_set A ↔ ∃ n ∈ A, n.factorization p = k := by
  rw [mem_ppowers_in_set, and_iff_right (hp.isPrimePow.pow hk)]
  constructor
  · rintro ⟨n, hnlocal⟩
    rcases (mem_local_part (A := A) (q := p ^ k) n).mp hnlocal with ⟨hnA, hdvd, hcop⟩
    exact ⟨n, hnA, (factorization_eq_iff hp hk).1 ⟨hdvd, hcop⟩⟩
  · rintro ⟨n, hnA, hfac⟩
    have hq := (factorization_eq_iff hp hk).2 hfac
    exact ⟨n, (mem_local_part (A := A) (q := p ^ k) n).2 ⟨hnA, hq.1, hq.2⟩⟩

lemma ppowers_in_set_nonempty {A : Finset ℕ} (hA : ∃ n ∈ A, 2 ≤ n) :
    (ppowers_in_set A).Nonempty := by
  obtain ⟨n, hn, hn'⟩ := hA
  have hne : n ≠ 1 := by linarith
  have hn0 : n ≠ 0 := by linarith
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpk : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn0 hpdvd).ne'
  exact ⟨p ^ n.factorization p, (mem_ppowers_in_set' hp hpk).2 ⟨n, hn, rfl⟩⟩

def is_smooth (y : ℝ) (n : ℕ) : Prop := ∀ q : ℕ, IsPrimePow q → q ∣ n → (q : ℝ) ≤ y

end

end UnitFractions

/-! ### Upstream module `ErdosProblems/Erdos285/Approximation.lean` -/

/-!
# Erdős 285: Martin's approximate-representation interface

This file isolates the finite bookkeeping in Proposition 6 of Greg Martin's
*Denser Egyptian fractions*.  The analytic and modular-number-theory inputs are
represented by hypotheses of the theorems which use them; no global assumption
is introduced here.

There are three layers.

* `ApproximationState` and `ApproximationStep` implement Martin's recursion.  A
  state remembers both the currently selected denominators and every denominator
  that has ever been used.  A valid step may remove selected terms and may add
  only terms which have never been used.
* `ApproximationCertificate` is a finite, quantitative version of Proposition 6.
  The condition `q ^ 5 ≤ x` is the integral form of `q ≤ x^(1/5)` and avoids
  rounding ambiguity.
* `HasMartinApproximation` is the epsilon form of the cardinality asymptotic.

The actual construction of the blocks used in a valid step is the deep part of
Martin's argument (modular subset sums and smooth-number estimates).  Once those
blocks are supplied, all cardinality, reciprocal-sum, interval, and non-reuse
claims are proved below.
-/

namespace Erdos285

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The exact finite certificate -/

/-- The integer fifth-root scale passed from Proposition 6 to the exact
small-denominator correction in Proposition 7. -/
def approximationCorrectionScale (x : ℕ) : ℕ :=
  ⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊

/-! ## Removal/addition recursion with a no-reuse invariant -/

/--
A state in the prime-power elimination recursion.  `selected` is the current
Egyptian-fraction set; `used` additionally retains terms removed at earlier
stages, so they cannot be selected again.
-/
structure ApproximationState where
  selected : Finset ℕ
  used : Finset ℕ

/-- A stage removes some current terms and inserts a fresh correction block. -/
structure ApproximationStep where
  remove : Finset ℕ
  add : Finset ℕ

/-- Execute one removal/addition stage. -/
def ApproximationState.applyStep (s : ApproximationState) (d : ApproximationStep) :
    ApproximationState where
  selected := (s.selected \ d.remove) ∪ d.add
  used := s.used ∪ d.add

/--
Validity of one stage.  The old selected set must already lie in `used`; removed
terms must actually be selected; and new terms must be disjoint from all terms
ever used.
-/
def ApproximationStep.Valid (s : ApproximationState) (d : ApproximationStep) : Prop :=
  s.selected ⊆ s.used ∧ d.remove ⊆ s.selected ∧ Disjoint d.add s.used

lemma ApproximationStep.Valid.add_disjoint_selected
    {s : ApproximationState} {d : ApproximationStep} (h : d.Valid s) :
    Disjoint d.add s.selected :=
  h.2.2.mono_right h.1

lemma ApproximationStep.Valid.add_disjoint_remaining
    {s : ApproximationState} {d : ApproximationStep} (h : d.Valid s) :
    Disjoint (s.selected \ d.remove) d.add := by
  exact h.add_disjoint_selected.symm.mono_left (Finset.sdiff_subset)

lemma ApproximationStep.Valid.selected_subset_used_after
    {s : ApproximationState} {d : ApproximationStep} (h : d.Valid s) :
    (s.applyStep d).selected ⊆ (s.applyStep d).used := by
  intro n hn
  rw [ApproximationState.applyStep, Finset.mem_union] at hn ⊢
  rcases hn with hn | hn
  · exact Or.inl (h.1 (Finset.sdiff_subset hn))
  · exact Or.inr hn

/-- Exact reciprocal-sum balance for one recursion stage. -/
lemma ApproximationStep.Valid.rec_sum_balance
    {s : ApproximationState} {d : ApproximationStep} (h : d.Valid s) :
    UnitFractions.rec_sum (s.applyStep d).selected + UnitFractions.rec_sum d.remove =
      UnitFractions.rec_sum s.selected + UnitFractions.rec_sum d.add := by
  have hnew := UnitFractions.rec_sum_disjoint h.add_disjoint_remaining
  have hold := UnitFractions.rec_sum_disjoint
    (Finset.sdiff_disjoint : Disjoint (s.selected \ d.remove) d.remove)
  rw [Finset.sdiff_union_of_subset h.2.1] at hold
  rw [ApproximationState.applyStep, hnew, hold]
  ring

/-! ## Exact-cardinality selection from the smooth reservoir -/

/-! ## Finite epsilon/asymptotic interface -/

end

end Erdos285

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
open scoped _root_.ArithmeticFunction ArithmeticFunction.omega ArithmeticFunction.Omega BigOperators
open scoped _root_.Chebyshev Nat.Prime _root_.Topology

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

open _root_.Nat in
theorem _root_.Nat.cast_floor_eq_cast_int_floor {a : ℝ} (ha : 0 ≤ a) : (⌊a⌋₊ : ℝ) = ⌊a⌋ := by
  exact natCast_floor_eq_intCast_floor ha

theorem log_le_log_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log x ≤ log y :=
  Real.strictMonoOn_log.monotoneOn (by simpa) (by simpa using lt_of_lt_of_le hx hxy) hxy

theorem von_mangoldt_upper {n : ℕ} : Λ n ≤ log (n : ℝ) :=
  ArithmeticFunction.vonMangoldt_le_log

abbrev chebyshev_first : ℝ → ℝ := Chebyshev.theta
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

open _root_.Finset in
lemma _root_.Finset.Icc_eq_insert_Icc_succ {a b : ℕ} (h : a ≤ b) :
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
  rw [summatory_const_one, Nat.cast_floor_eq_cast_int_floor (zero_le_one.trans hx),
    ← Int.self_sub_fract, sub_mul, sub_sub (x * log x), sub_sub_sub_cancel_left,
    sub_eq_iff_eq_add, add_assoc, ← sub_eq_iff_eq_add', ← add_assoc, sub_add_cancel, Nat.cast_one,
    ← integral_add]
  · have hEqOn :
        EqOn (fun _ : ℝ ↦ (1 : ℝ))
          (fun y : ℝ ↦ Int.fract y * y⁻¹ + summatory (fun _ ↦ (1 : ℝ)) 1 y * y⁻¹) (Ioc 1 x) := by
      intro y hy
      have hy' : 0 < y := zero_lt_one.trans hy.1
      have hs : summatory (fun _ ↦ (1 : ℝ)) 1 y = (⌊y⌋ : ℝ) := by
        simpa [Nat.cast_floor_eq_cast_int_floor hy'.le] using (summatory_const_one (x := y))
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
  simp_rw [summatory, ← Nat.cast_floor_eq_cast_int_floor (div_nonneg hy (Nat.cast_nonneg _)),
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

lemma chebyshev_first_le_chebyshev_second : chebyshev_first ≤ chebyshev_second := by
  intro x
  exact Chebyshev.theta_le_psi x

lemma chebyshev_first_nonneg : 0 ≤ chebyshev_first := by
  intro x
  exact Chebyshev.theta_nonneg x

lemma chebyshev_second_nonneg : 0 ≤ chebyshev_second := by
  intro x
  exact Chebyshev.psi_nonneg x

lemma is_O_chebyshev_first_chebyshev_second :
    Asymptotics.IsBigO atTop chebyshev_first chebyshev_second := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with x
  rw [one_mul, norm_of_nonneg (chebyshev_first_nonneg x),
    norm_of_nonneg (chebyshev_second_nonneg x)]
  exact chebyshev_first_le_chebyshev_second x

lemma chebyshev_second_eq_summatory : chebyshev_second = summatory Λ 1 := by
  ext x
  change Chebyshev.psi x = summatory (⇑Λ) 1 x
  rw [Chebyshev.psi_eq_sum_Icc, summatory]
  rw [Finset.Icc_eq_insert_Icc_succ (Nat.zero_le _), Finset.sum_insert]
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

lemma chebyshev_first_upper : Asymptotics.IsBigO atTop chebyshev_first id := by
  exact is_O_chebyshev_first_chebyshev_second.trans chebyshev_upper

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

lemma exact_sum_prime_powers {M : Type*} [AddCommMonoid M] {x : ℝ} {f : ℕ → M} :
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f n =
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 1 ⌊log x / Real.log p⌋₊), f (p ^ k) := by
  refine sum_prime_powers.trans (Finset.sum_congr rfl fun p hp ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc] at hp
  rcases hp with ⟨hp₁, hp₂, hpPrime⟩
  have hp2' : (p : ℝ) ≤ x := (Nat.le_floor_iff' hpPrime.ne_zero).1 hp₂
  have hx : 0 < x := zero_lt_one.trans_le ((Nat.one_le_cast.2 hp₁).trans hp2')
  refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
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
      rw [Finset.Icc_eq_insert_Icc_succ (hp₁.trans hp₂), filter_insert, pow_one, if_pos]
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

lemma chebyshev_first_eq_prime_summatory :
  chebyshev_first = prime_summatory (fun n ↦ Real.log n) 1 := by
  ext x
  change Chebyshev.theta x = prime_summatory (fun n ↦ Real.log n) 1 x
  rw [Chebyshev.theta_eq_sum_Icc, prime_summatory]
  congr 1

lemma prime_counting_eq_prime_summatory {x : ℕ} :
  π x = prime_summatory (fun _ ↦ 1) 1 x := by
  simp [prime_summatory, prime_counting_eq_card_primes]

lemma prime_counting_eq_prime_summatory' {x : ℝ} :
  (π ⌊x⌋₊ : ℝ) = prime_summatory (fun _ ↦ (1 : ℝ)) 1 x := by
  rw [prime_counting_eq_prime_summatory]
  simp [prime_summatory]

lemma chebyshev_first_sub_prime_counting_mul_log_eq {x : ℝ} :
  (π ⌊x⌋₊ : ℝ) * log x - chebyshev_first x = ∫ t in Icc 1 x, π ⌊t⌋₊ * t⁻¹ := by
  have hmul :
      (fun n : ℕ ↦ ite (Nat.Prime n) (Real.log n : ℝ) 0) =
        fun n : ℕ ↦ ite (Nat.Prime n) (1 : ℝ) 0 * Real.log n := by
    funext n
    rw [boole_mul]
  simp only [chebyshev_first_eq_prime_summatory, prime_summatory_eq_summatory,
    prime_counting_eq_prime_summatory']
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', hmul,
    partial_summation_cont' (fun n ↦ ite (Nat.Prime n) (1 : ℝ) 0) Real.log (fun y ↦ y⁻¹)
      one_ne_zero (fun y hy ↦ hasDerivAt_log <| by
        have hy' : (1 : ℝ) ≤ y := by simpa using hy
        intro hzero
        rw [hzero] at hy'
        norm_num at hy')
      (by
        refine ContinuousOn.inv₀ continuousOn_id ?_
        intro y hy hzero
        have hy' : (1 : ℝ) ≤ y := by simpa using hy
        rw [hzero] at hy'
        norm_num at hy') x, Nat.cast_one]

lemma is_O_chebyshev_first_sub_prime_counting_mul_log :
  Asymptotics.IsBigO atTop
    (fun x ↦ (π ⌊x⌋₊ : ℝ) * Real.log x - chebyshev_first x) id := by
  simp only [chebyshev_first_sub_prime_counting_mul_log_eq]
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  change ‖∫ t in Icc 1 x, (π ⌊t⌋₊ : ℝ) * t⁻¹‖ ≤ 1 * ‖x‖
  rw [one_mul, Real.norm_of_nonneg hx0]
  have b₁ : ∀ y : ℝ, 1 ≤ y → 0 ≤ (π ⌊y⌋₊ : ℝ) * y⁻¹ := by
    intro y hy
    exact mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (by linarith))
  have b₃ :
      (fun a : ℝ ↦ (π ⌊a⌋₊ : ℝ) * a⁻¹) ≤ᵐ[volume.restrict (Icc 1 x)] fun _ : ℝ ↦ (1 : ℝ) := by
    change ∀ᵐ y ∂ volume.restrict (Icc 1 x), (π ⌊y⌋₊ : ℝ) * y⁻¹ ≤ 1
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      rw [← div_eq_mul_inv]
      have hy0 : 0 < y := by linarith [hy.1]
      rw [div_le_one hy0]
      simpa using
        le_trans (Nat.cast_le.2 (prime_counting_le_self _))
          (Nat.floor_le (zero_le_one.trans hy.1))
  have hnonneg :
      0 ≤ ∫ t in Icc 1 x, (π ⌊t⌋₊ : ℝ) * t⁻¹ := by
    refine integral_nonneg_of_ae ?_
    change ∀ᵐ y ∂ volume.restrict (Icc 1 x), 0 ≤ (π ⌊y⌋₊ : ℝ) * y⁻¹
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ b₁ y hy.1
  rw [norm_eq_abs, abs_of_nonneg hnonneg]
  refine (integral_mono_of_nonneg ?_ (by simp) b₃).trans ?_
  · change ∀ᵐ y ∂ volume.restrict (Icc 1 x), 0 ≤ (π ⌊y⌋₊ : ℝ) * y⁻¹
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ b₁ y hy.1
  · have hconst : ∫ _ in Icc 1 x, (1 : ℝ) = x - 1 := by
      simp [hx.le]
    rw [hconst]
    linarith

lemma is_O_prime_counting_div_log :
  Asymptotics.IsBigO atTop (fun x ↦ (π ⌊x⌋₊ : ℝ)) (fun x ↦ x / log x) := by
  have h :
      Asymptotics.IsBigO atTop (fun x ↦ (π ⌊x⌋₊ : ℝ) * Real.log x) id := by
    refine (is_O_chebyshev_first_sub_prime_counting_mul_log.add chebyshev_first_upper).congr_left ?_
    intro x
    ring
  refine (Asymptotics.IsBigO.mul h (isBigO_refl (fun x ↦ (Real.log x)⁻¹) atTop)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [mul_assoc, mul_inv_cancel₀ (Real.log_pos hx).ne', mul_one]
  · filter_upwards with x
    simp [div_eq_mul_inv]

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
  rw [Finset.range_eq_Ico, hIco, Finset.Icc_eq_insert_Icc_succ (Nat.zero_le _), Finset.sum_insert]
  · have h0 : f 0 = 0 := ((hf' 0).antisymm (by simpa using hf 0)).symm
    simp [h0]
  · simp

lemma intermediate_bound :
  ∃ c, Asymptotics.IsBigO atTop
    (fun x ↦ prime_summatory (fun p ↦ ((p - 1) * p : ℝ)⁻¹) 1 x - c)
    (fun x ↦ x⁻¹) := by
  simp only [prime_summatory, Finset.sum_filter]
  refine is_O_partial_of_bound' (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs with h
    · rfl
    · exact my_mul_thing'
  · split_ifs with h
    · exact my_mul_thing'
    · simp

lemma prime_proper_powers {x : ℝ} {f : ℕ → ℝ} :
  (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, f q) - prime_summatory f 1 x =
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 2 ⌊log x / Real.log p⌋₊), f (p ^ k) := by
  rw [exact_sum_prime_powers, prime_summatory, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  have hp0 : 0 < p := hp.1.1
  rw [Nat.le_floor_iff' hp0.ne'] at hp
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
  have hx : 0 < x := hp0'.trans_le hp.1.2
  have hk : 1 ≤ ⌊log x / Real.log p⌋₊ := by
    rw [Nat.le_floor_iff' one_ne_zero, Nat.cast_one, Real.log_div_log, ← Real.logb_self_eq_one hp1]
    exact (Real.logb_le_logb hp1 hp0' hx).2 hp.1.2
  rw [Finset.Icc_eq_insert_Icc_succ hk, Finset.sum_insert, pow_one, add_comm]
  · rw [Finset.mem_Icc]
    norm_num

lemma is_O_reciprocal_difference_aux {x : ℝ} :
  |(∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (q : ℝ)⁻¹) -
      prime_summatory (fun p ↦ (p : ℝ)⁻¹) 1 x -
      prime_summatory (fun p ↦ (((p - 1) * p : ℝ)⁻¹)) 1 x| ≤
    ∑ _p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * x⁻¹) := by
  rw [prime_proper_powers, prime_summatory, ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  have hp0 : 0 < p := hp.1.1
  rw [Nat.le_floor_iff' hp0.ne'] at hp
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) < p := by simpa using hp.2.one_lt
  have hx : 0 < x := hp0'.trans_le hp.1.2
  let N : ℕ := ⌊log x / Real.log p⌋₊
  have hk : 1 ≤ N := by
    dsimp [N]
    rw [Nat.le_floor_iff' one_ne_zero, Nat.cast_one, Real.log_div_log, ← Real.logb_self_eq_one hp1]
    exact (Real.logb_le_logb hp1 hp0' hx).2 hp.1.2
  have hgeom :
      ∑ k ∈ Finset.Icc 2 N, (p ^ k : ℝ)⁻¹ =
        (((p : ℝ)⁻¹) ^ 2 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) := by
    simpa only [← Finset.Ico_succ_right_eq_Icc, inv_pow, Nat.succ_eq_add_one,
      Nat.succ_eq_succ] using
      (geom_sum_Ico' (x := (p : ℝ)⁻¹)
        (by simpa using (inv_ne_one.mpr hp1.ne'))
        (Nat.succ_le_succ hk))
  have hdiff :
      |(∑ k ∈ Finset.Icc 2 N, (p ^ k : ℝ)⁻¹) - (((p - 1) * p : ℝ)⁻¹)| =
        ((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1) := by
    rw [hgeom]
    have hpne1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hstep :
        (((p : ℝ)⁻¹) ^ 2 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) -
            (((p - 1) * p : ℝ)⁻¹) =
          -(((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1)) := by
      field_simp [hp0'.ne', hpne1, pow_ne_zero N hp0'.ne', pow_ne_zero (N + 1) hp0'.ne']
      have haux : (p : ℝ) ^ 2 * (p : ℝ) ^ N * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ N = p := by
        rw [inv_pow]
        field_simp [hp0'.ne', pow_ne_zero N hp0'.ne']
      have hrewrite :
          (1 - (p : ℝ) ^ 2 * (1 / (p : ℝ)) ^ (N + 1) - 1) * (p : ℝ) ^ N =
            -((p : ℝ) ^ 2 * (p : ℝ) ^ N * (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ N) := by
        ring_nf
      rw [hrewrite, haux]
    rw [hstep, abs_neg, abs_of_nonneg]
    exact div_nonneg (inv_nonneg.2 (pow_nonneg hp0'.le _)) (sub_nonneg.2 hp1.le)
  have hdiff' :
      |(∑ k ∈ Finset.Icc 2 ⌊log x / Real.log p⌋₊, (↑(p ^ k) : ℝ)⁻¹) -
          (((p - 1) * p : ℝ)⁻¹)| =
        ((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1) := by
    simpa [N, Nat.cast_pow] using hdiff
  rw [hdiff']
  have hratio :
      ((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1) ≤ 2 * ((p : ℝ) ^ (N + 1))⁻¹ := by
    have hpne1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have hstep :
        ((p : ℝ) ^ N)⁻¹ / ((p : ℝ) - 1) =
          ((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) ^ (N + 1))⁻¹ := by
      field_simp [hp0'.ne', hpne1, pow_ne_zero N hp0'.ne', pow_ne_zero (N + 1) hp0'.ne']
      ring_nf
    rw [hstep]
    have hp_ratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      have hp_sub : 0 < (p : ℝ) - 1 := sub_pos_of_lt hp1
      rw [div_le_iff₀ hp_sub]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
      nlinarith
    exact mul_le_mul_of_nonneg_right hp_ratio (inv_nonneg.2 (pow_nonneg hp0'.le _))
  have hxp : x < (p : ℝ) ^ (N + 1) := by
    have hlogb : Real.logb p x < (N + 1 : ℝ) := by
      dsimp [N]
      simpa [Real.log_div_log] using Nat.lt_floor_add_one (log x / Real.log p)
    have hxpow : x < (p : ℝ) ^ ((N + 1 : ℕ) : ℝ) := by
      convert (Real.logb_lt_iff_lt_rpow hp1 hx).1 hlogb using 1
      norm_num
    rwa [Real.rpow_natCast] at hxpow
  have hinv : ((p : ℝ) ^ (N + 1))⁻¹ ≤ x⁻¹ := by
    simpa [one_div] using (one_div_le_one_div_of_le hx hxp.le)
  exact hratio.trans (mul_le_mul_of_nonneg_left hinv (by positivity))

lemma is_O_reciprocal_difference : ∃ c,
  Asymptotics.IsBigO atTop
    (fun x : ℝ ↦
      (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (q : ℝ)⁻¹) -
        prime_summatory (fun p ↦ (p : ℝ)⁻¹) 1 x - c)
    (fun x ↦ (log x)⁻¹) := by
  obtain ⟨c, hc⟩ := intermediate_bound
  refine ⟨c, ?_⟩
  have hc' : Asymptotics.IsBigO atTop
      (fun x ↦ prime_summatory (fun p ↦ ((p - 1) * p : ℝ)⁻¹) 1 x - c)
      (fun x ↦ (log x)⁻¹) := by
    refine hc.trans (isLittleO_log_id_atTop.isBigO.inv_rev ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx i using ((Real.log_pos hx).ne' i).elim
  refine Asymptotics.IsBigO.triangle ?_ hc'
  have haux0 : Asymptotics.IsBigO atTop (fun x : ℝ ↦ (π ⌊x⌋₊ : ℝ) * x⁻¹)
      (fun x ↦ (log x)⁻¹) := by
    refine (is_O_prime_counting_div_log.mul (isBigO_refl _ _)).congr' Filter.EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hx.ne', one_mul]
  have haux : Asymptotics.IsBigO atTop (fun x ↦ (π ⌊x⌋₊ * (2 * x⁻¹) : ℝ))
      (fun x ↦ (log x)⁻¹) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (haux0.const_mul_left 2)
  have hbound :
      Asymptotics.IsBigO atTop
        (fun x : ℝ ↦
          (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (q : ℝ)⁻¹) -
            prime_summatory (fun p ↦ (p : ℝ)⁻¹) 1 x -
            prime_summatory (fun p ↦ ((p - 1) * p : ℝ)⁻¹) 1 x)
        (fun x ↦ (π ⌊x⌋₊ * (2 * x⁻¹) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [one_mul, norm_eq_abs, norm_eq_abs]
    have hcard :
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * x⁻¹) =
          (π ⌊x⌋₊ : ℝ) * (2 * x⁻¹) := by
      have hcard' :
          ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * x⁻¹) =
            (π ⌊x⌋₊) • (2 * x⁻¹) := by
        rw [Finset.sum_const, prime_counting_eq_card_primes]
      calc
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (2 * x⁻¹) =
            (π ⌊x⌋₊) • (2 * x⁻¹) := hcard'
        _ = (π ⌊x⌋₊ : ℝ) * (2 * x⁻¹) := by
          exact nsmul_eq_mul (π ⌊x⌋₊) (2 * x⁻¹)
    exact (is_O_reciprocal_difference_aux).trans (le_trans (le_of_eq hcard) (le_abs_self _))
  exact hbound.trans haux

lemma prime_power_reciprocal : ∃ b,
  Asymptotics.IsBigO atTop
    (fun x : ℝ ↦
      (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimePow, (q : ℝ)⁻¹) - (log (log x) + b))
    (fun x ↦ (log x)⁻¹) := by
  obtain ⟨c, hc⟩ := is_O_reciprocal_difference
  refine ⟨meissel_mertens + c, ?_⟩
  exact (hc.add prime_reciprocal).congr_left fun x ↦ by ring_nf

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

theorem tendsto_mul_add_div_pow_log_at_top (b c : ℝ) (n : ℕ) (hb : 0 < b) :
    Tendsto (fun x : ℝ => (b * x + c) / log x ^ n) atTop atTop :=
  ((tendsto_mul_exp_add_div_pow_atTop b c n hb).comp tendsto_log_atTop).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [Real.exp_log hx]

section

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]

theorem sum_bUnion_le_sum_of_nonneg {f : ℕ → M} {s : Finset ℕ} {t : ℕ → Finset ℕ}
    (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    (s.biUnion t).sum f ≤ ∑ x ∈ s, ∑ i ∈ t x, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert n s hns hs =>
      have hunion :
          (insert n s).biUnion t = s.biUnion t ∪ (t n \ s.biUnion t) := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
          rcases Finset.mem_insert.mp hm with rfl | hm
          · by_cases hxs : x ∈ s.biUnion t
            · exact Finset.mem_union.mpr <| Or.inl hxs
            · exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_sdiff.mpr ⟨hxm, hxs⟩
          · exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_biUnion.mpr ⟨m, hm, hxm⟩
        · intro hx
          rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
            exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_insert_of_mem hm, hxm⟩
          · exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_insert_self n s, (Finset.mem_sdiff.mp hx).1⟩
      have hf' : ∀ x ∈ s.biUnion t, 0 ≤ f x := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
        exact hf x <| Finset.mem_biUnion.mpr ⟨m, Finset.mem_insert_of_mem hm, hxm⟩
      rw [hunion, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_insert hns, add_comm]
      have htail :
          Finset.sum (t n \ s.biUnion t) f ≤ Finset.sum (t n) f := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
        intro x hx _
        exact hf x <| Finset.mem_biUnion.mpr ⟨n, Finset.mem_insert_self n s, hx⟩
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add (hs hf') htail

end

/-!
Compatibility declarations from the remainder of `src/aux_lemmas.lean`.

Theorems already available directly from Mathlib, such as `sum_pow`, `sum_pow'`, and
`sum_add_sum`, are not duplicated here.
-/

end

end UnitFractions

/-! ### Upstream module `UnitFractions/Fourier.lean` -/

namespace UnitFractions

open _root_.Real _root_.Finset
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

/-- Lean 3 used a local notation `[A]` for `A.lcm id`; we use an explicit alias in Lean 4. -/
abbrev lcmA (A : Finset ℕ) : ℕ := A.lcm id

lemma lcm_ne_zero_of_zero_not_mem {A : Finset ℕ} (hA : 0 ∉ A) : A.lcm id ≠ 0 := by
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨x, hx, hx0⟩
  subst hx0
  exact hA hx

lemma Finset.sup_eq_mem {α β : Type*} {s : Finset α} (f : α → β)
    [LinearOrder β] [OrderBot β] (hs : s.Nonempty) :
    ∃ x ∈ s, s.sup f = f x := by
  classical
  refine Finset.induction_on s ?_ ?_ hs
  · intro hs
    cases hs.ne_empty rfl
  · intro a s ha ih hs
    by_cases hs' : s.Nonempty
    · rcases ih hs' with ⟨x, hx, hsup⟩
      by_cases hax : f a ≤ f x
      · refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
        rw [Finset.sup_insert, hsup, sup_eq_right.2 hax]
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        rw [Finset.sup_insert, hsup, sup_eq_left.2 (le_of_not_ge hax)]
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      rw [hs0]
      refine ⟨a, by simp, ?_⟩
      simp

/-- Lemma 4.9. -/
lemma cos_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    |cos (π * x)| ≤ exp (-(2 * x ^ 2)) := by
  have hcos_nonneg : 0 ≤ cos (π * x) := by
    refine Real.cos_nonneg_of_mem_Icc ?_
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [hx', Real.pi_pos]
  rw [abs_of_nonneg hcos_nonneg]
  have hπx : |π * x| ≤ π := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hx)]
    nlinarith [hx', Real.pi_pos]
  have hcos :
      cos (π * x) ≤ 1 - 2 * x ^ 2 := by
    calc
      cos (π * x) ≤ 1 - 2 / π ^ 2 * (π * x) ^ 2 := Real.cos_le_one_sub_mul_cos_sq hπx
      _ = 1 - 2 * x ^ 2 := by
        field_simp [pow_two, Real.pi_ne_zero]
  have hexp : 1 - 2 * x ^ 2 ≤ exp (-(2 * x ^ 2)) := by
    simpa using Real.one_sub_le_exp_neg (2 * x ^ 2)
  exact hcos.trans hexp

lemma cos_bound_abs {x : ℝ} (hx' : |x| ≤ 1 / 2) :
    |cos (π * x)| ≤ exp (-(2 * x ^ 2)) := by
  rcases le_or_gt 0 x with hx | hx
  · exact cos_bound hx (by simpa [abs_of_nonneg hx] using hx')
  · have hxneg : 0 ≤ -x := by linarith
    have hxneg' : -x ≤ 1 / 2 := by
      have hxabs : |-x| ≤ 1 / 2 := by simpa [abs_neg] using hx'
      simpa [abs_of_nonneg hxneg] using hxabs
    have h := cos_bound hxneg hxneg'
    simpa [neg_mul, Real.cos_neg, pow_two] using h

lemma sum_powerset_prod {ι : Type*} (I : Finset ι) (x : ι → ℂ) :
    I.powerset.sum (fun J => J.prod x) = I.prod (fun i => 1 + x i) := by
  simpa using (Finset.prod_one_add (s := I) (f := x)).symm

lemma lcm_Q {A : Finset ℕ} (hA : 0 ∉ A) : lcmA (ppowers_in_set A) = lcmA A := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd_iff.2 ?_
    intro i hi
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff i).1 (mem_ppowers_in_set.1 hi).1
    rw [mem_ppowers_in_set' hp hk.ne'] at hi
    obtain ⟨n, hn, rfl⟩ := hi
    exact (Nat.ordProj_dvd _ _).trans (Finset.dvd_lcm hn)
  · refine Finset.lcm_dvd_iff.2 ?_
    intro n hn
    have hn' : n ≠ 0 := ne_of_mem_of_not_mem hn hA
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    have hpow : p ^ n.factorization p ∣ lcmA (ppowers_in_set A) := by
      by_cases hnp : n.factorization p = 0
      · simp [hnp]
      · apply Finset.dvd_lcm
        rw [mem_ppowers_in_set' hp hnp]
        exact ⟨n, hn, rfl⟩
    by_cases hk : k = 0
    · simp [hk]
    · exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hn').1 hpk)).trans hpow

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

/-- The exact prime-power parts of `n`.  For example, the parts of
`12 = 2^2 * 3` are `4` and `3`, rather than `2`, `4`, and `3`. -/
def primePowerParts (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun q ↦ IsPrimePow q ∧ Nat.Coprime q (n / q)

/-- Martin's `P*(n)`, with the harmless convention `P*(0) = P*(1) = 0`. -/
def largestPrimePowerPart (n : ℕ) : ℕ :=
  (primePowerParts n).sup id

/-- A natural-number formulation of smoothness in terms of exact prime-power
parts. -/
def PrimePowerSmooth (y n : ℕ) : Prop :=
  ∀ q ∈ primePowerParts n, q ≤ y

/-- The finite set of prime powers in `[2,y]`. -/
def primePowersUpTo (y : ℕ) : Finset ℕ :=
  (Icc 2 y).filter IsPrimePow

/-- Martin's prime-power counting function `π*(y)`. -/
def piStar (y : ℕ) : ℕ :=
  (primePowersUpTo y).card

/-- `lcm(1,2,...,y)`. -/
def initialLcm (y : ℕ) : ℕ :=
  (Icc 1 y).lcm id

lemma mem_primePowerParts {n q : ℕ} (hn : n ≠ 0) :
    q ∈ primePowerParts n ↔
      IsPrimePow q ∧ q ∣ n ∧ Nat.Coprime q (n / q) := by
  simp [primePowerParts, Nat.mem_divisors, hn, and_left_comm]

lemma primePowerParts_eq_ppowers_in_singleton (n : ℕ) :
    primePowerParts n = UnitFractions.ppowers_in_set {n} := by
  ext q
  by_cases hn : n = 0
  · subst n
    have hzero : UnitFractions.ppowers_in_set ({0} : Finset ℕ) = ∅ := by
      simpa using UnitFractions.ppowers_in_set_insert_zero (∅ : Finset ℕ)
    rw [hzero]
    simp [primePowerParts]
  · constructor
    · intro hq
      rcases (mem_primePowerParts hn).mp hq with ⟨hqpp, hqdiv, hqcop⟩
      rw [UnitFractions.mem_ppowers_in_set]
      refine ⟨hqpp, ⟨n, ?_⟩⟩
      exact (UnitFractions.mem_local_part n).mpr ⟨by simp, hqdiv, hqcop⟩
    · intro hq
      rcases UnitFractions.mem_ppowers_in_set.mp hq with ⟨hqpp, ⟨m, hm⟩⟩
      rcases (UnitFractions.mem_local_part m).mp hm with ⟨hm, hqdiv, hqcop⟩
      simp only [Finset.mem_singleton] at hm
      subst m
      exact (mem_primePowerParts hn).mpr ⟨hqpp, hqdiv, hqcop⟩

lemma primePowerParts_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (primePowerParts n).Nonempty := by
  rw [primePowerParts_eq_ppowers_in_singleton]
  exact UnitFractions.ppowers_in_set_nonempty ⟨n, by simp, hn⟩

lemma primePowerParts_empty_iff {n : ℕ} :
    primePowerParts n = ∅ ↔ n < 2 := by
  constructor
  · intro h
    by_contra hn
    exact (primePowerParts_nonempty (Nat.le_of_not_gt hn)).ne_empty h
  · intro hn
    interval_cases n <;> simp [primePowerParts, not_isPrimePow_one]

lemma le_largestPrimePowerPart {n q : ℕ} (hq : q ∈ primePowerParts n) :
    q ≤ largestPrimePowerPart n := by
  exact Finset.le_sup (f := id) hq

lemma largestPrimePowerPart_le_iff {n y : ℕ} :
    largestPrimePowerPart n ≤ y ↔ PrimePowerSmooth y n := by
  simp [largestPrimePowerPart, PrimePowerSmooth, Finset.sup_le_iff]

lemma largestPrimePowerPart_mem {n : ℕ} (hn : 2 ≤ n) :
    largestPrimePowerPart n ∈ primePowerParts n := by
  have hs : (primePowerParts n).sup id ∈ id '' (primePowerParts n : Set ℕ) :=
    Finset.sup_mem_of_nonempty (f := id) (primePowerParts_nonempty hn)
  rcases hs with ⟨q, hq, hqeq⟩
  simpa [largestPrimePowerPart] using hqeq ▸ hq

lemma largestPrimePowerPart_spec {n : ℕ} (hn : 2 ≤ n) :
    IsPrimePow (largestPrimePowerPart n) ∧
      largestPrimePowerPart n ∣ n ∧
      Nat.Coprime (largestPrimePowerPart n) (n / largestPrimePowerPart n) := by
  exact (mem_primePowerParts (by omega)).mp (largestPrimePowerPart_mem hn)

lemma largestPrimePowerPart_le {n : ℕ} : largestPrimePowerPart n ≤ n := by
  rw [largestPrimePowerPart_le_iff]
  intro q hq
  by_cases hn : n = 0
  · subst n
    simp [primePowerParts] at hq
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((mem_primePowerParts hn).mp hq).2.1

@[simp] lemma mem_primePowersUpTo {y q : ℕ} :
    q ∈ primePowersUpTo y ↔ IsPrimePow q ∧ q ≤ y := by
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hqIcc, hqpp⟩
    exact ⟨hqpp, (Finset.mem_Icc.mp hqIcc).2⟩
  · rintro ⟨hqpp, hqy⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hqpp.one_lt, hqy⟩, hqpp⟩

lemma primePowersUpTo_mono : Monotone primePowersUpTo := by
  intro x y hxy q hq
  rw [mem_primePowersUpTo] at hq ⊢
  exact ⟨hq.1, hq.2.trans hxy⟩

lemma piStar_mono : Monotone piStar := by
  intro x y hxy
  exact Finset.card_le_card (primePowersUpTo_mono hxy)

lemma piStar_le (y : ℕ) : piStar y ≤ y := by
  calc
    piStar y ≤ (Icc 2 y).card := by
      exact Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ y := by simp

lemma den_eq_one_iff_primePowerParts_empty (r : ℚ) :
    r.den = 1 ↔ primePowerParts r.den = ∅ := by
  rw [primePowerParts_empty_iff]
  have := r.den_pos
  omega

/-- If no exact prime-power part remains, the reduced rational is an integer. -/
lemma isInt_of_primePowerParts_empty {r : ℚ}
    (h : primePowerParts r.den = ∅) : ∃ z : ℤ, r = z := by
  have hden : r.den = 1 := (den_eq_one_iff_primePowerParts_empty r).2 h
  exact ⟨r.num, (Rat.den_eq_one_iff r).mp hden |>.symm⟩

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

open _root_.Filter _root_.Finset _root_.Real
open scoped BigOperators _root_.Topology

noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos285.PrimePowers

/-- Prime powers in the half-open interval `(y,x]`. -/
def largePrimePowers (x y : ℕ) : Finset ℕ :=
  (Icc (y + 1) x).filter IsPrimePow

/-- Integers in `[L,x]` whose largest exact prime-power part is larger than `y`. -/
def roughNumbersIn (L x y : ℕ) : Finset ℕ :=
  (Icc L x).filter fun n ↦ y < largestPrimePowerPart n

/-- Multiples of `q` in `[1,x]`. -/
def multiplesUpTo (x q : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n ↦ q ∣ n

/-- Reciprocal mass of the prime powers in `(y,x]`. -/
def primePowerReciprocalTail (x y : ℕ) : ℝ :=
  ∑ q ∈ largePrimePowers x y, (q : ℝ)⁻¹

/-- Reciprocal mass of a finite set of natural numbers. -/
def reciprocalMass (A : Finset ℕ) : ℝ :=
  ∑ n ∈ A, (n : ℝ)⁻¹

/-- The prime-power Mertens summatory function. -/
def primePowerReciprocalUpTo (x : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 x).filter IsPrimePow, (q : ℝ)⁻¹

/-- Martin's standard logarithmic cutoff, rounded down to a natural number. -/
def logPowerCutoff (A x : ℕ) : ℕ :=
  ⌊(x : ℝ) / Real.log (x : ℝ) ^ A⌋₊

@[simp] lemma mem_largePrimePowers {x y q : ℕ} :
    q ∈ largePrimePowers x y ↔ y < q ∧ q ≤ x ∧ IsPrimePow q := by
  simp only [largePrimePowers, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hyq, hqx⟩, hq⟩
    exact ⟨Nat.lt_of_succ_le hyq, hqx, hq⟩
  · rintro ⟨hyq, hqx, hq⟩
    exact ⟨⟨hyq, hqx⟩, hq⟩

@[simp] lemma mem_roughNumbersIn {L x y n : ℕ} :
    n ∈ roughNumbersIn L x y ↔ L ≤ n ∧ n ≤ x ∧ y < largestPrimePowerPart n := by
  simp [roughNumbersIn, and_assoc]

@[simp] lemma mem_multiplesUpTo {x q n : ℕ} :
    n ∈ multiplesUpTo x q ↔ 1 ≤ n ∧ n ≤ x ∧ q ∣ n := by
  simp [multiplesUpTo, and_assoc]

lemma reciprocalMass_nonneg (A : Finset ℕ) : 0 ≤ reciprocalMass A := by
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

lemma primePowerReciprocalTail_nonneg (x y : ℕ) :
    0 ≤ primePowerReciprocalTail x y := by
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Every rough integer is covered by the multiples of its largest exact
prime-power part. -/
lemma roughNumbersIn_subset_biUnion (L x y : ℕ) :
    roughNumbersIn L x y ⊆
      (largePrimePowers x y).biUnion (multiplesUpTo x) := by
  intro n hn
  rw [mem_roughNumbersIn] at hn
  have hn2 : 2 ≤ n := by
    by_contra h
    have hnlt : n < 2 := Nat.lt_of_not_ge h
    have hempty : primePowerParts n = ∅ := primePowerParts_empty_iff.mpr hnlt
    have hz : largestPrimePowerPart n = 0 := by
      simp [largestPrimePowerPart, hempty]
    omega
  let q := largestPrimePowerPart n
  have hqmem : q ∈ primePowerParts n := largestPrimePowerPart_mem hn2
  have hqspec := (mem_primePowerParts (by omega : n ≠ 0)).mp hqmem
  rw [Finset.mem_biUnion]
  refine ⟨q, ?_, ?_⟩
  · rw [mem_largePrimePowers]
    exact ⟨hn.2.2, largestPrimePowerPart_le.trans hn.2.1, hqspec.1⟩
  · rw [mem_multiplesUpTo]
    exact ⟨by omega, hn.2.1, hqspec.2.1⟩

/-- The tail is the difference of the two prime-power Mertens sums. -/
lemma primePowerReciprocalTail_eq_sub {x y : ℕ} (hyx : y ≤ x) :
    primePowerReciprocalTail x y =
      primePowerReciprocalUpTo x - primePowerReciprocalUpTo y := by
  let A := (Icc 1 x).filter IsPrimePow
  let B := (Icc 1 y).filter IsPrimePow
  have hBA : B ⊆ A := by
    intro q hq
    simp only [B, A, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans hyx⟩, hq.2⟩
  change (∑ q ∈ largePrimePowers x y, (q : ℝ)⁻¹) =
    (∑ q ∈ A, (q : ℝ)⁻¹) - ∑ q ∈ B, (q : ℝ)⁻¹
  rw [← Finset.sum_sdiff hBA]
  rw [add_sub_cancel_right]
  apply Finset.sum_congr
  · ext q
    simp only [largePrimePowers, A, B, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hyq, hqx⟩, hqpp⟩
      refine ⟨⟨⟨hqpp.one_lt.le, hqx⟩, hqpp⟩, ?_⟩
      intro hqy
      omega
    · rintro ⟨⟨⟨hq1, hqx⟩, hqpp⟩, hnot⟩
      refine ⟨⟨?_, hqx⟩, hqpp⟩
      by_contra hyq
      apply hnot
      exact ⟨⟨hq1, Nat.le_of_not_gt hyq⟩, hqpp⟩
  · intro q hq
    rfl

/-- The error term in the prime-power Mertens formula tends to zero along the
natural numbers. -/
lemma exists_primePowerReciprocalUpTo_error_tendsto_zero :
    ∃ b : ℝ,
      Tendsto
        (fun x : ℕ ↦
          primePowerReciprocalUpTo x - (Real.log (Real.log (x : ℝ)) + b))
        atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := prime_power_reciprocal
  refine ⟨b, ?_⟩
  have hb' := hb.comp_tendsto tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun x : ℕ ↦ (Real.log (x : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_coe_at_top
  have hzero := hb'.trans_tendsto hinv
  simpa [Function.comp_def, primePowerReciprocalUpTo, Nat.floor_natCast] using hzero

/-! ## The cutoff `x / log(x)^A` -/

lemma logPowerScale_tendsto_atTop (A : ℕ) :
    Tendsto (fun x : ℕ ↦ (x : ℝ) / Real.log (x : ℝ) ^ A) atTop atTop := by
  have h := (UnitFractions.tendsto_mul_add_div_pow_log_at_top
    (1 : ℝ) 0 A zero_lt_one).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

lemma logPowerCutoff_tendsto_atTop (A : ℕ) :
    Tendsto (logPowerCutoff A) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (logPowerScale_tendsto_atTop A)

lemma logPowerCutoff_eventually_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, logPowerCutoff A x ≤ x := by
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ))]
      with x hx
  have hden : (1 : ℝ) ≤ Real.log (x : ℝ) ^ A := one_le_pow₀ hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hscale0 : 0 ≤ (x : ℝ) / Real.log (x : ℝ) ^ A :=
    div_nonneg hx0 (zero_le_one.trans hden)
  have hfloor : (logPowerCutoff A x : ℝ) ≤
      (x : ℝ) / Real.log (x : ℝ) ^ A := by
    exact Nat.floor_le hscale0
  have hscale : (x : ℝ) / Real.log (x : ℝ) ^ A ≤ x :=
    div_le_self hx0 hden
  exact_mod_cast hfloor.trans hscale

lemma loglog_div_log_tendsto_zero :
    Tendsto
      (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_log_coe_at_top
  simpa [id, Function.comp_def] using h

lemma logPowerCutoff_ratio_tendsto_one (A : ℕ) :
    Tendsto
      (fun x : ℕ ↦
        (logPowerCutoff A x : ℝ) /
          ((x : ℝ) / Real.log (x : ℝ) ^ A))
      atTop (𝓝 1) := by
  exact tendsto_nat_floor_div_atTop.comp (logPowerScale_tendsto_atTop A)

/-! ## A quantitative logarithmic-cutoff estimate -/

/-- The inverse square root of the natural logarithm tends to zero. -/
lemma inv_sqrt_log_tendsto_zero :
    Tendsto (fun x : ℕ ↦ (Real.sqrt (Real.log (x : ℝ)))⁻¹)
      atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_log_coe_at_top)

/-- `log log x` is negligible compared with `sqrt (log x)`. -/
lemma loglog_div_sqrt_log_tendsto_zero :
    Tendsto
      (fun x : ℕ ↦ Real.log (Real.log (x : ℝ)) /
        Real.sqrt (Real.log (x : ℝ))) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_log_coe_at_top
  simpa [Function.comp_def, Real.sqrt_eq_rpow] using h

/-- The logarithm of `floor (x / log(x)^A)` is eventually at least half of
`log x`.  The fixed factor `1/2` absorbs the floor, while
`A * log log x = o(log x)`. -/
lemma logPowerCutoff_eventually_log_half_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      Real.log (x : ℝ) / 2 ≤
        Real.log (logPowerCutoff A x : ℝ) := by
  have hinvlog : Tendsto (fun x : ℕ ↦ (Real.log (x : ℝ))⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_coe_at_top
  have hsmall : Tendsto
      (fun x : ℕ ↦
        (A : ℝ) *
            (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
          Real.log 2 * (Real.log (x : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using
      (loglog_div_log_tendsto_zero.const_mul (A : ℝ)).add
        (hinvlog.const_mul (Real.log 2))
  have hratio := logPowerCutoff_ratio_tendsto_one A
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (1 : ℝ)),
      hsmall.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hratio.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with x hlog hsmallx hratiox
  have hxpos : (0 : ℝ) < x := by
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    exact zero_lt_one.trans ((Real.log_pos_iff hx0).mp (zero_lt_one.trans hlog))
  have hlogpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans hlog
  have hpowpos : 0 < Real.log (x : ℝ) ^ A := pow_pos hlogpos A
  have hscale : 0 < (x : ℝ) / Real.log (x : ℝ) ^ A :=
    div_pos hxpos hpowpos
  have hcutoffLower :
      (1 / 2 : ℝ) * ((x : ℝ) / Real.log (x : ℝ) ^ A) <
        (logPowerCutoff A x : ℝ) := by
    rwa [lt_div_iff₀ hscale] at hratiox
  have hlogLower := Real.log_le_log
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hscale) hcutoffLower.le
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hcutoffLogLower :
      Real.log (x : ℝ) - (A : ℝ) * Real.log (Real.log (x : ℝ)) -
          Real.log 2 ≤ Real.log (logPowerCutoff A x : ℝ) := by
    rw [Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) hscale.ne',
      Real.log_div hxpos.ne' (pow_ne_zero A hlogpos.ne'), Real.log_pow,
      hloghalf] at hlogLower
    linarith
  have hsmallx' :
      (A : ℝ) * Real.log (Real.log (x : ℝ)) + Real.log 2 <
        Real.log (x : ℝ) / 2 := by
    have heq : (A : ℝ) *
          (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
          Real.log 2 * (Real.log (x : ℝ))⁻¹ =
        ((A : ℝ) * Real.log (Real.log (x : ℝ)) + Real.log 2) /
          Real.log (x : ℝ) := by field_simp
    rw [heq, div_lt_iff₀ hlogpos] at hsmallx
    nlinarith
  linarith

/-- Quantitative lower expansion for the logarithm of the cutoff. -/
lemma logPowerCutoff_eventually_log_sub_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      Real.log (x : ℝ) -
          (A : ℝ) * Real.log (Real.log (x : ℝ)) - Real.log 2 ≤
        Real.log (logPowerCutoff A x : ℝ) := by
  have hratio := logPowerCutoff_ratio_tendsto_one A
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hratio.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with x hlog hratiox
  have hxpos : (0 : ℝ) < x := by
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    exact zero_lt_one.trans ((Real.log_pos_iff hx0).mp hlog)
  have hpowpos : 0 < Real.log (x : ℝ) ^ A := pow_pos hlog A
  have hscale : 0 < (x : ℝ) / Real.log (x : ℝ) ^ A :=
    div_pos hxpos hpowpos
  have hcutoffLower :
      (1 / 2 : ℝ) * ((x : ℝ) / Real.log (x : ℝ) ^ A) <
        (logPowerCutoff A x : ℝ) := by
    rwa [lt_div_iff₀ hscale] at hratiox
  have hlogLower := Real.log_le_log
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hscale) hcutoffLower.le
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) hscale.ne',
    Real.log_div hxpos.ne' (pow_ne_zero A hlog.ne'), Real.log_pow,
    hloghalf] at hlogLower
  linarith

/-- The main logarithmic difference in the prime-power Mertens formula is
`o(1 / sqrt(log x))` for a fixed logarithmic-power cutoff. -/
lemma logPowerCutoff_loglog_sub_mul_sqrt_tendsto_zero (A : ℕ) :
    Tendsto
      (fun x : ℕ ↦
        (Real.log (Real.log (x : ℝ)) -
            Real.log (Real.log (logPowerCutoff A x : ℝ))) *
          Real.sqrt (Real.log (x : ℝ)))
      atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun x : ℕ ↦
        2 * (A : ℝ) *
            (Real.log (Real.log (x : ℝ)) /
              Real.sqrt (Real.log (x : ℝ))) +
          2 * Real.log 2 * (Real.sqrt (Real.log (x : ℝ)))⁻¹)
      atTop (𝓝 0) := by
    simpa [mul_assoc] using
      (loglog_div_sqrt_log_tendsto_zero.const_mul (2 * (A : ℝ))).add
        (inv_sqrt_log_tendsto_zero.const_mul (2 * Real.log 2))
  apply squeeze_zero'
  · filter_upwards
      [logPowerCutoff_eventually_le A,
        logPowerCutoff_eventually_log_half_le A,
        (logPowerCutoff_tendsto_atTop A).eventually (eventually_ge_atTop 1),
        tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
        with x hcutle hhalf hcutone hlog
    have hcutpos : (0 : ℝ) < logPowerCutoff A x := by exact_mod_cast hcutone
    have hcutlogle : Real.log (logPowerCutoff A x : ℝ) ≤
        Real.log (x : ℝ) := by
      exact Real.log_le_log hcutpos (by exact_mod_cast hcutle)
    have hcutlogpos : 0 < Real.log (logPowerCutoff A x : ℝ) :=
      (half_pos hlog).trans_le hhalf
    have hloglogle :
        Real.log (Real.log (logPowerCutoff A x : ℝ)) ≤
          Real.log (Real.log (x : ℝ)) :=
      Real.log_le_log hcutlogpos hcutlogle
    exact mul_nonneg (sub_nonneg.mpr hloglogle)
      (Real.sqrt_nonneg _)
  · filter_upwards
      [logPowerCutoff_eventually_le A,
        logPowerCutoff_eventually_log_half_le A,
        logPowerCutoff_eventually_log_sub_le A,
        (logPowerCutoff_tendsto_atTop A).eventually (eventually_ge_atTop 1),
        tendsto_log_coe_at_top.eventually (eventually_gt_atTop (1 : ℝ))]
        with x hcutle hhalf hlower hcutone hlog
    let X : ℝ := Real.log (x : ℝ)
    let Y : ℝ := Real.log (logPowerCutoff A x : ℝ)
    let D : ℝ := (A : ℝ) * Real.log X + Real.log 2
    have hX : 0 < X := zero_lt_one.trans hlog
    have hlogX : 0 < Real.log X := Real.log_pos hlog
    have hYhalf : X / 2 ≤ Y := by simpa [X, Y] using hhalf
    have hY : 0 < Y := (half_pos hX).trans_le hYhalf
    have hcutpos : (0 : ℝ) < logPowerCutoff A x := by exact_mod_cast hcutone
    have hYX : Y ≤ X := by
      dsimp [X, Y]
      exact Real.log_le_log hcutpos (by exact_mod_cast hcutle)
    have hdiff : X - Y ≤ D := by
      dsimp [X, Y, D] at hlower ⊢
      linarith
    have hD : 0 ≤ D := by
      dsimp [D]
      positivity
    have hlogratio : Real.log X - Real.log Y ≤ 2 * D / X := by
      rw [← Real.log_div hX.ne' hY.ne']
      calc
        Real.log (X / Y) ≤ X / Y - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hX hY)
        _ = (X - Y) / Y := by field_simp
        _ ≤ D / Y := div_le_div_of_nonneg_right hdiff hY.le
        _ ≤ D / (X / 2) :=
          div_le_div_of_nonneg_left hD (half_pos hX) hYhalf
        _ = 2 * D / X := by field_simp
    have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
    calc
      (Real.log (Real.log (x : ℝ)) -
            Real.log (Real.log (logPowerCutoff A x : ℝ))) *
          Real.sqrt (Real.log (x : ℝ)) =
          (Real.log X - Real.log Y) * Real.sqrt X := by rfl
      _ ≤ (2 * D / X) * Real.sqrt X :=
        mul_le_mul_of_nonneg_right hlogratio (Real.sqrt_nonneg X)
      _ = 2 * (A : ℝ) * (Real.log X / Real.sqrt X) +
          2 * Real.log 2 * (Real.sqrt X)⁻¹ := by
        dsimp [D]
        field_simp [hsqrt.ne', hX.ne']
        rw [Real.sq_sqrt hX.le]
  · exact hupper

/-- Quantitative prime-power Mertens tail.  For every fixed logarithmic-power
cutoff, the reciprocal tail is `o(1 / sqrt(log x))`. -/
lemma primePowerReciprocalTail_logPowerCutoff_mul_sqrt_tendsto_zero
    (A : ℕ) :
    Tendsto
      (fun x : ℕ ↦
        primePowerReciprocalTail x (logPowerCutoff A x) *
          Real.sqrt (Real.log (x : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := prime_power_reciprocal
  obtain ⟨c, hc, hcbound⟩ := hb.exists_pos
  have hboundX := tendsto_natCast_atTop_atTop.eventually hcbound.bound
  have hboundY :=
    (tendsto_natCast_atTop_atTop.comp (logPowerCutoff_tendsto_atTop A)).eventually
      hcbound.bound
  have hmain := logPowerCutoff_loglog_sub_mul_sqrt_tendsto_zero A
  have hupper : Tendsto
      (fun x : ℕ ↦
        (Real.log (Real.log (x : ℝ)) -
            Real.log (Real.log (logPowerCutoff A x : ℝ))) *
            Real.sqrt (Real.log (x : ℝ)) +
          3 * c * (Real.sqrt (Real.log (x : ℝ)))⁻¹)
      atTop (𝓝 0) := by
    simpa [mul_assoc] using hmain.add
      (inv_sqrt_log_tendsto_zero.const_mul (3 * c))
  apply squeeze_zero' (g := fun x : ℕ ↦
    (Real.log (Real.log (x : ℝ)) -
        Real.log (Real.log (logPowerCutoff A x : ℝ))) *
        Real.sqrt (Real.log (x : ℝ)) +
      3 * c * (Real.sqrt (Real.log (x : ℝ)))⁻¹)
  · filter_upwards with x
    exact mul_nonneg (primePowerReciprocalTail_nonneg _ _)
      (Real.sqrt_nonneg _)
  · filter_upwards
      [logPowerCutoff_eventually_le A,
        logPowerCutoff_eventually_log_half_le A,
        tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
        hboundX, hboundY]
      with x hcutle hhalf hlog hxbound hybound
    let X : ℝ := Real.log (x : ℝ)
    let Y : ℝ := Real.log (logPowerCutoff A x : ℝ)
    let S : ℝ := Real.sqrt X
    let ex : ℝ := primePowerReciprocalUpTo x -
      (Real.log X + b)
    let ey : ℝ := primePowerReciprocalUpTo (logPowerCutoff A x) -
      (Real.log Y + b)
    have hX : 0 < X := by simpa [X] using hlog
    have hYhalf : X / 2 ≤ Y := by simpa [X, Y] using hhalf
    have hY : 0 < Y := (half_pos hX).trans_le hYhalf
    have hS : 0 < S := by simpa [S] using Real.sqrt_pos.2 hX
    have hSsq : S ^ 2 = X := by
      simpa [S] using Real.sq_sqrt hX.le
    have hex : |ex| ≤ c / X := by
      simpa [ex, X, primePowerReciprocalUpTo, Function.comp_def,
        Nat.floor_natCast, norm_inv, Real.norm_eq_abs, abs_of_pos hX,
        div_eq_mul_inv] using hxbound
    have hey : |ey| ≤ c / Y := by
      simpa [ey, Y, primePowerReciprocalUpTo, Function.comp_def,
        Nat.floor_natCast, norm_inv, Real.norm_eq_abs, abs_of_pos hY,
        div_eq_mul_inv] using hybound
    have hexS : |ex| * S ≤ c * S⁻¹ := by
      calc
        |ex| * S ≤ (c / X) * S :=
          mul_le_mul_of_nonneg_right hex hS.le
        _ = c * S⁻¹ := by
          field_simp [hX.ne', hS.ne']
          nlinarith
    have hcY : c / Y ≤ 2 * c / X := by
      calc
        c / Y ≤ c / (X / 2) :=
          div_le_div_of_nonneg_left hc.le (half_pos hX) hYhalf
        _ = 2 * c / X := by field_simp
    have heyS : |ey| * S ≤ 2 * c * S⁻¹ := by
      calc
        |ey| * S ≤ (c / Y) * S :=
          mul_le_mul_of_nonneg_right hey hS.le
        _ ≤ (2 * c / X) * S :=
          mul_le_mul_of_nonneg_right hcY hS.le
        _ = 2 * c * S⁻¹ := by
          field_simp [hX.ne', hS.ne']
          nlinarith
    have herr : (|ex| + |ey|) * S ≤ 3 * c * S⁻¹ := by
      rw [add_mul]
      calc
        |ex| * S + |ey| * S ≤ c * S⁻¹ + 2 * c * S⁻¹ :=
          add_le_add hexS heyS
        _ = 3 * c * S⁻¹ := by ring
    have htail :
        primePowerReciprocalTail x (logPowerCutoff A x) =
          (Real.log X - Real.log Y) + ex - ey := by
      rw [primePowerReciprocalTail_eq_sub hcutle]
      dsimp [ex, ey]
      ring
    rw [htail]
    calc
      ((Real.log X - Real.log Y) + ex - ey) * S ≤
          ((Real.log X - Real.log Y) + |ex| + |ey|) * S := by
        apply mul_le_mul_of_nonneg_right _ hS.le
        linarith [le_abs_self ex, neg_le_abs ey]
      _ = (Real.log X - Real.log Y) * S + (|ex| + |ey|) * S := by ring
      _ ≤ (Real.log X - Real.log Y) * S + 3 * c * S⁻¹ :=
        add_le_add_right herr _
  · exact hupper

/-! ## Square tails for the exact-correction stage -/

/-- The elementary telescoping majorant `1/n^2 <= 1/(n-1)-1/n`. -/
lemma inv_sq_le_inv_pred_sub_inv {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) ^ 2)⁻¹ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpredR : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnsub : (n : ℝ) - 1 ≠ 0 := by nlinarith
  have heq : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ =
      ((n : ℝ) * (n - 1 : ℕ))⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    field_simp [hnR.ne', hpredR.ne', hnsub]
    ring
  rw [heq]
  refine (inv_le_inv₀ (sq_pos_of_pos hnR) (mul_pos hnR hpredR)).2 ?_
  nlinarith [show ((n - 1 : ℕ) : ℝ) ≤ n by exact_mod_cast (by omega : n - 1 ≤ n)]

/-- The finite integer square tail above `L` is at most `1/L`. -/
lemma sum_Icc_inv_sq_le_inv (L X : ℕ) (hL : 1 ≤ L) :
    (∑ n ∈ Icc (L + 1) X, ((n : ℝ) ^ 2)⁻¹) ≤ (L : ℝ)⁻¹ := by
  by_cases hLX : L < X
  · have hrewrite :
        (∑ n ∈ Icc (L + 1) X, ((n : ℝ) ^ 2)⁻¹) =
          ∑ i ∈ range (X - L), ((((L + i + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hsets : Icc (L + 1) X = Ico (L + 1) (X + 1) := by
        ext n
        simp
      rw [hsets, Finset.sum_Ico_eq_sum_range]
      have hlen : X + 1 - (L + 1) = X - L := by omega
      rw [hlen]
      apply Finset.sum_congr rfl
      intro i hi
      congr 3
      omega
    rw [hrewrite]
    calc
      (∑ i ∈ range (X - L), ((((L + i + 1 : ℕ) : ℝ) ^ 2)⁻¹)) ≤
          ∑ i ∈ range (X - L),
            (((L + i : ℕ) : ℝ)⁻¹ - ((L + i + 1 : ℕ) : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa [Nat.add_assoc] using
          (inv_sq_le_inv_pred_sub_inv (n := L + i + 1) (by omega))
      _ = (L : ℝ)⁻¹ - (X : ℝ)⁻¹ := by
        change (range (X - L)).sum (fun i ↦
          (fun j : ℕ ↦ ((L + j : ℕ) : ℝ)⁻¹) i -
            (fun j : ℕ ↦ ((L + j : ℕ) : ℝ)⁻¹) (i + 1)) = _
        rw [Finset.sum_range_sub']
        simp [Nat.add_sub_of_le hLX.le]
      _ ≤ (L : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg X))
  · have hempty : Icc (L + 1) X = ∅ := by
      rw [Finset.Icc_eq_empty]
      omega
    simp [hempty, inv_nonneg.mpr (show (0 : ℝ) ≤ L by positivity)]

/-- Square reciprocal mass of prime powers in `(L,X]`. -/
def primePowerSquareTail (X L : ℕ) : ℝ :=
  ∑ q ∈ largePrimePowers X L, ((q : ℝ) ^ 2)⁻¹

/-- A logarithmically dilated intermediate cutoff. -/
def logDilate (L : ℕ) : ℕ :=
  L * ⌈Real.log (L : ℝ)⌉₊

/-- The small-prime/large-prime transition used by Martin's exact correction. -/
def naturalLogCutoff (y : ℕ) : ℕ :=
  ⌊Real.log (y : ℝ)⌋₊

lemma primePowerSquareTail_nonneg (X L : ℕ) :
    0 ≤ primePowerSquareTail X L := by
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)

/-- Split a square tail at an intermediate point `U`.  Below `U` one gains a
factor `1/L` against the Mertens tail; above `U` the full integer square tail
costs only `1/U`. -/
lemma primePowerSquareTail_le_split (X L U : ℕ) (hL : 1 ≤ L) (hU : 1 ≤ U) :
    primePowerSquareTail X L ≤
      (L : ℝ)⁻¹ * primePowerReciprocalTail U L + (U : ℝ)⁻¹ := by
  let S := largePrimePowers X L
  have hsplit :
      primePowerSquareTail X L =
        ∑ q ∈ S.filter (fun q ↦ q ≤ U), ((q : ℝ) ^ 2)⁻¹ +
          ∑ q ∈ S.filter (fun q ↦ U < q), ((q : ℝ) ^ 2)⁻¹ := by
    change (∑ q ∈ S, ((q : ℝ) ^ 2)⁻¹) = _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun q ↦ q ≤ U)]
    simp only [not_le]
  rw [hsplit]
  apply add_le_add
  · calc
      (∑ q ∈ S.filter (fun q ↦ q ≤ U), ((q : ℝ) ^ 2)⁻¹) ≤
          ∑ q ∈ S.filter (fun q ↦ q ≤ U),
            (L : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro q hq
        have hLq : L ≤ q := by
          rcases Finset.mem_filter.mp hq with ⟨hqS, -⟩
          exact (mem_largePrimePowers.mp hqS).1.le
        have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hL.trans hLq
        rw [show ((q : ℝ) ^ 2)⁻¹ = (q : ℝ)⁻¹ * (q : ℝ)⁻¹ by
          rw [sq, mul_inv]]
        exact mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ hqpos hLpos).2 (by exact_mod_cast hLq))
          (inv_nonneg.mpr hqpos.le)
      _ ≤ ∑ q ∈ largePrimePowers U L,
          (L : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqS, hqU⟩
          rw [mem_largePrimePowers] at hqS ⊢
          exact ⟨hqS.1, hqU, hqS.2.2⟩
        · intro q hq hqnot
          positivity
      _ = (L : ℝ)⁻¹ * primePowerReciprocalTail U L := by
        simp [primePowerReciprocalTail, Finset.mul_sum]
  · calc
      (∑ q ∈ S.filter (fun q ↦ U < q), ((q : ℝ) ^ 2)⁻¹) ≤
          ∑ q ∈ Icc (U + 1) X, ((q : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqS, hUq⟩
          rw [Finset.mem_Icc]
          exact ⟨hUq, (mem_largePrimePowers.mp hqS).2.1⟩
        · intro q hq hqnot
          positivity
      _ ≤ (U : ℝ)⁻¹ := by
        exact sum_Icc_inv_sq_le_inv U X hU

/-- Moving-endpoint form of the prime-power Mertens tail. -/
lemma primePowerReciprocalTail_between_tendsto_zero {L U : ℕ → ℕ}
    (hLU : ∀ᶠ n : ℕ in atTop, L n ≤ U n)
    (hLtop : Tendsto L atTop atTop)
    (hlog : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (U n : ℝ)) -
        Real.log (Real.log (L n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ primePowerReciprocalTail (U n) (L n)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_primePowerReciprocalUpTo_error_tendsto_zero
  have hUtop : Tendsto U atTop atTop := by
    exact tendsto_atTop_mono' atTop hLU hLtop
  have hbL := hb.comp hLtop
  have hbU := hb.comp hUtop
  have hsum := hlog.add (hbU.sub hbL)
  have hsum0 : Tendsto
      (fun n : ℕ ↦
        Real.log (Real.log (U n : ℝ)) - Real.log (Real.log (L n : ℝ)) +
          ((primePowerReciprocalUpTo (U n) -
              (Real.log (Real.log (U n : ℝ)) + b)) -
            (primePowerReciprocalUpTo (L n) -
              (Real.log (Real.log (L n : ℝ)) + b)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hsum
  apply hsum0.congr'
  filter_upwards [hLU] with n hle
  rw [primePowerReciprocalTail_eq_sub hle]
  ring

lemma logDilate_eventually_one_le :
    ∀ᶠ L : ℕ in atTop, 1 ≤ logDilate L := by
  filter_upwards
    [eventually_ge_atTop 1,
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hL hlog
  exact Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero (Nat.one_le_iff_ne_zero.mp hL)
      (Nat.one_le_iff_ne_zero.mp (Nat.one_le_ceil_iff.mpr hlog)))

lemma eventually_le_logDilate :
    ∀ᶠ L : ℕ in atTop, L ≤ logDilate L := by
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hlog
  exact Nat.le_mul_of_pos_right L (Nat.ceil_pos.mpr hlog)

lemma logDilate_tendsto_atTop : Tendsto logDilate atTop atTop := by
  exact tendsto_atTop_mono' atTop eventually_le_logDilate tendsto_id

lemma ceil_log_ratio_tendsto_one :
    Tendsto
      (fun L : ℕ ↦ (⌈Real.log (L : ℝ)⌉₊ : ℝ) / Real.log (L : ℝ))
      atTop (𝓝 1) := by
  exact tendsto_nat_ceil_div_atTop.comp tendsto_log_coe_at_top

lemma log_ceil_log_div_log_tendsto_zero :
    Tendsto
      (fun L : ℕ ↦ Real.log (⌈Real.log (L : ℝ)⌉₊ : ℝ) /
        Real.log (L : ℝ)) atTop (𝓝 0) := by
  let ratio : ℕ → ℝ := fun L ↦
    (⌈Real.log (L : ℝ)⌉₊ : ℝ) / Real.log (L : ℝ)
  have hratio : Tendsto ratio atTop (𝓝 1) := by
    simpa [ratio] using ceil_log_ratio_tendsto_one
  have hlogratio : Tendsto (fun L ↦ Real.log (ratio L)) atTop (𝓝 0) := by
    have hcont : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto
    exact hcont.comp hratio
  have hlogratioDiv : Tendsto
      (fun L ↦ Real.log (ratio L) / Real.log (L : ℝ)) atTop (𝓝 0) :=
    hlogratio.div_atTop tendsto_log_coe_at_top
  have hsum := hlogratioDiv.add loglog_div_log_tendsto_zero
  have hsum0 : Tendsto
      (fun L : ℕ ↦ Real.log (ratio L) / Real.log (L : ℝ) +
        Real.log (Real.log (L : ℝ)) / Real.log (L : ℝ))
      atTop (𝓝 0) := by simpa using hsum
  apply hsum0.congr'
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hratio.eventually (Ioi_mem_nhds zero_lt_one)] with L hlog hrat
  have hceilpos : (0 : ℝ) < ⌈Real.log (L : ℝ)⌉₊ := by
    exact_mod_cast Nat.ceil_pos.mpr hlog
  have heq : (⌈Real.log (L : ℝ)⌉₊ : ℝ) = ratio L * Real.log (L : ℝ) := by
    dsimp [ratio]
    exact (div_mul_cancel₀ _ hlog.ne').symm
  rw [heq, Real.log_mul hrat.ne' hlog.ne']
  ring

lemma log_logDilate_div_log_tendsto_one :
    Tendsto
      (fun L : ℕ ↦ Real.log (logDilate L : ℝ) / Real.log (L : ℝ))
      atTop (𝓝 1) := by
  have hmain : Tendsto
      (fun L : ℕ ↦ (1 : ℝ) +
        Real.log (⌈Real.log (L : ℝ)⌉₊ : ℝ) / Real.log (L : ℝ))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add log_ceil_log_div_log_tendsto_zero)
  apply hmain.congr'
  filter_upwards
    [eventually_ge_atTop 1,
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hL hlog
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hceil : 0 < ⌈Real.log (L : ℝ)⌉₊ := Nat.ceil_pos.mpr hlog
  rw [logDilate, Nat.cast_mul,
    Real.log_mul hLR.ne' (by exact_mod_cast hceil.ne')]
  field_simp

lemma logDilate_loglog_sub_tendsto_zero :
    Tendsto
      (fun L : ℕ ↦ Real.log (Real.log (logDilate L : ℝ)) -
        Real.log (Real.log (L : ℝ))) atTop (𝓝 0) := by
  have hratio := log_logDilate_div_log_tendsto_one
  have hlogratio : Tendsto
      (fun L : ℕ ↦ Real.log
        (Real.log (logDilate L : ℝ) / Real.log (L : ℝ)))
      atTop (𝓝 0) := by
    have hcont : Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto
    exact hcont.comp hratio
  apply hlogratio.congr'
  have hlogDilateTop : Tendsto (fun L ↦ Real.log (logDilate L : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp logDilate_tendsto_atTop)
  filter_upwards
    [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hlogDilateTop.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hU
  rw [Real.log_div hU.ne' hL.ne']

lemma logDilate_ratio_tendsto_zero :
    Tendsto (fun L : ℕ ↦ (L : ℝ) / logDilate L) atTop (𝓝 0) := by
  have hceilTop : Tendsto (fun L : ℕ ↦ (⌈Real.log (L : ℝ)⌉₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp tendsto_log_coe_at_top)
  have hinv := tendsto_inv_atTop_zero.comp hceilTop
  apply hinv.congr'
  filter_upwards
    [eventually_ge_atTop 1,
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hL hlog
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hceil : (⌈Real.log (L : ℝ)⌉₊ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ceil_pos.mpr hlog).ne'
  simp only [logDilate, Nat.cast_mul]
  dsimp [Function.comp_def]
  field_simp [hLR, hceil]

lemma naturalLogCutoff_tendsto_atTop :
    Tendsto naturalLogCutoff atTop atTop := by
  exact tendsto_nat_floor_atTop.comp tendsto_log_coe_at_top

lemma primePowerSquareTail_scaled_tendsto_zero
    {X L U : ℕ → ℕ}
    (hLone : ∀ᶠ n : ℕ in atTop, 1 ≤ L n)
    (hUone : ∀ᶠ n : ℕ in atTop, 1 ≤ U n)
    (hLU : ∀ᶠ n : ℕ in atTop, L n ≤ U n)
    (hLtop : Tendsto L atTop atTop)
    (hlog : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (U n : ℝ)) -
        Real.log (Real.log (L n : ℝ))) atTop (𝓝 0))
    (hratio : Tendsto (fun n : ℕ ↦ (L n : ℝ) / U n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ (L n : ℝ) * primePowerSquareTail (X n) (L n))
      atTop (𝓝 0) := by
  have hpp := primePowerReciprocalTail_between_tendsto_zero hLU hLtop hlog
  have hupper : Tendsto
      (fun n : ℕ ↦ primePowerReciprocalTail (U n) (L n) +
        (L n : ℝ) / U n) atTop (𝓝 0) := by
    simpa using hpp.add hratio
  apply squeeze_zero'
  · filter_upwards with n
    exact mul_nonneg (Nat.cast_nonneg _) (primePowerSquareTail_nonneg _ _)
  · filter_upwards [hLone, hUone] with n hLn hUn
    have hLpos : (0 : ℝ) < L n := by exact_mod_cast hLn
    calc
      (L n : ℝ) * primePowerSquareTail (X n) (L n) ≤
          (L n : ℝ) *
            ((L n : ℝ)⁻¹ * primePowerReciprocalTail (U n) (L n) +
              (U n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (primePowerSquareTail_le_split (X n) (L n) (U n) hLn hUn)
          (Nat.cast_nonneg _)
      _ = primePowerReciprocalTail (U n) (L n) + (L n : ℝ) / U n := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
        rfl
  · exact hupper

lemma naturalLogCutoff_ratio_tendsto_one :
    Tendsto
      (fun y : ℕ ↦ (naturalLogCutoff y : ℝ) / Real.log (y : ℝ))
      atTop (𝓝 1) := by
  exact tendsto_nat_floor_div_atTop.comp tendsto_log_coe_at_top

/-- Proposition 7 square-cost estimate in limit form.  Multiplying the finite
prime-power square tail above `floor(log y)` by `log y` still tends to zero. -/
theorem ten_mul_primePowerSquareTail_mul_log_tendsto_zero :
    Tendsto
      (fun y : ℕ ↦
        10 * primePowerSquareTail y (naturalLogCutoff y) * Real.log (y : ℝ))
      atTop (𝓝 0) := by
  let L := naturalLogCutoff
  let U : ℕ → ℕ := fun y ↦ logDilate (L y)
  have hLtop : Tendsto L atTop atTop := naturalLogCutoff_tendsto_atTop
  have hscaled : Tendsto
      (fun y : ℕ ↦ (L y : ℝ) * primePowerSquareTail y (L y))
      atTop (𝓝 0) := by
    apply primePowerSquareTail_scaled_tendsto_zero
    · exact hLtop.eventually (eventually_ge_atTop 1)
    · exact logDilate_eventually_one_le.filter_mono hLtop
    · exact eventually_le_logDilate.filter_mono hLtop
    · exact hLtop
    · exact logDilate_loglog_sub_tendsto_zero.comp hLtop
    · exact logDilate_ratio_tendsto_zero.comp hLtop
  have hreverse : Tendsto
      (fun y : ℕ ↦ Real.log (y : ℝ) / (L y : ℝ)) atTop (𝓝 1) := by
    have hinv := naturalLogCutoff_ratio_tendsto_one.inv₀ one_ne_zero
    have hinv1 : Tendsto
        (fun y : ℕ ↦ ((naturalLogCutoff y : ℝ) / Real.log (y : ℝ))⁻¹)
        atTop (𝓝 1) := by simpa using hinv
    apply hinv1.congr'
    filter_upwards
      [hLtop.eventually (eventually_ge_atTop 1),
        tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
        with y hLy hlog
    dsimp [L]
    field_simp
  have hprod := hreverse.mul hscaled
  have hprod0 : Tendsto
      (fun y : ℕ ↦ Real.log (y : ℝ) *
        primePowerSquareTail y (L y)) atTop (𝓝 0) := by
    have hprod' : Tendsto
        (fun y : ℕ ↦ Real.log (y : ℝ) / (L y : ℝ) *
          ((L y : ℝ) * primePowerSquareTail y (L y)))
        atTop (𝓝 0) := by simpa using hprod
    apply hprod'.congr'
    filter_upwards
      [hLtop.eventually (eventually_ge_atTop 1)] with y hLy
    have hLne : (L y : ℝ) ≠ 0 := by exact_mod_cast (by omega : L y ≠ 0)
    field_simp
  simpa [L, mul_assoc, mul_comm, mul_left_comm] using hprod0.const_mul 10

/-- Epsilon form consumed by the exact-correction recursion. -/
theorem eventually_ten_mul_primePowerSquareTail_lt_div_log
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℕ in atTop,
      10 * primePowerSquareTail y (naturalLogCutoff y) <
        c / Real.log (y : ℝ) := by
  have hsmall := ten_mul_primePowerSquareTail_mul_log_tendsto_zero.eventually
    (Metric.ball_mem_nhds 0 hc)
  filter_upwards
    [hsmall,
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with y hy hlog
  rw [_root_.dist_zero_right, Real.norm_eq_abs] at hy
  rw [lt_div_iff₀ hlog]
  exact (le_abs_self _).trans_lt hy

/-- The weighted square tail in the literal finite-sum form used by the recursion. -/
lemma ten_mul_primePowerSquareTail_eq_sum (X L : ℕ) :
    10 * primePowerSquareTail X L =
      ∑ q ∈ largePrimePowers X L, 10 / (q : ℝ) ^ 2 := by
  simp [primePowerSquareTail, Finset.mul_sum, div_eq_mul_inv]

/-- Direct finite-sum form of the Proposition 7 square-cost estimate. -/
theorem eventually_sum_ten_div_primePower_sq_lt_div_log
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℕ in atTop,
      (∑ q ∈ largePrimePowers y (naturalLogCutoff y), 10 / (q : ℝ) ^ 2) <
        c / Real.log (y : ℝ) := by
  filter_upwards [eventually_ten_mul_primePowerSquareTail_lt_div_log hc] with y hy
  rw [← ten_mul_primePowerSquareTail_eq_sum]
  exact hy

end

end Erdos285.RoughCounts

/-! ### Upstream module `ErdosProblems/Erdos285/Modular.lean` -/

/-!
# The modular subset-sum core of Martin's construction

This file isolates the finite cyclic-group argument used when eliminating a
prime-power factor from the denominator of a residual rational number.  The
objects being added are the inverses of the auxiliary denominators modulo the
prime power.

The first result below is the Cauchy--Davenport--Chowla branch of Martin's
subset-sum lemma: at least `n - 1` invertible residues modulo `n`, with the
choices indexed separately even when residues repeat, represent every residue
as a subset sum.  Keeping the indices separate is essential in the application
to distinct Egyptian-fraction denominators.
-/

namespace Erdos285.Modular

open _root_.Finset

noncomputable section

/-- Multiplicity of a residue among all indexed inverse subset sums, embedded
in `ℂ` for Fourier inversion. -/
def inverseSubsetMass (n : ℕ) (M : Finset ℕ) (a : ZMod n) : ℂ :=
  ∑ K ∈ M.powerset,
    if K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a then 1 else 0

theorem inverseSubsetMass_eq_card (n : ℕ) (M : Finset ℕ) (a : ZMod n) :
    inverseSubsetMass n M a =
      ((M.powerset.filter fun K ↦
        K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a).card : ℂ) := by
  rw [inverseSubsetMass, ← sum_filter]
  simp

theorem inverseSubsetMass_ne_zero_iff (n : ℕ) (M : Finset ℕ) (a : ZMod n) :
    inverseSubsetMass n M a ≠ 0 ↔
      ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  rw [inverseSubsetMass_eq_card]
  simp

/-- The Fourier transform of the inverse-subset multiplicity is Martin's
product `∏ (1 + e_n(-h / m))`. -/
theorem dft_inverseSubsetMass {n : ℕ} [NeZero n] (M : Finset ℕ) (h : ZMod n) :
    ZMod.dft (inverseSubsetMass n M) h =
      M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)) := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, inverseSubsetMass]
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_ite, mul_one, mul_zero]
  have hinner (K : Finset ℕ) :
      (∑ j : ZMod n, if K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = j then
        ZMod.stdAddChar (-(j * h)) else 0) =
          ZMod.stdAddChar (-(K.sum (fun m ↦ ((m : ZMod n)⁻¹)) * h)) := by
    let s := K.sum (fun m ↦ ((m : ZMod n)⁻¹))
    change (∑ j : ZMod n, if s = j then ZMod.stdAddChar (-(j * h)) else 0) = _
    have hfun :
        (fun j : ZMod n ↦ if s = j then ZMod.stdAddChar (-(j * h)) else 0) =
          fun j ↦ if j = s then ZMod.stdAddChar (-(j * h)) else 0 := by
      funext j
      by_cases heq : s = j
      · rw [if_pos heq, if_pos heq.symm]
      · rw [if_neg heq, if_neg (fun hjs ↦ heq hjs.symm)]
    rw [hfun]
    simp [s]
  have hchar (K : Finset ℕ) :
      ZMod.stdAddChar (-(K.sum (fun m ↦ ((m : ZMod n)⁻¹)) * h)) =
        K.prod fun m ↦ ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)) := by
    induction K using Finset.induction with
    | empty => simp
    | @insert m K hm ih =>
        rw [sum_insert hm, prod_insert hm, ← ih, ← AddChar.map_add_eq_mul]
        congr 1
        ring
  simp_rw [hinner, hchar]
  exact UnitFractions.sum_powerset_prod M _

/-- Fourier inversion formula for the exact subset count. -/
theorem inverseSubsetMass_fourier {n : ℕ} [NeZero n] (M : Finset ℕ) (a : ZMod n) :
    inverseSubsetMass n M a =
      (n : ℂ)⁻¹ * ∑ h : ZMod n,
        ZMod.stdAddChar (h * a) *
          (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))) := by
  have hinv := congr_fun (ZMod.dft.symm_apply_apply (inverseSubsetMass n M)) a
  rw [ZMod.invDFT_apply] at hinv
  simp only [smul_eq_mul, dft_inverseSubsetMass] at hinv
  exact hinv.symm

/-- Contribution of all nonzero frequencies in the inverse-subset Fourier
formula. -/
def inverseSubsetFourierError (n : ℕ) [NeZero n] (M : Finset ℕ) (a : ZMod n) : ℂ :=
  ∑ h ∈ (univ.erase 0 : Finset (ZMod n)),
    ZMod.stdAddChar (h * a) *
      (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))

/-- If the nonzero Fourier modes have total norm smaller than the zero mode,
then every prescribed residue has an inverse subset-sum representation. -/
theorem inverse_subset_sum_surjective_of_fourier_error {n : ℕ} [NeZero n]
    (M : Finset ℕ) (a : ZMod n)
    (herror : ‖inverseSubsetFourierError n M a‖ < (2 : ℝ) ^ M.card) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  apply (inverseSubsetMass_ne_zero_iff n M a).mp
  rw [inverseSubsetMass_fourier]
  apply mul_ne_zero
  · exact inv_ne_zero (by exact_mod_cast NeZero.ne n)
  · have hsplit :
        (∑ h : ZMod n,
          ZMod.stdAddChar (h * a) *
            (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))) =
          (2 : ℂ) ^ M.card + inverseSubsetFourierError n M a := by
        change (∑ h : ZMod n,
          ZMod.stdAddChar (h * a) *
            (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))) =
          (2 : ℂ) ^ M.card +
            ∑ h ∈ (univ.erase 0 : Finset (ZMod n)),
              ZMod.stdAddChar (h * a) *
                (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))
        rw [← sum_erase_add _ _ (mem_univ (0 : ZMod n))]
        rw [add_comm]
        congr 1
        simp
        norm_num
    rw [hsplit]
    intro hzero
    have herr_eq : inverseSubsetFourierError n M a = -((2 : ℂ) ^ M.card) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [add_comm] using hzero
    have hnorm : ‖inverseSubsetFourierError n M a‖ = (2 : ℝ) ^ M.card := by
      rw [herr_eq, norm_neg, norm_pow]
      norm_num
    linarith

/-- Pointwise Fourier coefficient control implies the total-error hypothesis.
This is the exact analytic interface used after Martin's inverse-dispersion
estimate bounds each nonzero product. -/
theorem inverse_subset_sum_surjective_of_fourier_bound {n : ℕ} [NeZero n]
    (M : Finset ℕ) (a : ZMod n) (E : ℝ)
    (hcoeff : ∀ h : ZMod n, h ≠ 0 →
      ‖M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤ E)
    (hdom : ((n - 1 : ℕ) : ℝ) * E < (2 : ℝ) ^ M.card) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  apply inverse_subset_sum_surjective_of_fourier_error M a
  calc
    ‖inverseSubsetFourierError n M a‖
        ≤ ∑ h ∈ (univ.erase 0 : Finset (ZMod n)),
            ‖ZMod.stdAddChar (h * a) *
              (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))‖ :=
          by
            simpa only [inverseSubsetFourierError] using
              norm_sum_le (univ.erase 0 : Finset (ZMod n)) (fun h ↦
                ZMod.stdAddChar (h * a) *
                  (M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))))
    _ ≤ ∑ _h ∈ (univ.erase 0 : Finset (ZMod n)), E := by
          apply sum_le_sum
          intro h hh
          rw [norm_mul, AddChar.norm_apply, one_mul]
          exact hcoeff h (ne_of_mem_erase hh)
    _ = ((n - 1 : ℕ) : ℝ) * E := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ (0 : ZMod n)), card_univ,
            ZMod.card]
    _ < (2 : ℝ) ^ M.card := hdom

/-- Residues obtained by summing inverses of a subset of the indexed integers. -/
def inverseSubsetSums (n : ℕ) (M : Finset ℕ) : Finset (ZMod n) :=
  M.powerset.image fun K : Finset ℕ ↦ K.sum fun m ↦ ((m : ZMod n)⁻¹)

@[simp] theorem inverseSubsetSums_empty (n : ℕ) : inverseSubsetSums n ∅ = {0} := by
  simp [inverseSubsetSums]

theorem mem_inverseSubsetSums_iff {n : ℕ} {M : Finset ℕ} {a : ZMod n} :
    a ∈ inverseSubsetSums n M ↔
      ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  simp [inverseSubsetSums]

theorem inverseSubsetSums_insert {n m : ℕ} {M : Finset ℕ} (hm : m ∉ M) :
    inverseSubsetSums n (insert m M) =
      inverseSubsetSums n M ∪
        (inverseSubsetSums n M).image (fun x ↦ ((m : ZMod n)⁻¹) + x) := by
  ext a
  constructor
  · intro ha
    obtain ⟨K, hK, rfl⟩ := mem_inverseSubsetSums_iff.mp ha
    by_cases hmem : m ∈ K
    · rw [mem_union]
      right
      refine mem_image.mpr ⟨(K.erase m).sum (fun x ↦ ((x : ZMod n)⁻¹)), ?_, ?_⟩
      · apply mem_inverseSubsetSums_iff.mpr
        refine ⟨K.erase m, ?_, rfl⟩
        intro x hx
        have hxK : x ∈ K := mem_of_mem_erase hx
        have hxInsert := hK hxK
        rcases mem_insert.mp hxInsert with hxm | hxM
        · exact False.elim ((ne_of_mem_erase hx) hxm)
        · exact hxM
      · simpa [add_comm] using sum_erase_add K (fun x ↦ ((x : ZMod n)⁻¹)) hmem
    · rw [mem_union]
      left
      apply mem_inverseSubsetSums_iff.mpr
      refine ⟨K, ?_, rfl⟩
      intro x hx
      rcases mem_insert.mp (hK hx) with hxm | hxM
      · exact False.elim (hmem (hxm ▸ hx))
      · exact hxM
  · intro ha
    rw [mem_union] at ha
    rcases ha with ha | ha
    · obtain ⟨K, hK, rfl⟩ := mem_inverseSubsetSums_iff.mp ha
      apply mem_inverseSubsetSums_iff.mpr
      exact ⟨K, hK.trans (subset_insert m M), rfl⟩
    · obtain ⟨x, hx, hxa⟩ := mem_image.mp ha
      obtain ⟨K, hK, hxK⟩ := mem_inverseSubsetSums_iff.mp hx
      apply mem_inverseSubsetSums_iff.mpr
      refine ⟨insert m K, ?_, ?_⟩
      · exact insert_subset_insert m hK
      · rw [sum_insert]
        · rw [hxK, hxa]
        · exact fun h ↦ hm (hK h)

/-- An invertible residue additively generates the cyclic group `ZMod n`. -/
theorem nsmul_unit_hits {n : ℕ} [NeZero n] {u y : ZMod n} (hu : IsUnit u) :
    ∃ k : ℕ, k • u = y := by
  let k : ℕ := (y * u⁻¹).val
  refine ⟨k, ?_⟩
  simp only [nsmul_eq_mul]
  rw [show (k : ZMod n) = y * u⁻¹ by simp [k]]
  rw [mul_assoc, ZMod.inv_mul_of_unit u hu, mul_one]

/-- A nonempty proper subset cannot be stable under translation by a unit. -/
theorem unit_translate_not_subset {n : ℕ} [NeZero n] {u : ZMod n}
    (hu : IsUnit u) {A : Finset (ZMod n)} (hzero : 0 ∈ A) (hproper : A ≠ univ) :
    ¬ A.image (fun x ↦ u + x) ⊆ A := by
  intro hstable
  have hnsmul : ∀ k : ℕ, k • u ∈ A := by
    intro k
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
        apply hstable
        exact mem_image.mpr ⟨k • u, ih, by
          simp only [nsmul_eq_mul, Nat.cast_succ]
          ring⟩
  apply hproper
  apply eq_univ_of_forall
  intro y
  obtain ⟨k, hk⟩ := nsmul_unit_hits (y := y) hu
  rw [← hk]
  exact hnsmul k

theorem card_lt_card_union_unit_translate {n : ℕ} [NeZero n] {u : ZMod n}
    (hu : IsUnit u) {A : Finset (ZMod n)} (hzero : 0 ∈ A)
    (hcard : A.card < n) :
    A.card < (A ∪ A.image (fun x ↦ u + x)).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩
  intro heq
  have hproper : A ≠ univ := by
    intro hA
    have : A.card = n := by simp [hA]
    omega
  exact unit_translate_not_subset hu hzero hproper (by
    intro x hx
    have hx' : x ∈ A ∪ A.image (fun z ↦ u + z) := mem_union_right A hx
    rw [← heq] at hx'
    exact hx')

/-- Quantitative Chowla growth for the indexed inverse subset sums. -/
theorem min_card_succ_le_card_inverseSubsetSums (n : ℕ) [NeZero n]
    (M : Finset ℕ) (hcoprime : ∀ m ∈ M, Nat.Coprime m n) :
    min (M.card + 1) n ≤ (inverseSubsetSums n M).card := by
  induction M using Finset.induction with
  | empty => simp
  | @insert m M hm ih =>
      have hcoprimeM : ∀ x ∈ M, Nat.Coprime x n :=
        fun x hx ↦ hcoprime x (mem_insert_of_mem hx)
      have hcm := ih hcoprimeM
      rw [inverseSubsetSums_insert hm]
      have hunit0 : IsUnit (m : ZMod n) :=
        (ZMod.isUnit_iff_coprime m n).mpr (hcoprime m (mem_insert_self m M))
      have hunit : IsUnit ((m : ZMod n)⁻¹) :=
        isUnit_of_dvd_one ⟨(m : ZMod n), (ZMod.inv_mul_of_unit (m : ZMod n) hunit0).symm⟩
      have hzero : 0 ∈ inverseSubsetSums n M := by
        apply mem_inverseSubsetSums_iff.mpr
        exact ⟨∅, empty_subset _, by simp⟩
      by_cases hfull : n ≤ (inverseSubsetSums n M).card
      · have heq : (inverseSubsetSums n M).card = n := by
          apply le_antisymm
          · simpa [ZMod.card] using card_le_univ (inverseSubsetSums n M)
          · exact hfull
        have hset : inverseSubsetSums n M = univ := by
          apply eq_univ_of_card
          simpa [ZMod.card] using heq
        rw [hset, Finset.union_eq_left.mpr (subset_univ _), card_univ, ZMod.card]
        simp only [card_insert_of_notMem hm]
        omega
      · have hlt : (inverseSubsetSums n M).card < n := Nat.lt_of_not_ge hfull
        have hgrowth := card_lt_card_union_unit_translate hunit hzero hlt
        simp only [card_insert_of_notMem hm]
        omega

/-- If the indexed set has at least `n - 1` elements, every residue modulo
`n` is a sum of inverses of a subset.  Martin invokes the slightly weaker
hypothesis `n ≤ M.card` in this branch. -/
theorem inverse_subset_sum_surjective (n : ℕ) [NeZero n]
    (M : Finset ℕ) (hcoprime : ∀ m ∈ M, Nat.Coprime m n)
    (hcard : n ≤ M.card + 1) (a : ZMod n) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  have hle := min_card_succ_le_card_inverseSubsetSums n M hcoprime
  have hcount : n ≤ (inverseSubsetSums n M).card := by
    simpa [min_eq_right hcard] using hle
  have hall : inverseSubsetSums n M = univ := by
    apply eq_univ_of_card
    apply le_antisymm
    · simpa [ZMod.card] using card_le_univ (inverseSubsetSums n M)
    · rw [ZMod.card]
      exact hcount
  apply mem_inverseSubsetSums_iff.mp
  simp [hall]

/-- Martin's stated large-cardinality branch, with the paper's hypothesis
`n ≤ |M|` rather than the slightly sharper cutoff proved above. -/
theorem inverse_subset_sum_surjective_of_card (n : ℕ) [NeZero n]
    (M : Finset ℕ) (hcoprime : ∀ m ∈ M, Nat.Coprime m n)
    (hcard : n ≤ M.card) (a : ZMod n) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  apply inverse_subset_sum_surjective n M hcoprime (a := a)
  omega

end

end Erdos285.Modular

/-! ### Upstream module `ErdosProblems/Erdos285/Dispersion.lean` -/

/-!
# Martin's modular-inverse dispersion lemma

This file formalizes the modular inverse dispersion estimate used in Greg
Martin's proof of Erdős Problem 285.  The formulation follows Lemma 10 of the
published version of *Denser Egyptian fractions* (Lemma 11 in the arXiv
version).  The distance to the nearest integer is represented by the absolute
value of `ZMod.valMinAbs`.
-/

namespace Erdos285.Dispersion

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

/-- `m` is a product of exactly `k` distinct primes, none dividing `n`. -/
def IsKPrimeProductAway (k n m : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = k ∧
    (∀ p ∈ P, p.Prime ∧ ¬ p ∣ n) ∧ m = P.prod id

/-- Martin's distance `‖h m̅/n‖`, where `m̅` denotes the inverse modulo `n`. -/
def centeredInverse (n h m : ℕ) : ℤ :=
  ((h : ZMod n) * (m : ZMod n)⁻¹).valMinAbs

/-- Martin's distance `‖h m̅/n‖`, where `m̅` denotes the inverse modulo `n`. -/
def inverseDistance (n h m : ℕ) : ℝ :=
  (centeredInverse n h m).natAbs / n

/-- The right-hand side in Martin's inverse-dispersion inequality. -/
def dispersionThreshold (n k : ℕ) (B C : ℝ) : ℝ :=
  C * Real.log (Real.log n) ^ k / (200 * B * Real.log n ^ k)

lemma factorial_card_le_prod_of_one_le (s : Finset ℕ)
    (hs : ∀ x ∈ s, 1 ≤ x) :
    Nat.factorial s.card ≤ ∏ x ∈ s, x := by
  let f : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have hidx : ∀ i : ℕ, ∀ hi : i < s.card, i + 1 ≤ f ⟨i, hi⟩ := by
    intro i hi
    induction i with
    | zero =>
        have hmem : f ⟨0, hi⟩ ∈ s := by simp [f]
        simpa [f] using hs (f ⟨0, hi⟩) hmem
    | succ i ih =>
        have hi' : i < s.card := Nat.lt_of_succ_lt hi
        have hprev : i + 1 ≤ f ⟨i, hi'⟩ := ih hi'
        have hlt : f ⟨i, hi'⟩ < f ⟨i + 1, hi⟩ :=
          f.strictMono (Nat.lt_succ_self i)
        exact le_trans (Nat.succ_le_succ hprev) (Nat.succ_le_of_lt hlt)
  have hprod : (∏ i : Fin s.card, (i.1 + 1)) ≤ ∏ i : Fin s.card, f i := by
    exact Finset.prod_le_prod' fun i _ ↦ hidx i.1 i.2
  have hleft : (∏ i : Fin s.card, (i.1 + 1)) = Nat.factorial s.card := by
    calc
      (∏ i : Fin s.card, (i.1 + 1)) = ∏ i ∈ Finset.range s.card, (i + 1) := by
        simpa using (Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ i + 1) s.card)
      _ = Nat.factorial s.card := Finset.prod_range_add_one_eq_factorial s.card
  have hright : (∏ i : Fin s.card, f i) = ∏ x ∈ s, x := by
    calc
      (∏ i : Fin s.card, f i) =
          ∏ x ∈ Finset.map (s.orderEmbOfFin rfl).toEmbedding Finset.univ, x := by
        symm
        simpa [f] using
          (Finset.prod_map (s := Finset.univ)
            (e := (s.orderEmbOfFin rfl).toEmbedding) (f := fun x : ℕ ↦ x))
      _ = ∏ x ∈ s, x := by rw [Finset.map_orderEmbOfFin_univ (s := s) (h := rfl)]
  exact hleft ▸ hright ▸ hprod

lemma factorial_card_primeFactors_le (m : ℕ) (hm : m ≠ 0) :
    Nat.factorial m.primeFactors.card ≤ m := by
  refine (factorial_card_le_prod_of_one_le m.primeFactors ?_).trans ?_
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).one_le
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-- The elementary maximal-order estimate for the number of distinct prime
factors, in precisely the uniform form used by Martin. -/
lemma eventually_primeFactors_card_lt_four_log_div_loglog :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m < n ^ 2 →
      (m.primeFactors.card : ℝ) <
        4 * Real.log n / Real.log (Real.log n) := by
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hloglog.eventually (eventually_gt_atTop (16 : ℝ))] with n hn
  intro m hm hm_lt
  let r := m.primeFactors.card
  have hn2 : 2 ≤ n := by
    by_contra h
    have hnle : n ≤ 1 := by omega
    interval_cases n <;> norm_num at hn
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans (by norm_num) hn
  by_contra hbound
  have hr_lower : 4 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (r : ℝ) :=
    le_of_not_gt hbound
  have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_lower
  have hlogll_le_half :
      Real.log (Real.log (Real.log (n : ℝ))) ≤
        Real.log (Real.log (n : ℝ)) / 2 := by
    let u := Real.log (Real.log (n : ℝ))
    have hu : 16 ≤ u := hn.le
    have hlogu : Real.log u ≤ u ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have hsqrt : u ^ ((1 : ℝ) / 2) = Real.sqrt u := by
      rw [Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt u ≤ u / 4 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hu0 : 0 ≤ u := le_trans (by norm_num) hu
        nlinarith [sq_sqrt hu0]
    dsimp [u] at hlogu hsqrt hsqrt_le ⊢
    rw [hsqrt] at hlogu
    nlinarith
  have hlogr_lower :
      Real.log (Real.log (n : ℝ)) / 2 + 1 < Real.log (r : ℝ) := by
    have hfour_pos : (0 : ℝ) < 4 := by norm_num
    have hquot_pos : 0 < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      div_pos hlogn_pos hll_pos
    have hlog_mono :
        Real.log (4 * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ≤
          Real.log (r : ℝ) :=
      Real.log_le_log (mul_pos hfour_pos hquot_pos) (by
        simpa [mul_div_assoc] using hr_lower)
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hquot_pos),
      Real.log_div (ne_of_gt hlogn_pos) (ne_of_gt hll_pos)] at hlog_mono
    have hlogfour : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact (Real.exp_one_lt_d9).trans_le (by norm_num)
    linarith
  have hstirling :
      (r : ℝ) * Real.log r - r ≤ Real.log (Nat.factorial r : ℝ) := by
    have hr_nat : 0 < r := by exact_mod_cast hr_pos
    have h := Stirling.le_log_factorial_stirling hr_nat.ne'
    have hlogr_nonneg : 0 ≤ Real.log (r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hr_nat)
    have hlogtwopi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    nlinarith
  have hfact_le : Nat.factorial r ≤ m := factorial_card_primeFactors_le m hm.ne'
  have hlogfact_lt : Real.log (Nat.factorial r : ℝ) < 2 * Real.log n := by
    have hcast_fact : (Nat.factorial r : ℝ) ≤ m := by exact_mod_cast hfact_le
    have hcast_m : (m : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hm_lt
    have hposfact : (0 : ℝ) < Nat.factorial r := by positivity
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnpowR : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    calc
      Real.log (Nat.factorial r : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log hposfact hcast_fact
      _ < Real.log ((n : ℝ) ^ 2) := Real.strictMonoOn_log hmR hnpowR hcast_m
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hmain : 2 * Real.log (n : ℝ) < (r : ℝ) * Real.log r - r := by
    have hdiff : Real.log (Real.log (n : ℝ)) / 2 < Real.log (r : ℝ) - 1 := by
      linarith
    have := mul_lt_mul_of_pos_left hdiff hr_pos
    have hcancel :
        (r : ℝ) * (Real.log (Real.log (n : ℝ)) / 2) ≥
          2 * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hr_lower (le_of_lt (half_pos hll_pos))
      field_simp [hll_pos.ne'] at this ⊢
      nlinarith
    nlinarith
  linarith

lemma primeFactors_eq_of_isKPrimeProductAway {k n m : ℕ}
    (hm : IsKPrimeProductAway k n m) :
    ∃ P : Finset ℕ, P.card = k ∧ m.primeFactors = P ∧
      (∀ p ∈ P, p.Prime ∧ ¬ p ∣ n) := by
  obtain ⟨P, hPk, hP, rfl⟩ := hm
  refine ⟨P, hPk, Nat.primeFactors_prod (fun p hp ↦ (hP p hp).1), hP⟩

lemma isKPrimeProductAway_pos {k n m : ℕ} (hm : IsKPrimeProductAway k n m) :
    0 < m := by
  obtain ⟨P, -, hP, rfl⟩ := hm
  exact Finset.prod_pos fun p hp ↦ (hP p hp).1.pos

lemma isKPrimeProductAway_coprime {k n m : ℕ} (hm : IsKPrimeProductAway k n m) :
    Nat.Coprime m n := by
  obtain ⟨P, -, hP, rfl⟩ := hm
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  exact (hP p hp).1.coprime_iff_not_dvd.mpr (hP p hp).2

lemma isKPrimeProductAway_primeFactors_card {k n m : ℕ}
    (hm : IsKPrimeProductAway k n m) : m.primeFactors.card = k := by
  obtain ⟨P, hPk, hprime, -⟩ := primeFactors_eq_of_isKPrimeProductAway hm
  rw [hprime, hPk]

/-- The integer `s_m = (m r_m - h)/n` in Martin's proof. -/
def quotientIndex (n h m : ℕ) : ℤ :=
  ((m : ℤ) * centeredInverse n h m - h) / n

lemma centeredInverse_mul_sub_dvd {n h m : ℕ} (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    (n : ℤ) ∣ (m : ℤ) * centeredInverse n h m - h := by
  let _ : NeZero n := ⟨hn⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, centeredInverse,
    ZMod.coe_valMinAbs]
  have hu : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
  calc
    (m : ZMod n) * ((h : ZMod n) * (m : ZMod n)⁻¹) - h =
        (h : ZMod n) * ((m : ZMod n) * (m : ZMod n)⁻¹) - h := by ring
    _ = 0 := by rw [ZMod.mul_inv_of_unit (m : ZMod n) hu, mul_one, sub_self]

lemma quotientIndex_spec {n h m : ℕ} (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    (n : ℤ) * quotientIndex n h m =
      (m : ℤ) * centeredInverse n h m - h := by
  rw [quotientIndex, mul_comm]
  exact Int.ediv_mul_cancel (centeredInverse_mul_sub_dvd hn hcop)

lemma centeredInverse_ne_zero {n h m : ℕ} (hn : n ≠ 0)
    (hhpos : 0 < h) (hhlt : h < n) (hcop : Nat.Coprime m n) :
    centeredInverse n h m ≠ 0 := by
  let _ : NeZero n := ⟨hn⟩
  simp only [centeredInverse, ne_eq, ZMod.valMinAbs_eq_zero]
  have hh : (h : ZMod n) ≠ 0 := by
    intro hzero
    have hdvd : n ∣ h := (ZMod.natCast_eq_zero_iff h n).mp hzero
    have := Nat.le_of_dvd hhpos hdvd
    omega
  have hu : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
  intro hz
  have hz' := congrArg (fun x : ZMod n ↦ x * (m : ZMod n)) hz
  rw [zero_mul, mul_assoc, ZMod.inv_mul_of_unit (m : ZMod n) hu, mul_one] at hz'
  exact hh hz'

lemma four_pow_lt_twenty_mul_factorial (k : ℕ) :
    4 ^ k < 20 * Nat.factorial k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> norm_num [Nat.factorial]
      · have hk4 : 4 ≤ k + 1 := by omega
        rw [pow_succ, Nat.factorial_succ]
        calc
          4 ^ k * 4 < (20 * Nat.factorial k) * 4 :=
            Nat.mul_lt_mul_of_pos_right ih (by norm_num)
          _ ≤ 20 * ((k + 1) * Nat.factorial k) := by
            nlinarith [Nat.factorial_pos k]

lemma four_pow_div_factorial_lt_twenty (k : ℕ) :
    (4 : ℝ) ^ k / Nat.factorial k < 20 := by
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < Nat.factorial k)]
  exact_mod_cast four_pow_lt_twenty_mul_factorial k

/-- A fiber of Martin's integer `s_m` injects into the `k`-element subsets
of the prime divisors of `|nz+h|`. -/
lemma quotientIndex_fiber_card_le_choose
    {k n h : ℕ} (hn : n ≠ 0) (hhpos : 0 < h) (hhlt : h < n)
    (M : Finset ℕ) (hM : ∀ m ∈ M, IsKPrimeProductAway k n m) (z : ℤ) :
    ((M.filter fun m ↦ quotientIndex n h m = z).card : ℕ) ≤
      (n * z + h).natAbs.primeFactors.card.choose k := by
  let F := M.filter fun m ↦ quotientIndex n h m = z
  let q := (n * z + h).natAbs
  have hinj : Set.InjOn Nat.primeFactors F := by
    intro a ha b hb hab
    have haM : a ∈ M := (Finset.mem_filter.mp ha).1
    have hbM : b ∈ M := (Finset.mem_filter.mp hb).1
    obtain ⟨Pa, -, hPa, haeq⟩ := hM a haM
    obtain ⟨Pb, -, hPb, hbeq⟩ := hM b hbM
    have hpfa : a.primeFactors = Pa := by
      rw [haeq]
      exact Nat.primeFactors_prod fun p hp ↦ (hPa p hp).1
    have hpfb : b.primeFactors = Pb := by
      rw [hbeq]
      exact Nat.primeFactors_prod fun p hp ↦ (hPb p hp).1
    have hPP : Pa = Pb := hpfa.symm.trans (hab.trans hpfb)
    rw [haeq, hbeq, hPP]
  have hsub : F.image Nat.primeFactors ⊆ q.primeFactors.powersetCard k := by
    intro P hP
    obtain ⟨m, hmF, rfl⟩ := Finset.mem_image.mp hP
    have hmM : m ∈ M := (Finset.mem_filter.mp hmF).1
    have hmz : quotientIndex n h m = z := (Finset.mem_filter.mp hmF).2
    have hmprop := hM m hmM
    have hmpos := isKPrimeProductAway_pos hmprop
    have hmcop := isKPrimeProductAway_coprime hmprop
    have hrne := centeredInverse_ne_zero hn hhpos hhlt hmcop
    have hspec := quotientIndex_spec (n := n) (h := h) (m := m) hn hmcop
    rw [hmz] at hspec
    have heq : (n : ℤ) * z + h = (m : ℤ) * centeredInverse n h m := by
      linarith
    have hqeq : q = m * (centeredInverse n h m).natAbs := by
      dsimp [q]
      rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
    have hqne : q ≠ 0 := by
      rw [hqeq]
      exact Nat.mul_ne_zero hmpos.ne' (Int.natAbs_ne_zero.mpr hrne)
    rw [Finset.mem_powersetCard]
    constructor
    · apply Nat.primeFactors_mono
      · rw [hqeq]
        exact dvd_mul_right m _
      · exact hqne
    · exact isKPrimeProductAway_primeFactors_card hmprop
  calc
    F.card = (F.image Nat.primeFactors).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (q.primeFactors.powersetCard k).card := Finset.card_le_card hsub
    _ = q.primeFactors.card.choose k := Finset.card_powersetCard k q.primeFactors

lemma choose_primeFactors_lt_twenty_ratio_pow
    {k n q : ℕ} (hk : 0 < k)
    (hlog : 0 < Real.log (n : ℝ))
    (hloglog : 0 < Real.log (Real.log (n : ℝ)))
    (homega : ∀ m : ℕ, 0 < m → m < n ^ 2 →
      (m.primeFactors.card : ℝ) <
        4 * Real.log n / Real.log (Real.log n))
    (hqpos : 0 < q) (hqlt : q < n ^ 2) :
    (q.primeFactors.card.choose k : ℝ) <
      20 * (Real.log n / Real.log (Real.log n)) ^ k := by
  let L := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  have hL : 0 < L := div_pos hlog hloglog
  have hw := homega q hqpos hqlt
  have hpow : (q.primeFactors.card : ℝ) ^ k < (4 * L) ^ k := by
    apply pow_lt_pow_left₀
    · simpa [L, mul_div_assoc] using hw
    · positivity
    · exact hk.ne'
  calc
    (q.primeFactors.card.choose k : ℝ)
        ≤ (q.primeFactors.card : ℝ) ^ k / Nat.factorial k :=
      Nat.choose_le_pow_div k q.primeFactors.card
    _ < (4 * L) ^ k / Nat.factorial k :=
      div_lt_div_of_pos_right hpow (by positivity)
    _ = ((4 : ℝ) ^ k / Nat.factorial k) * L ^ k := by
      rw [mul_pow]
      ring
    _ < 20 * L ^ k :=
      mul_lt_mul_of_pos_right (four_pow_div_factorial_lt_twenty k) (pow_pos hL k)
    _ = 20 * (Real.log n / Real.log (Real.log n)) ^ k := rfl

/-- **Martin's modular-inverse dispersion lemma** (published Lemma 10).

For all sufficiently large moduli `n`, if `M` has more than `C` elements,
each below `B` and each a product of `k` distinct primes avoiding `n`, then
for every nonzero residue `h`, at least `C / 2` of their inverse residues are
farther from zero than Martin's stated threshold. -/
theorem martin_inverse_dispersion (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ (B C : ℝ) (M : Finset ℕ),
      0 < B → 0 < C →
      200 * (Real.log n / Real.log (Real.log n)) ^ k < C →
      C < n → C < M.card →
      (∀ m ∈ M, (m : ℝ) < B ∧ IsKPrimeProductAway k n m) →
      ∀ h : ℕ, 0 < h → h < n →
        C / 2 ≤
          ((M.filter fun m ↦
            dispersionThreshold n k B C < inverseDistance n h m).card : ℝ) := by
  have hllTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_primeFactors_card_lt_four_log_div_loglog,
    hllTop.eventually (eventually_gt_atTop (16 : ℝ))] with n homega hnll
  intro B C M hB hCpos hC hCn hCM hM h hhpos hhlt
  have hnpos : 0 < n := lt_trans hhpos hhlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have hn2 : 2 ≤ n := by omega
    exact_mod_cast hn2
  have hll : 0 < Real.log (Real.log (n : ℝ)) := lt_trans (by norm_num) hnll
  let L := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  let X := C / (100 * L ^ k)
  let T := dispersionThreshold n k B C
  have hL : 0 < L := div_pos hlog hll
  have hLpow : 0 < L ^ k := pow_pos hL k
  have hC' : 200 * L ^ k < C := by simpa [L] using hC
  have hX : 2 < X := by
    change 2 < C / (100 * L ^ k)
    rw [lt_div_iff₀ (mul_pos (by norm_num) hLpow)]
    nlinarith
  have hlog_lt : Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) := by
    have hlog_ne_one : Real.log (n : ℝ) ≠ 1 := by
      intro heq
      rw [heq, Real.log_one] at hnll
      norm_num at hnll
    have := Real.log_lt_sub_one_of_pos hlog hlog_ne_one
    linarith
  have hLone : 1 < L := by
    change 1 < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
    rw [lt_div_iff₀ hll]
    simpa using hlog_lt
  have hden : 1 < 100 * L ^ k := by
    have hpowone : 1 ≤ L ^ k := one_le_pow₀ hLone.le
    nlinarith
  have hXltC : X < C := by
    simpa [X] using (div_lt_self hCpos hden)
  have hXltn : X < (n : ℝ) := hXltC.trans hCn
  have hTeq : T = X / (2 * B) := by
    dsimp [T, X, L, dispersionThreshold]
    rw [div_pow]
    field_simp [hB.ne', hlog.ne', hll.ne']
    norm_num
  let bad := M.filter fun m ↦ inverseDistance n h m ≤ T
  let good := M.filter fun m ↦ T < inverseDistance n h m
  by_contra hgoal
  have hgoodlt : (good.card : ℝ) < C / 2 := by
    have : ¬ C / 2 ≤ (good.card : ℝ) := by
      simpa [good, T] using hgoal
    exact lt_of_not_ge this
  have hpartition : bad.card + good.card = M.card := by
    have hp := Finset.card_filter_add_card_filter_not
      (s := M) (p := fun m ↦ inverseDistance n h m ≤ T)
    have hcomp :
        (M.filter fun m ↦ ¬ inverseDistance n h m ≤ T) = good := by
      ext m
      simp [good]
    simpa [bad, hcomp] using hp
  have hbadlarge : C / 2 < (bad.card : ℝ) := by
    have hpartR : (bad.card : ℝ) + good.card = M.card := by exact_mod_cast hpartition
    nlinarith
  have hbad_nonempty : bad.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he] at hbadlarge
    simp at hbadlarge
    linarith
  have hquotient_bound : ∀ m ∈ bad, |(quotientIndex n h m : ℝ)| < X := by
    intro m hmbad
    have hmM : m ∈ M := (Finset.mem_filter.mp hmbad).1
    have hmdist : inverseDistance n h m ≤ T := (Finset.mem_filter.mp hmbad).2
    have hmB := (hM m hmM).1
    have hmprop := (hM m hmM).2
    have hmpos := isKPrimeProductAway_pos hmprop
    have hmcop := isKPrimeProductAway_coprime hmprop
    have hrne := centeredInverse_ne_zero hnpos.ne' hhpos hhlt hmcop
    let R : ℝ := (centeredInverse n h m).natAbs
    have hRpos : 0 < R := by
      dsimp [R]
      exact_mod_cast Int.natAbs_pos.mpr hrne
    have hRle : R ≤ (n : ℝ) * T := by
      have := hmdist
      rw [inverseDistance, div_le_iff₀ hnR] at this
      simpa [R, mul_comm] using this
    have hmR : (m : ℝ) * R < (n : ℝ) * X / 2 := by
      calc
        (m : ℝ) * R < B * R := mul_lt_mul_of_pos_right hmB hRpos
        _ ≤ B * ((n : ℝ) * T) := mul_le_mul_of_nonneg_left hRle hB.le
        _ = (n : ℝ) * X / 2 := by rw [hTeq]; field_simp [hB.ne']
    have hspec := quotientIndex_spec (n := n) (h := h) (m := m) hnpos.ne' hmcop
    have hspecR :
        (n : ℝ) * (quotientIndex n h m : ℝ) =
          (m : ℝ) * (centeredInverse n h m : ℝ) - h := by
      exact_mod_cast hspec
    have habs : |(centeredInverse n h m : ℝ)| = R := by
      dsimp [R]
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hrupper : (centeredInverse n h m : ℝ) ≤ R := by
      rw [← habs]
      exact le_abs_self _
    have hrlower : -R ≤ (centeredInverse n h m : ℝ) := by
      rw [← habs]
      exact neg_abs_le _
    have hhR : (h : ℝ) < n := by exact_mod_cast hhlt
    have hsupper : (quotientIndex n h m : ℝ) < X := by
      have hmposR : (0 : ℝ) ≤ m := by positivity
      nlinarith
    have hslower : -X < (quotientIndex n h m : ℝ) := by
      have hmposR : (0 : ℝ) ≤ m := by positivity
      nlinarith
    rw [abs_lt]
    exact ⟨hslower, hsupper⟩
  let Zs := bad.image (quotientIndex n h)
  let A : ℤ := ⌊X⌋
  have hA0 : 0 ≤ A := by
    change 0 ≤ ⌊X⌋
    rw [Int.floor_nonneg]
    linarith
  have hZsubset : Zs ⊆ Finset.Icc (-A) A := by
    intro z hz
    obtain ⟨m, hmbad, rfl⟩ := Finset.mem_image.mp hz
    have hs := hquotient_bound m hmbad
    rw [abs_lt] at hs
    rw [Finset.mem_Icc]
    constructor
    · by_contra hnot
      have hzInt : (quotientIndex n h m : ℤ) ≤ -A - 1 := by omega
      have hfloorlt : X < (A : ℝ) + 1 := by simp [A]
      have hzReal : (quotientIndex n h m : ℝ) ≤ (-A - 1 : ℤ) := by exact_mod_cast hzInt
      push_cast at hzReal
      linarith
    · by_contra hnot
      have hzInt : A + 1 ≤ (quotientIndex n h m : ℤ) := by omega
      have hfloorle : (A : ℝ) ≤ X := by simpa [A] using Int.floor_le X
      have hzReal : ((A + 1 : ℤ) : ℝ) ≤ quotientIndex n h m := by exact_mod_cast hzInt
      push_cast at hzReal
      have hfloorlt : X < (A : ℝ) + 1 := by simp [A]
      linarith
  have hZcard : (Zs.card : ℝ) < (5 / 2 : ℝ) * X := by
    have hcardle := Finset.card_le_card hZsubset
    have hcardInt := Int.card_Icc_of_le (-A) A (by omega)
    have hcardReal : ((Finset.Icc (-A) A).card : ℝ) = 2 * (A : ℝ) + 1 := by
      have hcardInt' : ((Finset.Icc (-A) A).card : ℤ) = 2 * A + 1 := by
        linarith
      exact_mod_cast hcardInt'
    have hfloorle : (A : ℝ) ≤ X := by simpa [A] using Int.floor_le X
    have hZle : (Zs.card : ℝ) ≤ 2 * (A : ℝ) + 1 := by
      rw [← hcardReal]
      exact_mod_cast hcardle
    nlinarith
  have hZnonempty : Zs.Nonempty := hbad_nonempty.image _
  have hfiber : ∀ z ∈ Zs,
      (((bad.filter fun m ↦ quotientIndex n h m = z).card : ℕ) : ℝ) <
        20 * L ^ k := by
    intro z hz
    obtain ⟨m, hmbad, hmz⟩ := Finset.mem_image.mp hz
    have hmM : m ∈ M := (Finset.mem_filter.mp hmbad).1
    have hmprop := (hM m hmM).2
    have hmpos := isKPrimeProductAway_pos hmprop
    have hmcop := isKPrimeProductAway_coprime hmprop
    have hrne := centeredInverse_ne_zero hnpos.ne' hhpos hhlt hmcop
    let q := (n * z + h).natAbs
    have hspec := quotientIndex_spec (n := n) (h := h) (m := m) hnpos.ne' hmcop
    rw [hmz] at hspec
    have heq : (n : ℤ) * z + h = (m : ℤ) * centeredInverse n h m := by linarith
    have hqeq : q = m * (centeredInverse n h m).natAbs := by
      dsimp [q]
      rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
    have hqpos : 0 < q := by
      rw [hqeq]
      exact Nat.mul_pos hmpos (Int.natAbs_pos.mpr hrne)
    have hq_lt : q < n ^ 2 := by
      have hqm : (q : ℝ) = (m : ℝ) * (centeredInverse n h m).natAbs := by
        exact_mod_cast hqeq
      have hmB := (hM m hmM).1
      have hmdist : inverseDistance n h m ≤ T := (Finset.mem_filter.mp hmbad).2
      have hRle : ((centeredInverse n h m).natAbs : ℝ) ≤ (n : ℝ) * T := by
        rw [inverseDistance, div_le_iff₀ hnR] at hmdist
        simpa [mul_comm] using hmdist
      have hRpos : (0 : ℝ) < (centeredInverse n h m).natAbs := by
        exact_mod_cast Int.natAbs_pos.mpr hrne
      have hqbound : (q : ℝ) < (n : ℝ) * X / 2 := by
        rw [hqm]
        calc
          (m : ℝ) * (centeredInverse n h m).natAbs <
              B * (centeredInverse n h m).natAbs :=
            mul_lt_mul_of_pos_right hmB hRpos
          _ ≤ B * ((n : ℝ) * T) := mul_le_mul_of_nonneg_left hRle hB.le
          _ = (n : ℝ) * X / 2 := by rw [hTeq]; field_simp [hB.ne']
      have hnpow : (n : ℝ) * X / 2 < (n : ℝ) ^ 2 := by
        nlinarith
      exact_mod_cast hqbound.trans hnpow
    have hbadM : ∀ a ∈ bad, IsKPrimeProductAway k n a := by
      intro a ha
      exact (hM a (Finset.mem_filter.mp ha).1).2
    have hcardchoose := quotientIndex_fiber_card_le_choose hnpos.ne' hhpos hhlt bad hbadM z
    have hchoose := choose_primeFactors_lt_twenty_ratio_pow hk hlog hll homega hqpos hq_lt
    have hcardchooseR :
        ((bad.filter fun m ↦ quotientIndex n h m = z).card : ℝ) ≤
          (q.primeFactors.card.choose k : ℝ) := by
      exact_mod_cast hcardchoose
    exact lt_of_le_of_lt hcardchooseR (by simpa [L, q] using hchoose)
  have hdecomp :
      (bad.card : ℝ) =
        ∑ z ∈ Zs, ((bad.filter fun m ↦ quotientIndex n h m = z).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise
      (s := bad) (t := Zs) (f := quotientIndex n h) (by
        intro m hm
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_coe.mp hm, rfl⟩))
    exact_mod_cast hnat
  have hbadupp : (bad.card : ℝ) < (Zs.card : ℝ) * (20 * L ^ k) := by
    rw [hdecomp]
    calc
      ∑ z ∈ Zs, ((bad.filter fun m ↦ quotientIndex n h m = z).card : ℝ)
          < ∑ _z ∈ Zs, 20 * L ^ k := by
        exact Finset.sum_lt_sum_of_nonempty hZnonempty hfiber
      _ = (Zs.card : ℝ) * (20 * L ^ k) := by simp
  have hfinal : (bad.card : ℝ) < C / 2 := by
    calc
      (bad.card : ℝ) < (Zs.card : ℝ) * (20 * L ^ k) := hbadupp
      _ < ((5 / 2 : ℝ) * X) * (20 * L ^ k) :=
        mul_lt_mul_of_pos_right hZcard (mul_pos (by norm_num) hLpow)
      _ = C / 2 := by
        dsimp [X]
        field_simp [hLpow.ne']
        ring
  linarith

end

end Erdos285.Dispersion

/-! ### Upstream module `ErdosProblems/Erdos285/FourierBound.lean` -/

/-!
# Exponential tail estimates for Martin's modular Fourier argument

The character-product estimate produces a bound of the shape
`2^C * exp (-X / 2)`.  This file records the exact elementary inequality
turning `2 * log n < X` into domination of all `n - 1` nonzero Fourier
frequencies by the zero frequency.
-/

namespace Erdos285.FourierBound

noncomputable section

/-- Exponential loss stronger than `exp (-2 log n)` makes the sum of the
`n - 1` nonzero Fourier modes strictly smaller than the zero mode. -/
theorem exp_half_tail_dominates {n C : ℕ} {X : ℝ} (hn : 1 < n)
    (hX : 2 * Real.log n < X) :
    ((n - 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ C * Real.exp (-X / 2)) < (2 : ℝ) ^ C := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hpred : (((n - 1 : ℕ) : ℝ)) < n := by
    exact_mod_cast Nat.pred_lt (Nat.ne_zero_of_lt hn)
  have hlog : Real.log n < X / 2 := by linarith
  have hexp : (n : ℝ) * Real.exp (-X / 2) < 1 := by
    rw [← Real.exp_log hnpos, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith
  have hpredexp : (((n - 1 : ℕ) : ℝ)) * Real.exp (-X / 2) < 1 := by
    exact (mul_lt_mul_of_pos_right hpred (Real.exp_pos _)).trans hexp
  calc
    (((n - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ C * Real.exp (-X / 2)) =
        (2 : ℝ) ^ C *
          ((((n - 1 : ℕ) : ℝ)) * Real.exp (-X / 2)) := by ring
    _ < (2 : ℝ) ^ C * 1 :=
      mul_lt_mul_of_pos_left hpredexp (pow_pos (by norm_num) C)
    _ = (2 : ℝ) ^ C := mul_one _

/-- A pointwise character-product decay estimate with exponent `X / 2`
implies inverse subset-sum surjectivity. -/
theorem inverse_subset_sum_surjective_of_exp_decay {n : ℕ} [NeZero n]
    (hn : 1 < n) (M : Finset ℕ) (a : ZMod n) (X : ℝ)
    (hcoeff : ∀ h : ZMod n, h ≠ 0 →
      ‖M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤
        (2 : ℝ) ^ M.card * Real.exp (-X / 2))
    (hX : 2 * Real.log n < X) :
    ∃ K ⊆ M, K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  apply Erdos285.Modular.inverse_subset_sum_surjective_of_fourier_bound
    M a ((2 : ℝ) ^ M.card * Real.exp (-X / 2)) hcoeff
  exact exp_half_tail_dominates hn hX

/-- Algebraic core of Martin's numerical estimate.  The left side is the
quantity obtained by clearing denominators from
`2L < C * (C * LL^k / (200 B L^k))^2`. -/
theorem martin_cubic_implies_threshold {C B L LL : ℝ} {k : ℕ}
    (hB : 0 < B) (hL : 0 < L)
    (hcubic :
      80000 * B ^ 2 * L ^ (2 * k + 1) < C ^ 3 * LL ^ (2 * k)) :
    2 * L < C * (C * LL ^ k / (200 * B * L ^ k)) ^ 2 := by
  have hden : 0 < (200 * B * L ^ k) ^ 2 := by positivity
  rw [div_pow]
  rw [show C * ((C * LL ^ k) ^ 2 / (200 * B * L ^ k) ^ 2) =
    (C * (C * LL ^ k) ^ 2) / (200 * B * L ^ k) ^ 2 by ring]
  rw [lt_div_iff₀ hden]
  calc
    2 * L * (200 * B * L ^ k) ^ 2 =
        80000 * B ^ 2 * L ^ (2 * k + 1) := by ring
    _ < C ^ 3 * LL ^ (2 * k) := hcubic
    _ = C * (C * LL ^ k) ^ 2 := by ring

/-- Martin's published cardinality lower bound, written as a cube root of
one positive expression, implies the exponent needed by the Fourier tail.
This cube-root form is algebraically equal to
`200 B^(2/3) L^((2k+1)/3) / LL^(2k/3) < C`. -/
theorem martin_cardinality_bound_implies_threshold {C B L LL : ℝ} {k : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hLL : 0 < LL)
    (hC :
      200 * (B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k)) ^ (1 / 3 : ℝ) < C) :
    2 * L < C * (C * LL ^ k / (200 * B * L ^ k)) ^ 2 := by
  let Q : ℝ := B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k)
  have hQ : 0 < Q := by
    dsimp [Q]
    positivity
  have hbase : 0 ≤ 200 * Q ^ (1 / 3 : ℝ) := by positivity
  have hcubed : (200 * Q ^ (1 / 3 : ℝ)) ^ 3 < C ^ 3 :=
    pow_lt_pow_left₀ hC hbase (by norm_num)
  have hroot : (Q ^ (1 / 3 : ℝ)) ^ 3 = Q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    norm_num
  have hcubed' : 8000000 * Q < C ^ 3 := by
    rw [mul_pow, hroot] at hcubed
    norm_num at hcubed ⊢
    exact hcubed
  have hLLpow : 0 < LL ^ (2 * k) := by positivity
  have hstrong :
      8000000 * B ^ 2 * L ^ (2 * k + 1) < C ^ 3 * LL ^ (2 * k) := by
    rw [show Q = B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k) by rfl] at hcubed'
    rw [show 8000000 * (B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k)) =
      (8000000 * B ^ 2 * L ^ (2 * k + 1)) / LL ^ (2 * k) by ring,
      div_lt_iff₀ hLLpow] at hcubed'
    exact hcubed'
  apply martin_cubic_implies_threshold hB hL
  have hleft : 0 < B ^ 2 * L ^ (2 * k + 1) := by positivity
  nlinarith

/-- The cube-root normalization used above is exactly Martin's displayed
product of fractional powers. -/
theorem martin_cube_root_eq_factor_form {B L LL : ℝ} {k : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hLL : 0 < LL) :
    (B ^ 2 * L ^ (2 * k + 1) / LL ^ (2 * k)) ^ (1 / 3 : ℝ) =
      B ^ (2 / 3 : ℝ) * L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3) := by
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast]
  rw [← Real.rpow_mul hB.le, ← Real.rpow_mul hL.le, ← Real.rpow_mul hLL.le]
  congr 2 <;> norm_num <;> ring_nf

/-- The published fractional-power cardinality condition directly yields
the exponent required for the Fourier tail. -/
theorem martin_published_cardinality_bound_implies_threshold
    {C B L LL : ℝ} {k : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hLL : 0 < LL)
    (hC :
      200 * (B ^ (2 / 3 : ℝ) * L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3)) < C) :
    2 * L < C * (C * LL ^ k / (200 * B * L ^ k)) ^ 2 := by
  apply martin_cardinality_bound_implies_threshold hB hL hLL
  rwa [martin_cube_root_eq_factor_form hB hL hLL]

end

end Erdos285.FourierBound

/-! ### Upstream module `ErdosProblems/Erdos285/SubsetSum.lean` -/

/-!
# Martin's sparse modular subset-sum lemma

This file supplies the analytic bridge between Martin's centered-inverse
dispersion lemma and the exact finite-Fourier counting formula in
`Erdos285.Modular`.  If at least half of the indexed inverse residues stay a
scaled distance `δ` from zero at every nonzero frequency, then the associated
character product is at most

`2 ^ |M| * exp (-δ² |M|)`.

Martin's published lower bound on `|M|` makes this decay stronger than all
`n - 1` nonzero Fourier frequencies combined.  Consequently every residue
modulo `n` is a sum of inverses of a subset of `M`.
-/

namespace Erdos285.SubsetSum

open _root_.Finset
open _root_.Filter

noncomputable section

/-- Least absolute integer representative of the character argument used in
Martin's Fourier product. -/
def characterDistance (n : ℕ) (h : ZMod n) (m : ℕ) : ℕ :=
  (-((m : ZMod n)⁻¹ * h)).valMinAbs.natAbs

/-- The same identity, stated with the centered representative used by the
unconditional dispersion theorem. -/
theorem characterDistance_eq_dispersion_centeredInverse {n : ℕ} [NeZero n]
    (h : ZMod n) (m : ℕ) :
    characterDistance n h m =
      (Erdos285.Dispersion.centeredInverse n h.val m).natAbs := by
  rw [characterDistance, Erdos285.Dispersion.centeredInverse]
  rw [show ((h.val : ℕ) : ZMod n) = h by simp]
  rw [mul_comm]
  exact ZMod.natAbs_valMinAbs_neg _

/-- Half-angle identity for a point on the complex unit circle. -/
theorem norm_one_add_exp_two_pi (x : ℝ) :
    ‖1 + Complex.exp (2 * Real.pi * Complex.I * x)‖ =
      2 * |Real.cos (Real.pi * x)| := by
  have hid :
      (1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * x) =
        Complex.exp (Real.pi * x * Complex.I) *
          (Complex.exp (-(Real.pi * x) * Complex.I) +
            Complex.exp (Real.pi * x * Complex.I)) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    simp [add_comm]
  rw [hid, norm_mul, Complex.norm_exp]
  have htwo :
      Complex.exp (-(Real.pi * x) * Complex.I) +
          Complex.exp (Real.pi * x * Complex.I) =
        2 * Complex.cos (Real.pi * x) := by
    rw [add_comm, ← Complex.two_cos]
  rw [htwo]
  norm_num [Complex.mul_re]
  have harg : (Real.pi : ℂ) * x = ((Real.pi * x : ℝ) : ℂ) := by norm_num
  have hcos : Complex.cos ((Real.pi : ℂ) * x) =
      (Real.cos (Real.pi * x) : ℂ) :=
    (congrArg Complex.cos harg).trans (Complex.ofReal_cos _).symm
  have hncos := congrArg (fun z : ℂ ↦ ‖z‖) hcos
  rw [Complex.norm_real, Real.norm_eq_abs] at hncos
  exact hncos

/-- A standard additive-character factor is exponentially smaller than two
in terms of its centered distance from zero. -/
theorem norm_one_add_stdAddChar_le (n : ℕ) [NeZero n] (z : ZMod n) :
    ‖1 + ZMod.stdAddChar z‖ ≤
      2 * Real.exp (-(2 * (((z.valMinAbs : ℝ) / n) ^ 2))) := by
  conv_lhs => rw [← z.coe_valMinAbs]
  rw [ZMod.stdAddChar_coe]
  have hid :
      (2 * Real.pi * Complex.I * (z.valMinAbs : ℂ) / (n : ℂ)) =
        2 * Real.pi * Complex.I * ((z.valMinAbs : ℝ) / n) := by
    push_cast
    ring
  rw [hid]
  calc
    ‖1 + Complex.exp (2 * Real.pi * Complex.I * ((z.valMinAbs : ℝ) / n))‖ =
        2 * |Real.cos (Real.pi * ((z.valMinAbs : ℝ) / n))| := by
      have hcast : ((((z.valMinAbs : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          (z.valMinAbs : ℂ) / (n : ℂ) := by
        push_cast
        norm_cast
      have hnorm := norm_one_add_exp_two_pi ((z.valMinAbs : ℝ) / n)
      rw [hcast] at hnorm
      exact hnorm
    _ ≤ 2 * Real.exp (-(2 * (((z.valMinAbs : ℝ) / n) ^ 2))) := by
      gcongr
      apply UnitFractions.cos_bound_abs
      have hle := z.natAbs_valMinAbs_le
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
      rw [show |(z.valMinAbs : ℝ)| = (z.valMinAbs.natAbs : ℝ) by simp]
      have hn : 0 < (n : ℝ) := by exact_mod_cast (NeZero.pos n)
      rw [div_le_iff₀ hn]
      calc
        (z.valMinAbs.natAbs : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast hle
        _ ≤ (n : ℝ) / 2 := Nat.cast_div_le
        _ = 1 / 2 * (n : ℝ) := by ring

/-- Uniform trivial bound for a standard character factor. -/
theorem norm_one_add_stdAddChar_le_two {n : ℕ} [NeZero n] (z : ZMod n) :
    ‖1 + ZMod.stdAddChar z‖ ≤ 2 := by
  calc
    ‖1 + ZMod.stdAddChar z‖ ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar z‖ := norm_add_le _ _
    _ = 2 := by rw [norm_one, AddChar.norm_apply]; norm_num

/-- Product estimate when a designated subset of factors has an additional
multiplicative saving `rho`. -/
theorem norm_prod_le_two_pow_mul {M G : Finset ℕ} (f : ℕ → ℂ) (rho : ℝ)
    (hG : G ⊆ M) (hrho : 0 ≤ rho)
    (hall : ∀ m ∈ M, ‖f m‖ ≤ 2)
    (hgood : ∀ m ∈ G, ‖f m‖ ≤ 2 * rho) :
    ‖M.prod f‖ ≤ (2 : ℝ) ^ M.card * rho ^ G.card := by
  have hsplit : G.prod f * (M \ G).prod f = M.prod f := by
    simpa [mul_comm] using (Finset.prod_sdiff (f := f) hG)
  rw [← hsplit, norm_mul]
  calc
    ‖G.prod f‖ * ‖(M \ G).prod f‖ ≤
        ((G.prod fun _ ↦ (2 : ℝ) * rho) * ((M \ G).prod fun _ ↦ (2 : ℝ))) := by
      gcongr
      · simpa only [norm_prod] using
          Finset.prod_le_prod (fun _ _ ↦ by positivity) hgood
      · simpa only [norm_prod] using
          Finset.prod_le_prod (fun _ _ ↦ by positivity)
            (fun m hm ↦ hall m (Finset.mem_sdiff.mp hm).1)
    _ = ((2 : ℝ) * rho) ^ G.card * (2 : ℝ) ^ (M \ G).card := by simp
    _ = (2 : ℝ) ^ M.card * rho ^ G.card := by
      rw [mul_pow]
      rw [show (2 : ℝ) ^ G.card * rho ^ G.card * 2 ^ (M \ G).card =
          (2 ^ G.card * 2 ^ (M \ G).card) * rho ^ G.card by ring]
      congr 1
      rw [← pow_add]
      congr 1
      have hcard := Finset.card_sdiff_add_card_eq_card hG
      omega

/-- Real-cardinality version of the product estimate.  This is the form
needed to apply `Dispersion.martin_inverse_dispersion`, whose parameter `C`
may be any real number strictly below `M.card`. -/
theorem characterProduct_le_of_real_scaled_dispersion {n : ℕ} [NeZero n]
    (M : Finset ℕ) (h : ZMod n) (delta C : ℝ) (hdelta : 0 ≤ delta)
    (hdisp : C ≤
      2 * ((M.filter fun m ↦
        delta ≤ (characterDistance n h m : ℝ) / n).card : ℝ)) :
    ‖M.prod fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤
      (2 : ℝ) ^ M.card * Real.exp (-(delta ^ 2 * C)) := by
  let G := M.filter fun m ↦ delta ≤ (characterDistance n h m : ℝ) / n
  have hG : G ⊆ M := filter_subset _ _
  have hall : ∀ m ∈ M,
      ‖1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤ 2 := by
    intro m _
    exact norm_one_add_stdAddChar_le_two _
  have hgood : ∀ m ∈ G,
      ‖1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h))‖ ≤
        2 * Real.exp (-(2 * delta ^ 2)) := by
    intro m hm
    have hmScale : delta ≤ (characterDistance n h m : ℝ) / n :=
      (mem_filter.mp hm).2
    let z : ZMod n := -((m : ZMod n)⁻¹ * h)
    have hbase := norm_one_add_stdAddChar_le n z
    have habs : |((z.valMinAbs : ℝ) / n)| =
        (characterDistance n h m : ℝ) / n := by
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
      rw [show |(z.valMinAbs : ℝ)| = (z.valMinAbs.natAbs : ℝ) by simp]
      rfl
    have hsq : delta ^ 2 ≤ ((z.valMinAbs : ℝ) / n) ^ 2 := by
      have hxabs : delta ≤ |((z.valMinAbs : ℝ) / n)| := by
        rw [habs]
        exact hmScale
      simpa only [sq_abs] using
        (sq_le_sq₀ hdelta (abs_nonneg ((z.valMinAbs : ℝ) / n))).2 hxabs
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
  have hbase := norm_prod_le_two_pow_mul
    (M := M) (G := G)
    (fun m ↦ 1 + ZMod.stdAddChar (-((m : ZMod n)⁻¹ * h)))
    (Real.exp (-(2 * delta ^ 2))) hG (Real.exp_pos _).le hall hgood
  refine hbase.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hhalf : C ≤ 2 * (G.card : ℝ) := by
    simpa [G] using hdisp
  nlinarith [sq_nonneg delta]

/-- Sparse Fourier branch with a real lower bound `C` for twice the number
of dispersed factors. -/
theorem inverse_subset_sum_surjective_of_real_scaled_dispersion
    {n : ℕ} [NeZero n]
    (hn : 1 < n) (M : Finset ℕ) (delta C : ℝ) (hdelta : 0 ≤ delta)
    (hdisp : ∀ h : ZMod n, h ≠ 0 → C ≤
      2 * ((M.filter fun m ↦
        delta ≤ (characterDistance n h m : ℝ) / n).card : ℝ))
    (hdecay : 2 * Real.log n < delta ^ 2 * C) :
    ∀ a : ZMod n, ∃ K ⊆ M,
      K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  intro a
  apply Erdos285.FourierBound.inverse_subset_sum_surjective_of_exp_decay
    hn M a (2 * (delta ^ 2 * C))
  · intro h hh
    have hexp : -(2 * (delta ^ 2 * C)) / 2 = -(delta ^ 2 * C) := by ring
    rw [hexp]
    exact characterProduct_le_of_real_scaled_dispersion
      M h delta C hdelta (hdisp h hh)
  · have hpos : 0 < delta ^ 2 * C :=
      lt_trans (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hn))) hdecay
    nlinarith

/-- The lower bound on `B` in Martin's subset-sum lemma makes its displayed
cardinality expression strictly larger than the cardinality threshold in
the preceding dispersion lemma. -/
theorem martin_source_factor_gt_dispersion_factor
    {B L LL : ℝ} {k : ℕ} (hk : 0 < k)
    (hL : 0 < L) (hLL : 0 < LL)
    (hBsource :
      L ^ (((k - 1 : ℕ) : ℝ) / 2) /
          LL ^ ((k : ℝ) / 2) < B) :
    (L / LL) ^ k <
      B ^ (2 / 3 : ℝ) * L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3) := by
  let A := L ^ (((k - 1 : ℕ) : ℝ) / 2) / LL ^ ((k : ℝ) / 2)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hpow : A ^ (2 / 3 : ℝ) < B ^ (2 / 3 : ℝ) :=
    Real.rpow_lt_rpow hA.le hBsource (by norm_num)
  have hrest : 0 < L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
      LL ^ (((2 * k : ℕ) : ℝ) / 3) := by positivity
  have heq : (L / LL) ^ k = A ^ (2 / 3 : ℝ) *
      (L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3)) := by
    dsimp [A]
    rw [← Real.rpow_natCast]
    rw [Real.div_rpow hL.le hLL.le,
      Real.div_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul hL.le, ← Real.rpow_mul hLL.le]
    rw [div_mul_div_comm]
    rw [← Real.rpow_add hL, ← Real.rpow_add hLL]
    congr 2 <;>
      push_cast [Nat.cast_sub hk] <;>
      norm_num <;> ring
  calc
    (L / LL) ^ k = A ^ (2 / 3 : ℝ) *
        (L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
          LL ^ (((2 * k : ℕ) : ℝ) / 3)) := heq
    _ < B ^ (2 / 3 : ℝ) *
        (L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
          LL ^ (((2 * k : ℕ) : ℝ) / 3)) :=
      mul_lt_mul_of_pos_right hpow hrest
    _ = B ^ (2 / 3 : ℝ) * L ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
        LL ^ (((2 * k : ℕ) : ℝ) / 3) := by ring

/-- Dense Cauchy--Davenport--Chowla branch, with the same bounded output
shape as the sparse theorem. -/
theorem bounded_inverse_subset_sum_of_card {n C : ℕ} [NeZero n]
    (M : Finset ℕ) (hcoprime : ∀ m ∈ M, Nat.Coprime m n)
    (hdense : n ≤ M.card) (hcard : M.card ≤ C) (a : ZMod n) :
    ∃ K ⊆ M, K.card ≤ C ∧
      K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  obtain ⟨K, hKM, hsum⟩ :=
    Erdos285.Modular.inverse_subset_sum_surjective_of_card n M hcoprime hdense a
  exact ⟨K, hKM, (card_le_card hKM).trans hcard, hsum⟩

/-- **Martin's prescribed inverse subset-sum lemma** (published Lemma 11).

For every fixed positive `k` and all sufficiently large moduli `n`, a set
`M` satisfying Martin's displayed lower bounds and whose elements are
products of `k` distinct primes avoiding `n` represents every residue as a
sum of inverses of a subset.  The subset cardinality is bounded by any
given `D` bounding `M.card`.

The proof uses Chowla's dense branch when `n ≤ M.card`.  Otherwise it
instantiates `Dispersion.martin_inverse_dispersion` at a real number strictly
between Martin's cardinality bound and `M.card`, then applies the finite
Fourier product estimate above. -/
theorem eventually_bounded_inverse_subset_sum_of_martin_hypotheses
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : ℕ) (B : ℝ) (M : Finset ℕ),
      M.card ≤ D →
      0 < B →
      Real.log n ^ (((k - 1 : ℕ) : ℝ) / 2) /
          Real.log (Real.log n) ^ ((k : ℝ) / 2) < B →
      200 *
          (B ^ (2 / 3 : ℝ) *
              Real.log n ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
            Real.log (Real.log n) ^ (((2 * k : ℕ) : ℝ) / 3)) <
        M.card →
      (∀ m ∈ M, (m : ℝ) < B ∧
        Erdos285.Dispersion.IsKPrimeProductAway k n m) →
      ∀ a : ZMod n, ∃ K : Finset ℕ, K ⊆ M ∧ K.card ≤ D ∧
        K.sum (fun m ↦ ((m : ZMod n)⁻¹)) = a := by
  have hllTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Erdos285.Dispersion.martin_inverse_dispersion k hk,
    eventually_gt_atTop (1 : ℕ),
    hllTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hMartin hn hnll
  intro D B M hMD hB hBsource hcardSource hM a
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)⟩
  by_cases hdense : n ≤ M.card
  · have hcoprime : ∀ m ∈ M, Nat.Coprime m n := by
      intro m hm
      exact Erdos285.Dispersion.isKPrimeProductAway_coprime (hM m hm).2
    exact bounded_inverse_subset_sum_of_card M hcoprime hdense hMD a
  · have hlog : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast hn)
    let S : ℝ :=
      200 *
        (B ^ (2 / 3 : ℝ) *
            Real.log n ^ (((2 * k + 1 : ℕ) : ℝ) / 3) /
          Real.log (Real.log n) ^ (((2 * k : ℕ) : ℝ) / 3))
    let C : ℝ := (S + M.card) / 2
    have hSM : S < (M.card : ℝ) := by
      simpa [S] using hcardSource
    have hSC : S < C := by
      dsimp [C]
      linarith
    have hCM : C < (M.card : ℝ) := by
      dsimp [C]
      linarith
    have hSpos : 0 < S := by
      dsimp [S]
      positivity
    have hCpos : 0 < C := hSpos.trans hSC
    have hfactor := martin_source_factor_gt_dispersion_factor
      hk hlog hnll hBsource
    have hdispCard :
        200 * (Real.log n / Real.log (Real.log n)) ^ k < C := by
      calc
        200 * (Real.log n / Real.log (Real.log n)) ^ k < S := by
          dsimp [S]
          exact mul_lt_mul_of_pos_left hfactor (by norm_num)
        _ < C := hSC
    have hMlt : M.card < n := Nat.lt_of_not_ge hdense
    have hCn : C < (n : ℝ) := by
      have hMltR : (M.card : ℝ) < n := by exact_mod_cast hMlt
      exact hCM.trans hMltR
    have hDispersion := hMartin B C M hB hCpos hdispCard hCn hCM hM
    let delta : ℝ := Erdos285.Dispersion.dispersionThreshold n k B C
    have hdelta : 0 ≤ delta := by
      dsimp [delta, Erdos285.Dispersion.dispersionThreshold]
      positivity
    have hdecay : 2 * Real.log n < delta ^ 2 * C := by
      have hthreshold :=
        Erdos285.FourierBound.martin_published_cardinality_bound_implies_threshold
          hB hlog hnll hSC
      simpa [delta, S, Erdos285.Dispersion.dispersionThreshold, mul_comm] using
        hthreshold
    have hscaled : ∀ h : ZMod n, h ≠ 0 → C ≤
        2 * ((M.filter fun m ↦
          delta ≤ (characterDistance n h m : ℝ) / n).card : ℝ) := by
      intro h hh
      have hhpos : 0 < h.val := ZMod.val_pos.mpr hh
      have hfar := hDispersion h.val hhpos (ZMod.val_lt h)
      let far := M.filter fun m ↦
        Erdos285.Dispersion.dispersionThreshold n k B C <
          Erdos285.Dispersion.inverseDistance n h.val m
      let scaled := M.filter fun m ↦
        delta ≤ (characterDistance n h m : ℝ) / n
      have hsub : far ⊆ scaled := by
        intro m hm
        have hm' := mem_filter.mp hm
        apply mem_filter.mpr
        refine ⟨hm'.1, ?_⟩
        have hle := le_of_lt hm'.2
        simpa [far, scaled, delta, Erdos285.Dispersion.inverseDistance,
          characterDistance_eq_dispersion_centeredInverse] using hle
      have hcards : far.card ≤ scaled.card := card_le_card hsub
      have hfarC : C ≤ 2 * (far.card : ℝ) := by
        have hfar' : C / 2 ≤ (far.card : ℝ) := by
          simpa [far] using hfar
        linarith
      calc
        C ≤ 2 * (far.card : ℝ) := hfarC
        _ ≤ 2 * (scaled.card : ℝ) := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcards) (by norm_num)
        _ = 2 * ((M.filter fun m ↦
            delta ≤ (characterDistance n h m : ℝ) / n).card : ℝ) := by
          rfl
    obtain ⟨K, hKM, hsum⟩ :=
      inverse_subset_sum_surjective_of_real_scaled_dispersion
        hn M delta C hdelta hscaled hdecay a
    exact ⟨K, hKM, (card_le_card hKM).trans hMD, hsum⟩

end

end Erdos285.SubsetSum

/-! ### Upstream module `ErdosProblems/Erdos308/Candidates.lean` -/

/-!
# The four-prime candidate family in Martin's Lemma 12

This file constructs the candidate multipliers used in the large-prime-power
elimination step.  For a scale `t`, the source primes lie in `(c*t,t]`, with
the prime below the prime power being eliminated removed.  Candidate
multipliers are products of four-element subsets of that prime band.

The construction is deliberately separated from the modular dispersion
argument.  Its exported facts are unconditional: exact cardinality, unique
factorisation, the product interval, coprimality to the eliminated prime
power, and a sharp description of all prime factors.  A final existence
theorem extracts a candidate family of any prescribed cardinality allowed by
the prime-number-theorem count.
-/

namespace Candidates

noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos285.PrimePowers

/-- The nonnegative fourth root, expressed using two square roots so that its
fourth-power identity is elementary. -/
def fourthRoot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

lemma fourthRoot_nonneg (x : ℝ) : 0 ≤ fourthRoot x := Real.sqrt_nonneg _

lemma fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x := by
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)

lemma fourthRoot_lt_one {x : ℝ} (hx1 : x < 1) : fourthRoot x < 1 := by
  apply (Real.sqrt_lt' (by norm_num)).2
  apply (Real.sqrt_lt' (by norm_num)).2
  simpa using hx1

lemma fourthRoot_pow_four {x : ℝ} (hx : 0 ≤ x) : fourthRoot x ^ 4 = x := by
  rw [show fourthRoot x ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 by
      simp only [fourthRoot]; ring,
    Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

/-- Primes in the half-open real interval `(c*t,t]`. -/
def primeBand (c t : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊t⌋₊ \ Nat.primesLE ⌊c * t⌋₊

/-- The prime band with the base prime of the current prime power removed. -/
def candidatePrimes (p : ℕ) (c t : ℝ) : Finset ℕ :=
  (primeBand c t).erase p

/-- Products of four distinct primes from the candidate band. -/
def rawCandidates (p : ℕ) (c t : ℝ) : Finset ℕ :=
  ((candidatePrimes p c t).powersetCard 4).image fun S ↦ S.prod id

lemma mem_primeBand {c t : ℝ} {r : ℕ} (_hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : r ∈ primeBand c t) :
    r.Prime ∧ c * t < r ∧ (r : ℝ) ≤ t := by
  rw [primeBand, Finset.mem_sdiff] at hr
  have hrUpper := Nat.mem_primesLE.mp hr.1
  have hrLower : ⌊c * t⌋₊ < r := by
    simpa [Nat.mem_primesLE, hrUpper.2] using hr.2
  refine ⟨hrUpper.2, Nat.lt_of_floor_lt hrLower, ?_⟩
  exact (Nat.cast_le.mpr hrUpper.1).trans (Nat.floor_le ht)

lemma mem_candidatePrimes {p r : ℕ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : r ∈ candidatePrimes p c t) :
    r.Prime ∧ r ≠ p ∧ c * t < r ∧ (r : ℝ) ≤ t := by
  rw [candidatePrimes, Finset.mem_erase] at hr
  have hband := mem_primeBand hc ht hr.2
  exact ⟨hband.1, hr.1, hband.2.1, hband.2.2⟩

lemma candidatePrime_pos {p r : ℕ} {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hr : r ∈ candidatePrimes p c t) : 0 < r :=
  (mem_candidatePrimes hc ht hr).1.pos

private lemma product_of_primes_factors_toFinset {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (S.prod id).primeFactorsList.toFinset = S := by
  have hprod : (S.sort (· ≤ ·)).prod = S.prod id := by
    calc
      (S.sort (· ≤ ·)).prod = (S.sort (· ≤ ·)).toFinset.prod id := by
        simpa using (List.prod_toFinset id (S.sort_nodup (· ≤ ·))).symm
      _ = S.prod id := by rw [Finset.sort_toFinset]
  have hprime : ∀ p ∈ S.sort (· ≤ ·), p.Prime := by
    intro p hp
    exact hS p ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hperm : List.Perm (S.sort (· ≤ ·)) (S.prod id).primeFactorsList :=
    Nat.primeFactorsList_unique hprod hprime
  exact (List.toFinset_eq_of_perm _ _ hperm).symm.trans (Finset.sort_toFinset _ _)

lemma prod_injective_on_candidatePrimeSubsets (p : ℕ) (c t : ℝ) :
    Set.InjOn (fun S : Finset ℕ ↦ S.prod id) (candidatePrimes p c t).powerset := by
  intro A hA B hB hprod
  have hAprime : ∀ r ∈ A, r.Prime := by
    intro r hr
    have hr' := Finset.mem_powerset.mp hA hr
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp
      (Finset.mem_erase.mp hr').2).1).2
  have hBprime : ∀ r ∈ B, r.Prime := by
    intro r hr
    have hr' := Finset.mem_powerset.mp hB hr
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp
      (Finset.mem_erase.mp hr').2).1).2
  change A.prod id = B.prod id at hprod
  calc
    A = (A.prod id).primeFactorsList.toFinset :=
      (product_of_primes_factors_toFinset hAprime).symm
    _ = (B.prod id).primeFactorsList.toFinset := by rw [hprod]
    _ = B := product_of_primes_factors_toFinset hBprime

lemma rawCandidates_card (p : ℕ) (c t : ℝ) :
    (rawCandidates p c t).card = Nat.choose (candidatePrimes p c t).card 4 := by
  rw [rawCandidates, Finset.card_image_iff.mpr]
  · exact Finset.card_powersetCard 4 (candidatePrimes p c t)
  · apply (prod_injective_on_candidatePrimeSubsets p c t).mono
    intro S hS
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1

lemma rawCandidates_card_lower (p : ℕ) (c t : ℝ) :
    ((((candidatePrimes p c t).card + 1 - 4 : ℕ) : ℝ) ^ 4) /
        ((Nat.factorial 4 : ℕ) : ℝ) ≤
      (rawCandidates p c t).card := by
  rw [rawCandidates_card]
  exact Nat.pow_le_choose 4 (candidatePrimes p c t).card

lemma mem_rawCandidates_source {p n : ℕ} {c t : ℝ}
    (hn : n ∈ rawCandidates p c t) :
    ∃ S ⊆ candidatePrimes p c t, S.card = 4 ∧ n = S.prod id := by
  rw [rawCandidates, Finset.mem_image] at hn
  obtain ⟨S, hS, rfl⟩ := hn
  exact ⟨S, (Finset.mem_powersetCard.mp hS).1,
    (Finset.mem_powersetCard.mp hS).2, rfl⟩

lemma rawCandidate_isKPrimeProductAway {p ν n : ℕ} {c t : ℝ}
    (hp : p.Prime) (hn : n ∈ rawCandidates p c t) :
    Erdos285.Dispersion.IsKPrimeProductAway 4 (p ^ ν) n := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  refine ⟨S, hcard, ?_, rfl⟩
  intro r hr
  have hrC := Finset.mem_erase.mp (hS hr)
  have hrPrime : r.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hrC.2).1).2
  refine ⟨hrPrime, ?_⟩
  exact hrPrime.coprime_iff_not_dvd.mp
    (Nat.Coprime.pow_right ν ((Nat.coprime_primes hrPrime hp).2 hrC.1))

lemma rawCandidate_coprime_primePow {p ν n : ℕ} {c t : ℝ}
    (hp : p.Prime) (hn : n ∈ rawCandidates p c t) :
    Nat.Coprime n (p ^ ν) :=
  Erdos285.Dispersion.isKPrimeProductAway_coprime
    (rawCandidate_isKPrimeProductAway hp hn)

lemma rawCandidate_pos {p n : ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hn : n ∈ rawCandidates p c t) : 0 < n := by
  obtain ⟨S, hS, -, rfl⟩ := mem_rawCandidates_source hn
  exact Finset.prod_pos fun r hr ↦ candidatePrime_pos hc ht (hS hr)

lemma rawCandidate_upper {p n : ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hn : n ∈ rawCandidates p c t) :
    (n : ℝ) ≤ t ^ 4 := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  push_cast
  calc
    ∏ r ∈ S, (r : ℝ) ≤ ∏ _r ∈ S, t := by
      exact Finset.prod_le_prod (fun _ _ ↦ by positivity)
        (fun r hr ↦ (mem_candidatePrimes hc ht (hS hr)).2.2.2)
    _ = t ^ 4 := by simp [Finset.prod_const, hcard]

lemma rawCandidate_upper_strict {p n : ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (hn : n ∈ rawCandidates p c t) :
    (n : ℝ) < t ^ 4 := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  push_cast
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hSne
  have hEraseCard : (S.erase r).card = 3 := by
    rw [Finset.card_erase_of_mem hr, hcard]
  have hErase : (S.erase r).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hsErase⟩ := hErase
  have hs : s ∈ S := Finset.mem_of_mem_erase hsErase
  have hsr : s ≠ r := (Finset.mem_erase.mp hsErase).1
  have hrle := (mem_candidatePrimes hc ht.le (hS hr)).2.2.2
  have hsle := (mem_candidatePrimes hc ht.le (hS hs)).2.2.2
  have hstrict : ∃ u ∈ S, (u : ℝ) < t := by
    by_cases hrt : (r : ℝ) < t
    · exact ⟨r, hr, hrt⟩
    · have hre : (r : ℝ) = t := le_antisymm hrle (le_of_not_gt hrt)
      have hst : (s : ℝ) < t := by
        by_contra hnst
        have hse : (s : ℝ) = t := le_antisymm hsle (le_of_not_gt hnst)
        apply hsr
        exact_mod_cast hse.trans hre.symm
      exact ⟨s, hs, hst⟩
  calc
    ∏ u ∈ S, (u : ℝ) < ∏ _u ∈ S, t := by
      apply Finset.prod_lt_prod
      · intro u hu
        exact_mod_cast (mem_candidatePrimes hc ht.le (hS hu)).1.pos
      · intro u hu
        exact (mem_candidatePrimes hc ht.le (hS hu)).2.2.2
      · exact hstrict
    _ = t ^ 4 := by simp [Finset.prod_const, hcard]

lemma rawCandidate_lower {p n : ℕ} {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hn : n ∈ rawCandidates p c t) :
    (c * t) ^ 4 < (n : ℝ) := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  push_cast
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hprod : (c * t) ^ S.card < ∏ r ∈ S, (r : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_lt_prod_of_nonempty
      (fun _ _ ↦ mul_pos hc ht)
      (fun r hr ↦ (mem_candidatePrimes hc.le ht.le (hS hr)).2.2.1) hSne
  simpa [hcard] using hprod

/-! ## Extracting a prescribed candidate family -/

lemma rawCandidate_squarefree {p n : ℕ} {c t : ℝ}
    (hn : n ∈ rawCandidates p c t) : Squarefree n := by
  obtain ⟨S, hS, -, rfl⟩ := mem_rawCandidates_source hn
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro r hr s hs hrs
    have hrC := Finset.mem_erase.mp (hS hr)
    have hsC := Finset.mem_erase.mp (hS hs)
    have hrPrime : r.Prime :=
      (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hrC.2).1).2
    have hsPrime : s.Prime :=
      (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hsC.2).1).2
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hrPrime hsPrime).2 hrs)
  · intro r hr
    have hrC := Finset.mem_erase.mp (hS hr)
    exact ((Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hrC.2).1).2).squarefree

lemma rawCandidate_primeFactors_eq {p n : ℕ} {c t : ℝ}
    (hn : n ∈ rawCandidates p c t) :
    ∃ S ⊆ candidatePrimes p c t, S.card = 4 ∧
      n = S.prod id ∧ n.primeFactors = S := by
  obtain ⟨S, hS, hcard, rfl⟩ := mem_rawCandidates_source hn
  refine ⟨S, hS, hcard, rfl, ?_⟩
  exact Nat.primeFactors_prod fun r hr ↦ by
    have hrC := Finset.mem_erase.mp (hS hr)
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hrC.2).1).2

lemma rawCandidate_primeFactors_lt {p ν n : ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (htq : t ≤ (p ^ ν : ℕ))
    (hn : n ∈ rawCandidates p c t) :
    ∀ r ∈ n.primeFactors, r < p ^ ν := by
  obtain ⟨S, hS, -, -, hfac⟩ := rawCandidate_primeFactors_eq hn
  intro r hr
  rw [hfac] at hr
  have hrData := mem_candidatePrimes hc ht (hS hr)
  have hrleR : (r : ℝ) ≤ (p ^ ν : ℕ) := hrData.2.2.2.trans htq
  have hrle : r ≤ p ^ ν := by exact_mod_cast hrleR
  have hrne : r ≠ p ^ ν := by
    intro hre
    have hqprime : (p ^ ν).Prime := by simpa [← hre] using hrData.1
    have hνone : ν = 1 := hqprime.eq_one_of_pow
    subst ν
    apply hrData.2.1
    simpa using hre
  exact lt_of_le_of_ne hrle hrne

/-- The current prime power is the largest exact prime-power part of every
displayed denominator `p^ν*n`, provided the prime band lies below it. -/
lemma largestPrimePowerPart_primePow_mul_rawCandidate
    {p ν n : ℕ} {c t : ℝ}
    (hp : p.Prime) (hν : 0 < ν) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (htq : t ≤ (p ^ ν : ℕ)) (hn : n ∈ rawCandidates p c t) :
    largestPrimePowerPart (p ^ ν * n) = p ^ ν := by
  let q := p ^ ν
  have hqpos : 0 < q := pow_pos hp.pos ν
  have hqpp : IsPrimePow q :=
    (isPrimePow_pow_iff hν.ne').2 hp.isPrimePow
  have hcop : Nat.Coprime q n :=
    (rawCandidate_coprime_primePow hp hn).symm
  have hqmem : q ∈ primePowerParts (q * n) := by
    apply (mem_primePowerParts (mul_ne_zero hqpos.ne' (rawCandidate_pos hc ht hn).ne')).2
    refine ⟨hqpp, Nat.dvd_mul_right q n, ?_⟩
    simpa [Nat.mul_div_cancel_left n hqpos] using hcop
  apply Nat.le_antisymm
  · rw [largestPrimePowerPart_le_iff]
    intro ℓ hℓ
    have hspec := (mem_primePowerParts
      (mul_ne_zero hqpos.ne' (rawCandidate_pos hc ht hn).ne')).1 hℓ
    rcases hcop.isPrimePow_dvd_mul hspec.1 |>.1 hspec.2.1 with hdivq | hdivn
    · exact Nat.le_of_dvd hqpos hdivq
    · have hℓprime : ℓ.Prime := Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨(rawCandidate_squarefree hn).squarefree_of_dvd hdivn, hspec.1⟩
      have hℓfac : ℓ ∈ n.primeFactors :=
        hℓprime.mem_primeFactors hdivn (rawCandidate_pos hc ht hn).ne'
      exact (rawCandidate_primeFactors_lt hc ht htq hn ℓ hℓfac).le
  · exact le_largestPrimePowerPart hqmem

/-- The LCM of an arbitrary subfamily is squarefree: taking an LCM does not
reintroduce the multiplicities that would occur in the product of all
candidates. -/
lemma candidateFamily_lcm_squarefree {p : ℕ} {c t : ℝ} {M : Finset ℕ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hM : M ⊆ rawCandidates p c t) :
    Squarefree (M.lcm id) := by
  have hnonzero : ∀ m ∈ M, id m ≠ 0 := by
    intro m hm
    exact (rawCandidate_pos hc ht (hM hm)).ne'
  have hL0 : M.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hnonzero
  apply Nat.squarefree_of_factorization_le_one hL0
  intro r
  rw [Finset.factorization_lcm hnonzero]
  refine Finset.sup_le_iff.mpr ?_
  intro m hm
  exact (rawCandidate_squarefree (hM hm)).natFactorization_le_one r

/-- Every prime power dividing the candidate LCM is in fact one of its source
primes, and therefore lies below the eliminated prime power once the source
band does. -/
lemma primePower_dvd_candidateFamily_lcm_lt
    {p ν ℓ : ℕ} {c t : ℝ} {M : Finset ℕ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (htq : t ≤ (p ^ ν : ℕ))
    (hM : M ⊆ rawCandidates p c t)
    (hℓpp : IsPrimePow ℓ) (hℓdvd : ℓ ∣ M.lcm id) : ℓ < p ^ ν := by
  have hLsquare := candidateFamily_lcm_squarefree hc ht hM
  have hℓprime : ℓ.Prime := Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hLsquare.squarefree_of_dvd hℓdvd, hℓpp⟩
  have hprod : ℓ ∣ M.prod id := hℓdvd.trans (Finset.lcm_dvd_prod M id)
  obtain ⟨m, hm, hℓm⟩ := hℓprime.prime.exists_mem_finset_dvd hprod
  have hℓfac : ℓ ∈ m.primeFactors :=
    hℓprime.mem_primeFactors hℓm (rawCandidate_pos hc ht (hM hm)).ne'
  exact rawCandidate_primeFactors_lt hc ht htq (hM hm) ℓ hℓfac

/-- Combine a pre-existing prime-power bound for an old denominator quotient
with the candidate-LCM bound.  The coprime factorization of an LCM is used
here; unlike replacing the LCM by a product, it cannot spuriously add prime
exponents shared by the two sides. -/
lemma primePower_dvd_lcm_candidateFamily_lt
    {A p ν ℓ : ℕ} {c t : ℝ} {M : Finset ℕ}
    (hA0 : A ≠ 0) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (htq : t ≤ (p ^ ν : ℕ)) (hM : M ⊆ rawCandidates p c t)
    (hA : ∀ d : ℕ, IsPrimePow d → d ∣ A → d < p ^ ν)
    (hℓpp : IsPrimePow ℓ) (hℓdvd : ℓ ∣ Nat.lcm A (M.lcm id)) :
    ℓ < p ^ ν := by
  have hnonzero : ∀ m ∈ M, id m ≠ 0 := by
    intro m hm
    exact (rawCandidate_pos hc ht (hM hm)).ne'
  have hL0 : M.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hnonzero
  have hdecomp := Nat.factorizationLCMLeft_mul_factorizationLCMRight hA0 hL0
  have hcop := Nat.coprime_factorizationLCMLeft_factorizationLCMRight A (M.lcm id)
  have hsplit : ℓ ∣ Nat.factorizationLCMLeft A (M.lcm id) ∨
      ℓ ∣ Nat.factorizationLCMRight A (M.lcm id) := by
    apply (hcop.isPrimePow_dvd_mul hℓpp).1
    rwa [hdecomp]
  rcases hsplit with hleft | hright
  · exact hA ℓ hℓpp (hleft.trans (Nat.factorizationLCMLeft_dvd_left A (M.lcm id)))
  · exact primePower_dvd_candidateFamily_lcm_lt hc ht htq hM hℓpp
      (hright.trans (Nat.factorizationLCMRight_dvd_right A (M.lcm id)))

/-- Candidate properties at the scale used in Lemma 12.  The lower prime-band
ratio is the fourth root of `ξ`; hence products of four band primes lie in
`(ξ*x/q,x/q]`. -/
theorem rawCandidate_elimination_properties
    {ξ : ℝ} {x p ν n : ℕ}
    (hξ : 0 < ξ) (_hξ1 : ξ < 1) (hx : 0 < x) (hp : p.Prime)
    (hn : n ∈ rawCandidates p (fourthRoot ξ)
      (fourthRoot ((x : ℝ) / (p ^ ν : ℕ)))) :
    Erdos285.Dispersion.IsKPrimeProductAway 4 (p ^ ν) n ∧
      Nat.Coprime n (p ^ ν) ∧
      ξ * x < ((p ^ ν) * n : ℕ) ∧
      (((p ^ ν) * n : ℕ) : ℝ) ≤ x ∧
      Squarefree n := by
  let q : ℕ := p ^ ν
  let c : ℝ := fourthRoot ξ
  let t : ℝ := fourthRoot ((x : ℝ) / q)
  have hqpos : 0 < q := pow_pos hp.pos ν
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxq : 0 < (x : ℝ) / q := div_pos hxR hqR
  have hc : 0 < c := fourthRoot_pos hξ
  have ht : 0 < t := fourthRoot_pos hxq
  have hc4 : c ^ 4 = ξ := fourthRoot_pow_four hξ.le
  have ht4 : t ^ 4 = (x : ℝ) / q := fourthRoot_pow_four hxq.le
  have hn' : n ∈ rawCandidates p c t := by simpa [c, t, q] using hn
  have hnLower := rawCandidate_lower hc ht hn'
  have hnUpper := rawCandidate_upper hc.le ht.le hn'
  rw [mul_pow, hc4, ht4] at hnLower
  rw [ht4] at hnUpper
  have hLower : ξ * x < ((q * n : ℕ) : ℝ) := by
    push_cast
    calc
      ξ * (x : ℝ) = (q : ℝ) * (ξ * ((x : ℝ) / q)) := by
        field_simp [hqR.ne']
      _ < (q : ℝ) * n := mul_lt_mul_of_pos_left hnLower hqR
  have hUpper : (((q * n : ℕ) : ℝ)) ≤ x := by
    push_cast
    calc
      (q : ℝ) * n ≤ (q : ℝ) * ((x : ℝ) / q) :=
        mul_le_mul_of_nonneg_left hnUpper hqR.le
      _ = x := by field_simp [hqR.ne']
  refine ⟨?_, ?_, ?_, ?_, rawCandidate_squarefree hn'⟩
  · simpa [q, c, t] using rawCandidate_isKPrimeProductAway (p := p) (ν := ν) hp hn'
  · simpa [q, c, t] using rawCandidate_coprime_primePow (p := p) (ν := ν) hp hn'
  · simpa [q] using hLower
  · simpa [q] using hUpper

lemma rawCandidate_lt_eliminationScale
    {x p ν n : ℕ} {ξ : ℝ} (hx : 0 < x) (hp : p.Prime)
    (hn : n ∈ rawCandidates p (fourthRoot ξ)
      (fourthRoot ((x : ℝ) / (p ^ ν : ℕ)))) :
    (n : ℝ) < (x : ℝ) / (p ^ ν : ℕ) := by
  have hqpos : (0 : ℝ) < (p ^ ν : ℕ) := by
    exact_mod_cast pow_pos hp.pos ν
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hxq : 0 < (x : ℝ) / (p ^ ν : ℕ) := div_pos hxR hqpos
  have h := rawCandidate_upper_strict (fourthRoot_nonneg ξ)
    (fourthRoot_pos hxq) hn
  rwa [fourthRoot_pow_four hxq.le] at h

end

end Candidates

/-! ### Upstream module `ErdosProblems/Erdos308/LargePrime.lean` -/

/-!
# Martin's large-prime-power elimination step

This file formalizes the algebraic and finite-combinatorial content of Lemma 12
in Greg Martin's *Denser Egyptian fractions*.  Its algebraic core exposes one
bounded-surjectivity interface: every residue modulo the prime power `q` is a
sum of inverses of at most `martinBlockBound x q` members of the candidate set.
The final theorems instantiate that interface from the proved dense, scaled
dispersion, and published sufficiently-large-modulus subset-sum results.

The main theorem then selects the corresponding denominator block, proves its
interval, cardinality, and largest-prime-power properties, clears denominators,
and converts the inverse congruence into strict descent of the largest exact
prime-power part of the reduced residual denominator.
-/

namespace LargePrime

open Erdos285.PrimePowers

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A number is a product of four pairwise distinct primes.  Martin obtains the
candidate multipliers from four separated prime intervals, which in particular
implies this predicate and injectivity of the resulting products. -/
def IsFourPrimeProduct (m : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = 4 ∧
    (∀ p ∈ P, p.Prime) ∧ m = P.prod id

lemma IsFourPrimeProduct.pos {m : ℕ} (hm : IsFourPrimeProduct m) : 0 < m := by
  obtain ⟨P, -, hP, rfl⟩ := hm
  exact Finset.prod_pos fun p hp ↦ (hP p hp).pos

lemma IsFourPrimeProduct.ne_zero {m : ℕ} (hm : IsFourPrimeProduct m) : m ≠ 0 :=
  hm.pos.ne'

/-- The denominators corresponding to a set of auxiliary multipliers. -/
def denominatorBlock (q : ℕ) (K : Finset ℕ) : Finset ℕ :=
  K.image fun m ↦ q * m

@[simp] lemma mem_denominatorBlock {q u : ℕ} {K : Finset ℕ} :
    u ∈ denominatorBlock q K ↔ ∃ m ∈ K, q * m = u := by
  simp [denominatorBlock]

lemma card_denominatorBlock {q : ℕ} (hq : q ≠ 0) (K : Finset ℕ) :
    (denominatorBlock q K).card = K.card := by
  rw [denominatorBlock, Finset.card_image_iff]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hab

lemma rec_sum_denominatorBlock {q : ℕ} (hq : q ≠ 0) (K : Finset ℕ) :
    UnitFractions.rec_sum (denominatorBlock q K) =
      ∑ m ∈ K, (1 : ℚ) / (q * m : ℕ) := by
  rw [denominatorBlock, UnitFractions.rec_sum, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hab

/-- The common numerator of `∑ m⁻¹` over the least common multiple of all
members of `K`. -/
def commonReciprocalNumerator (K : Finset ℕ) : ℕ :=
  ∑ m ∈ K, K.lcm id / m

lemma rec_sum_eq_commonReciprocalNumerator_div_lcm
    {K : Finset ℕ} (hK0 : ∀ m ∈ K, m ≠ 0) :
    UnitFractions.rec_sum K =
      (commonReciprocalNumerator K : ℚ) / (K.lcm id : ℕ) := by
  have hlcm0 : K.lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    exact hK0
  rw [UnitFractions.rec_sum, commonReciprocalNumerator, Nat.cast_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hmlcm : m ∣ K.lcm id := Finset.dvd_lcm hm
  have hm0 := hK0 m hm
  field_simp [hm0, hlcm0]
  exact_mod_cast (show K.lcm id = m * (K.lcm id / m) by
    rw [mul_comm, Nat.div_mul_cancel hmlcm])

/-- Martin's numerical upper bound for the selected correction block.  `rpow`
is used for the exponent `2/3`. -/
def martinBlockBound (x q : ℕ) : ℕ :=
  ⌊200 * ((x : ℝ) / q) ^ ((2 : ℝ) / 3) * (Real.log x) ^ 3⌋₊

lemma martinBlockBound_cast_le {x q : ℕ} (hx : 1 ≤ x) :
    (martinBlockBound x q : ℝ) ≤
      200 * ((x : ℝ) / q) ^ ((2 : ℝ) / 3) * (Real.log x) ^ 3 := by
  apply Nat.floor_le
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hlog : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hx)
  positivity

/-- The large-prime-power range in Lemma 12. -/
def InEliminationRange (x q : ℕ) : Prop :=
  (x : ℝ) ^ ((1 : ℝ) / 5) ≤ q ∧
    (q : ℝ) ≤ x * (Real.log x) ^ (-22 : ℝ)

/-- The lower endpoint `x^(1/5) ≤ q` is exactly what is needed to put
the fourth-root candidate-prime scale below `q`. -/
lemma fourthRoot_div_le_of_fifthRoot_le {x q : ℕ} (hq : 0 < q)
    (h : (x : ℝ) ^ ((1 : ℝ) / 5) ≤ q) :
    Erdos308.Candidates.fourthRoot ((x : ℝ) / q) ≤ (q : ℝ) := by
  have hrootpow : ((x : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = (x : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
    norm_num
  have hxq5 : (x : ℝ) ≤ (q : ℝ) ^ (5 : ℕ) := by
    rw [← hrootpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg x) _) h 5
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxdiv : (x : ℝ) / q ≤ (q : ℝ) ^ (4 : ℕ) := by
    rw [div_le_iff₀ hqR]
    calc
      (x : ℝ) ≤ (q : ℝ) ^ (5 : ℕ) := hxq5
      _ = (q : ℝ) ^ (4 : ℕ) * q := by ring
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hqR.le
  rw [Erdos308.Candidates.fourthRoot_pow_four (by positivity)]
  exact hxdiv

/-- The exact inverse-subset interface supplied by Martin's Lemmas 10 and 11.
The chosen subset is indexed by distinct auxiliary multipliers, even if their
inverse residues coincide. -/
def BoundedInverseSubsetSurjective (q C : ℕ) (M : Finset ℕ) : Prop :=
  ∀ a : ZMod q, ∃ K : Finset ℕ,
    K ⊆ M ∧ K.card ≤ C ∧
      K.sum (fun m ↦ ((m : ZMod q)⁻¹)) = a

/-- The denominator used after removing the exact `q`-part from `r.den` and
combining it with the selected auxiliary denominators.  The outer LCM is
essential: multiplying would artificially increase exponents of primes shared
by the two inputs. -/
def residualAuxiliaryLcm (r : ℚ) (q : ℕ) (K : Finset ℕ) : ℕ :=
  Nat.lcm (r.den / q) (K.lcm id)

/-- The integer numerator obtained over
`q * lcm (r.den / q) (lcm K)`. -/
def clearedNumerator (r : ℚ) (q : ℕ) (K : Finset ℕ) : ℤ :=
  r.num * (residualAuxiliaryLcm r q K / (r.den / q) : ℕ) -
    ((residualAuxiliaryLcm r q K / K.lcm id) *
      commonReciprocalNumerator K : ℕ)

/-- The LCM of a selected subfamily divides the LCM of the full candidate
family. -/
lemma lcm_dvd_lcm_of_subset {K M : Finset ℕ} (hKM : K ⊆ M) :
    K.lcm id ∣ M.lcm id :=
  Finset.lcm_mono hKM

/-- A prime power dividing an LCM already divides one of its two inputs.
This is stronger than the corresponding statement for arbitrary divisors.
The factorization-LCM decomposition avoids any multiplication of repeated
prime factors. -/
lemma isPrimePow_dvd_lcm {ℓ a b : ℕ}
    (hℓ : IsPrimePow ℓ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hdiv : ℓ ∣ Nat.lcm a b) : ℓ ∣ a ∨ ℓ ∣ b := by
  have hsplit := Nat.factorizationLCMLeft_mul_factorizationLCMRight ha hb
  have hdiv' : ℓ ∣ Nat.factorizationLCMLeft a b *
      Nat.factorizationLCMRight a b := by
    rwa [hsplit]
  rw [Nat.Coprime.isPrimePow_dvd_mul
    (Nat.coprime_factorizationLCMLeft_factorizationLCMRight a b) hℓ] at hdiv'
  exact hdiv'.imp
    (fun h ↦ h.trans (Nat.factorizationLCMLeft_dvd_left a b))
    (fun h ↦ h.trans (Nat.factorizationLCMRight_dvd_right a b))

/-- A prime power dividing the LCM of a nonzero finite family divides one of
the family members. -/
lemma isPrimePow_dvd_finsetLcm {ι : Type*}
    {s : Finset ι} {f : ι → ℕ} {ℓ : ℕ}
    (hℓ : IsPrimePow ℓ) (hf : ∀ i ∈ s, f i ≠ 0)
    (hdiv : ℓ ∣ s.lcm f) : ∃ i ∈ s, ℓ ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.lcm_empty] at hdiv
      exact (hℓ.ne_one (Nat.dvd_one.mp hdiv)).elim
  | @insert a s ha ih =>
      rw [Finset.lcm_insert] at hdiv
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self _ _)
      have hfs : ∀ i ∈ s, f i ≠ 0 :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hlcms : s.lcm f ≠ 0 := by
        rw [Finset.lcm_ne_zero_iff]
        exact hfs
      rcases isPrimePow_dvd_lcm hℓ hfa hlcms hdiv with hleft | hright
      · exact ⟨a, Finset.mem_insert_self _ _, hleft⟩
      · obtain ⟨i, hi, hidiv⟩ := ih hfs hright
        exact ⟨i, Finset.mem_insert_of_mem hi, hidiv⟩

/-- A common-denominator identity for the selected block. -/
lemma residual_eq_clearedFraction
    {r : ℚ} {q : ℕ} {K : Finset ℕ}
    (hqden : q ∣ r.den) (hq0 : q ≠ 0)
    (hK0 : ∀ m ∈ K, m ≠ 0) :
    r - UnitFractions.rec_sum (denominatorBlock q K) =
      (clearedNumerator r q K : ℚ) /
        (q * residualAuxiliaryLcm r q K : ℕ) := by
  have hlcm0 : K.lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    exact hK0
  have hdeneq : q * (r.den / q) = r.den := Nat.mul_div_cancel' hqden
  have hblock : UnitFractions.rec_sum (denominatorBlock q K) =
      (commonReciprocalNumerator K : ℚ) / (q * K.lcm id : ℕ) := by
    rw [rec_sum_denominatorBlock hq0]
    calc
      (∑ m ∈ K, (1 : ℚ) / (q * m : ℕ)) =
          (1 : ℚ) / q * UnitFractions.rec_sum K := by
        rw [UnitFractions.rec_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm0 := hK0 m hm
        push_cast
        field_simp [hq0, hm0]
      _ = (commonReciprocalNumerator K : ℚ) / (q * K.lcm id : ℕ) := by
        rw [rec_sum_eq_commonReciprocalNumerator_div_lcm hK0]
        push_cast
        field_simp [hq0, hlcm0]
  have hdeneqQ : (r.den : ℚ) = (q : ℚ) * ((r.den / q : ℕ) : ℚ) := by
    exact_mod_cast hdeneq.symm
  have hb0 : r.den / q ≠ 0 := by
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd r.den_pos hqden)
      (Nat.pos_of_ne_zero hq0))
  have hD0 : residualAuxiliaryLcm r q K ≠ 0 := by
    exact Nat.lcm_ne_zero hb0 hlcm0
  have hbD : r.den / q ∣ residualAuxiliaryLcm r q K :=
    Nat.dvd_lcm_left _ _
  have hLD : K.lcm id ∣ residualAuxiliaryLcm r q K :=
    Nat.dvd_lcm_right _ _
  rw [hblock]
  conv_lhs =>
    lhs
    rw [← r.num_div_den]
  simp only [clearedNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  change
    (r.num : ℚ) / (r.den : ℚ) -
        (commonReciprocalNumerator K : ℚ) /
          ((q : ℚ) * (K.lcm id : ℕ)) =
      ((r.num : ℚ) *
            (residualAuxiliaryLcm r q K / (r.den / q) : ℕ) -
          (residualAuxiliaryLcm r q K / K.lcm id : ℕ) *
            (commonReciprocalNumerator K : ℕ)) /
        ((q : ℚ) * residualAuxiliaryLcm r q K)
  rw [hdeneqQ]
  field_simp [hq0, hb0, hlcm0, hD0]
  have hDbQ :
      ((residualAuxiliaryLcm r q K / (r.den / q) : ℕ) : ℚ) *
          (r.den / q : ℕ) = residualAuxiliaryLcm r q K := by
    exact_mod_cast Nat.div_mul_cancel hbD
  have hDLQ :
      ((residualAuxiliaryLcm r q K / K.lcm id : ℕ) : ℚ) *
          (K.lcm id : ℕ) = residualAuxiliaryLcm r q K := by
    exact_mod_cast Nat.div_mul_cancel hLD
  have hfirst :
      (r.num : ℚ) * (K.lcm id : ℕ) * residualAuxiliaryLcm r q K =
        (r.den / q : ℕ) * (K.lcm id : ℕ) *
          ((r.num : ℚ) *
            (residualAuxiliaryLcm r q K / (r.den / q) : ℕ)) := by
    rw [← hDbQ]
    ring
  have hsecond :
      (r.den / q : ℕ) * (commonReciprocalNumerator K : ℕ) *
          residualAuxiliaryLcm r q K =
        (r.den / q : ℕ) * (K.lcm id : ℕ) *
          ((commonReciprocalNumerator K : ℚ) *
            (residualAuxiliaryLcm r q K / K.lcm id : ℕ)) := by
    rw [← hDLQ]
    ring
  rw [sub_mul, hfirst, hsecond]
  ring

/-- In `ZMod q`, the common reciprocal numerator is the LCM of `K` times the
sum of the inverse residues. -/
lemma commonReciprocalNumerator_cast
    {q : ℕ} [NeZero q] {K : Finset ℕ}
    (hcop : ∀ m ∈ K, Nat.Coprime m q) :
    (commonReciprocalNumerator K : ZMod q) =
      ((K.lcm id : ℕ) : ZMod q) * K.sum (fun m ↦ ((m : ZMod q)⁻¹)) := by
  rw [commonReciprocalNumerator, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmlcm : m ∣ K.lcm id := Finset.dvd_lcm hm
  have hunit : IsUnit (m : ZMod q) :=
    (ZMod.isUnit_iff_coprime m q).mpr (hcop m hm)
  have hcastLcm : (m : ZMod q) * ((K.lcm id / m : ℕ) : ZMod q) =
      ((K.lcm id : ℕ) : ZMod q) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hmlcm]
  calc
    ((K.lcm id / m : ℕ) : ZMod q) =
        (m : ZMod q)⁻¹ * ((K.lcm id : ℕ) : ZMod q) := by
      calc
        ((K.lcm id / m : ℕ) : ZMod q) =
            ((m : ZMod q)⁻¹ * (m : ZMod q)) *
              ((K.lcm id / m : ℕ) : ZMod q) := by
                rw [ZMod.inv_mul_of_unit _ hunit, one_mul]
        _ = (m : ZMod q)⁻¹ *
              ((m : ZMod q) * ((K.lcm id / m : ℕ) : ZMod q)) := by ring
        _ = (m : ZMod q)⁻¹ * ((K.lcm id : ℕ) : ZMod q) := by rw [hcastLcm]
    _ = ((K.lcm id : ℕ) : ZMod q) * (m : ZMod q)⁻¹ := by ac_rfl

/-- Cast an exact natural quotient into `ZMod q` by multiplying with the
inverse of its (unit) divisor. -/
lemma natCast_div_eq_mul_inv {q a d : ℕ} [NeZero q]
    (hda : d ∣ a) (hdunit : IsUnit (d : ZMod q)) :
    ((a / d : ℕ) : ZMod q) = (a : ZMod q) * (d : ZMod q)⁻¹ := by
  have hcast : (d : ZMod q) * ((a / d : ℕ) : ZMod q) = (a : ZMod q) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hda]
  calc
    ((a / d : ℕ) : ZMod q) =
        (d : ZMod q)⁻¹ * ((d : ZMod q) * ((a / d : ℕ) : ZMod q)) := by
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hdunit, one_mul]
    _ = (d : ZMod q)⁻¹ * (a : ZMod q) := by rw [hcast]
    _ = (a : ZMod q) * (d : ZMod q)⁻¹ := by ac_rfl

/-- The inverse congruence selected by Lemma 11 makes the cleared residual
numerator divisible by `q`. -/
lemma clearedNumerator_dvd_of_inverseCongruence
    {r : ℚ} {q : ℕ} {K : Finset ℕ}
    (hqpart : q ∈ primePowerParts r.den)
    (hcop : ∀ m ∈ K, Nat.Coprime m q)
    (hcong : K.sum (fun m ↦ ((m : ZMod q)⁻¹)) =
      (r.num : ZMod q) * ((r.den / q : ℕ) : ZMod q)⁻¹) :
    (q : ℤ) ∣ clearedNumerator r q K := by
  have hqspec := (mem_primePowerParts r.den_ne_zero).mp hqpart
  let _ : NeZero q := ⟨hqspec.1.ne_zero⟩
  let b : ℕ := r.den / q
  let L : ℕ := K.lcm id
  let D : ℕ := residualAuxiliaryLcm r q K
  have hbunit : IsUnit (b : ZMod q) :=
    (ZMod.isUnit_iff_coprime (r.den / q) q).mpr hqspec.2.2.symm
  have hLcop : Nat.Coprime L q := by
    apply Nat.Coprime.of_dvd_left
        (show K.lcm id ∣ K.prod id by
          apply Finset.lcm_dvd
          intro m hm
          exact Finset.dvd_prod_of_mem id hm)
    rw [Nat.coprime_prod_left_iff]
    exact hcop
  have hLunit : IsUnit (L : ZMod q) :=
    (ZMod.isUnit_iff_coprime L q).mpr hLcop
  have hbD : b ∣ D := Nat.dvd_lcm_left _ _
  have hLD : L ∣ D := Nat.dvd_lcm_right _ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [clearedNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  change
    (r.num : ZMod q) * ((D / b : ℕ) : ZMod q) -
      ((D / L : ℕ) : ZMod q) * (commonReciprocalNumerator K : ZMod q) = 0
  rw [natCast_div_eq_mul_inv hbD hbunit,
    natCast_div_eq_mul_inv hLD hLunit,
    commonReciprocalNumerator_cast hcop, hcong]
  calc
    (r.num : ZMod q) * ((D : ZMod q) * (b : ZMod q)⁻¹) -
          ((D : ZMod q) * (L : ZMod q)⁻¹) *
            (((L : ZMod q) *
              ((r.num : ZMod q) * (b : ZMod q)⁻¹))) =
        (D : ZMod q) * (r.num : ZMod q) * (b : ZMod q)⁻¹ *
          (1 - (L : ZMod q)⁻¹ * (L : ZMod q)) := by ring
    _ = 0 := by
      rw [ZMod.inv_mul_of_unit _ hLunit]
      ring

/-- The reduced denominator after the congruence step divides the exact LCM of
the old denominator with its `q`-part removed and the selected auxiliaries. -/
lemma residual_den_dvd_auxiliaryLcm
    {r : ℚ} {q : ℕ} {K : Finset ℕ}
    (hqpart : q ∈ primePowerParts r.den)
    (hK0 : ∀ m ∈ K, m ≠ 0)
    (hcop : ∀ m ∈ K, Nat.Coprime m q)
    (hcong : K.sum (fun m ↦ ((m : ZMod q)⁻¹)) =
      (r.num : ZMod q) * ((r.den / q : ℕ) : ZMod q)⁻¹) :
    (r - UnitFractions.rec_sum (denominatorBlock q K)).den ∣
      residualAuxiliaryLcm r q K := by
  have hqspec := (mem_primePowerParts r.den_ne_zero).mp hqpart
  have hcleared := residual_eq_clearedFraction hqspec.2.1 hqspec.1.ne_zero hK0
  obtain ⟨z, hz⟩ := clearedNumerator_dvd_of_inverseCongruence hqpart hcop hcong
  have hq0Z : (q : ℤ) ≠ 0 := by exact_mod_cast hqspec.1.ne_zero
  have haux0 : (residualAuxiliaryLcm r q K : ℤ) ≠ 0 := by
    have hbpos : 0 < r.den / q :=
      Nat.div_pos (Nat.le_of_dvd r.den_pos hqspec.2.1) hqspec.1.pos
    have hL0 : K.lcm id ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      exact hK0
    exact_mod_cast Nat.lcm_ne_zero hbpos.ne' hL0
  have heq : r - UnitFractions.rec_sum (denominatorBlock q K) =
      (z : ℚ) / (residualAuxiliaryLcm r q K : ℕ) := by
    rw [hcleared, hz]
    push_cast
    field_simp [hqspec.1.ne_zero]
  have hdenZ :
      ((r - UnitFractions.rec_sum (denominatorBlock q K)).den : ℤ) ∣
        (residualAuxiliaryLcm r q K : ℤ) := by
    have := Rat.den_dvd z (residualAuxiliaryLcm r q K : ℤ)
    have hrat : Rat.divInt z (residualAuxiliaryLcm r q K : ℤ) =
        r - UnitFractions.rec_sum (denominatorBlock q K) := by
      rw [Rat.divInt_eq_div]
      exact heq.symm
    rw [hrat] at this
    exact this
  exact_mod_cast hdenZ

/-- If every prime power dividing the ambient auxiliary LCM is below `q`,
then denominator divisibility gives strict largest-prime-power descent. -/
lemma largestPrimePowerPart_residual_lt
    {r : ℚ} {q : ℕ} {K M : Finset ℕ}
    (hqpart : q ∈ primePowerParts r.den)
    (hKM : K ⊆ M)
    (hden : (r - UnitFractions.rec_sum (denominatorBlock q K)).den ∣
      residualAuxiliaryLcm r q K)
    (hbound : ∀ ℓ : ℕ, IsPrimePow ℓ →
      ℓ ∣ residualAuxiliaryLcm r q M → ℓ < q) :
    largestPrimePowerPart
        (r - UnitFractions.rec_sum (denominatorBlock q K)).den < q := by
  let s : ℚ := r - UnitFractions.rec_sum (denominatorBlock q K)
  have hqspec := (mem_primePowerParts r.den_ne_zero).mp hqpart
  have haux : residualAuxiliaryLcm r q K ∣ residualAuxiliaryLcm r q M := by
    exact lcm_dvd_lcm dvd_rfl (lcm_dvd_lcm_of_subset hKM)
  by_cases hs : 2 ≤ s.den
  · have hmem : largestPrimePowerPart s.den ∈ primePowerParts s.den :=
      largestPrimePowerPart_mem hs
    have hspec := (mem_primePowerParts s.den_ne_zero).mp hmem
    exact hbound _ hspec.1 (hspec.2.1.trans (hden.trans haux))
  · have hsmall : s.den < 2 := Nat.lt_of_not_ge hs
    have hempty : primePowerParts s.den = ∅ := primePowerParts_empty_iff.mpr hsmall
    have hzero : largestPrimePowerPart s.den = 0 := by
      rw [largestPrimePowerPart, hempty]
      simp
    change largestPrimePowerPart s.den < q
    rw [hzero]
    exact hqspec.1.pos

/-- The finite candidate data used after the analytic prime-interval and
dispersion estimates have been discharged. -/
structure CandidateData (ξ : ℝ) (x q : ℕ) (r : ℚ) (M : Finset ℕ) : Prop where
  range : InEliminationRange x q
  q_part : q ∈ primePowerParts r.den
  four_primes : ∀ m ∈ M, IsFourPrimeProduct m
  coprime : ∀ m ∈ M, Nat.Coprime m q
  interval : ∀ m ∈ M,
    ξ * x ≤ (q * m : ℕ) ∧ (q * m : ℕ) ≤ x
  largest_part : ∀ m ∈ M, largestPrimePowerPart (q * m) = q
  auxiliary_bound : ∀ ℓ : ℕ, IsPrimePow ℓ →
    ℓ ∣ residualAuxiliaryLcm r q M → ℓ < q

/-- A four-prime-product-away witness in the dispersion module supplies the
local product predicate used by the elimination algebra. -/
lemma isFourPrimeProduct_of_isKPrimeProductAway
    {q m : ℕ} (hm : Erdos285.Dispersion.IsKPrimeProductAway 4 q m) :
    IsFourPrimeProduct m := by
  obtain ⟨P, hPcard, hP, hprod⟩ := hm
  exact ⟨P, hPcard, fun p hp ↦ (hP p hp).1, hprod⟩

/-- Build all of `CandidateData` from the actual four-prime family.  In
particular, the `auxiliary_bound` field is proved for the exact double LCM,
using the old-cofactor hypothesis and the squarefree candidate-LCM theorem. -/
theorem candidateData_of_rawCandidateFamily
    {ξ : ℝ} {x p ν : ℕ} {r : ℚ} {M : Finset ℕ}
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (hx : 0 < x)
    (hp : p.Prime) (hν : 0 < ν)
    (hrange : InEliminationRange x (p ^ ν))
    (hqpart : p ^ ν ∈ primePowerParts r.den)
    (hM : M ⊆ Erdos308.Candidates.rawCandidates p
      (Erdos308.Candidates.fourthRoot ξ)
      (Erdos308.Candidates.fourthRoot
        ((x : ℝ) / (p ^ ν : ℕ))))
    (hcofactor : ∀ ℓ : ℕ, IsPrimePow ℓ →
      ℓ ∣ r.den / (p ^ ν) → ℓ < p ^ ν) :
    CandidateData ξ x (p ^ ν) r M := by
  let c : ℝ := Erdos308.Candidates.fourthRoot ξ
  let t : ℝ := Erdos308.Candidates.fourthRoot
    ((x : ℝ) / (p ^ ν : ℕ))
  have hc : 0 ≤ c := Erdos308.Candidates.fourthRoot_nonneg ξ
  have ht : 0 ≤ t := Erdos308.Candidates.fourthRoot_nonneg _
  have htq : t ≤ ((p ^ ν : ℕ) : ℝ) := by
    exact fourthRoot_div_le_of_fifthRoot_le (pow_pos hp.pos ν) hrange.1
  refine ⟨hrange, hqpart, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact isFourPrimeProduct_of_isKPrimeProductAway (q := p ^ ν)
      (Erdos308.Candidates.rawCandidate_isKPrimeProductAway
        (ν := ν) hp (hM hm))
  · intro m hm
    exact Erdos308.Candidates.rawCandidate_coprime_primePow hp (hM hm)
  · intro m hm
    have hprops := Erdos308.Candidates.rawCandidate_elimination_properties
      hξ hξ1 hx hp (hM hm)
    exact ⟨hprops.2.2.1.le, by exact_mod_cast hprops.2.2.2.1⟩
  · intro m hm
    exact Erdos308.Candidates.largestPrimePowerPart_primePow_mul_rawCandidate
      hp hν hc ht (by simpa [t] using htq) (by simpa [c, t] using hM hm)
  · intro ℓ hℓ hℓdvd
    have hqspec := (mem_primePowerParts r.den_ne_zero).mp hqpart
    have hb0 : r.den / (p ^ ν) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd r.den_pos hqspec.2.1) hqspec.1.pos).ne'
    apply Erdos308.Candidates.primePower_dvd_lcm_candidateFamily_lt
      hb0 hc ht (by simpa [t] using htq) (by simpa [c, t] using hM)
      hcofactor hℓ
    simpa [residualAuxiliaryLcm] using hℓdvd

/-- The algebraic/finite form of Martin's Lemma 12.

The analytic Lemmas 10 and 11 are used only through `hsurj`.  All remaining
conclusions of Lemma 12 are constructed here. -/
theorem largePrimePowerElimination
    {ξ : ℝ} {x q : ℕ} {r : ℚ} {M : Finset ℕ}
    (hdata : CandidateData ξ x q r M)
    (hsurj : BoundedInverseSubsetSurjective q (martinBlockBound x q) M) :
    ∃ U : Finset ℕ,
      U.card ≤ martinBlockBound x q ∧
      (∀ u ∈ U, ξ * x ≤ (u : ℝ) ∧ (u : ℝ) ≤ x) ∧
      (∀ u ∈ U, largestPrimePowerPart u = q) ∧
      Nat.Coprime (r - UnitFractions.rec_sum U).den q ∧
      largestPrimePowerPart (r - UnitFractions.rec_sum U).den < q := by
  have hqspec := (mem_primePowerParts r.den_ne_zero).mp hdata.q_part
  let _ : NeZero q := ⟨hqspec.1.ne_zero⟩
  let target : ZMod q :=
    (r.num : ZMod q) * ((r.den / q : ℕ) : ZMod q)⁻¹
  obtain ⟨K, hKM, hKcard, hKsum⟩ := hsurj target
  let U := denominatorBlock q K
  have hK0 : ∀ m ∈ K, m ≠ 0 := by
    intro m hm
    exact (hdata.four_primes m (hKM hm)).ne_zero
  have hKcop : ∀ m ∈ K, Nat.Coprime m q :=
    fun m hm ↦ hdata.coprime m (hKM hm)
  have hden : (r - UnitFractions.rec_sum U).den ∣
      residualAuxiliaryLcm r q K := by
    exact residual_den_dvd_auxiliaryLcm hdata.q_part hK0 hKcop hKsum
  have hKLCoprime : Nat.Coprime (K.lcm id) q := by
    apply Nat.Coprime.of_dvd_left
        (show K.lcm id ∣ K.prod id by
          apply Finset.lcm_dvd
          intro m hm
          exact Finset.dvd_prod_of_mem id hm)
    rw [Nat.coprime_prod_left_iff]
    exact hKcop
  have hauxCoprime : Nat.Coprime (residualAuxiliaryLcm r q K) q := by
    apply Nat.Coprime.of_dvd_left
        (show residualAuxiliaryLcm r q K ∣ (r.den / q) * K.lcm id by
          exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    exact Nat.Coprime.mul_left hqspec.2.2.symm hKLCoprime
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_denominatorBlock hqspec.1.ne_zero]
    exact hKcard
  · intro u hu
    obtain ⟨m, hm, rfl⟩ := mem_denominatorBlock.mp hu
    refine ⟨(hdata.interval m (hKM hm)).1, ?_⟩
    exact_mod_cast (hdata.interval m (hKM hm)).2
  · intro u hu
    obtain ⟨m, hm, rfl⟩ := mem_denominatorBlock.mp hu
    exact hdata.largest_part m (hKM hm)
  · exact Nat.Coprime.of_dvd_left hden hauxCoprime
  · exact largestPrimePowerPart_residual_lt hdata.q_part hKM hden hdata.auxiliary_bound

end

end LargePrime

/-! ### Upstream module `ErdosProblems/Erdos308/Numerics.lean` -/

/-!
# Uniform numerical estimates for Martin's Lemma 12

This file contains the elementary (but rather exponent-heavy) estimates which
put the four-prime family from `Lemma12Candidates` into the hypotheses of the
dispersion/subset-sum theorem.  All estimates are uniform in the prime power
`q` in the enlarged elimination range

`x^(1/5) <= q <= x * log(x)^(-30)`.

The exponent `30` leaves enough slack to use the explicit PNT lower bound in
`Lemma12Candidates` without formalising a sharper smooth-number estimate.
-/

namespace Numerics

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos308.Candidates

/-- The enlarged-log-saving range used by the Lean implementation of Lemma 12. -/
def InStrongEliminationRange (x q : ℕ) : Prop :=
  (x : ℝ) ^ ((1 : ℝ) / 5) ≤ q ∧
    (q : ℝ) ≤ x * Real.log x ^ (-30 : ℝ)

/-- The upper endpoint of the strong elimination range is equivalently a
uniform lower bound `log(x)^30 <= x/q`. -/
lemma log_pow_thirty_le_div {x q : ℕ} (hq : 0 < q)
    (hlog : 0 < Real.log (x : ℝ))
    (hupper : (q : ℝ) ≤ x * Real.log x ^ (-30 : ℝ)) :
    Real.log (x : ℝ) ^ (30 : ℕ) ≤ (x : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : 0 < Real.log (x : ℝ) ^ (30 : ℕ) := pow_pos hlog _
  rw [show (-30 : ℝ) = -(30 : ℝ) by norm_num,
    Real.rpow_neg hlog.le] at hupper
  rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at hupper
  rw [le_div_iff₀ hqR]
  calc
    Real.log (x : ℝ) ^ (30 : ℕ) * q
        ≤ Real.log (x : ℝ) ^ (30 : ℕ) *
            ((x : ℝ) * (Real.log (x : ℝ) ^ (30 : ℕ))⁻¹) := by
          exact mul_le_mul_of_nonneg_left hupper hpow.le
    _ = (x : ℝ) := by field_simp [hpow.ne']

/-- A convenient integral-power lower bound for the candidate-prime scale. -/
lemma log_pow_seven_le_fourthRoot_div {x q : ℕ} (hq : 0 < q)
    (hlog : 1 ≤ Real.log (x : ℝ))
    (hupper : (q : ℝ) ≤ x * Real.log x ^ (-30 : ℝ)) :
    Real.log (x : ℝ) ^ (7 : ℕ) ≤
      fourthRoot ((x : ℝ) / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxR : (0 : ℝ) < x := by
    have hlogpos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (by norm_num) hlog
    have hxone : 1 < (x : ℝ) :=
      (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ x)).mp hlogpos
    linarith
  have hratio : 0 ≤ (x : ℝ) / q := (div_pos hxR hqR).le
  have h30 := log_pow_thirty_le_div hq (lt_of_lt_of_le (by norm_num) hlog) hupper
  have h28_30 : Real.log (x : ℝ) ^ (28 : ℕ) ≤
      Real.log (x : ℝ) ^ (30 : ℕ) := by
    exact pow_le_pow_right₀ hlog (by norm_num)
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
      (fourthRoot_nonneg _)
  rw [← pow_mul, show 7 * 4 = 28 by norm_num, fourthRoot_pow_four hratio]
  exact h28_30.trans h30

/-! ## Power bookkeeping -/

lemma log_pow_ten_le_rpow_one_third {L y : ℝ}
    (hL : 0 ≤ L) (_hy : 0 ≤ y) (h30 : L ^ (30 : ℕ) ≤ y) :
    L ^ (10 : ℕ) ≤ y ^ ((1 : ℝ) / 3) := by
  calc
    L ^ (10 : ℕ) = (L ^ (30 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      rw [← Real.rpow_mul hL]
      norm_num
    _ ≤ y ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (pow_nonneg hL 30) h30 (by norm_num)

lemma rpow_two_thirds_mul_log_pow_ten_le {L y : ℝ}
    (hL : 0 ≤ L) (hy : 0 ≤ y) (h30 : L ^ (30 : ℕ) ≤ y) :
    y ^ ((2 : ℝ) / 3) * L ^ (10 : ℕ) ≤ y := by
  rcases hy.eq_or_lt with rfl | hypos
  · simp
  calc
    y ^ ((2 : ℝ) / 3) * L ^ (10 : ℕ) ≤
        y ^ ((2 : ℝ) / 3) * y ^ ((1 : ℝ) / 3) := by
      exact mul_le_mul_of_nonneg_left
        (log_pow_ten_le_rpow_one_third hL hy h30)
        (Real.rpow_nonneg hy _)
    _ = y ^ (((2 : ℝ) / 3) + (1 : ℝ) / 3) :=
      (Real.rpow_add hypos _ _).symm
    _ = y := by norm_num

lemma rpow_two_thirds_log_bound {a L y : ℝ}
    (ha : 0 ≤ a) (hL : 1 ≤ L) (hy : 0 ≤ y)
    (h30 : L ^ (30 : ℕ) ≤ y) (hconst : 4800 ≤ a ^ 4 * L ^ 3) :
    200 * y ^ ((2 : ℝ) / 3) * L ^ 3 ≤
      a ^ 4 * y / (24 * L ^ 4) := by
  have hpow7_10 : L ^ (7 : ℕ) ≤ L ^ (10 : ℕ) :=
    pow_le_pow_right₀ hL (by norm_num)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hycore := rpow_two_thirds_mul_log_pow_ten_le hL0 hy h30
  have hscaled : 4800 * (y ^ ((2 : ℝ) / 3) * L ^ 7) ≤ a ^ 4 * y := by
    calc
      4800 * (y ^ ((2 : ℝ) / 3) * L ^ 7) ≤
          (a ^ 4 * L ^ 3) * (y ^ ((2 : ℝ) / 3) * L ^ 7) := by
        exact mul_le_mul_of_nonneg_right hconst
          (mul_nonneg (Real.rpow_nonneg hy _) (pow_nonneg hL0 7))
      _ = a ^ 4 * (y ^ ((2 : ℝ) / 3) * L ^ 10) := by ring
      _ ≤ a ^ 4 * y := mul_le_mul_of_nonneg_left hycore (pow_nonneg ha 4)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  apply (le_div_iff₀ (mul_pos (by norm_num) (pow_pos hLpos 4))).2
  calc
    (200 * y ^ ((2 : ℝ) / 3) * L ^ 3) * (24 * L ^ 4) =
        4800 * (y ^ ((2 : ℝ) / 3) * L ^ 7) := by ring
    _ ≤ a ^ 4 * y := hscaled

/-- The numerical block size is eventually below the explicit PNT lower
bound for the four-prime candidate family, uniformly in `q`. -/
theorem eventually_martinBlockBound_le_candidateLower {ξ : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, 0 < q → InStrongEliminationRange x q →
      (Erdos308.LargePrime.martinBlockBound x q : ℝ) ≤
        (((1 - fourthRoot ξ) * fourthRoot ((x : ℝ) / q) /
            (80 * Real.log (fourthRoot ((x : ℝ) / q)))) ^ 4) / 24 := by
  let a : ℝ := (1 - fourthRoot ξ) / 80
  have hc1 : fourthRoot ξ < 1 := fourthRoot_lt_one hξ1
  have ha : 0 < a := by dsimp [a]; positivity
  have ha4 : 0 < a ^ (4 : ℕ) := pow_pos ha _
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogTop.eventually_ge_atTop
    (max 2 (4800 / a ^ (4 : ℕ)))] with x hlogLarge
  intro q hq hrange
  let L : ℝ := Real.log (x : ℝ)
  let y : ℝ := (x : ℝ) / q
  let t : ℝ := fourthRoot y
  have hL2 : 2 ≤ L := (le_max_left 2 (4800 / a ^ (4 : ℕ))).trans hlogLarge
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxpos : (0 : ℝ) < x := by
    have hxone : 1 < (x : ℝ) :=
      (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ x)).mp hLpos
    linarith
  have hxNat : 0 < x := by exact_mod_cast hxpos
  have hypos : 0 < y := div_pos hxpos hqR
  have htpos : 0 < t := fourthRoot_pos hypos
  have h30 : L ^ (30 : ℕ) ≤ y := by
    exact log_pow_thirty_le_div hq hLpos hrange.2
  have hconst0 : 4800 / a ^ (4 : ℕ) ≤ L :=
    (le_max_right 2 (4800 / a ^ (4 : ℕ))).trans hlogLarge
  have hconstLinear : 4800 ≤ a ^ (4 : ℕ) * L := by
    rw [div_le_iff₀ ha4] at hconst0
    nlinarith
  have hL_le_cube : L ≤ L ^ (3 : ℕ) := by
    simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ (3 : ℕ))
  have hconst : 4800 ≤ a ^ (4 : ℕ) * L ^ (3 : ℕ) :=
    hconstLinear.trans (mul_le_mul_of_nonneg_left hL_le_cube ha4.le)
  have hrealBound :
      200 * y ^ ((2 : ℝ) / 3) * L ^ 3 ≤
        a ^ 4 * y / (24 * L ^ 4) :=
    rpow_two_thirds_log_bound ha.le hL1 hypos.le h30 hconst
  have hqleX : (q : ℝ) ≤ x := by
    calc
      (q : ℝ) ≤ (x : ℝ) * L ^ (-30 : ℝ) := hrange.2
      _ ≤ (x : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)) hxpos.le
      _ = x := mul_one _
  have htq : t ≤ (q : ℝ) := by
    simpa [t, y] using
      (Erdos308.LargePrime.fourthRoot_div_le_of_fifthRoot_le hq hrange.1)
  have htx : t ≤ (x : ℝ) := htq.trans hqleX
  have hlogtpos : 0 < Real.log t := by
    have htlog7 : L ^ (7 : ℕ) ≤ t := by
      simpa [L, y, t] using
        (log_pow_seven_le_fourthRoot_div hq hL1 hrange.2)
    have hLlt : 1 < L := by linarith
    have hOnePow : (1 : ℝ) < L ^ (7 : ℕ) := by
      calc
        (1 : ℝ) < L := hLlt
        _ ≤ L ^ (7 : ℕ) := by
          simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ (7 : ℕ))
    have htone : 1 < t := hOnePow.trans_le htlog7
    exact Real.log_pos htone
  have hlogtle : Real.log t ≤ L := by
    exact Real.log_le_log htpos htx
  have hfrac : a * t / L ≤ a * t / Real.log t :=
    div_le_div_of_nonneg_left (mul_nonneg ha.le htpos.le) hlogtpos hlogtle
  have hpowfrac : (a * t / L) ^ (4 : ℕ) ≤
      (a * t / Real.log t) ^ (4 : ℕ) := by
    exact pow_le_pow_left₀ (by positivity) hfrac _
  have ht4 : t ^ (4 : ℕ) = y := fourthRoot_pow_four hypos.le
  calc
    (Erdos308.LargePrime.martinBlockBound x q : ℝ) ≤
        200 * y ^ ((2 : ℝ) / 3) * L ^ 3 := by
      simpa [L, y] using Erdos308.LargePrime.martinBlockBound_cast_le
        (x := x) (q := q) hxNat
    _ ≤ a ^ 4 * y / (24 * L ^ 4) := hrealBound
    _ = (a * t / L) ^ 4 / 24 := by
      have heq : (a * t / L) ^ 4 / 24 =
          a ^ 4 * y / (24 * L ^ 4) := by
        rw [div_pow, mul_pow, ht4]
        ring
      exact heq.symm
    _ ≤ (a * t / Real.log t) ^ 4 / 24 := by gcongr
    _ = (((1 - fourthRoot ξ) * t / (80 * Real.log t)) ^ 4) / 24 := by
      dsimp [a]
      congr 2
      ring
    _ = (((1 - fourthRoot ξ) * fourthRoot ((x : ℝ) / q) /
          (80 * Real.log (fourthRoot ((x : ℝ) / q)))) ^ 4) / 24 := by
      rfl

lemma q_cast_le_x_of_strongRange {x q : ℕ}
    (hlog : 1 ≤ Real.log (x : ℝ))
    (hrange : InStrongEliminationRange x q) : (q : ℝ) ≤ x := by
  calc
    (q : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) ^ (-30 : ℝ) := hrange.2
    _ ≤ (x : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)) (by positivity)
    _ = x := mul_one _

/-- The stronger logarithmic cutoff used for the uniform construction implies
the `log⁻²²` range in the statement of Lemma 12. -/
lemma strongRange_to_eliminationRange {x q : ℕ}
    (hlog : 1 ≤ Real.log (x : ℝ))
    (hrange : InStrongEliminationRange x q) :
    Erdos308.LargePrime.InEliminationRange x q := by
  refine ⟨hrange.1, hrange.2.trans ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by positivity
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (-30 : ℝ) ≤ -22)) hx0

/-- The two numerical hypotheses in Martin's prescribed subset-sum lemma,
plus the older dispersion threshold, in the concrete `k = 4` form. -/
lemma fourPrime_subsetSum_and_dispersion_thresholds
    {x q : ℕ} (hq : 0 < q) (hL2 : 2 ≤ Real.log (x : ℝ))
    (hLLq2 : 2 ≤ Real.log (Real.log (q : ℝ)))
    (hrange : InStrongEliminationRange x q) :
    let B : ℝ := (x : ℝ) / q
    Real.log q ^ ((3 : ℝ) / 2) /
          Real.log (Real.log q) ^ (2 : ℝ) < B ∧
      200 * (B ^ ((2 : ℝ) / 3) * Real.log q ^ (3 : ℝ) /
          Real.log (Real.log q) ^ ((8 : ℝ) / 3)) <
        Erdos308.LargePrime.martinBlockBound x q ∧
      200 * (Real.log q / Real.log (Real.log q)) ^ (4 : ℕ) <
        Erdos308.LargePrime.martinBlockBound x q := by
  dsimp only
  let L : ℝ := Real.log (x : ℝ)
  let lq : ℝ := Real.log (q : ℝ)
  let llq : ℝ := Real.log lq
  let y : ℝ := (x : ℝ) / q
  let A : ℝ := 200 * y ^ ((2 : ℝ) / 3) * L ^ (3 : ℕ)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLLq : 2 ≤ llq := by simpa [llq, lq] using hLLq2
  have hLLqpos : 0 < llq := by linarith
  have hlqone : 1 < lq := by
    have : 0 < Real.log lq := by simpa [llq] using hLLqpos
    exact (Real.log_pos_iff (by positivity)).mp this
  have hlqpos : 0 < lq := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqleX := q_cast_le_x_of_strongRange hL1 hrange
  have hlqL : lq ≤ L := by
    simpa [lq, L] using Real.log_le_log hqR hqleX
  have hypos : 0 < y := by
    dsimp [y]
    exact div_pos (by
      have hxone : 1 < (x : ℝ) :=
        (Real.log_pos_iff (by positivity : (0 : ℝ) ≤ x)).mp hLpos
      linarith) hqR
  have h30 : L ^ (30 : ℕ) ≤ y := by
    simpa [L, y] using log_pow_thirty_le_div hq hLpos hrange.2
  have hyone : 1 ≤ y := by
    calc
      (1 : ℝ) ≤ L ^ (30 : ℕ) := by
        simpa using pow_le_pow_right₀ hL1 (by norm_num : 0 ≤ (30 : ℕ))
      _ ≤ y := h30
  have hlqPow : lq ^ ((3 : ℝ) / 2) ≤ L ^ (2 : ℕ) := by
    calc
      lq ^ ((3 : ℝ) / 2) ≤ L ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hlqpos.le hlqL (by norm_num)
      _ ≤ L ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L ^ (2 : ℕ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
  have hLLqPowOne : 1 ≤ llq ^ (2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hBsourceLe :
      lq ^ ((3 : ℝ) / 2) / llq ^ (2 : ℝ) ≤ L ^ (2 : ℕ) := by
    calc
      lq ^ ((3 : ℝ) / 2) / llq ^ (2 : ℝ) ≤
          lq ^ ((3 : ℝ) / 2) :=
        div_le_self (Real.rpow_nonneg hlqpos.le _) hLLqPowOne
      _ ≤ L ^ (2 : ℕ) := hlqPow
  have hLpowStrict : L ^ (2 : ℕ) < L ^ (30 : ℕ) :=
    pow_lt_pow_right₀ (by linarith : 1 < L) (by norm_num)
  have hBsource : lq ^ ((3 : ℝ) / 2) / llq ^ (2 : ℝ) < y :=
    hBsourceLe.trans_lt (hLpowStrict.trans_le h30)
  have hlq3 : lq ^ (3 : ℕ) ≤ L ^ (3 : ℕ) :=
    pow_le_pow_left₀ hlqpos.le hlqL _
  have hLLq83 : 2 ≤ llq ^ ((8 : ℝ) / 3) := by
    calc
      (2 : ℝ) ≤ llq := hLLq
      _ = llq ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ llq ^ ((8 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsourceHalf :
      200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ) /
          llq ^ ((8 : ℝ) / 3)) ≤ A / 2 := by
    have hnum : 0 ≤ 200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ)) := by positivity
    calc
      200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ) /
          llq ^ ((8 : ℝ) / 3)) =
          (200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ))) /
            llq ^ ((8 : ℝ) / 3) := by ring
      _ ≤ (200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ))) / 2 :=
        div_le_div_of_nonneg_left hnum (by norm_num) hLLq83
      _ ≤ (200 * (y ^ ((2 : ℝ) / 3) * L ^ (3 : ℕ))) / 2 := by
        gcongr
      _ = A / 2 := by dsimp [A]; ring
  have hA2 : 2 ≤ A := by
    have hy23 : 1 ≤ y ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow hyone (by norm_num)
    have hL3 : 1 ≤ L ^ (3 : ℕ) := by
      simpa using pow_le_pow_right₀ hL1 (by norm_num : 0 ≤ (3 : ℕ))
    dsimp [A]
    nlinarith [mul_le_mul hy23 hL3 (by norm_num : (0 : ℝ) ≤ 1)
      (Real.rpow_nonneg hypos.le _)]
  have hfloor : A <
      (Erdos308.LargePrime.martinBlockBound x q : ℝ) + 1 := by
    simpa only [A, L, y, Erdos308.LargePrime.martinBlockBound]
      using Nat.lt_floor_add_one A
  have hcardSource :
      200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ) /
          llq ^ ((8 : ℝ) / 3)) <
        Erdos308.LargePrime.martinBlockBound x q := by
    calc
      200 * (y ^ ((2 : ℝ) / 3) * lq ^ (3 : ℕ) /
          llq ^ ((8 : ℝ) / 3)) ≤ A / 2 := hsourceHalf
      _ ≤ A - 1 := by linarith
      _ < Erdos308.LargePrime.martinBlockBound x q := by linarith
  have hL20 : L ^ (20 : ℕ) ≤ y ^ ((2 : ℝ) / 3) := by
    calc
      L ^ (20 : ℕ) = (L ^ (30 : ℕ)) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast]
        rw [← Real.rpow_mul hLpos.le]
        norm_num
      _ ≤ y ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (pow_nonneg hLpos.le 30) h30 (by norm_num)
  have htwoL : 2 * L ≤ y ^ ((2 : ℝ) / 3) := by
    calc
      2 * L ≤ L ^ (20 : ℕ) := by
        have hLpow : L ^ (2 : ℕ) ≤ L ^ (20 : ℕ) :=
          pow_le_pow_right₀ hL1 (by norm_num)
        nlinarith [sq_nonneg (L - 1)]
      _ ≤ y ^ ((2 : ℝ) / 3) := hL20
  have hquot : 0 ≤ lq / llq ∧ lq / llq ≤ L := by
    constructor
    · positivity
    · calc
        lq / llq ≤ lq := div_le_self hlqpos.le (by linarith)
        _ ≤ L := hlqL
  have hdispLe : 200 * (lq / llq) ^ (4 : ℕ) ≤ A / 2 := by
    have hpowq : (lq / llq) ^ (4 : ℕ) ≤ L ^ (4 : ℕ) :=
      pow_le_pow_left₀ hquot.1 hquot.2 _
    calc
      200 * (lq / llq) ^ (4 : ℕ) ≤ 200 * L ^ (4 : ℕ) := by gcongr
      _ ≤ A / 2 := by
        dsimp [A]
        have hL3pos : 0 < L ^ (3 : ℕ) := pow_pos hLpos _
        calc
          200 * L ^ (4 : ℕ) = (200 * L ^ 3) * L := by ring
          _ ≤ (200 * L ^ 3) * (y ^ ((2 : ℝ) / 3) / 2) := by
            gcongr
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
            simpa [mul_comm] using htwoL
          _ = 200 * y ^ ((2 : ℝ) / 3) * L ^ 3 / 2 := by ring
  have hdisp : 200 * (lq / llq) ^ (4 : ℕ) <
      Erdos308.LargePrime.martinBlockBound x q := by
    exact hdispLe.trans_lt ((show A / 2 <
      (Erdos308.LargePrime.martinBlockBound x q : ℝ) by
        calc
          A / 2 ≤ A - 1 := by linarith
          _ < _ := by linarith))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [lq, llq, y,
      show Real.log (Real.log (q : ℝ)) ^ (2 : ℝ) =
          Real.log (Real.log (q : ℝ)) ^ (2 : ℕ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]] using hBsource
  · simpa only [lq, llq, y,
      show Real.log (q : ℝ) ^ (3 : ℝ) =
          Real.log (q : ℝ) ^ (3 : ℕ) by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]] using hcardSource
  · simpa only [lq, llq] using hdisp

/-! ## A Chebyshev-width candidate band

For Problem 308 we only need a fixed, very wide multiplicative prime band.
This avoids importing the effective prime-number-theorem package used by the
sharper `Erdos285` development. -/

/-- Lower endpoint for the auxiliary-prime band. -/
def crootCandidateRatio : ℝ := 2 / 5

/-- Corresponding lower endpoint for the products of four primes. -/
def crootIntervalRatio : ℝ := crootCandidateRatio ^ 4

lemma fourthRoot_crootIntervalRatio :
    fourthRoot crootIntervalRatio = crootCandidateRatio := by
  norm_num [crootIntervalRatio, crootCandidateRatio, fourthRoot]

lemma primeBand_card_eq {c t : ℝ} (_hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ht : 0 ≤ t) :
    ((primeBand c t).card : ℝ) =
      Nat.primeCounting ⌊t⌋₊ - Nat.primeCounting ⌊c * t⌋₊ := by
  have hct : c * t ≤ t := by nlinarith
  have hfloor : ⌊c * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hct
  have hsub : Nat.primesLE ⌊c * t⌋₊ ⊆ Nat.primesLE ⌊t⌋₊ :=
    Nat.primesLE_mono hfloor
  rw [primeBand, Finset.card_sdiff_of_subset hsub,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  rw [Nat.cast_sub (Nat.monotone_primeCounting hfloor)]

lemma primeBand_card_le_candidatePrimes_card_add_one (p : ℕ) (c t : ℝ) :
    (primeBand c t).card ≤ (candidatePrimes p c t).card + 1 := by
  by_cases hp : p ∈ primeBand c t
  · rw [candidatePrimes, Finset.card_erase_of_mem hp]
    have := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  · simp [candidatePrimes, hp]

lemma eventually_log_add_two_le_one_hundredth :
    ∀ᶠ t : ℝ in atTop, Real.log (t + 2) ≤ t / 100 := by
  filter_upwards [eventually_ge_atTop (50000 : ℝ)] with t ht
  have ht2 : 0 ≤ t + 2 := by linarith
  have hlog : Real.log (t + 2) ≤ (t + 2) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
    Real.log_le_rpow_div ht2 (by norm_num)
  rw [show (t + 2) ^ ((1 : ℝ) / 2) = Real.sqrt (t + 2) by
    rw [Real.sqrt_eq_rpow]] at hlog
  have hsqrt : 0 ≤ Real.sqrt (t + 2) := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt (t + 2) ^ 2 = t + 2 := Real.sq_sqrt ht2
  have hquad : 200 * Real.sqrt (t + 2) ≤ t := by
    nlinarith [sq_nonneg (t - 50000)]
  norm_num at hlog
  linarith

/-- Chebyshev's elementary bounds give enough primes in the fixed interval
`(2t/5,t]` for the qualitative Croot construction. -/
theorem eventually_primeBand_card_lower_croot :
    ∀ᶠ t : ℝ in atTop,
      (1 - crootCandidateRatio) * t / (20 * Real.log t) ≤
        ((primeBand crootCandidateRatio t).card : ℝ) := by
  have hscale : Tendsto (fun t : ℝ ↦ crootCandidateRatio * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num [crootCandidateRatio])
  have hupper := hscale.eventually
    (Chebyshev.eventually_primeCounting_le (ε := (1 / 100 : ℝ)) (by norm_num))
  filter_upwards [eventually_ge_atTop (50000 : ℝ),
    eventually_log_add_two_le_one_hundredth,
    Real.tendsto_log_atTop.eventually_ge_atTop (14 : ℝ), hupper]
      with t ht hlogadd hlogt hpiUpper
  have htpos : 0 < t := by linarith
  have hlogpos : 0 < Real.log t := by linarith
  have hpiLowerRaw := Chebyshev.pi_ge' (show 1 < t by linarith)
  have htminus : (99 / 100 : ℝ) * t ≤ t - 1 := by nlinarith
  have hlowerNumerator : (2 / 3 : ℝ) * t ≤
      (t - 1) * Real.log 2 - Real.log (t + 2) := by
    have hlog2 := Real.log_two_gt_d9
    nlinarith
  have hpiLower : (2 / 3 : ℝ) * (t / Real.log t) ≤
      Nat.primeCounting ⌊t⌋₊ := by
    calc
      (2 / 3 : ℝ) * (t / Real.log t) =
          ((2 / 3 : ℝ) * t) / Real.log t := by ring
      _ ≤ (((t - 1) * Real.log 2 - Real.log (t + 2)) / Real.log t) :=
        (div_le_div_iff_of_pos_right hlogpos).2 hlowerNumerator
      _ ≤ Nat.primeCounting ⌊t⌋₊ := hpiLowerRaw
  have hlogFiveHalves : Real.log (5 / 2 : ℝ) < 7 / 5 := by
    have hlt : Real.log (5 / 2 : ℝ) < Real.log 4 := by
      exact Real.strictMonoOn_log
        (by norm_num) (by norm_num) (by norm_num)
    rw [Real.log_four_eq] at hlt
    nlinarith [Real.log_two_lt_d9]
  have hlogScaled : (9 / 10 : ℝ) * Real.log t ≤
      Real.log (crootCandidateRatio * t) := by
    rw [show crootCandidateRatio * t = t / (5 / 2 : ℝ) by
      simp [crootCandidateRatio]; ring,
      Real.log_div htpos.ne' (by norm_num : (5 / 2 : ℝ) ≠ 0)]
    linarith
  have hlogScaledPos : 0 < Real.log (crootCandidateRatio * t) :=
    (mul_pos (by norm_num) hlogpos).trans_le hlogScaled
  have hcoeff : Real.log 4 + 1 / 100 < (7 / 5 : ℝ) := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_lt_d9]
  have hpiUpper' : (Nat.primeCounting
      ⌊crootCandidateRatio * t⌋₊ : ℝ) ≤
      (28 / 45 : ℝ) * (t / Real.log t) := by
    calc
      (Nat.primeCounting ⌊crootCandidateRatio * t⌋₊ : ℝ) ≤
          (Real.log 4 + 1 / 100) * (crootCandidateRatio * t) /
            Real.log (crootCandidateRatio * t) := hpiUpper
      _ ≤ (Real.log 4 + 1 / 100) * (crootCandidateRatio * t) /
            ((9 / 10 : ℝ) * Real.log t) := by
        have hnum : 0 ≤ (Real.log 4 + 1 / 100) *
            (crootCandidateRatio * t) := by
          have : 0 ≤ Real.log 4 + 1 / 100 := by
            rw [Real.log_four_eq]
            nlinarith [Real.log_two_gt_d9]
          exact mul_nonneg this
            (mul_nonneg (by norm_num [crootCandidateRatio]) htpos.le)
        exact div_le_div_of_nonneg_left
          hnum
          (mul_pos (by norm_num) hlogpos) hlogScaled
      _ ≤ (28 / 45 : ℝ) * (t / Real.log t) := by
        rw [crootCandidateRatio]
        have ht0 : 0 ≤ t := htpos.le
        have hden : 0 < (9 / 10 : ℝ) * Real.log t :=
          mul_pos (by norm_num) hlogpos
        rw [div_le_iff₀ hden]
        field_simp [hlogpos.ne']
        nlinarith
  rw [primeBand_card_eq (by norm_num [crootCandidateRatio])
    (by norm_num [crootCandidateRatio]) htpos.le]
  calc
    (1 - crootCandidateRatio) * t / (20 * Real.log t) ≤
        ((2 / 3 : ℝ) - 28 / 45) * (t / Real.log t) := by
      calc
        (1 - crootCandidateRatio) * t / (20 * Real.log t) =
            ((1 - crootCandidateRatio) / 20) * (t / Real.log t) := by ring
        _ ≤ ((2 / 3 : ℝ) - 28 / 45) * (t / Real.log t) := by
          gcongr
          norm_num [crootCandidateRatio]
    _ = (2 / 3 : ℝ) * (t / Real.log t) -
        (28 / 45 : ℝ) * (t / Real.log t) := by ring
    _ ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) -
        Nat.primeCounting ⌊crootCandidateRatio * t⌋₊ :=
      sub_le_sub hpiLower hpiUpper'

theorem eventually_candidatePrimes_card_lower_croot :
    ∀ᶠ t : ℝ in atTop, ∀ p : ℕ,
      (1 - crootCandidateRatio) * t / (40 * Real.log t) ≤
        ((candidatePrimes p crootCandidateRatio t).card : ℝ) := by
  have hgrowth : Tendsto
      (fun t : ℝ ↦ (1 - crootCandidateRatio) * t / (40 * Real.log t))
      atTop atTop := by
    have h := (Real.tendsto_exp_div_pow_atTop 1).const_mul_atTop
      (show 0 < (1 - crootCandidateRatio) / 40 by
        norm_num [crootCandidateRatio])
    refine (h.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, pow_one]
    rw [Real.exp_log ht]
    ring
  filter_upwards [eventually_primeBand_card_lower_croot,
    hgrowth.eventually_ge_atTop 1, eventually_gt_atTop 2]
      with t hband hgrow ht
  intro p
  have hcardRel : ((primeBand crootCandidateRatio t).card : ℝ) ≤
      (candidatePrimes p crootCandidateRatio t).card + 1 := by
    exact_mod_cast primeBand_card_le_candidatePrimes_card_add_one p
      crootCandidateRatio t
  have htwice :
      2 * ((1 - crootCandidateRatio) * t / (40 * Real.log t)) =
        (1 - crootCandidateRatio) * t / (20 * Real.log t) := by ring
  rw [← htwice] at hband
  linarith

theorem eventually_rawCandidates_card_lower_croot :
    ∀ᶠ t : ℝ in atTop, ∀ p : ℕ,
      (((1 - crootCandidateRatio) * t / (80 * Real.log t)) ^ 4) / 24 ≤
        ((rawCandidates p crootCandidateRatio t).card : ℝ) := by
  have hgrowth : Tendsto
      (fun t : ℝ ↦ (1 - crootCandidateRatio) * t / (40 * Real.log t))
      atTop atTop := by
    have h := (Real.tendsto_exp_div_pow_atTop 1).const_mul_atTop
      (show 0 < (1 - crootCandidateRatio) / 40 by
        norm_num [crootCandidateRatio])
    refine (h.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, pow_one]
    rw [Real.exp_log ht]
    ring
  filter_upwards [eventually_candidatePrimes_card_lower_croot,
    hgrowth.eventually_ge_atTop 8, eventually_gt_atTop 2]
      with t hprime hgrowth8 ht
  intro p
  let A : ℝ := (1 - crootCandidateRatio) * t / (40 * Real.log t)
  have hcard8 : 8 ≤ (candidatePrimes p crootCandidateRatio t).card := by
    exact_mod_cast hgrowth8.trans (hprime p)
  have hhalf : (1 - crootCandidateRatio) * t / (80 * Real.log t) ≤
      (((candidatePrimes p crootCandidateRatio t).card + 1 - 4 : ℕ) : ℝ) := by
    have hhalfCard : (1 - crootCandidateRatio) * t / (80 * Real.log t) ≤
        ((candidatePrimes p crootCandidateRatio t).card : ℝ) / 2 := by
      calc
        _ = A / 2 := by dsimp [A]; ring
        _ ≤ _ := by gcongr; exact hprime p
    rw [show (candidatePrimes p crootCandidateRatio t).card + 1 - 4 =
      (candidatePrimes p crootCandidateRatio t).card - 3 by omega,
      Nat.cast_sub (by omega)]
    push_cast
    have hc8 : (8 : ℝ) ≤ (candidatePrimes p crootCandidateRatio t).card := by
      exact_mod_cast hcard8
    nlinarith
  calc
    (((1 - crootCandidateRatio) * t / (80 * Real.log t)) ^ 4) / 24 ≤
        (((((candidatePrimes p crootCandidateRatio t).card + 1 - 4 : ℕ) : ℝ) ^ 4) /
          24) := by
      have hbase : 0 ≤
          (1 - crootCandidateRatio) * t / (80 * Real.log t) := by
        exact div_nonneg
          (mul_nonneg (by norm_num [crootCandidateRatio]) (by linarith))
          (mul_nonneg (by norm_num) (Real.log_pos (by linarith)).le)
      gcongr
    _ ≤ ((rawCandidates p crootCandidateRatio t).card : ℝ) := by
      have hraw := rawCandidates_card_lower p crootCandidateRatio t
      norm_num at hraw
      exact hraw

theorem eventually_exists_rawCandidates_subset_croot :
    ∀ᶠ t : ℝ in atTop, ∀ (p C : ℕ),
      (C : ℝ) ≤
        (((1 - crootCandidateRatio) * t / (80 * Real.log t)) ^ 4) / 24 →
      ∃ M ⊆ rawCandidates p crootCandidateRatio t, M.card = C := by
  filter_upwards [eventually_rawCandidates_card_lower_croot] with t ht
  intro p C hC
  apply Finset.exists_subset_card_eq
  exact_mod_cast hC.trans (ht p)

theorem eventually_rawCandidates_subset_at_elimination_scale_croot :
    ∀ᶠ x : ℕ in atTop, ∀ (q p C : ℕ), 0 < q →
      (q : ℝ) ≤ x * Real.log x ^ (-30 : ℝ) →
      (C : ℝ) ≤
        (((1 - fourthRoot crootIntervalRatio) * fourthRoot ((x : ℝ) / q) /
            (80 * Real.log (fourthRoot ((x : ℝ) / q)))) ^ 4) / 24 →
      ∃ M ⊆ rawCandidates p (fourthRoot crootIntervalRatio)
          (fourthRoot ((x : ℝ) / q)), M.card = C := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    eventually_exists_rawCandidates_subset_croot
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogTop.eventually_ge_atTop (max T 1)] with x hlogMax
  intro q p C hq hupper hC
  have hlog : 1 ≤ Real.log (x : ℝ) := (le_max_right T 1).trans hlogMax
  have hxT : T ≤ Real.log (x : ℝ) ^ (7 : ℕ) := by
    calc
      T ≤ Real.log (x : ℝ) := (le_max_left T 1).trans hlogMax
      _ ≤ Real.log (x : ℝ) ^ (7 : ℕ) := by
        simpa using pow_le_pow_right₀ hlog (by norm_num : 1 ≤ (7 : ℕ))
  have htT : T ≤ fourthRoot ((x : ℝ) / q) :=
    hxT.trans (log_pow_seven_le_fourthRoot_div hq hlog hupper)
  rw [fourthRoot_crootIntervalRatio] at hC ⊢
  exact hT _ htT p C hC

/-! ## Final fixed-band candidate family -/

theorem eventually_exists_croot_candidate_family :
    ∀ᶠ x : ℕ in atTop, ∀ (p ν : ℕ), p.Prime → 0 < ν →
      InStrongEliminationRange x (p ^ ν) →
      ∃ M : Finset ℕ,
        M.card = Erdos308.LargePrime.martinBlockBound x (p ^ ν) ∧
        M ⊆ rawCandidates p (fourthRoot crootIntervalRatio)
          (fourthRoot ((x : ℝ) / (p ^ ν : ℕ))) ∧
        ∀ residue : ZMod (p ^ ν), ∃ K : Finset ℕ,
          K ⊆ M ∧
          K.card ≤ Erdos308.LargePrime.martinBlockBound x (p ^ ν) ∧
          K.sum (fun m ↦ ((m : ZMod (p ^ ν))⁻¹)) = residue := by
  have hExtract := eventually_rawCandidates_subset_at_elimination_scale_croot
  have hCandidateBound :=
    eventually_martinBlockBound_le_candidateLower (ξ := crootIntervalRatio)
      (by norm_num [crootIntervalRatio, crootCandidateRatio])
      (by norm_num [crootIntervalRatio, crootCandidateRatio])
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllTop : Tendsto
      (fun q : ℕ ↦ Real.log (Real.log (q : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨Qll, hQll⟩ := eventually_atTop.1
    (hllTop.eventually_ge_atTop (2 : ℝ))
  obtain ⟨Qsubset, hQsubset⟩ := eventually_atTop.1
    (Erdos285.SubsetSum.eventually_bounded_inverse_subset_sum_of_martin_hypotheses
      4 (by omega))
  let Q : ℕ := max Qll Qsubset
  have hrootTop : Tendsto (fun x : ℕ ↦
      (x : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 5)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hExtract, hCandidateBound,
    hlogTop.eventually_ge_atTop 2,
    hrootTop.eventually_ge_atTop (Q : ℝ)]
      with x hExtractX hBoundX hlogX hrootQ
  intro p ν hp hν hrange
  let q : ℕ := p ^ ν
  have hq : 0 < q := pow_pos hp.pos ν
  have hQq : Q ≤ q := by exact_mod_cast (hrootQ.trans hrange.1)
  have hllq : 2 ≤ Real.log (Real.log (q : ℝ)) :=
    hQll q ((le_max_left Qll Qsubset).trans hQq)
  have hthreshold := fourPrime_subsetSum_and_dispersion_thresholds
    hq hlogX hllq hrange
  obtain ⟨M, hM, hMcard⟩ := hExtractX q p
    (Erdos308.LargePrime.martinBlockBound x q) hq hrange.2
      (hBoundX q hq hrange)
  have hx : 0 < x := by
    have hlogpos : 0 < Real.log (x : ℝ) := by linarith
    have hxone : 1 < x := by
      exact_mod_cast ((Real.log_pos_iff (by positivity : (0 : ℝ) ≤ x)).mp hlogpos)
    omega
  have hMsource : ∀ m ∈ M,
      (m : ℝ) < (x : ℝ) / q ∧
        Erdos285.Dispersion.IsKPrimeProductAway 4 q m := by
    intro m hm
    exact ⟨rawCandidate_lt_eliminationScale hx hp (hM hm),
      rawCandidate_isKPrimeProductAway (ν := ν) hp (hM hm)⟩
  have hBpos : 0 < (x : ℝ) / q := by positivity
  have hsurj := hQsubset q ((le_max_right Qll Qsubset).trans hQq)
    (Erdos308.LargePrime.martinBlockBound x q) ((x : ℝ) / q) M
    (by simp [hMcard]) hBpos
    (by
      convert hthreshold.1 using 1
      norm_num [Real.rpow_natCast])
    (by
      rw [hMcard]
      convert hthreshold.2.1 using 1
      norm_num [Real.rpow_natCast])
    hMsource
  exact ⟨M, hMcard, hM, hsurj⟩

theorem eventually_crootStepData :
    ∀ᶠ x : ℕ in atTop, ∀ (q : ℕ) (r : ℚ), IsPrimePow q →
      InStrongEliminationRange x q →
      q ∈ Erdos285.PrimePowers.primePowerParts r.den →
      (∀ ℓ : ℕ, IsPrimePow ℓ → ℓ ∣ r.den / q → ℓ < q) →
      ∃ M : Finset ℕ,
        Erdos308.LargePrime.CandidateData crootIntervalRatio x q r M ∧
        Erdos308.LargePrime.BoundedInverseSubsetSurjective
          q (Erdos308.LargePrime.martinBlockBound x q) M := by
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exists_croot_candidate_family,
    eventually_ge_atTop 1, hlogTop.eventually_ge_atTop 1]
      with x hfamily hx hlog
  intro q r hqpp hrange hqpart hcofactor
  rcases (isPrimePow_nat_iff q).mp hqpp with ⟨p, ν, hp, hν, rfl⟩
  obtain ⟨M, hcard, hM, hsurj⟩ :=
    hfamily p ν hp hν hrange
  refine ⟨M, ?_, ?_⟩
  · exact Erdos308.LargePrime.candidateData_of_rawCandidateFamily
      (by norm_num [crootIntervalRatio, crootCandidateRatio])
      (by norm_num [crootIntervalRatio, crootCandidateRatio])
      (by omega) hp hν
      (strongRange_to_eliminationRange hlog hrange)
      hqpart hM hcofactor
  · exact hsurj

end

end Numerics

/-! ### Upstream module `ErdosProblems/Erdos308/CrootRemoval.lean` -/

/-!
# Erdős 308: Croot's large-prime-power removal stage

This is the finite descent used in the proof of the eventual initial-interval
theorem.  It deliberately contains the required residual bookkeeping locally:
the corresponding older module has an unrelated dependency on a PNT package
which is not part of this proof.
-/

namespace CrootRemoval

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos285 Erdos285.PrimePowers Erdos285.RoughCounts

/-! ## Smooth initial sets and residual states -/

def initialSmoothBlock (alpha : ℝ) (x : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊alpha * (x : ℝ)⌋₊ x).filter (UnitFractions.is_smooth z)

@[simp] lemma mem_initialSmoothBlock {alpha z : ℝ} {x n : ℕ} :
    n ∈ initialSmoothBlock alpha x z ↔
      ⌊alpha * (x : ℝ)⌋₊ < n ∧ n ≤ x ∧ UnitFractions.is_smooth z n := by
  simp [initialSmoothBlock, and_assoc]

lemma initialSmoothBlock_zero_not_mem (alpha z : ℝ) (x : ℕ) :
    0 ∉ initialSmoothBlock alpha x z := by
  intro h
  have := (mem_initialSmoothBlock.mp h).1
  omega

lemma initialSmoothBlock_lower {alpha z : ℝ} {x n : ℕ}
    (_halpha : 0 ≤ alpha) (hn : n ∈ initialSmoothBlock alpha x z) :
    alpha * (x : ℝ) < n :=
  Nat.lt_of_floor_lt (mem_initialSmoothBlock.mp hn).1

def initialApproximationState (alpha : ℝ) (x : ℕ) (z : ℝ) :
    Erdos285.ApproximationState where
  selected := initialSmoothBlock alpha x z
  used := initialSmoothBlock alpha x z

structure ResidualApproximationState (r : ℚ) where
  terms : Erdos285.ApproximationState
  residual : ℚ
  balance : UnitFractions.rec_sum terms.selected + residual = r

def ResidualApproximationState.Coherent {r : ℚ}
    (s : ResidualApproximationState r) : Prop :=
  s.terms.selected ⊆ s.terms.used

def residualDelta (d : Erdos285.ApproximationStep) : ℚ :=
  UnitFractions.rec_sum d.remove - UnitFractions.rec_sum d.add

def ResidualApproximationState.applyStep {r : ℚ}
    (s : ResidualApproximationState r) (d : Erdos285.ApproximationStep)
    (hd : d.Valid s.terms) : ResidualApproximationState r where
  terms := s.terms.applyStep d
  residual := s.residual + residualDelta d
  balance := by
    change UnitFractions.rec_sum (s.terms.applyStep d).selected +
      (s.residual + (UnitFractions.rec_sum d.remove - UnitFractions.rec_sum d.add)) = r
    linarith [s.balance, hd.rec_sum_balance]

lemma ResidualApproximationState.Coherent.applyStep {r : ℚ}
    {s : ResidualApproximationState r} {d : Erdos285.ApproximationStep}
    (hd : d.Valid s.terms) :
    (s.applyStep d hd).Coherent :=
  hd.selected_subset_used_after

def ResidualApproximationState.primePowerMeasure {r : ℚ}
    (s : ResidualApproximationState r) : ℕ :=
  largestPrimePowerPart s.residual.den

def eliminationRemovalStep (U : Finset ℕ) : Erdos285.ApproximationStep where
  remove := U
  add := ∅

lemma eliminationRemovalStep_valid {r : ℚ} {s : ResidualApproximationState r}
    (hs : s.Coherent) {U : Finset ℕ} (hU : U ⊆ s.terms.selected) :
    (eliminationRemovalStep U).Valid s.terms := by
  refine ⟨hs, hU, ?_⟩
  simp [eliminationRemovalStep]

lemma eliminationRemovalStep_selected {r : ℚ} {s : ResidualApproximationState r}
    {U : Finset ℕ} (hs : s.Coherent) (hU : U ⊆ s.terms.selected) :
    (s.applyStep (eliminationRemovalStep U)
      (eliminationRemovalStep_valid hs hU)).terms.selected =
        s.terms.selected \ U := by
  simp [ResidualApproximationState.applyStep, Erdos285.ApproximationState.applyStep,
    eliminationRemovalStep]

lemma eliminationRemovalStep_residual {r : ℚ} {s : ResidualApproximationState r}
    {U : Finset ℕ} (hs : s.Coherent) (hU : U ⊆ s.terms.selected) :
    (s.applyStep (eliminationRemovalStep U)
      (eliminationRemovalStep_valid hs hU)).residual =
      s.residual + UnitFractions.rec_sum U := by
  simp [ResidualApproximationState.applyStep, residualDelta,
    eliminationRemovalStep]

def AvailableBelow (base : Finset ℕ) {r : ℚ}
    (s : ResidualApproximationState r) : Prop :=
  ∀ n ∈ base,
    largestPrimePowerPart n ≤ s.primePowerMeasure → n ∈ s.terms.selected

lemma AvailableBelow.eliminationRemovalStep
    {base : Finset ℕ} {r : ℚ} {s : ResidualApproximationState r}
    (havail : AvailableBelow base s) (hs : s.Coherent)
    {U : Finset ℕ} (hU : U ⊆ s.terms.selected)
    (htag : ∀ n ∈ U, largestPrimePowerPart n = s.primePowerMeasure)
    (hdesc :
      (s.applyStep (eliminationRemovalStep U)
        (eliminationRemovalStep_valid hs hU)).primePowerMeasure <
          s.primePowerMeasure) :
    AvailableBelow base
      (s.applyStep (eliminationRemovalStep U)
        (eliminationRemovalStep_valid hs hU)) := by
  intro n hnbase hntag
  have hnold : n ∈ s.terms.selected :=
    havail n hnbase (hntag.trans hdesc.le)
  rw [eliminationRemovalStep_selected hs hU, Finset.mem_sdiff]
  refine ⟨hnold, ?_⟩
  intro hnU
  have := htag n hnU
  omega

/-! ## Smooth-denominator facts -/

lemma isSmooth_of_largestPrimePowerPart_le
    {z : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hmax : (largestPrimePowerPart n : ℝ) ≤ z) :
    UnitFractions.is_smooth z n := by
  intro q hqpp hqdiv
  have hqexact : ∃ exactPart : ℕ,
      exactPart ∈ primePowerParts n ∧ q ∣ exactPart := by
    rcases (isPrimePow_nat_iff q).1 hqpp with ⟨p, k, hp, hk, rfl⟩
    let exactPart := p ^ n.factorization p
    have hkle : k ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn).1 hqdiv
    have hfac : n.factorization p ≠ 0 := Nat.ne_zero_of_lt (hk.trans_le hkle)
    refine ⟨exactPart, (mem_primePowerParts hn).2 ?_, ?_⟩
    · refine ⟨hp.isPrimePow.pow hfac, ?_, ?_⟩
      · dsimp [exactPart]
        simpa using Nat.ordProj_dvd n p
      · dsimp [exactPart]
        exact ((UnitFractions.factorization_eq_iff (n := n) hp hfac).2 rfl).2
    · dsimp [exactPart]
      exact pow_dvd_pow p hkle
  obtain ⟨exactPart, hpart, hqpart⟩ := hqexact
  have hpartpos : 0 < exactPart := ((mem_primePowerParts hn).1 hpart).1.pos
  have hqle : (q : ℝ) ≤ exactPart := by
    exact_mod_cast Nat.le_of_dvd hpartpos hqpart
  have hpartmax : (exactPart : ℝ) ≤ largestPrimePowerPart n := by
    exact_mod_cast le_largestPrimePowerPart hpart
  exact hqle.trans (hpartmax.trans hmax)

lemma recSum_den_isSmooth {y : ℝ} {A : Finset ℕ}
    (hzero : ∀ n ∈ A, n ≠ 0)
    (hsmooth : ∀ n ∈ A, UnitFractions.is_smooth y n) :
    UnitFractions.is_smooth y (UnitFractions.rec_sum A).den := by
  intro q hq hqden
  have hqlcm : q ∣ A.lcm id :=
    hqden.trans (Erdos285.PrimePowers.recSum_den_dvd_lcm A)
  obtain ⟨n, hn, hqn⟩ :=
    Erdos308.LargePrime.isPrimePow_dvd_finsetLcm hq hzero hqlcm
  exact hsmooth n hn q hq hqn

lemma sub_recSum_den_isSmooth {y : ℝ} (rho : ℚ) {A : Finset ℕ}
    (hrho : UnitFractions.is_smooth y rho.den)
    (hzero : ∀ n ∈ A, n ≠ 0)
    (hA : ∀ n ∈ A, UnitFractions.is_smooth y n) :
    UnitFractions.is_smooth y (rho - UnitFractions.rec_sum A).den := by
  have hsum := recSum_den_isSmooth hzero hA
  intro q hq hqden
  have hqLcm : q ∣ Nat.lcm rho.den (UnitFractions.rec_sum A).den :=
    hqden.trans (Rat.sub_den_dvd_lcm rho (UnitFractions.rec_sum A))
  rcases Erdos308.LargePrime.isPrimePow_dvd_lcm hq rho.den_ne_zero
      (UnitFractions.rec_sum A).den_ne_zero hqLcm with hqrho | hqsum
  · exact hrho q hq hqrho
  · exact hsum q hq hqsum

lemma largestPrimePowerPart_le_floor_of_isSmooth
    {y : ℝ} {n : ℕ}
    (hsmooth : UnitFractions.is_smooth y n) :
    largestPrimePowerPart n ≤ ⌊y⌋₊ := by
  by_cases hn : 2 ≤ n
  · have hmem := largestPrimePowerPart_mem hn
    have hspec := (mem_primePowerParts (by omega : n ≠ 0)).mp hmem
    exact Nat.le_floor (hsmooth _ hspec.1 hspec.2.1)
  · have hempty : primePowerParts n = ∅ :=
      primePowerParts_empty_iff.mpr (Nat.lt_of_not_ge hn)
    simp [largestPrimePowerPart, hempty]

/-! ## One Croot removal step -/

theorem croot_eliminationRemovalStep
    {r : ℚ} {alpha xi z : ℝ} {x : ℕ}
    {s : ResidualApproximationState r} {M : Finset ℕ}
    (hs : s.Coherent)
    (havail : AvailableBelow (initialSmoothBlock alpha x z) s)
    (hdata : Erdos308.LargePrime.CandidateData xi x s.primePowerMeasure
      (-s.residual) M)
    (hsurj : Erdos308.LargePrime.BoundedInverseSubsetSurjective
      s.primePowerMeasure
      (Erdos308.LargePrime.martinBlockBound x s.primePowerMeasure) M)
    (hxi : (⌊alpha * (x : ℝ)⌋₊ : ℝ) < xi * x)
    (hqz : (s.primePowerMeasure : ℝ) ≤ z) :
    ∃ U : Finset ℕ,
      U.card ≤ Erdos308.LargePrime.martinBlockBound x s.primePowerMeasure ∧
      U ⊆ initialSmoothBlock alpha x z ∧
      ∃ hp : (eliminationRemovalStep U).Valid s.terms,
        (s.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
          s.primePowerMeasure ∧
        AvailableBelow (initialSmoothBlock alpha x z)
          (s.applyStep (eliminationRemovalStep U) hp) := by
  obtain ⟨U, hUcard, hUint, hUtag, -, hdescNeg⟩ :=
    Erdos308.LargePrime.largePrimePowerElimination hdata hsurj
  have hqspec :=
    (mem_primePowerParts (-s.residual).den_ne_zero).mp hdata.q_part
  have hqpos : 0 < s.primePowerMeasure := hqspec.1.pos
  have hz : 0 ≤ z :=
    (by exact_mod_cast hqpos.le : (0 : ℝ) ≤ s.primePowerMeasure).trans hqz
  have hUbase : U ⊆ initialSmoothBlock alpha x z := by
    intro u hu
    apply mem_initialSmoothBlock.mpr
    have huLowerR : (⌊alpha * (x : ℝ)⌋₊ : ℝ) < u :=
      hxi.trans_le (hUint u hu).1
    have huLower : ⌊alpha * (x : ℝ)⌋₊ < u := by exact_mod_cast huLowerR
    have huUpper : u ≤ x := by exact_mod_cast (hUint u hu).2
    have hu0 : u ≠ 0 := by omega
    have huSmooth : UnitFractions.is_smooth z u := by
      apply isSmooth_of_largestPrimePowerPart_le hu0
      rw [hUtag u hu]
      exact hqz
    exact ⟨huLower, huUpper, huSmooth⟩
  have hUselected : U ⊆ s.terms.selected := by
    intro u hu
    exact havail u (hUbase hu) (by rw [hUtag u hu])
  let hp : (eliminationRemovalStep U).Valid s.terms :=
    eliminationRemovalStep_valid hs hUselected
  have hresidual :
      (s.applyStep (eliminationRemovalStep U) hp).residual =
        s.residual + UnitFractions.rec_sum U :=
    eliminationRemovalStep_residual hs hUselected
  have hdenEq :
      ((-s.residual) - UnitFractions.rec_sum U).den =
        (s.residual + UnitFractions.rec_sum U).den := by
    have heq : (-s.residual) - UnitFractions.rec_sum U =
        -(s.residual + UnitFractions.rec_sum U) := by ring
    rw [heq, Rat.den_neg_eq_den]
  have hdesc :
      (s.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
        s.primePowerMeasure := by
    rw [ResidualApproximationState.primePowerMeasure, hresidual, ← hdenEq]
    exact hdescNeg
  exact ⟨U, hUcard, hUbase, hp, hdesc,
    havail.eliminationRemovalStep hs hUselected hUtag hdesc⟩

/-! ## Well-founded descent with exact bookkeeping -/

def totalEliminationBudget (x Q : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (Q + 1), Erdos308.LargePrime.martinBlockBound x q

lemma largestPrimePowerPart_mem_of_pos {n : ℕ}
    (hpos : 0 < largestPrimePowerPart n) :
    largestPrimePowerPart n ∈ primePowerParts n := by
  apply largestPrimePowerPart_mem
  by_contra hn
  have hempty : primePowerParts n = ∅ :=
    primePowerParts_empty_iff.mpr (Nat.lt_of_not_ge hn)
  rw [largestPrimePowerPart, hempty] at hpos
  simp at hpos

lemma primePower_dvd_cofactor_lt_largest
    {t : ℚ} {q ell : ℕ}
    (hqpart : q ∈ primePowerParts t.den)
    (hmax : largestPrimePowerPart t.den = q)
    (hellpp : IsPrimePow ell) (helldiv : ell ∣ t.den / q) : ell < q := by
  have hqspec := (mem_primePowerParts t.den_ne_zero).mp hqpart
  have hellden : ell ∣ t.den :=
    helldiv.trans (Nat.div_dvd_of_dvd hqspec.2.1)
  have hsmooth : UnitFractions.is_smooth (q : ℝ) t.den := by
    apply isSmooth_of_largestPrimePowerPart_le t.den_ne_zero
    rw [hmax]
  have hellle : ell ≤ q := by exact_mod_cast hsmooth ell hellpp hellden
  have hellne : ell ≠ q := by
    intro heq
    subst ell
    have hqone := Nat.eq_one_of_dvd_coprimes hqspec.2.2 dvd_rfl helldiv
    exact hqspec.1.ne_one hqone
  exact lt_of_le_of_ne hellle hellne

structure RemovalDescentOutcome
    (base : Finset ℕ) (x y : ℕ) {r : ℚ}
    (start : ResidualApproximationState r) where
  final : ResidualApproximationState r
  removed : Finset ℕ
  coherent : final.Coherent
  available : AvailableBelow base final
  measure_le : final.primePowerMeasure ≤ y
  removed_subset_base : removed ⊆ base
  removed_subset_selected : removed ⊆ start.terms.selected
  selected_eq : final.terms.selected = start.terms.selected \ removed
  used_eq : final.terms.used = start.terms.used
  residual_eq : final.residual = start.residual + UnitFractions.rec_sum removed
  card_le : removed.card ≤ totalEliminationBudget x start.primePowerMeasure

lemma eliminationRemovalStep_used {r : ℚ} {s : ResidualApproximationState r}
    {U : Finset ℕ} (hs : s.Coherent) (hU : U ⊆ s.terms.selected) :
    (s.applyStep (eliminationRemovalStep U)
      (eliminationRemovalStep_valid hs hU)).terms.used = s.terms.used := by
  simp [ResidualApproximationState.applyStep, Erdos285.ApproximationState.applyStep,
    eliminationRemovalStep]

noncomputable def exists_removalDescentOutcome
    (base : Finset ℕ) (x y measureBound : ℕ) {r : ℚ}
    (start : ResidualApproximationState r) (hcoh : start.Coherent)
    (havail : AvailableBelow base start)
    (hbound : start.primePowerMeasure ≤ measureBound)
    (hstep : ∀ s : ResidualApproximationState r, s.Coherent →
      AvailableBelow base s → s.primePowerMeasure ≤ measureBound →
      y < s.primePowerMeasure →
      ∃ U : Finset ℕ,
        U.card ≤ Erdos308.LargePrime.martinBlockBound x s.primePowerMeasure ∧
        U ⊆ base ∧
        ∃ hp : (eliminationRemovalStep U).Valid s.terms,
          (s.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
            s.primePowerMeasure ∧
          AvailableBelow base (s.applyStep (eliminationRemovalStep U) hp)) :
    RemovalDescentOutcome base x y start := by
  induction hmeasure : start.primePowerMeasure using Nat.strongRecOn generalizing start with
  | ind q ih =>
      by_cases hdone : start.primePowerMeasure ≤ y
      · exact
          { final := start
            removed := ∅
            coherent := hcoh
            available := havail
            measure_le := hdone
            removed_subset_base := by simp
            removed_subset_selected := by simp
            selected_eq := by simp
            used_eq := rfl
            residual_eq := by simp
            card_le := by simp [totalEliminationBudget] }
      · have habove : y < start.primePowerMeasure := Nat.lt_of_not_ge hdone
        let hstage := hstep start hcoh havail hbound habove
        let U : Finset ℕ := Classical.choose hstage
        have hUfacts := Classical.choose_spec hstage
        have hUcard : U.card ≤
            Erdos308.LargePrime.martinBlockBound x start.primePowerMeasure :=
          hUfacts.1
        have hUbase : U ⊆ base := hUfacts.2.1
        let hp : (eliminationRemovalStep U).Valid start.terms :=
          Classical.choose hUfacts.2.2
        have hpFacts := Classical.choose_spec hUfacts.2.2
        have hdesc :
            (start.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
              start.primePowerMeasure := hpFacts.1
        have hnextAvail : AvailableBelow base
            (start.applyStep (eliminationRemovalStep U) hp) := hpFacts.2
        have hUselected : U ⊆ start.terms.selected := hp.2.1
        let next := start.applyStep (eliminationRemovalStep U) hp
        have hnextCoh : next.Coherent :=
          ResidualApproximationState.Coherent.applyStep hp
        have hnextSelected : next.terms.selected = start.terms.selected \ U := by
          simp [next, ResidualApproximationState.applyStep,
            Erdos285.ApproximationState.applyStep, eliminationRemovalStep]
        have hnextMeasure : next.primePowerMeasure < q := by
          rw [← hmeasure]
          exact hdesc
        have hnextBound : next.primePowerMeasure ≤ measureBound :=
          hdesc.le.trans hbound
        have tail :=
          ih next.primePowerMeasure hnextMeasure next hnextCoh hnextAvail hnextBound rfl
        let removed := U ∪ tail.removed
        have hdisjoint : Disjoint U tail.removed := by
          rw [Finset.disjoint_left]
          intro n hnU hnTail
          have hnNext : n ∈ next.terms.selected := tail.removed_subset_selected hnTail
          have hnDiff : n ∈ start.terms.selected \ U := by
            rwa [hnextSelected] at hnNext
          exact (Finset.mem_sdiff.mp hnDiff).2 hnU
        refine
          { final := tail.final
            removed := removed
            coherent := tail.coherent
            available := tail.available
            measure_le := tail.measure_le
            removed_subset_base := ?_
            removed_subset_selected := ?_
            selected_eq := ?_
            used_eq := ?_
            residual_eq := ?_
            card_le := ?_ }
        · intro n hn
          rcases Finset.mem_union.mp hn with hnU | hnTail
          · exact hUbase hnU
          · exact tail.removed_subset_base hnTail
        · intro n hn
          rcases Finset.mem_union.mp hn with hnU | hnTail
          · exact hUselected hnU
          · have hnNext := tail.removed_subset_selected hnTail
            have hnDiff : n ∈ start.terms.selected \ U := by
              rwa [hnextSelected] at hnNext
            exact (Finset.mem_sdiff.mp hnDiff).1
        · rw [tail.selected_eq]
          ext n
          simp only [hnextSelected, Finset.mem_sdiff]
          simp [removed]
          tauto
        · rw [tail.used_eq]
          exact eliminationRemovalStep_used hcoh hUselected
        · rw [tail.residual_eq]
          have hnextResidual : next.residual =
              start.residual + UnitFractions.rec_sum U := by
            simpa [next] using eliminationRemovalStep_residual hcoh hUselected
          rw [hnextResidual, UnitFractions.rec_sum_disjoint hdisjoint]
          ring
        · rw [Finset.card_union_of_disjoint hdisjoint]
          have htailBudget :
              totalEliminationBudget x next.primePowerMeasure ≤
                ∑ i ∈ Finset.range start.primePowerMeasure,
                  Erdos308.LargePrime.martinBlockBound x i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono hdesc
            · simp
          calc
            U.card + tail.removed.card ≤
                Erdos308.LargePrime.martinBlockBound x start.primePowerMeasure +
                  totalEliminationBudget x next.primePowerMeasure :=
              Nat.add_le_add hUcard tail.card_le
            _ ≤ Erdos308.LargePrime.martinBlockBound x start.primePowerMeasure +
                ∑ i ∈ Finset.range start.primePowerMeasure,
                  Erdos308.LargePrime.martinBlockBound x i :=
              Nat.add_le_add_left htailBudget _
            _ = totalEliminationBudget x start.primePowerMeasure := by
              rw [totalEliminationBudget, Finset.sum_range_succ]
              omega

/-! ## Uniform descent for integral targets -/

def proposition6MainCutoff (x : ℕ) : ℝ :=
  (x : ℝ) / Real.log (x : ℝ) ^ 30

def mainCutoffNat (x : ℕ) : ℕ := logPowerCutoff 30 x

lemma mainCutoffNat_eq (x : ℕ) :
    mainCutoffNat x = ⌊proposition6MainCutoff x⌋₊ := rfl

def fullSmoothBlock (x : ℕ) (z : ℝ) : Finset ℕ :=
  initialSmoothBlock 0 x z

def removalBase (x : ℕ) (z : ℝ) : Finset ℕ :=
  initialSmoothBlock
    ((9 / 10 : ℝ) * Erdos308.Numerics.crootIntervalRatio) x z

def initialResidual (k x : ℕ) (z : ℝ) : ℚ :=
  (k : ℚ) - UnitFractions.rec_sum (fullSmoothBlock x z)

def initialState (k x : ℕ) (z : ℝ) : ResidualApproximationState (k : ℚ) where
  terms := initialApproximationState 0 x z
  residual := initialResidual k x z
  balance := by simp [initialResidual, fullSmoothBlock, initialApproximationState]

lemma removalBase_subset_fullSmoothBlock (x : ℕ) (z : ℝ) :
    removalBase x z ⊆ fullSmoothBlock x z := by
  intro n hn
  rw [removalBase, mem_initialSmoothBlock] at hn
  rw [fullSmoothBlock, mem_initialSmoothBlock]
  exact ⟨by simpa using Nat.zero_lt_of_lt hn.1, hn.2⟩

lemma nat_target_smooth (k : ℕ) (z : ℝ) :
    UnitFractions.is_smooth z (k : ℚ).den := by
  intro q hq hqdiv
  have hqone : q = 1 := Nat.dvd_one.mp (by simpa using hqdiv)
  exact (hq.ne_one hqone).elim

lemma initialResidual_den_isSmooth
    {k x : ℕ} {z : ℝ} :
    UnitFractions.is_smooth z (initialResidual k x z).den := by
  rw [initialResidual]
  apply sub_recSum_den_isSmooth (k : ℚ) (nat_target_smooth k z)
  · intro n hn hn0
    subst n
    exact initialSmoothBlock_zero_not_mem 0 z x hn
  · intro n hn
    exact (mem_initialSmoothBlock.mp hn).2.2

lemma initialState_measure_le_floor {k x : ℕ} {z : ℝ} :
    (initialState k x z).primePowerMeasure ≤ ⌊z⌋₊ := by
  apply largestPrimePowerPart_le_floor_of_isSmooth
  exact initialResidual_den_isSmooth

def selectedResidual (k : ℕ) (S : Finset ℕ) : ℚ :=
  (k : ℚ) - UnitFractions.rec_sum S

def selectedState (k : ℕ) (S : Finset ℕ) :
    ResidualApproximationState (k : ℚ) where
  terms := { selected := S, used := S }
  residual := selectedResidual k S
  balance := by simp [selectedResidual]

lemma selectedState_coherent (k : ℕ) (S : Finset ℕ) :
    (selectedState k S).Coherent := Finset.Subset.rfl

lemma selectedState_available {k x : ℕ} {z : ℝ} {S : Finset ℕ}
    (hbase : removalBase x z ⊆ S) :
    AvailableBelow (removalBase x z) (selectedState k S) := by
  intro n hn _
  exact hbase hn

lemma selectedResidual_den_isSmooth {k x : ℕ} {z : ℝ} {S : Finset ℕ}
    (hS : S ⊆ fullSmoothBlock x z) :
    UnitFractions.is_smooth z (selectedResidual k S).den := by
  rw [selectedResidual]
  apply sub_recSum_den_isSmooth (k : ℚ) (nat_target_smooth k z)
  · intro n hn hn0
    subst n
    exact initialSmoothBlock_zero_not_mem 0 z x (hS hn)
  · intro n hn
    exact (mem_initialSmoothBlock.mp (hS hn)).2.2

lemma selectedState_measure_le_floor {k x : ℕ} {z : ℝ} {S : Finset ℕ}
    (hS : S ⊆ fullSmoothBlock x z) :
    (selectedState k S).primePowerMeasure ≤ ⌊z⌋₊ := by
  apply largestPrimePowerPart_le_floor_of_isSmooth
  exact selectedResidual_den_isSmooth hS

theorem eventually_crootRemovalDescent_from :
    ∀ᶠ x : ℕ in atTop, ∀ (k : ℕ) (S : Finset ℕ),
      S ⊆ fullSmoothBlock x (proposition6MainCutoff x) →
      removalBase x (proposition6MainCutoff x) ⊆ S →
      Nonempty (RemovalDescentOutcome
        (removalBase x (proposition6MainCutoff x)) x
        (Erdos285.approximationCorrectionScale x)
        (selectedState k S)) := by
  have hlogTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Erdos308.Numerics.eventually_crootStepData,
    eventually_ge_atTop 1, hlogTop.eventually_ge_atTop 1]
      with x hstepData hx hlog
  intro k S hSfull hbase
  let z := proposition6MainCutoff x
  let y := Erdos285.approximationCorrectionScale x
  let Q := ⌊z⌋₊
  let start := selectedState k S
  let alpha := (9 / 10 : ℝ) * Erdos308.Numerics.crootIntervalRatio
  let xi := Erdos308.Numerics.crootIntervalRatio
  have hz : 0 ≤ z := by
    dsimp [z, proposition6MainCutoff]
    positivity
  have hbound : start.primePowerMeasure ≤ Q :=
    selectedState_measure_le_floor (by simpa [z] using hSfull)
  have hQz : (Q : ℝ) ≤ z := Nat.floor_le hz
  have halpha : 0 ≤ alpha := by
    dsimp [alpha, Erdos308.Numerics.crootIntervalRatio,
      Erdos308.Numerics.crootCandidateRatio]
    positivity
  have hAlphaXi : alpha < xi := by
    dsimp [alpha, xi, Erdos308.Numerics.crootIntervalRatio,
      Erdos308.Numerics.crootCandidateRatio]
    norm_num
  have hxi : (⌊alpha * (x : ℝ)⌋₊ : ℝ) < xi * x := by
    have hfloor : (⌊alpha * (x : ℝ)⌋₊ : ℝ) ≤ alpha * x :=
      Nat.floor_le (mul_nonneg halpha (Nat.cast_nonneg x))
    have hxR : (0 : ℝ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hx)
    exact hfloor.trans_lt (mul_lt_mul_of_pos_right hAlphaXi hxR)
  have hstep : ∀ s : ResidualApproximationState (k : ℚ),
      s.Coherent → AvailableBelow (removalBase x z) s →
      s.primePowerMeasure ≤ Q → y < s.primePowerMeasure →
      ∃ U : Finset ℕ,
        U.card ≤ Erdos308.LargePrime.martinBlockBound x s.primePowerMeasure ∧
        U ⊆ removalBase x z ∧
        ∃ hp : (eliminationRemovalStep U).Valid s.terms,
          (s.applyStep (eliminationRemovalStep U) hp).primePowerMeasure <
            s.primePowerMeasure ∧
          AvailableBelow (removalBase x z)
            (s.applyStep (eliminationRemovalStep U) hp) := by
    intro s hs havail hsQ hys
    have hrootLt : (x : ℝ) ^ ((5 : ℝ)⁻¹) <
        ((⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊ + 1 : ℕ) : ℝ) := by
      simpa using Nat.lt_floor_add_one ((x : ℝ) ^ ((5 : ℝ)⁻¹))
    have hsucc : ⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊ + 1 ≤
        s.primePowerMeasure := by
      change y + 1 ≤ s.primePowerMeasure
      omega
    have hstrong : Erdos308.Numerics.InStrongEliminationRange
        x s.primePowerMeasure := by
      constructor
      · have hsuccR :
          ((⌊(x : ℝ) ^ ((5 : ℝ)⁻¹)⌋₊ + 1 : ℕ) : ℝ) ≤
            (s.primePowerMeasure : ℝ) := by exact_mod_cast hsucc
        simpa only [show ((5 : ℝ)⁻¹) = (1 : ℝ) / 5 by norm_num] using
          hrootLt.le.trans hsuccR
      · have hqQ : (s.primePowerMeasure : ℝ) ≤ Q := by exact_mod_cast hsQ
        calc
          (s.primePowerMeasure : ℝ) ≤ z := hqQ.trans hQz
          _ = (x : ℝ) * Real.log x ^ (-30 : ℝ) := by
            dsimp [z, proposition6MainCutoff]
            rw [show (-30 : ℝ) = -(30 : ℝ) by norm_num,
              Real.rpow_neg (zero_lt_one.trans_le hlog).le,
              show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            ring
    have hqpos : 0 < s.primePowerMeasure := by omega
    have hqpartResidual : s.primePowerMeasure ∈
        primePowerParts s.residual.den := largestPrimePowerPart_mem_of_pos hqpos
    have hqpart : s.primePowerMeasure ∈
        primePowerParts (-s.residual).den := by simpa using hqpartResidual
    have hqspec := (mem_primePowerParts (-s.residual).den_ne_zero).mp hqpart
    have hcofactor : ∀ ell : ℕ, IsPrimePow ell →
        ell ∣ (-s.residual).den / s.primePowerMeasure →
        ell < s.primePowerMeasure := by
      intro ell hellpp helldiv
      apply primePower_dvd_cofactor_lt_largest hqpart
      · simp [ResidualApproximationState.primePowerMeasure]
      · exact hellpp
      · exact helldiv
    obtain ⟨M, hdata, hsurj⟩ := hstepData s.primePowerMeasure
      (-s.residual) hqspec.1 hstrong hqpart hcofactor
    have havail' : AvailableBelow (initialSmoothBlock alpha x z) s := by
      simpa [removalBase, alpha] using havail
    have hout := croot_eliminationRemovalStep hs havail' hdata hsurj
      hxi (by
        have hqQ : (s.primePowerMeasure : ℝ) ≤ Q := by exact_mod_cast hsQ
        exact hqQ.trans hQz)
    simpa [removalBase, alpha] using hout
  exact ⟨exists_removalDescentOutcome
    (removalBase x z) x y Q start
    (selectedState_coherent k S)
    (selectedState_available (by simpa [z] using hbase)) hbound hstep⟩

theorem eventually_crootRemovalDescent :
    ∀ᶠ x : ℕ in atTop, ∀ k : ℕ,
      Nonempty (RemovalDescentOutcome
        (removalBase x (proposition6MainCutoff x)) x
        (Erdos285.approximationCorrectionScale x)
        (initialState k x (proposition6MainCutoff x))) := by
  filter_upwards [eventually_crootRemovalDescent_from] with x hx
  intro k
  have h := hx k (fullSmoothBlock x (proposition6MainCutoff x))
    Finset.Subset.rfl (removalBase_subset_fullSmoothBlock _ _)
  simpa [initialState, selectedState, initialResidual, selectedResidual,
    initialApproximationState, fullSmoothBlock] using h

end

end CrootRemoval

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

/-- Source-faithful pigeonhole core of Martin's Lemma 14 for primes at least
five.  The numbers `s,t` are the small positive complements of the desired
integers near a prime power. -/
theorem exists_inverse_pair_complements (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (a : ZMod p) :
    ∃ s t : ℕ,
      1 ≤ s ∧ s ≤ (p + 3) / 2 ∧
      1 ≤ t ∧ t ≤ (p + 3) / 2 ∧
      s ≠ t ∧
      (-((s : ℕ) : ZMod p))⁻¹ + (-((t : ℕ) : ZMod p))⁻¹ = a := by
  let _ : Fact p.Prime := ⟨hp⟩
  let h : ℕ := (p + 3) / 2
  let D : Finset ℕ := Icc 1 h
  let f : ℕ → ZMod p := fun s ↦ (-((s : ℕ) : ZMod p))⁻¹
  let A : Finset (ZMod p) := D.image f
  let B : Finset (ZMod p) := A.image fun x ↦ a - x
  have hpne2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hpne2
  have heven : Even (p + 3) := by
    rcases hpodd with ⟨w, hw⟩
    refine ⟨w + 2, ?_⟩
    omega
  have htwoh : 2 * h = p + 3 := by
    exact Nat.two_mul_div_two_of_even heven
  have hltp : h < p := by
    dsimp [h]
    omega
  have hDcard : D.card = h := by
    simp [D]
  have hfinj : Set.InjOn f D := by
    intro s hs t ht hst
    have hsD := Finset.mem_Icc.mp hs
    have htD := Finset.mem_Icc.mp ht
    have hcast : (s : ZMod p) = (t : ZMod p) := by
      apply neg_injective
      exact inv_inj.mp hst
    have hmod : s ≡ t [MOD p] :=
      (ZMod.natCast_eq_natCast_iff s t p).mp hcast
    exact hmod.eq_of_lt_of_lt (hsD.2.trans_lt hltp) (htD.2.trans_lt hltp)
  have hAcard : A.card = h := by
    change (D.image f).card = h
    rw [Finset.card_image_iff.mpr hfinj, hDcard]
  have hBcard : B.card = h := by
    change (A.image (fun x ↦ a - x)).card = h
    rw [Finset.card_image_iff.mpr, hAcard]
    intro x _ y _ hxy
    exact sub_right_injective hxy
  have hunion : (A ∪ B).card ≤ p := by
    simpa [ZMod.card] using Finset.card_le_univ (A ∪ B)
  have hinter : 3 ≤ (A ∩ B).card := by
    have hcount := Finset.card_inter_add_card_union A B
    rw [hAcard, hBcard] at hcount
    omega
  have hexists : ∃ r ∈ A ∩ B, r ≠ a / 2 := by
    by_contra hnone
    push Not at hnone
    have hsub : A ∩ B ⊆ {a / 2} := by
      intro r hr
      simpa using hnone r hr
    have hsmall := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hsmall
    omega
  obtain ⟨r, hr, hrhalf⟩ := hexists
  obtain ⟨s, hsD, hsr⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).1
  obtain ⟨x, hxA, hxr⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hr).2
  obtain ⟨t, htD, htx⟩ := Finset.mem_image.mp hxA
  have hsum : f s + f t = a := by
    rw [hsr, htx]
    exact ((sub_eq_iff_eq_add).mp hxr).symm
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    omega
  have hst : s ≠ t := by
    intro hst
    subst t
    have hfxr : f s = r := hsr
    have hfx : f s = x := htx
    apply hrhalf
    rw [← hfxr, ← hfx] at hxr
    rw [← hfxr, eq_div_iff htwo, mul_two]
    exact ((sub_eq_iff_eq_add).mp hxr).symm
  rcases Finset.mem_Icc.mp hsD with ⟨hs1, hsh⟩
  rcases Finset.mem_Icc.mp htD with ⟨ht1, hth⟩
  exact ⟨s, t, hs1, hsh, ht1, hth, hst, hsum⟩

/-- Martin's Lemma 14 for prime powers whose underlying prime is at least
five.  The inverse congruence is modulo `p`, exactly as used to remove one
power of `p` from the reduced denominator. -/
theorem martin_lemma14_of_five_le {p ν : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hν : 0 < ν) (a : ZMod p) :
    ∃ m₁ m₂ : ℕ,
      (p ^ ν - 3) / 2 ≤ m₁ ∧
      m₁ < m₂ ∧ m₂ < p ^ ν ∧
      ¬ p ∣ m₁ * m₂ ∧
      ((m₁ : ZMod p)⁻¹ + (m₂ : ZMod p)⁻¹) = a := by
  obtain ⟨s, t, hs1, hsh, ht1, hth, hst, hsum⟩ :=
    exists_inverse_pair_complements p hp hp5 a
  let q : ℕ := p ^ ν
  let h : ℕ := (p + 3) / 2
  have hp0 : 0 < p := hp.pos
  have hpq : p ≤ q := by
    dsimp [q]
    exact Nat.le_pow hν
  have hq5 : 5 ≤ q := hp5.trans hpq
  have htwoh : 2 * h = p + 3 := by
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    have heven : Even (p + 3) := by
      rcases hpodd with ⟨w, hw⟩
      exact ⟨w + 2, by omega⟩
    exact Nat.two_mul_div_two_of_even heven
  have hhp : h < p := by
    dsimp [h]
    omega
  have hsq : s ≤ q := hsh.trans (hhp.le.trans hpq)
  have htq : t ≤ q := hth.trans (hhp.le.trans hpq)
  have hqh : h ≤ q := hhp.le.trans hpq
  have hlower : (q - 3) / 2 ≤ q - h := by
    omega
  have hqdiv : p ∣ q := by
    dsimp [q]
    exact dvd_pow_self p (Nat.ne_zero_of_lt hν)
  have hnotdvd_s : ¬ p ∣ q - s := by
    intro hdiff
    have hps : p ∣ s := by
      rw [Nat.dvd_add_iff_left hdiff]
      rw [show s + (q - s) = q by omega]
      exact hqdiv
    have hple : p ≤ s := Nat.le_of_dvd (by omega) hps
    omega
  have hnotdvd_t : ¬ p ∣ q - t := by
    intro hdiff
    have hpt : p ∣ t := by
      rw [Nat.dvd_add_iff_left hdiff]
      rw [show t + (q - t) = q by omega]
      exact hqdiv
    have hple : p ≤ t := Nat.le_of_dvd (by omega) hpt
    omega
  have hqcast : (q : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff q p).mpr
    exact hqdiv
  have hinv_s : (((q - s : ℕ) : ZMod p)⁻¹) = (-((s : ℕ) : ZMod p))⁻¹ := by
    rw [Nat.cast_sub hsq, hqcast, zero_sub]
  have hinv_t : (((q - t : ℕ) : ZMod p)⁻¹) = (-((t : ℕ) : ZMod p))⁻¹ := by
    rw [Nat.cast_sub htq, hqcast, zero_sub]
  rcases lt_or_gt_of_ne hst with hstlt | htslt
  · refine ⟨q - t, q - s, ?_, ?_, ?_, ?_, ?_⟩
    · exact hlower.trans (Nat.sub_le_sub_left hth q)
    · omega
    · omega
    · intro hdvd
      rcases (hp.dvd_mul.mp hdvd) with hdvd | hdvd
      · exact hnotdvd_t hdvd
      · exact hnotdvd_s hdvd
    · rw [hinv_t, hinv_s, add_comm]
      exact hsum
  · refine ⟨q - s, q - t, ?_, ?_, ?_, ?_, ?_⟩
    · exact hlower.trans (Nat.sub_le_sub_left hsh q)
    · omega
    · omega
    · intro hdvd
      rcases (hp.dvd_mul.mp hdvd) with hdvd | hdvd
      · exact hnotdvd_s hdvd
      · exact hnotdvd_t hdvd
    · rw [hinv_s, hinv_t]
      exact hsum

/-! ## Displayed-fraction cancellation -/

/-- If a common natural factor divides both the displayed numerator and
denominator of a rational, then the reduced denominator divides the displayed
denominator after that factor is cancelled.

This is the bridge from the modular numerator congruence in Martin's Lemmas
15 and 16 to strict descent of the reduced denominator's prime-power part. -/
theorem rat_den_dvd_div_of_eq_divInt {r : ℚ} {a : ℤ} {b p : ℕ}
    (hb : b ≠ 0) (hp : p ≠ 0) (hpb : p ∣ b)
    (hpa : (p : ℤ) ∣ a) (hr : r = Rat.divInt a b) :
    r.den ∣ b / p := by
  obtain ⟨b', rfl⟩ := hpb
  obtain ⟨a', ha'⟩ := hpa
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hrepr : r = Rat.divInt a' b' := by
    rw [hr, ha']
    push_cast
    exact Rat.divInt_mul_left hpZ
  rw [hrepr]
  have hdenZ : (((Rat.divInt a' b').den : ℕ) : ℤ) ∣ (b' : ℤ) :=
    Rat.den_dvd a' b'
  have hden : (Rat.divInt a' b').den ∣ b' := by
    exact_mod_cast hdenZ
  simpa [hp] using hden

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

namespace Erdos285.MartinCorrection

private theorem martin_lemma14_three {q ν : ℕ} (hν : 0 < ν)
    (hqpow : q = 3 ^ ν) (hq5 : 5 ≤ q) (a : ZMod 3) :
    ∃ m₁ m₂ : ℕ,
      (q - 3) / 2 ≤ m₁ ∧
      m₁ < m₂ ∧ m₂ < q ∧
      ¬ 3 ∣ m₁ * m₂ ∧
      ((m₁ : ZMod 3)⁻¹ + (m₂ : ZMod 3)⁻¹) = a := by
  have hν2 : 2 ≤ ν := by
    by_contra h
    have hν1 : ν = 1 := by omega
    subst ν
    norm_num [hqpow] at hq5
  have hq9 : 9 ≤ q := by
    rw [hqpow]
    exact Nat.pow_le_pow_right (n := 3) (by omega) hν2
  have hqdiv : 3 ∣ q := by
    rw [hqpow]
    exact dvd_pow_self 3 (Nat.ne_zero_of_lt hν)
  have hqcast : (q : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff q 3).2 hqdiv
  have hthree : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  have hinv_two : ((2 : ZMod 3)⁻¹) = 2 := by
    apply ZMod.inv_eq_of_mul_eq_one
    linear_combination hthree
  have hneg_one : (-((1 : ℕ) : ZMod 3)) = 2 := by
    linear_combination -hthree
  have hneg_two : (-((2 : ℕ) : ZMod 3)) = 1 := by
    linear_combination -hthree
  have hneg_four : (-((4 : ℕ) : ZMod 3)) = 2 := by
    linear_combination -2 * hthree
  have hneg_five : (-((5 : ℕ) : ZMod 3)) = 1 := by
    linear_combination -2 * hthree
  fin_cases a
  · refine ⟨q - 2, q - 1, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · intro hdvd
      have hz : (((q - 2) * (q - 1) : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff ((q - 2) * (q - 1)) 3).2 hdvd
      push_cast at hz
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast] at hz
      have hdiv : 3 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3).1 hz
      norm_num at hdiv
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast]
      change (-((2 : ℕ) : ZMod 3))⁻¹ + (-((1 : ℕ) : ZMod 3))⁻¹ = 0
      simp only [hneg_two, hneg_one, ZMod.inv_one, hinv_two]
      exact hthree
  · refine ⟨q - 4, q - 1, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · intro hdvd
      have hz : (((q - 4) * (q - 1) : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff ((q - 4) * (q - 1)) 3).2 hdvd
      push_cast at hz
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast] at hz
      have hdiv : 3 ∣ 4 := (ZMod.natCast_eq_zero_iff 4 3).1 hz
      norm_num at hdiv
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast]
      change (-((4 : ℕ) : ZMod 3))⁻¹ + (-((1 : ℕ) : ZMod 3))⁻¹ = 1
      simp only [hneg_four, hneg_one, hinv_two]
      linear_combination hthree
  · refine ⟨q - 5, q - 2, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · intro hdvd
      have hz : (((q - 5) * (q - 2) : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff ((q - 5) * (q - 2)) 3).2 hdvd
      push_cast at hz
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast] at hz
      have hdiv : 3 ∣ 10 := (ZMod.natCast_eq_zero_iff 10 3).1 hz
      norm_num at hdiv
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hqcast]
      change (-((5 : ℕ) : ZMod 3))⁻¹ + (-((2 : ℕ) : ZMod 3))⁻¹ = 2
      simp only [hneg_five, hneg_two, ZMod.inv_one]
      ring

/--
Martin's Lemma 14.  The congruence in the conclusion is modulo the underlying
prime `p`, rather than modulo the prime power `q`.
-/
theorem martin_lemma14 {p q ν : ℕ} (hp : p.Prime) (hν : 0 < ν)
    (hqpow : q = p ^ ν) (hqodd : Odd q) (hq5 : 5 ≤ q) (a : ZMod p) :
    ∃ m₁ m₂ : ℕ,
      (q - 3) / 2 ≤ m₁ ∧
      m₁ < m₂ ∧ m₂ < q ∧
      ¬ p ∣ m₁ * m₂ ∧
      ((m₁ : ZMod p)⁻¹ + (m₂ : ZMod p)⁻¹) = a := by
  by_cases hp3 : p = 3
  · subst p
    exact martin_lemma14_three hν hqpow hq5 a
  · have hp2 : p ≠ 2 := by
      intro hp2
      subst p
      have htwo_dvd : 2 ∣ q := by
        rw [hqpow]
        exact dvd_pow_self 2 (Nat.ne_zero_of_lt hν)
      exact (Nat.not_even_iff_odd.mpr hqodd) (even_iff_two_dvd.mpr htwo_dvd)
    have hp5 : 5 ≤ p := by
      have hp_one := hp.one_lt
      have hp_odd := hp.odd_of_ne_two hp2
      rcases hp_odd with ⟨k, hk⟩
      omega
    simpa [hqpow] using
      (Erdos285.ExactCorrection.martin_lemma14_of_five_le hp hp5 hν a)

end Erdos285.MartinCorrection

/-! ### Upstream module `ErdosProblems/Erdos285/Lemma15.lean` -/

/-!
# Martin's prime-power elimination lemma

This file formalizes the bounded two-term (or one-term at the prime `2`)
denominator correction used in the exact-correction stage of the proof of
Erdős Problem 285.
-/

namespace Erdos285.MartinCorrection

noncomputable section

open PrimePowers

/-- Every exact prime-power part of an LCM is already an exact part of one of
the two inputs.  The exponent in an LCM is the maximum of the two exponents. -/
lemma primePowerParts_lcm_subset {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primePowerParts (Nat.lcm a b) ⊆ primePowerParts a ∪ primePowerParts b := by
  intro q hq
  rcases (mem_primePowerParts (Nat.lcm_ne_zero ha hb)).mp hq with
    ⟨hqpp, hqdiv, hqcop⟩
  rcases (isPrimePow_nat_iff q).mp hqpp with ⟨p, k, hp, hk, rfl⟩
  have hlcmfac : (Nat.lcm a b).factorization p = k :=
    (UnitFractions.factorization_eq_iff hp hk.ne').mp ⟨hqdiv, hqcop⟩
  rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at hlcmfac
  have hcases : a.factorization p = k ∨ b.factorization p = k := by
    omega
  rw [Finset.mem_union]
  rcases hcases with hafac | hbfac
  · left
    apply (mem_primePowerParts ha).mpr
    exact ⟨hp.isPrimePow.pow hk.ne',
      (UnitFractions.factorization_eq_iff hp hk.ne').mpr hafac⟩
  · right
    apply (mem_primePowerParts hb).mpr
    exact ⟨hp.isPrimePow.pow hk.ne',
      (UnitFractions.factorization_eq_iff hp hk.ne').mpr hbfac⟩

/-- Taking an LCM preserves a common upper bound for exact prime-power parts. -/
lemma largestPrimePowerPart_lcm_le {a b y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha_bound : largestPrimePowerPart a ≤ y)
    (hb_bound : largestPrimePowerPart b ≤ y) :
    largestPrimePowerPart (Nat.lcm a b) ≤ y := by
  rw [largestPrimePowerPart_le_iff] at ha_bound hb_bound ⊢
  intro q hq
  rcases Finset.mem_union.mp (primePowerParts_lcm_subset ha hb hq) with hqa | hqb
  · exact ha_bound q hqa
  · exact hb_bound q hqb

/-- A positive prime power is its own largest exact prime-power part. -/
lemma largestPrimePowerPart_primePower {q : ℕ} (hq : IsPrimePow q) :
    largestPrimePowerPart q = q := by
  apply le_antisymm largestPrimePowerPart_le
  apply le_largestPrimePowerPart
  apply (mem_primePowerParts hq.ne_zero).mpr
  refine ⟨hq, dvd_rfl, ?_⟩
  rw [Nat.div_self hq.pos]
  exact (Nat.coprime_one_right_iff q).mpr trivial

/-- Multiplying a prime power by a smaller coprime factor leaves that prime
power as the largest exact prime-power part. -/
lemma largestPrimePowerPart_mul_eq_left {q m : ℕ} (hq : IsPrimePow q)
    (hm : m < q) (hcop : Nat.Coprime q m) :
    largestPrimePowerPart (q * m) = q := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hm0 : m ≠ 0 := by
    intro hm0
    subst m
    have hq1 : q = 1 := by simpa using hcop
    exact hq.ne_one hq1
  have hmul : Nat.lcm q m = q * m := hcop.lcm_eq_mul
  have hle : largestPrimePowerPart (q * m) ≤ q := by
    rw [← hmul]
    apply largestPrimePowerPart_lcm_le hq0 hm0
    · exact (largestPrimePowerPart_primePower hq).le
    · exact largestPrimePowerPart_le.trans (Nat.le_of_lt hm)
  apply le_antisymm hle
  apply le_largestPrimePowerPart
  apply (mem_primePowerParts (mul_ne_zero hq0 hm0)).mpr
  refine ⟨hq, dvd_mul_right q m, ?_⟩
  simpa [Nat.mul_div_cancel_left _ hq.pos] using hcop

/-- If the first input has no exact prime-power part larger than the prime
power `q`, then `q` is an exact part of its LCM with `q`. -/
lemma primePower_mem_parts_lcm_right {a q : ℕ} (ha : a ≠ 0)
    (hq : IsPrimePow q) (ha_bound : largestPrimePowerPart a ≤ q) :
    q ∈ primePowerParts (Nat.lcm a q) := by
  rcases (isPrimePow_nat_iff q).mp hq with ⟨p, ν, hp, hν, rfl⟩
  have hfac_le : a.factorization p ≤ ν := by
    by_cases hfac0 : a.factorization p = 0
    · omega
    · have hpart : p ^ a.factorization p ∈ primePowerParts a := by
        apply (mem_primePowerParts ha).mpr
        exact ⟨hp.isPrimePow.pow hfac0,
          (UnitFractions.factorization_eq_iff hp hfac0).mpr rfl⟩
      have hpw_le : p ^ a.factorization p ≤ p ^ ν :=
        (le_largestPrimePowerPart hpart).trans ha_bound
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpw_le
  have hlcm0 : Nat.lcm a (p ^ ν) ≠ 0 :=
    Nat.lcm_ne_zero ha (pow_ne_zero _ hp.ne_zero)
  apply (mem_primePowerParts hlcm0).mpr
  refine ⟨hp.isPrimePow.pow hν.ne', ?_⟩
  apply (UnitFractions.factorization_eq_iff hp hν.ne').mpr
  rw [Nat.factorization_lcm ha (pow_ne_zero _ hp.ne_zero),
    Finsupp.sup_apply, hp.factorization_pow]
  simp [hfac_le]

/-- If all exact parts are at most `q`, but `q` itself does not divide the
integer, then the largest exact part is strictly smaller than `q`. -/
lemma largestPrimePowerPart_lt_of_le_of_not_dvd {n q : ℕ}
    (hq : IsPrimePow q) (hbound : largestPrimePowerPart n ≤ q)
    (hnotdvd : ¬ q ∣ n) : largestPrimePowerPart n < q := by
  by_cases hn : n < 2
  · have hempty : primePowerParts n = ∅ := primePowerParts_empty_iff.mpr hn
    simp [largestPrimePowerPart, hempty, hq.pos]
  · have hn2 : 2 ≤ n := Nat.le_of_not_gt hn
    have hmem := largestPrimePowerPart_mem hn2
    have hne : largestPrimePowerPart n ≠ q := by
      intro heq
      have hspec := (mem_primePowerParts (by omega)).mp hmem
      exact hnotdvd (heq ▸ hspec.2.1)
    omega

/-- Exact prime-power parts can only decrease on passing to a divisor. -/
lemma largestPrimePowerPart_le_of_dvd {a b : ℕ} (hb : b ≠ 0)
    (hab : a ∣ b) : largestPrimePowerPart a ≤ largestPrimePowerPart b := by
  rw [largestPrimePowerPart_le_iff]
  intro q hqa
  rcases (mem_primePowerParts (fun ha ↦ hb (zero_dvd_iff.mp (ha ▸ hab)))).mp hqa with
    ⟨hqpp, hqdiva, hqcop⟩
  rcases (isPrimePow_nat_iff q).mp hqpp with ⟨p, k, hp, hk, rfl⟩
  have hafac : a.factorization p = k :=
    (UnitFractions.factorization_eq_iff hp hk.ne').mp ⟨hqdiva, hqcop⟩
  have hfac_le : a.factorization p ≤ b.factorization p := by
    exact (Nat.factorization_le_iff_dvd
      (fun ha ↦ hb (zero_dvd_iff.mp (ha ▸ hab))) hb).mpr hab p
  let K := b.factorization p
  have hK : K ≠ 0 := by
    dsimp [K]
    omega
  have hpart : p ^ K ∈ primePowerParts b := by
    apply (mem_primePowerParts hb).mpr
    exact ⟨hp.isPrimePow.pow hK,
      (UnitFractions.factorization_eq_iff hp hK).mpr rfl⟩
  calc
    p ^ k ≤ p ^ K := Nat.pow_le_pow_right hp.pos (by simpa [K, hafac] using hfac_le)
    _ ≤ largestPrimePowerPart b := le_largestPrimePowerPart hpart

/-- A finite LCM has bounded exact prime-power parts when every member does. -/
lemma largestPrimePowerPart_finset_lcm_le {A : Finset ℕ} {q : ℕ}
    (hzero : 0 ∉ A) (hA : ∀ n ∈ A, largestPrimePowerPart n ≤ q) :
    largestPrimePowerPart (A.lcm id) ≤ q := by
  induction A using Finset.induction with
  | empty =>
      have hparts : primePowerParts 1 = ∅ := primePowerParts_empty_iff.mpr (by omega)
      simp [largestPrimePowerPart, hparts]
  | @insert n A hn ih =>
      have hn0 : n ≠ 0 := by
        intro hn0
        exact hzero (hn0 ▸ Finset.mem_insert_self n A)
      have hA0 : 0 ∉ A := fun h ↦ hzero (Finset.mem_insert_of_mem h)
      rw [Finset.lcm_insert]
      apply largestPrimePowerPart_lcm_le hn0 (UnitFractions.lcm_ne_zero_of_zero_not_mem hA0)
      · exact hA n (Finset.mem_insert_self n A)
      · apply ih hA0
        intro m hm
        exact hA m (Finset.mem_insert_of_mem hm)

/-- The residual denominator remains `q`-smooth after subtracting a finite
sum whose displayed denominators all have largest exact part `q`. -/
lemma residual_largestPrimePowerPart_le (q : ℕ) (r : ℚ) (U : Finset ℕ)
    (hq : IsPrimePow q) (hr : largestPrimePowerPart r.den ≤ q)
    (hU : ∀ n ∈ U, largestPrimePowerPart n = q) :
    largestPrimePowerPart (r - UnitFractions.rec_sum U).den ≤ q := by
  have hzero : 0 ∉ U := by
    intro h0
    have hz := hU 0 h0
    simp [largestPrimePowerPart, primePowerParts] at hz
    exact hq.ne_zero hz.symm
  have hlcm0 : U.lcm id ≠ 0 := UnitFractions.lcm_ne_zero_of_zero_not_mem hzero
  have hUlcm : largestPrimePowerPart (U.lcm id) ≤ q := by
    apply largestPrimePowerPart_finset_lcm_le hzero
    intro n hn
    rw [hU n hn]
  let L := Nat.lcm r.den (U.lcm id)
  have hL0 : L ≠ 0 := Nat.lcm_ne_zero r.den_ne_zero hlcm0
  have hLbound : largestPrimePowerPart L ≤ q :=
    largestPrimePowerPart_lcm_le r.den_ne_zero hlcm0 hr hUlcm
  have hrec : (UnitFractions.rec_sum U).den ∣ U.lcm id :=
    recSum_den_dvd_lcm U
  have hden : (r - UnitFractions.rec_sum U).den ∣ L := by
    exact (Rat.sub_den_dvd_lcm r (UnitFractions.rec_sum U)).trans
      (lcm_dvd_lcm dvd_rfl hrec)
  exact (largestPrimePowerPart_le_of_dvd hL0 hden).trans hLbound

/-- Put a rational and two unit fractions over a common displayed
denominator.  The LCM applications below take `D = lcm r.den q`. -/
lemma two_term_residual_eq_divInt (r : ℚ) (q m₁ m₂ D : ℕ)
    (hq : q ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hD0 : D ≠ 0)
    (hdenD : r.den ∣ D) (hqD : q ∣ D) :
    r - ((1 : ℚ) / (q * m₁) + 1 / (q * m₂)) =
      Rat.divInt
        (r.num * (D / r.den : ℕ) * m₁ * m₂ -
          ((D / q : ℕ) * (m₁ + m₂) : ℕ))
        (D * m₁ * m₂ : ℕ) := by
  have hden0 : r.den ≠ 0 := r.den_ne_zero
  have hDden : r.den * (D / r.den) = D := Nat.mul_div_cancel' hdenD
  have hDq : q * (D / q) = D := Nat.mul_div_cancel' hqD
  have hDdenQ : (r.den : ℚ) * (D / r.den : ℕ) = D := by exact_mod_cast hDden
  have hDqQ : (q : ℚ) * (D / q : ℕ) = D := by exact_mod_cast hDq
  have hcastDen : (D : ℚ) / r.den = (D / r.den : ℕ) := by
    rw [div_eq_iff]
    · exact_mod_cast hDden.symm.trans (mul_comm _ _)
    · exact_mod_cast hden0
  have hcastQ : (D : ℚ) / q = (D / q : ℕ) := by
    rw [div_eq_iff]
    · exact_mod_cast hDq.symm.trans (mul_comm _ _)
    · exact_mod_cast hq
  rw [Rat.divInt_eq_div]
  nth_rw 1 [← r.num_div_den]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_add]
  field_simp
  simp only [Int.cast_add, Int.cast_natCast]
  ring_nf at hDdenQ hDqQ ⊢
  rw [hDdenQ]
  linear_combination ((r.den : ℚ) * m₁ + r.den * m₂) * hDqQ

/-- One-term version of the displayed-denominator identity. -/
lemma one_term_residual_eq_divInt (r : ℚ) (q m : ℕ)
    (hq : q ≠ 0) (hm : m ≠ 0) (hqd : q ∣ r.den) :
    r - (1 : ℚ) / (q * m : ℕ) =
      Rat.divInt (r.num * m - (r.den / q : ℕ)) (r.den * m) := by
  let d := r.den / q
  change r - (1 : ℚ) / (q * m : ℕ) =
    Rat.divInt (r.num * m - (d : ℕ)) (r.den * m)
  have hden : q * d = r.den := Nat.mul_div_cancel' hqd
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hdenQ : (q : ℚ) * d = r.den := by exact_mod_cast hden
  rw [Rat.divInt_eq_div]
  nth_rw 1 [← r.num_div_den]
  push_cast
  field_simp
  rw [← hdenQ]
  ring

/-- Cancelling one copy of the underlying prime from a displayed denominator
whose exact `p`-part is `p^ν` makes that prime power cease to divide. -/
lemma primePow_not_dvd_mul_div_prime {p ν q D m : ℕ} (hp : p.Prime)
    (hν : 0 < ν) (hq : q = p ^ ν) (hpart : q ∈ primePowerParts D)
    (hpm : ¬ p ∣ m) : ¬ q ∣ (D * m) / p := by
  subst q
  have hD0 : D ≠ 0 := by
    intro h
    subst D
    simp [primePowerParts] at hpart
  have hm0 : m ≠ 0 := by
    intro h
    subst m
    exact hpm (dvd_zero p)
  have hDfac : D.factorization p = ν := by
    have hs := (mem_primePowerParts hD0).mp hpart
    exact (UnitFractions.factorization_eq_iff hp hν.ne').mp hs.2
  have hpD : p ∣ D := by
    exact (dvd_pow_self p hν.ne').trans ((mem_primePowerParts hD0).mp hpart).2.1
  have hpDm : p ∣ D * m := hpD.trans (dvd_mul_right D m)
  have hDm0 : D * m ≠ 0 := mul_ne_zero hD0 hm0
  have hB0 : (D * m) / p ≠ 0 := by
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hDm0.bot_lt hpDm) hp.pos)
  have hfac : ((D * m) / p).factorization p = ν - 1 := by
    rw [Nat.factorization_div hpDm]
    simp [Nat.factorization_mul hD0 hm0, hDfac,
      Nat.factorization_eq_zero_of_not_dvd hpm, hp.factorization_self]
  intro hdvd
  have hνle : ν ≤ ((D * m) / p).factorization p :=
    (hp.pow_dvd_iff_le_factorization hB0).mp hdvd
  rw [hfac] at hνle
  omega

/-- Martin's prime-power elimination step.  The inequalities
`q^2 ≤ 5*n` and `n ≤ q^2` are the integral form of
`n ∈ [q^2/5,q^2]`. -/
theorem exists_elimination_set (q : ℕ) (hqpp : IsPrimePow q) (hq4 : 4 ≤ q)
    (r : ℚ) (hr : largestPrimePowerPart r.den ≤ q) :
    ∃ U : Finset ℕ,
      (∀ n ∈ U, q ^ 2 ≤ 5 * n ∧ n ≤ q ^ 2) ∧
      (Odd q → U.card = 2) ∧
      (Even q → U.card ≤ 1) ∧
      (∀ n ∈ U, largestPrimePowerPart n = q) ∧
      largestPrimePowerPart (r - UnitFractions.rec_sum U).den < q := by
  rcases (isPrimePow_nat_iff q).mp hqpp with ⟨p, ν, hp, hν, hqpow⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hq0 : q ≠ 0 := hqpp.ne_zero
  by_cases hqodd : Odd q
  · have hq5 : 5 ≤ q := by
      rcases hqodd with ⟨k, hk⟩
      omega
    let D := Nat.lcm r.den q
    have hD0 : D ≠ 0 := Nat.lcm_ne_zero r.den_ne_zero hq0
    have hdenD : r.den ∣ D := Nat.dvd_lcm_left _ _
    have hqD : q ∣ D := Nat.dvd_lcm_right _ _
    have hDpart : q ∈ primePowerParts D :=
      primePower_mem_parts_lcm_right r.den_ne_zero hqpp hr
    have hDspec := (mem_primePowerParts hD0).mp hDpart
    have hpq : p ∣ q := by
      rw [← hqpow]
      exact dvd_pow_self p hν.ne'
    have hpe : ¬ p ∣ D / q := by
      exact hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left hpq hDspec.2.2)
    let C : ℤ := r.num * (D / r.den : ℕ)
    let a : ZMod p := (C : ZMod p) * ((D / q : ℕ) : ZMod p)⁻¹
    obtain ⟨m₁, m₂, hm₁lo, hm₁m₂, hm₂q, hpm, hinv⟩ :=
      martin_lemma14 hp hν hqpow.symm hqodd hq5 a
    have hm₁pos : 0 < m₁ := by
      have : 1 ≤ (q - 3) / 2 := by omega
      omega
    have hm₂pos : 0 < m₂ := hm₁pos.trans hm₁m₂
    have hpm₁ : ¬ p ∣ m₁ := fun h ↦ hpm (h.trans (dvd_mul_right m₁ m₂))
    have hpm₂ : ¬ p ∣ m₂ := fun h ↦ hpm (h.trans (dvd_mul_left m₂ m₁))
    have hcop₁ : Nat.Coprime q m₁ := by
      rw [← hqpow]
      exact (hp.coprime_pow_of_not_dvd hpm₁).symm
    have hcop₂ : Nat.Coprime q m₂ := by
      rw [← hqpow]
      exact (hp.coprime_pow_of_not_dvd hpm₂).symm
    let n₁ := q * m₁
    let n₂ := q * m₂
    have hn₁ne : n₁ ≠ n₂ := by
      dsimp [n₁, n₂]
      intro h
      exact (Nat.ne_of_lt hm₁m₂) (mul_left_cancel₀ hq0 h)
    let U : Finset ℕ := {n₁, n₂}
    have hn₁largest : largestPrimePowerPart n₁ = q := by
      exact largestPrimePowerPart_mul_eq_left hqpp (hm₁m₂.trans hm₂q) hcop₁
    have hn₂largest : largestPrimePowerPart n₂ = q := by
      exact largestPrimePowerPart_mul_eq_left hqpp hm₂q hcop₂
    have hUlargest : ∀ n ∈ U, largestPrimePowerPart n = q := by
      intro n hn
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · exact hn₁largest
      · exact hn₂largest
    have hinterval : ∀ n ∈ U, q ^ 2 ≤ 5 * n ∧ n ≤ q ^ 2 := by
      have hbase : q ≤ 5 * ((q - 3) / 2) := by
        obtain ⟨t, ht⟩ := hqodd
        omega
      have hqm₁ : q ≤ 5 * m₁ :=
        hbase.trans (Nat.mul_le_mul_left 5 hm₁lo)
      have hqm₂ : q ≤ 5 * m₂ := hqm₁.trans (Nat.mul_le_mul_left 5 hm₁m₂.le)
      intro n hn
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · dsimp [n₁]
        constructor <;> nlinarith
      · dsimp [n₂]
        constructor <;> nlinarith
    let z : ℤ := C * m₁ * m₂ - ((D / q) * (m₁ + m₂) : ℕ)
    have hecast : ((D / q : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hpe
    have hm₁cast : (m₁ : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hpm₁
    have hm₂cast : (m₂ : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hpm₂
    have hzcast : (z : ZMod p) = 0 := by
      simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_mul,
        Nat.cast_add]
      calc
        (C : ZMod p) * m₁ * m₂ -
            (D / q : ℕ) * ((m₁ : ZMod p) + (m₂ : ZMod p)) =
            (D / q : ℕ) * m₁ * m₂ *
              ((C : ZMod p) * ((D / q : ℕ) : ZMod p)⁻¹ -
                ((m₁ : ZMod p)⁻¹ + (m₂ : ZMod p)⁻¹)) := by
                  field_simp
                  ring
        _ = 0 := by rw [hinv]; simp [a]
    have hpz : (p : ℤ) ∣ z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzcast
    have hrepr : r - UnitFractions.rec_sum U =
        Rat.divInt z (D * m₁ * m₂) := by
      have hraw := two_term_residual_eq_divInt r q m₁ m₂ D hq0
        hm₁pos.ne' hm₂pos.ne' hD0 hdenD hqD
      dsimp [z, C]
      simpa [U, n₁, n₂, UnitFractions.rec_sum, hn₁ne, sub_eq_add_neg,
        add_assoc] using hraw
    have hpB : p ∣ D * m₁ * m₂ := by
      exact (hpq.trans hDspec.2.1).trans
        (dvd_mul_of_dvd_left (dvd_mul_right D m₁) m₂)
    have hdenDiv : (r - UnitFractions.rec_sum U).den ∣
        (D * (m₁ * m₂)) / p := by
      have := ExactCorrection.rat_den_dvd_div_of_eq_divInt
        (r := r - UnitFractions.rec_sum U) (a := z)
        (b := D * m₁ * m₂) (p := p)
        (mul_ne_zero (mul_ne_zero hD0 hm₁pos.ne') hm₂pos.ne') hp.ne_zero hpB hpz hrepr
      simpa [mul_assoc] using this
    have hqnotB : ¬ q ∣ (D * (m₁ * m₂)) / p :=
      primePow_not_dvd_mul_div_prime hp hν hqpow.symm hDpart hpm
    have hqnotden : ¬ q ∣ (r - UnitFractions.rec_sum U).den :=
      fun h ↦ hqnotB (h.trans hdenDiv)
    have hresle : largestPrimePowerPart (r - UnitFractions.rec_sum U).den ≤ q :=
      residual_largestPrimePowerPart_le q r U hqpp hr hUlargest
    refine ⟨U, hinterval, ?_, ?_, hUlargest,
      largestPrimePowerPart_lt_of_le_of_not_dvd hqpp hresle hqnotden⟩
    · intro _
      simp [U, hn₁ne]
    · intro heven
      exact ((Nat.not_even_iff_odd.mpr hqodd) heven).elim
  · have hqeven : Even q := Nat.not_odd_iff_even.mp hqodd
    by_cases hqd : q ∣ r.den
    · -- The even correction is the single denominator `q(q-1)`.
      have hp2 : p = 2 := by
        rcases hp.eq_two_or_odd' with hp2 | hpodd
        · exact hp2
        · exfalso
          apply hqodd
          rw [← hqpow]
          exact hpodd.pow
      subst p
      have hqpow2 : q = 2 ^ ν := hqpow.symm
      have h2q : 2 ∣ q := by
        rw [hqpow2]
        exact dvd_pow_self 2 hν.ne'
      let m := q - 1
      have hmpos : 0 < m := by dsimp [m]; omega
      have hcop : Nat.Coprime q m := by
        apply (Nat.coprime_sub_self_left (Nat.sub_le q 1)).mp
        have hsub : q - (q - 1) = 1 := by omega
        rw [hsub]
        exact (Nat.coprime_one_left_iff (q - 1)).mpr trivial
      have h2m : ¬ 2 ∣ m := by
        exact Nat.prime_two.coprime_iff_not_dvd.mp
          (Nat.Coprime.of_dvd_left h2q hcop)
      let n := q * m
      let U : Finset ℕ := {n}
      have hnlargest : largestPrimePowerPart n = q := by
        apply largestPrimePowerPart_mul_eq_left hqpp
        · dsimp [m]
          omega
        · exact hcop
      have hUlargest : ∀ x ∈ U, largestPrimePowerPart x = q := by
        intro x hx
        have hx' : x = n := by simpa [U] using hx
        rw [hx']
        exact hnlargest
      have hinterval : ∀ x ∈ U, q ^ 2 ≤ 5 * x ∧ x ≤ q ^ 2 := by
        intro x hx
        have hx' : x = n := by simpa [U] using hx
        subst x
        dsimp [n, m]
        constructor
        · have hsmall : q ≤ 5 * (q - 1) := by omega
          have := Nat.mul_le_mul_left q hsmall
          simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
        · have := Nat.mul_le_mul_left q (Nat.sub_le q 1)
          simpa [pow_two] using this
      have hlcm : Nat.lcm r.den q = r.den := by
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd dvd_rfl hqd
        · exact Nat.dvd_lcm_left _ _
      have hdenpart : q ∈ primePowerParts r.den := by
        have h := primePower_mem_parts_lcm_right r.den_ne_zero hqpp hr
        rwa [hlcm] at h
      have hdenspec := (mem_primePowerParts r.den_ne_zero).mp hdenpart
      have h2den : 2 ∣ r.den := h2q.trans hqd
      have hnumcop : Nat.Coprime 2 r.num.natAbs :=
        Nat.Coprime.of_dvd_left h2den r.reduced.symm
      have hquotcop : Nat.Coprime 2 (r.den / q) :=
        Nat.Coprime.of_dvd_left h2q hdenspec.2.2
      have hnumcast : (r.num : ZMod 2) ≠ 0 := by
        rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact fun hdiv ↦ (Nat.prime_two.coprime_iff_not_dvd.mp hnumcop)
          (Int.natCast_dvd.mp hdiv)
      have hmcast : (m : ZMod 2) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact h2m
      have hquotcast : ((r.den / q : ℕ) : ZMod 2) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.prime_two.coprime_iff_not_dvd.mp hquotcop
      have hnum1 : (r.num : ZMod 2) = 1 := Fin.eq_one_of_ne_zero _ hnumcast
      have hm1 : (m : ZMod 2) = 1 := Fin.eq_one_of_ne_zero _ hmcast
      have hquot1 : ((r.den / q : ℕ) : ZMod 2) = 1 :=
        Fin.eq_one_of_ne_zero _ hquotcast
      let z : ℤ := r.num * m - (r.den / q : ℕ)
      have hzcast : (z : ZMod 2) = 0 := by
        simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [hnum1, hm1, hquot1]
        ring
      have h2z : (2 : ℤ) ∣ z :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hzcast
      have hrepr : r - UnitFractions.rec_sum U =
          Rat.divInt z (r.den * m) := by
        have hraw := one_term_residual_eq_divInt r q m hq0 hmpos.ne' hqd
        dsimp [z]
        simpa [U, n, UnitFractions.rec_sum] using hraw
      have h2B : 2 ∣ r.den * m := h2den.trans (dvd_mul_right r.den m)
      have hdenDiv : (r - UnitFractions.rec_sum U).den ∣ (r.den * m) / 2 :=
        ExactCorrection.rat_den_dvd_div_of_eq_divInt
          (r := r - UnitFractions.rec_sum U) (a := z) (b := r.den * m) (p := 2)
          (mul_ne_zero r.den_ne_zero hmpos.ne') (by norm_num) h2B h2z hrepr
      have hqnotB : ¬ q ∣ (r.den * m) / 2 :=
        primePow_not_dvd_mul_div_prime Nat.prime_two hν hqpow2 hdenpart h2m
      have hqnotden : ¬ q ∣ (r - UnitFractions.rec_sum U).den :=
        fun h ↦ hqnotB (h.trans hdenDiv)
      have hresle : largestPrimePowerPart (r - UnitFractions.rec_sum U).den ≤ q :=
        residual_largestPrimePowerPart_le q r U hqpp hr hUlargest
      refine ⟨U, hinterval, ?_, ?_, hUlargest,
        largestPrimePowerPart_lt_of_le_of_not_dvd hqpp hresle hqnotden⟩
      · intro h
        exact (hqodd h).elim
      · intro _
        simp [U]
    · refine ⟨∅, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro h
        exact (hqodd h).elim
      · simp
      · simp
      · simpa using largestPrimePowerPart_lt_of_le_of_not_dvd hqpp hr hqd

end

end Erdos285.MartinCorrection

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

namespace Erdos285.Lemma16

open _root_.Finset
noncomputable section

open PrimePowers

/-- A prime power dividing `lcm(1,...,y)` is at most `y`. -/
lemma isPrimePow_le_of_dvd_initialLcm {y t : ℕ} (ht : IsPrimePow t)
    (htL : t ∣ initialLcm y) : t ≤ y := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 ht
  have hL0 : initialLcm y ≠ 0 := by
    simp [initialLcm]
  have hkL : k ≤ (initialLcm y).factorization p :=
    (hp.pow_dvd_iff_le_factorization hL0).1 htL
  have hfac : (initialLcm y).factorization p =
      (Icc 1 y).sup (fun a ↦ a.factorization p) := by
    rw [initialLcm]
    simpa only [id_eq] using
      (Finset.factorization_lcm
        (s := Icc 1 y) (f := id) (by
          intro a ha
          exact Nat.ne_of_gt (Finset.mem_Icc.mp ha).1) p)
  rw [hfac] at hkL
  have hIcc : (Icc 1 y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hkL
    omega
  obtain ⟨a, ha, hsup⟩ :=
    UnitFractions.Finset.sup_eq_mem (s := Icc 1 y)
      (f := fun a ↦ a.factorization p) hIcc
  rw [hsup] at hkL
  have ha0 : a ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp ha).1
  have hpa : p ^ k ∣ a := (hp.pow_dvd_iff_le_factorization ha0).2 hkL
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa).trans (Finset.mem_Icc.mp ha).2

/-- If all exact prime-power parts of `d` are at most `y`, then `d` divides
`lcm(1,...,y)`. -/
lemma dvd_initialLcm_of_primePowerSmooth {d y : ℕ} (hd : d ≠ 0)
    (hdy : PrimePowerSmooth y d) : d ∣ initialLcm y := by
  have hparts : (primePowerParts d).lcm id ∣ initialLcm y := by
    apply Finset.lcm_dvd
    intro t ht
    exact (Finset.dvd_lcm (s := Icc 1 y) (f := id)
      (Finset.mem_Icc.mpr
        ⟨((mem_primePowerParts hd).mp ht).1.one_lt.le, hdy t ht⟩))
  have hpartsEq : (primePowerParts d).lcm id = d := by
    calc
      (primePowerParts d).lcm id =
          UnitFractions.lcmA (UnitFractions.ppowers_in_set {d}) := by
            rw [primePowerParts_eq_ppowers_in_singleton]
      _ = UnitFractions.lcmA ({d} : Finset ℕ) :=
        UnitFractions.lcm_Q (by simpa using hd.symm)
      _ = d := by simp [UnitFractions.lcmA]
  rwa [hpartsEq] at hparts

/-- At the endpoint `q = p^e`, the `p`-part of `lcm(1,...,q)` is exactly
`q`. -/
lemma primePower_mem_initialLcm_parts {p e q : ℕ} (hp : p.Prime)
    (he : 0 < e) (hq : q = p ^ e) :
    q ∈ primePowerParts (initialLcm q) := by
  subst q
  have hqpp : IsPrimePow (p ^ e) := ⟨p, e, hp.prime, he, rfl⟩
  have hqmem : p ^ e ∈ Icc 1 (p ^ e) := by
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, le_rfl⟩
  have hqL : p ^ e ∣ initialLcm (p ^ e) :=
    Finset.dvd_lcm (s := Icc 1 (p ^ e)) (f := id) hqmem
  rw [mem_primePowerParts (by simp [initialLcm])]
  refine ⟨hqpp, hqL, ?_⟩
  rw [Nat.coprime_pow_left_iff he, hp.coprime_iff_not_dvd]
  intro hpdiv
  have hsuccDiv : p ^ (e + 1) ∣ initialLcm (p ^ e) := by
    rw [pow_succ]
    exact Nat.mul_dvd_of_dvd_div hqL hpdiv
  have hle := isPrimePow_le_of_dvd_initialLcm
    (show IsPrimePow (p ^ (e + 1)) from
      ⟨p, e + 1, hp.prime, Nat.succ_pos e, rfl⟩) hsuccDiv
  exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e))) hle

/-- Dividing the endpoint LCM by its base prime removes the only possible
exact prime-power part of size `q = p^e`. -/
lemma largestPrimePowerPart_lt_of_dvd_initialLcm_div_prime
    {p e q d : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hd : d ∣ initialLcm q / p) :
    largestPrimePowerPart d < q := by
  subst q
  have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
  have hqL : p ^ e ∣ initialLcm (p ^ e) :=
    Finset.dvd_lcm (s := Icc 1 (p ^ e)) (f := id)
      (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, le_rfl⟩)
  have hpL : p ∣ initialLcm (p ^ e) := hpq.trans hqL
  have hbound : PrimePowerSmooth (p ^ e - 1) d := by
    intro t ht
    have hd0 : d ≠ 0 := by
      intro hzero
      subst d
      simp [primePowerParts] at ht
    have htSpec := (mem_primePowerParts hd0).mp ht
    have htLdiv : t ∣ initialLcm (p ^ e) / p := htSpec.2.1.trans hd
    have htL : t ∣ initialLcm (p ^ e) :=
      htLdiv.trans (Nat.div_dvd_of_dvd hpL)
    have htle : t ≤ p ^ e :=
      isPrimePow_le_of_dvd_initialLcm htSpec.1 htL
    have htne : t ≠ p ^ e := by
      intro hteq
      subst t
      have hsuccDiv : p ^ (e + 1) ∣ initialLcm (p ^ e) := by
        simpa [pow_succ, mul_comm] using
          (Nat.mul_dvd_of_dvd_div hpL htLdiv)
      have hle := isPrimePow_le_of_dvd_initialLcm
        (show IsPrimePow (p ^ (e + 1)) from
          ⟨p, e + 1, hp.prime, Nat.succ_pos e, rfl⟩) hsuccDiv
      exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e))) hle
    omega
  have hle : largestPrimePowerPart d ≤ p ^ e - 1 :=
    largestPrimePowerPart_le_iff.mpr hbound
  have hqpos : 0 < p ^ e := pow_pos hp.pos e
  omega

/-- Cancel a displayed common natural factor before bounding a rational's
reduced denominator. -/
lemma rat_den_dvd_div_of_eq_divInt {r : ℚ} {a : ℤ} {b p : ℕ}
    (hb : b ≠ 0) (hp0 : p ≠ 0) (hpb : p ∣ b)
    (hpa : (p : ℤ) ∣ a) (hr : r = Rat.divInt a b) :
    r.den ∣ b / p := by
  obtain ⟨b', rfl⟩ := hpb
  obtain ⟨a', ha'⟩ := hpa
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  have hrepr : r = Rat.divInt a' b' := by
    rw [hr, ha']
    push_cast
    exact Rat.divInt_mul_left hpZ
  rw [hrepr]
  have hdenZ : (((Rat.divInt a' b').den : ℕ) : ℤ) ∣ (b' : ℤ) :=
    Rat.den_dvd a' b'
  have hden : (Rat.divInt a' b').den ∣ b' := by
    exact_mod_cast hdenZ
  simpa [hp0] using hden

/-- Martin's Lemma 16 (the small-prime-power step).

The returned numerator `a` is the least positive residue of
`r.num * (L / r.den)` modulo `p`, and the unit-fraction denominator is
`n = L / a`, where `L = lcm(1,...,q)`. -/
theorem smallPrimePower_elimination (r : ℚ) {p e q : ℕ}
    (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hqmax : q = largestPrimePowerPart r.den) :
    ∃ a n : ℕ,
      1 ≤ a ∧ a ≤ p - 1 ∧ Nat.Coprime p a ∧
      a ∣ initialLcm q ∧ n = initialLcm q / a ∧
      initialLcm q / (p - 1) ≤ n ∧
      q ∣ n ∧ q ∈ primePowerParts n ∧
      PrimePowerSmooth q n ∧ largestPrimePowerPart n = q ∧
      largestPrimePowerPart (r - (1 : ℚ) / n).den < q := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hqpp : IsPrimePow q := by
    subst q
    exact ⟨p, e, hp.prime, he, rfl⟩
  have hqpos : 0 < q := hqpp.pos
  have hqleDen : q ≤ r.den := by
    rw [hqmax]
    exact largestPrimePowerPart_le
  have hden2 : 2 ≤ r.den := hqpp.two_le.trans hqleDen
  have hqDen : q ∈ primePowerParts r.den := by
    rw [hqmax]
    exact largestPrimePowerPart_mem hden2
  have hdenSmooth : PrimePowerSmooth q r.den := by
    rw [← largestPrimePowerPart_le_iff, ← hqmax]
  have hdenL : r.den ∣ initialLcm q :=
    dvd_initialLcm_of_primePowerSmooth r.den_ne_zero hdenSmooth
  have hqLpart : q ∈ primePowerParts (initialLcm q) :=
    primePower_mem_initialLcm_parts hp he hq
  have hLpos : 0 < initialLcm q :=
    Nat.pos_of_ne_zero (by simp [initialLcm])
  have hqDenSpec := (mem_primePowerParts r.den_ne_zero).mp hqDen
  have hqLSpec := (mem_primePowerParts (by simp [initialLcm])).mp hqLpart
  have hpq : p ∣ q := by
    subst q
    exact dvd_pow_self p he.ne'
  have hpDen : p ∣ r.den := hpq.trans hqDenSpec.2.1
  have hpNumCoprime : Nat.Coprime p r.num.natAbs :=
    Nat.Coprime.of_dvd_left hpDen r.reduced.symm
  have hratioDvd : initialLcm q / r.den ∣ initialLcm q / q :=
    Nat.div_dvd_div_left hdenL hqDenSpec.2.1
  have hpRatioCoprime : Nat.Coprime p (initialLcm q / r.den) := by
    have hpLquot : Nat.Coprime p (initialLcm q / q) :=
      Nat.Coprime.of_dvd_left hpq hqLSpec.2.2
    exact Nat.Coprime.of_dvd_right hratioDvd hpLquot
  have hnumCast : (r.num : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun hdiv ↦ (hp.coprime_iff_not_dvd.mp hpNumCoprime)
      (Int.natCast_dvd.mp hdiv)
  have hratioCast : ((initialLcm q / r.den : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hpRatioCoprime
  let u : ZMod p :=
    (r.num : ZMod p) * ((initialLcm q / r.den : ℕ) : ZMod p)
  have hu : u ≠ 0 := mul_ne_zero hnumCast hratioCast
  let a : ℕ := u.val
  have haPos : 0 < a := ZMod.val_pos.mpr hu
  have haLt : a < p := ZMod.val_lt u
  have haLe : a ≤ p - 1 := by omega
  have hpa : Nat.Coprime p a := by
    rw [hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt haPos haLt
  have hpLeq : p ≤ q := by
    rw [hq]
    exact Nat.le_self_pow he.ne' p
  have haq : a ≤ q := haLt.le.trans hpLeq
  have haL : a ∣ initialLcm q := by
    exact Finset.dvd_lcm (s := Icc 1 q) (f := id)
      (Finset.mem_Icc.mpr ⟨haPos, haq⟩)
  let n : ℕ := initialLcm q / a
  have hnEq : n = initialLcm q / a := rfl
  have hlower : initialLcm q / (p - 1) ≤ n := by
    rw [hnEq]
    exact Nat.div_le_div le_rfl haLe haPos.ne'
  have haqCoprime : Nat.Coprime a q := by
    rw [hq]
    exact hpa.symm.pow_right e
  have haLquot : a ∣ initialLcm q / q := by
    rw [← haqCoprime.dvd_mul_right]
    simpa [Nat.mul_div_cancel' hqLSpec.2.1, mul_comm] using haL
  have hnFactor : n = q * ((initialLcm q / q) / a) := by
    rw [hnEq, ← Nat.mul_div_assoc q haLquot, Nat.mul_div_cancel' hqLSpec.2.1]
  have hqN : q ∣ n := hnFactor.symm ▸ dvd_mul_right q _
  have hqNquot : n / q = (initialLcm q / q) / a := by
    rw [hnFactor, Nat.mul_div_cancel_left _ hqpos]
  have hqNcoprime : Nat.Coprime q (n / q) := by
    rw [hqNquot]
    exact Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd haLquot) hqLSpec.2.2
  have hqNpart : q ∈ primePowerParts n := by
    have hn0 : n ≠ 0 := by
      exact Nat.ne_of_gt
        (Nat.div_pos (Nat.le_of_dvd hLpos haL) haPos)
    exact (mem_primePowerParts hn0).mpr ⟨hqpp, hqN, hqNcoprime⟩
  have hnSmooth : PrimePowerSmooth q n := by
    intro t ht
    have hn0 : n ≠ 0 := by
      exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hLpos haL) haPos)
    have htSpec := (mem_primePowerParts hn0).mp ht
    exact isPrimePow_le_of_dvd_initialLcm htSpec.1
      (htSpec.2.1.trans (Nat.div_dvd_of_dvd haL))
  have hnLargest : largestPrimePowerPart n = q := by
    apply Nat.le_antisymm
    · exact largestPrimePowerPart_le_iff.mpr hnSmooth
    · exact le_largestPrimePowerPart hqNpart
  let m : ℕ := initialLcm q / r.den
  let z : ℤ := r.num * (m : ℤ) - a
  have hzCast : (z : ZMod p) = 0 := by
    simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [show (a : ZMod p) = u by exact ZMod.natCast_zmod_val u]
    simp [u, m]
  have hpz : (p : ℤ) ∣ z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzCast
  have hresidual : r - (1 : ℚ) / n = Rat.divInt z (initialLcm q) := by
    rw [Rat.divInt_eq_div]
    change r - (1 : ℚ) / n = (z : ℚ) / (initialLcm q : ℚ)
    have hzRat : (z : ℚ) = (r.num : ℚ) * (m : ℚ) - (a : ℚ) := by
      simp [z]
    rw [hzRat]
    nth_rewrite 1 [← Rat.num_div_den r]
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast haPos.ne'
    rw [hnEq, Nat.cast_div haL haQ]
    have hLdecomp : (initialLcm q : ℚ) =
        (r.den : ℚ) * (m : ℕ) := by
      dsimp [m]
      exact_mod_cast (Nat.mul_div_cancel' hdenL).symm
    have hmPos : 0 < m := by
      dsimp [m]
      exact Nat.div_pos (Nat.le_of_dvd hLpos hdenL) r.den_pos
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hmPos.ne'
    have hdQ : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [hLdecomp]
    field_simp [haQ, hmQ, hdQ]
  have hpL : p ∣ initialLcm q := hpq.trans hqLSpec.2.1
  have hresDen : (r - (1 : ℚ) / n).den ∣ initialLcm q / p :=
    rat_den_dvd_div_of_eq_divInt hLpos.ne' hp.ne_zero hpL hpz hresidual
  have hdescent :
      largestPrimePowerPart (r - (1 : ℚ) / n).den < q :=
    largestPrimePowerPart_lt_of_dvd_initialLcm_div_prime hp he hq hresDen
  exact ⟨a, n, haPos, haLe, hpa, haL, hnEq, hlower, hqN, hqNpart,
    hnSmooth, hnLargest, hdescent⟩

end

end Erdos285.Lemma16

/-! ### Upstream module `ErdosProblems/Erdos285/LcmTelescope.lean` -/

/-!
# LCM increments and the small-prime-power telescope

For a prime power `q = p ^ e`, the least common multiple of `1, ..., q`
acquires exactly one new factor `p` at `q`.  At every other positive integer
the least common multiple is unchanged.  These two facts turn the cost of
Martin's small-prime-power eliminations into an exact telescoping sum.
-/

namespace Erdos285.LcmTelescope

noncomputable section

open PrimePowers

private lemma prime_log_pow_sub_one {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    p.log (p ^ e - 1) = e - 1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · have hepos : 0 < e := Nat.pos_of_ne_zero he
    have hexp : e - 1 < e := Nat.sub_lt hepos (by omega)
    have hpows : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt hexp
    omega
  · have hepos : 0 < e := Nat.pos_of_ne_zero he
    have hexp : e - 1 + 1 = e := by omega
    rw [hexp]
    exact Nat.sub_lt (pow_pos hp.pos e) (by omega)

private lemma prime_log_pow_eq_log_pred_of_ne {p e r : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hr : r.Prime) (hrp : r ≠ p) :
    r.log (p ^ e) = r.log (p ^ e - 1) := by
  have hq2 : 2 ≤ p ^ e := by
    exact IsPrimePow.two_le (hp.isPrimePow.pow he)
  have hpred : p ^ e - 1 ≠ 0 := by omega
  have hsucc : p ^ e - 1 + 1 = p ^ e := by omega
  symm
  rw [← hsucc]
  apply (Nat.log_eq_log_succ_iff hr.one_lt hpred).2
  intro hpow
  rw [hsucc] at hpow
  have hlog : r.log (p ^ e) ≠ 0 := by
    intro hz
    simp [hz] at hpow
    omega
  have hrdiv : r ∣ p ^ e := by
    rw [← hpow]
    exact dvd_pow_self r hlog
  exact hrp (Nat.prime_eq_prime_of_dvd_pow hr hp hrdiv)

/-- At a prime power `p ^ e`, the initial LCM acquires exactly one new factor
`p`. -/
theorem initialLcm_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    initialLcm (p ^ e) = p * initialLcm (p ^ e - 1) := by
  apply Nat.eq_of_factorization_eq
  · simp [initialLcm]
  · exact mul_ne_zero hp.ne_zero (by simp [initialLcm])
  · intro r
    by_cases hr : r.Prime
    · rw [show initialLcm (p ^ e) = Nat.lcmUpto (p ^ e) by rfl]
      rw [show initialLcm (p ^ e - 1) = Nat.lcmUpto (p ^ e - 1) by rfl]
      rw [Nat.factorization_lcmUpto (p ^ e) hr,
        Nat.factorization_mul hp.ne_zero (Nat.lcmUpto_ne_zero (p ^ e - 1))]
      simp only [Finsupp.add_apply]
      rw [Nat.factorization_lcmUpto (p ^ e - 1) hr]
      by_cases hrp : r = p
      · subst r
        rw [Nat.log_pow hp.one_lt, prime_log_pow_sub_one hp he]
        simp [hp]
        omega
      · rw [prime_log_pow_eq_log_pred_of_ne hp he hr hrp]
        simp [hp.factorization, hrp]
    · simp [Nat.factorization_eq_zero_of_not_prime, hr]

/-- Away from prime powers, adjoining the right endpoint does not change the
initial LCM. -/
theorem initialLcm_eq_pred_of_not_isPrimePow {q : ℕ} (hq : ¬ IsPrimePow q) :
    initialLcm q = initialLcm (q - 1) := by
  by_cases hq0 : q = 0
  · subst q
    simp [initialLcm]
  by_cases hq1 : q = 1
  · subst q
    simp [initialLcm]
  have hq2 : 2 ≤ q := by omega
  have hpred : q - 1 ≠ 0 := by omega
  have hsucc : q - 1 + 1 = q := by omega
  apply Nat.eq_of_factorization_eq
  · simp [initialLcm]
  · simp [initialLcm]
  · intro r
    by_cases hr : r.Prime
    · rw [show initialLcm q = Nat.lcmUpto q by rfl]
      rw [show initialLcm (q - 1) = Nat.lcmUpto (q - 1) by rfl]
      rw [Nat.factorization_lcmUpto q hr,
        Nat.factorization_lcmUpto (q - 1) hr]
      symm
      rw [← hsucc]
      apply (Nat.log_eq_log_succ_iff hr.one_lt hpred).2
      intro hpow
      rw [hsucc] at hpow
      have hlog : r.log q ≠ 0 := by
        intro hz
        simp [hz] at hpow
        omega
      apply hq
      rw [← hpow]
      exact hr.isPrimePow.pow hlog
    · simp [Nat.factorization_eq_zero_of_not_prime, hr]

/-- The LCM increment at `p ^ e` is equivalently a difference of two unit
fractions. -/
theorem prime_pow_cost_identity {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    (((p - 1 : ℕ) : ℚ) / initialLcm (p ^ e)) =
      (1 : ℚ) / initialLcm (p ^ e - 1) -
        (1 : ℚ) / initialLcm (p ^ e) := by
  rw [initialLcm_prime_pow hp he]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hL0 : (initialLcm (p ^ e - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (show initialLcm (p ^ e - 1) ≠ 0 by simp [initialLcm])
  push_cast [Nat.cast_sub hp.one_le]
  field_simp

/-- The cost attached to a prime power.  It will only be summed at arguments
which satisfy `IsPrimePow`. -/
def primePowerCost (q : ℕ) : ℚ :=
  ((q.minFac - 1 : ℕ) : ℚ) / initialLcm q

/-- The accumulated cost of the prime powers at most `lo`. -/
def smallPrimePowerCost (lo : ℕ) : ℚ :=
  (primePowersUpTo lo).sum primePowerCost

lemma primePowerCost_eq_sub {q : ℕ} (hq : IsPrimePow q) :
    primePowerCost q =
      (1 : ℚ) / initialLcm (q - 1) - (1 : ℚ) / initialLcm q := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  simpa [primePowerCost, hp.pow_minFac he.ne'] using
    prime_pow_cost_identity hp he.ne'

private lemma primePowersUpTo_eq_insert_pred {q : ℕ} (hq : IsPrimePow q) :
    primePowersUpTo q = insert q (primePowersUpTo (q - 1)) := by
  have hqnot : q ∉ primePowersUpTo (q - 1) := by
    intro hmem
    have hle := (mem_primePowersUpTo.mp hmem).2
    have hqpos := hq.pos
    omega
  ext t
  simp only [mem_primePowersUpTo, Finset.mem_insert]
  constructor
  · rintro ⟨htpp, htq⟩
    by_cases ht : t = q
    · exact Or.inl ht
    · exact Or.inr ⟨htpp, by omega⟩
  · rintro (rfl | ⟨htpp, htq⟩)
    · exact ⟨hq, le_rfl⟩
    · exact ⟨htpp, htq.trans (Nat.sub_le q 1)⟩

private lemma primePowersUpTo_eq_pred {q : ℕ} (hq : ¬ IsPrimePow q) :
    primePowersUpTo q = primePowersUpTo (q - 1) := by
  ext t
  simp only [mem_primePowersUpTo]
  constructor
  · rintro ⟨htpp, htq⟩
    exact ⟨htpp, by
      by_cases ht : t = q
      · exact False.elim (hq (ht ▸ htpp))
      · omega⟩
  · rintro ⟨htpp, htq⟩
    exact ⟨htpp, htq.trans (Nat.sub_le q 1)⟩

/-- Exact telescope for all small-prime-power costs. -/
theorem smallPrimePowerCost_eq (lo : ℕ) :
    smallPrimePowerCost lo =
      1 - (1 : ℚ) / initialLcm lo := by
  induction lo with
  | zero => simp [smallPrimePowerCost, primePowersUpTo, initialLcm]
  | succ n ih =>
      by_cases hq : IsPrimePow (n + 1)
      · have hnot : n + 1 ∉ primePowersUpTo n := by
          rw [mem_primePowersUpTo]
          omega
        have hset : primePowersUpTo (n + 1) =
            insert (n + 1) (primePowersUpTo n) := by
          simpa only [Nat.add_sub_cancel] using primePowersUpTo_eq_insert_pred hq
        rw [smallPrimePowerCost, hset, Finset.sum_insert hnot]
        rw [← smallPrimePowerCost, ih, primePowerCost_eq_sub hq]
        simp only [Nat.add_sub_cancel]
        ring
      · have hset : primePowersUpTo (n + 1) = primePowersUpTo n := by
          simpa only [Nat.add_sub_cancel] using primePowersUpTo_eq_pred hq
        rw [smallPrimePowerCost, hset]
        rw [← smallPrimePowerCost, ih,
          initialLcm_eq_pred_of_not_isPrimePow hq]
        simp only [Nat.add_sub_cancel]

/-- The one-step form of the telescope, arranged for direct use in a strong
induction which descends from a prime power `q` to a value below `q`. -/
theorem primePowerCost_add_smallPrimePowerCost_pred {q : ℕ}
    (hq : IsPrimePow q) :
    primePowerCost q + smallPrimePowerCost (q - 1) =
      smallPrimePowerCost q := by
  rw [primePowerCost_eq_sub hq, smallPrimePowerCost_eq,
    smallPrimePowerCost_eq]
  ring

lemma primePowerCost_nonneg (q : ℕ) : 0 ≤ primePowerCost q := by
  rw [primePowerCost]
  exact div_nonneg (by positivity) (by positivity)

theorem smallPrimePowerCost_mono : Monotone smallPrimePowerCost := by
  intro x y hxy
  rw [smallPrimePowerCost, smallPrimePowerCost]
  exact Finset.sum_le_sum_of_subset_of_nonneg (primePowersUpTo_mono hxy)
    (fun q _ _ ↦ primePowerCost_nonneg q)

/-- Budget inequality for a strict descent `q' < q`. -/
theorem primePowerCost_add_smallPrimePowerCost_of_lt {q' q : ℕ}
    (hq' : q' < q) (hq : IsPrimePow q) :
    primePowerCost q + smallPrimePowerCost q' ≤
      smallPrimePowerCost q := by
  calc
    primePowerCost q + smallPrimePowerCost q' ≤
        primePowerCost q + smallPrimePowerCost (q - 1) := by
      have hmono : smallPrimePowerCost q' ≤ smallPrimePowerCost (q - 1) :=
        smallPrimePowerCost_mono (show q' ≤ q - 1 by omega)
      linarith
    _ = smallPrimePowerCost q :=
      primePowerCost_add_smallPrimePowerCost_pred hq

/-- The total small-prime-power cost is strictly less than one. -/
theorem smallPrimePowerCost_lt_one (lo : ℕ) :
    smallPrimePowerCost lo < 1 := by
  rw [smallPrimePowerCost_eq]
  have hLpos : (0 : ℚ) < initialLcm lo := by
    exact_mod_cast (Nat.pos_of_ne_zero (by simp [initialLcm] : initialLcm lo ≠ 0))
  have hinvpos : (0 : ℚ) < 1 / initialLcm lo := div_pos zero_lt_one hLpos
  linarith

end

end Erdos285.LcmTelescope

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

open _root_.Finset
noncomputable section

open PrimePowers

lemma initialLcm_mono {x y : ℕ} (hxy : x ≤ y) :
    initialLcm x ≤ initialLcm y := by
  have hdiv : initialLcm x ∣ initialLcm y := by
    apply Finset.lcm_dvd
    intro n hn
    exact Finset.dvd_lcm (s := Icc 1 y) (f := id)
      (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hxy⟩)
  have hpos : 0 < initialLcm y := Nat.pos_of_ne_zero (by simp [initialLcm])
  exact Nat.le_of_dvd hpos hdiv

/-! ## Strict growth of the prime-power counting function -/

/-- Passing a prime-power endpoint strictly increases `piStar`. -/
lemma piStar_lt_of_lt_of_isPrimePow {x q : ℕ} (hxq : x < q)
    (hq : IsPrimePow q) : piStar x < piStar q := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨primePowersUpTo_mono hxq.le, ?_⟩
  intro heq
  have hqmem : q ∈ primePowersUpTo q := mem_primePowersUpTo.mpr ⟨hq, le_rfl⟩
  have : q ∈ primePowersUpTo x := heq.symm ▸ hqmem
  exact (not_le_of_gt hxq) (mem_primePowersUpTo.mp this).2

lemma piStar_eq_succ_pred_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    piStar q = piStar (q - 1) + 1 := by
  have hqpos : 0 < q := hq.pos
  have hqnot : q ∉ primePowersUpTo (q - 1) := by
    intro hmem
    have hle := (mem_primePowersUpTo.mp hmem).2
    omega
  have heq : primePowersUpTo q = insert q (primePowersUpTo (q - 1)) := by
    ext t
    rw [mem_primePowersUpTo]
    simp only [Finset.mem_insert, mem_primePowersUpTo]
    constructor
    · rintro ⟨htpp, htq⟩
      by_cases ht : t = q
      · exact Or.inl ht
      · exact Or.inr ⟨htpp, by omega⟩
    · rintro (rfl | ⟨htpp, htq⟩)
      · exact ⟨hq, le_rfl⟩
      · exact ⟨htpp, htq.trans (Nat.sub_le q 1)⟩
  rw [piStar, piStar, heq, Finset.card_insert_of_notMem hqnot]

lemma piStar_eq_pred_of_not_isPrimePow {q : ℕ} (hq : ¬ IsPrimePow q) :
    piStar q = piStar (q - 1) := by
  have heq : primePowersUpTo q = primePowersUpTo (q - 1) := by
    ext t
    rw [mem_primePowersUpTo, mem_primePowersUpTo]
    constructor
    · rintro ⟨htpp, htq⟩
      exact ⟨htpp, by
        by_cases ht : t = q
        · exact False.elim (hq (ht ▸ htpp))
        · have htpos := htpp.pos
          omega⟩
    · rintro ⟨htpp, htq⟩
      exact ⟨htpp, htq.trans (Nat.sub_le q 1)⟩
  change (primePowersUpTo q).card = (primePowersUpTo (q - 1)).card
  exact congrArg Finset.card heq

/-! ## A generic Lemma 15/16 step -/

/--
The common output needed from Martin's Lemmas 15 and 16 at a rational `r`.

The concrete lemmas additionally provide interval and exponential estimates.
Those estimates imply `le_bound`; the recursion itself needs only the fields
below.  `tagged` is what makes denominators introduced at different stages
automatically distinct.
-/
structure EliminationStep (B : ℕ) (r : ℚ) (U : Finset ℕ) : Prop where
  card_le_two : U.card ≤ 2
  zero_not_mem : 0 ∉ U
  le_bound : ∀ n ∈ U, n ≤ B
  tagged : ∀ n ∈ U,
    largestPrimePowerPart n = largestPrimePowerPart r.den
  descends :
    largestPrimePowerPart (r - UnitFractions.rec_sum U).den <
      largestPrimePowerPart r.den

/-- A Lemma 16 step together with its exact share of the telescoping
reciprocal budget. -/
structure SmallEliminationStep (B : ℕ) (r : ℚ) (U : Finset ℕ) : Prop
    extends EliminationStep B r U where
  card_le_one : U.card ≤ 1
  rec_sum_le_cost : UnitFractions.rec_sum U ≤
    LcmTelescope.primePowerCost (largestPrimePowerPart r.den)

theorem exists_smallEliminationStep_of_lemma16
    (B lo : ℕ) (hL : initialLcm lo ≤ B)
    (r : ℚ) (hden : r.den ≠ 1)
    (hrlo : largestPrimePowerPart r.den ≤ lo) :
    ∃ U : Finset ℕ, SmallEliminationStep B r U := by
  have hden2 : 2 ≤ r.den := by
    have := r.den_pos
    omega
  let q := largestPrimePowerPart r.den
  have hqpp : IsPrimePow q := (largestPrimePowerPart_spec hden2).1
  obtain ⟨p, e, hp, he, hqpow⟩ := (isPrimePow_nat_iff q).mp hqpp
  obtain ⟨a, n, haPos, haLe, hpa, haL, hnEq, hnLower, hqN, hqNpart,
      hnSmooth, hnLargest, hdesc⟩ :=
    Lemma16.smallPrimePower_elimination (p := p) (e := e) (q := q)
      r hp he hqpow.symm rfl
  have hLpos : 0 < initialLcm q :=
    Nat.pos_of_ne_zero (by simp [initialLcm])
  have hnPos : 0 < n := by
    rw [hnEq]
    exact Nat.div_pos (Nat.le_of_dvd hLpos haL) haPos
  have hnLeLq : n ≤ initialLcm q := by
    rw [hnEq]
    exact Nat.div_le_self _ _
  have hnB : n ≤ B :=
    hnLeLq.trans ((initialLcm_mono hrlo).trans hL)
  have hunitEq : (1 : ℚ) / n = (a : ℚ) / initialLcm q := by
    rw [hnEq, Nat.cast_div_charZero haL]
    have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLQ : (initialLcm q : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hLpos.ne'
    field_simp [haQ, hLQ]
  have hcost : (1 : ℚ) / n ≤ LcmTelescope.primePowerCost q := by
    have hmin : q.minFac = p := by
      rw [← hqpow, hp.pow_minFac he.ne']
    rw [hunitEq, LcmTelescope.primePowerCost, hmin]
    exact (div_le_div_iff_of_pos_right (by exact_mod_cast hLpos)).2
      (by exact_mod_cast haLe)
  refine ⟨{n}, ?_⟩
  refine
    { toEliminationStep :=
        { card_le_two := by simp
          zero_not_mem := by simpa using hnPos.ne
          le_bound := by
            intro m hm
            simp only [Finset.mem_singleton] at hm
            subst m
            exact hnB
          tagged := by
            intro m hm
            simp only [Finset.mem_singleton] at hm
            subst m
            exact hnLargest
          descends := by simpa [UnitFractions.rec_sum] using hdesc }
      card_le_one := by simp
      rec_sum_le_cost := by simpa [UnitFractions.rec_sum, q] using hcost }

/-- The Lemma 16 descent with the reciprocal cost retained.  Since Lemma 16
adds one denominator at each visited prime power, its cost is bounded by the
exact LCM telescope below the initial largest part. -/
structure SmallEliminationResult (B : ℕ) (r : ℚ) (E : Finset ℕ) : Prop where
  zero_not_mem : 0 ∉ E
  le_bound : ∀ n ∈ E, n ≤ B
  card_le : E.card ≤ piStar (largestPrimePowerPart r.den)
  tag_le : ∀ n ∈ E,
    largestPrimePowerPart n ≤ largestPrimePowerPart r.den
  residual_isInt : ∃ z : ℤ, r - UnitFractions.rec_sum E = z
  rec_sum_le_cost : UnitFractions.rec_sum E ≤
    LcmTelescope.smallPrimePowerCost (largestPrimePowerPart r.den)

/-- Complete current-factor Lemma 16 descent, including Martin's telescoping
budget. -/
theorem exists_smallEliminationResult_of_lemma16
    (B lo : ℕ) (hL : initialLcm lo ≤ B)
    (r : ℚ) (hrlo : largestPrimePowerPart r.den ≤ lo) :
    ∃ E : Finset ℕ, SmallEliminationResult B r E := by
  suffices hmain : ∀ q : ℕ, ∀ s : ℚ,
      largestPrimePowerPart s.den = q → q ≤ lo →
        ∃ E : Finset ℕ, SmallEliminationResult B s E by
    exact hmain (largestPrimePowerPart r.den) r rfl hrlo
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
      intro s hqeq hqlo
      by_cases hden : s.den = 1
      · refine ⟨∅, ?_⟩
        refine
          { zero_not_mem := by simp
            le_bound := by simp
            card_le := by simp
            tag_le := by simp
            residual_isInt := ?_
            rec_sum_le_cost := ?_ }
        · simpa using isInt_of_primePowerParts_empty
            ((den_eq_one_iff_primePowerParts_empty s).mp hden)
        · simp only [UnitFractions.rec_sum, Finset.sum_empty]
          rw [LcmTelescope.smallPrimePowerCost]
          exact Finset.sum_nonneg fun t _ ↦
            LcmTelescope.primePowerCost_nonneg t
      · obtain ⟨U, hU⟩ :=
          exists_smallEliminationStep_of_lemma16 B lo hL s hden
            (hqeq.trans_le hqlo)
        let s' : ℚ := s - UnitFractions.rec_sum U
        have hdesc : largestPrimePowerPart s'.den < q := by
          simpa [s', hqeq] using hU.descends
        obtain ⟨E, hE⟩ := ih (largestPrimePowerPart s'.den) hdesc s' rfl
          (hdesc.le.trans hqlo)
        have hden2 : 2 ≤ s.den := by
          have := s.den_pos
          omega
        have hqpp : IsPrimePow q := by
          rw [← hqeq]
          exact (largestPrimePowerPart_spec hden2).1
        have hpi : piStar (largestPrimePowerPart s'.den) < piStar q :=
          piStar_lt_of_lt_of_isPrimePow hdesc hqpp
        have hdisjoint : Disjoint U E := by
          rw [Finset.disjoint_left]
          intro n hnU hnE
          have htagU : largestPrimePowerPart n = q := by
            simpa [hqeq] using hU.tagged n hnU
          have htagE := hE.tag_le n hnE
          omega
        refine ⟨U ∪ E, ?_⟩
        refine
          { zero_not_mem := ?_
            le_bound := ?_
            card_le := ?_
            tag_le := ?_
            residual_isInt := ?_
            rec_sum_le_cost := ?_ }
        · simpa only [Finset.mem_union, not_or] using
            ⟨hU.zero_not_mem, hE.zero_not_mem⟩
        · intro n hn
          rcases Finset.mem_union.mp hn with hnU | hnE
          · exact hU.le_bound n hnU
          · exact hE.le_bound n hnE
        · rw [Finset.card_union_of_disjoint hdisjoint]
          calc
            U.card + E.card ≤ 1 + piStar (largestPrimePowerPart s'.den) :=
              Nat.add_le_add hU.card_le_one hE.card_le
            _ ≤ piStar q := by omega
            _ = piStar (largestPrimePowerPart s.den) := by rw [hqeq]
        · intro n hn
          rcases Finset.mem_union.mp hn with hnU | hnE
          · rw [hU.tagged n hnU, hqeq]
          · exact (hE.tag_le n hnE).trans hdesc.le |>.trans_eq hqeq.symm
        · obtain ⟨z, hz⟩ := hE.residual_isInt
          refine ⟨z, ?_⟩
          rw [UnitFractions.rec_sum_disjoint hdisjoint]
          dsimp [s'] at hz
          linarith
        · rw [UnitFractions.rec_sum_disjoint hdisjoint]
          calc
            UnitFractions.rec_sum U + UnitFractions.rec_sum E ≤
                LcmTelescope.primePowerCost q +
                  LcmTelescope.smallPrimePowerCost
                    (largestPrimePowerPart s'.den) := by
              exact add_le_add (by simpa [hqeq] using hU.rec_sum_le_cost)
                hE.rec_sum_le_cost
            _ ≤ LcmTelescope.smallPrimePowerCost q :=
              LcmTelescope.primePowerCost_add_smallPrimePowerCost_of_lt
                hdesc hqpp
            _ = LcmTelescope.smallPrimePowerCost
                (largestPrimePowerPart s.den) := by rw [hqeq]

/-- A rational integer of absolute value less than one is zero. -/
lemma eq_zero_of_isInt_of_abs_lt_one {r : ℚ} (hint : ∃ z : ℤ, r = z)
    (hr : |r| < 1) : r = 0 := by
  obtain ⟨z, rfl⟩ := hint
  have hz : |z| < 1 := by exact_mod_cast hr
  have hznonneg : 0 ≤ |z| := abs_nonneg z
  have habs : |z| = 0 := by omega
  simp only [abs_eq_zero] at habs
  simp [habs]

/-! ## Scheduling Lemma 15 through all large prime powers -/

/-- The output of Lemma 15 when it is run at a scheduled prime power `q`.
Unlike `EliminationStep`, the scheduled `q` need not currently occur in the
reduced denominator. -/
structure ScheduledStep (r : ℚ) (q : ℕ) (U : Finset ℕ) : Prop where
  card_le_two : U.card ≤ 2
  card_eq_two_of_odd : Odd q → U.card = 2
  zero_not_mem : 0 ∉ U
  tagged : ∀ n ∈ U, largestPrimePowerPart n = q
  lower : ∀ n ∈ U, q ^ 2 ≤ 5 * n
  upper : ∀ n ∈ U, n ≤ q ^ 2
  descends :
    largestPrimePowerPart (r - UnitFractions.rec_sum U).den < q

/-- The total reciprocal majorant charged to the prime-power stages in
`(lo,q]`.  Each Lemma 15 stage costs at most `10/t^2`. -/
def largeSquareCost (lo q : ℕ) : ℝ :=
  ∑ t ∈ RoughCounts.largePrimePowers q lo, 10 / (t : ℝ) ^ 2

lemma largePrimePowers_succ_of_isPrimePow {lo q : ℕ} (hloq : lo < q)
    (hq : IsPrimePow q) :
    RoughCounts.largePrimePowers q lo =
      insert q (RoughCounts.largePrimePowers (q - 1) lo) := by
  ext t
  simp only [RoughCounts.largePrimePowers, Finset.mem_filter,
    Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hlt, htle⟩, htpp⟩
    by_cases htq : t = q
    · exact Or.inl htq
    · exact Or.inr ⟨⟨hlt, by omega⟩, htpp⟩
  · rintro (rfl | ⟨⟨hlt, htle⟩, htpp⟩)
    · exact ⟨⟨by omega, le_rfl⟩, hq⟩
    · exact ⟨⟨hlt, htle.trans (Nat.sub_le q 1)⟩, htpp⟩

lemma largePrimePowers_pred_of_not_isPrimePow {lo q : ℕ}
    (hq : ¬ IsPrimePow q) :
    RoughCounts.largePrimePowers q lo =
      RoughCounts.largePrimePowers (q - 1) lo := by
  ext t
  simp only [RoughCounts.largePrimePowers, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlt, htle⟩, htpp⟩
    exact ⟨⟨hlt, by
      by_cases htq : t = q
      · exact False.elim (hq (htq ▸ htpp))
      · omega⟩, htpp⟩
  · rintro ⟨⟨hlt, htle⟩, htpp⟩
    exact ⟨⟨hlt, htle.trans (Nat.sub_le q 1)⟩, htpp⟩

lemma largeSquareCost_succ_of_isPrimePow {lo q : ℕ} (hloq : lo < q)
    (hq : IsPrimePow q) :
    largeSquareCost lo q = largeSquareCost lo (q - 1) + 10 / (q : ℝ) ^ 2 := by
  rw [largeSquareCost, largeSquareCost,
    largePrimePowers_succ_of_isPrimePow hloq hq]
  have hnot : q ∉ RoughCounts.largePrimePowers (q - 1) lo := by
    rw [RoughCounts.largePrimePowers, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.sum_insert hnot]
  ring

lemma largeSquareCost_pred_of_not_isPrimePow {lo q : ℕ}
    (hq : ¬ IsPrimePow q) :
    largeSquareCost lo q = largeSquareCost lo (q - 1) := by
  simp only [largeSquareCost,
    largePrimePowers_pred_of_not_isPrimePow hq]

lemma ScheduledStep.rec_sum_le_cost {r : ℚ} {q : ℕ} {U : Finset ℕ}
    (hq : IsPrimePow q) (h : ScheduledStep r q U) :
    (UnitFractions.rec_sum U : ℝ) ≤ 10 / (q : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hterm : ∀ n ∈ U, (1 : ℝ) / n ≤ 5 / (q : ℝ) ^ 2 := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast (Nat.pos_of_ne_zero (fun hn0 ↦ h.zero_not_mem (hn0 ▸ hn)))
    rw [div_le_div_iff₀ hnpos (sq_pos_of_pos hqpos)]
    norm_num
    exact_mod_cast h.lower n hn
  rw [UnitFractions.rec_sum]
  push_cast
  calc
    (∑ n ∈ U, (1 : ℝ) / n) ≤ U.card * (5 / (q : ℝ) ^ 2) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul U (fun n ↦ (1 : ℝ) / n)
        (5 / (q : ℝ) ^ 2) hterm
    _ ≤ 2 * (5 / (q : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_le_two)
        (div_nonneg (by positivity) (sq_nonneg _))
    _ = 10 / (q : ℝ) ^ 2 := by ring

/-- The concrete scheduled step supplied by Martin's Lemma 15. -/
theorem exists_scheduledStep_of_lemma15
    (q : ℕ) (hqpp : IsPrimePow q) (hq4 : 4 ≤ q)
    (r : ℚ) (hr : largestPrimePowerPart r.den ≤ q) :
    ∃ U : Finset ℕ, ScheduledStep r q U := by
  obtain ⟨U, hinterval, hodd, heven, htag, hdesc⟩ :=
    MartinCorrection.exists_elimination_set q hqpp hq4 r hr
  have hcard : U.card ≤ 2 := by
    rcases Nat.even_or_odd q with hqeven | hqodd
    · exact (heven hqeven).trans (by omega)
    · rw [hodd hqodd]
  have hzero : 0 ∉ U := by
    intro h0
    have hlower := (hinterval 0 h0).1
    have hqpos := hqpp.pos
    norm_num at hlower
    omega
  exact ⟨U,
    { card_le_two := hcard
      card_eq_two_of_odd := hodd
      zero_not_mem := hzero
      tagged := htag
      lower := fun n hn ↦ (hinterval n hn).1
      upper := fun n hn ↦ (hinterval n hn).2
      descends := hdesc }⟩

/-- The result of processing every prime power in `(lo,q]`, in decreasing
order. -/
structure ScheduledResult (lo q : ℕ) (r : ℚ)
    (E : Finset ℕ) (s : ℚ) : Prop where
  zero_not_mem : 0 ∉ E
  card_le : E.card ≤ 2 * (piStar q - piStar lo)
  tag_range : ∀ n ∈ E,
    lo < largestPrimePowerPart n ∧ largestPrimePowerPart n ≤ q
  denominator_range : ∀ n ∈ E,
    largestPrimePowerPart n ^ 2 ≤ 5 * n ∧
      n ≤ largestPrimePowerPart n ^ 2
  residual_eq : s = r - UnitFractions.rec_sum E
  residual_smooth : largestPrimePowerPart s.den ≤ lo
  rec_sum_le_cost : (UnitFractions.rec_sum E : ℝ) ≤ largeSquareCost lo q
  odd_stage : ∀ t, lo < t → t ≤ q → IsPrimePow t → Odd t →
    ∃ U ⊆ E, U.card = 2 ∧
      ∀ n ∈ U, largestPrimePowerPart n = t

/--
Run Lemma 15 at every large prime power, including prime powers which do not
occur in the current reduced denominator.  This is the source-faithful
schedule responsible for the eventual near-exact term count.
-/
theorem exists_scheduledResult
    (lo : ℕ) (hlo : 1 ≤ lo)
    (step : ∀ q : ℕ, ∀ r : ℚ, lo < q → IsPrimePow q →
      largestPrimePowerPart r.den ≤ q →
        ∃ U : Finset ℕ, ScheduledStep r q U)
    (q : ℕ) (r : ℚ) (hrq : largestPrimePowerPart r.den ≤ q) :
    ∃ E : Finset ℕ, ∃ s : ℚ, ScheduledResult lo q r E s := by
  induction q using Nat.strong_induction_on generalizing r with
  | h q ih =>
      by_cases hqlo : q ≤ lo
      · refine ⟨∅, r, ?_⟩
        refine
          { zero_not_mem := by simp
            card_le := by
              simp only [Finset.card_empty, zero_le]
            tag_range := by simp
            denominator_range := by simp
            residual_eq := by simp
            residual_smooth := hrq.trans hqlo
            rec_sum_le_cost := by
              simp only [UnitFractions.rec_sum, Finset.sum_empty, Rat.cast_zero]
              exact Finset.sum_nonneg fun _ _ ↦
                div_nonneg (by positivity) (sq_nonneg _)
            odd_stage := ?_ }
        intro t hlot htq
        omega
      · have hloq : lo < q := Nat.lt_of_not_ge hqlo
        by_cases hqpp : IsPrimePow q
        · obtain ⟨U, hU⟩ := step q r hloq hqpp hrq
          let r' : ℚ := r - UnitFractions.rec_sum U
          have hdesc : largestPrimePowerPart r'.den < q := by
            simpa [r'] using hU.descends
          obtain ⟨E, s, hE⟩ := ih (q - 1) (by omega) r' (by omega)
          have hdisjoint : Disjoint U E := by
            rw [Finset.disjoint_left]
            intro n hnU hnE
            have htagU := hU.tagged n hnU
            have htagE := (hE.tag_range n hnE).2
            omega
          refine ⟨U ∪ E, s, ?_⟩
          refine
            { zero_not_mem := ?_
              card_le := ?_
              tag_range := ?_
              denominator_range := ?_
              residual_eq := ?_
              residual_smooth := hE.residual_smooth
              rec_sum_le_cost := ?_
              odd_stage := ?_ }
          · simpa only [Finset.mem_union, not_or] using
              ⟨hU.zero_not_mem, hE.zero_not_mem⟩
          · rw [Finset.card_union_of_disjoint hdisjoint]
            calc
              U.card + E.card ≤ 2 + 2 * (piStar (q - 1) - piStar lo) :=
                Nat.add_le_add hU.card_le_two hE.card_le
              _ = 2 * (piStar q - piStar lo) := by
                have hloPred : lo ≤ q - 1 := by omega
                have hpiLo : piStar lo ≤ piStar (q - 1) := piStar_mono hloPred
                rw [piStar_eq_succ_pred_of_isPrimePow hqpp]
                omega
          · intro n hn
            rcases Finset.mem_union.mp hn with hnU | hnE
            · rw [hU.tagged n hnU]
              exact ⟨hloq, le_rfl⟩
            · have hnrange := hE.tag_range n hnE
              exact ⟨hnrange.1, hnrange.2.trans (Nat.sub_le q 1)⟩
          · intro n hn
            rcases Finset.mem_union.mp hn with hnU | hnE
            · rw [hU.tagged n hnU]
              exact ⟨hU.lower n hnU, hU.upper n hnU⟩
            · exact hE.denominator_range n hnE
          · rw [hE.residual_eq, UnitFractions.rec_sum_disjoint hdisjoint]
            dsimp [r']
            ring
          · rw [UnitFractions.rec_sum_disjoint hdisjoint, Rat.cast_add,
              largeSquareCost_succ_of_isPrimePow hloq hqpp]
            nlinarith [hU.rec_sum_le_cost hqpp, hE.rec_sum_le_cost]
          · intro t hlot htq htpp htodd
            rcases lt_or_eq_of_le htq with htlt | rfl
            · obtain ⟨V, hVE, hVcard, hVtag⟩ :=
                hE.odd_stage t hlot (by omega) htpp htodd
              exact ⟨V, hVE.trans subset_union_right, hVcard, hVtag⟩
            · exact ⟨U, subset_union_left, hU.card_eq_two_of_odd htodd, hU.tagged⟩
        · have hnext : largestPrimePowerPart r.den ≤ q - 1 := by
            by_contra hnot
            have heq : largestPrimePowerPart r.den = q := by omega
            have hden2 : 2 ≤ r.den := by
              have hpartle := largestPrimePowerPart_le (n := r.den)
              omega
            exact hqpp (heq ▸ (largestPrimePowerPart_spec hden2).1)
          obtain ⟨E, s, hE⟩ := ih (q - 1) (by omega) r hnext
          refine ⟨E, s, ?_⟩
          refine
            { zero_not_mem := hE.zero_not_mem
              card_le := ?_
              tag_range := ?_
              denominator_range := hE.denominator_range
              residual_eq := hE.residual_eq
              residual_smooth := hE.residual_smooth
              rec_sum_le_cost := by
                simpa [largeSquareCost_pred_of_not_isPrimePow hqpp] using
                  hE.rec_sum_le_cost
              odd_stage := ?_ }
          · simpa [piStar_eq_pred_of_not_isPrimePow hqpp] using hE.card_le
          · intro n hn
            have hnrange := hE.tag_range n hn
            exact ⟨hnrange.1, hnrange.2.trans (Nat.sub_le q 1)⟩
          · intro t hlot htq htpp htodd
            have htlt : t < q := lt_of_le_of_ne htq (fun heq ↦ hqpp (heq ▸ htpp))
            exact hE.odd_stage t hlot (by omega) htpp htodd

/-! ## Mixed Lemma 15 / Lemma 16 recursion -/

/-- The complete preliminary correction before the final cardinality padding
step. -/
structure PreliminaryResult (B lo y : ℕ) (r : ℚ) (E : Finset ℕ) : Prop where
  zero_not_mem : 0 ∉ E
  le_bound : ∀ n ∈ E, n ≤ B
  card_le : E.card ≤ 2 * piStar y
  tag_le : ∀ n ∈ E, largestPrimePowerPart n ≤ y
  residual_isInt : ∃ z : ℤ, r - UnitFractions.rec_sum E = z
  odd_large_stage : ∀ t, lo < t → t ≤ y → IsPrimePow t → Odd t →
    ∃ U ⊆ E, U.card = 2 ∧
      (∀ n ∈ U, largestPrimePowerPart n = t) ∧
      ∀ n ∈ U, t ^ 2 ≤ 5 * n

lemma PreliminaryResult.residual_eq_zero {B lo y : ℕ} {r : ℚ}
    {E : Finset ℕ} (h : PreliminaryResult B lo y r E)
    (hsmall : |r - UnitFractions.rec_sum E| < 1) :
    r - UnitFractions.rec_sum E = 0 :=
  eq_zero_of_isInt_of_abs_lt_one h.residual_isInt hsmall

/-- A preliminary correction carrying the quantitative estimate needed to
show that its terminal integer is zero. -/
structure BudgetedPreliminaryResult (lo y : ℕ) (r : ℚ)
    (E : Finset ℕ) : Prop extends PreliminaryResult (y ^ 2) lo y r E where
  rec_sum_lt : (UnitFractions.rec_sum E : ℝ) < 1 + largeSquareCost lo y

/-- Lemmas 15 and 16, combined with the exact small-prime-power telescope. -/
theorem exists_budgetedPreliminaryResult_of_lemmas
    (lo y : ℕ) (hlo : 3 ≤ lo) (hloy : lo ≤ y)
    (hL : initialLcm lo ≤ y ^ 2)
    (r : ℚ) (hry : largestPrimePowerPart r.den ≤ y) :
    ∃ E : Finset ℕ, BudgetedPreliminaryResult lo y r E := by
  obtain ⟨A, s, hA⟩ := exists_scheduledResult lo (by omega)
    (fun q t hloq hqpp ht ↦
      exists_scheduledStep_of_lemma15 q hqpp (by omega) t ht)
    y r hry
  obtain ⟨C, hC⟩ :=
    exists_smallEliminationResult_of_lemma16 (y ^ 2) lo hL s
      hA.residual_smooth
  have hdisjoint : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro n hnA hnC
    have hnAlo := (hA.tag_range n hnA).1
    have hnCle := (hC.tag_le n hnC).trans hA.residual_smooth
    omega
  refine ⟨A ∪ C, ?_⟩
  refine
    { toPreliminaryResult :=
        { zero_not_mem := by
            simpa only [Finset.mem_union, not_or] using
              ⟨hA.zero_not_mem, hC.zero_not_mem⟩
          le_bound := ?_
          card_le := ?_
          tag_le := ?_
          residual_isInt := ?_
          odd_large_stage := ?_ }
      rec_sum_lt := ?_ }
  · intro n hn
    rcases Finset.mem_union.mp hn with hnA | hnC
    · exact (hA.denominator_range n hnA).2.trans
        (Nat.pow_le_pow_left (hA.tag_range n hnA).2 2)
    · exact hC.le_bound n hnC
  · rw [Finset.card_union_of_disjoint hdisjoint]
    calc
      A.card + C.card ≤
          2 * (piStar y - piStar lo) +
            piStar (largestPrimePowerPart s.den) :=
        Nat.add_le_add hA.card_le hC.card_le
      _ ≤ 2 * (piStar y - piStar lo) + piStar lo := by
        exact Nat.add_le_add_left (piStar_mono hA.residual_smooth) _
      _ ≤ 2 * (piStar y - piStar lo) + 2 * piStar lo := by omega
      _ = 2 * piStar y := by
        have hpile : piStar lo ≤ piStar y := piStar_mono hloy
        omega
  · intro n hn
    rcases Finset.mem_union.mp hn with hnA | hnC
    · exact (hA.tag_range n hnA).2
    · exact (hC.tag_le n hnC).trans hA.residual_smooth |>.trans hloy
  · obtain ⟨z, hz⟩ := hC.residual_isInt
    refine ⟨z, ?_⟩
    rw [UnitFractions.rec_sum_disjoint hdisjoint]
    linarith [hA.residual_eq]
  · intro t hlot hty htpp htodd
    obtain ⟨U, hUA, hUcard, hUtag⟩ :=
      hA.odd_stage t hlot hty htpp htodd
    refine ⟨U, hUA.trans subset_union_left, hUcard, hUtag, ?_⟩
    intro n hn
    have hden := hA.denominator_range n (hUA hn)
    simpa [hUtag n hn] using hden.1
  · have hCltQ : UnitFractions.rec_sum C < 1 :=
      hC.rec_sum_le_cost.trans_lt
        (LcmTelescope.smallPrimePowerCost_lt_one _)
    have hClt : (UnitFractions.rec_sum C : ℝ) < 1 := by
      exact_mod_cast hCltQ
    rw [UnitFractions.rec_sum_disjoint hdisjoint, Rat.cast_add]
    linarith [hA.rec_sum_le_cost]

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

/-- Padding directly to a prescribed target cardinality. -/
theorem exists_padded_to_card {A : Finset ℕ} {n K : ℕ}
    (hnA : n ∈ A) (hnmax : ∀ a ∈ A, a ≤ n)
    (hzero : 0 ∉ A) (hcard : A.card ≤ K)
    (hdeficit : K - A.card < n) :
    ∃ E : Finset ℕ,
      E.card = K ∧
      UnitFractions.rec_sum E = UnitFractions.rec_sum A ∧
      0 ∉ E ∧
      ∀ a ∈ E, a ≤ (n + (K - A.card)) ^ 2 := by
  let m := K - A.card
  refine ⟨padAt A n m, ?_⟩
  obtain ⟨hcardPad, hsumPad, hzeroPad, hboundPad⟩ :=
    padAt_spec hnA hnmax hzero hdeficit
  refine ⟨?_, hsumPad, hzeroPad, hboundPad⟩
  dsimp [m] at hcardPad ⊢
  omega

/-! ## Final padding bound -/

/--
Turn a preliminary exact correction into the exact cardinality
`2 * piStar y`.  Bertrand's postulate supplies an odd prime in `(y/2,y]`;
the scheduled Lemma 15 stage at that prime provides a denominator large enough
to absorb the entire cardinality deficit.  The square estimate from
`padAt_spec` is then at most `2*y^4`.
-/
theorem exists_exactCard_of_preliminary
    {lo y : ℕ} {r : ℚ} {A : Finset ℕ}
    (hy : 40 ≤ y) (hlo : lo < y / 2)
    (hA : PreliminaryResult (y ^ 2) lo y r A)
    (hsmall : |r - UnitFractions.rec_sum A| < 1) :
    ∃ E : Finset ℕ,
      E.card = 2 * piStar y ∧
      UnitFractions.rec_sum E = r ∧
      0 ∉ E ∧
      ∀ n ∈ E, n ≤ 2 * y ^ 4 := by
  have hyhalf : y / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hyhp, hpyle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (y / 2) hyhalf
  have hpy : p ≤ y := hpyle.trans (by omega)
  have hp2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hpp : IsPrimePow p := ⟨p, 1, hp.prime, by omega, by simp⟩
  obtain ⟨U, hUA, hUcard, hUtag, hUlower⟩ :=
    hA.odd_large_stage p (hlo.trans hyhp) hpy hpp hpodd
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨n, hnU⟩ := hUne
  have hnA : n ∈ A := hUA hnU
  have hAne : A.Nonempty := ⟨n, hnA⟩
  let N : ℕ := A.max' hAne
  have hnN : n ≤ N := by
    exact Finset.le_max' A n hnA
  have hNmem : N ∈ A := Finset.max'_mem A hAne
  have hNmax : ∀ a ∈ A, a ≤ N := by
    intro a ha
    exact Finset.le_max' A a ha
  have hNupper : N ≤ y ^ 2 := hA.le_bound N hNmem
  let K : ℕ := 2 * piStar y
  let d : ℕ := K - A.card
  have hcardAK : A.card ≤ K := by
    simpa [K] using hA.card_le
  have hKle : K ≤ 2 * y := by
    dsimp [K]
    exact Nat.mul_le_mul_left 2 (piStar_le y)
  have hdle : d ≤ 2 * y := by
    exact (Nat.sub_le K A.card).trans hKle
  have hyhalfBound : y ≤ 2 * (y / 2) + 1 := by omega
  have hpSq : 10 * y < p ^ 2 := by
    nlinarith
  have hpn : p ^ 2 ≤ 5 * n := hUlower n hnU
  have hnlarge : 2 * y < n := by nlinarith
  have hdN : d < N := hdle.trans_lt (hnlarge.trans_le hnN)
  obtain ⟨E, hEcard, hEsum, hEzero, hEbound⟩ :=
    exists_padded_to_card hNmem hNmax hA.zero_not_mem hcardAK hdN
  have hAsum : UnitFractions.rec_sum A = r := by
    have hz := hA.residual_eq_zero hsmall
    linarith
  have hsumBound : N + d ≤ y ^ 2 + 2 * y := Nat.add_le_add hNupper hdle
  have hfour : 4 * (N + d) ≤ 5 * y ^ 2 := by
    nlinarith [show 8 * y ≤ y ^ 2 by nlinarith]
  have hsquare : (N + d) ^ 2 ≤ 2 * y ^ 4 := by
    nlinarith [sq_nonneg (4 * (N + d)), sq_nonneg (5 * y ^ 2)]
  refine ⟨E, ?_, ?_, hEzero, ?_⟩
  · simpa [K] using hEcard
  · exact hEsum.trans hAsum
  · intro a ha
    exact (hEbound a ha).trans (by simpa [N, d] using hsquare)

/-- Converting a Chebyshev bound at a cutoff into the concrete `y^2` LCM
bound required by the small-prime-power construction. -/
lemma initialLcm_le_sq_of_chebyshev {lo y : ℕ} (hy : 1 ≤ y)
    (hlo : (lo : ℝ) ≤ Real.log (y : ℝ))
    (hpsi : chebyshev_second (lo : ℝ) ≤ 2 * (lo : ℝ)) :
    initialLcm lo ≤ y ^ 2 := by
  have hLpos : (0 : ℝ) < initialLcm lo := by
    exact_mod_cast
      (Nat.pos_of_ne_zero (by simp [initialLcm] : initialLcm lo ≠ 0))
  have hypos : (0 : ℝ) < y := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hy)
  have hlogL : Real.log (initialLcm lo : ℝ) =
      chebyshev_second (lo : ℝ) := by
    change Real.log (Nat.lcmUpto lo : ℝ) = Chebyshev.psi (lo : ℝ)
    exact (Chebyshev.psi_eq_log_lcmUpto lo).symm
  have hlogle : Real.log (initialLcm lo : ℝ) ≤
      2 * Real.log (y : ℝ) := by
    rw [hlogL]
    linarith
  have hexp := Real.exp_le_exp.mpr hlogle
  rw [Real.exp_log hLpos] at hexp
  have hrhs : Real.exp (2 * Real.log (y : ℝ)) = (y : ℝ) ^ 2 := by
    rw [show 2 * Real.log (y : ℝ) =
      Real.log (y : ℝ) + Real.log (y : ℝ) by ring,
      Real.exp_add, Real.exp_log hypos]
    ring
  rw [hrhs] at hexp
  exact_mod_cast hexp

/-- A convenient elementary cutoff separation used by the eventual wrapper. -/
lemma log_lt_quarter_natCast (y : ℕ) (hy : 40 ≤ y) :
    Real.log (y : ℝ) < (y : ℝ) / 4 := by
  have hyR : (0 : ℝ) < y := by positivity
  have hdiv : 0 < (y : ℝ) / 8 := div_pos hyR (by norm_num)
  have hbase := Real.log_le_sub_one_of_pos hdiv
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    nlinarith [Real.log_two_lt_d9]
  have hlog8 : Real.log (8 : ℝ) < 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    nlinarith
  have hdecomp : Real.log (y : ℝ) =
      Real.log 8 + Real.log ((y : ℝ) / 8) := by
    rw [Real.log_div hyR.ne' (by norm_num : (8 : ℝ) ≠ 0)]
    linarith
  rw [hdecomp]
  have hyR40 : (40 : ℝ) ≤ y := by exact_mod_cast hy
  nlinarith

lemma naturalLogCutoff_lt_half (y : ℕ) (hy : 40 ≤ y) :
    RoughCounts.naturalLogCutoff y < y / 2 := by
  have hy1 : 1 ≤ y := by omega
  have hlognonneg : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy1)
  have hfloor : ((RoughCounts.naturalLogCutoff y : ℕ) : ℝ) ≤
      Real.log (y : ℝ) := Nat.floor_le hlognonneg
  have hlog := log_lt_quarter_natCast y hy
  have hnat : y < 4 * (y / 2) := by omega
  have hreal : (y : ℝ) < 4 * ((y / 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hquarter : (y : ℝ) / 4 < ((y / 2 : ℕ) : ℝ) := by
    nlinarith
  exact_mod_cast hfloor.trans_lt (hlog.trans hquarter)

/-- Finite, quantitative form of Martin's Proposition 7.  The positive
constant `c` is arbitrary; the source's `1/log y` is the case `c = 1`, while
the upper-bound assembly uses `c = 1/6` to absorb the fifth-root floor. -/
theorem proposition7_of_cutoff
    {c : ℝ} (_hc : 0 < c) {lo y : ℕ} {r : ℚ}
    (hy : 40 ≤ y) (hlo : 3 ≤ lo) (hloy : lo ≤ y)
    (hlohalf : lo < y / 2) (hL : initialLcm lo ≤ y ^ 2)
    (hry : largestPrimePowerPart r.den ≤ y)
    (hrLower : c / Real.log (y : ℝ) < (r : ℝ))
    (hrUpper : (r : ℝ) < 1)
    (htail : largeSquareCost lo y < c / Real.log (y : ℝ)) :
    ∃ E : Finset ℕ,
      E.card = 2 * piStar y ∧
      UnitFractions.rec_sum E = r ∧
      0 ∉ E ∧
      ∀ n ∈ E, n ≤ 2 * y ^ 4 := by
  obtain ⟨A, hA⟩ :=
    exists_budgetedPreliminaryResult_of_lemmas lo y hlo hloy hL r hry
  have hsumlt : (UnitFractions.rec_sum A : ℝ) < 1 + (r : ℝ) := by
    linarith [hA.rec_sum_lt]
  have hsum_nonnegQ : 0 ≤ UnitFractions.rec_sum A :=
    UnitFractions.rec_sum_nonneg
  have hsum_nonneg : (0 : ℝ) ≤ UnitFractions.rec_sum A := by
    exact_mod_cast hsum_nonnegQ
  have hresLower : (-1 : ℝ) < (r : ℝ) - UnitFractions.rec_sum A := by
    linarith
  have hresUpper : (r : ℝ) - UnitFractions.rec_sum A < 1 := by
    linarith
  have hsmallR : |(r : ℝ) - UnitFractions.rec_sum A| < 1 :=
    (abs_lt).2 ⟨hresLower, hresUpper⟩
  have hsmall : |r - UnitFractions.rec_sum A| < (1 : ℚ) := by
    exact_mod_cast hsmallR
  exact exists_exactCard_of_preliminary hy hlohalf hA.toPreliminaryResult hsmall

/-- At the natural logarithmic cutoff, the small denominators supplied by
Lemma 16 are eventually at most `y^2`. -/
lemma eventually_initialLcm_naturalLogCutoff_le_sq :
    ∀ᶠ y : ℕ in Filter.atTop,
      initialLcm (RoughCounts.naturalLogCutoff y) ≤ y ^ 2 := by
  have hc2 : 2 * Real.log 2 < (2 : ℝ) := by
    nlinarith [Real.log_two_lt_d9]
  have hpsiReal := (chebyshev_upper_explicit hc2).bound
  have hcutReal : Filter.Tendsto
      (fun y : ℕ ↦ (RoughCounts.naturalLogCutoff y : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      RoughCounts.naturalLogCutoff_tendsto_atTop
  have hpsi := hcutReal.eventually hpsiReal
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hpsi]
      with y hy hpsiY
  have hlognonneg : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy)
  have hcutle : (RoughCounts.naturalLogCutoff y : ℝ) ≤
      Real.log (y : ℝ) := Nat.floor_le hlognonneg
  apply initialLcm_le_sq_of_chebyshev hy hcutle
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (chebyshev_second_nonneg _)] using hpsiY

/-- Unconditional eventual form of Martin's Proposition 7.  All congruence,
descent, reciprocal-mass, and LCM estimates have been discharged; the only
remaining assumptions are the mathematical hypotheses on the input rational.
-/
theorem eventually_proposition7 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℕ in Filter.atTop, ∀ r : ℚ,
      largestPrimePowerPart r.den ≤ y →
      c / Real.log (y : ℝ) < (r : ℝ) →
      (r : ℝ) < 1 →
      ∃ E : Finset ℕ,
        E.card = 2 * piStar y ∧
        UnitFractions.rec_sum E = r ∧
        0 ∉ E ∧
        ∀ n ∈ E, n ≤ 2 * y ^ 4 := by
  have htail :=
    RoughCounts.eventually_sum_ten_div_primePower_sq_lt_div_log hc
  have hcut3 := RoughCounts.naturalLogCutoff_tendsto_atTop.eventually
    (Filter.eventually_ge_atTop (3 : ℕ))
  filter_upwards [Filter.eventually_ge_atTop (40 : ℕ), htail, hcut3,
    eventually_initialLcm_naturalLogCutoff_le_sq]
      with y hy htailY hcut3Y hLY
  intro r hry hrLower hrUpper
  apply proposition7_of_cutoff hc hy hcut3Y
  · exact (naturalLogCutoff_lt_half y hy).le.trans (Nat.div_le_self y 2)
  · exact naturalLogCutoff_lt_half y hy
  · exact hLY
  · exact hry
  · exact hrLower
  · exact hrUpper
  · simpa [largeSquareCost] using htailY

end

end Erdos285.Proposition7

/-! ### Upstream module `ErdosProblems/Erdos308/CrootAsymptotic.lean` -/

/-!
# Erdős 308: analytic bounds and exact correction

The estimates in this file turn the finite descent into a representation
theorem.  The intentionally generous logarithmic exponents are more than is
needed for the qualitative consequence of Croot's theorem used by Problem 308.
-/

namespace CrootAsymptotic

open _root_.Filter _root_.Finset _root_.Real
open scoped BigOperators _root_.Topology

noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos285 Erdos285.PrimePowers Erdos285.RoughCounts
open Erdos308.CrootRemoval

/-! ## The large-prime-power deletion budget -/

lemma sum_Icc_rpow_neg_two_thirds_le (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 Q, (q : ℝ) ^ (-(2 : ℝ) / 3)) ≤
      3 * (Q : ℝ) ^ ((1 : ℝ) / 3) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-(2 : ℝ) / 3)
  have hanti : AntitoneOn f (Set.Icc 1 (1 + ((Q - 1 : ℕ) : ℝ))) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos
      (by norm_num : (-(2 : ℝ) / 3) ≤ 0)).mono
    intro t ht
    exact ht.1.trans_lt' zero_lt_one
  have hsum := hanti.sum_le_integral
  have htop : (1 : ℝ) + (Q - 1 : ℕ) = Q := by
    exact_mod_cast (show 1 + (Q - 1) = Q by omega)
  have htail : (∑ q ∈ Icc 2 Q, f q) ≤ ∫ t in (1 : ℝ)..Q, f t := by
    rw [← htop]
    calc
      (∑ q ∈ Icc 2 Q, f q) =
          ∑ i ∈ Ico 0 (Q - 1), f (i + 2 : ℕ) := by
        symm
        rw [Finset.sum_Ico_add' (fun q : ℕ ↦ f q) 0 (Q - 1) 2]
        apply Finset.sum_congr
        · ext q
          simp
          omega
        · intro q hi
          rfl
      _ = ∑ i ∈ Ico 0 (Q - 1), f (1 + (i + 1 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        push_cast
        ring
      _ = ∑ i ∈ range (Q - 1), f (1 + (i + 1 : ℕ)) := by
        rw [Finset.range_eq_Ico]
      _ ≤ ∫ t in (1 : ℝ)..1 + (Q - 1 : ℕ), f t := hsum
  have hint : (∫ t in (1 : ℝ)..Q, f t) =
      3 * ((Q : ℝ) ^ ((1 : ℝ) / 3) - 1) := by
    dsimp [f]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3))]
    norm_num [Real.one_rpow]
    ring
  have hdecomp : Icc 1 Q = insert 1 (Icc 2 Q) := by
    ext q
    simp
    omega
  rw [hdecomp, Finset.sum_insert (by simp)]
  have honeRaw : ((1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by norm_num
  rw [honeRaw]
  calc
    1 + ∑ q ∈ Icc 2 Q, f q ≤ 1 + ∫ t in (1 : ℝ)..Q, f t := by
      simpa [add_comm] using add_le_add_left htail 1
    _ = 3 * (Q : ℝ) ^ ((1 : ℝ) / 3) - 2 := by rw [hint]; ring
    _ ≤ 3 * (Q : ℝ) ^ ((1 : ℝ) / 3) := by linarith

lemma div_rpow_two_thirds {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    (x / q) ^ ((2 : ℝ) / 3) =
      x ^ ((2 : ℝ) / 3) * q ^ (-(2 : ℝ) / 3) := by
  rw [Real.div_rpow hx hq.le]
  have he : (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) := by ring
  rw [he, Real.rpow_neg hq.le]
  ring

lemma deletion_rpow_identity {x L : ℝ} (hx : 0 < x) (hL : 0 < L) :
    x ^ ((2 : ℝ) / 3) * (x / L ^ 30) ^ ((1 : ℝ) / 3) * L ^ 3 =
      x / L ^ 7 := by
  rw [Real.div_rpow hx.le (pow_nonneg hL.le 30)]
  have hxpow : x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  have hLpow : (L ^ 30) ^ ((1 : ℝ) / 3) = L ^ 10 := by
    rw [← Real.rpow_natCast L 30, ← Real.rpow_mul hL.le]
    norm_num
  rw [hLpow]
  field_simp
  nlinarith

def deletionBudget (x : ℕ) : ℕ :=
  ⌈1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7⌉₊

theorem eventually_totalEliminationBudget_le :
    ∀ᶠ x : ℕ in atTop,
      totalEliminationBudget x (mainCutoffNat x) ≤ deletionBudget x := by
  have hQtop : Tendsto mainCutoffNat atTop atTop :=
    logPowerCutoff_tendsto_atTop 30
  have hlogtop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    tendsto_log_coe_at_top
  filter_upwards [eventually_ge_atTop 3,
    hQtop.eventually (eventually_ge_atTop 1),
    hlogtop.eventually (eventually_ge_atTop 1)] with x hx hQ hlog
  have hx1 : 1 ≤ x := by omega
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hlog0 : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hQcut : (mainCutoffNat x : ℝ) ≤
      (x : ℝ) / Real.log (x : ℝ) ^ 30 := by
    rw [← show proposition6MainCutoff x =
      (x : ℝ) / Real.log (x : ℝ) ^ 30 by rfl, mainCutoffNat_eq]
    exact Nat.floor_le (div_nonneg hx0 (pow_nonneg hlog0.le _))
  have hsum : (totalEliminationBudget x (mainCutoffNat x) : ℝ) ≤
      600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by
    rw [totalEliminationBudget, Nat.cast_sum]
    calc
      ∑ q ∈ range (mainCutoffNat x + 1),
          (Erdos308.LargePrime.martinBlockBound x q : ℝ) ≤
          ∑ q ∈ range (mainCutoffNat x + 1),
            200 * ((x : ℝ) / q) ^ ((2 : ℝ) / 3) *
              Real.log (x : ℝ) ^ 3 := by
        apply Finset.sum_le_sum
        intro q hq
        exact Erdos308.LargePrime.martinBlockBound_cast_le hx1
      _ = ∑ q ∈ Icc 1 (mainCutoffNat x),
            200 * ((x : ℝ) / q) ^ ((2 : ℝ) / 3) *
              Real.log (x : ℝ) ^ 3 := by
        rw [show range (mainCutoffNat x + 1) = insert 0 (Icc 1 (mainCutoffNat x)) by
          ext q
          simp
          omega]
        simp
      _ = 200 * (x : ℝ) ^ ((2 : ℝ) / 3) * Real.log (x : ℝ) ^ 3 *
            (∑ q ∈ Icc 1 (mainCutoffNat x),
              (q : ℝ) ^ (-(2 : ℝ) / 3)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        have hqpos : (0 : ℝ) < q := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1)
        rw [div_rpow_two_thirds hx0 hqpos]
        ring
      _ ≤ 200 * (x : ℝ) ^ ((2 : ℝ) / 3) * Real.log (x : ℝ) ^ 3 *
            (3 * (mainCutoffNat x : ℝ) ^ ((1 : ℝ) / 3)) := by
        gcongr
        exact sum_Icc_rpow_neg_two_thirds_le _ hQ
      _ ≤ 200 * (x : ℝ) ^ ((2 : ℝ) / 3) * Real.log (x : ℝ) ^ 3 *
            (3 * ((x : ℝ) / Real.log (x : ℝ) ^ 30) ^ ((1 : ℝ) / 3)) := by
        gcongr
      _ = 600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by
        calc
          200 * (x : ℝ) ^ ((2 : ℝ) / 3) * Real.log (x : ℝ) ^ 3 *
                (3 * ((x : ℝ) / Real.log (x : ℝ) ^ 30) ^ ((1 : ℝ) / 3)) =
              600 * ((x : ℝ) ^ ((2 : ℝ) / 3) *
                ((x : ℝ) / Real.log (x : ℝ) ^ 30) ^ ((1 : ℝ) / 3) *
                Real.log (x : ℝ) ^ 3) := by ring
          _ = 600 * ((x : ℝ) / Real.log (x : ℝ) ^ 7) := by
            rw [deletion_rpow_identity (by positivity) hlog0]
          _ = 600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by ring
  have htarget : (totalEliminationBudget x (mainCutoffNat x) : ℝ) ≤
      1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by
    calc
      _ ≤ 600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := hsum
      _ ≤ 1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by
        have hr : 0 ≤ (x : ℝ) / Real.log (x : ℝ) ^ 7 := by positivity
        calc
          600 * (x : ℝ) / Real.log (x : ℝ) ^ 7 =
              600 * ((x : ℝ) / Real.log (x : ℝ) ^ 7) := by ring
          _ ≤ 1000 * ((x : ℝ) / Real.log (x : ℝ) ^ 7) :=
            mul_le_mul_of_nonneg_right (by norm_num) hr
          _ = 1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 := by ring
  have hceil : 1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 ≤
      (deletionBudget x : ℝ) := Nat.le_ceil _
  exact_mod_cast htarget.trans hceil

/-- The deletion budget, normalized by the lower end of the interval from
which deletion terms are drawn. -/
def deletionBudgetRatio (alpha : ℝ) (x : ℕ) : ℝ :=
  (deletionBudget x : ℝ) / (alpha * (x : ℝ))

def removalRatio : ℝ :=
  (9 / 10 : ℝ) * Erdos308.Numerics.crootIntervalRatio

lemma removalRatio_pos : 0 < removalRatio := by
  norm_num [removalRatio, Erdos308.Numerics.crootIntervalRatio,
    Erdos308.Numerics.crootCandidateRatio]

lemma removalRatio_le_one : removalRatio ≤ 1 := by
  norm_num [removalRatio, Erdos308.Numerics.crootIntervalRatio,
    Erdos308.Numerics.crootCandidateRatio]

lemma deletionBudgetRatio_tendsto_zero (alpha : ℝ) (halpha : 0 < alpha) :
    Tendsto (deletionBudgetRatio alpha) atTop (𝓝 0) := by
  have hlogPowTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ) ^ 7) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (7 : ℕ) ≠ 0)).comp tendsto_log_coe_at_top
  have hlogInv : Tendsto (fun x : ℕ ↦ (Real.log (x : ℝ) ^ 7)⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlogPowTop
  have hxInv : Tendsto (fun x : ℕ ↦ ((x : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto
      (fun x : ℕ ↦ (1000 / alpha) * (Real.log (x : ℝ) ^ 7)⁻¹ +
        alpha⁻¹ * ((x : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (hlogInv.const_mul (1000 / alpha)).add (hxInv.const_mul alpha⁻¹)
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 1] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg halpha.le (Nat.cast_nonneg x))
  · filter_upwards [eventually_ge_atTop 3] with x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hlogpos : 0 < Real.log (x : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hceil : (deletionBudget x : ℝ) ≤
        1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    dsimp [deletionBudgetRatio]
    calc
      (deletionBudget x : ℝ) / (alpha * (x : ℝ)) ≤
          (1000 * (x : ℝ) / Real.log (x : ℝ) ^ 7 + 1) /
            (alpha * (x : ℝ)) := by
              exact div_le_div_of_nonneg_right hceil (mul_nonneg halpha.le hxpos.le)
      _ = (1000 / alpha) * (Real.log (x : ℝ) ^ 7)⁻¹ +
          alpha⁻¹ * ((x : ℝ))⁻¹ := by field_simp
  · exact hupper

lemma reciprocalMass_le_card_div {A : Finset ℕ} {alpha : ℝ} {x : ℕ}
    (halpha : 0 < alpha) (hx : 0 < x)
    (hA : ∀ n ∈ A, alpha * (x : ℝ) < n) :
    reciprocalMass A ≤ (A.card : ℝ) / (alpha * (x : ℝ)) := by
  have hden : 0 < alpha * (x : ℝ) := mul_pos halpha (by exact_mod_cast hx)
  rw [reciprocalMass]
  calc
    ∑ n ∈ A, (n : ℝ)⁻¹ ≤ ∑ _n ∈ A, (alpha * (x : ℝ))⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : (0 : ℝ) < n := hden.trans (hA n hn)
      exact (inv_le_inv₀ hnpos hden).2 (hA n hn).le
    _ = (A.card : ℝ) / (alpha * (x : ℝ)) := by
      simp [div_eq_mul_inv]

lemma correctionScale_tendsto_atTop :
    Tendsto Erdos285.approximationCorrectionScale atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  apply (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (5 : ℝ)⁻¹)).comp
  exact tendsto_natCast_atTop_atTop

lemma correctionScale_pow_five_le (x : ℕ) :
    Erdos285.approximationCorrectionScale x ^ 5 ≤ x := by
  have h := pow_le_pow_left₀
    (Nat.cast_nonneg (Erdos285.approximationCorrectionScale x))
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) _)) 5
  have hp : ((x : ℝ) ^ ((5 : ℝ)⁻¹) : ℝ) ^ 5 = x := by
    convert Real.rpow_inv_natCast_pow (Nat.cast_nonneg x)
      (by norm_num : (5 : ℕ) ≠ 0) using 1
    norm_num
  rw [hp] at h
  exact_mod_cast h

/-- The exact correction denominators lie below the interval used by the
large-prime-power deletion. -/
lemma eventually_correctionCutoff_le_removalFloor :
    ∀ᶠ x : ℕ in atTop,
      2 * Erdos285.approximationCorrectionScale x ^ 4 ≤
        ⌊removalRatio * (x : ℝ)⌋₊ := by
  have hyLarge := correctionScale_tendsto_atTop.eventually
    (eventually_ge_atTop ⌈3 / removalRatio⌉₊)
  filter_upwards [hyLarge, correctionScale_tendsto_atTop.eventually_ge_atTop 2]
      with x hyLarge hyTwo
  let y := Erdos285.approximationCorrectionScale x
  have hyRatio : (3 : ℝ) ≤ removalRatio * y := by
    have hceil : 3 / removalRatio ≤ (⌈3 / removalRatio⌉₊ : ℕ) :=
      Nat.le_ceil _
    have hcast : ((⌈3 / removalRatio⌉₊ : ℕ) : ℝ) ≤ y := by
      exact_mod_cast hyLarge
    have := hceil.trans hcast
    rw [div_le_iff₀ removalRatio_pos] at this
    simpa [mul_comm] using this
  have hy4one : (1 : ℝ) ≤ (y : ℝ) ^ 4 := by
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ y by omega))
  have hy5 : y ^ 5 ≤ x := correctionScale_pow_five_le x
  have hreal : ((2 * y ^ 4 : ℕ) : ℝ) ≤ removalRatio * (x : ℝ) := by
    push_cast
    calc
      2 * (y : ℝ) ^ 4 ≤ 3 * (y : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (removalRatio * y) * (y : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hyRatio (by positivity)
      _ = removalRatio * ((y : ℝ) ^ 5) := by ring
      _ ≤ removalRatio * (x : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ removalRatio_pos.le
        exact_mod_cast hy5
  exact Nat.le_floor hreal

lemma logPow30_div_fifthRoot_tendsto_zero :
    Tendsto
      (fun x : ℕ ↦ Real.log (x : ℝ) ^ 30 /
        (x : ℝ) ^ ((1 : ℝ) / 5)) atTop (𝓝 0) := by
  have hreal :=
    (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ) / 5) (30 : ℝ)
      (by norm_num)).tendsto_div_nhds_zero
  have hcomp := hreal.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, Real.rpow_natCast] using hcomp

/-- The exact-correction denominators are also smooth at the main cutoff. -/
lemma eventually_correctionCutoff_le_mainCutoff :
    ∀ᶠ x : ℕ in atTop,
      2 * Erdos285.approximationCorrectionScale x ^ 4 ≤ mainCutoffNat x := by
  have hratio : Tendsto
      (fun x : ℕ ↦
        2 * (Real.log (x : ℝ) ^ 30 /
          (x : ℝ) ^ ((1 : ℝ) / 5)) +
        ((x : ℝ) ^ ((1 : ℝ) / 5))⁻¹) atTop (𝓝 0) := by
    have hrootTop : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ ((1 : ℝ) / 5))
        atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 5)).comp
        tendsto_natCast_atTop_atTop
    simpa using (logPow30_div_fifthRoot_tendsto_zero.const_mul 2).add
      (tendsto_inv_atTop_zero.comp hrootTop)
  have hsmall := hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall, eventually_ge_atTop 3] with x hsmall hx
  let y := Erdos285.approximationCorrectionScale x
  let root := (x : ℝ) ^ ((5 : ℝ)⁻¹)
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hroot : 0 < root := Real.rpow_pos_of_pos hxR _
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hsum : (2 * Real.log (x : ℝ) ^ 30 + 1) / root < 1 := by
    rw [add_div, one_div]
    simpa [root, show (1 : ℝ) / 5 = (5 : ℝ)⁻¹ by norm_num,
      mul_div_assoc] using hsmall
  have hrootLower : 2 * Real.log (x : ℝ) ^ 30 + 1 < root := by
    rwa [div_lt_one hroot] at hsum
  have hrootFloor : root < (y + 1 : ℕ) := by
    dsimp [root, y, Erdos285.approximationCorrectionScale]
    simpa [Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one ((x : ℝ) ^ ((5 : ℝ)⁻¹))
  have hlogY : 2 * Real.log (x : ℝ) ^ 30 < (y : ℝ) := by
    push_cast at hrootFloor
    dsimp [root] at hrootLower hrootFloor
    linarith
  have hy5 : y ^ 5 ≤ x := correctionScale_pow_five_le x
  have hprod : 2 * (y : ℝ) ^ 4 * Real.log (x : ℝ) ^ 30 < (x : ℝ) := by
    have hypos : (0 : ℝ) < y := by
      have : 0 < 2 * Real.log (x : ℝ) ^ 30 := by positivity
      linarith [hlogY]
    calc
      2 * (y : ℝ) ^ 4 * Real.log (x : ℝ) ^ 30 =
          (y : ℝ) ^ 4 * (2 * Real.log (x : ℝ) ^ 30) := by ring
      _ < (y : ℝ) ^ 4 * y := by
        exact mul_lt_mul_of_pos_left hlogY (pow_pos hypos 4)
      _ = ((y : ℝ) ^ 5) := by ring
      _ ≤ (x : ℝ) := by exact_mod_cast hy5
  have hcut : ((2 * y ^ 4 : ℕ) : ℝ) ≤ proposition6MainCutoff x := by
    rw [proposition6MainCutoff]
    push_cast
    apply (le_div_iff₀ (pow_pos hlog 30)).2
    nlinarith
  rw [mainCutoffNat_eq]
  exact Nat.le_floor hcut

/-! ## Reciprocal mass of the nonsmooth denominators -/

def cofactorBound (x : ℕ) : ℕ :=
  x / (mainCutoffNat x + 1)

lemma reciprocalMass_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    reciprocalMass A ≤ reciprocalMass B := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun n _ _ ↦
    inv_nonneg.mpr (Nat.cast_nonneg n)

lemma multiplesUpTo_eq_image (x q : ℕ) (hq : 1 ≤ q) :
    multiplesUpTo x q =
      (Finset.Icc 1 (x / q)).image (fun m : ℕ ↦ q * m) := by
  ext n
  simp only [mem_multiplesUpTo, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hn1, hnN, ⟨m, rfl⟩⟩
    refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le hq).2 ?_⟩, rfl⟩
    · by_contra hm
      have : m = 0 := Nat.eq_zero_of_not_pos hm
      simp [this] at hn1
    · simpa [Nat.mul_comm] using hnN
  · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
    refine ⟨Nat.mul_pos (Nat.zero_lt_of_lt hq) hm1, ?_, dvd_mul_right q m⟩
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).mp hmN

lemma reciprocalMass_multiplesUpTo (x q : ℕ) (hq : 1 ≤ q) :
    reciprocalMass (multiplesUpTo x q) =
      (q : ℝ)⁻¹ * (((harmonic (x / q) : ℚ) : ℝ)) := by
  rw [multiplesUpTo_eq_image x q hq]
  unfold reciprocalMass
  rw [Finset.sum_image]
  · rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp_rw [Rat.cast_inv, Rat.cast_natCast]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hm0 : (m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)
    rw [Nat.cast_mul]
    field_simp [hq0, hm0]
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hq) hab

lemma cofactor_le (x q : ℕ)
    (hq : q ∈ largePrimePowers x (mainCutoffNat x)) :
    x / q ≤ cofactorBound x := by
  rw [cofactorBound]
  have hq' : mainCutoffNat x + 1 ≤ q := by
    simpa using (mem_largePrimePowers.mp hq).1
  exact Nat.div_le_div_left hq' (by omega)

lemma harmonic_mono_local {a b : ℕ} (hab : a ≤ b) : harmonic a ≤ harmonic b := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right hab) fun n _ _ ↦ by positivity

lemma harmonic_nonneg_local (n : ℕ) : 0 ≤ harmonic n := by
  rw [harmonic_eq_sum_Icc]
  positivity

lemma roughMass_le_harmonic_mul_tail (x : ℕ) :
    reciprocalMass (roughNumbersIn 1 x (mainCutoffNat x)) ≤
      (((harmonic (cofactorBound x) : ℚ) : ℝ)) *
        primePowerReciprocalTail x (mainCutoffNat x) := by
  calc
    reciprocalMass (roughNumbersIn 1 x (mainCutoffNat x)) ≤
        reciprocalMass ((largePrimePowers x (mainCutoffNat x)).biUnion
          (multiplesUpTo x)) :=
      reciprocalMass_mono (roughNumbersIn_subset_biUnion 1 x (mainCutoffNat x))
    _ ≤ ∑ q ∈ largePrimePowers x (mainCutoffNat x),
          reciprocalMass (multiplesUpTo x q) := by
      exact UnitFractions.sum_bUnion_le_sum_of_nonneg fun n hn ↦
        inv_nonneg.mpr (Nat.cast_nonneg n)
    _ ≤ ∑ q ∈ largePrimePowers x (mainCutoffNat x),
          (q : ℝ)⁻¹ * (((harmonic (cofactorBound x) : ℚ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq1 : 1 ≤ q := (mem_largePrimePowers.mp hq).2.2.one_lt.le
      rw [reciprocalMass_multiplesUpTo x q hq1]
      gcongr
      exact_mod_cast harmonic_mono_local (cofactor_le x q hq)
    _ = (((harmonic (cofactorBound x) : ℚ) : ℝ)) *
        primePowerReciprocalTail x (mainCutoffNat x) := by
      simp only [primePowerReciprocalTail]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring

lemma eventually_cofactorBound_le_ceil_log_pow :
    ∀ᶠ x : ℕ in atTop,
      cofactorBound x ≤ ⌈Real.log (x : ℝ) ^ (30 : ℕ)⌉₊ := by
  filter_upwards [tendsto_log_coe_at_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with x hlog hx
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hfloor : (x : ℝ) / Real.log (x : ℝ) ^ 30 <
      (mainCutoffNat x + 1 : ℕ) := by
    simpa [mainCutoffNat_eq, proposition6MainCutoff] using
      Nat.lt_floor_add_one ((x : ℝ) / Real.log (x : ℝ) ^ 30)
  have hden : (0 : ℝ) < (mainCutoffNat x + 1 : ℕ) := by positivity
  have hreal : (x : ℝ) / (mainCutoffNat x + 1 : ℕ) <
      Real.log (x : ℝ) ^ 30 := by
    rw [div_lt_iff₀ hden]
    have hpow : 0 < Real.log (x : ℝ) ^ (30 : ℕ) := pow_pos hL _
    have := mul_lt_mul_of_pos_right hfloor hpow
    field_simp [hpow.ne'] at this
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hcast : ((cofactorBound x : ℕ) : ℝ) ≤
      (x : ℝ) / (mainCutoffNat x + 1 : ℕ) := by
    exact Nat.cast_div_le
  have hceil : Real.log (x : ℝ) ^ (30 : ℕ) ≤
      ((⌈Real.log (x : ℝ) ^ (30 : ℕ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  exact_mod_cast (hcast.trans hreal.le).trans hceil

lemma cofactorHarmonic_div_sqrt_tendsto_zero :
    Tendsto
      (fun x : ℕ ↦ (((harmonic (cofactorBound x) : ℚ) : ℝ)) /
        Real.sqrt (Real.log (x : ℝ))) atTop (𝓝 0) := by
  let G : ℕ → ℝ := fun x ↦
    (1 + Real.log 2) * (Real.sqrt (Real.log (x : ℝ)))⁻¹ +
      30 * (Real.log (Real.log (x : ℝ)) /
        Real.sqrt (Real.log (x : ℝ)))
  have hG : Tendsto G atTop (𝓝 0) := by
    dsimp [G]
    simpa using
      (inv_sqrt_log_tendsto_zero.const_mul (1 + Real.log 2)).add
        (loglog_div_sqrt_log_tendsto_zero.const_mul 30)
  apply squeeze_zero' (g := G)
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hsqrt : 0 < Real.sqrt (Real.log (x : ℝ)) :=
      Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast (show 1 < x by omega)))
    exact div_nonneg (by exact_mod_cast harmonic_nonneg_local (cofactorBound x)) hsqrt.le
  · filter_upwards [eventually_cofactorBound_le_ceil_log_pow,
      tendsto_log_coe_at_top.eventually (eventually_ge_atTop 1),
      eventually_ge_atTop 2] with x hcof hlog hx
    have hL : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
    have hsqrt : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.2 hL
    have hpow : 1 ≤ Real.log (x : ℝ) ^ (30 : ℕ) := one_le_pow₀ hlog
    have hceilCast :
        ((⌈Real.log (x : ℝ) ^ (30 : ℕ)⌉₊ : ℕ) : ℝ) <
          Real.log (x : ℝ) ^ 30 + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg hL.le _)
    have hceilTwo :
        ((⌈Real.log (x : ℝ) ^ (30 : ℕ)⌉₊ : ℕ) : ℝ) ≤
          2 * Real.log (x : ℝ) ^ 30 := by linarith
    have hharm : (((harmonic (cofactorBound x) : ℚ) : ℝ)) ≤
        1 + Real.log (cofactorBound x : ℝ) := harmonic_le_one_add_log _
    have hlogC : Real.log (cofactorBound x : ℝ) ≤
        Real.log (2 * Real.log (x : ℝ) ^ 30) := by
      by_cases hzero : cofactorBound x = 0
      · rw [hzero]
        norm_num only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by
          have : (1 : ℝ) ≤ 2 * Real.log (x : ℝ) ^ 30 := by nlinarith
          exact this)
      · apply Real.strictMonoOn_log.monotoneOn
        · exact Set.mem_Ioi.mpr (by exact_mod_cast Nat.pos_of_ne_zero hzero)
        · exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (pow_pos hL _))
        · have hcofR : (cofactorBound x : ℝ) ≤
              (⌈Real.log (x : ℝ) ^ (30 : ℕ)⌉₊ : ℕ) := by exact_mod_cast hcof
          exact hcofR.trans hceilTwo
    have hlogExpand : Real.log (2 * Real.log (x : ℝ) ^ 30) =
        Real.log 2 + 30 * Real.log (Real.log (x : ℝ)) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hL.ne'),
        Real.log_pow]
      norm_num
    dsimp [G]
    rw [div_eq_mul_inv]
    have hmain : (((harmonic (cofactorBound x) : ℚ) : ℝ)) ≤
        1 + Real.log 2 + 30 * Real.log (Real.log (x : ℝ)) := by
      rw [hlogExpand] at hlogC
      linarith
    have hinv : 0 ≤ (Real.sqrt (Real.log (x : ℝ)))⁻¹ := inv_nonneg.mpr hsqrt.le
    calc
      (((harmonic (cofactorBound x) : ℚ) : ℝ)) *
          (Real.sqrt (Real.log (x : ℝ)))⁻¹ ≤
          (1 + Real.log 2 + 30 * Real.log (Real.log (x : ℝ))) *
            (Real.sqrt (Real.log (x : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_right hmain hinv
      _ = (1 + Real.log 2) * (Real.sqrt (Real.log (x : ℝ)))⁻¹ +
          30 * (Real.log (Real.log (x : ℝ)) /
            Real.sqrt (Real.log (x : ℝ))) := by
        rw [div_eq_mul_inv]
        ring
  · exact hG

theorem globalRoughMass_tendsto_zero :
    Tendsto
      (fun x : ℕ ↦ reciprocalMass
        (roughNumbersIn 1 x (mainCutoffNat x))) atTop (𝓝 0) := by
  have htail := primePowerReciprocalTail_logPowerCutoff_mul_sqrt_tendsto_zero 30
  have hprod := cofactorHarmonic_div_sqrt_tendsto_zero.mul htail
  apply squeeze_zero' (g := fun x : ℕ ↦
    ((((harmonic (cofactorBound x) : ℚ) : ℝ)) /
      Real.sqrt (Real.log (x : ℝ))) *
      (primePowerReciprocalTail x (mainCutoffNat x) *
        Real.sqrt (Real.log (x : ℝ))))
  · exact Filter.Eventually.of_forall fun x ↦ reciprocalMass_nonneg _
  · filter_upwards [eventually_ge_atTop 2] with x hx
    refine (roughMass_le_harmonic_mul_tail x).trans ?_
    have hsqrt : 0 < Real.sqrt (Real.log (x : ℝ)) :=
      Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast (show 1 < x by omega)))
    have heq :
        (((harmonic (cofactorBound x) : ℚ) : ℝ)) *
            primePowerReciprocalTail x (mainCutoffNat x) =
          ((((harmonic (cofactorBound x) : ℚ) : ℝ)) /
              Real.sqrt (Real.log (x : ℝ))) *
            (primePowerReciprocalTail x (mainCutoffNat x) *
              Real.sqrt (Real.log (x : ℝ))) := by
      field_simp [hsqrt.ne']
    exact heq.le
  · simpa [mainCutoffNat] using hprod

/-! ## Smooth-set identities and a finite crossing lemma -/

lemma ratCast_recSum_eq_reciprocalMass (A : Finset ℕ) :
    ((UnitFractions.rec_sum A : ℚ) : ℝ) = reciprocalMass A := by
  simp [UnitFractions.rec_sum, reciprocalMass]

lemma reciprocalMass_Icc_eq_harmonic (x : ℕ) :
    reciprocalMass (Icc 1 x) = ((harmonic x : ℚ) : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp [reciprocalMass]

lemma reciprocalMass_sdiff {A B : Finset ℕ} (hBA : B ⊆ A) :
    reciprocalMass (A \ B) = reciprocalMass A - reciprocalMass B := by
  unfold reciprocalMass
  have h := Finset.sum_sdiff hBA (f := fun n : ℕ ↦ (n : ℝ)⁻¹)
  linarith

lemma isSmooth_iff_largestPrimePowerPart_le_floor {z : ℝ} {n : ℕ}
    (hz : 0 ≤ z) (hn : n ≠ 0) :
    UnitFractions.is_smooth z n ↔ largestPrimePowerPart n ≤ ⌊z⌋₊ := by
  constructor
  · exact fun h ↦ largestPrimePowerPart_le_floor_of_isSmooth h
  · intro h
    apply isSmooth_of_largestPrimePowerPart_le hn
    exact (by exact_mod_cast h : (largestPrimePowerPart n : ℝ) ≤ (⌊z⌋₊ : ℕ)).trans
      (Nat.floor_le hz)

lemma fullSmoothBlock_eq_sdiff (x : ℕ) :
    fullSmoothBlock x (proposition6MainCutoff x) =
      Icc 1 x \ roughNumbersIn 1 x (mainCutoffNat x) := by
  have hz : 0 ≤ proposition6MainCutoff x := by
    unfold proposition6MainCutoff
    positivity
  ext n
  simp only [fullSmoothBlock, initialSmoothBlock, Finset.mem_filter,
    Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc, mem_roughNumbersIn]
  have hnzero_of_bounds : 0 < n → n ≠ 0 := Nat.ne_of_gt
  constructor
  · rintro ⟨⟨hn0, hnx⟩, hs⟩
    have hmax := (isSmooth_iff_largestPrimePowerPart_le_floor hz
      (hnzero_of_bounds (by simpa using hn0))).1 hs
    exact ⟨⟨by omega, hnx⟩, by
      rw [mainCutoffNat_eq]
      omega⟩
  · rintro ⟨⟨hn1, hnx⟩, hnrough⟩
    have hmax : largestPrimePowerPart n ≤
        ⌊proposition6MainCutoff x⌋₊ := by
      rw [← mainCutoffNat_eq]
      apply Nat.le_of_not_gt
      intro hgt
      exact hnrough ⟨hn1, hnx, hgt⟩
    have hn0 : ⌊(0 : ℝ) * (x : ℝ)⌋₊ < n := by
      simpa using (show 0 < n by omega)
    exact ⟨⟨hn0, hnx⟩,
      (isSmooth_iff_largestPrimePowerPart_le_floor hz
        (by omega : n ≠ 0)).2 hmax⟩

lemma fullSmoothBlock_mass (x : ℕ) :
    reciprocalMass (fullSmoothBlock x (proposition6MainCutoff x)) =
      ((harmonic x : ℚ) : ℝ) -
        reciprocalMass (roughNumbersIn 1 x (mainCutoffNat x)) := by
  have hsub : roughNumbersIn 1 x (mainCutoffNat x) ⊆ Icc 1 x := by
    intro n hn
    have hn' := mem_roughNumbersIn.mp hn
    exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.1⟩
  rw [fullSmoothBlock_eq_sdiff, reciprocalMass_sdiff hsub,
    reciprocalMass_Icc_eq_harmonic]

/-! ## The protected terminal block has mass below five -/

end

end CrootAsymptotic

/-! ### Upstream module `ErdosProblems/Erdos308/CrootInterval.lean` -/

/-!
# Erdős 308: Croot's eventual interval theorem

This file assembles the large-prime-power descent and the exact small-prime-
power correction.  The cutoff is the first harmonic partial sum exceeding
`k + 3/4`; this gives the slack needed for both correction stages while
keeping the final residual strictly below one.
-/

namespace CrootInterval

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos285 Erdos285.PrimePowers Erdos285.RoughCounts
open Erdos285.Proposition7
open Erdos308.CrootRemoval Erdos308.CrootAsymptotic

def harmonicMass (n : ℕ) : ℝ := ((harmonic n : ℚ) : ℝ)

lemma harmonicMass_tendsto_atTop : Tendsto harmonicMass atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    tendsto_log_coe_at_top
  have hsum := hlog.atTop_add Real.tendsto_harmonic_sub_log
  apply hsum.congr'
  filter_upwards with n
  dsimp [harmonicMass]
  ring

lemma exists_harmonicMass_gt (t : ℝ) : ∃ n : ℕ, t < harmonicMass n := by
  exact (harmonicMass_tendsto_atTop.eventually (eventually_gt_atTop t)).exists

noncomputable def crossingIndex (k : ℕ) : ℕ :=
  Nat.find (exists_harmonicMass_gt ((k : ℝ) + 3 / 4))

lemma crossingIndex_spec (k : ℕ) :
    (k : ℝ) + 3 / 4 < harmonicMass (crossingIndex k) :=
  Nat.find_spec (exists_harmonicMass_gt ((k : ℝ) + 3 / 4))

lemma crossingIndex_min {k n : ℕ}
    (hn : (k : ℝ) + 3 / 4 < harmonicMass n) :
    crossingIndex k ≤ n :=
  Nat.find_min' (exists_harmonicMass_gt ((k : ℝ) + 3 / 4)) hn

lemma crossingIndex_pos (k : ℕ) : 0 < crossingIndex k := by
  by_contra h
  have hx : crossingIndex k = 0 := Nat.eq_zero_of_not_pos h
  have hs := crossingIndex_spec k
  rw [hx] at hs
  simp [harmonicMass] at hs
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

lemma crossingIndex_pred_mass_le (k : ℕ) :
    harmonicMass (crossingIndex k - 1) ≤ (k : ℝ) + 3 / 4 := by
  apply le_of_not_gt
  intro h
  have hmin := Nat.find_min
    (exists_harmonicMass_gt ((k : ℝ) + 3 / 4))
    (show crossingIndex k - 1 < crossingIndex k by
      exact Nat.sub_one_lt (crossingIndex_pos k).ne')
  exact hmin h

lemma crossingIndex_mass_lt_add_one {k : ℕ} (hx : 4 < crossingIndex k) :
    harmonicMass (crossingIndex k) < (k : ℝ) + 1 := by
  let x := crossingIndex k
  have hxpos : 0 < x := crossingIndex_pos k
  have hxEq : x - 1 + 1 = x := Nat.sub_add_cancel (by omega : 1 ≤ x)
  have hrec : harmonicMass x =
      harmonicMass (x - 1) + ((x : ℝ))⁻¹ := by
    dsimp [harmonicMass]
    conv_lhs => rw [← hxEq]
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, hxEq]
  have hinv : ((x : ℝ))⁻¹ < 1 / 4 := by
    simpa [one_div] using
      one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4)
        (by exact_mod_cast hx : (4 : ℝ) < x)
  rw [hrec]
  linarith [crossingIndex_pred_mass_le k]

lemma crossingIndex_tendsto_atTop : Tendsto crossingIndex atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨⌈harmonicMass b⌉₊, ?_⟩
  intro k hk
  by_contra hnot
  have hxb : crossingIndex k < b := Nat.lt_of_not_ge hnot
  have hmono : harmonic (crossingIndex k) ≤ harmonic b :=
    harmonic_mono_local hxb.le
  have hmonoR : harmonicMass (crossingIndex k) ≤ harmonicMass b := by
    dsimp [harmonicMass]
    exact_mod_cast hmono
  have hceil : harmonicMass b ≤ (⌈harmonicMass b⌉₊ : ℕ) := Nat.le_ceil _
  have hkR : ((⌈harmonicMass b⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  linarith [crossingIndex_spec k, hmonoR, hceil, hkR]

lemma crossingIndex_le_of_harmonicFloor {N k : ℕ}
    (hk : k + 1 ≤ ⌊harmonicMass N⌋₊) : crossingIndex k ≤ N := by
  apply crossingIndex_min
  have hfloor : ((⌊harmonicMass N⌋₊ : ℕ) : ℝ) ≤ harmonicMass N :=
    Nat.floor_le (by
      dsimp [harmonicMass]
      exact_mod_cast harmonic_nonneg_local N)
  have hkR : ((k + 1 : ℕ) : ℝ) ≤ (⌊harmonicMass N⌋₊ : ℕ) := by
    exact_mod_cast hk
  norm_num at hkR
  linarith

lemma rec_sum_sdiff_eq {A B : Finset ℕ} (hBA : B ⊆ A) :
    UnitFractions.rec_sum (A \ B) =
      UnitFractions.rec_sum A - UnitFractions.rec_sum B := by
  unfold UnitFractions.rec_sum
  have h := Finset.sum_sdiff hBA (f := fun n : ℕ ↦ (1 : ℚ) / n)
  linarith

lemma fullSmoothBlock_subset_Icc (x : ℕ) :
    fullSmoothBlock x (proposition6MainCutoff x) ⊆ Icc 1 x := by
  intro n hn
  have hn' := mem_initialSmoothBlock.mp hn
  exact Finset.mem_Icc.mpr ⟨by omega, hn'.2.1⟩

lemma totalEliminationBudget_mono_local (x : ℕ) :
    Monotone (totalEliminationBudget x) := by
  intro a b hab
  unfold totalEliminationBudget
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hab)) (fun _ _ _ ↦ Nat.zero_le _)

/-! ## Eventual arithmetic data at a fixed cutoff -/

theorem eventually_croot_assembly_data :
    ∀ᶠ x : ℕ in atTop,
      reciprocalMass (roughNumbersIn 1 x (mainCutoffNat x)) < 1 / 16 ∧
      deletionBudgetRatio removalRatio x < 1 / 16 ∧
      totalEliminationBudget x (mainCutoffNat x) ≤ deletionBudget x ∧
      2 * Erdos285.approximationCorrectionScale x ^ 4 ≤
        ⌊removalRatio * (x : ℝ)⌋₊ ∧
      2 * Erdos285.approximationCorrectionScale x ^ 4 ≤ mainCutoffNat x ∧
      (∀ k : ℕ, Nonempty (RemovalDescentOutcome
        (removalBase x (proposition6MainCutoff x)) x
        (Erdos285.approximationCorrectionScale x)
        (initialState k x (proposition6MainCutoff x)))) ∧
      (∀ r : ℚ,
        largestPrimePowerPart r.den ≤ Erdos285.approximationCorrectionScale x →
        1 / Real.log (Erdos285.approximationCorrectionScale x : ℝ) < (r : ℝ) →
        (r : ℝ) < 1 →
        ∃ E : Finset ℕ,
          E.card = 2 * piStar (Erdos285.approximationCorrectionScale x) ∧
          UnitFractions.rec_sum E = r ∧
          0 ∉ E ∧
          ∀ n ∈ E,
            n ≤ 2 * Erdos285.approximationCorrectionScale x ^ 4) ∧
      1 / Real.log (Erdos285.approximationCorrectionScale x : ℝ) < 1 / 2 ∧
      4 < x := by
  have hrough := globalRoughMass_tendsto_zero.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hbudget := (deletionBudgetRatio_tendsto_zero removalRatio removalRatio_pos).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hprop7 := correctionScale_tendsto_atTop.eventually
    (eventually_proposition7 (by norm_num : (0 : ℝ) < 1))
  have hylog := correctionScale_tendsto_atTop.eventually
    (eventually_ge_atTop ⌈Real.exp 3⌉₊)
  filter_upwards [hrough, hbudget, eventually_totalEliminationBudget_le,
    eventually_correctionCutoff_le_removalFloor,
    eventually_correctionCutoff_le_mainCutoff,
    eventually_crootRemovalDescent, hprop7, hylog, eventually_ge_atTop 5]
      with x hrough hbudget htotal hremove hsmooth hdescent hprop7 hylog hx
  refine ⟨hrough, hbudget, htotal, hremove, hsmooth, hdescent, hprop7, ?_, by omega⟩
  have hceil : Real.exp 3 ≤ (⌈Real.exp 3⌉₊ : ℕ) := Nat.le_ceil _
  have hyR : ((⌈Real.exp 3⌉₊ : ℕ) : ℝ) ≤
      Erdos285.approximationCorrectionScale x := by exact_mod_cast hylog
  have hlog : (3 : ℝ) ≤
      Real.log (Erdos285.approximationCorrectionScale x : ℝ) := by
    have hpos : 0 < (Erdos285.approximationCorrectionScale x : ℝ) := by
      exact (Real.exp_pos 3).trans_le (hceil.trans hyR)
    have := Real.strictMonoOn_log.monotoneOn
      (Set.mem_Ioi.mpr (Real.exp_pos 3)) (Set.mem_Ioi.mpr hpos) (hceil.trans hyR)
    simpa using this
  have hlogpos : 0 < Real.log (Erdos285.approximationCorrectionScale x : ℝ) :=
    (by norm_num : (0 : ℝ) < 3).trans_le hlog
  exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hlog).trans_lt
    (by norm_num : (1 / 3 : ℝ) < 1 / 2)

/-! ## Assembly of the exact representation -/

theorem eventually_large_target_representable :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      k + 1 ≤ ⌊harmonicMass N⌋₊ →
      ∃ A : Finset ℕ,
        A ⊆ Icc 1 N ∧ UnitFractions.rec_sum A = (k : ℚ) := by
  have hdata := crossingIndex_tendsto_atTop.eventually eventually_croot_assembly_data
  have hcrossLarge := crossingIndex_tendsto_atTop.eventually (eventually_ge_atTop 5)
  filter_upwards [hdata, hcrossLarge] with k hdata hxlarge
  intro N hkN
  let x := crossingIndex k
  let z := proposition6MainCutoff x
  let y := Erdos285.approximationCorrectionScale x
  have hxN : x ≤ N := crossingIndex_le_of_harmonicFloor hkN
  obtain ⟨out⟩ := hdata.2.2.2.2.2.1 k
  have hstartMeasure : (initialState k x z).primePowerMeasure ≤ mainCutoffNat x := by
    have hz : 0 ≤ z := by dsimp [z, proposition6MainCutoff]; positivity
    simpa [z, mainCutoffNat_eq] using initialState_measure_le_floor (k := k) (x := x)
  have hcard : out.removed.card ≤ deletionBudget x :=
    out.card_le.trans ((totalEliminationBudget_mono_local x hstartMeasure).trans hdata.2.2.1)
  have hremovedMass : reciprocalMass out.removed < 1 / 16 := by
    calc
      reciprocalMass out.removed ≤
          (out.removed.card : ℝ) / (removalRatio * (x : ℝ)) := by
        apply reciprocalMass_le_card_div removalRatio_pos (by simpa [x] using crossingIndex_pos k)
        intro n hn
        exact initialSmoothBlock_lower removalRatio_pos.le
          (out.removed_subset_base hn)
      _ ≤ deletionBudgetRatio removalRatio x := by
        dsimp [deletionBudgetRatio]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg removalRatio_pos.le (Nat.cast_nonneg x))
      _ < 1 / 16 := hdata.2.1
  have hstartMass :
      reciprocalMass (fullSmoothBlock x z) = harmonicMass x -
        reciprocalMass (roughNumbersIn 1 x (mainCutoffNat x)) := by
    simpa [x, z, harmonicMass] using fullSmoothBlock_mass x
  have hselectedMass : reciprocalMass out.final.terms.selected =
      reciprocalMass (fullSmoothBlock x z) - reciprocalMass out.removed := by
    change reciprocalMass out.final.terms.selected =
      reciprocalMass (initialSmoothBlock 0 x z) - reciprocalMass out.removed
    rw [out.selected_eq]
    simpa [initialState, initialApproximationState, x, z] using
      reciprocalMass_sdiff out.removed_subset_selected
  have hresLower : (1 / 2 : ℝ) <
      reciprocalMass out.final.terms.selected - (k : ℝ) := by
    rw [hselectedMass, hstartMass]
    linarith [crossingIndex_spec k, hdata.1, hremovedMass]
  have hresUpper : reciprocalMass out.final.terms.selected - (k : ℝ) < 1 := by
    have hsubset : out.final.terms.selected ⊆ fullSmoothBlock x z := by
      rw [out.selected_eq]
      exact Finset.sdiff_subset
    have hmassLe := reciprocalMass_mono hsubset
    have hharm : reciprocalMass (fullSmoothBlock x z) ≤ harmonicMass x := by
      rw [hstartMass]
      linarith [reciprocalMass_nonneg (roughNumbersIn 1 x (mainCutoffNat x))]
    have hcross : harmonicMass x < (k : ℝ) + 1 := by
      simpa [x] using crossingIndex_mass_lt_add_one (k := k) (by omega)
    linarith
  let r : ℚ := -out.final.residual
  have hrCast : (r : ℝ) = reciprocalMass out.final.terms.selected - (k : ℝ) := by
    dsimp [r]
    have hbal := out.final.balance
    have hcast : ((UnitFractions.rec_sum out.final.terms.selected : ℚ) : ℝ) =
        reciprocalMass out.final.terms.selected :=
      ratCast_recSum_eq_reciprocalMass _
    have hbalR : reciprocalMass out.final.terms.selected +
        (out.final.residual : ℝ) = (k : ℝ) := by
      rw [← hcast, ← Rat.cast_add, hbal]
      simp
    rw [Rat.cast_neg]
    linarith
  have hrLower : 1 / Real.log (y : ℝ) < (r : ℝ) := by
    rw [hrCast]
    exact hdata.2.2.2.2.2.2.2.1.trans hresLower
  have hrUpper : (r : ℝ) < 1 := hrCast ▸ hresUpper
  have hrSmooth : largestPrimePowerPart r.den ≤ y := by
    change largestPrimePowerPart (-out.final.residual).den ≤
      Erdos285.approximationCorrectionScale x
    simpa [ResidualApproximationState.primePowerMeasure] using out.measure_le
  obtain ⟨E, hEcard, hEsum, hEzero, hEbound⟩ :=
    hdata.2.2.2.2.2.2.1 r hrSmooth hrLower hrUpper
  have hEremove : ∀ n ∈ E, n ≤ ⌊removalRatio * (x : ℝ)⌋₊ := by
    intro n hn
    exact (hEbound n hn).trans hdata.2.2.2.1
  have hEfull : E ⊆ fullSmoothBlock x z := by
    intro n hn
    rw [fullSmoothBlock, mem_initialSmoothBlock]
    have hnpos : 0 < n := by
      exact Nat.pos_of_ne_zero (fun hn0 ↦ hEzero (hn0 ▸ hn))
    have hncut : n ≤ mainCutoffNat x :=
      (hEbound n hn).trans hdata.2.2.2.2.1
    have hnx : n ≤ x := by
      have hfloor : ((⌊removalRatio * (x : ℝ)⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) :=
        (Nat.floor_le (mul_nonneg removalRatio_pos.le (Nat.cast_nonneg x))).trans
          (mul_le_of_le_one_left (Nat.cast_nonneg x) removalRatio_le_one)
      exact (hEremove n hn).trans (by exact_mod_cast hfloor)
    have hz0 : 0 ≤ z := by dsimp [z, proposition6MainCutoff]; positivity
    have hsmooth : UnitFractions.is_smooth z n :=
      (isSmooth_iff_largestPrimePowerPart_le_floor hz0 hnpos.ne').2 (by
        simpa [z, mainCutoffNat_eq] using
          (largestPrimePowerPart_le.trans hncut))
    exact ⟨by simpa using hnpos, hnx, hsmooth⟩
  have hdisj : Disjoint E out.removed := by
    rw [Finset.disjoint_left]
    intro n hnE hnR
    have hnlow := (mem_initialSmoothBlock.mp (out.removed_subset_base hnR)).1
    exact (Nat.not_lt_of_ge (hEremove n hnE)) hnlow
  have hEfinal : E ⊆ out.final.terms.selected := by
    rw [out.selected_eq]
    intro n hn
    exact Finset.mem_sdiff.mpr
      ⟨hEfull hn, fun hnR ↦ Finset.disjoint_left.mp hdisj hn hnR⟩
  refine ⟨out.final.terms.selected \ E, ?_, ?_⟩
  · exact (Finset.sdiff_subset.trans (by
      rw [out.selected_eq]
      exact Finset.sdiff_subset.trans
        ((fullSmoothBlock_subset_Icc x).trans
          (Finset.Icc_subset_Icc_right hxN))))
  · rw [rec_sum_sdiff_eq hEfinal, hEsum]
    have hbal := out.final.balance
    dsimp [r]
    linarith

end

end CrootInterval

/-! ### Upstream module `ErdosProblems/Erdos308/GreedyEgyptian.lean` -/

/-!
# Greedy Egyptian expansions for Erdős 308

This is the self-contained greedy existence argument used only to dispose of
the finitely many target integers preceding the uniform Croot construction.
It is isolated here so Problem 308 does not import unrelated developments or
their local resource settings.
-/

namespace GreedyEgyptian

/-- The harmonic series partial sums grow without bound. -/
private lemma harmonic_mono_aux (m n : ℕ) (h : m ≤ n) : harmonic m ≤ harmonic n := by
  induction n, h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih =>
    rw [harmonic_succ]
    have h_pos : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ)⁻¹ := by positivity
    linarith

/-- For any rational `R`, there exists a natural `N` with `harmonic N > R`. -/
private lemma exists_harmonic_gt_aux (R : ℚ) : ∃ N : ℕ, harmonic N > R := by
  have h : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / (↑i + 1))
      Filter.atTop Filter.atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at h
  obtain ⟨N, hN⟩ := h ((R : ℝ) + 1)
  use N
  have h_eq : (∑ i ∈ Finset.range N, (1 : ℝ) / (↑i + 1)) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [show (Finset.Icc 1 N) = (Finset.range N).image (· + 1) from ?_]
    · rw [Finset.sum_image (fun a _ b _ h => by simp at h; omega)]
      simp
    · ext x
      constructor
      · intro hx
        rw [Finset.mem_Icc] at hx
        rw [Finset.mem_image]
        refine ⟨x - 1, ?_, by omega⟩
        rw [Finset.mem_range]
        omega
      · intro hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨a, ha, rfl⟩
        rw [Finset.mem_range] at ha
        rw [Finset.mem_Icc]
        omega
  have h_test : ((R : ℝ) + 1) ≤ (harmonic N : ℝ) := h_eq ▸ hN N le_rfl
  have h_cast : (R : ℝ) < (harmonic N : ℝ) := by linarith
  exact_mod_cast h_cast

/-- The harmonic tail `∑_{j=L+1}^N 1/j` equals `harmonic N - harmonic L`. -/
private lemma harmonicTail_eq_aux (L N : ℕ) (h : L ≤ N) :
    ∑ j ∈ Finset.Ioc L N, (1 : ℚ) / j = harmonic N - harmonic L := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  rw [show Finset.Ioc L N = Finset.Icc (L+1) N from by
    ext x; simp [Finset.mem_Icc, Finset.mem_Ioc]]
  have h_split : Finset.Icc 1 N = Finset.Icc 1 L ∪ Finset.Icc (L+1) N := by
    ext x; simp [Finset.mem_Icc, Finset.mem_union]; omega
  rw [h_split, Finset.sum_union ?_]
  · simp [one_div]
  · rw [Finset.disjoint_left]
    intro x hx_left hx_right
    rw [Finset.mem_Icc] at hx_left hx_right
    omega

/-- For any positive rational `R` and natural `L`, there exists `N ≥ L` such that
the harmonic tail from `L+1` to `N` is at least `R`. -/
private lemma exists_harmonicTail_ge_aux (R : ℚ) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ R ≤ ∑ j ∈ Finset.Ioc L N, (1 : ℚ) / j := by
  obtain ⟨N₀, hN₀⟩ := exists_harmonic_gt_aux (R + harmonic L)
  refine ⟨max N₀ L, le_max_right _ _, ?_⟩
  have hLN : L ≤ max N₀ L := le_max_right _ _
  rw [harmonicTail_eq_aux _ _ hLN]
  have h_mono : harmonic N₀ ≤ harmonic (max N₀ L) :=
    harmonic_mono_aux _ _ (le_max_left _ _)
  linarith

/-- Algebraic identity: rewrite `R - 1/q` as a `Rat.divInt`. -/
private lemma sub_one_div_eq_divInt_aux (R : ℚ) (q : ℕ) (hq_pos : 0 < q) :
    R - 1/(q : ℚ) = ((R.num * q - R.den : ℤ) : ℚ) / ((R.den * q : ℕ) : ℤ) := by
  have hRd : (R.den : ℚ) ≠ 0 := by exact_mod_cast R.den_pos.ne'
  have hq_q : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hR_eq : (R.num : ℚ) = R * R.den := by
    have h := Rat.num_div_den R
    field_simp at h
    linarith
  push_cast
  rw [eq_div_iff (by positivity : (R.den : ℚ) * q ≠ 0)]
  rw [sub_mul]
  rw [show R * ((R.den : ℚ) * q) = (R * R.den) * q from by ring]
  rw [← hR_eq]
  rw [show (1 / (q : ℚ)) * ((R.den : ℚ) * q) = ((q : ℚ) * (q : ℚ)⁻¹) * R.den from by
    rw [one_div]; ring]
  rw [mul_inv_cancel₀ hq_q, one_mul]

/-- The greedy step decreases the numerator (in `natAbs`). -/
private lemma greedy_num_decrease_aux (R : ℚ) (hR : 0 < R)
    (h_neq : R ≠ 1 / (⌈(R⁻¹ : ℚ)⌉₊ : ℚ)) :
    (R - 1 / (⌈(R⁻¹ : ℚ)⌉₊ : ℚ)).num.natAbs < R.num.natAbs := by
  set q : ℕ := ⌈(R⁻¹ : ℚ)⌉₊ with hq_def
  have hq_pos : 0 < q := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hq
    have h : (R⁻¹ : ℚ) ≤ 0 := by rw [Nat.ceil_eq_zero] at hq; exact hq
    have h_pos : (0 : ℚ) < R⁻¹ := inv_pos.mpr hR
    linarith
  have ha_pos : 0 < R.num := Rat.num_pos.mpr hR
  have hb_pos : (0 : ℕ) < R.den := R.den_pos
  have hR_inv : (R⁻¹ : ℚ) = (R.den : ℚ) / R.num := by
    rw [show R = (R.num : ℚ) / R.den from (Rat.num_div_den R).symm]
    rw [inv_div, Rat.num_div_den]
  have ha_pos_q : (0 : ℚ) < R.num := by exact_mod_cast ha_pos
  have hb_pos_q : (0 : ℚ) < R.den := by exact_mod_cast hb_pos
  have h_qa_ge_b : (R.den : ℤ) ≤ R.num * q := by
    have h1 : (R⁻¹ : ℚ) ≤ q := Nat.le_ceil _
    rw [hR_inv] at h1
    rw [div_le_iff₀ ha_pos_q] at h1
    have h_int : (R.den : ℤ) ≤ (q : ℤ) * R.num := by exact_mod_cast h1
    linarith
  have h_qa_lt : (R.num : ℤ) * q < R.den + R.num := by
    have h2 : ((q : ℚ) : ℚ) < R⁻¹ + 1 :=
      Nat.ceil_lt_add_one (le_of_lt (inv_pos.mpr hR))
    rw [hR_inv] at h2
    have h3 : (q : ℚ) * R.num < R.den + R.num := by
      have := mul_lt_mul_of_pos_right h2 ha_pos_q
      rw [add_mul, div_mul_cancel₀ _ ha_pos_q.ne', one_mul] at this
      exact this
    have h_int : (q : ℤ) * R.num < R.den + R.num := by exact_mod_cast h3
    linarith
  have h_div : (R - 1/(q : ℚ)).num ∣ (R.num * q - R.den : ℤ) := by
    rw [sub_one_div_eq_divInt_aux R q hq_pos]
    have h_cast : ((R.den * q : ℕ) : ℤ) = (R.den : ℤ) * q := by push_cast; ring
    rw [h_cast]
    rw [show ((R.num * q - R.den : ℤ) : ℚ) / ((R.den : ℤ) * q : ℤ) =
            Rat.divInt (R.num * q - R.den) ((R.den : ℤ) * q) from
      (Rat.divInt_eq_div _ _).symm]
    apply Rat.num_dvd
    have h1 : 0 < (q : ℤ) := by exact_mod_cast hq_pos
    have h2 : 0 < (R.den : ℤ) := by exact_mod_cast hb_pos
    positivity
  have h_nonneg : 0 ≤ R.num * q - R.den := by linarith
  have h_lt' : R.num * q - R.den < R.num := by linarith
  have h_diff_pos : 0 < R.num * q - R.den := by
    by_contra h_neg
    push Not at h_neg
    have h_eq : R.num * q - R.den = 0 := by omega
    have hq_pos_q : (0 : ℚ) < q := by exact_mod_cast hq_pos
    have h_R_eq : R = 1/(q : ℚ) := by
      rw [show R = (R.num : ℚ) / R.den from (Rat.num_div_den R).symm]
      rw [div_eq_div_iff hb_pos_q.ne' hq_pos_q.ne']
      have : (R.num * q : ℤ) = R.den := by linarith
      have hh : (R.num : ℚ) * q = R.den := by exact_mod_cast this
      linarith
    exact h_neq h_R_eq
  have ha_eq : (R.num.natAbs : ℤ) = R.num := Int.natAbs_of_nonneg ha_pos.le
  have hd_eq : ((R.num * q - R.den).natAbs : ℤ) = R.num * q - R.den :=
    Int.natAbs_of_nonneg h_nonneg
  have h_lt_natabs : (R.num * q - R.den).natAbs < R.num.natAbs := by
    have : ((R.num * q - R.den).natAbs : ℤ) < R.num.natAbs := by
      rw [hd_eq, ha_eq]; exact h_lt'
    exact_mod_cast this
  have h_pos_natabs : 0 < (R.num * q - R.den).natAbs := by
    have : 0 < ((R.num * q - R.den).natAbs : ℤ) := by rw [hd_eq]; exact h_diff_pos
    exact_mod_cast this
  have h_le_natabs : (R - 1/(q : ℚ)).num.natAbs ≤ (R.num * q - R.den).natAbs :=
    Nat.le_of_dvd h_pos_natabs (Int.natAbs_dvd_natAbs.mpr h_div)
  omega

/-- For positive rational `R`, `0 ≤ R - 1/⌈R⁻¹⌉₊`. -/
private lemma greedy_step_nonneg_aux (R : ℚ) (hR : 0 < R) :
    0 ≤ R - 1/((⌈(R⁻¹ : ℚ)⌉₊ : ℕ) : ℚ) := by
  set q := ⌈(R⁻¹ : ℚ)⌉₊
  have hq_pos : 0 < q := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hq
    have h : (R⁻¹ : ℚ) ≤ 0 := by rw [Nat.ceil_eq_zero] at hq; exact hq
    have h_pos : (0 : ℚ) < R⁻¹ := inv_pos.mpr hR
    linarith
  have hq_pos_q : (0 : ℚ) < q := by exact_mod_cast hq_pos
  have h1 : (R⁻¹ : ℚ) ≤ q := Nat.le_ceil _
  rw [sub_nonneg, div_le_iff₀ hq_pos_q, mul_comm, ← div_le_iff₀ hR, one_div]
  exact h1

/-- Greedy expansion for a residual `S` with the precondition that
`minDen ≥ 2` and either `S = 0` or `⌈S⁻¹⌉₊ ≥ minDen`.
This produces a finite set of distinct integers `≥ minDen` whose reciprocals
sum to `S`.

Proven by strong induction on `S.num.natAbs`. -/
private lemma greedy_residual_aux (n : ℕ) :
    ∀ (S : ℚ), 0 ≤ S → S.num.natAbs ≤ n → ∀ (minDen : ℕ), 2 ≤ minDen →
      (S = 0 ∨ minDen ≤ ⌈(S⁻¹ : ℚ)⌉₊) →
      ∃ E : Finset ℕ, (∀ e ∈ E, minDen ≤ e) ∧ S = ∑ e ∈ E, (1 : ℚ) / e := by
  induction n with
  | zero =>
    intros S hS_nonneg hS_num minDen _ _
    have hS_num_zero : S.num.natAbs = 0 := Nat.le_zero.mp hS_num
    have hS_zero_num : S.num = 0 := Int.natAbs_eq_zero.mp hS_num_zero
    have hS : S = 0 := Rat.num_eq_zero.mp hS_zero_num
    refine ⟨∅, by simp, ?_⟩
    rw [hS]; simp
  | succ n ih =>
    intros S hS_nonneg hS_num minDen hminDen_two hS_inv
    by_cases hS_zero : S = 0
    · refine ⟨∅, by simp, ?_⟩
      rw [hS_zero]; simp
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS_zero)
    have hq_ge : minDen ≤ ⌈(S⁻¹ : ℚ)⌉₊ := by
      rcases hS_inv with hS_eq | hq_le
      · exact (hS_zero hS_eq).elim
      · exact hq_le
    set q : ℕ := ⌈(S⁻¹ : ℚ)⌉₊ with hq_def
    have hq_pos : 0 < q := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hq
      have h : (S⁻¹ : ℚ) ≤ 0 := by rw [Nat.ceil_eq_zero] at hq; exact hq
      have h_pos : (0 : ℚ) < S⁻¹ := inv_pos.mpr hS_pos
      linarith
    have hq_ge_two : 2 ≤ q := by omega
    have hq_pos_q : (0 : ℚ) < q := by exact_mod_cast hq_pos
    -- Case: S = 1/q
    by_cases h_eq : S = 1/(q : ℚ)
    · refine ⟨{q}, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_singleton] at he
        rw [he]
        exact hq_ge
      · rw [Finset.sum_singleton]; exact h_eq
    -- S ≠ 1/q: greedy step
    have h_nonneg' : 0 ≤ S - 1/(q : ℚ) := greedy_step_nonneg_aux S hS_pos
    have h_num_lt : (S - 1/(q : ℚ)).num.natAbs < S.num.natAbs :=
      greedy_num_decrease_aux S hS_pos h_eq
    have h_num_le : (S - 1/(q : ℚ)).num.natAbs ≤ n := by omega
    -- Need: (S - 1/q) = 0 OR ⌈(S-1/q)⁻¹⌉₊ ≥ q + 1.
    have h_new_inv : (S - 1/(q : ℚ)) = 0 ∨ q + 1 ≤ ⌈((S - 1/(q : ℚ))⁻¹ : ℚ)⌉₊ := by
      by_cases h_zero : S - 1/(q : ℚ) = 0
      · left; exact h_zero
      right
      have h_pos' : 0 < S - 1/(q : ℚ) := lt_of_le_of_ne h_nonneg' (Ne.symm h_zero)
      have hq_minus_one_pos : (0 : ℚ) < (q : ℚ) - 1 := by
        have : (2 : ℚ) ≤ q := by exact_mod_cast hq_ge_two
        linarith
      -- Step 1: S⁻¹ > q - 1 (since q = ⌈S⁻¹⌉₊).
      have hSinv_gt : (q : ℚ) - 1 < S⁻¹ := by
        by_contra h_neg
        push Not at h_neg
        -- S⁻¹ ≤ q - 1, so ⌈S⁻¹⌉₊ ≤ ⌈q - 1⌉₊ = q - 1, contradicting q = ⌈S⁻¹⌉₊.
        have h_ceil_le : ⌈(S⁻¹ : ℚ)⌉₊ ≤ ⌈((q : ℚ) - 1)⌉₊ := Nat.ceil_le_ceil h_neg
        have h_eq_cast : ((q : ℚ) - 1) = ((q - 1 : ℕ) : ℚ) := by
          have hq_ge : 1 ≤ q := by omega
          rw [Nat.cast_sub hq_ge]; push_cast; ring
        rw [h_eq_cast, Nat.ceil_natCast] at h_ceil_le
        omega
      -- Step 2: 1/(q-1) ≤ 2/q (since q ≥ 2).
      have h_two_q_ineq : 1/((q : ℚ) - 1) ≤ 2/(q : ℚ) := by
        rw [div_le_div_iff₀ hq_minus_one_pos hq_pos_q]
        have : (2 : ℚ) ≤ q := by exact_mod_cast hq_ge_two
        nlinarith
      -- Step 3: S < 1/(q-1)
      have hS_lt_inv : S < 1/((q : ℚ) - 1) := by
        have h1 : (q : ℚ) - 1 < S⁻¹ := hSinv_gt
        rw [lt_div_iff₀ hq_minus_one_pos]
        have h2 : ((q : ℚ) - 1) * S < S⁻¹ * S := by
          have := mul_lt_mul_of_pos_right h1 hS_pos
          linarith
        rw [inv_mul_cancel₀ hS_pos.ne'] at h2
        linarith
      -- Step 4: S - 1/q < 1/q
      have hS_lt_two_q : S < 2/(q : ℚ) := lt_of_lt_of_le hS_lt_inv h_two_q_ineq
      have h_diff_lt : S - 1/(q : ℚ) < 1/(q : ℚ) := by
        have : (2 : ℚ) / q = 1/(q : ℚ) + 1/(q : ℚ) := by ring
        linarith
      -- Step 5: (S - 1/q)⁻¹ > q.
      have h_inv_gt : (q : ℚ) < (S - 1/(q : ℚ))⁻¹ := by
        rw [lt_inv_comm₀ hq_pos_q h_pos']
        have : (1 : ℚ) / q = (q : ℚ)⁻¹ := one_div _
        linarith
      -- Step 6: ⌈(S-1/q)⁻¹⌉₊ ≥ q + 1.
      rw [Nat.add_one_le_iff, Nat.lt_ceil]
      exact h_inv_gt
    obtain ⟨E', hE'_lb, hE'_sum⟩ := ih (S - 1/(q : ℚ)) h_nonneg' h_num_le (q + 1)
      (by omega) h_new_inv
    have hq_notin : q ∉ E' := by
      intro h
      have := hE'_lb q h
      omega
    refine ⟨insert q E', ?_, ?_⟩
    · intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · exact hq_ge
      · have := hE'_lb e he
        omega
    · rw [Finset.sum_insert hq_notin, ← hE'_sum]
      ring

/-- Auxiliary: a single Egyptian expansion exists (greedy).

The proof uses a harmonic-tail prelude to reduce to a small residual `S ≤ 1/N`,
then applies the greedy step recursion `greedy_residual_aux`. -/
lemma egyptian_expansion_exists (R : ℚ) (hR : 0 < R) (L : ℕ) :
    ∃ E : Finset ℕ, (∀ e ∈ E, L < e) ∧ R = ∑ e ∈ E, (1 : ℚ) / e := by
  classical
  -- Lift to L' = max L 1 so that minDen ≥ 2.
  set L' := max L 1 with hL'_def
  have hL'_ge : 1 ≤ L' := le_max_right _ _
  have hL_le_L' : L ≤ L' := le_max_left _ _
  -- Find smallest N ≥ L' with R ≤ harmonicTail L' N. Such N exists by harmonic divergence.
  set P : ℕ → Prop := fun N => L' ≤ N ∧ R ≤ ∑ j ∈ Finset.Ioc L' N, (1 : ℚ) / j with hP_def
  have hP_ex : ∃ N, P N := exists_harmonicTail_ge_aux R L'
  set N := Nat.find hP_ex with hN_def
  have hN_spec : P N := Nat.find_spec hP_ex
  obtain ⟨hLN, hRle⟩ := hN_spec
  have hN_min : ∀ M, M < N → ¬ P M := fun M hM => Nat.find_min hP_ex hM
  -- Note R > 0, harmonicTail L' L' = 0, so N ≠ L'. Hence N > L'.
  have hN_gt : L' < N := by
    rcases lt_or_eq_of_le hLN with h | h
    · exact h
    · -- N = L', so harmonicTail L' L' = 0 ≥ R, contradicting R > 0.
      exfalso
      rw [← h, Finset.Ioc_self, Finset.sum_empty] at hRle
      linarith
  -- The harmonicTail to N-1 is < R (otherwise N is not minimal).
  have hN_minus_one_lt : ∑ j ∈ Finset.Ioc L' (N - 1), (1 : ℚ) / j < R := by
    by_contra h_neg
    push Not at h_neg
    have hN_minus_pos : N - 1 < N := by omega
    have hLeN : L' ≤ N - 1 := by omega
    apply hN_min (N - 1) hN_minus_pos
    exact ⟨hLeN, h_neg⟩
  -- Residual S = R - harmonicTail L' (N-1).
  set S := R - ∑ j ∈ Finset.Ioc L' (N - 1), (1 : ℚ) / j with hS_def
  have hS_pos : 0 < S := by simp only [hS_def]; linarith
  -- The harmonic sum to N is harmonic to N-1 plus 1/N (since N > L').
  have hSplit : (∑ j ∈ Finset.Ioc L' N, (1 : ℚ) / j) =
                (∑ j ∈ Finset.Ioc L' (N - 1), (1 : ℚ) / j) + 1/(N : ℚ) := by
    have h_succ : N = (N - 1) + 1 := by omega
    have hLeN_minus : L' ≤ N - 1 := by omega
    have hN_minus_le_N : N - 1 ≤ N := by omega
    rw [show Finset.Ioc L' N = Finset.Ioc L' (N - 1) ∪ Finset.Ioc (N - 1) N from ?_]
    · rw [Finset.sum_union ?_]
      · congr 1
        rw [show Finset.Ioc (N - 1) N = {N} from by
          ext x; simp [Finset.mem_Ioc]; omega]
        rw [Finset.sum_singleton]
      · rw [Finset.disjoint_left]
        intros a ha hb
        simp [Finset.mem_Ioc] at ha hb
        omega
    · ext x
      simp [Finset.mem_Ioc, Finset.mem_union]
      omega
  -- S ≤ 1/N
  have hS_le : S ≤ 1/(N : ℚ) := by
    simp only [hS_def]
    have := hRle
    rw [hSplit] at this
    linarith
  -- N ≥ 2 (since L' ≥ 1 and N > L')
  have hN_ge_two : 2 ≤ N := by omega
  -- Apply greedy on S with minDen = N.
  have hN_pos : 0 < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  -- Need to show N ≤ ⌈S⁻¹⌉₊.
  have hSinv_ge : (N : ℚ) ≤ S⁻¹ := by
    rw [le_inv_comm₀ hN_pos hS_pos]
    rwa [one_div] at hS_le
  have h_minDen_le_ceil : N ≤ ⌈(S⁻¹ : ℚ)⌉₊ := by
    have : (N : ℚ) ≤ ⌈(S⁻¹ : ℚ)⌉₊ := le_trans hSinv_ge (Nat.le_ceil _)
    exact_mod_cast this
  obtain ⟨E', hE'_lb, hE'_sum⟩ :=
    greedy_residual_aux S.num.natAbs S hS_pos.le le_rfl N hN_ge_two
      (Or.inr h_minDen_le_ceil)
  -- Combine harmonic-tail with E'.
  refine ⟨Finset.Ioc L' (N - 1) ∪ E', ?_, ?_⟩
  · -- All elements > L
    intros e he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · -- e ∈ Ioc L' (N-1), so e > L' ≥ L
      simp [Finset.mem_Ioc] at he
      omega
    · -- e ∈ E', so e ≥ N > L' ≥ L
      have := hE'_lb e he
      omega
  · -- Sum
    have h_disj : Disjoint (Finset.Ioc L' (N - 1)) E' := by
      rw [Finset.disjoint_left]
      intros a ha hb
      simp [Finset.mem_Ioc] at ha
      have := hE'_lb a hb
      omega
    rw [Finset.sum_union h_disj]
    have : R = (∑ j ∈ Finset.Ioc L' (N - 1), (1 : ℚ) / j) + S := by
      simp only [hS_def]; ring
    rw [this]
    rw [← hE'_sum]

end GreedyEgyptian

/-! ### Upstream module `ErdosProblems/Erdos308/CrootCompletion.lean` -/

/-!
# Erdős 308: completion of the represented initial interval

The analytic construction is uniform for all sufficiently large target
integers.  The finitely many earlier targets are handled by the proved greedy
Egyptian-expansion theorem; taking a finite intersection of
their denominator bounds makes this uniform in the ambient cutoff.
-/

namespace CrootCompletion

open _root_.Filter _root_.Finset _root_.Real
noncomputable section

attribute [local instance] Classical.propDecidable

open Erdos308.CrootInterval

def BoundedRepresentation (N k : ℕ) : Prop :=
  ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ UnitFractions.rec_sum A = (k : ℚ)

lemma eventually_fixed_target_representable (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, BoundedRepresentation N k := by
  by_cases hk : k = 0
  · subst k
    filter_upwards with N
    exact ⟨∅, by simp, by simp [UnitFractions.rec_sum]⟩
  · have hkpos : (0 : ℚ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    obtain ⟨A, hApos, hAsum⟩ :=
      GreedyEgyptian.egyptian_expansion_exists (k : ℚ) hkpos 0
    filter_upwards [eventually_ge_atTop (A.sup id)] with N hN
    refine ⟨A, ?_, hAsum.symm⟩
    intro n hn
    exact Finset.mem_Icc.mpr
      ⟨hApos n hn, (Finset.le_sup (f := id) hn).trans hN⟩

lemma eventually_targets_below (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ k < K, BoundedRepresentation N k := by
  induction K with
  | zero => simp
  | succ K ih =>
      filter_upwards [ih, eventually_fixed_target_representable K] with N hN hK
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hN k hlt
      · exact hK

/-- Every positive integer at least one below the harmonic floor is eventually
represented.  This is the exact qualitative interval consequence needed for
Problem 308. -/
theorem eventually_initial_interval :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      0 < k → k + 1 ≤ ⌊harmonicMass N⌋₊ →
      BoundedRepresentation N k := by
  obtain ⟨K, hlarge⟩ := eventually_atTop.mp eventually_large_target_representable
  filter_upwards [eventually_targets_below K] with N hsmall
  intro k hkpos hkfloor
  by_cases hk : K ≤ k
  · exact hlarge k hk N hkfloor
  · exact hsmall k (Nat.lt_of_not_ge hk)

end

end CrootCompletion

/-! ### Upstream module `ErdosProblems/Erdos308.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 308.
https://www.erdosproblems.com/forum/thread/308

Informal authors:
- Ernest S. Croot III
- Hisashi Yokota

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos308.md
-/
/-
Erdős Problem 308: integers represented by bounded unit fractions.

Informal authors:
- Ernest S. Croot III
- Hisashi Yokota

Formal author:
- OpenAI Codex

The detailed mathematical proof and Leanization plan are in tex/308.tex.
-/

open _root_.Filter _root_.Real
noncomputable section

attribute [local instance] Classical.propDecidable

/-- Representation by distinct unit fractions with denominators at most N. -/
def IsRepresentable (N k : ℕ) : Prop :=
  ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ UnitFractions.rec_sum A = (k : ℚ)

/-- The represented positive integers. -/
def representedPositiveIntegers (N : ℕ) : Set ℕ :=
  {k | 0 < k ∧ IsRepresentable N k}

/-- The harmonic sum, coerced to the reals. -/
def harmonicReal (N : ℕ) : ℝ :=
  ((harmonic N : ℚ) : ℝ)

/-- The greatest natural number not exceeding the harmonic sum. -/
def harmonicFloor (N : ℕ) : ℕ :=
  ⌊harmonicReal N⌋₊

/-- The least positive integer which is not represented. -/
noncomputable def firstMissing (N : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ¬ IsRepresentable N k}

lemma rec_sum_Icc_one (N : ℕ) :
    UnitFractions.rec_sum (Finset.Icc 1 N) = harmonic N := by
  rw [UnitFractions.rec_sum, harmonic_eq_sum_Icc]
  simp [one_div]

lemma represented_le_harmonic {N k : ℕ} (hk : IsRepresentable N k) :
    (k : ℚ) ≤ harmonic N := by
  obtain ⟨A, hAN, hsum⟩ := hk
  rw [← rec_sum_Icc_one N, ← hsum]
  exact UnitFractions.rec_sum_mono hAN

lemma represented_le_harmonicFloor {N k : ℕ} (hk : IsRepresentable N k) :
    k ≤ harmonicFloor N := by
  apply Nat.le_floor
  change (k : ℝ) ≤ ((harmonic N : ℚ) : ℝ)
  exact Rat.cast_le.mpr (represented_le_harmonic hk)

lemma firstMissing_set_nonempty (N : ℕ) :
    {k : ℕ | 0 < k ∧ ¬ IsRepresentable N k}.Nonempty := by
  refine ⟨harmonicFloor N + 1, by omega, ?_⟩
  intro hrep
  exact (Nat.not_succ_le_self (harmonicFloor N))
    (represented_le_harmonicFloor hrep)

lemma firstMissing_mem (N : ℕ) :
    firstMissing N ∈ {k : ℕ | 0 < k ∧ ¬ IsRepresentable N k} := by
  exact Nat.sInf_mem (firstMissing_set_nonempty N)

lemma firstMissing_pos (N : ℕ) : 0 < firstMissing N :=
  (firstMissing_mem N).1

lemma firstMissing_not_representable (N : ℕ) :
    ¬ IsRepresentable N (firstMissing N) :=
  (firstMissing_mem N).2

lemma firstMissing_le_of_not_representable {N k : ℕ}
    (hkPos : 0 < k) (hk : ¬ IsRepresentable N k) :
    firstMissing N ≤ k := by
  exact Nat.sInf_le ⟨hkPos, hk⟩

lemma firstMissing_le_floor_add_one (N : ℕ) :
    firstMissing N ≤ harmonicFloor N + 1 := by
  apply firstMissing_le_of_not_representable (by omega)
  intro hrep
  exact (Nat.not_succ_le_self (harmonicFloor N))
    (represented_le_harmonicFloor hrep)

lemma one_isRepresentable {N : ℕ} (hN : 1 ≤ N) :
    IsRepresentable N 1 := by
  refine ⟨{1}, ?_, ?_⟩
  · simp [hN]
  · simp [UnitFractions.rec_sum]

lemma harmonicFloor_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < harmonicFloor N := by
  have := represented_le_harmonicFloor (one_isRepresentable hN)
  omega

lemma firstMissing_eq_floor_of_exact_shape
    {N : ℕ}
    (hshape :
      representedPositiveIntegers N = Set.Icc 1 (harmonicFloor N - 1))
    (hfloorPos : 0 < harmonicFloor N) :
    firstMissing N = harmonicFloor N := by
  have hfloorNot : ¬ IsRepresentable N (harmonicFloor N) := by
    intro hrep
    have hmem : harmonicFloor N ∈ representedPositiveIntegers N :=
      ⟨hfloorPos, hrep⟩
    rw [hshape] at hmem
    change 1 ≤ harmonicFloor N ∧
      harmonicFloor N ≤ harmonicFloor N - 1 at hmem
    omega
  apply Nat.le_antisymm
  · exact firstMissing_le_of_not_representable hfloorPos hfloorNot
  · by_contra hnot
    have hlt : firstMissing N < harmonicFloor N := Nat.lt_of_not_ge hnot
    have hmem : firstMissing N ∈ Set.Icc 1 (harmonicFloor N - 1) :=
      ⟨firstMissing_pos N, by omega⟩
    rw [← hshape] at hmem
    exact firstMissing_not_representable N hmem.2

/-! ## Unconditional resolution -/

/-- The Croot construction formalized in the companion modules covers every
positive integer at least one below the harmonic floor. -/
theorem eventually_interval_coverage :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      0 < k → k ≤ harmonicFloor N - 1 → IsRepresentable N k := by
  filter_upwards [CrootCompletion.eventually_initial_interval] with N hN
  intro k hkpos hkle
  apply hN k hkpos
  simpa [harmonicFloor, harmonicReal, CrootInterval.harmonicMass] using
    (show k + 1 ≤ harmonicFloor N by omega)

/-- Unconditionally, the represented positive integers have one of the two
eventual initial-interval shapes stated on the Erdős Problems page. -/
theorem eventually_represented_shape :
    ∀ᶠ N : ℕ in atTop,
      representedPositiveIntegers N = Set.Icc 1 (harmonicFloor N - 1) ∨
      representedPositiveIntegers N = Set.Icc 1 (harmonicFloor N) := by
  filter_upwards [eventually_interval_coverage] with N hcoverage
  by_cases htop : IsRepresentable N (harmonicFloor N)
  · right
    ext k
    constructor
    · rintro ⟨hkpos, hkrep⟩
      exact ⟨hkpos, represented_le_harmonicFloor hkrep⟩
    · rintro ⟨hkpos, hkle⟩
      refine ⟨hkpos, ?_⟩
      rcases lt_or_eq_of_le hkle with hklt | rfl
      · exact hcoverage k hkpos (by omega)
      · exact htop
  · left
    ext k
    constructor
    · rintro ⟨hkpos, hkrep⟩
      refine ⟨hkpos, ?_⟩
      have hkle := represented_le_harmonicFloor hkrep
      have hkne : k ≠ harmonicFloor N := by
        intro heq
        exact htop (heq ▸ hkrep)
      omega
    · rintro ⟨hkpos, hkle⟩
      exact ⟨hkpos, hcoverage k hkpos hkle⟩

lemma firstMissing_eq_floor_add_one_of_large_shape
    {N : ℕ}
    (hshape :
      representedPositiveIntegers N = Set.Icc 1 (harmonicFloor N)) :
    firstMissing N = harmonicFloor N + 1 := by
  apply le_antisymm (firstMissing_le_floor_add_one N)
  by_contra hnot
  have hle : firstMissing N ≤ harmonicFloor N := by omega
  have hmem : firstMissing N ∈ representedPositiveIntegers N := by
    rw [hshape]
    exact ⟨firstMissing_pos N, hle⟩
  exact firstMissing_not_representable N hmem.2

/-- **Resolution of Erdős Problem 308.**  For every sufficiently large
`N`, the positive represented integers are either precisely
`{1,…,⌊H_N⌋-1}` or precisely `{1,…,⌊H_N⌋}`.  Accordingly, the least
positive missing integer is either `⌊H_N⌋` or `⌊H_N⌋+1`.

The disjunction is intentionally synchronized: each least-missing value is
proved from the corresponding set equality rather than stated independently.
-/
theorem erdos_308 :
    ∀ᶠ N : ℕ in atTop,
      (representedPositiveIntegers N = Set.Icc 1 (harmonicFloor N - 1) ∧
        firstMissing N = harmonicFloor N) ∨
      (representedPositiveIntegers N = Set.Icc 1 (harmonicFloor N) ∧
        firstMissing N = harmonicFloor N + 1) := by
  filter_upwards [eventually_represented_shape, eventually_ge_atTop 1]
      with N hshape hN
  rcases hshape with hsmall | hlarge
  · exact Or.inl ⟨hsmall,
      firstMissing_eq_floor_of_exact_shape hsmall (harmonicFloor_pos hN)⟩
  · exact Or.inr ⟨hlarge, firstMissing_eq_floor_add_one_of_large_shape hlarge⟩

end

end

#print axioms erdos_308
-- 'Erdos308.erdos_308' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos308
