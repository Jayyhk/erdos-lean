import Mathlib
set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false

namespace Erdos444

/-
# Erdős Problem 444

Let $A\subseteq\mathbb{N}$ be infinite and $d_A(n)$ count the number of $a\in A$ which divide $n$.
Is it true that, for every $k$,
\[\limsup_{x\to \infty} \frac{\max_{n<x}d_A(n)}{\left(\sum_{n\in A\cap[1,x)}\frac{1}{n}\right)^k}=\infty?\]

Yes, as Erdős and Sárközy proved. `erdos_444` shows that for every infinite $A \subseteq \mathbb{N}$
and every natural number $k$, the limsup as real $x \to \infty$ of $\max_{1 \leq n < x} d_A(n) /
\left(\sum_{a \in A \cap [1,x)} 1/a\right)^k$ is $\infty$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos444.lean`), with Codex and GPT-5.6
Sol as formal authors; the 514 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. Proofs in 11 upstream
modules that do not compile at plby's pinned Lean and Mathlib versions were repaired, changing
tactic steps only. No mathematical content is changed.

Declarations that `erdos_444` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos444/Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Erdős Problem 444: elementary definitions

This file gives literal finite-set definitions for the quantities in the
problem.  The public cutoff is real: `positiveBelow x` is exactly the set of
positive natural numbers in the half-open interval `[1, x)`.  Natural-cutoff
variants are provided for the discrete number-theoretic argument.
-/

open _root_.Filter
/-- The positive natural numbers in the real half-open interval `[1, x)`. -/
noncomputable def positiveBelow (x : ℝ) : Finset ℕ :=
  Finset.Ico 1 ⌈x⌉₊

/-- The positive natural numbers in the natural half-open interval `[1, x)`. -/
def positiveBelowNat (x : ℕ) : Finset ℕ :=
  Finset.Ico 1 x

@[simp]
lemma mem_positiveBelow_iff {x : ℝ} {n : ℕ} :
    n ∈ positiveBelow x ↔ 1 ≤ n ∧ (n : ℝ) < x := by
  simp [positiveBelow, Nat.lt_ceil]

@[simp]
lemma mem_positiveBelowNat_iff {x n : ℕ} :
    n ∈ positiveBelowNat x ↔ 1 ≤ n ∧ n < x := by
  simp [positiveBelowNat]

@[simp]
lemma positiveBelow_natCast (x : ℕ) :
    positiveBelow (x : ℝ) = positiveBelowNat x := by
  simp [positiveBelow, positiveBelowNat]

lemma positiveBelowNat_mono : Monotone positiveBelowNat := by
  intro x y hxy
  exact Finset.Ico_subset_Ico le_rfl hxy

/-- `d_A(n)`, the number of positive members of `A` dividing `n`.

Mathlib's `Nat.divisors 0` is empty.  All maxima below are over positive `n`,
so this convention affects no value occurring in Problem 444.
-/
noncomputable def divisorCount (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact (n.divisors.filter fun d ↦ d ∈ A).card

/-- Every member of a finite positive subset of `A` divides its product. -/
lemma card_le_divisorCount_prod (A : Set ℕ) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∈ A ∧ a ≠ 0) :
    S.card ≤ divisorCount A (∏ a ∈ S, a) := by
  classical
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter]
  refine ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, (hS a ha).1⟩
  · exact Finset.dvd_prod_of_mem id ha
  · exact Finset.prod_ne_zero_iff.mpr fun b hb ↦ (hS b hb).2

/-- The maximum of `d_A(n)` over positive natural `n < x`, for real `x`. -/
noncomputable def maxDivisorCount (A : Set ℕ) (x : ℝ) : ℕ :=
  (positiveBelow x).sup (divisorCount A)

/-- The maximum of `d_A(n)` over positive natural `n < x`, for natural `x`. -/
noncomputable def maxDivisorCountNat (A : Set ℕ) (x : ℕ) : ℕ :=
  (positiveBelowNat x).sup (divisorCount A)

@[simp]
lemma maxDivisorCount_natCast (A : Set ℕ) (x : ℕ) :
    maxDivisorCount A (x : ℝ) = maxDivisorCountNat A x := by
  simp [maxDivisorCount, maxDivisorCountNat]

lemma divisorCount_le_maxDivisorCountNat {A : Set ℕ} {n x : ℕ}
    (hn : 1 ≤ n) (hnx : n < x) :
    divisorCount A n ≤ maxDivisorCountNat A x := by
  exact Finset.le_sup (mem_positiveBelowNat_iff.mpr ⟨hn, hnx⟩)

/-- The reciprocal mass of `A ∩ [1,x)`, for real `x`. -/
noncomputable def reciprocalMass (A : Set ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑ a ∈ (positiveBelow x).filter (fun a ↦ a ∈ A), (a : ℝ)⁻¹

/-- The reciprocal mass of `A ∩ [1,x)`, for natural `x`. -/
noncomputable def reciprocalMassNat (A : Set ℕ) (x : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (positiveBelowNat x).filter (fun a ↦ a ∈ A), (a : ℝ)⁻¹

@[simp]
lemma reciprocalMass_natCast (A : Set ℕ) (x : ℕ) :
    reciprocalMass A (x : ℝ) = reciprocalMassNat A x := by
  classical
  simp [reciprocalMass, reciprocalMassNat]

lemma reciprocalMassNat_nonneg (A : Set ℕ) (x : ℕ) :
    0 ≤ reciprocalMassNat A x := by
  classical
  apply Finset.sum_nonneg
  intro a ha
  exact inv_nonneg.mpr (Nat.cast_nonneg a)

lemma reciprocalMassNat_mono (A : Set ℕ) : Monotone (reciprocalMassNat A) := by
  classical
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨positiveBelowNat_mono hxy ha.1, ha.2⟩
  · intro a ha hnot
    exact inv_nonneg.mpr (Nat.cast_nonneg a)

lemma reciprocalMass_pos_of_mem {A : Set ℕ} {a : ℕ} (haA : a ∈ A)
    (ha : 0 < a) {x : ℝ} (hax : (a : ℝ) < x) :
    0 < reciprocalMass A x := by
  classical
  apply Finset.sum_pos
  · intro n hn
    have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one
      (mem_positiveBelow_iff.mp (Finset.mem_filter.mp hn).1).1
    exact inv_pos.mpr (Nat.cast_pos.mpr hnpos)
  · refine ⟨a, ?_⟩
    simp only [Finset.mem_filter, mem_positiveBelow_iff]
    exact ⟨⟨ha, hax⟩, haA⟩

lemma reciprocalMassNat_pos_of_mem {A : Set ℕ} {a : ℕ} (haA : a ∈ A)
    (ha : 0 < a) {x : ℕ} (hax : a < x) :
    0 < reciprocalMassNat A x := by
  simpa using reciprocalMass_pos_of_mem haA ha (x := (x : ℝ)) (by exact_mod_cast hax)

/-- The ratio in Problem 444, computed in `ℝ` before passage to `EReal`. -/
noncomputable def ratio (A : Set ℕ) (k : ℕ) (x : ℝ) : ℝ :=
  (maxDivisorCount A x : ℝ) / (reciprocalMass A x) ^ k

/-- The natural-cutoff form of the ratio in Problem 444. -/
noncomputable def ratioNat (A : Set ℕ) (k x : ℕ) : ℝ :=
  (maxDivisorCountNat A x : ℝ) / (reciprocalMassNat A x) ^ k

@[simp]
lemma ratio_natCast (A : Set ℕ) (k x : ℕ) :
    ratio A k (x : ℝ) = ratioNat A k x := by
  simp [ratio, ratioNat]

lemma ratioNat_nonneg (A : Set ℕ) (k x : ℕ) :
    0 ≤ ratioNat A k x := by
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (reciprocalMassNat_nonneg A x) k)

/-- A real-valued function is unbounded on every tail of its domain. -/
def tailUnbounded {α : Type*} [Preorder α] (f : α → ℝ) : Prop :=
  ∀ C : ℝ, ∀ X : α, ∃ x : α, X ≤ x ∧ C < f x

/-- Tail-unbounded real functions have `EReal` limsup equal to `⊤`. -/
theorem limsup_coe_eq_top_of_tailUnbounded {α : Type*} [Preorder α]
    [Nonempty α] [IsDirectedOrder α] (f : α → ℝ) (hf : tailUnbounded f) :
    atTop.limsup (fun x ↦ (f x : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro C
  have hfreq : ∃ᶠ x in atTop, ((C + 1 : ℝ) : EReal) ≤ (f x : EReal) := by
    rw [frequently_atTop]
    intro X
    obtain ⟨x, hXx, hx⟩ := hf (C + 1) X
    exact ⟨x, hXx, EReal.coe_le_coe_iff.mpr hx.le⟩
  refine lt_of_lt_of_le ?_ (le_limsup_of_frequently_le' hfreq)
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

end

/-! ### Upstream module `ErdosProblems/Erdos444/Bounded.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Erdős Problem 444: the bounded reciprocal-mass case

If the partial reciprocal sums of an infinite set `A` are uniformly bounded,
then the required ratios are unbounded on every tail.  The proof is elementary:
an arbitrarily large finite subset of `A \ {0}` consists of divisors of its
product, while the denominator remains uniformly bounded.
-/

/-- If the reciprocal masses at natural cutoffs are uniformly bounded, then
the ratios in Problem 444 are unbounded on every natural tail. -/
theorem tailUnbounded_ratioNat_of_reciprocalMass_bounded
    (A : Set ℕ) (hA : A.Infinite) (k : ℕ) (B : ℝ)
    (hB : ∀ x, reciprocalMassNat A x ≤ B) :
    tailUnbounded (ratioNat A k) := by
  intro C X
  by_cases hC : C < 0
  · exact ⟨X, le_rfl, hC.trans_le (ratioNat_nonneg A k X)⟩
  have hC0 : 0 ≤ C := le_of_not_gt hC
  have hB0 : 0 ≤ B := (reciprocalMassNat_nonneg A 0).trans (hB 0)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C * B ^ k < m := exists_nat_gt (C * B ^ k)
  have hmpos : 0 < m := by
    by_contra hm0
    have hmzero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hmzero, Nat.cast_zero] at hm
    exact (not_lt_of_ge (mul_nonneg hC0 (pow_nonneg hB0 k))) hm
  have hApos : (A \ {0}).Infinite := hA.sdiff (Set.finite_singleton 0)
  obtain ⟨S, hSsub, hScard⟩ := hApos.exists_subset_card_eq m
  have hS : ∀ a ∈ S, a ∈ A ∧ a ≠ 0 := by
    intro a ha
    have ha' := hSsub ha
    exact ⟨ha'.1, by simpa using ha'.2⟩
  let p : ℕ := ∏ a ∈ S, a
  let x : ℕ := max X (p + 1)
  refine ⟨x, le_max_left X (p + 1), ?_⟩
  have hpne : p ≠ 0 := by
    dsimp [p]
    exact Finset.prod_ne_zero_iff.mpr fun a ha ↦ (hS a ha).2
  have hp : 0 < p := Nat.pos_of_ne_zero hpne
  have hpx : p < x := by
    exact (Nat.lt_succ_self p).trans_le (le_max_right X (p + 1))
  have hnumNat : m ≤ maxDivisorCountNat A x := by
    rw [← hScard]
    exact (card_le_divisorCount_prod A S hS).trans
      (divisorCount_le_maxDivisorCountNat hp hpx)
  have hmasspos : 0 < reciprocalMassNat A x := by
    obtain ⟨a, ha⟩ := S.nonempty_iff_ne_empty.mpr (by
      intro hSempty
      have : S.card = 0 := by simp [hSempty]
      omega)
    have hadiv : a ∣ p := by
      dsimp [p]
      exact Finset.dvd_prod_of_mem id ha
    have hapos : 0 < a := Nat.pos_of_ne_zero (hS a ha).2
    have hap : a ≤ p := Nat.le_of_dvd hp hadiv
    exact reciprocalMassNat_pos_of_mem (hS a ha).1 hapos (hap.trans_lt hpx)
  have hdenpos : 0 < reciprocalMassNat A x ^ k := pow_pos hmasspos k
  have hdenle : reciprocalMassNat A x ^ k ≤ B ^ k :=
    pow_le_pow_left₀ (reciprocalMassNat_nonneg A x) (hB x) k
  have hCdenle : C * reciprocalMassNat A x ^ k ≤ C * B ^ k :=
    mul_le_mul_of_nonneg_left hdenle hC0
  have hmreal : (m : ℝ) ≤ (maxDivisorCountNat A x : ℝ) := by
    exact_mod_cast hnumNat
  rw [ratioNat]
  exact (lt_div_iff₀ hdenpos).mpr (hCdenle.trans_lt (hm.trans_le hmreal))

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

namespace BoundedGaps.Maynard

open _root_.Finset _root_.Nat _root_.Real _root_.ArithmeticFunction

noncomputable def mangoldtHarmonicSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)

noncomputable def primeLogHarmonicSum (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ)

private noncomputable def mangoldtFloorAverage (n : ℕ) : ℝ :=
  (∑ d ∈ Ioc 0 n,
    ArithmeticFunction.vonMangoldt d * (n / d : ℕ)) / (n : ℝ)

private noncomputable def nonprimeMangoldtHarmonicSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n,
    (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)

theorem sum_Ioc_log_eq_log_factorial (n : ℕ) :
    (∑ m ∈ Ioc 0 n, Real.log m) = Real.log n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ,
        Nat.cast_mul, Real.log_mul]
      · ring
      · exact_mod_cast Nat.succ_ne_zero n
      · exact_mod_cast Nat.factorial_ne_zero n

theorem sum_Ioc_log_eq_mangoldt_floor (n : ℕ) :
    (∑ m ∈ Ioc 0 n, Real.log m) =
      ∑ d ∈ Ioc 0 n,
        ArithmeticFunction.vonMangoldt d * (n / d : ℕ) := by
  calc
    (∑ m ∈ Ioc 0 n, Real.log m) =
        ∑ m ∈ Ioc 0 n,
          (ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) m := by
      apply sum_congr rfl
      intro m hm
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
    _ = _ := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
      ArithmeticFunction.vonMangoldt n

private theorem floorAverage_le_harmonic {n : ℕ} (hn : 0 < n) :
    mangoldtFloorAverage n ≤ mangoldtHarmonicSum n := by
  unfold mangoldtFloorAverage mangoldtHarmonicSum
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro d hd
  have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
  have hfloor : ((n / d : ℕ) : ℝ) / n ≤ 1 / (d : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hdPos)]
    norm_cast
    simpa only [one_mul] using Nat.div_mul_le_self n d
  calc
    ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) =
        ArithmeticFunction.vonMangoldt d * (((n / d : ℕ) : ℝ) / n) := by
      ring
    _ ≤ ArithmeticFunction.vonMangoldt d * (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt d / (d : ℝ) := by ring

private theorem harmonic_le_floorAverage_add_psi {n : ℕ} (hn : 0 < n) :
    mangoldtHarmonicSum n ≤ mangoldtFloorAverage n + Chebyshev.psi n / n := by
  unfold mangoldtHarmonicSum mangoldtFloorAverage
  calc
    (∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
        ∑ d ∈ Ioc 0 n,
          (ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) +
            ArithmeticFunction.vonMangoldt d / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
      have hmod := Nat.mod_lt n hdPos
      have hdecomp := Nat.div_add_mod n d
      have hnd : n ≤ (n / d + 1) * d := by
        calc
          n = d * (n / d) + n % d := hdecomp.symm
          _ ≤ d * (n / d) + d := Nat.add_le_add_left hmod.le _
          _ = (n / d + 1) * d := by
            rw [Nat.add_mul, one_mul, Nat.mul_comm (n / d) d]
      have hfloor : (1 : ℝ) / d ≤
          ((n / d : ℕ) : ℝ) / n + 1 / n := by
        calc
          (1 : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) / n := by
            rw [div_le_div_iff₀ (by exact_mod_cast hdPos) (by exact_mod_cast hn)]
            norm_cast
            simpa only [one_mul] using hnd
          _ = ((n / d : ℕ) : ℝ) / n + 1 / n := by
            push_cast
            ring
      calc
        ArithmeticFunction.vonMangoldt d / (d : ℝ) =
            ArithmeticFunction.vonMangoldt d * (1 / (d : ℝ)) := by ring
        _ ≤ ArithmeticFunction.vonMangoldt d *
            (((n / d : ℕ) : ℝ) / n + 1 / n) :=
          mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) +
            ArithmeticFunction.vonMangoldt d / (n : ℝ) := by ring
    _ = (∑ d ∈ Ioc 0 n,
          ArithmeticFunction.vonMangoldt d * (n / d : ℕ)) / (n : ℝ) +
        Chebyshev.psi n / n := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      congr 2
      simp [Chebyshev.psi]

private theorem log_sub_one_le_floorAverage {n : ℕ} (hn : 0 < n) :
    Real.log n - 1 ≤ mangoldtFloorAverage n := by
  have hsum := sum_Ioc_log_eq_mangoldt_floor n
  have hfactorial := sum_Ioc_log_eq_log_factorial n
  have hstirling := Stirling.le_log_factorial_stirling hn.ne'
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    nlinarith [Real.pi_gt_three]
  have hbasic : (n : ℝ) * Real.log n - n ≤ Real.log n ! := by
    linarith
  unfold mangoldtFloorAverage
  rw [← hsum, hfactorial]
  apply (le_div_iff₀ (by exact_mod_cast hn)).2
  nlinarith

private theorem floorAverage_le_log {n : ℕ} (hn : 0 < n) :
    mangoldtFloorAverage n ≤ Real.log n := by
  have hsum := sum_Ioc_log_eq_mangoldt_floor n
  have hfactorial := sum_Ioc_log_eq_log_factorial n
  have hfacReal : (n ! : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hlogFac : Real.log (n ! : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by simp only [Set.mem_Ioi]; positivity)
      (by simp only [Set.mem_Ioi]; positivity) hfacReal
  rw [Real.log_pow] at hlogFac
  unfold mangoldtFloorAverage
  rw [← hsum, hfactorial]
  apply (div_le_iff₀ (by exact_mod_cast hn)).2
  nlinarith

theorem abs_mangoldtHarmonicSum_sub_log_le (n : ℕ) :
    |mangoldtHarmonicSum n - Real.log n| ≤ Real.log 4 + 4 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have hC : (0 : ℝ) ≤ Real.log 4 + 4 := by
      have hlog4 : (0 : ℝ) ≤ Real.log (4 : ℝ) :=
        Real.log_nonneg (by norm_num)
      linarith
    simpa [mangoldtHarmonicSum] using hC
  have hlowerFloor := log_sub_one_le_floorAverage hn
  have hupperFloor := floorAverage_le_log hn
  have hfloorLe := floorAverage_le_harmonic hn
  have hharmonicUpper := harmonic_le_floorAverage_add_psi hn
  have hpsi := Chebyshev.psi_le_const_mul_self
    (show (0 : ℝ) ≤ n by positivity)
  have hpsiDiv : Chebyshev.psi n / n ≤ Real.log 4 + 4 := by
    apply (div_le_iff₀ (by exact_mod_cast hn)).2
    simpa [mul_comm] using hpsi
  rw [abs_le]
  constructor
  · have hC : (1 : ℝ) ≤ Real.log 4 + 4 := by
      have hlog4 : (0 : ℝ) ≤ Real.log (4 : ℝ) :=
        Real.log_nonneg (by norm_num)
      linarith
    linarith
  · linarith

private theorem mangoldtHarmonicSum_eq_prime_add_nonprime (n : ℕ) :
    mangoldtHarmonicSum n =
      primeLogHarmonicSum n + nonprimeMangoldtHarmonicSum n := by
  classical
  unfold mangoldtHarmonicSum primeLogHarmonicSum
    nonprimeMangoldtHarmonicSum
  calc
    (∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
        ∑ d ∈ Ioc 0 n,
          ((if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ) +
            (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hp : d.Prime <;> simp [hp]
    _ = (∑ d ∈ Ioc 0 n,
          (if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ)) +
        ∑ d ∈ Ioc 0 n,
          (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ) := by
      rw [Finset.sum_add_distrib]
    _ = _ := by
      congr 1
      calc
        (∑ d ∈ Ioc 0 n,
            (if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ)) =
            ∑ p ∈ (Ioc 0 n).filter Nat.Prime,
              ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
          simp only [ite_div, zero_div, Finset.sum_filter]
        _ = ∑ p ∈ Nat.primesLE n,
              ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
          apply Finset.sum_congr
          · rw [Nat.primesLE_eq_filter_Icc_one]
            ext p
            simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hp, hpn⟩, hprime⟩
              exact ⟨⟨Nat.succ_le_iff.mpr hp, hpn⟩, hprime⟩
            · rintro ⟨⟨hp, hpn⟩, hprime⟩
              exact ⟨⟨Nat.succ_le_iff.mp hp, hpn⟩, hprime⟩
          · intro p hp
            rfl
        _ = ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime
            (Nat.prime_of_mem_primesLE hp)]

private theorem summable_nonprimeMangoldtTerm :
    Summable fun n : ℕ =>
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  have hcast : ∀ n : ℕ, (n : ZMod 1) = 0 :=
    fun n => Subsingleton.elim _ _
  simpa [ArithmeticFunction.vonMangoldt.residueClass, hcast] using
    (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
      (0 : ZMod 1))

theorem exists_uniform_abs_primeLogHarmonicSum_sub_log :
    ∃ C : ℝ, ∀ n : ℕ,
      |primeLogHarmonicSum n - Real.log n| ≤ C := by
  let f : ℕ → ℝ := fun d =>
    (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)
  refine ⟨Real.log 4 + 4 + ∑' d : ℕ, f d, fun n => ?_⟩
  have hfNonneg (d : ℕ) : 0 ≤ f d := by
    unfold f
    split_ifs <;> positivity
  have hfSummable : Summable f := summable_nonprimeMangoldtTerm
  have hnonprimeNonneg : 0 ≤ nonprimeMangoldtHarmonicSum n := by
    change 0 ≤ ∑ d ∈ Ioc 0 n, f d
    exact Finset.sum_nonneg fun d hd => hfNonneg d
  have hnonprimeLe : nonprimeMangoldtHarmonicSum n ≤ ∑' d : ℕ, f d := by
    change (∑ d ∈ Ioc 0 n, f d) ≤ ∑' d : ℕ, f d
    exact hfSummable.sum_le_tsum (Ioc 0 n) fun d hd => hfNonneg d
  have hsplit := mangoldtHarmonicSum_eq_prime_add_nonprime n
  have heq : primeLogHarmonicSum n - Real.log n =
      (mangoldtHarmonicSum n - Real.log n) -
        nonprimeMangoldtHarmonicSum n := by
    rw [hsplit]
    ring
  rw [heq]
  calc
    |(mangoldtHarmonicSum n - Real.log n) -
        nonprimeMangoldtHarmonicSum n| ≤
        |mangoldtHarmonicSum n - Real.log n| +
          |nonprimeMangoldtHarmonicSum n| := abs_sub _ _
    _ ≤ (Real.log 4 + 4) + (∑' d : ℕ, f d) := by
      apply add_le_add (abs_mangoldtHarmonicSum_sub_log_le n)
      rwa [abs_of_nonneg hnonprimeNonneg]

end BoundedGaps.Maynard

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

open _root_.MeasureTheory _root_.Set
namespace Erdos697.PrimeHarmonic

noncomputable section

/-- The reciprocal-prime sum up to a natural endpoint. -/
def sum (x : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE x, (1 : ℝ) / p

/-- Abel summation converts the logarithmically weighted prime sum into the
ordinary reciprocal-prime sum. -/
theorem sum_eq_primeLogHarmonic_abel {x : ℕ} (hx : 2 ≤ x) :
    sum x =
      BoundedGaps.Maynard.primeLogHarmonicSum x / Real.log (x : ℝ) +
        ∫ t in (2 : ℝ)..(x : ℝ),
          BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
            (t * Real.log t ^ 2) := by
  classical
  let c : ℕ → ℝ := fun n =>
    if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  have hCumulative (m : ℕ) :
      (∑ n ∈ Finset.Icc 0 m, c n) =
        BoundedGaps.Maynard.primeLogHarmonicSum m := by
    unfold BoundedGaps.Maynard.primeLogHarmonicSum
    calc
      (∑ n ∈ Finset.Icc 0 m, c n) =
          ∑ n ∈ (Finset.Icc 0 m).filter Nat.Prime,
            Real.log (n : ℝ) / (n : ℝ) := by
              simp [c, Finset.sum_filter]
      _ = ∑ p ∈ Nat.primesLE m,
            Real.log (p : ℝ) / (p : ℝ) := by
              rw [Nat.primesLE_eq_filter_Icc_zero]
  have hWeighted :
      (∑ n ∈ Finset.Icc 0 x, (Real.log (n : ℝ))⁻¹ * c n) = sum x := by
    unfold sum
    calc
      (∑ n ∈ Finset.Icc 0 x, (Real.log (n : ℝ))⁻¹ * c n) =
          ∑ n ∈ (Finset.Icc 0 x).filter Nat.Prime,
            (1 : ℝ) / n := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro n hn
              by_cases hp : n.Prime
              · have hlog : Real.log (n : ℝ) ≠ 0 := hp.log_ne_zero
                simp [c, hp]
                field_simp
              · simp [c, hp]
      _ = ∑ p ∈ Nat.primesLE x, (1 : ℝ) / p := by
            rw [Nat.primesLE_eq_filter_Icc_zero]
  have hxReal : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hDifferentiable : ∀ t ∈ Set.Icc (2 : ℝ) (x : ℝ),
      DifferentiableAt ℝ (fun u : ℝ => (Real.log u)⁻¹) t := by
    intro t ht
    exact Real.differentiableAt_inv_log (by linarith [ht.1])
      (by linarith [ht.1]) (by linarith [ht.1])
  have hDerivIntegrable : IntegrableOn
      (deriv fun t : ℝ => (Real.log t)⁻¹)
      (Set.Icc (2 : ℝ) (x : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc fun t ht =>
      ContinuousWithinAt.congr ?_
        (fun _ _ => Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (Real.log_ne_zero_of_pos_of_ne_one ?_ ?_)
      · linarith [ht.1]
      · linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hAbel := sum_mul_eq_sub_integral_mul₁ c
    (f := fun t : ℝ => (Real.log t)⁻¹)
    (by norm_num [c]) (by norm_num [c]) (x : ℝ)
    hDifferentiable hDerivIntegrable
  rw [← intervalIntegral.integral_of_le hxReal] at hAbel
  have hIntegral :
      (∫ t in (2 : ℝ)..(x : ℝ),
          deriv (fun u : ℝ => (Real.log u)⁻¹) t *
            ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) =
        -(∫ t in (2 : ℝ)..(x : ℝ),
          BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
            (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have htIcc : t ∈ Set.Icc (2 : ℝ) (x : ℝ) := by
      simpa [Set.uIcc_of_le hxReal] using ht
    change deriv (fun u : ℝ => (Real.log u)⁻¹) t *
        (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) =
      -(BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
        (t * Real.log t ^ 2))
    rw [hCumulative, Real.deriv_inv_log_apply]
    have ht0 : t ≠ 0 := by linarith [htIcc.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [htIcc.1])
        (by linarith [htIcc.1])
    field_simp
  rw [Nat.floor_natCast, hWeighted, hCumulative, hIntegral] at hAbel
  calc
    sum x =
        (Real.log (x : ℝ))⁻¹ *
            BoundedGaps.Maynard.primeLogHarmonicSum x -
          -(∫ t in (2 : ℝ)..(x : ℝ),
            BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
              (t * Real.log t ^ 2)) := hAbel
    _ = BoundedGaps.Maynard.primeLogHarmonicSum x /
          Real.log (x : ℝ) +
        ∫ t in (2 : ℝ)..(x : ℝ),
          BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
            (t * Real.log t ^ 2) := by
      simp only [div_eq_mul_inv]
      ring

private theorem intervalIntegrable_primeLogHarmonic_div
    {x : ℕ} (hx : 2 ≤ x) :
    IntervalIntegrable
      (fun t : ℝ =>
        BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
          (t * Real.log t ^ 2))
      volume (2 : ℝ) (x : ℝ) := by
  classical
  let c : ℕ → ℝ := fun n =>
    if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  have hCumulative (m : ℕ) :
      (∑ n ∈ Finset.Icc 0 m, c n) =
        BoundedGaps.Maynard.primeLogHarmonicSum m := by
    unfold BoundedGaps.Maynard.primeLogHarmonicSum
    calc
      (∑ n ∈ Finset.Icc 0 m, c n) =
          ∑ n ∈ (Finset.Icc 0 m).filter Nat.Prime,
            Real.log (n : ℝ) / (n : ℝ) := by
              simp [c, Finset.sum_filter]
      _ = ∑ p ∈ Nat.primesLE m,
            Real.log (p : ℝ) / (p : ℝ) := by
              rw [Nat.primesLE_eq_filter_Icc_zero]
  have hxReal : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hDerivIntegrable : IntegrableOn
      (deriv fun t : ℝ => (Real.log t)⁻¹)
      (Set.Icc (2 : ℝ) (x : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc fun t ht =>
      ContinuousWithinAt.congr ?_
        (fun _ _ => Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (Real.log_ne_zero_of_pos_of_ne_one ?_ ?_)
      · linarith [ht.1]
      · linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hProductIntegrable : IntegrableOn
      (fun t : ℝ =>
        deriv (fun u : ℝ => (Real.log u)⁻¹) t *
          ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)
      (Set.Icc (2 : ℝ) (x : ℝ)) :=
    integrableOn_mul_sum_Icc c (a := (2 : ℝ)) (b := (x : ℝ))
      (m := 0) (by norm_num) hDerivIntegrable
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxReal]
  apply hProductIntegrable.neg.congr_fun _ measurableSet_Icc
  intro t ht
  change -(deriv (fun u : ℝ => (Real.log u)⁻¹) t *
      (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)) = _
  rw [hCumulative, Real.deriv_inv_log_apply]
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlog : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith [ht.1])
      (by linarith [ht.1])
  field_simp

/-- Mertens' reciprocal-prime theorem with one uniform absolute constant. -/
theorem exists_uniform_abs_sum_sub_log_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x →
      |sum x - Real.log (Real.log (x : ℝ))| ≤ C := by
  obtain ⟨C₀, hC₀⟩ :=
    BoundedGaps.Maynard.exists_uniform_abs_primeLogHarmonicSum_sub_log
  let C : ℝ :=
    |1 - Real.log (Real.log 2)| +
      C₀ / Real.log 2 + (C₀ + Real.log 2) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀nonneg : 0 ≤ C₀ := by
    exact (abs_nonneg
      (BoundedGaps.Maynard.primeLogHarmonicSum 2 - Real.log 2)).trans
        (hC₀ 2)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hCnonneg, ?_⟩
  intro x hx
  have hxReal : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxOne : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos hxOne
  rw [sum_eq_primeLogHarmonic_abel hx]
  let E : ℕ → ℝ := fun n =>
    BoundedGaps.Maynard.primeLogHarmonicSum n - Real.log n
  have hE (n : ℕ) : |E n| ≤ C₀ := hC₀ n
  let B : ℝ := C₀ + Real.log 2
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hsplitEndpoint :
      BoundedGaps.Maynard.primeLogHarmonicSum x /
          Real.log (x : ℝ) =
        1 + E x / Real.log (x : ℝ) := by
    dsimp [E]
    field_simp
    ring
  have hfloorLogError (t : ℝ) (ht : t ∈ Set.Icc (2 : ℝ) (x : ℝ)) :
      |Real.log (⌊t⌋₊ : ℝ) - Real.log t| ≤ Real.log 2 := by
    have hfloorNat : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht.1
    have hfloorPos : (0 : ℝ) < ⌊t⌋₊ := by exact_mod_cast (by omega : 0 < ⌊t⌋₊)
    have htPos : 0 < t := by linarith [ht.1]
    have hfloorLe : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith [ht.1])
    have htLt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have haddLe : (⌊t⌋₊ : ℝ) + 1 ≤ 2 * (⌊t⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊t⌋₊ + 1 ≤ 2 * ⌊t⌋₊ by omega)
    have htLe : t ≤ 2 * (⌊t⌋₊ : ℝ) := (le_of_lt htLt).trans haddLe
    have hlogFloorLe : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
      Real.strictMonoOn_log.monotoneOn
        (by simp only [Set.mem_Ioi]; exact hfloorPos)
        (by simp only [Set.mem_Ioi]; exact htPos) hfloorLe
    have htwoFloorPos : 0 < 2 * (⌊t⌋₊ : ℝ) := mul_pos (by norm_num) hfloorPos
    have hlogTLe : Real.log t ≤ Real.log (2 * (⌊t⌋₊ : ℝ)) :=
      Real.strictMonoOn_log.monotoneOn
        (by simp only [Set.mem_Ioi]; exact htPos)
        (by simp only [Set.mem_Ioi]; exact htwoFloorPos) htLe
    rw [abs_of_nonpos (sub_nonpos.mpr hlogFloorLe)]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hfloorPos.ne'] at hlogTLe
    linarith
  have hFloorNumerator (t : ℝ) (ht : t ∈ Set.Icc (2 : ℝ) (x : ℝ)) :
      |BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ - Real.log t| ≤ B := by
    have htri := abs_sub_le
      (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊)
      (Real.log (⌊t⌋₊ : ℝ)) (Real.log t)
    dsimp [B]
    exact htri.trans (add_le_add (hC₀ ⌊t⌋₊) (hfloorLogError t ht))
  have hMainIntegrable : IntervalIntegrable
      (fun t : ℝ => Real.log t / (t * Real.log t ^ 2))
      volume (2 : ℝ) (x : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    have htIcc : t ∈ Set.Icc (2 : ℝ) (x : ℝ) := by
      simpa [Set.uIcc_of_le hxReal] using ht
    have ht0 : t ≠ 0 := by linarith [htIcc.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [htIcc.1])
        (by linarith [htIcc.1])
    have hden : t * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero ht0 (pow_ne_zero 2 hlog)
    fun_prop
  have hErrorIntegrable : IntervalIntegrable
      (fun t : ℝ =>
        (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
          Real.log t) / (t * Real.log t ^ 2))
      volume (2 : ℝ) (x : ℝ) := by
    convert (intervalIntegrable_primeLogHarmonic_div hx).sub hMainIntegrable using 1
    ext t
    ring
  have hIntegralSplit :
      (∫ t in (2 : ℝ)..(x : ℝ),
        BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ /
          (t * Real.log t ^ 2)) =
      (∫ t in (2 : ℝ)..(x : ℝ),
        (Real.log t) / (t * Real.log t ^ 2)) +
      (∫ t in (2 : ℝ)..(x : ℝ),
        (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
          Real.log t) / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_add hMainIntegrable hErrorIntegrable]
    · apply intervalIntegral.integral_congr
      intro t _
      ring
  have hMainIntegral :
      (∫ t in (2 : ℝ)..(x : ℝ),
        Real.log t / (t * Real.log t ^ 2)) =
      Real.log (Real.log (x : ℝ)) - Real.log (Real.log 2) := by
    calc
      (∫ t in (2 : ℝ)..(x : ℝ),
          Real.log t / (t * Real.log t ^ 2)) =
          ∫ t in (2 : ℝ)..(x : ℝ), t⁻¹ / Real.log t := by
            apply intervalIntegral.integral_congr
            intro t _
            by_cases ht0 : t = 0
            · simp [ht0]
            by_cases hlog : Real.log t = 0
            · simp [hlog]
            field_simp
      _ = Real.log (Real.log (x : ℝ)) - Real.log (Real.log 2) :=
        integral_inv_div_log (a := (2 : ℝ)) (b := (x : ℝ))
          (by norm_num) hxOne
  have hKernelIntegral :
      (∫ t in (2 : ℝ)..(x : ℝ), (t * Real.log t ^ 2)⁻¹) =
        (Real.log 2)⁻¹ - (Real.log (x : ℝ))⁻¹ := by
    calc
      (∫ t in (2 : ℝ)..(x : ℝ), (t * Real.log t ^ 2)⁻¹) =
          ∫ t in (2 : ℝ)..(x : ℝ), t⁻¹ / Real.log t ^ 2 := by
            apply intervalIntegral.integral_congr
            intro t _
            by_cases ht0 : t = 0
            · simp [ht0]
            by_cases hlog : Real.log t = 0
            · simp [hlog]
            field_simp
      _ = (Real.log 2)⁻¹ - (Real.log (x : ℝ))⁻¹ :=
        integral_inv_div_log_sq (a := (2 : ℝ)) (b := (x : ℝ))
          (by norm_num) hxOne
  have hKernelIntegrable : IntervalIntegrable
      (fun t : ℝ => (t * Real.log t ^ 2)⁻¹)
      volume (2 : ℝ) (x : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    have htIcc : t ∈ Set.Icc (2 : ℝ) (x : ℝ) := by
      simpa [Set.uIcc_of_le hxReal] using ht
    have ht0 : t ≠ 0 := by linarith [htIcc.1]
    have hlog : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith [htIcc.1])
        (by linarith [htIcc.1])
    have hden : t * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero ht0 (pow_ne_zero 2 hlog)
    fun_prop
  have hErrorIntegral :
      |∫ t in (2 : ℝ)..(x : ℝ),
        (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
          Real.log t) / (t * Real.log t ^ 2)| ≤ B / Real.log 2 := by
    have hMajorant := hKernelIntegrable.const_mul B
    have hPointwise (t : ℝ) (ht : t ∈ Set.Icc (2 : ℝ) (x : ℝ)) :
        ‖(BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2)‖ ≤
          B * (t * Real.log t ^ 2)⁻¹ := by
      have htOne : 1 < t := by linarith [ht.1]
      have hdenPos : 0 < t * Real.log t ^ 2 :=
        mul_pos (by linarith [ht.1]) (sq_pos_of_pos (Real.log_pos htOne))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hdenPos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hFloorNumerator t ht)
        (inv_nonneg.mpr hdenPos.le)
    calc
      |∫ t in (2 : ℝ)..(x : ℝ),
          (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2)| =
          ‖∫ t in (2 : ℝ)..(x : ℝ),
            (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
              Real.log t) / (t * Real.log t ^ 2)‖ := by
            rw [Real.norm_eq_abs]
      _ ≤ ∫ t in (2 : ℝ)..(x : ℝ),
          ‖(BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hxReal
      _ ≤ ∫ t in (2 : ℝ)..(x : ℝ),
          B * (t * Real.log t ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on hxReal hErrorIntegrable.norm
              hMajorant hPointwise
      _ = B * ((Real.log 2)⁻¹ - (Real.log (x : ℝ))⁻¹) := by
            rw [intervalIntegral.integral_const_mul, hKernelIntegral]
      _ ≤ B / Real.log 2 := by
            have hinvx : 0 ≤ (Real.log (x : ℝ))⁻¹ := inv_nonneg.mpr hlogx.le
            have := mul_le_mul_of_nonneg_left
              (sub_le_self (Real.log 2)⁻¹ hinvx) hBnonneg
            simpa [div_eq_mul_inv] using this
  have hEndpointError : |E x / Real.log (x : ℝ)| ≤ C₀ / Real.log 2 := by
    rw [abs_div, abs_of_pos hlogx]
    apply div_le_div₀ hC₀nonneg (hE x) hlog2
    exact Real.strictMonoOn_log.monotoneOn
      (by simp only [Set.mem_Ioi]; norm_num)
      (by simp only [Set.mem_Ioi]; positivity)
      (by exact_mod_cast hx)
  rw [hsplitEndpoint, hIntegralSplit, hMainIntegral]
  have hrewrite :
      1 + E x / Real.log (x : ℝ) +
          (Real.log (Real.log (x : ℝ)) - Real.log (Real.log 2) +
            (∫ t in (2 : ℝ)..(x : ℝ),
              (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
                Real.log t) / (t * Real.log t ^ 2))) -
          Real.log (Real.log (x : ℝ)) =
        (1 - Real.log (Real.log 2)) +
          E x / Real.log (x : ℝ) +
          (∫ t in (2 : ℝ)..(x : ℝ),
            (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
              Real.log t) / (t * Real.log t ^ 2)) := by ring
  rw [hrewrite]
  calc
    |(1 - Real.log (Real.log 2)) + E x / Real.log (x : ℝ) +
        (∫ t in (2 : ℝ)..(x : ℝ),
          (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2))| ≤
      |1 - Real.log (Real.log 2)| + |E x / Real.log (x : ℝ)| +
        |∫ t in (2 : ℝ)..(x : ℝ),
          (BoundedGaps.Maynard.primeLogHarmonicSum ⌊t⌋₊ -
            Real.log t) / (t * Real.log t ^ 2)| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |1 - Real.log (Real.log 2)| + C₀ / Real.log 2 +
        B / Real.log 2 := by linarith
    _ = C := by rfl

end

end Erdos697.PrimeHarmonic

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

namespace BoundedGaps.Maynard

/-- The complete character kernel comparing the residues of `a` and `n`. -/
noncomputable def characterOrthogonalityKernel (q a n : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    χ (a : ZMod q)⁻¹ * χ (n : ZMod q)

theorem characterOrthogonalityKernel_eq_of_coprime
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    characterOrthogonalityKernel q a n =
      if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0 := by
  unfold characterOrthogonalityKernel
  have hunit : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ha
  simpa using
    (DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (n : ZMod q))

end BoundedGaps.Maynard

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

namespace BoundedGaps.Maynard

noncomputable section

abbrev primitiveCharacters (d : ℕ) :=
  {ψ : DirichletCharacter ℂ d // ψ.IsPrimitive}

abbrev charactersOfConductor (q d : ℕ) :=
  {χ : DirichletCharacter ℂ q // χ.conductor = d}

noncomputable instance primitiveCharactersFintype (d : ℕ) :
    Fintype (primitiveCharacters d) := Fintype.ofFinite _

noncomputable instance charactersOfConductorFintype (q d : ℕ) :
    Fintype (charactersOfConductor q d) := Fintype.ofFinite _

noncomputable def primitiveCharactersEquivConductorFiber
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    primitiveCharacters d ≃ charactersOfConductor q d := by
  letI : NeZero q := ⟨by omega⟩
  let f : primitiveCharacters d → charactersOfConductor q d := fun ψ ↦
    ⟨DirichletCharacter.changeLevel hd ψ.1, by
      rw [DirichletCharacter.conductor_changeLevel ψ.1 hd]
      exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2⟩
  have hf_injective : Function.Injective f := by
    intro ψ ψ' h
    apply Subtype.ext
    apply DirichletCharacter.changeLevel_injective hd
    exact congrArg Subtype.val h
  have hf_surjective : Function.Surjective f := by
    intro χ
    rcases χ with ⟨χ, hχ⟩
    subst d
    refine ⟨⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, ?_⟩
    apply Subtype.ext
    exact χ.changeLevel_primitiveCharacter
  exact Equiv.ofBijective f ⟨hf_injective, hf_surjective⟩

theorem sum_characters_of_conductor_eq_sum_primitive
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : charactersOfConductor q d, F χ.1) =
      ∑ ψ : primitiveCharacters d,
        F (DirichletCharacter.changeLevel hd ψ.1) := by
  letI : NeZero q := ⟨by omega⟩
  apply Fintype.sum_equiv (primitiveCharactersEquivConductorFiber hq hd).symm
      (fun χ : charactersOfConductor q d ↦ F χ.1)
      (fun ψ : primitiveCharacters d ↦
        F (DirichletCharacter.changeLevel hd ψ.1))
  intro χ
  have hχ := (primitiveCharactersEquivConductorFiber hq hd).apply_symm_apply χ
  exact (congrArg (fun z : charactersOfConductor q d ↦ F z.1) hχ).symm

end

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CenteredPrimitiveMaxima.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Centered primitive-character endpoint maxima

This file lifts the centered character estimate on Akbary--Hambrook2013v2,
Section 7, pp. 24--25, to the natural endpoint maximum and then partitions the
inducing primitive characters by conductor. The outer modulus reindex and
reciprocal-totient estimate are deliberately separate.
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

namespace BoundedGaps.Maynard

noncomputable section

/-- Positive ordered factor pairs whose product is at most `Q`.

The first coordinate is the future primitive conductor and the second is its
positive multiplier. -/
def positiveFactorPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Q ×ˢ Finset.Ioc 0 Q).filter
    (fun p ↦ p.1 * p.2 ≤ Q)

/-- Regroup a first-coordinate-filtered positive factor-pair sum by its first
coordinate and the exact positive multiplier range. -/
theorem sum_positiveFactorPairs_filter_fst_eq_sum_multipliers
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ → M) :
    (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ P p.1),
      f p.1 p.2) =
      ∑ d ∈ Finset.Ioc 0 Q with P d,
        ∑ k ∈ Finset.Ioc 0 (Q / d), f d k := by
  let S : Finset (ℕ × ℕ) :=
    (positiveFactorPairs Q).filter (fun p ↦ P p.1)
  let T : Finset ((d : ℕ) × ℕ) :=
    Finset.sigma ((Finset.Ioc 0 Q).filter P)
      (fun d ↦ Finset.Ioc 0 (Q / d))
  have hbij :
      (∑ p ∈ S, f p.1 p.2) =
        ∑ z ∈ T, f z.1 z.2 := by
    apply Finset.sum_bij (fun p _hp ↦ ⟨p.1, p.2⟩)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpairs, hP⟩
      rcases Finset.mem_filter.mp hpairs with ⟨hprodmem, hprod⟩
      rcases Finset.mem_product.mp hprodmem with ⟨hdmem, hkmem⟩
      have hdpos : 0 < p.1 := (Finset.mem_Ioc.mp hdmem).1
      have hkdiv : p.2 ≤ Q / p.1 := by
        apply (Nat.le_div_iff_mul_le hdpos).2
        simpa [Nat.mul_comm] using hprod
      exact Finset.mem_sigma.mpr ⟨
        Finset.mem_filter.mpr ⟨hdmem, hP⟩,
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hkmem).1, hkdiv⟩⟩
    · intro p _hp p' _hp' heq
      apply Prod.ext
      · exact congrArg Sigma.fst heq
      · exact congrArg Sigma.snd heq
    · intro z hz
      rcases z with ⟨d, k⟩
      rcases Finset.mem_sigma.mp hz with ⟨hdmemP, hkmem⟩
      rcases Finset.mem_filter.mp hdmemP with ⟨hdmem, hP⟩
      have hdpos : 0 < d := (Finset.mem_Ioc.mp hdmem).1
      have hkBounds := Finset.mem_Ioc.mp hkmem
      have hprod : d * k ≤ Q := by
        have h := (Nat.le_div_iff_mul_le hdpos).1 hkBounds.2
        simpa [Nat.mul_comm] using h
      have hkQ : k ≤ Q :=
        hkBounds.2.trans (Nat.div_le_self Q d)
      have hpairs : (d, k) ∈ positiveFactorPairs Q := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_product.mpr ⟨hdmem,
          Finset.mem_Ioc.mpr ⟨hkBounds.1, hkQ⟩⟩, hprod⟩
      exact ⟨(d, k), Finset.mem_filter.mpr ⟨hpairs, hP⟩, rfl⟩
    · intro p _hp
      rfl
  have hsum := Finset.sum_sigma'
    ((Finset.Ioc 0 Q).filter P)
    (fun d ↦ Finset.Ioc 0 (Q / d)) (fun d k ↦ f d k)
  simpa [S, T] using hbij.trans hsum.symm

end

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/WeightedConductorReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Exact weighted conductor reindex

This file formalizes the exact weighted index change on
Akbary--Hambrook2013v2, Section 7, p. 25. It retains the product roughness
condition and the reciprocal totient of the full modulus. The subsequent
domain enlargement and reciprocal-totient estimate are deliberately separate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CenteredProgressionCorrection.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Global-Chebyshev-centered progression correction

This file names the source-order endpoint/residue discrepancy in
Akbary--Hambrook's equation (1.2), applies SEM-420 at each modulus, and sums
the elementary squared-log correction over rough moduli.

Source: `AkbaryHambrook2013v2`, Section 7, printed p. 24. Semantic review:
`SEM-462`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/AllModulusConductorSplit.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# All-modulus primitive-conductor split

This file reconstructs the exact finite conductor skeleton behind Vaughan's
weighted progression corollary. It reindexes every positive original modulus
as `q = d * k`, removes only the proved-zero centered conductor-one fiber, and
splits at an arbitrary natural conductor cutoff.

Sources: `Vaughan1980`, p. 113, and `AkbaryHambrook2013v2`, Section 7,
pp. 24--25. Semantic review: `SEM-463`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanPowers.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Power normalizations for the Vaughan primitive mean estimate

This file fixes the real cube- and sixth-root conventions used in the two
parameter choices after Akbary--Hambrook equation (6.15). It also owns the
power polynomial and logarithmic power in the equation-(1.1)-shaped bound.

Source: `AkbaryHambrook2013v2`, Theorem 1.2 and Section 6, printed pp. 23--24.
Semantic review: `SEM-460`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanAbelIntegrals.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Scalar integrals for the Vaughan primitive mean Abel estimate

This file evaluates the polynomial integral in the partial-summation step of
Akbary--Hambrook's proof and records the resulting equation-(1.2) envelope.

Source: `AkbaryHambrook2013v2`, Section 7, printed p. 25. Semantic review:
`SEM-461`.
-/

end

/-! ### Upstream module `BoundedGaps/Arithmetic/SquarefreeReciprocalCoefficient.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Shared squarefree reciprocal-totient coefficient bounds

This file owns the elementary finite arithmetic estimates used by both the
Maynard packet and the Bombieri--Vinogradov packet. Declarations retain the
historical `BoundedGaps.Maynard` namespace for compatibility.
-/

namespace BoundedGaps.Maynard

noncomputable section

theorem squarefree_le_totient_mul_card_divisors
    {n : ℕ} (hn : Squarefree n) :
    n ≤ n.totient * n.divisors.card := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have htot : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn0), one_mul]
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, 2 := by
    rw [Nat.card_divisors hn0]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hn
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  calc
    n = ∏ p ∈ n.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hn).symm
    _ ≤ ∏ p ∈ n.primeFactors, ((p - 1) * 2) := by
      refine Finset.prod_le_prod (fun p hp => Nat.zero_le _) ?_
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = (∏ p ∈ n.primeFactors, (p - 1)) *
        ∏ p ∈ n.primeFactors, 2 := by
      rw [Finset.prod_mul_distrib]
    _ = n.totient * n.divisors.card := by rw [htot, hcard]

theorem inv_totient_le_card_divisors_div
    {n : ℕ} (hn : Squarefree n) :
    (Nat.totient n : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / n := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  have hφpos : 0 < n.totient := Nat.totient_pos.mpr hnpos
  have hnat := squarefree_le_totient_mul_card_divisors hn
  have hreal : (n : ℝ) ≤ (n.totient : ℝ) * n.divisors.card := by
    exact_mod_cast hnat
  rw [inv_eq_one_div]
  rw [div_le_div_iff₀ (by exact_mod_cast hφpos) (by exact_mod_cast hnpos)]
  simpa [mul_comm] using hreal

end

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Arithmetic/ReciprocalTotientPrefix.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Full reciprocal-totient prefixes

This file proves the elementary full reciprocal-totient prefix bound used in
Akbary--Hambrook2013v2, Section 7, p. 25. Squarefreeness belongs only to the
divisor coefficient in the convolution; the target prefix includes every
positive natural number. The explicit constant `4` is a proved replacement
for the sharper Euler-product constant used in the source.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ProductRoughnessRelaxation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Product-roughness relaxation

This file isolates the first inequality after the exact conductor reindex on
Akbary--Hambrook2013v2, Section 7, p. 25. It enlarges the product roughness
support to rough conductors and then regroups the finite pair sum by conductor.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ReciprocalTotientComparison.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Reciprocal-totient comparison

This file applies totient supermultiplicativity to the exact multiplier range
from Akbary--Hambrook2013v2, Section 7, p. 25. The reciprocal-totient prefix
estimate, its explicit constant, and the later logarithmic bounds are separate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ReciprocalTotientPrefix.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A logarithmic reciprocal-totient prefix bound

The independently proved constant-four prefix estimate is applied at the
exact natural multiplier cutoff from the conductor reindex. The later
square-root enlargement in Akbary--Hambrook, Section 7, p. 25, remains a
separate step.
-/

end
end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SquareRootLogRange.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Square-root logarithmic range bridge

This file formalizes the last logarithmic inequality in the reciprocal-
totient chain on Akbary--Hambrook2013v2, Section 7, p. 25. SEM-424's
independently proved constant `4` gives the factor `5 * log x`. The following
source step from centered to raw primitive sums remains separate.
-/

end
end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RawPrimitiveMaxima.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Raw primitive-character endpoint maxima

This file formalizes the centered-to-raw replacement on
Akbary--Hambrook2013v2, Section 7, p. 25. The replacement is made only on the
rough primitive-conductor side of SEM-425; the original all-character sum
remains centered.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RawPrimitiveMeanNormalization.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Raw primitive mean normalization

This file formalizes the finite reduction immediately before partial
summation on Akbary--Hambrook2013v2, Section 7, p. 25. It enlarges rough
conductors to the interval above `Q1` and rewrites the raw summand as `S(q)/q`.
The continuous Abel identity remains separate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/RawPrimitiveAbelSummation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Raw primitive Abel summation

This file formalizes the continuous partial-summation identity on
Akbary--Hambrook2013v2, Section 7, p. 25. It retains both real boundary terms
and stops before the source applies its primitive-character mean-value bound.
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

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanSecondTermTrivial.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's second-term level-one bound

This file formalizes the corrected level-one branch immediately before
`AkbaryHambrook2013v2`, equation (6.10). The source's intermediate strict
harmonic estimate is replaced by the valid non-strict estimate.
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

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFirstTermBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's first-term bound

This file proves the natural-endpoint version of Akbary--Hambrook2013v2,
equation (6.7). The final bound uses Mathlib's verified Chebyshev constant
`log 4 + 4`, not the source's sharper constant `A_0`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanSecondTermAggregate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's second-term aggregate bound

This file isolates the level-one contribution and combines it with the
primitive Polya--Vinogradov estimate to prove the natural-cutoff version of
Akbary--Hambrook2013v2, equation (6.10).
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanThirdCoefficient.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's third-term coefficient bound

This file proves the pointwise coefficient estimate in
Akbary--Hambrook2013v2, Section 6, equation (6.11). It contains no aggregate
third-term estimate or large-sieve input.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanThirdTermReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's third-term endpoint reindex

This file formalizes the exact regrouping and small/large split preceding
Akbary--Hambrook2013v2, Section 6, equation (6.11). It contains no character
sum estimate.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanThirdTermSmall.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's small third-term bounds

This file proves the pointwise small-range estimate leading to
Akbary--Hambrook2013v2, Section 6, equation (6.12). The endpoint maximum and
weighted primitive-character aggregate remain in a separate owner.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanThirdTermSmallAggregate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's small third-term aggregate bound

This file combines the level-one and primitive pointwise estimates to prove
the natural-cutoff specialization of Akbary--Hambrook2013v2, equation (6.12).
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CosecantHilbert/Basic.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-- The exact off-diagonal expression in Montgomery--Vaughan Theorem 1,
equation (1.2). Real lifts are retained; only the later separation hypothesis
uses their images in `UnitAddCircle` (SEM-447). -/
noncomputable def cosecantBilinearForm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    u r * star (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! This file contains the finite-dimensional spectral reduction behind
Montgomery--Vaughan (3.1).  The remaining eigenvalue estimate is supplied by
the separately audited pointwise and circle-packing modules (SEM-447).
-/

section EigenbasisBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [DecidableEq ι] in
/-- A Hermitian diagonalization estimate, independent of how its basis was found. -/
lemma norm_inner_apply_le_of_orthonormal_eigenbasis
    (T : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
    (hT : ∀ i, T (b i) = (μ i : ℂ) • b i)
    {C : ℝ} (_hC : 0 ≤ C) (hμ : ∀ i, |μ i| ≤ C) (u : E) :
    ‖inner ℂ u (T u)‖ ≤ C * ‖u‖ ^ 2 := by
  let a : ι → ℂ := fun i => (b.repr u).ofLp i
  have hu : ∑ i, a i • b i = u := b.sum_repr u
  have hTu : T u = ∑ i, ((μ i : ℂ) * a i) • b i := by
    rw [← hu, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, hT]
    simp only [smul_smul]
    ring_nf
  have hinner :
      inner ℂ u (T u) = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
    calc
      inner ℂ u (T u) =
          inner ℂ (∑ i, a i • b i) (∑ i, ((μ i : ℂ) * a i) • b i) := by
            rw [hu, hTu]
      _ = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i hi
        rw [inner_smul_left]
        rw [b.orthonormal.inner_right_fintype]
        rw [Complex.star_def]
  have hnorm : ∑ i, ‖a i‖ ^ 2 = ‖u‖ ^ 2 := by
    change (∑ i, ‖(b.repr u).ofLp i‖ ^ 2) = ‖u‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (b.repr u)]
    rw [b.repr.norm_map]
  rw [hinner]
  calc
    ‖∑ i, star (a i) * ((μ i : ℂ) * a i)‖ ≤
        ∑ i, ‖star (a i) * ((μ i : ℂ) * a i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, C * ‖a i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha : 0 ≤ ‖a i‖ := norm_nonneg _
      nlinarith [hμ i]
    _ = C * ∑ i, ‖a i‖ ^ 2 := by rw [Finset.mul_sum]
    _ = C * ‖u‖ ^ 2 := by rw [hnorm]

/-! This bridge exposes the exact hypothesis consumed by the later
Montgomery--Vaughan cancellation proof, without asserting an analytic bound. -/
end EigenbasisBound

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

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/AdditiveLargeSieve/FiniteDuality.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite complex transpose duality

This file proves the finite squared-`ell2` transpose principle used in
Montgomery--Vaughan's additive large-sieve argument. See SEM-448.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ReducedFractionFrequencies.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Reduced-fraction frequencies on the additive unit circle

This file indexes the reduced fractions with denominator at most `Q`, embeds
them in `ℝ / ℤ`, and proves their exact `Q⁻²` separation. It also identifies
the positive-sign circle character with `ZMod.stdAddChar`. See SEM-444 and
MontgomeryVaughanLargeSieve1973, p. 123.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/AdditiveLargeSieve/ConsecutiveIntervalKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The exact additive-character kernel on a consecutive interval

This file proves the half-phase reciprocal-sine identity used in the proof of
Montgomery--Vaughan's additive large sieve. See SEM-448 and
MontgomeryVaughanLargeSieve1973, equation (2.3).
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/AdditiveLargeSieve/ConsecutiveInterval.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The additive large sieve on a consecutive interval

This file proves the generic Montgomery--Vaughan additive large-sieve
inequality from the exact SEM-448 interval kernel, the coefficient-one
cosecant Hilbert inequality of SEM-447, and finite transpose duality.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/AdditiveLargeSieve/ReducedFractionLargeSieve.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The additive large sieve at reduced fractions

This file specializes the consecutive-interval large sieve to all reduced
fractions with positive denominator at most `Q`. See SEM-448 and
MontgomeryVaughanLargeSieve1973, Theorem 1 and printed p. 123.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/MultiplicativeCharacterParseval.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Parseval on the Dirichlet-character group

This file proves the exact fixed-modulus character Parseval identity used in
the large-sieve reduction. The transform is indexed by unit residue classes,
so distinct natural indices occupying the same residue class are not
incorrectly treated as orthogonal. See SEM-443 and
MontgomeryVaughanLargeSieveDraft2021, Theorem 4.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimitiveCharacterAdditiveReduction.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Reduction of primitive twists to additive sums

This file combines SEM-443 character Parseval with SEM-434's primitive Gauss
identity. It proves the exact fixed-modulus reduction used before the additive
large sieve; no varying-modulus large-sieve estimate is asserted here.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/AdditiveLargeSieve/CharacterLargeSieve.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The primitive-character large sieve

This file composes the reduced-fraction additive large sieve with SEM-443's
fixed-modulus Gauss/Parseval reduction. The resulting theorem is
AkbaryHambrook2013v2, equation (6.1), for a natural consecutive interval.
See SEM-448.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/AdditiveLargeSieve.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The consecutive-interval additive and primitive-character large sieve

This facade exposes Montgomery--Vaughan's coefficient-one additive large
sieve and its Akbary--Hambrook primitive-character specialization. The proof
is split at finite duality, the exact geometric kernel, reduced-fraction
geometry, and fixed-modulus character reduction. See SEM-448.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/BilinearLargeSieve.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The rectangular bilinear character large sieve

This file proves the character-independent rectangular estimate used in the
Cauchy--Schwarz step of AkbaryHambrook2013v2, Lemma 6.1, printed p. 18. The
product cutoff and maximal Perron argument are separate.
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

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/TwoFrequencyPerronKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# A continuous two-frequency Perron kernel

This file pairs the positive and negative halves of the finite Perron
integral and reduces the resulting two frequencies to the sharp finite sine
remainder from `SEM-450`.

Source: `AkbaryHambrook2013v2`, Section 6, p. 17, immediately before
equation (6.3). Semantic review: `SEM-451`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/HalfIntegerPerronKernel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The Perron kernel at a positive half-integer cutoff

This file specializes the continuous two-frequency kernel to a positive
integer phase and a positive half-integer cutoff. It proves the logarithmic
separation and the exact and uniform error terms used after equation (6.3).

Source: `AkbaryHambrook2013v2`, Section 6, p. 17, equation (6.3) and the
following display. Semantic review: `SEM-452`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PerronEnvelope.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The reciprocal envelope for the finite Perron kernel

This file makes the removable value at zero in the source's reciprocal
envelope explicit. The resulting continuous function pointwise dominates the
sine quotient and agrees almost everywhere with the printed expression.

Source: `AkbaryHambrook2013v2`, Section 6, p. 17, after equation (6.3).
Semantic review: `SEM-453`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/FiniteBilinearPerron.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The finite bilinear Perron bridge

This file lifts the half-integer Perron estimate through finite coefficient
sums, factors the logarithmic phases over a positive rectangle, and proves
the fixed-character scalar inequality immediately preceding equation (6.4).
The normalization remains raw: no division by `pi` occurs here.

Source: `AkbaryHambrook2013v2`, Section 6, p. 17, equation (6.3) through the
display before equation (6.4). Semantic review: `SEM-453`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/BilinearProductCutoffMaximum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Bilinear product-cutoff maxima

This file replaces the source's maximum over real product cutoffs by an exact
finite maximum over positive natural cutoffs. It proves both directions of the
real-endpoint bridge and lifts SEM-453's uniform fixed-cutoff estimate to that
maximum.

Source: `AkbaryHambrook2013v2`, Section 6, p. 17, proof of Lemma 6.1 through
the display immediately before equation (6.4). Semantic review: `SEM-454`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/BilinearPerronAggregate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Primitive-character aggregation of the bilinear Perron estimate

This file sums the product-cutoff maximum independently over primitive
characters and positive moduli. It first retains the raw Perron factor `pi`,
then divides by it to prove the exact finite natural form of equation (6.4).

Source: `AkbaryHambrook2013v2`, Section 6, pp. 17--18, equation (6.4).
Semantic review: `SEM-454`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PerronEnvelopeIntegral.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The Perron envelope integral

This file evaluates the continuous reciprocal Perron envelope in the large
regime used by Akbary--Hambrook's optimized truncation.

Source: `AkbaryHambrook2013v2`, Section 6, p. 18, between equations (6.4) and
(6.5). Semantic review: `SEM-455`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/MaximalBilinearLargeSieve.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The maximal bilinear character large sieve

This file applies the rectangular large sieve inside equation (6.4),
evaluates the Perron envelope, and proves the optimized constant in
AkbaryHambrook2013v2, Lemma 6.1 and equation (6.5), printed pp. 17--18.

Semantic review: `SEM-455`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/MaximalBilinearConclusion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The optimized maximal bilinear theorem

This file specializes the preoptimized estimate at the source Perron radius
and exports the sparse and full forms of AkbaryHambrook2013v2, Lemma 6.1,
printed pp. 17--18.

Semantic review: `SEM-455`.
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

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanThirdTermLargeDyadic.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dyadic decomposition of Vaughan's large third term

This file implements the exact dyadic decomposition preceding
Akbary--Hambrook's equation (6.13). The source's false strict count `T' < M`
is not used: each half-open block has ambient span `M` and may contain exactly
`M` integers.

Source: `AkbaryHambrook2013v2`, Section 6, pp. 21--22. Semantic review:
`SEM-456`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanThirdTermLargeEnergy.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Energy bounds for Vaughan's large third term

This file lifts the exact dyadic decomposition of the large third Vaughan term
to per-character endpoint maxima, applies the sparse maximal bilinear large
sieve on every active block, and bounds the resulting third-coefficient
energies.

Source: `AkbaryHambrook2013v2`, Section 6, pp. 21--22, preceding equation
(6.13). Semantic review: `SEM-456`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFourthCoefficient.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The fourth Vaughan coefficient

This file isolates the real-cutoff Mobius divisor coefficient used in
Akbary--Hambrook2013v2, Lemma 3.1(g) and equation (6.14), printed pp. 8 and
23.  Its Granville--Ramare energy estimate is reviewed under `SEM-457`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFourthTermReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's fourth-term endpoint reindex

This file rewrites the fourth Vaughan term as the exact positive factor-pair
sum used before the dyadic decomposition in Akbary--Hambrook2013v2,
Section 6, pp. 22--23. The source's outer minus sign is retained.

Semantic review: `SEM-458`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFourthTermDyadic.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Dyadic decomposition of Vaughan's fourth term

This file implements the exact dyadic decomposition before
Akbary--Hambrook2013v2, equation (6.15). The fixed rectangular `k` support is
filtered by the original product endpoint, and the fourth-term minus sign is
kept outside every complete block.

Source: `AkbaryHambrook2013v2`, Section 6, pp. 22--23. Semantic review:
`SEM-458`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFourthTermEnergy.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Maximal energy bound for Vaughan's fourth term

This file lifts the exact dyadic decomposition of the fourth Vaughan term to
per-character endpoint maxima and applies the sparse maximal bilinear large
sieve to every active block. The minus sign in the source's fourth term is
retained by the dyadic block and disappears only after taking its norm.

Source: `AkbaryHambrook2013v2`, Section 6, pp. 22--23, preceding equation
(6.15). Semantic review: `SEM-458`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFiveTermEndpoint.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Five-term Vaughan endpoint assembly

This file combines the exact twisted Vaughan identity with the corrected split
`-S3 = S3' + S3''` and lifts the resulting norm inequality to the raw
primitive-character endpoint maximum. It contains no weighted character
aggregation or cutoff optimization.

Source: `AkbaryHambrook2013v2`, Section 6, printed pp. 18--23, through the
five-term combination after equation (6.15). Semantic review: `SEM-459`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GranvilleRamareCoprimeMoebius.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
namespace BoundedGaps.Maynard

/-!
`GranvilleRamare1996`, Section 10, Lemma 10.2 (manuscript p. 42).  The proof
below uses the same finite inclusion-exclusion argument as the source.
Instead of first replacing `D` by a product of primes, it takes the product
of all admissible indices; this gives the same divisor incidence relation on
`(0, N]`.
-/
end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GranvilleRamareMoments.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Mobius moments for the Granville--Ramare estimate

This file proves the two Mobius moments in Granville--Ramare1996, Lemma 10.3,
printed p. 42, together with its cumulative square estimate.  The contracts
and the source's corrected internal citations are reviewed in `SEM-457`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GranvilleRamareLcmMain.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The signed lcm term in the Granville--Ramare estimate

This file isolates the signed least-common-multiple main term in
Granville--Ramare1996, Proposition 10.1, printed p. 43.  The gcd quotient
reindex exposes the coprime Mobius harmonic sum from Lemma 10.2; its outer
divisor count is then bounded by the second moment in Lemma 10.3.

Semantic review: `SEM-457`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GranvilleRamarePairMass.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The nonnegative pair mass in the Granville--Ramare estimate

This file proves the error-mass estimate in Granville--Ramare1996,
Proposition 10.1, printed p. 43.  The statement and its role in the final
`4 / 3` constant are reviewed under `SEM-457`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GranvilleRamareProposition.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The Granville--Ramare coefficient estimate

This file proves `GranvilleRamare1996`, Proposition 10.1, manuscript p. 41.
The square is expanded before the interval-count error is bounded, preserving
the cancellation in the signed least-common-multiple main term.  The exact
statement and source comparison are frozen in `SEM-457`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/GranvilleRamarePrefix.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prefix forms of the Granville--Ramare estimate

The dyadic estimate is summed by strong induction without enlarging its
constant.  The final theorem is the coefficient-energy estimate used in
Akbary--Hambrook2013v2, equation (6.14), printed p. 23.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFourthTermMangoldtEnergy.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Von Mangoldt energy for Vaughan's fourth term

This file proves the first coefficient-energy estimate used in
Akbary--Hambrook's treatment of the fourth Vaughan term.  The source-facing
theorem accepts an explicit global Chebyshev majorant.  Its unconditional
specialization uses Mathlib's verified constant `log 4 + 4`.

Source: `AkbaryHambrook2013v2`, Section 6, p. 23, preceding equation (6.15).
Semantic review: `SEM-458`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFourthTermConclusion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's fourth-term block estimate

This file combines the maximal bilinear theorem with the von Mangoldt and
Granville--Ramare coefficient energies on one active dyadic block. It keeps a
generic proved Chebyshev constant, so the exact source constant and Mathlib's
unconditional constant remain visibly distinct.

Source: `AkbaryHambrook2013v2`, Section 6, pp. 22--23, through equation
(6.14). Semantic review: `SEM-458`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFourthTermScales.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Scale count for Vaughan's fourth term

This file proves the dyadic scale count used in Akbary--Hambrook's treatment
of the fourth Vaughan term.  The source logarithm is totalized by taking its
maximum with zero; this is necessary when `V >= 2 * x`.

Source: `AkbaryHambrook2013v2`, Section 6, pp. 22--23. Semantic review:
`SEM-458`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanFourthTermEquation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Equation (6.15) for Vaughan's fourth term

This file performs the dyadic scale summation for the fourth Vaughan term.
It exports a robust all-parameter form with a totalized nonnegative scale
logarithm and the corrected strict source-context form.

Source: `AkbaryHambrook2013v2`, Section 6, printed p. 23, equation (6.15).
Semantic review: `SEM-458`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanThirdTermLargeConclusion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan's large third-term conclusion

This file applies the optimized maximal bilinear large sieve on each active
dyadic block and proves the numerical block estimate used in
AkbaryHambrook2013v2, equation (6.13), with the source corrections recorded
in `SEM-456`.  The final equation is proved in
`VaughanThirdTermLargeEquation.lean`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanThirdTermLargeEquation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Equation (6.13) for Vaughan's large third term

This file performs the finite dyadic summation after the per-block maximal
estimate and exports the non-strict robust form and strict source-context form
of AkbaryHambrook2013v2, equation (6.13).

Semantic review: `SEM-456`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanAssembly.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Vaughan primitive mean assembly

This file combines the five endpoint maxima in Vaughan's decomposition with
their existing numerical estimates. It stops before the piecewise choice of
the cutoff parameters `U` and `V` in Akbary--Hambrook's proof of Theorem 1.2.

Source: `AkbaryHambrook2013v2`, Section 6, printed pp. 18--24. Semantic
review: `SEM-459`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanFactorization.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Factorization of the Vaughan primitive mean majorant

This file factors the five-term majorant from `SEM-459` into the coefficient,
algebraic, and logarithmic scales used immediately after Akbary--Hambrook
equation (6.15). It does not choose the low- or high-range cutoff parameters.

Source: `AkbaryHambrook2013v2`, Section 6, printed pp. 23--24. Semantic
review: `SEM-460`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanAlgebra.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Algebraic cutoff comparisons for the Vaughan primitive mean estimate

This file performs the two parameter substitutions following
Akbary--Hambrook equation (6.15) and compares their algebraic scales with the
power polynomial in equation (1.1).

Source: `AkbaryHambrook2013v2`, Section 6, printed pp. 23--24. Semantic
review: `SEM-460`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanLogOptimization.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Logarithmic optimization for the Vaughan primitive mean estimate

This file bounds the four logarithmic factors in the low- and high-parameter
choices after Akbary--Hambrook equation (6.15). The fourth factor is handled
through the totalized scale logarithm from `SEM-458`.

Source: `AkbaryHambrook2013v2`, Section 6, printed pp. 23--24. Semantic
review: `SEM-460`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanOptimization.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Optimized Vaughan primitive mean majorants

This file combines the independently proved coefficient, algebraic, and
logarithmic comparisons in each of the two parameter regimes following
Akbary--Hambrook equation (6.15).

Source: `AkbaryHambrook2013v2`, Section 6, printed pp. 23--24. Semantic
review: `SEM-460`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanEquationOneOne.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Equation-(1.1)-shaped primitive mean bound

This file applies the two optimized Vaughan parameter regimes to the raw
primitive cumulative mean. It includes the separate levels `Q=0,1` and then
enlarges the natural-floor bound to a continuous real right-hand side for the
later Abel integral.

The result covers only `Q<=sqrt(x)`. Akbary--Hambrook's separate direct
large-sieve argument for larger `Q` is not claimed here.

Source: `AkbaryHambrook2013v2`, Theorem 1.2, equation (1.1), and Section 6,
printed pp. 23--24. Semantic review: `SEM-460`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanAbelEstimate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Abel estimate for the Vaughan primitive mean bound

This file inserts the continuous equation-(1.1) cumulative estimate into the
positive upper-boundary and integral terms of the exact SEM-428 Abel
expression. The negative lower boundary remains visible before it is
discarded using nonnegativity.

Source: `AkbaryHambrook2013v2`, Theorem 1.2 and Section 7, printed p. 25.
Semantic review: `SEM-461`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanConductorConclusion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Conductor conclusion for the Vaughan primitive mean estimate

This file combines the natural-upper Abel estimate with SEM-428's
`5 * log x` conductor reduction. The resulting logarithmic factor is the
equation-(1.2) power `(log x)^(9/2)`.

Source: `AkbaryHambrook2013v2`, Theorem 1.3 and Section 7, printed p. 25.
Semantic review: `SEM-461`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/LargeConductorMassBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Large-conductor all-modulus mass bound

This file estimates the large-inducing-conductor branch of SEM-463. It
regroups the exact positive factor-pair sum, applies the reciprocal-totient
prefix estimate, replaces centered primitive maxima by raw maxima above level
one, and then invokes the audited Vaughan primitive-mean Abel estimate.

Sources: `Vaughan1980`, p. 113, and `AkbaryHambrook2013v2`, Section 7,
pp. 24--25. Semantic review: `SEM-464`.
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

namespace BoundedGaps.Maynard

noncomputable section

private theorem cast_ncard_support_le_finsum
    {α : Type*} (f : α → ℤ) (hf : (Function.support f).Finite)
    (hone : ∀ x ∈ Function.support f, 1 ≤ f x) :
    ((Function.support f).ncard : ℝ) ≤
      ((∑ᶠ x : α, f x : ℤ) : ℝ) := by
  have hInt : ((Function.support f).ncard : ℤ) ≤ ∑ᶠ x : α, f x := by
    rw [Set.ncard_eq_toFinset_card _ hf]
    rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset)]
    · simpa using
        (Finset.card_nsmul_le_sum hf.toFinset f (1 : ℤ)
          (fun x hx => hone x (by simpa using hx)))
    · intro x hx
      simpa using hx
  exact_mod_cast hInt

/-- Distinct support of an analytic divisor on a compact set is bounded by
its complete multiplicity-weighted divisor mass. -/
theorem cast_ncard_support_divisor_le_finsum
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {K : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f K) (hK : IsCompact K) :
    ((MeromorphicOn.divisor f K).support.ncard : ℝ) ≤
      ((∑ᶠ z : 𝕜, MeromorphicOn.divisor f K z : ℤ) : ℝ) := by
  let D : 𝕜 → ℤ := MeromorphicOn.divisor f K
  have hfinite : (Function.support D).Finite := by
    simpa [D] using
      hf.meromorphicOn.divisor_support_finite_of_subset hK Set.Subset.rfl
  have hone : ∀ z ∈ Function.support D, 1 ≤ D z := by
    intro z hz
    have hne : D z ≠ 0 := Function.mem_support.mp hz
    have hnonneg : 0 ≤ D z := by
      exact (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf) z
    omega
  simpa [D] using cast_ncard_support_le_finsum D hfinite hone

end

end BoundedGaps.Maynard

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

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SiegelWalfiszEndpointMaximum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Siegel--Walfisz primitive endpoint maximum

This file upgrades the pointwise nonprincipal character estimate from SEM-564
to the exact primitive centered endpoint maximum used by the small-conductor
Bombieri--Vinogradov branch. Small endpoints use Chebyshev's elementary linear
bound; endpoints above `sqrt x` use SEM-564 with exponent `2 * D`.

Sources: `DavenportMNTCh22SW1980`, printed pp. 132--133;
`AkbaryHambrook2013v2`, Section 7, printed pp. 24--25. Semantic review:
`SEM-565`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SmallConductorMassBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Small-conductor all-modulus mass bound

This file estimates the small-inducing-conductor branch of SEM-463. It
regroups the exact positive factor-pair support, cancels primitive-character
counting against the conductor totient, and applies SEM-424 and SEM-565.

Sources: `Vaughan1980`, p. 113, and `AkbaryHambrook2013v2`, Section 7,
pp. 24--25. The exact `min R Q` support and constant-four conclusion are
project-derived. Semantic review: `SEM-566`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/LogarithmicConductorComposition.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Logarithmic conductor composition

This file chooses the shared primitive-conductor cutoff
`floor ((log x) ^ D)` and composes the exact all-modulus split with the
small-conductor Siegel--Walfisz bound and the large-conductor Vaughan Abel
envelope. No asymptotic term is absorbed here.

Sources: `Vaughan1980`, p. 113; `AkbaryHambrook2013v2`, Section 7,
pp. 24--25; and `DavenportMNTCh22SW1980`, pp. 132--133. The named cutoff and
three-term composition are project-derived. Semantic review: `SEM-567`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanPrimitiveMeanProgressionConclusion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Rough-modulus weighted equation (1.2)

This file composes the coefficient-one elementary progression correction with
SEM-461's centered inducing-character estimate. The resulting constant is the
transparent project replacement `1 + 5 * C(A)`.

Source: `AkbaryHambrook2013v2`, Theorem 1.3 and Section 7, printed pp. 3 and
24--25. Semantic review: `SEM-462`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/ElementaryCorrectionAbsorption.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Elementary correction absorption

This file absorbs SEM-567's finite squared-logarithmic correction into one
copy of the same Vaughan Abel envelope that controls the large-conductor
branch. The resulting coefficient is the existing transparent
equation-(1.2) constant.

Sources: `Vaughan1980`, p. 113, and `AkbaryHambrook2013v2`, Theorem 1.3 and
Section 7, pp. 3 and 24--25. The finite two-term composition is
project-derived. Semantic review: `SEM-568`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanAbelLogSaving.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Logarithmic saving for the Vaughan Abel term

This file bounds SEM-461's four-term Abel envelope at the common cutoff
`floor ((log x) ^ (A + 5))`. It treats only SEM-568's large Abel term; the
small Siegel--Walfisz term and the below-cutoff modulus range remain separate.

Sources: `AkbaryHambrook2013v2`, Theorem 1.3 and Section 7, printed pp. 3 and
24--25, and `Vaughan1980`, p. 113. The constant-40 natural-floor corollary is
project-derived. Semantic review: `SEM-569`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/VaughanAbelLogSavingCoefficient.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Equation-(1.2) coefficient for the Abel-term logarithmic saving

This file multiplies SEM-569's coefficient-free Abel-envelope estimate by the
nonnegative project equation-(1.2) constant. Semantic review: `SEM-569`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/SmallTermLogSaving.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Logarithmic saving for the Siegel--Walfisz small term

This file absorbs SEM-568's exact small exponential term at the common
`floor ((log x) ^ (A + 5))` cutoff, then combines it with SEM-569's Abel-term
saving. The resulting discrepancy estimate remains globally
Chebyshev-centered and conditional on the total cutoff lying above the
conductor split.

Sources: `KoukoulopoulosDistributionPrimesPrelim2022`, Theorem 12.4, printed
pp. 121--122; `AkbaryHambrook2013v2`, Theorem 1.3 and Section 7, printed pp. 3 and
24--25; and `Vaughan1980`, p. 113. The scalar absorption and exact composition
are project-derived. Semantic review: `SEM-570`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/BelowCutoffLogSaving.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Logarithmic saving for every total modulus cutoff

This file closes the range below SEM-570's logarithmic conductor floor. The
floor itself is eventually admissible in the logarithmically reduced
square-root range, and the globally Chebyshev-centered summands are
nonnegative. A sum below the floor can therefore be enlarged to the floor and
bounded by SEM-570 without changing its coefficient.

The centered discrepancy comes from `AkbaryHambrook2013v2`, equation (1.2)
and Section 7, printed pp. 3 and 24--25. The cutoff-range and two-branch
closure are project-derived. Semantic review: `SEM-571`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CenteredPrimePowerRemoval.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Centered prime-power removal

This file passes from the globally Chebyshev-psi-centered progression sum to
the corresponding theta-weighted progression sum. The progression and global
prime-power remainders both lie in the interval from zero to `psi - theta`, so
their centered difference costs one copy of that global remainder rather than
two.

The inclusive progression functions follow `AkbaryHambrook2013v2`, printed
p. 4. The global prime-power estimate is classical; see
`KoukoulopoulosDistributionPrimesPrelim2022`, Exercise 2.7, printed p. 33.
The centered comparison and natural-endpoint maximum are project-derived.
Semantic review: `SEM-572`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CenteredPrimeAbel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Centered prime-counting Abel bridge

This file applies finite Abel summation directly to the signed prime-log
coefficient centered at the global prime count. The negative derivative of
`1 / log` produces the positive integral kernel. This corrects the sign in
the unnumbered partial-summation display on `AkbaryHambrook2013v2`, printed
p. 26. Semantic review: `SEM-573`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/CenteredPrimeCountingComposition.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Centered prime-counting finite composition

This file composes the coefficient-one centered prime-power removal with the
exact centered Abel transfer. Semantic review: `SEM-574`.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/PrimeCountingLogSaving.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Prime-counting logarithmic saving

This file absorbs SEM-574's prime-power envelope using pinned Mathlib's
square-root bound for `Chebyshev.psi - Chebyshev.theta`, then composes the
result with SEM-571's centered logarithmic saving. The first theorem retains
all five spare logarithmic powers; the aggregate theorem spends them only at
the inherited endpoint `x >= 4`.

The surrounding route is compared with `AkbaryHambrook2013v2`, printed pp. 4
and 26, and `Maynard2013v3`, equation `eq:LevelOfDistribution`. The exact
contracts are project-derived. Semantic review: `SEM-575`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697PrimeResidues.lean` -/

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
# Uniform prime residue estimates for Erdős Problem 697

This file extracts a pointwise prime-counting estimate from the audited
aggregate logarithmic-saving theorem in `BoundedGaps`, then supplies the
finite Abel-summation interface used to pass to reciprocal-prime weights.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697Probability.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

end

/-! ### Upstream module `ErdosProblems/Erdos696/SubsetProduct.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
# The subset-product successor lemma (abstract form)

Mirrors §6.1 of `erdos_696_paper.tex`, Lemma 5.1 (paper numbering Lemma 6.1).

**Statement.**  Let `G` be a finite abelian group of order `N`, and let
`g₁, …, g_K` be independent uniform elements of `G`.  Let
`Z = #{∅ ≠ S ⊆ {1,…,K} : ∏_{i ∈ S} g_i = 1_G}`.  Then

* `E[Z] = (2^K - 1) / N`,
* `Var[Z] ≤ E[Z]`,
* `P(Z = 0) ≤ N / (2^K - 1)`.

The variance bound rests on the pairwise-independence assertion:
for distinct nonempty `S, T`, `X_S = ∏_{i ∈ S} g_i` and
`X_T = ∏_{i ∈ T} g_i` are independent, both uniform on `G`.

The abstract statement is given here, with full proof of
`subset_product_main` (mean, second moment, Chebyshev tail bound, plus
the measure-theoretic pairwise-independence step).
-/

namespace Erdos696

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The product `∏_{i ∈ S} f i` of a function `f : Fin K → G` indexed by
a subset `S` of `Fin K`. -/
noncomputable def subsetProd {K : ℕ} (S : Finset (Fin K)) (f : Fin K → G) : G :=
  ∏ i ∈ S, f i

end Erdos696

end

/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697Bernoulli.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

namespace Erdos697.Bernoulli

noncomputable section

/-! ## Odds factorization -/

end

end Erdos697.Bernoulli

end

/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697WeightedSubset.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Weighted subsets and almost-uniform subset products

The Bernoulli law on a finite prime set, conditional on its cardinality,
is the elementary-symmetric law with odds `p / (1-p)`.  This file compares
that law with independent draws from its one-coordinate weighted residue
distribution.  The factorial loss from ordering a subset is kept exactly;
the exponential series then sums all cardinality strata without losing the
sharp `log 2` constant.
-/

namespace Erdos697.WeightedSubset

noncomputable section

/-! ## Pushing product weights through a finite map -/

/-! ## Enumerating a fixed-cardinality subset -/

section Enumeration

variable {I : Type*} [LinearOrder I]

private def enumeration {K : ℕ}
    (x : {S : Finset I // S.card = K} × Equiv.Perm (Fin K)) : Fin K → I :=
  fun j => x.1.1.orderEmbOfFin x.1.2 (x.2 j)

end Enumeration

/-! ## Almost-uniform residue tuples -/

/-! ## The two subset-product events used in the density argument -/

/-! The dual estimate used for the zero-limit direction.  Here a selected
subset is bad when one of its nonempty subproducts lands in a prescribed
finite target set. -/

end

end Erdos697.WeightedSubset

end

/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697PrimeWindow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Prime windows for Erdős Problem 697

This file packages the finite prime set used by the CRT model.  Its three
weights are kept distinct: divisibility probability `1/p`, conditional odds
`1/(p-1)`, and the residue-class odds mass.
-/

namespace Erdos697.PrimeWindow

noncomputable section

def primes (L U : ℕ) : Finset ℕ :=
  (Finset.Ioc L U).filter Nat.Prime

@[simp] theorem mem_primes {L U p : ℕ} :
    p ∈ primes L U ↔ L < p ∧ p ≤ U ∧ p.Prime := by
  simp [primes, and_assoc]

def reciprocalMass (L U : ℕ) : ℝ :=
  ∑ p ∈ primes L U, 1 / (p : ℝ)

def oddsMass (L U : ℕ) : ℝ :=
  ∑ p ∈ primes L U, 1 / ((p : ℝ) - 1)

theorem reciprocalMass_eq_sub (hLU : L ≤ U) :
    Erdos697.PrimeWindow.reciprocalMass L U = PrimeHarmonic.sum U - PrimeHarmonic.sum L := by
  classical
  unfold Erdos697.PrimeWindow.reciprocalMass PrimeHarmonic.sum primes
  have hsplit : Nat.primesLE U = Nat.primesLE L ∪
      (Finset.Ioc L U).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Ioc]
    constructor
    · intro hp
      by_cases hpL : p ≤ L
      · exact Or.inl ⟨hpL, hp.2⟩
      · exact Or.inr ⟨⟨by omega, hp.1⟩, hp.2⟩
    · rintro (hp | hp)
      · exact ⟨hp.1.trans hLU, hp.2⟩
      · exact ⟨hp.1.2, hp.2⟩
  have hdisj : Disjoint (Nat.primesLE L)
      ((Finset.Ioc L U).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro p hpL hpW
    have := (Finset.mem_filter.mp hpW).1
    have hpLE := (Nat.mem_primesLE.mp hpL).1
    simp only [Finset.mem_Ioc] at this
    omega
  rw [hsplit, Finset.sum_union hdisj]
  ring

private theorem sum_Ioc_inv_diff (L U : ℕ) (hL : 1 ≤ L) :
    (∑ n ∈ Finset.Ioc L U,
      (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) ≤ 1 / (L : ℝ) := by
  by_cases hLU : L ≤ U
  · have htel :
        (∑ n ∈ Finset.Ioc L U,
          (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
            1 / (L : ℝ) - 1 / (U : ℝ) := by
      induction U, hLU using Nat.le_induction with
      | base => simp
      | succ U hLU ih =>
          rw [Finset.sum_Ioc_succ_top hLU]
          rw [ih]
          have hUne : (U : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (hL.trans hLU)))
          have hUsucc : ((U + 1 : ℕ) : ℝ) = U + 1 := by norm_num
          rw [hUsucc]
          ring
    rw [htel]
    exact sub_le_self _ (by positivity)
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp

theorem oddsMass_sub_reciprocalMass_le {L U : ℕ} (hL : 1 ≤ L) :
    oddsMass L U - Erdos697.PrimeWindow.reciprocalMass L U ≤ 1 / (L : ℝ) := by
  classical
  unfold oddsMass Erdos697.PrimeWindow.reciprocalMass primes
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ p ∈ (Finset.Ioc L U).filter Nat.Prime,
        (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) ≤
      ∑ n ∈ Finset.Ioc L U,
        (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hnIoc hnnot
      have hn : L < n := (Finset.mem_Ioc.mp hnIoc).1
      have hnreal : (1 : ℝ) < n := by exact_mod_cast hL.trans_lt hn
      have hden : (n : ℝ) * ((n : ℝ) - 1) > 0 := mul_pos (by linarith) (by linarith)
      have hnne : (n : ℝ) ≠ 0 := by linarith
      have hnsubne : (n : ℝ) - 1 ≠ 0 := by linarith
      rw [show 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) =
          1 / ((n : ℝ) * ((n : ℝ) - 1)) by
            field_simp [hnne, hnsubne]
            ring]
      positivity
    _ ≤ 1 / (L : ℝ) := sum_Ioc_inv_diff L U hL

/-- The density cost of allowing a repeated prime above `L`. -/
theorem squareReciprocalMass_le {L U : ℕ} (hL : 1 ≤ L) :
    (∑ p ∈ primes L U, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      1 / (L : ℝ) := by
  calc
    (∑ p ∈ primes L U, (1 : ℝ) / (p : ℝ) ^ 2) ≤
        ∑ p ∈ primes L U,
          (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpprime := (mem_primes.mp hp).2.2
      have hpR : (1 : ℝ) < p := by exact_mod_cast hpprime.one_lt
      rw [show 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) =
          1 / ((p : ℝ) * ((p : ℝ) - 1)) by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < p),
          ne_of_gt (by linarith : (0 : ℝ) < p - 1)]
        ring]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    _ = oddsMass L U - Erdos697.PrimeWindow.reciprocalMass L U := by
      unfold oddsMass Erdos697.PrimeWindow.reciprocalMass
      rw [Finset.sum_sub_distrib]
    _ ≤ 1 / (L : ℝ) := oddsMass_sub_reciprocalMass_le hL

end

end Erdos697.PrimeWindow

end

/-! ### Upstream module `ErdosProblems/Erdos444/PrimeBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Prime harmonic and Euler-product bounds for Erdős Problem 444

This file packages the one-sided consequences of reciprocal-prime Mertens
needed by the large-values argument.  The analytic input is the bounded-error
theorem proved in `Erdos697.PrimeHarmonic`; all window and Euler-product
estimates below are finite consequences of it.
-/

namespace PrimeBounds

noncomputable section

/-- The reciprocal-prime sum up to an inclusive natural cutoff. -/
abbrev primeHarmonic : ℕ → ℝ := Erdos697.PrimeHarmonic.sum

/-- Reciprocal mass of the prime window `(y, x]`. -/
abbrev primeWindowMass : ℕ → ℕ → ℝ := Erdos697.PrimeWindow.reciprocalMass

/-- The inverse Euler product over primes at most `x`. -/
def smallPrimeEulerProduct (x : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE x, (1 - (1 : ℝ) / p)⁻¹

/-- A fixed nonnegative constant for the bounded-error reciprocal-prime
Mertens estimate. -/
def mertensConstant : ℝ :=
  Classical.choose Erdos697.PrimeHarmonic.exists_uniform_abs_sum_sub_log_log

theorem mertensConstant_nonneg : 0 ≤ mertensConstant :=
  (Classical.choose_spec
    Erdos697.PrimeHarmonic.exists_uniform_abs_sum_sub_log_log).1

/-- Uniform bounded-error Mertens estimate, re-exported for the 444
development. -/
theorem abs_primeHarmonic_sub_log_log_le {x : ℕ} (hx : 2 ≤ x) :
    |primeHarmonic x - Real.log (Real.log (x : ℝ))| ≤ mertensConstant :=
  (Classical.choose_spec
    Erdos697.PrimeHarmonic.exists_uniform_abs_sum_sub_log_log).2 x hx

/-- Upper one-sided reciprocal-prime Mertens estimate. -/
theorem primeHarmonic_le_log_log_add {x : ℕ} (hx : 2 ≤ x) :
    primeHarmonic x ≤ Real.log (Real.log (x : ℝ)) + mertensConstant := by
  have h := abs_primeHarmonic_sub_log_log_le hx
  rw [abs_le] at h
  linarith

/-- A prime-window sum is the difference of its two prime-harmonic
prefixes. -/
theorem primeWindowMass_eq_sub {y x : ℕ} (hyx : y ≤ x) :
    primeWindowMass y x = primeHarmonic x - primeHarmonic y :=
  Erdos697.PrimeWindow.reciprocalMass_eq_sub hyx

/-- Coarse window bound used when only the upper cutoff matters. -/
theorem primeWindowMass_le_log_log_add
    {y x : ℕ} (hx : 2 ≤ x) (hyx : y ≤ x) :
    primeWindowMass y x ≤
      Real.log (Real.log (x : ℝ)) + mertensConstant := by
  rw [primeWindowMass_eq_sub hyx]
  have hy0 : 0 ≤ primeHarmonic y := by
    change 0 ≤ ∑ p ∈ Nat.primesLE y, (1 : ℝ) / p
    positivity
  exact (sub_le_self _ hy0).trans (primeHarmonic_le_log_log_add hx)

/-- The quadratic reciprocal correction over primes is uniformly bounded. -/
theorem sum_primesLE_two_div_sq_le (x : ℕ) :
    (∑ p ∈ Nat.primesLE x, (2 : ℝ) / (p : ℝ) ^ 2) ≤ 2 := by
  have h := Erdos697.PrimeWindow.squareReciprocalMass_le
    (L := 1) (U := x) (by norm_num)
  have hsets : Erdos697.PrimeWindow.primes 1 x = Nat.primesLE x := by
    ext p
    simp only [Erdos697.PrimeWindow.mem_primes, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp1, hpx, hp⟩
      exact ⟨hpx, hp⟩
    · rintro ⟨hpx, hp⟩
      exact ⟨hp.one_lt, hpx, hp⟩
  rw [hsets] at h
  have h' :
      (∑ p ∈ Nat.primesLE x, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 := by
    simpa using h
  calc
    (∑ p ∈ Nat.primesLE x, (2 : ℝ) / (p : ℝ) ^ 2) =
        2 * ∑ p ∈ Nat.primesLE x, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = 2 := by norm_num

/-- A sharp enough elementary estimate for a single inverse Euler factor.
The square correction is summable, so the coefficient of `1 / p` remains
one. -/
theorem eulerFactor_le_exp_reciprocal_add_square
    {p : ℕ} (hp : p.Prime) :
    (1 - (1 : ℝ) / p)⁻¹ ≤
      Real.exp ((1 : ℝ) / p + 2 / (p : ℝ) ^ 2) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by positivity
  have hpm1 : (0 : ℝ) < p - 1 := by linarith
  have hfactor :
      (1 - (1 : ℝ) / p)⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp
    ring
  have hcorrection :
      (1 : ℝ) / (p - 1) ≤ 1 / p + 2 / p ^ 2 := by
    rw [div_le_iff₀ hpm1]
    field_simp
    nlinarith
  calc
    (1 - (1 : ℝ) / p)⁻¹ = 1 + 1 / ((p : ℝ) - 1) := hfactor
    _ ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / ((p : ℝ) - 1))
    _ ≤ Real.exp ((1 : ℝ) / p + 2 / (p : ℝ) ^ 2) :=
      Real.exp_monotone hcorrection

/-- Finite Euler-product logarithmic estimate before Mertens is inserted. -/
theorem smallPrimeEulerProduct_le_exp_primeHarmonic_add_two (x : ℕ) :
    smallPrimeEulerProduct x ≤ Real.exp (primeHarmonic x + 2) := by
  calc
    smallPrimeEulerProduct x ≤
        ∏ p ∈ Nat.primesLE x,
          Real.exp ((1 : ℝ) / p + 2 / (p : ℝ) ^ 2) := by
      unfold smallPrimeEulerProduct
      apply Finset.prod_le_prod
      · intro p hp
        have hpPrime := (Nat.mem_primesLE.mp hp).2
        have hpR : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
        have : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
          rw [sub_pos]
          exact (div_lt_one (by positivity)).2 hpR
        positivity
      · intro p hp
        exact eulerFactor_le_exp_reciprocal_add_square
          (Nat.mem_primesLE.mp hp).2
    _ = Real.exp
        (∑ p ∈ Nat.primesLE x,
          ((1 : ℝ) / p + 2 / (p : ℝ) ^ 2)) := by
      rw [← Real.exp_sum]
    _ = Real.exp
        (primeHarmonic x +
          ∑ p ∈ Nat.primesLE x, (2 : ℝ) / (p : ℝ) ^ 2) := by
      congr 1
      rw [Finset.sum_add_distrib]
      rfl
    _ ≤ Real.exp (primeHarmonic x + 2) := by
      apply Real.exp_monotone
      gcongr
      exact sum_primesLE_two_div_sq_le x

/-- Uniform `C * log x` upper bound for the inverse small-prime Euler
product.  The explicit constant is `exp (mertensConstant + 2)`. -/
theorem smallPrimeEulerProduct_le_const_mul_log
    {x : ℕ} (hx : 2 ≤ x) :
    smallPrimeEulerProduct x ≤
      Real.exp (mertensConstant + 2) * Real.log (x : ℝ) := by
  calc
    smallPrimeEulerProduct x ≤
        Real.exp (primeHarmonic x + 2) :=
      smallPrimeEulerProduct_le_exp_primeHarmonic_add_two x
    _ ≤ Real.exp
        (Real.log (Real.log (x : ℝ)) + mertensConstant + 2) := by
      apply Real.exp_monotone
      linarith [primeHarmonic_le_log_log_add hx]
    _ = Real.exp (mertensConstant + 2) * Real.log (x : ℝ) := by
      have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos hx1
      rw [show Real.log (Real.log (x : ℝ)) + mertensConstant + 2 =
          (mertensConstant + 2) + Real.log (Real.log (x : ℝ)) by ring,
        Real.exp_add, Real.exp_log hlogx]

end

end PrimeBounds
end

/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697Smooth.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Smooth reciprocal sums for Erdős 697

The small part of an eligible divisor is supported on primes at most the
lower endpoint.  Its reciprocal sum is dominated by the finite Euler
product, and that product is bounded by the exponential of twice the
reciprocal-prime sum.
-/

namespace Erdos697.Smooth

noncomputable section

/-- Positive `L`-smooth integers in `[1,X]`. -/
def parts (L X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun a => a ∈ (L + 1).smoothNumbers

@[simp] theorem mem_parts {L X a : ℕ} :
    a ∈ parts L X ↔ 1 ≤ a ∧ a ≤ X ∧ a ∈ (L + 1).smoothNumbers := by
  simp [parts, and_assoc]

/-- The reciprocal map, regarded as a completely multiplicative real-valued
function. -/
def reciprocalHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by norm_num
  map_mul' a b := by
    change (((a * b : ℕ) : ℝ))⁻¹ = (a : ℝ)⁻¹ * (b : ℝ)⁻¹
    rw [Nat.cast_mul, mul_inv]

/-- A finite smooth reciprocal sum is bounded by its Euler product. -/
theorem sum_parts_reciprocal_le_euler (L X : ℕ) :
    (∑ a ∈ parts L X, (1 : ℝ) / a) ≤
      ∏ p ∈ (L + 1).primesBelow, (1 - (1 : ℝ) / p)⁻¹ := by
  classical
  let s := parts L X
  let e : {a // a ∈ s} ↪ (L + 1).smoothNumbers :=
    ⟨fun a => ⟨a.1, (mem_parts.mp a.2).2.2⟩, by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun z : (L + 1).smoothNumbers => z.1) h⟩
  let A : Finset ((L + 1).smoothNumbers) := s.attach.map e
  have hprime {p : ℕ} (hp : p.Prime) :
      ‖reciprocalHom p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (inv_nonneg.mpr (by exact_mod_cast hp.pos.le))]
    change (p : ℝ)⁻¹ < 1
    rw [inv_lt_one₀ (by exact_mod_cast hp.pos)]
    exact_mod_cast hp.one_lt
  have heuler :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := reciprocalHom) hprime (L + 1)
  have hfinite :
      (∑ a ∈ A, reciprocalHom a.1) ≤
        ∑' a : (L + 1).smoothNumbers, reciprocalHom a.1 :=
    (Summable.of_norm heuler.1).sum_le_tsum A (fun a _ => by
      change 0 ≤ (a.1 : ℝ)⁻¹
      positivity)
  have hsumA :
      (∑ a ∈ parts L X, (1 : ℝ) / a) =
        ∑ a ∈ A, reciprocalHom a.1 := by
    change (∑ a ∈ s, (1 : ℝ) / a) = _
    rw [← Finset.sum_attach, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a ha
    simp [reciprocalHom, one_div, e]
    rfl
  rw [hsumA]
  exact hfinite.trans_eq (by simpa [reciprocalHom, one_div] using heuler.2.tsum_eq)

end

end Erdos697.Smooth

end

/-! ### Upstream module `ErdosProblems/Erdos697/Erdos697Factorization.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Prime-factor decomposition for the density-zero half of Erdős 697
-/

namespace Erdos697.Factorization

noncomputable section

/-- Factorization supported on primes at most `R`. -/
def smallFactorization (R d : ℕ) : ℕ →₀ ℕ :=
  d.factorization.filter (fun p ↦ p ≤ R)

/-- Factorization supported on primes greater than `R`. -/
def roughFactorization (R d : ℕ) : ℕ →₀ ℕ :=
  d.factorization.filter (fun p ↦ R < p)

def smallPart (R d : ℕ) : ℕ :=
  (smallFactorization R d).prod (fun p e ↦ p ^ e)

def roughPart (R d : ℕ) : ℕ :=
  (roughFactorization R d).prod (fun p e ↦ p ^ e)

/-- Distinct prime factors of `d` above `R`. -/
def roughPrimes (R d : ℕ) : Finset ℕ :=
  d.factorization.support.filter (fun p ↦ R < p)

theorem smallFactorization_le (R d : ℕ) :
    smallFactorization R d ≤ d.factorization := by
  intro p
  simp only [smallFactorization, Finsupp.filter_apply]
  split <;> simp

theorem roughFactorization_le (R d : ℕ) :
    roughFactorization R d ≤ d.factorization := by
  intro p
  simp only [roughFactorization, Finsupp.filter_apply]
  split <;> simp

theorem factorization_smallPart (R d : ℕ) :
    (smallPart R d).factorization = smallFactorization R d :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization
    (smallFactorization_le R d)

theorem factorization_roughPart (R d : ℕ) :
    (roughPart R d).factorization = roughFactorization R d :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization
    (roughFactorization_le R d)

theorem smallPart_mul_roughPart {R d : ℕ} (hd : d ≠ 0) :
    smallPart R d * roughPart R d = d := by
  rw [smallPart, roughPart, smallFactorization, roughFactorization]
  have hsplit := d.factorization.prod_filter_mul_prod_filter_not
    (fun p ↦ p ≤ R) (fun p e ↦ p ^ e)
  simpa only [not_le] using hsplit.trans (Nat.prod_factorization_pow_eq_self hd)

theorem smallPart_pos {R d : ℕ} (hd : 0 < d) : 0 < smallPart R d := by
  have h := smallPart_mul_roughPart (R := R) hd.ne'
  exact pos_of_mul_pos_left (h ▸ hd) (Nat.zero_le _)

theorem roughPart_pos {R d : ℕ} (hd : 0 < d) : 0 < roughPart R d := by
  have h := smallPart_mul_roughPart (R := R) hd.ne'
  exact pos_of_mul_pos_right (h ▸ hd) (Nat.zero_le _)

theorem smallPart_dvd {R d : ℕ} (hd : 0 < d) : smallPart R d ∣ d :=
  ⟨roughPart R d, (smallPart_mul_roughPart hd.ne').symm⟩

theorem roughPart_dvd {R d : ℕ} (hd : 0 < d) : roughPart R d ∣ d :=
  ⟨smallPart R d, by
    rw [Nat.mul_comm]
    exact (smallPart_mul_roughPart hd.ne').symm⟩

theorem smallPart_smooth {R d : ℕ} (hd : 0 < d) :
    smallPart R d ∈ (R + 1).smoothNumbers := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpdvd
  have hpos := hp.factorization_pos_of_dvd (smallPart_pos (R := R) hd).ne' hpdvd
  rw [factorization_smallPart, smallFactorization,
    Finsupp.filter_apply] at hpos
  split at hpos
  · omega
  · simp at hpos

end

end Erdos697.Factorization

end

/-! ### Upstream module `UnitFractions/Definitions.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace UnitFractions

open _root_.Filter _root_.Real _root_.Finset _root_.Nat
noncomputable section
attribute [local instance] Classical.propDecidable

def rec_sum (A : Finset ℕ) : ℚ := A.sum fun n ↦ (1 : ℚ) / n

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

end

end UnitFractions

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

@[simp] theorem Ico_inter_Icc_consecutive {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    (a b c : α) : Finset.Ico a b ∩ Finset.Icc b c = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
  exact (not_lt_of_ge (Finset.mem_Icc.mp hx₂).1) (Finset.mem_Ico.mp hx₁).2

theorem one_le_prod {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R]
    [PosMulMono R] {f : ι → R} {s : Finset ι}
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ (∏ i ∈ s, f i) := by
  simpa using (Finset.one_le_prod (s := s) (f := f) h1)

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

lemma summatory_succ (k n : ℕ) (hk : k ≤ n + 1) :
  summatory a k (n+1) = a (n + 1) + summatory a k n := by
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by exact_mod_cast rfl]
  rw [summatory_nat, summatory_nat]
  have hIcc : Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) := by
    ext i
    simp [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert]
  · intro hmem
    exact Nat.not_succ_le_self n (Finset.mem_Icc.mp hmem).2

lemma summatory_succ_sub {M : Type*} [AddCommGroup M] (a : ℕ → M) (k : ℕ) (n : ℕ)
  (hk : k ≤ n + 1) :
  a (n + 1) = summatory a k (n + 1) - summatory a k n := by
  rw [summatory_succ (a := a) k n hk, add_sub_cancel_right]

lemma abs_summatory_le_sum {M : Type*} [SeminormedAddCommGroup M] (a : ℕ → M)
    {k : ℕ} {x : ℝ} :
  ‖summatory a k x‖ ≤ ∑ i ∈ Finset.Icc k (⌊x⌋₊), ‖a i‖ := by
  simpa [summatory] using
    (norm_sum_le (s := Finset.Icc k (⌊x⌋₊)) (f := fun i => a i))

lemma summatory_const_one {x : ℝ} :
  summatory (fun _ ↦ (1 : ℝ)) 1 x = (⌊x⌋₊ : ℝ) := by
  simp [summatory]

lemma summatory_nonneg' {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M] {a : ℕ → M}
    (k : ℕ) (x : ℝ) (ha : ∀ (i : ℕ), k ≤ i → (i : ℝ) ≤ x → 0 ≤ a i)
    (hk : k ≠ 0) :
  0 ≤ summatory a k x := by
  rw [summatory]
  refine Finset.sum_nonneg ?_
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hi0 : i ≠ 0 := by
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_iff_ne_zero.mpr hk) hi.1)
  exact ha i hi.1 ((Nat.le_floor_iff' hi0).1 hi.2)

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
    Finset.Icc a b = insert a (_root_.Finset.Icc (a + 1) b) := by
  simpa using (Finset.insert_Icc_succ_left_eq_Icc h).symm

@[simp] lemma _root_.Nat.floor_two {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R]
    [IsStrictOrderedRing R] :
  ⌊(2 : R)⌋₊ = 2 := by
  simp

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

lemma prod_of_subset_le_prod_of_one_le {ι N : Type*} [CommSemiring N] [Preorder N]
    [ZeroLEOneClass N] [PosMulMono N]
    {s t : Finset ι} {f : ι → N} (h : t ⊆ s) (hs : ∀ i ∈ t, 0 ≤ f i)
    (hf : ∀ i ∈ s, i ∉ t → 1 ≤ f i) :
  ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  exact Finset.prod_le_prod_of_subset_of_one_le h hs hf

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

lemma indicator_mono {α β : Type*} [Zero β] [Preorder β] {s t : Set α} {f : α → β}
    (h : s ⊆ t) (hf : ∀ x, x ∉ s → x ∈ t → 0 ≤ f x) :
  indicator s f ≤ indicator t f := by
  intro x
  by_cases hs : x ∈ s
  · simp [Set.indicator_of_mem, hs, h hs]
  · by_cases ht : x ∈ t
    · simp [Set.indicator_of_notMem, hs, ht, hf x hs ht]
    · simp [Set.indicator_of_notMem, hs, ht]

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

lemma summable_indicator_iff_subtype {α β : Type*} [TopologicalSpace α] [AddCommMonoid α]
  {s : Set β} (f : β → α) :
  Summable (f ∘ Subtype.val : s → α) ↔ Summable (s.indicator f) := by
  simpa [Function.comp_def] using (summable_subtype_iff_indicator (s := s) (f := f))

lemma is_unit_of_is_unit_pow {α : Type*} [CommMonoid α] {a : α} :
  ∀ n, n ≠ 0 → (IsUnit (a ^ n) ↔ IsUnit a) := by
  intro n
  induction n with
  | zero =>
      intro h
      exact (h rfl).elim
  | succ n ih =>
      cases n with
      | zero =>
          intro _
          simp
      | succ n =>
          intro _
          rw [pow_succ, IsUnit.mul_iff, ih (Nat.succ_ne_zero _), and_self]

lemma is_prime_pow_and_not_prime_iff {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α]
    (x : α) :
  IsPrimePow x ∧ ¬ Prime x ↔ (∃ p k, Prime p ∧ 1 < k ∧ p ^ k = x) := by
  constructor
  · rintro ⟨⟨p, k, hp, hk, rfl⟩, hx⟩
    refine ⟨p, k, hp, ?_, rfl⟩
    rw [← Nat.succ_le_iff] at hk
    exact lt_of_le_of_ne hk fun h => hx (h ▸ by simpa using hp)
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hk0 : k ≠ 0 := by omega
    refine ⟨IsPrimePow.pow hp.isPrimePow hk0, fun hx => ?_⟩
    have hpow : p ^ k = p * p ^ (k - 1) := by
      rw [show k = (k - 1) + 1 by omega, pow_add]
      simp [pow_one, mul_comm]
    have hu : IsUnit (p ^ (k - 1)) :=
      (hx.irreducible.isUnit_or_isUnit hpow).resolve_left hp.not_isUnit
    exact hp.not_isUnit <| (is_unit_of_is_unit_pow (a := p) (k - 1) (by omega)).mp hu

lemma cobounded_of_frequently {α : Type*} [ConditionallyCompleteLattice α]
  {f : Filter α} (c : α) (hc : ∃ᶠ x in f, c ≤ x) :
  Filter.IsCobounded (· ≤ ·) f := by
  refine ⟨c, ?_⟩
  intro d hd
  obtain ⟨x, hxc, hxd⟩ := (hc.and_eventually hd).exists
  exact hxc.trans hxd

end
end

/-! ### Upstream module `UnitFractions/AuxiliaryLemmas.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
namespace UnitFractions

open scoped ArithmeticFunction.omega ArithmeticFunction.Omega BigOperators Nat.Prime _root_.Topology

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

theorem my_function_aux {n : ℕ} :
    (((Nat.factorization n).sum fun p k ↦ ({p ^ k} : Multiset ℕ)) : Multiset ℕ).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [Finsupp.sum, Multiset.count_sum']
  simp only [Multiset.count_singleton]
  rw [← Finset.card_filter]
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  simp only [Finset.mem_filter] at ha hb
  have hpa : Nat.Prime a := Nat.prime_of_mem_primeFactors <| by
    simpa [Nat.support_factorization] using ha.1
  have hpb : Nat.Prime b := Nat.prime_of_mem_primeFactors <| by
    simpa [Nat.support_factorization] using hb.1
  apply eq_of_prime_pow_eq (Nat.prime_iff.mp hpa) (Nat.prime_iff.mp hpb)
  · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha.1)
  · exact ha.2.symm.trans hb.2

def my_function (n : ℕ) : Finset ℕ :=
  ((((Nat.factorization n).sum fun p k ↦ ({p ^ k} : Multiset ℕ)) : Multiset ℕ).toFinset)

theorem card_my_function {n : ℕ} : (my_function n).card = ω n := by
  calc
    (my_function n).card =
        (((Nat.factorization n).sum fun p k ↦ ({p ^ k} : Multiset ℕ)) : Multiset ℕ).card := by
          exact Multiset.toFinset_card_of_nodup my_function_aux
    _ = n.factorization.support.card := by
      rw [Finsupp.sum, Multiset.card_sum]
      simp
    _ = n.primeFactors.card := by rw [Nat.support_factorization]
    _ = ω n := by
      rw [ArithmeticFunction.cardDistinctFactors_apply]
      exact Multiset.card_toFinset (m := (n.primeFactorsList : Multiset ℕ))

theorem prod_my_function {n : ℕ} (hn : n ≠ 0) :
    (my_function n).prod id = n := by
  rw [← Finset.prod_val, my_function, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr my_function_aux,
    Finsupp.sum, Multiset.prod_sum]
  simp only [Multiset.prod_singleton]
  exact Nat.prod_factorization_pow_eq_self hn

theorem my_function_injective {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    my_function n = my_function m → n = m := by
  intro h
  rw [← prod_my_function hn, h, prod_my_function hm]

theorem rec_sum_le_prod_sum_aux {A : Finset ℕ} (t : ℕ) (hA : 0 ∉ A) :
    (A.filter (fun n : ℕ ↦ ω n = t)).sum (fun i ↦ (1 : ℝ) / i) ≤
      ((ppowers_in_set A).powersetCard t).sum fun x ↦ x.prod (fun n ↦ (1 : ℝ) / n) := by
  have hsubset :
      (A.filter fun n : ℕ ↦ ω n = t).image my_function ⊆ (ppowers_in_set A).powersetCard t := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨n, hn, rfl⟩
    rw [Finset.mem_powersetCard]
    constructor
    · intro m hm
      simp only [my_function, Multiset.mem_toFinset, Finsupp.sum, Multiset.mem_sum,
        Multiset.mem_singleton] at hm
      rcases hm with ⟨a, ha, rfl⟩
      rw [mem_ppowers_in_set']
      · exact ⟨n, (Finset.mem_filter.mp hn).1, rfl⟩
      · exact Nat.prime_of_mem_primeFactors <| by simpa [Nat.support_factorization] using ha
      · exact Finsupp.mem_support_iff.mp ha
    · exact (card_my_function (n := n)).trans ((Finset.mem_filter.mp hn).2)
  have himage :
      (A.filter (fun n : ℕ ↦ ω n = t)).sum (fun i ↦ (1 : ℝ) / i) =
        ((A.filter fun n : ℕ ↦ ω n = t).image my_function).sum
          (fun x ↦ x.prod (fun n ↦ (1 : ℝ) / n)) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl ?_
      intro x hx
      simp only [one_div]
      rw [Finset.prod_inv_distrib, ← Nat.cast_prod]
      exact (congrArg (fun z : ℕ => ((z : ℝ) : ℝ)⁻¹)
        (prod_my_function (ne_of_mem_of_not_mem (Finset.mem_filter.mp hx).1 hA))).symm
    · intro x hx y hy hxy
      exact my_function_injective (ne_of_mem_of_not_mem (Finset.mem_filter.mp hx).1 hA)
        (ne_of_mem_of_not_mem (Finset.mem_filter.mp hy).1 hA) hxy
  rw [himage]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
  intro i _ _
  refine Finset.prod_nonneg ?_
  intro j _
  rw [one_div]
  exact inv_nonneg.mpr (by positivity : 0 ≤ (j : ℝ))

theorem rec_sum_le_prod_sum {A : Finset ℕ} (hA₀ : 0 ∉ A) {I : Finset ℕ}
    (hI : ∀ n ∈ A, ω n ∈ I) :
    (rec_sum A : ℝ) ≤
      I.sum (fun t ↦ ((ppowers_in_set A).sum fun q ↦ (1 / q : ℝ)) ^ t / Nat.factorial t) := by
  classical
  let w : ℕ → ℝ := fun q ↦ (1 : ℝ) / q
  have hpowcard :
      ∀ s : Finset ℕ, ∀ t : ℕ,
        (s.powersetCard t).sum (fun x ↦ x.prod w) ≤ (s.sum w) ^ t / Nat.factorial t := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro t
      cases t with
      | zero =>
          simp [w, Finset.powersetCard_zero]
      | succ t =>
          rw [Finset.powersetCard_eq_empty.mpr (Nat.succ_pos t)]
          simp [w]
    · intro a s ha hs t
      cases t with
      | zero =>
          simp [w, ha, Finset.powersetCard_zero]
      | succ t =>
          have hdisj :
              Disjoint (s.powersetCard t.succ) ((s.powersetCard t).image (insert a)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
            have hxsub : insert a y ⊆ s := (Finset.mem_powersetCard.mp hx1).1
            exact ha (hxsub (by simp))
          have hy_not : ∀ y ∈ s.powersetCard t, a ∉ y := by
            intro y hy hay
            exact ha ((Finset.mem_powersetCard.mp hy).1 hay)
          rw [Finset.powersetCard_succ_insert ha t, Finset.sum_union hdisj, Finset.sum_image]
          swap
          · intro y hy z hz h
            apply Finset.ext
            intro b
            by_cases hb : b = a
            · subst hb
              simp [hy_not y hy, hy_not z hz]
            · have hmem := congrArg (fun s : Finset ℕ => b ∈ s) h
              simpa [hb] using hmem
          have hins :
              ∑ y ∈ s.powersetCard t, (insert a y).prod w =
                w a * ∑ y ∈ s.powersetCard t, y.prod w := by
            calc
              ∑ y ∈ s.powersetCard t, (insert a y).prod w =
                  ∑ y ∈ s.powersetCard t, w a * y.prod w := by
                    refine Finset.sum_congr rfl ?_
                    intro y hy
                    rw [Finset.prod_insert (hy_not y hy)]
              _ = w a * ∑ y ∈ s.powersetCard t, y.prod w := by
                    rw [← Finset.mul_sum]
          have hwa_nonneg : 0 ≤ w a := by
            rw [one_div_nonneg]
            exact_mod_cast Nat.zero_le a
          have hs_nonneg : 0 ≤ s.sum w := by
            refine Finset.sum_nonneg ?_
            intro i hi
            rw [one_div_nonneg]
            exact_mod_cast Nat.zero_le i
          rw [hins]
          have hmain :
              (s.powersetCard t.succ).sum (fun x ↦ x.prod w) +
                  w a * ∑ x ∈ s.powersetCard t, x.prod w ≤
                (s.sum w) ^ t.succ / Nat.factorial t.succ +
                  w a * ((s.sum w) ^ t / Nat.factorial t) := by
            exact add_le_add (hs t.succ) (mul_le_mul_of_nonneg_left (hs t) hwa_nonneg)
          refine le_trans hmain ?_
          have hbinom :
              (s.sum w) ^ t.succ + (t.succ : ℝ) * w a * (s.sum w) ^ t ≤
                (s.sum w + w a) ^ t.succ := by
            by_cases hsum : s.sum w = 0
            · rw [hsum]
              cases t with
              | zero => simp
              | succ t => simp [hwa_nonneg]
            · have hsum0 : 0 < s.sum w := lt_of_le_of_ne hs_nonneg (by simpa [eq_comm] using hsum)
              have hratio :
                  -2 ≤ w a / s.sum w := by
                have hratio0 : 0 ≤ w a / s.sum w := div_nonneg hwa_nonneg hs_nonneg
                linarith
              have hpow :
                  (s.sum w) ^ t.succ * (1 + (t.succ : ℝ) * (w a / s.sum w)) ≤
                    (s.sum w) ^ t.succ * (1 + w a / s.sum w) ^ t.succ := by
                exact
                  mul_le_mul_of_nonneg_left (one_add_mul_le_pow hratio t.succ)
                    (pow_nonneg hs_nonneg _)
              calc
                (s.sum w) ^ t.succ + (t.succ : ℝ) * w a * (s.sum w) ^ t =
                    (s.sum w) ^ t.succ * (1 + (t.succ : ℝ) * (w a / s.sum w)) := by
                      rw [pow_succ']
                      field_simp [hsum]
                _ ≤ (s.sum w) ^ t.succ * (1 + w a / s.sum w) ^ t.succ := hpow
                _ = (s.sum w * (1 + w a / s.sum w)) ^ t.succ := by rw [mul_pow]
                _ = (s.sum w + w a) ^ t.succ := by
                  congr 1
                  field_simp [hsum]
          have hfact :
              (s.sum w) ^ t.succ / Nat.factorial t.succ + w a * ((s.sum w) ^ t / Nat.factorial t) =
                ((s.sum w) ^ t.succ + (t.succ : ℝ) * w a * (s.sum w) ^ t) /
                  Nat.factorial t.succ := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [show (Nat.factorial t : ℝ) ≠ 0 by positivity]
          rw [hfact]
          have hdiv :
              ((s.sum w) ^ t.succ + (t.succ : ℝ) * w a * (s.sum w) ^ t) / Nat.factorial t.succ ≤
                (s.sum w + w a) ^ t.succ / Nat.factorial t.succ :=
            div_le_div_of_nonneg_right hbinom (by positivity)
          refine hdiv.trans_eq ?_
          simp [Finset.sum_insert, ha, w, add_comm]
  rw [rec_sum]
  push_cast
  have hA : I.biUnion (fun t ↦ A.filter fun n : ℕ ↦ ω n = t) = A := by
    simpa using
      (Finset.biUnion_filter_eq_of_maps_to (s := A) (t := I) (f := fun n : ℕ ↦ ω n) hI)
  nth_rewrite 1 [← hA]
  refine le_trans (sum_bUnion_le_sum_of_nonneg ?_) ?_
  · intro n hn
    rw [one_div_nonneg]
    exact_mod_cast Nat.zero_le n
  refine Finset.sum_le_sum ?_
  intro t ht
  refine le_trans (rec_sum_le_prod_sum_aux t hA₀) ?_
  simpa [w] using hpowcard (ppowers_in_set A) t

end

end UnitFractions

end

/-! ### Upstream module `UnitFractions/Fourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

lemma ppowers_in_set_le {N : ℕ} {A : Finset ℕ} (hA' : ∀ n : ℕ, n ∈ A → n ≤ N) :
    ∀ q ∈ ppowers_in_set A, 1 ≤ q ∧ q ≤ N := by
  intro q hq
  rcases Finset.mem_biUnion.mp hq with ⟨n, hnA, hq⟩
  rw [Finset.mem_filter, Nat.mem_divisors] at hq
  rcases hq with ⟨⟨hqdiv, hn0⟩, hpp, _⟩
  constructor
  · exact hpp.one_lt.le
  · exact (Nat.le_of_dvd hn0.bot_lt hqdiv).trans (hA' n hnA)

lemma count_multiples {m n : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc 1 n).filter fun k => m ∣ k).card = n / m := by
  have hcard : (Finset.Icc 1 (n / m)).card = n / m := by
    simp [Nat.card_Icc]
  rw [← hcard]
  refine (Finset.card_bij (fun i _ => i * m) ?_ ?_ ?_).symm
  · intro i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ?_, dvd_mul_left _ _⟩
    constructor
    · exact one_le_mul (Finset.mem_Icc.1 hi).1 hm
    · exact (Nat.le_div_iff_mul_le (lt_of_lt_of_le Nat.zero_lt_one hm)).1
        (Finset.mem_Icc.1 hi).2
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_right (lt_of_lt_of_le Nat.zero_lt_one hm)
      (by simpa [Nat.mul_comm] using hij)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxIcc, hxdiv⟩
    rcases Finset.mem_Icc.mp hxIcc with ⟨hx1, hx2⟩
    rcases hxdiv with ⟨z, rfl⟩
    refine ⟨z, Finset.mem_Icc.2 ?_, by simp [Nat.mul_comm]⟩
    constructor
    · exact Nat.succ_le_of_lt <|
        Nat.pos_of_mul_pos_left (lt_of_lt_of_le Nat.zero_lt_one hx1)
    · exact (Nat.le_div_iff_mul_le (lt_of_lt_of_le Nat.zero_lt_one hm)).2
        (by simpa [Nat.mul_comm] using hx2)

end

end UnitFractions

end

/-! ### Upstream module `ErdosProblems/Erdos285/PrimePowers.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

end

/-! ### Upstream module `ErdosProblems/Erdos285/RoughCounts.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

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

/-- Multiples of `q` in `[1,x]`. -/
def multiplesUpTo (x q : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n ↦ q ∣ n

/-- The prime-power Mertens summatory function. -/
def primePowerReciprocalUpTo (x : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 x).filter IsPrimePow, (q : ℝ)⁻¹

@[simp] lemma mem_multiplesUpTo {x q n : ℕ} :
    n ∈ multiplesUpTo x q ↔ 1 ≤ n ∧ n ≤ x ∧ q ∣ n := by
  simp [multiplesUpTo, and_assoc]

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

/-! ## A quantitative logarithmic-cutoff estimate -/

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

end

end Erdos285.RoughCounts

end

/-! ### Upstream module `ErdosProblems/Erdos444/FewPrimeFactors.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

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
# Reciprocal mass of integers with few large prime factors

This file proves the finite smooth--rough estimate used in the large-values
argument for Erdős Problem 444.  An integer is split into its part supported
on primes at most `y` and its complementary rough part.  The reciprocal mass
of all possible smooth parts is bounded by a finite Euler product.  Rough
parts with fewer than `t` distinct prime factors are bounded by the first
`t` terms of the exponential series, using exact prime-power parts.

The main estimate is deliberately finite and has no asymptotic hypotheses.
-/

open scoped ArithmeticFunction.omega BigOperators

section

open Erdos285.RoughCounts
open Erdos697.Factorization

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Positive members of `A` at most `X` having fewer than `t` distinct
prime factors greater than `y`. -/
def fewRoughFactorsUpTo (A : Set ℕ) (X y t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun n ↦ n ∈ A ∧ (roughPrimes y n).card < t

@[simp] theorem mem_fewRoughFactorsUpTo
    {A : Set ℕ} {X y t n : ℕ} :
    n ∈ fewRoughFactorsUpTo A X y t ↔
      1 ≤ n ∧ n ≤ X ∧ n ∈ A ∧ (roughPrimes y n).card < t := by
  simp [fewRoughFactorsUpTo, and_assoc]

/-- The rough-prime set really counts the distinct prime factors of the
rough part. -/
theorem card_roughPrimes_eq_omega (y n : ℕ) :
    (roughPrimes y n).card = ω (roughPart y n) := by
  calc
    (roughPrimes y n).card =
        (roughPart y n).factorization.support.card := by
      rw [factorization_roughPart]
      simp [roughPrimes, roughFactorization, Finsupp.support_filter]
    _ = (roughPart y n).primeFactors.card := by
      rw [Nat.support_factorization]
    _ = ω (roughPart y n) := by
      rw [ArithmeticFunction.cardDistinctFactors_apply]
      exact Multiset.card_toFinset
        (m := ((roughPart y n).primeFactorsList : Multiset ℕ))

/-- Prime-power reciprocal mass occurring in a finite set is bounded by the
prime-power Mertens prefix at any common upper bound. -/
theorem sum_ppowersInSet_reciprocal_le_primePowerReciprocalUpTo
    {R : Finset ℕ} {X : ℕ} (hRX : ∀ r ∈ R, r ≤ X) :
    (∑ q ∈ UnitFractions.ppowers_in_set R, (1 : ℝ) / q) ≤
      primePowerReciprocalUpTo X := by
  unfold primePowerReciprocalUpTo
  simp only [one_div]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    have hqBounds := UnitFractions.ppowers_in_set_le hRX q hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr hqBounds,
        (UnitFractions.mem_ppowers_in_set.mp hq).1⟩
  · intro q _ _
    positivity

/-- Exact finite rough-part estimate.  This is the exponential-series half
of the smooth--rough decomposition. -/
theorem roughParts_reciprocal_le_truncatedPrimePowerExp
    {B : Finset ℕ} {X y t : ℕ}
    (hBpos : ∀ n ∈ B, 0 < n) (hBX : ∀ n ∈ B, n ≤ X)
    (hBfew : ∀ n ∈ B, (roughPrimes y n).card < t) :
    (∑ r ∈ B.image (roughPart y), (1 : ℝ) / r) ≤
      ∑ j ∈ Finset.range t,
        primePowerReciprocalUpTo X ^ j / (j.factorial : ℝ) := by
  let R : Finset ℕ := B.image (roughPart y)
  have hRpos : ∀ r ∈ R, 0 < r := by
    intro r hr
    obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hr
    exact roughPart_pos (hBpos n hnB)
  have hRX : ∀ r ∈ R, r ≤ X := by
    intro r hr
    obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hr
    exact (Nat.le_of_dvd (hBpos n hnB) (roughPart_dvd (hBpos n hnB))).trans
      (hBX n hnB)
  have hRfew : ∀ r ∈ R, ω r ∈ Finset.range t := by
    intro r hr
    obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range, ← card_roughPrimes_eq_omega]
    exact hBfew n hnB
  have hRzero : 0 ∉ R := by
    intro h0
    exact (hRpos 0 h0).ne' rfl
  let W : ℝ := ∑ q ∈ UnitFractions.ppowers_in_set R, (1 : ℝ) / q
  let H : ℝ := primePowerReciprocalUpTo X
  have hWH : W ≤ H :=
    sum_ppowersInSet_reciprocal_le_primePowerReciprocalUpTo hRX
  have hW0 : 0 ≤ W := by
    dsimp [W]
    positivity
  have hrough := UnitFractions.rec_sum_le_prod_sum hRzero hRfew
  calc
    (∑ r ∈ B.image (roughPart y), (1 : ℝ) / r) =
        (UnitFractions.rec_sum R : ℝ) := by
      simp [R, UnitFractions.rec_sum]
    _ ≤ ∑ j ∈ Finset.range t, W ^ j / (j.factorial : ℝ) := by
      simpa [W] using hrough
    _ ≤ ∑ j ∈ Finset.range t, H ^ j / (j.factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hW0 hWH j) (by positivity)
    _ = ∑ j ∈ Finset.range t,
          primePowerReciprocalUpTo X ^ j / (j.factorial : ℝ) := by
      rfl

/-- Finite few-large-prime reciprocal-mass estimate.

No property of `B` beyond positivity, the common bound `X`, and the
large-prime-factor condition is used.  This generic form lets downstream
arguments apply the estimate to a filtered prefix of an arbitrary set. -/
theorem reciprocalMass_le_smallPrimeEulerProduct_mul_truncatedPrimePowerExp
    {B : Finset ℕ} {X y t : ℕ}
    (hBpos : ∀ n ∈ B, 0 < n) (hBX : ∀ n ∈ B, n ≤ X)
    (hBfew : ∀ n ∈ B, (roughPrimes y n).card < t) :
    (∑ n ∈ B, (1 : ℝ) / n) ≤
      PrimeBounds.smallPrimeEulerProduct y *
        ∑ j ∈ Finset.range t,
          primePowerReciprocalUpTo X ^ j / (j.factorial : ℝ) := by
  let S : Finset ℕ := Erdos697.Smooth.parts y X
  let R : Finset ℕ := B.image (roughPart y)
  let P : Finset (ℕ × ℕ) :=
    B.image fun n ↦ (smallPart y n, roughPart y n)
  have hpairInj : Set.InjOn
      (fun n ↦ (smallPart y n, roughPart y n)) (B : Set ℕ) := by
    intro a ha b hb hab
    have ha0 := (hBpos a ha).ne'
    have hb0 := (hBpos b hb).ne'
    have hprod := congrArg (fun z : ℕ × ℕ ↦ z.1 * z.2) hab
    simpa [smallPart_mul_roughPart ha0, smallPart_mul_roughPart hb0] using hprod
  have hPsub : P ⊆ S.product R := by
    intro z hz
    obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hz
    have hnpos := hBpos n hnB
    have hspos := smallPart_pos (R := y) hnpos
    have hsdvd := smallPart_dvd (R := y) hnpos
    have hsX : smallPart y n ≤ X :=
      (Nat.le_of_dvd hnpos hsdvd).trans (hBX n hnB)
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_image.mpr ⟨n, hnB, rfl⟩⟩
    exact Erdos697.Smooth.mem_parts.mpr
      ⟨hspos, hsX, smallPart_smooth hnpos⟩
  have hsumPairs :
      (∑ n ∈ B, (1 : ℝ) / n) =
        ∑ z ∈ P, ((1 : ℝ) / z.1) * ((1 : ℝ) / z.2) := by
    change (∑ n ∈ B, (1 : ℝ) / n) =
      ∑ z ∈ B.image (fun n ↦ (smallPart y n, roughPart y n)),
        ((1 : ℝ) / z.1) * ((1 : ℝ) / z.2)
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro n hn
      have hnpos := hBpos n hn
      rw [one_div_mul_one_div, ← Nat.cast_mul,
        smallPart_mul_roughPart hnpos.ne']
    · intro a ha b hb hab
      exact hpairInj ha hb hab
  have hnonneg : ∀ z ∈ S.product R,
      z ∉ P → 0 ≤ ((1 : ℝ) / z.1) * ((1 : ℝ) / z.2) := by
    intro z hzP hz
    positivity
  have hrough :
      (∑ r ∈ R, (1 : ℝ) / r) ≤
        ∑ j ∈ Finset.range t,
          primePowerReciprocalUpTo X ^ j / (j.factorial : ℝ) := by
    exact roughParts_reciprocal_le_truncatedPrimePowerExp hBpos hBX hBfew
  have hsmooth :
      (∑ s ∈ S, (1 : ℝ) / s) ≤
        PrimeBounds.smallPrimeEulerProduct y := by
    simpa [S, PrimeBounds.smallPrimeEulerProduct, Nat.primesLE] using
      Erdos697.Smooth.sum_parts_reciprocal_le_euler y X
  calc
    (∑ n ∈ B, (1 : ℝ) / n) =
        ∑ z ∈ P, ((1 : ℝ) / z.1) * ((1 : ℝ) / z.2) := hsumPairs
    _ ≤ ∑ z ∈ S.product R,
          ((1 : ℝ) / z.1) * ((1 : ℝ) / z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPsub hnonneg
    _ = (∑ s ∈ S, (1 : ℝ) / s) *
          (∑ r ∈ R, (1 : ℝ) / r) := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product S R
          (fun z ↦ ((1 : ℝ) / z.1) * ((1 : ℝ) / z.2)),
        Finset.sum_mul]
      congr 1
      funext s
      rw [Finset.mul_sum]
    _ ≤ PrimeBounds.smallPrimeEulerProduct y *
          (∑ j ∈ Finset.range t,
            primePowerReciprocalUpTo X ^ j / (j.factorial : ℝ)) := by
      apply mul_le_mul hsmooth hrough
      · exact Finset.sum_nonneg fun _ _ ↦ by positivity
      · exact (Finset.sum_nonneg fun _ _ ↦ by positivity).trans hsmooth

/-- Set-prefix specialization of the generic finite estimate. -/
theorem fewRoughFactorsUpTo_reciprocalMass_le
    (A : Set ℕ) (X y t : ℕ) :
    (∑ n ∈ fewRoughFactorsUpTo A X y t, (1 : ℝ) / n) ≤
      PrimeBounds.smallPrimeEulerProduct y *
        ∑ j ∈ Finset.range t,
          primePowerReciprocalUpTo X ^ j / (j.factorial : ℝ) := by
  apply reciprocalMass_le_smallPrimeEulerProduct_mul_truncatedPrimePowerExp
  · intro n hn
    exact (mem_fewRoughFactorsUpTo.mp hn).1
  · intro n hn
    exact (mem_fewRoughFactorsUpTo.mp hn).2.1
  · intro n hn
    exact (mem_fewRoughFactorsUpTo.mp hn).2.2.2

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos444/Moment.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Erdős Problem 444: the finite tuple moment

This file formalizes the exact finite double count used in the
Erdős--Sárközy large-values argument.  For a finite set `Astar`, an ordered
`r`-tuple is represented by `n` when the product of its entries divides `n`.
The total number of representations up to `U ^ r` has a reciprocal-mass
lower bound, while each pointwise representation count is bounded by the
`r`-th power of `divisorCount`.
-/

/-- The finite set of ordered `r`-tuples with every coordinate in
`Astar`. -/
def orderedTuples (Astar : Finset ℕ) (r : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun _ : Fin r ↦ Astar

@[simp]
theorem mem_orderedTuples_iff {Astar : Finset ℕ} {r : ℕ}
    {a : Fin r → ℕ} :
    a ∈ orderedTuples Astar r ↔ ∀ i, a i ∈ Astar := by
  simp [orderedTuples, Fintype.mem_piFinset]

/-- Product of the coordinates of an ordered tuple. -/
def tupleProduct {r : ℕ} (a : Fin r → ℕ) : ℕ :=
  ∏ i, a i

/-- Number of ordered tuples from `Astar ^ r` whose coordinate product
divides `n`. -/
def representationCount (Astar : Finset ℕ) (r n : ℕ) : ℕ :=
  ((orderedTuples Astar r).filter fun a ↦ tupleProduct a ∣ n).card

/-- Positive integers at most `N` which represent at least one ordered
tuple. -/
def representationSupport (Astar : Finset ℕ) (r N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter fun n ↦ 0 < representationCount Astar r n

@[simp]
theorem mem_representationSupport_iff {Astar : Finset ℕ} {r N n : ℕ} :
    n ∈ representationSupport Astar r N ↔
      0 < n ∧ n ≤ N ∧ 0 < representationCount Astar r n := by
  simp [representationSupport, and_assoc]

/-- Exact finite double count: first sum over represented integers, or first
choose a tuple and then count the multiples of its product. -/
theorem sum_representationCount_eq_sum_div
    (Astar : Finset ℕ) (r N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, representationCount Astar r n =
      ∑ a ∈ orderedTuples Astar r, N / tupleProduct a := by
  classical
  calc
    ∑ n ∈ Finset.Ioc 0 N, representationCount Astar r n =
        ∑ n ∈ Finset.Ioc 0 N,
          ∑ a ∈ orderedTuples Astar r,
            if tupleProduct a ∣ n then 1 else 0 := by
      simp only [representationCount, Finset.card_filter]
    _ = ∑ a ∈ orderedTuples Astar r,
          ∑ n ∈ Finset.Ioc 0 N,
            if tupleProduct a ∣ n then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ a ∈ orderedTuples Astar r,
          ((Finset.Ioc 0 N).filter fun n ↦ tupleProduct a ∣ n).card := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.card_filter]
    _ = ∑ a ∈ orderedTuples Astar r, N / tupleProduct a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Nat.Ioc_filter_dvd_card_eq_div N (tupleProduct a)

/-- The product of a positive tuple is positive. -/
theorem tupleProduct_pos
    {Astar : Finset ℕ} {r : ℕ} {a : Fin r → ℕ}
    (ha : a ∈ orderedTuples Astar r)
    (hpos : ∀ m ∈ Astar, 0 < m) :
    0 < tupleProduct a := by
  unfold tupleProduct
  exact Finset.prod_pos fun i hi ↦ hpos (a i) (mem_orderedTuples_iff.mp ha i)

/-- If every entry of `Astar` is at most `U`, every `r`-fold tuple product
is at most `U ^ r`. -/
theorem tupleProduct_le_pow
    {Astar : Finset ℕ} {r U : ℕ} {a : Fin r → ℕ}
    (ha : a ∈ orderedTuples Astar r)
    (hle : ∀ m ∈ Astar, m ≤ U) :
    tupleProduct a ≤ U ^ r := by
  unfold tupleProduct
  calc
    ∏ i, a i ≤ ∏ _i : Fin r, U := by
      exact Finset.prod_le_prod (fun i hi ↦ Nat.zero_le (a i))
        (fun i hi ↦ hle (a i) (mem_orderedTuples_iff.mp ha i))
    _ = U ^ r := by simp

/-- The reciprocal weights of all ordered tuples factor as the `r`-th power
of the reciprocal mass of `Astar`. -/
theorem sum_tupleProduct_inv_eq_sum_inv_pow
    (Astar : Finset ℕ) (r : ℕ) :
    ∑ a ∈ orderedTuples Astar r, ((tupleProduct a : ℝ)⁻¹) =
      (∑ m ∈ Astar, ((m : ℝ)⁻¹)) ^ r := by
  classical
  rw [Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro a ha
  simp [tupleProduct, Finset.prod_inv_distrib]

/-- For `0 < p ≤ N`, the number `N / p` of positive multiples of `p` up
to `N` is at least half of the real quotient `N / p`.

This is the only floor loss in the finite moment lower bound. -/
theorem half_real_div_le_nat_div
    {N p : ℕ} (hp : 0 < p) (hpN : p ≤ N) :
    (N : ℝ) / (2 * (p : ℝ)) ≤ (N / p : ℕ) := by
  have hqpos : 0 < N / p := Nat.div_pos hpN hp
  have hq : N / p + 1 ≤ 2 * (N / p) := by omega
  have hN : N ≤ 2 * (N / p) * p := by
    calc
      N ≤ p * (N / p + 1) := (Nat.lt_mul_div_succ N hp).le
      _ ≤ p * (2 * (N / p)) := Nat.mul_le_mul_left p hq
      _ = 2 * (N / p) * p := by ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
  have hN' : N ≤ (N / p) * (2 * p) := by
    nlinarith [hN]
  exact_mod_cast hN'

/-- The total tuple representation count up to `U ^ r` is at least
`(U ^ r) / 2` times the `r`-th power of the reciprocal mass of `Astar`. -/
theorem half_pow_mul_sum_inv_pow_le_sum_representationCount
    (Astar : Finset ℕ) (r U : ℕ)
    (hpos : ∀ m ∈ Astar, 0 < m)
    (hle : ∀ m ∈ Astar, m ≤ U) :
    ((U : ℝ) ^ r / 2) *
        (∑ m ∈ Astar, ((m : ℝ)⁻¹)) ^ r ≤
      ∑ n ∈ Finset.Ioc 0 (U ^ r),
        (representationCount Astar r n : ℝ) := by
  classical
  rw [← sum_tupleProduct_inv_eq_sum_inv_pow Astar r]
  rw [Finset.mul_sum]
  calc
    ∑ a ∈ orderedTuples Astar r,
          (U : ℝ) ^ r / 2 * (tupleProduct a : ℝ)⁻¹ ≤
        ∑ a ∈ orderedTuples Astar r,
          ((U ^ r) / tupleProduct a : ℕ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro a ha
      have hp := tupleProduct_pos ha hpos
      have hpU := tupleProduct_le_pow ha hle
      have hfloor := half_real_div_le_nat_div hp hpU
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm,
        Nat.cast_pow] using hfloor
    _ = ∑ n ∈ Finset.Ioc 0 (U ^ r),
          (representationCount Astar r n : ℝ) := by
      rw [← Nat.cast_sum, sum_representationCount_eq_sum_div]

/-- Every represented tuple gives `r` (not necessarily distinct) members of
`A` dividing `n`.  Consequently the representation count is at most the
`r`-th power of `divisorCount A n`. -/
theorem representationCount_le_divisorCount_pow
    {Astar : Finset ℕ} {A : Set ℕ} {r n : ℕ}
    (hsub : ∀ m ∈ Astar, m ∈ A) (hn : n ≠ 0) :
    representationCount Astar r n ≤ divisorCount A n ^ r := by
  classical
  let divisorsInA : Finset ℕ := n.divisors.filter fun m ↦ m ∈ A
  have hsubset :
      (orderedTuples Astar r).filter (fun a ↦ tupleProduct a ∣ n) ⊆
        Fintype.piFinset (fun _ : Fin r ↦ divisorsInA) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    rw [Fintype.mem_piFinset]
    intro i
    have hmemAstar := mem_orderedTuples_iff.mp ha'.1 i
    have hcoordProd : a i ∣ tupleProduct a := by
      unfold tupleProduct
      exact Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    exact Finset.mem_filter.mpr ⟨
      Nat.mem_divisors.mpr ⟨hcoordProd.trans ha'.2, hn⟩,
      hsub (a i) hmemAstar⟩
  calc
    representationCount Astar r n ≤
        (Fintype.piFinset (fun _ : Fin r ↦ divisorsInA)).card :=
      Finset.card_le_card hsubset
    _ = divisorsInA.card ^ r := by
      simp
    _ = divisorCount A n ^ r := by
      rfl

/-- Restricting a sum to the representation support changes no terms. -/
theorem sum_representationCount_eq_sum_support
    (Astar : Finset ℕ) (r N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, representationCount Astar r n =
      ∑ n ∈ representationSupport Astar r N,
        representationCount Astar r n := by
  classical
  rw [representationSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : 0 < representationCount Astar r n
  · simp [h]
  · have hz : representationCount Astar r n = 0 := Nat.eq_zero_of_not_pos h
    simp [hz]

/-- Support/cardinality upper bound for the total moment.  On the support,
the pointwise representation estimate is controlled by the maximum divisor
count below the strict cutoff `N + 1`. -/
theorem sum_representationCount_le_support_card_mul_maxDivisorCount_pow
    {Astar : Finset ℕ} {A : Set ℕ} (r N : ℕ)
    (hsub : ∀ m ∈ Astar, m ∈ A) :
    ∑ n ∈ Finset.Ioc 0 N, representationCount Astar r n ≤
      (representationSupport Astar r N).card *
        maxDivisorCountNat A (N + 1) ^ r := by
  rw [sum_representationCount_eq_sum_support]
  calc
    ∑ n ∈ representationSupport Astar r N,
          representationCount Astar r n ≤
        (representationSupport Astar r N).card •
          maxDivisorCountNat A (N + 1) ^ r := by
      apply Finset.sum_le_card_nsmul
      intro n hn
      have hmem := mem_representationSupport_iff.mp hn
      have hpoint := representationCount_le_divisorCount_pow (r := r) hsub
        (Nat.ne_of_gt hmem.1)
      have hmax : divisorCount A n ≤ maxDivisorCountNat A (N + 1) :=
        divisorCount_le_maxDivisorCountNat hmem.1
          (Nat.lt_succ_of_le hmem.2.1)
      exact hpoint.trans (Nat.pow_le_pow_left hmax r)
    _ = (representationSupport Astar r N).card *
          maxDivisorCountNat A (N + 1) ^ r := by
      rw [Nat.nsmul_eq_mul]

/-- The form of the support/cardinality comparison at the product cutoff
`U ^ r`. -/
theorem sum_representationCount_powCutoff_le
    {Astar : Finset ℕ} {A : Set ℕ} (r U : ℕ)
    (hsub : ∀ m ∈ Astar, m ∈ A) :
    ∑ n ∈ Finset.Ioc 0 (U ^ r), representationCount Astar r n ≤
      (representationSupport Astar r (U ^ r)).card *
        maxDivisorCountNat A (U ^ r + 1) ^ r :=
  sum_representationCount_le_support_card_mul_maxDivisorCount_pow r (U ^ r) hsub

end

/-! ### Upstream module `ErdosProblems/Erdos444/MomentComparison.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Extracting a large divisor count from a sparse representation support

This file contains the purely algebraic last step of the finite moment
argument.  It is deliberately independent of how the representation support
was proved small.
-/

/-- Abstract real form of the moment comparison.  If a positive moment is at
least `N/2 * f^r`, at most `S * D^r`, and the support size satisfies
`2*S*(2*Z)^r ≤ N`, then `D` is at least `2*Z*f`.

The factor two is kept explicit so that a later estimate `F ≤ 2*f` gives the
clean conclusion `Z*F ≤ D`. -/
theorem two_mul_mul_le_of_moment_bounds
    {N f S D Z T : ℝ} {r : ℕ}
    (hr : 0 < r) (hN : 0 < N) (hf : 0 < f)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hZ : 0 < Z)
    (hlow : N / 2 * f ^ r ≤ T)
    (hupp : T ≤ S * D ^ r)
    (hsupport : 2 * S * (2 * Z) ^ r ≤ N) :
    2 * Z * f ≤ D := by
  by_contra hnot
  have hlt : D < 2 * Z * f := lt_of_not_ge hnot
  have htargetpos : 0 < 2 * Z * f := mul_pos (mul_pos (by norm_num) hZ) hf
  have hpowlt : D ^ r < (2 * Z * f) ^ r := by
    exact pow_lt_pow_left₀ hlt hD hr.ne'
  by_cases hSz : S = 0
  · rw [hSz, zero_mul] at hupp
    have hTpos : 0 < T := (mul_pos (div_pos hN (by norm_num)) (pow_pos hf r)).trans_le hlow
    linarith
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hSz)
  have hupperlt : S * D ^ r < S * (2 * Z * f) ^ r :=
    mul_lt_mul_of_pos_left hpowlt hSpos
  have hscale : S * (2 * Z) ^ r ≤ N / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [hsupport]
  have hfactor : (2 * Z * f) ^ r = (2 * Z) ^ r * f ^ r := by
    rw [mul_pow]
  have hfinal : S * (2 * Z * f) ^ r ≤ N / 2 * f ^ r := by
    rw [hfactor, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hscale (pow_nonneg hf.le r)
  exact (not_lt_of_ge (hlow.trans hupp)) (hupperlt.trans_le hfinal)

/-- Version with the reciprocal mass before discarding the bad part. -/
theorem mul_le_of_moment_bounds
    {N F f S D Z T : ℝ} {r : ℕ}
    (hr : 0 < r) (hN : 0 < N) (hf : 0 < f)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hZ : 0 < Z) (_hF : 0 ≤ F)
    (hretain : F ≤ 2 * f)
    (hlow : N / 2 * f ^ r ≤ T)
    (hupp : T ≤ S * D ^ r)
    (hsupport : 2 * S * (2 * Z) ^ r ≤ N) :
    Z * F ≤ D := by
  have hZF : Z * F ≤ 2 * Z * f := by
    calc
      Z * F ≤ Z * (2 * f) := mul_le_mul_of_nonneg_left hretain hZ.le
      _ = 2 * Z * f := by ring
  exact hZF.trans (two_mul_mul_le_of_moment_bounds hr hN hf hS hD hZ
    hlow hupp hsupport)

/-- Finite tuple-moment specialization.  All number-theoretic work is reduced
to the single support-cardinality hypothesis in the last line. -/
theorem large_maxDivisorCountNat_of_support_bound
    {A : Set ℕ} {Astar : Finset ℕ} {r U : ℕ} {F Z : ℝ}
    (hr : 0 < r) (hU : 0 < U)
    (hpos : ∀ a ∈ Astar, 0 < a)
    (hle : ∀ a ∈ Astar, a ≤ U)
    (hsub : ∀ a ∈ Astar, a ∈ A)
    (_hF : 0 ≤ F)
    (hretain : F ≤ 2 * ∑ a ∈ Astar, ((a : ℝ)⁻¹))
    (hstar : 0 < ∑ a ∈ Astar, ((a : ℝ)⁻¹))
    (hZ : 0 < Z)
    (hsupport : 2 * ((representationSupport Astar r (U ^ r)).card : ℝ) *
      (2 * Z) ^ r ≤ (U : ℝ) ^ r) :
    Z * F ≤ (maxDivisorCountNat A (U ^ r + 1) : ℝ) := by
  let f : ℝ := ∑ a ∈ Astar, ((a : ℝ)⁻¹)
  let S : ℝ := (representationSupport Astar r (U ^ r)).card
  let D : ℝ := maxDivisorCountNat A (U ^ r + 1)
  let T : ℝ := ∑ n ∈ Finset.Ioc 0 (U ^ r),
    (representationCount Astar r n : ℝ)
  have hlow : (U : ℝ) ^ r / 2 * f ^ r ≤ T :=
    half_pow_mul_sum_inv_pow_le_sum_representationCount Astar r U hpos hle
  have huppNat := sum_representationCount_powCutoff_le (Astar := Astar)
    (A := A) r U hsub
  have hupp : T ≤ S * D ^ r := by
    dsimp [T, S, D]
    exact_mod_cast huppNat
  apply mul_le_of_moment_bounds hr (pow_pos (Nat.cast_pos.mpr hU) r) hstar
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hZ _hF hretain hlow hupp
  simpa [S] using hsupport

end

/-! ### Upstream module `ErdosProblems/Erdos444/Analytic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Erdős Problem 444: factorial and large-deviation inequalities

This file packages the analytic inequalities which turn a finite
elementary-symmetric bound of the form `μ ^ r / r!` into exponential decay.
They are independent of the number-theoretic definitions and can therefore
be used both for prescribed prime sets and for later support estimates.
-/

section

open _root_.Filter
/-- A fixed polynomial is eventually strictly smaller than the real
exponential.  This is the final generic domination step when a retained
mass has an exponential lower bound in its logarithmic scale. -/
theorem eventually_const_mul_pow_lt_exp (C : ℝ) (d : ℕ) :
    ∀ᶠ u : ℝ in atTop, C * u ^ d < Real.exp u := by
  have hratio := (Real.tendsto_exp_div_pow_atTop d).eventually_gt_atTop C
  filter_upwards [hratio, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  exact (lt_div_iff₀ (pow_pos hu0 d)).mp hu

/-! ## A uniform prime-power Mertens bound -/

/-- The asymptotic prime-power Mertens formula, enlarged over its finite
initial segment, gives one global constant on the useful range `X ≥ 9`.

Keeping the constant existential is substantially more convenient than
extracting a numerical value: later arguments only use that it is fixed and
nonnegative. -/
theorem exists_primePowerReciprocalUpTo_le_log_log_add :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 9 ≤ X →
      Erdos285.RoughCounts.primePowerReciprocalUpTo X ≤
        Real.log (Real.log (X : ℝ)) + C := by
  obtain ⟨b, hb⟩ :=
    Erdos285.RoughCounts.exists_primePowerReciprocalUpTo_error_tendsto_zero
  have hevent : ∀ᶠ X : ℕ in atTop,
      Erdos285.RoughCounts.primePowerReciprocalUpTo X -
          (Real.log (Real.log (X : ℝ)) + b) < 1 :=
    hb.eventually_lt_const (by norm_num)
  rw [eventually_atTop] at hevent
  obtain ⟨N, hN⟩ := hevent
  let initialError : ℕ → ℝ := fun X ↦
    max 0 (Erdos285.RoughCounts.primePowerReciprocalUpTo X -
      Real.log (Real.log (X : ℝ)))
  let C : ℝ := max 0 (b + 1) +
    ∑ X ∈ Finset.Ico 9 N, initialError X
  refine ⟨C, ?_, ?_⟩
  · exact add_nonneg (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  · intro X hX9
    by_cases hNX : N ≤ X
    · have herr := hN X hNX
      have hbC : b + 1 ≤ C := by
        have hsum : 0 ≤ ∑ Y ∈ Finset.Ico 9 N, initialError Y :=
          Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
        exact (le_max_right 0 (b + 1)).trans
          (le_add_of_nonneg_right hsum)
      linarith
    · have hXN : X < N := Nat.lt_of_not_ge hNX
      have hmem : X ∈ Finset.Ico 9 N := Finset.mem_Ico.mpr ⟨hX9, hXN⟩
      have hsingle : initialError X ≤
          ∑ Y ∈ Finset.Ico 9 N, initialError Y := by
        exact Finset.single_le_sum
          (fun Y _ ↦ by exact le_max_left 0 _) hmem
      have herr :
          Erdos285.RoughCounts.primePowerReciprocalUpTo X -
              Real.log (Real.log (X : ℝ)) ≤ initialError X := by
        exact le_max_right _ _
      have hfirst : 0 ≤ max 0 (b + 1) := le_max_left _ _
      dsimp [C]
      linarith

/-- A comparison between the real double logarithm and the twice-iterated
base-four natural logarithm used in the dyadic-shell argument. -/
theorem log_log_le_baseFourIterate (X : ℕ) (hX : 9 ≤ X) :
    Real.log (Real.log (X : ℝ)) ≤
      (Real.log 4 + Real.log (Real.log 4)) *
        ((Nat.log 4 (Nat.log 4 X) + 1 : ℕ) : ℝ) := by
  let m := Nat.log 4 X
  let j := Nat.log 4 m
  have hXpos : (0 : ℝ) < X := by positivity
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog4pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog4one : 1 < Real.log (4 : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).2
    exact Real.exp_one_lt_three.trans (by norm_num)
  have hloglog4 : 0 ≤ Real.log (Real.log (4 : ℝ)) :=
    Real.log_nonneg hlog4one.le
  have hXpowNat : X ≤ 4 ^ (m + 1) := by
    exact (Nat.lt_pow_succ_log_self (by omega : 1 < 4) X).le
  have hXpow : (X : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
    exact_mod_cast hXpowNat
  have hlogX : Real.log (X : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * Real.log 4 := by
    calc
      Real.log (X : ℝ) ≤ Real.log ((4 : ℝ) ^ (m + 1)) :=
        Real.log_le_log hXpos hXpow
      _ = ((m + 1 : ℕ) : ℝ) * Real.log 4 := by
        rw [Real.log_pow]
  have hmpos : 0 < m := by
    dsimp [m]
    exact Nat.log_pos (by omega) (by omega)
  have hmPowNat : m + 1 ≤ 4 ^ (j + 1) := by
    apply Nat.succ_le_iff.mpr
    simpa [j] using Nat.lt_pow_succ_log_self (by omega : 1 < 4) m
  have hmPow : ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
    exact_mod_cast hmPowNat
  have hlogm : Real.log ((m + 1 : ℕ) : ℝ) ≤
      ((j + 1 : ℕ) : ℝ) * Real.log 4 := by
    calc
      Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ (j + 1)) :=
        Real.log_le_log (by positivity) hmPow
      _ = ((j + 1 : ℕ) : ℝ) * Real.log 4 := by
        rw [Real.log_pow]
  have hlogprod : Real.log (Real.log (X : ℝ)) ≤
      Real.log (((m + 1 : ℕ) : ℝ) * Real.log 4) :=
    Real.log_le_log hlogXpos hlogX
  have hsplit : Real.log (((m + 1 : ℕ) : ℝ) * Real.log 4) =
      Real.log ((m + 1 : ℕ) : ℝ) + Real.log (Real.log 4) := by
    rw [Real.log_mul (by positivity) hlog4pos.ne']
  have hjone : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by norm_num
  change Real.log (Real.log (X : ℝ)) ≤
    (Real.log 4 + Real.log (Real.log 4)) * (((j + 1 : ℕ) : ℝ))
  rw [hsplit] at hlogprod
  nlinarith

/-- The prime-power reciprocal mass is bounded by a fixed multiple of the
twice-iterated base-four logarithmic scale. -/
theorem exists_primePowerReciprocalUpTo_le_baseFourIterate :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U : ℕ, ∀ X : ℕ, U ≤ X →
      Erdos285.RoughCounts.primePowerReciprocalUpTo X ≤
        C * ((Nat.log 4 (Nat.log 4 X) + 1 : ℕ) : ℝ) := by
  obtain ⟨C₀, hC₀, hC₀bound⟩ :=
    exists_primePowerReciprocalUpTo_le_log_log_add
  let C : ℝ := Real.log 4 + Real.log (Real.log 4) + C₀
  refine ⟨C, ?_, 9, ?_⟩
  · have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    have hloglog4 : 0 ≤ Real.log (Real.log (4 : ℝ)) := by
      apply Real.log_nonneg
      exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).2
        (Real.exp_one_lt_three.trans (by norm_num)) |>.le
    positivity
  · intro X hX
    let s : ℝ := ((Nat.log 4 (Nat.log 4 X) + 1 : ℕ) : ℝ)
    have hs : 1 ≤ s := by dsimp [s]; norm_num
    have hbase := hC₀bound X hX
    have hlog := log_log_le_baseFourIterate X hX
    dsimp [C, s]
    nlinarith

/-- Multiplying two quantities which are linear in `s` with a fixed
truncated exponential whose base is also linear in `s` costs at most the
`(t+1)`-st power of `s`. -/
theorem mul_truncatedExp_le_of_linear_bounds
    (E H CE CH s : ℝ) (t : ℕ)
    (_hE0 : 0 ≤ E) (hH0 : 0 ≤ H) (hCE : 0 ≤ CE) (_hCH : 0 ≤ CH)
    (hs : 1 ≤ s) (hE : E ≤ CE * s) (hH : H ≤ CH * s) :
    E * (∑ i ∈ Finset.range t, H ^ i / (i.factorial : ℝ)) ≤
      (CE * (t : ℝ) * (max 1 CH) ^ t) * s ^ (t + 1) := by
  let M : ℝ := max 1 CH
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hbase1 : 1 ≤ M * s := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ M * s := mul_le_mul hM1 hs (by norm_num) hM0
  have hHbase : H ≤ M * s :=
    hH.trans (mul_le_mul_of_nonneg_right (le_max_right 1 CH) hs0)
  have hterm : ∀ i ∈ Finset.range t,
      H ^ i / (i.factorial : ℝ) ≤ (M * s) ^ t := by
    intro i hi
    have hit : i ≤ t := (Finset.mem_range.mp hi).le
    have hfac : (1 : ℝ) ≤ (i.factorial : ℕ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos i))
    exact (div_le_self (pow_nonneg hH0 i) hfac).trans
      ((pow_le_pow_left₀ hH0 hHbase i).trans
        (pow_le_pow_right₀ hbase1 hit))
  have hsum : (∑ i ∈ Finset.range t, H ^ i / (i.factorial : ℝ)) ≤
      (t : ℝ) * (M * s) ^ t := by
    calc
      (∑ i ∈ Finset.range t, H ^ i / (i.factorial : ℝ)) ≤
          ∑ _i ∈ Finset.range t, (M * s) ^ t :=
        Finset.sum_le_sum hterm
      _ = (t : ℝ) * (M * s) ^ t := by simp
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range t,
      H ^ i / (i.factorial : ℝ) := by positivity
  have hupperE0 : 0 ≤ CE * s := mul_nonneg hCE hs0
  calc
    E * (∑ i ∈ Finset.range t, H ^ i / (i.factorial : ℝ)) ≤
        (CE * s) * ((t : ℝ) * (M * s) ^ t) :=
      mul_le_mul hE hsum hsum0 hupperE0
    _ = (CE * (t : ℝ) * (max 1 CH) ^ t) * s ^ (t + 1) := by
      dsimp [M]
      rw [mul_pow, pow_succ]
      ring

/-- On the base-four scales `m = log₄ X` and `j = log₄ m`, the complete
smooth-factor times fixed truncated prime-power exponential is polynomial
of degree `t+1` in `j+1`.  This is the packaged estimate used to discard
members with fewer than a fixed number of primes above `m²`. -/
theorem exists_smallPrimeEulerProduct_mul_truncatedPrimePowerExp_le_baseFourPow
    (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U : ℕ, ∀ X : ℕ, U ≤ X →
      let m := Nat.log 4 X
      let j := Nat.log 4 m
      Erdos444.PrimeBounds.smallPrimeEulerProduct (m ^ 2) *
          (∑ i ∈ Finset.range t,
            Erdos285.RoughCounts.primePowerReciprocalUpTo X ^ i /
              (i.factorial : ℝ)) ≤
        C * (((j + 1 : ℕ) : ℝ) ^ (t + 1)) := by
  obtain ⟨CH, hCH, UH, hHbound⟩ :=
    exists_primePowerReciprocalUpTo_le_baseFourIterate
  let CE : ℝ := 2 * Real.exp (Erdos444.PrimeBounds.mertensConstant + 2) *
    Real.log 4
  let C : ℝ := CE * (t : ℝ) * (max 1 CH) ^ t
  refine ⟨C, ?_, max UH 16, ?_⟩
  · dsimp [C, CE]
    positivity
  · intro X hX
    dsimp only
    let m := Nat.log 4 X
    let j := Nat.log 4 m
    let s : ℝ := ((j + 1 : ℕ) : ℝ)
    have hXH : UH ≤ X := (le_max_left UH 16).trans hX
    have hX16 : 16 ≤ X := (le_max_right UH 16).trans hX
    have hX9 : 9 ≤ X := (by omega : 9 ≤ 16).trans hX16
    have hm2 : 2 ≤ m := by
      have hmmono := Nat.log_mono_right (b := 4) hX16
      norm_num [m] at hmmono ⊢
      exact hmmono
    have hmpos : 0 < m := by omega
    have hmSq : 2 ≤ m ^ 2 := by nlinarith
    have hs : 1 ≤ s := by dsimp [s]; norm_num
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    have hmpowNat : m ≤ 4 ^ (j + 1) := by
      exact (Nat.lt_pow_succ_log_self (by omega : 1 < 4) m).le
    have hmpow : (m : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
      exact_mod_cast hmpowNat
    have hlogm : Real.log (m : ℝ) ≤ s * Real.log 4 := by
      calc
        Real.log (m : ℝ) ≤ Real.log ((4 : ℝ) ^ (j + 1)) :=
          Real.log_le_log (by positivity) hmpow
        _ = s * Real.log 4 := by
          rw [Real.log_pow]
    have hEuler0 : 0 ≤ Erdos444.PrimeBounds.smallPrimeEulerProduct (m ^ 2) := by
      unfold Erdos444.PrimeBounds.smallPrimeEulerProduct
      apply Finset.prod_nonneg
      intro p hp
      have hpPrime := (Nat.mem_primesLE.mp hp).2
      have hpR : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
      exact inv_nonneg.mpr
        (sub_nonneg.mpr ((div_le_one (by positivity)).2 hpR.le))
    have hEuler : Erdos444.PrimeBounds.smallPrimeEulerProduct (m ^ 2) ≤
        CE * s := by
      calc
        Erdos444.PrimeBounds.smallPrimeEulerProduct (m ^ 2) ≤
            Real.exp (Erdos444.PrimeBounds.mertensConstant + 2) *
              Real.log ((m ^ 2 : ℕ) : ℝ) :=
          Erdos444.PrimeBounds.smallPrimeEulerProduct_le_const_mul_log hmSq
        _ = Real.exp (Erdos444.PrimeBounds.mertensConstant + 2) *
              (2 * Real.log (m : ℝ)) := by
          norm_num [Nat.cast_pow, Real.log_pow]
        _ ≤ CE * s := by
          dsimp [CE]
          nlinarith [Real.exp_pos (Erdos444.PrimeBounds.mertensConstant + 2)]
    have hH := hHbound X hXH
    have hH0 : 0 ≤ Erdos285.RoughCounts.primePowerReciprocalUpTo X := by
      unfold Erdos285.RoughCounts.primePowerReciprocalUpTo
      positivity
    change Erdos444.PrimeBounds.smallPrimeEulerProduct (m ^ 2) *
          (∑ i ∈ Finset.range t,
            Erdos285.RoughCounts.primePowerReciprocalUpTo X ^ i /
              (i.factorial : ℝ)) ≤ C * s ^ (t + 1)
    exact mul_truncatedExp_le_of_linear_bounds
      (Erdos444.PrimeBounds.smallPrimeEulerProduct (m ^ 2))
      (Erdos285.RoughCounts.primePowerReciprocalUpTo X)
      CE CH s t hEuler0 hH0 (by dsimp [CE]; positivity) hCH hs hEuler hH

/-- The weak Stirling lower bound `r! ≥ (r / e)^r`, in the real numbers. -/
theorem factorial_stirling_lower (r : ℕ) :
    ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
  by_cases hr : r = 0
  · simp [hr]
  have hr1 : (1 : ℝ) ≤ r := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
  have hsqrt : (1 : ℝ) ≤ √(2 * Real.pi * r) := by
    rw [Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  calc
    ((r : ℝ) / Real.exp 1) ^ r =
        1 * ((r : ℝ) / Real.exp 1) ^ r := by ring
    _ ≤ √(2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r := by
      exact mul_le_mul_of_nonneg_right hsqrt (pow_nonneg (by positivity) r)
    _ ≤ (r.factorial : ℝ) := Stirling.le_factorial_stirling r

/-- The standard consequence `μ^r / r! ≤ (e μ / r)^r` of weak Stirling. -/
theorem pow_div_factorial_le_exp_mul_div_pow
    (μ : ℝ) (r : ℕ) (hμ : 0 ≤ μ) (hr : 0 < r) :
    μ ^ r / (r.factorial : ℝ) ≤
      (Real.exp 1 * μ / (r : ℝ)) ^ r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hbase : 0 < ((r : ℝ) / Real.exp 1) ^ r :=
    pow_pos (div_pos hrR (Real.exp_pos 1)) r
  calc
    μ ^ r / (r.factorial : ℝ) ≤
        μ ^ r / (((r : ℝ) / Real.exp 1) ^ r) :=
      div_le_div_of_nonneg_left (pow_nonneg hμ r) hbase
        (factorial_stirling_lower r)
    _ = (μ / ((r : ℝ) / Real.exp 1)) ^ r :=
      (div_pow μ ((r : ℝ) / Real.exp 1) r).symm
    _ = (Real.exp 1 * μ / (r : ℝ)) ^ r := by
      congr 1
      field_simp [hrR.ne', Real.exp_ne_zero]

/-! ## Truncated exponential sums -/

end

end

/-! ### Upstream module `ErdosProblems/Erdos444/SupportBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A discrete parameter estimate for the support split

The coarse proof of Erdős 444 uses two integer scales.  Put `r = m²`, take
the large-prime cutoff `y = m²`, declare multiplicity excess above
`2*r*b` exceptional, and require at least `4*r*b` distinct primes in the
remaining case.  The estimates below show that both exceptional supports
are small enough for the tuple moment after multiplication by any fixed
power `y^q`, provided `b ≥ q+2`.
-/

/-- The elementary scale inequality used for the square-divisor part. -/
theorem four_mul_scaledPower_le_parameterPower
    (m b q : ℕ) (hm : 2 ≤ m) (hb : q + 2 ≤ b) :
    (4 : ℝ) * (2 * ((m ^ 2 : ℕ) : ℝ) ^ q) ^ (m ^ 2) ≤
      ((m ^ 2 : ℕ) : ℝ) ^ ((m ^ 2) * b) := by
  let y : ℝ := ((m ^ 2 : ℕ) : ℝ)
  let r : ℕ := m ^ 2
  have hy : (2 : ℝ) ≤ y := by
    dsimp [y]
    norm_num only [Nat.cast_pow]
    nlinarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hr : 2 ≤ r := by
    dsimp [r]
    nlinarith
  have hbase : 2 * y ^ q ≤ y ^ (q + 1) := by
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (pow_nonneg (by positivity) q)]
  have hscale : (2 * y ^ q) ^ r ≤ y ^ ((q + 1) * r) := by
    simpa [pow_mul] using pow_le_pow_left₀ (by positivity) hbase r
  have hfour : (4 : ℝ) ≤ y ^ r := by
    have : (4 : ℝ) ≤ y ^ 2 := by nlinarith [sq_nonneg (y - 2)]
    exact this.trans (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ y) (by omega))
  calc
    (4 : ℝ) * (2 * (((m ^ 2 : ℕ) : ℝ)) ^ q) ^ (m ^ 2) =
        4 * (2 * y ^ q) ^ r := by rfl
    _ ≤ y ^ r * y ^ ((q + 1) * r) :=
      mul_le_mul hfour hscale (pow_nonneg (by positivity) r) (by positivity)
    _ = y ^ ((q + 2) * r) := by rw [← pow_add]; congr 1; ring
    _ ≤ y ^ (r * b) := by
      apply pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ y)
      nlinarith
    _ = ((m ^ 2 : ℕ) : ℝ) ^ ((m ^ 2) * b) := by rfl

/-- The same scale is also dominated by the much larger factorial threshold
power `m^(4*r*b)`. -/
theorem four_mul_scaledPower_le_deviationPower
    (m b q : ℕ) (hm : 2 ≤ m) (hb : q + 2 ≤ b) :
    (4 : ℝ) * (2 * ((m ^ 2 : ℕ) : ℝ) ^ q) ^ (m ^ 2) ≤
      (m : ℝ) ^ (4 * (m ^ 2) * b) := by
  have hfirst := four_mul_scaledPower_le_parameterPower m b q hm hb
  have hcast : (((m ^ 2 : ℕ) : ℝ)) ^ ((m ^ 2) * b) =
      (m : ℝ) ^ (2 * ((m ^ 2) * b)) := by
    norm_num only [Nat.cast_pow]
    rw [← pow_mul]
  rw [hcast] at hfirst
  have hm1 : 1 ≤ m := by omega
  exact hfirst.trans (pow_le_pow_right₀
    (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)
    (by nlinarith : 2 * (m ^ 2 * b) ≤ 4 * m ^ 2 * b))

/-- At the threshold `K=4*m²*b`, the elementary-symmetric deviation term is
at most `m⁻ᴷ`, as soon as its mean is at most `m`. -/
theorem factorialDeviation_le_inv_parameterPower
    (μ : ℝ) (m b : ℕ) (hμ0 : 0 ≤ μ) (hμm : μ ≤ m)
    (hm : 2 ≤ m) (hb : 1 ≤ b) :
    μ ^ (4 * (m ^ 2) * b) / ((4 * (m ^ 2) * b).factorial : ℝ) ≤
      ((m : ℝ) ^ (4 * (m ^ 2) * b))⁻¹ := by
  let K : ℕ := 4 * (m ^ 2) * b
  have hK : 0 < K := by dsimp [K]; positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm)
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbase : Real.exp 1 * μ / (K : ℝ) ≤ (m : ℝ)⁻¹ := by
    rw [div_le_iff₀ (by exact_mod_cast hK : (0 : ℝ) < K)]
    rw [show (m : ℝ)⁻¹ * (K : ℝ) = (K : ℝ) / (m : ℝ) by
      rw [div_eq_mul_inv]; ring]
    rw [le_div_iff₀ hmR]
    dsimp [K]
    norm_num only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hmcast : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hem : Real.exp 1 * μ ≤ 3 * (m : ℝ) :=
      mul_le_mul hexp.le hμm hμ0 (by positivity)
    have hemm := mul_le_mul_of_nonneg_right hem hmR.le
    have hb4 : (3 : ℝ) ≤ 4 * b := by nlinarith
    have hlast : 3 * (m : ℝ) * m ≤ 4 * m ^ 2 * b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb4) (sq_nonneg (m : ℝ))]
    exact hemm.trans hlast
  calc
    μ ^ (4 * (m ^ 2) * b) / ((4 * (m ^ 2) * b).factorial : ℝ) =
        μ ^ K / (K.factorial : ℝ) := by rfl
    _ ≤ (Real.exp 1 * μ / (K : ℝ)) ^ K :=
      pow_div_factorial_le_exp_mul_div_pow μ K hμ0 hK
    _ ≤ ((m : ℝ)⁻¹) ^ K :=
      pow_le_pow_left₀ (by positivity) hbase K
    _ = ((m : ℝ) ^ (4 * (m ^ 2) * b))⁻¹ := by
      rw [inv_pow]

/-- Combined support-size estimate.  `N` is the ambient interval size and
`S` the support cardinality.  The two summands are precisely the
square-divisor and many-distinct-primes bounds. -/
theorem support_scale_bound
    (N S μ : ℝ) (m b q : ℕ)
    (hN : 0 ≤ N) (_hS : 0 ≤ S) (hμ0 : 0 ≤ μ) (hμm : μ ≤ m)
    (hm : 2 ≤ m) (hb : q + 2 ≤ b)
    (hbound : S ≤
      N / ((m ^ 2 : ℕ) : ℝ) ^ ((m ^ 2) * b) +
      N * (μ ^ (4 * (m ^ 2) * b) /
        ((4 * (m ^ 2) * b).factorial : ℝ))) :
    2 * S * (2 * ((m ^ 2 : ℕ) : ℝ) ^ q) ^ (m ^ 2) ≤ N := by
  let scale : ℝ := (2 * ((m ^ 2 : ℕ) : ℝ) ^ q) ^ (m ^ 2)
  let den₁ : ℝ := ((m ^ 2 : ℕ) : ℝ) ^ ((m ^ 2) * b)
  let den₂ : ℝ := (m : ℝ) ^ (4 * (m ^ 2) * b)
  have hden₁ : 0 < den₁ := by dsimp [den₁]; positivity
  have hden₂ : 0 < den₂ := by dsimp [den₂]; positivity
  have hs₁ : 4 * scale ≤ den₁ := by
    exact four_mul_scaledPower_le_parameterPower m b q hm hb
  have hs₂ : 4 * scale ≤ den₂ := by
    exact four_mul_scaledPower_le_deviationPower m b q hm hb
  have hfac : μ ^ (4 * (m ^ 2) * b) /
      ((4 * (m ^ 2) * b).factorial : ℝ) ≤ den₂⁻¹ :=
    factorialDeviation_le_inv_parameterPower μ m b hμ0 hμm hm (by omega)
  have hone : N / den₁ * scale ≤ N / 4 := by
    have hratio : scale / den₁ ≤ (1 : ℝ) / 4 := by
      rw [div_le_iff₀ hden₁]
      nlinarith
    calc
      N / den₁ * scale = N * (scale / den₁) := by ring
      _ ≤ N * ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hratio hN
      _ = N / 4 := by ring
  have htwo : N * (μ ^ (4 * (m ^ 2) * b) /
      ((4 * (m ^ 2) * b).factorial : ℝ)) * scale ≤ N / 4 := by
    calc
      N * (μ ^ (4 * (m ^ 2) * b) /
          ((4 * (m ^ 2) * b).factorial : ℝ)) * scale
          ≤ N * den₂⁻¹ * scale := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac hN) (by positivity)
      _ ≤ N / 4 := by
        have hratio : den₂⁻¹ * scale ≤ (1 : ℝ) / 4 := by
          rw [inv_mul_eq_div, div_le_iff₀ hden₂]
          nlinarith
        calc
          N * den₂⁻¹ * scale = N * (den₂⁻¹ * scale) := by ring
          _ ≤ N * ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hratio hN
          _ = N / 4 := by ring
  have hscaled : S * scale ≤ N / 2 := by
    calc
      S * scale ≤
          (N / den₁ + N * (μ ^ (4 * (m ^ 2) * b) /
            ((4 * (m ^ 2) * b).factorial : ℝ))) * scale :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = N / den₁ * scale + N * (μ ^ (4 * (m ^ 2) * b) /
            ((4 * (m ^ 2) * b).factorial : ℝ)) * scale := by ring
      _ ≤ N / 4 + N / 4 := add_le_add hone htwo
      _ = N / 2 := by ring
  nlinarith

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

namespace Erdos851.BetaSieveFundamental

open _root_.List

/-- The elementary-symmetric mass of the length-`r` ordered sublists of `l`. -/
def sublistsLenMass {α : Type*} (x : α → ℝ) (l : List α) (r : ℕ) : ℝ :=
  ((l.sublistsLen r).map fun s => (s.map x).prod).sum

@[simp]
theorem sublistsLenMass_zero {α : Type*} (x : α → ℝ) (l : List α) :
    sublistsLenMass x l 0 = 1 := by
  simp [sublistsLenMass]

theorem sublistsLenMass_succ_cons {α : Type*} (x : α → ℝ)
    (a : α) (l : List α) (r : ℕ) :
    sublistsLenMass x (a :: l) (r + 1) =
      sublistsLenMass x l (r + 1) + x a * sublistsLenMass x l r := by
  simp only [sublistsLenMass, List.sublistsLen_succ_cons, List.map_append,
    List.sum_append, List.map_map]
  congr 1
  change
    (List.map (fun s => x a * (s.map x).prod) (l.sublistsLen r)).sum = _
  exact List.sum_map_mul_left (l.sublistsLen r)
    (fun s => (s.map x).prod) (x a)

/-- The standard factorial elementary-symmetric estimate, in the list form
used by the failure-chain recursion. -/
theorem factorial_mul_sublistsLenMass_le_sum_pow {α : Type*}
    (x : α → ℝ) (hx : ∀ a, 0 ≤ x a) :
    ∀ (l : List α) (r : ℕ),
      (r.factorial : ℝ) * sublistsLenMass x l r ≤
        (l.map x).sum ^ r := by
  intro l
  induction l with
  | nil =>
      intro r
      cases r <;> simp [sublistsLenMass]
  | cons a l ih =>
      intro r
      cases r with
      | zero => simp
      | succ r =>
          have hsum0 : 0 ≤ (l.map x).sum :=
            List.sum_nonneg fun y hy => by
              obtain ⟨b, _hb, rfl⟩ := List.mem_map.mp hy
              exact hx b
          have hmain := ih (r + 1)
          have hprev := ih r
          have hfac : (((r + 1).factorial : ℕ) : ℝ) =
              ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
            rw [Nat.factorial_succ]
            norm_num
          rw [sublistsLenMass_succ_cons]
          calc
            ((r + 1).factorial : ℝ) *
                (sublistsLenMass x l (r + 1) +
                  x a * sublistsLenMass x l r) =
                ((r + 1).factorial : ℝ) * sublistsLenMass x l (r + 1) +
                  ((r + 1 : ℕ) : ℝ) * x a *
                    ((r.factorial : ℝ) * sublistsLenMass x l r) := by
              rw [hfac]
              ring
            _ ≤ (l.map x).sum ^ (r + 1) +
                ((r + 1 : ℕ) : ℝ) * x a * (l.map x).sum ^ r := by
              exact add_le_add hmain (mul_le_mul_of_nonneg_left hprev
                (mul_nonneg (Nat.cast_nonneg _) (hx a)))
            _ ≤ ((l.map x).sum + x a) ^ (r + 1) := by
              simpa [Nat.cast_add, Nat.cast_one, mul_assoc, mul_comm,
                mul_left_comm] using
                (pow_add_mul_le_add_pow (R := ℝ) hsum0
                  (add_nonneg (mul_nonneg (by norm_num) hsum0) (hx a))
                  (r + 1))
            _ = ((a :: l).map x).sum ^ (r + 1) := by
              simp [add_comm]

end Erdos851.BetaSieveFundamental

end

/-! ### Upstream module `ErdosProblems/Erdos444/ManyPrimes.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Counting integers with many prescribed prime divisors

This is the finite union-bound form of the large-deviation estimate needed
for Erdős Problem 444.  It deliberately uses only elementary symmetric sums:
an integer divisible by at least `r` primes from `P` is covered by the
multiples of the product of one `r`-element sublist of `P`.
-/

section

open Erdos285.RoughCounts
open _root_.List

/-- The number of primes from a finite set which divide `n`. -/
def primeDivisorCount (P : Finset ℕ) (n : ℕ) : ℕ :=
  (P.filter fun p ↦ p ∣ n).card

/-- Positive integers at most `U` having at least `r` prime divisors from
`P`. -/
def manyPrimeDivisorsUpTo (P : Finset ℕ) (r U : ℕ) : Finset ℕ :=
  (Finset.Icc 1 U).filter fun n ↦ r ≤ primeDivisorCount P n

@[simp] theorem mem_manyPrimeDivisorsUpTo {P : Finset ℕ} {r U n : ℕ} :
    n ∈ manyPrimeDivisorsUpTo P r U ↔
      1 ≤ n ∧ n ≤ U ∧ r ≤ primeDivisorCount P n := by
  simp [manyPrimeDivisorsUpTo, and_assoc]

private theorem chosenPrimeList_data
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {r n : ℕ} (hr : r ≤ primeDivisorCount P n) (hn : n ≠ 0) :
    let l := (P.toList.filter fun p ↦ p ∣ n).take r
    l ∈ P.toList.sublistsLen r ∧ l.prod ∣ n := by
  let l := (P.toList.filter fun p ↦ p ∣ n).take r
  have hlenFilter : (P.toList.filter fun p ↦ p ∣ n).length =
      primeDivisorCount P n := by
    rw [← List.toFinset_card_of_nodup
      (P.nodup_toList.filter (fun p ↦ p ∣ n))]
    simp [primeDivisorCount]
  have hlen : l.length = r := by
    simp [l, List.length_take, hlenFilter, Nat.min_eq_left hr]
  have hsub : l.Sublist P.toList :=
    (List.take_sublist r _).trans (List.filter_sublist)
  have hmem : l ∈ P.toList.sublistsLen r :=
    List.mem_sublistsLen.mpr ⟨hsub, hlen⟩
  have hnodup : l.Nodup := P.nodup_toList.sublist hsub
  have hsubset : l.toFinset ⊆ n.primeFactors := by
    intro p hp
    have hpl : p ∈ l := List.mem_toFinset.mp hp
    have hpfilter : p ∈ P.toList.filter (fun p ↦ p ∣ n) :=
      List.mem_of_mem_take hpl
    have hpP : p ∈ P := by
      exact Finset.mem_toList.mp (List.mem_filter.mp hpfilter).1
    have hpdvd : p ∣ n := of_decide_eq_true (List.mem_filter.mp hpfilter).2
    exact Nat.mem_primeFactors.mpr ⟨hP p hpP, hpdvd, hn⟩
  have hprodFin : l.toFinset.prod id ∣ n :=
    (Finset.prod_dvd_prod_of_subset l.toFinset n.primeFactors id hsubset).trans
      (Nat.prod_primeFactors_dvd n)
  have hprodList : l.prod = l.toFinset.prod id := by
    simpa using (List.prod_toFinset (fun x : ℕ ↦ x) hnodup).symm
  exact ⟨hmem, hprodList ▸ hprodFin⟩

private theorem manyPrimeDivisorsUpTo_subset_cover
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (r U : ℕ) :
    manyPrimeDivisorsUpTo P r U ⊆
      (P.toList.sublistsLen r).toFinset.biUnion
        (fun l ↦ multiplesUpTo U l.prod) := by
  intro n hn
  have hnData := mem_manyPrimeDivisorsUpTo.mp hn
  obtain ⟨hl, hldvd⟩ := chosenPrimeList_data hP hnData.2.2
    (Nat.ne_of_gt hnData.1)
  rw [Finset.mem_biUnion]
  refine ⟨_, List.mem_toFinset.mpr hl, ?_⟩
  exact mem_multiplesUpTo.mpr ⟨hnData.1, hnData.2.1, hldvd⟩

private theorem card_multiplesUpTo (U q : ℕ) :
    (multiplesUpTo U q).card = U / q := by
  unfold multiplesUpTo
  have heq : (Finset.Icc 1 U).filter (fun n ↦ q ∣ n) =
      (Finset.Ioc 0 U).filter (fun n ↦ q ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn1, hnU⟩, hdiv⟩
      exact ⟨⟨by omega, hnU⟩, hdiv⟩
    · rintro ⟨⟨hn0, hnU⟩, hdiv⟩
      exact ⟨⟨by omega, hnU⟩, hdiv⟩
  rw [heq, Nat.Ioc_filter_dvd_card_eq_div]

private theorem list_prod_reciprocal {l : List ℕ}
    (hlpos : ∀ p ∈ l, 0 < p) :
    (l.map fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)).prod = (l.prod : ℝ)⁻¹ := by
  induction l with
  | nil => simp
  | cons p l ih =>
      have hp : 0 < p := hlpos p (by simp)
      have htail : ∀ q ∈ l, 0 < q := by
        intro q hq
        exact hlpos q (by simp [hq])
      rw [List.map_cons, List.prod_cons, ih htail, List.prod_cons,
        Nat.cast_mul, mul_inv]
      simp [one_div]

private theorem cast_card_multiplesUpTo_le
    {U : ℕ} {l : List ℕ} (hlpos : ∀ p ∈ l, 0 < p) :
    ((multiplesUpTo U l.prod).card : ℝ) ≤
      (U : ℝ) * (l.map fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)).prod := by
  have hprodpos : 0 < l.prod := List.prod_pos hlpos
  rw [card_multiplesUpTo]
  calc
    ((U / l.prod : ℕ) : ℝ) ≤ (U : ℝ) / l.prod := Nat.cast_div_le
    _ = (U : ℝ) *
        (l.map fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)).prod := by
      rw [list_prod_reciprocal hlpos]
      rfl

/-- Elementary-symmetric large-deviation bound.

The right side is interpreted as zero when the family of `r`-subsets is
empty.  No asymptotic estimate enters this statement. -/
theorem card_manyPrimeDivisorsUpTo_le
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (r U : ℕ) :
    ((manyPrimeDivisorsUpTo P r U).card : ℝ) ≤
      (U : ℝ) *
        ((∑ p ∈ P, (1 : ℝ) / p) ^ r / (r.factorial : ℝ)) := by
  let C : Finset (List ℕ) := (P.toList.sublistsLen r).toFinset
  have hcover := manyPrimeDivisorsUpTo_subset_cover hP r U
  have hcardNat : (manyPrimeDivisorsUpTo P r U).card ≤
      ∑ l ∈ C, (multiplesUpTo U l.prod).card := by
    exact (Finset.card_le_card hcover).trans
      Finset.card_biUnion_le
  have hcard : ((manyPrimeDivisorsUpTo P r U).card : ℝ) ≤
      ∑ l ∈ C, ((multiplesUpTo U l.prod).card : ℝ) := by
    exact_mod_cast hcardNat
  have hterm : ∀ l ∈ C,
      ((multiplesUpTo U l.prod).card : ℝ) ≤
        (U : ℝ) * (l.map fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)).prod := by
    intro l hl
    apply cast_card_multiplesUpTo_le
    intro p hp
    have hlsub : l.Sublist P.toList :=
      (List.mem_sublistsLen.mp (List.mem_toFinset.mp hl)).1
    have hpP : p ∈ P := Finset.mem_toList.mp (hlsub.mem hp)
    exact (hP p hpP).pos
  calc
    ((manyPrimeDivisorsUpTo P r U).card : ℝ)
        ≤ ∑ l ∈ C, ((multiplesUpTo U l.prod).card : ℝ) := hcard
    _ ≤ ∑ l ∈ C,
          (U : ℝ) * (l.map fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)).prod :=
      Finset.sum_le_sum hterm
    _ = (U : ℝ) * Erdos851.BetaSieveFundamental.sublistsLenMass
          (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) P.toList r := by
      rw [← Finset.mul_sum]
      unfold C Erdos851.BetaSieveFundamental.sublistsLenMass
      rw [← List.sum_toFinset]
      exact List.nodup_sublistsLen r P.nodup_toList
    _ ≤ (U : ℝ) *
          ((P.toList.map (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ))).sum ^ r /
            (r.factorial : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg U)
      have hfac : (0 : ℝ) < (r.factorial : ℕ) := by
        exact_mod_cast Nat.factorial_pos r
      apply (le_div_iff₀ hfac).2
      simpa [mul_comm] using
        Erdos851.BetaSieveFundamental.factorial_mul_sublistsLenMass_le_sum_pow
          (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ))
          (fun p ↦ by positivity) P.toList r
    _ = (U : ℝ) *
          ((∑ p ∈ P, (1 : ℝ) / p) ^ r /
            (r.factorial : ℝ)) := by
      congr 3
      induction P using Finset.induction_on with
      | empty => simp
      | @insert p P hp ih =>
          simp [hp]

end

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

/-! ### Upstream module `ErdosProblems/Erdos387/CongruenceCounting.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite counting of simultaneous congruence classes

These lemmas isolate the elementary `interval length / modulus + endpoint
error` calculation repeatedly used in BNPZ Sections 7--10.
-/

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

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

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

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  ext x ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  ext v ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • f.deriv (R⁻¹ • x)) x := by
  simpa [deriv_scale'] using hasDerivAt (f.scale R) x

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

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

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

set_option maxHeartbeats 800000 in
-- The dominated-convergence proof below needs more heartbeats in Lean 4.32.
theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    simpa [h, h', CS.deriv_scale'] using
      (CS.hasDerivAt_scale (g : CS 2 ℝ) R v).const_sub 1
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1]
        convert (l5.add l7).deriv using 1
        · congr 1
        · ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by
        change _root_.deriv g.toFun =ᶠ[𝓝 0] 0
        refine g.zero.deriv.trans ?_
        simp
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by
        change _root_.deriv g'.toFun =ᶠ[𝓝 0] 0
        refine evg'.deriv.trans ?_
        simp
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · rw [Filter.ZeroAtFilter]
        simpa [h] using ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Fourier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

open FourierTransform _root_.Real _root_.Complex _root_.MeasureTheory _root_.Filter _root_.Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp z.norm_coe

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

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

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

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

open _root_.Filter _root_.Topology

section
variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']

open _root_.Asymptotics in
theorem _root_.Asymptotics.isLittleO_const_id_cocompact [ProperSpace F'']
    (c : E'') : (fun _x : F'' => c) =o[cocompact F''] id :=
  isLittleO_const_left.2 <| Or.inr tendsto_norm_cocompact_atTop

-- to replace existing `isLittleO_const_id_atTop`
open _root_.Asymptotics in
theorem _root_.Asymptotics.isLittleO_const_id_atTop2 [LinearOrder F''] [NoMaxOrder F''] [ClosedIciTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atTop] id :=
 (isLittleO_const_id_cocompact c).mono atTop_le_cocompact

-- to replace existing `isLittleO_const_id_atBot`
open _root_.Asymptotics in
theorem _root_.Asymptotics.isLittleO_const_id_atBot2 [LinearOrder F''] [NoMinOrder F''] [ClosedIicTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atBot] id :=
  (isLittleO_const_id_cocompact c).mono atBot_le_cocompact

open _root_.Asymptotics in
theorem _root_.Asymptotics.IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end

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

set_option lang.lemmaCmd true

open _root_.MeasureTheory _root_.Set _root_.Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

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
open _root_.Complex hiding log
open scoped _root_.Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

@[simp] lemma W21.ofCS2_toFun (ψ : CS 2 ℂ) : (W21.ofCS2 ψ).toFun = ψ.toFun := rfl

@[simp] lemma W21.sub_toFun (f g : W21) : (f - g).toFun = f.toFun - g.toFun := rfl

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

-- TODO - add to mathlib
attribute [fun_prop] Real.continuous_fourierChar

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

set_option backward.isDefEq.respectTransparency false in
lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

@[continuity]
lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩

lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- TODO: find out why fun_prop does not play well with Multiplicative.ofAdd
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one,
      Multiplicative.ofAdd, Equiv.coe_fn_mk, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

set_option backward.isDefEq.respectTransparency false in
lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  dsimp [Real.fourierChar, Circle.exp]

  simp_rw [mul_smul_comm, ← smul_mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  conv =>
    lhs
    enter [2]
    ext a
    rw [AddChar.coe_mk, Submonoid.mk_smul, smul_eq_mul]
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I + -↑u * (↑σ' - 1) = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

set_option backward.isDefEq.respectTransparency false in
@[continuity, fun_prop] lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simp only [LSeries.term, h, ↓reduceIte]
      exact continuous_const.div₀
        (continuous_const.cpow (by fun_prop) (fun x => by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
set_option backward.isDefEq.respectTransparency false in
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- TODO nnabla is redundant -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

open _root_.Finset in
lemma _root_.Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, Finset.sum_range_add, Finset.sum_range_one, add_comm 1] ; rfl

open _root_.Finset in
lemma _root_.Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  change cumsum (a * b) (n + 1) =
    cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * (fun i => b (i + 1) - b i)) n
  simpa using summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

open _root_.Filter in
lemma _root_.Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma _root_.BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma _root_.BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one, eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := by omega
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift, cumsum] using Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    _root_.Filter.tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := _root_.Filter.tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    _root_.Filter.tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := _root_.Filter.tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  · ext x
    simp only [Function.comp_apply]
    congr
    field_simp
    simp
  · rfl

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

open _root_.Asymptotics in
lemma _root_.Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

open _root_.Asymptotics in
lemma _root_.Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by
        simpa [Function.comp_def] using
          (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

open _root_.Real in
lemma _root_.Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
@[local gcongr]
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    gcongr

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    change nabla d =O[atTop] (fun n => (Real.log n) ^ 2)
    simpa [d] using (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a, div_eq_mul_inv] using IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

set_option backward.isDefEq.respectTransparency false in
lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext ; congr ; ext
    simp only [← ofReal_mul, mul_comm (f _), fourierChar, Circle.exp, ContinuousMap.coe_mk,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg, ofReal_neg,
      neg_mul]
    congr
    rw [← neg_mul] ; congr ; norm_cast ; field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    have hpow := l4.pow 2
    have hpow' : HasDerivAt ((fun t : ℝ => a * log t) ^ 2)
        (2 * a ^ 2 * t⁻¹ * log t) t := hpow.congr_deriv (by ring)
    exact hpow'.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.pow_apply])
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    have hprod := (hasDerivAt_id' t).mul l2
    have hprod' : HasDerivAt (((fun x : ℝ => x) * fun t => 1 + (a * Real.log t) ^ 2))
        (pp a (log t)) t := by
      apply hprod.congr_deriv
      rw [show t * (2 * a ^ 2 * t⁻¹ * log t) = 2 * a ^ 2 * log t by
        rw [show t * (2 * a ^ 2 * t⁻¹ * log t) = (t * t⁻¹) * (2 * a ^ 2 * log t) by ring]
        rw [mul_inv_cancel₀ ht, one_mul]]
      simp only [pp]
      ring
    have hprod'' : HasDerivAt (fun t : ℝ => t * (1 + (a * Real.log t) ^ 2))
        (pp a (log t)) t :=
      hprod'.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Pi.mul_apply])
    exact hprod''.congr_deriv (by
      simp only [pp]
      ring)
  change HasDerivAt (fun t : ℝ => (t * (1 + (a * log t) ^ 2))⁻¹) (hh' a t) t
  apply (l1.inv e1).congr_deriv
  simp only [hh', pp, hh]
  field_simp [inv_eq_one_div, e1, ht]
  ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · have : 0 < 1 / (2 * π) := by positivity
    linarith
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * π)]
    have hπ : (2 : ℝ) ≤ π := two_le_pi
    nlinarith

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa [cumsum] using hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    have hcomm :
        (∑ i ∈ Finset.range (n - 1), (g i - g (i + 1)) * (C * (↑i + 1))) =
          ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) := by
      simp [smul_eq_mul, mul_comm, mul_left_comm]
    rw [hcomm]
    refine le_of_eq ?_
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 =>
      convert cancel_aux' hf hg hf' hg' (n + 2) using 1
      · simp [cumsum, Finset.sum_range_succ, add_comm, add_left_comm]
      · simp [cumsum_succ, Nat.cast_add, Nat.cast_ofNat, add_assoc, add_comm]
        ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by
      simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  rw [← intervalIntegral.integral_add_adjacent_intervals]
  · exact _root_.add_le_add l1 l3
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have hder :
        HasDerivAt (fun t => log (t / c)) ((x / c)⁻¹ * (1 / c)) x :=
      @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _
        (l3 (x / c) (by positivity)) (l4 x)
    have heq : c / x * c⁻¹ = x⁻¹ := by
      field_simp [hc.ne', hx.ne']
    simpa [heq] using hder
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have hder := (l1 x hx).const_mul (a * c / b)
    have heq :
        (a * c / b) * ((1 + (b * log (x / c)) ^ 2)⁻¹ * (b * x⁻¹)) = g' x := by
      simp only [g']
      field_simp [inv_eq_one_div, hb.ne', hc.ne', hx.ne']
    simpa [g, heq] using hder
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [_root_.dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  refine (cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n).trans ?_
  apply mul_le_mul_of_nonneg_left ?_ l3
  simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  have hsum_ico :
      (∑ x_1 ∈ Finset.Ico 1 n,
          if x_1 = 0 then 1 else x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x)) =
        ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have : i ≠ 0 := by omega
    simp [this]
  rw [hsum_ico]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa [one_div, mul_inv_rev] using (this.mono_set Ioi_subset_Ici_self).integrable

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  calc
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖
        = ‖f i / i‖ * ‖𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ := by
          rw [norm_mul]
    _ ≤ ‖f i / i‖ * (W21.norm ψ * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
            (norm_nonneg (f i / i))
    _ = W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
          simp only [Complex.norm_div, RCLike.norm_natCast]
          ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  calc
    (∑' (i : ℕ), ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖)
        ≤ ∑' (i : ℕ),
            W21.norm ψ * (‖f i‖ / ↑i * (1 + (1 / (2 * π) * Real.log (↑i / x)) ^ 2)⁻¹) :=
          Summable.tsum_mono l1 (by simpa [smul_eq_mul] using l5.const_smul (W21.norm ψ)) l6
    _ = W21.norm ψ *
          ∑' (i : ℕ), ‖f i‖ / ↑i * (1 + (1 / (2 * π) * Real.log (↑i / x)) ^ 2)⁻¹ := by
          simpa [smul_eq_mul] using Summable.tsum_const_smul (W21.norm ψ) l5

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

set_option backward.isDefEq.respectTransparency false in
lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [_root_.dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    change ‖S x (ψ - W21.ofCS2 (Ψ R)).toFun‖ < ε / 2
    have : 0 < 1 + M := by positivity
    have hbound :
        ‖S x (ψ - W21.ofCS2 (Ψ R)).toFun‖ ≤
          W21.norm (ψ - W21.ofCS2 (Ψ R)).toFun * M := by
      simpa [S, S1, S2, M] using @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply hbound.trans_lt
    have hnorm :
        W21.norm (ψ - W21.ofCS2 (Ψ R)).toFun = W21.norm (ψ.toFun - (Ψ R).toFun) := by
      simp [W21.ofCS2]
    rw [hnorm]
    have hMle : M ≤ 1 + M := by linarith
    apply (mul_le_mul_of_nonneg_left hMle W21.norm_nonneg).trans_lt
    calc
      W21.norm (ψ.toFun - (Ψ R).toFun) * (1 + M)
          < (ε / 2 / (1 + M)) * (1 + M) := mul_lt_mul_of_pos_right hRψ this
      _ = ε / 2 := by field_simp [this.ne']

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'

-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

set_option backward.isDefEq.respectTransparency false in
lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, _root_.dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    have hprod : HasCompactSupport
        (((fun x : ℝ => cexp (2 * ↑π * ↑x)) * fun x => Ψ (rexp (2 * π * x)))) :=
      (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
    rw [hasCompactSupport_iff_eventuallyEq] at hprod ⊢
    exact hprod.mono fun x hx => by
      simpa [h, Pi.mul_apply] using hx
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, _root_.dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, _root_.dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume (Function.support ψ ∩ Ioi 0) := by
      calc
        (1 : ENNReal) = volume (Ico (1 : ℝ) 2) := by
          simp [Real.volume_Ico]
          norm_num
        _ ≤ volume (Function.support ψ ∩ Ioi 0) := volume.mono r4
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`

/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [_root_.dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    rw [Finset.range_eq_Ico] ; symm ; rw [Finset.range_eq_Ico]
    exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
      (Nat.ceil_le.mpr (mul_le_of_le_one_left N.cast_nonneg hε))
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [Real.dist_eq, ← S_sub_S h2.2] using l2.trans_lt h1

set_option maxHeartbeats 1000000 in
-- The Wiener-Ikehara argument below combines several long asymptotic estimates,
-- and the final proof search exceeds Lean's default heartbeat limit.
theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  have h_event : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (S f ε) atTop (𝓝 (A * (1 - ε))) := by
    have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    intro ε hε
    have hdisc := WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
    exact hdisc.congr' (Eventually.of_forall fun N => by simp [S])
  have hlim : Tendsto (fun ε : ℝ => A * (1 - ε)) (𝓝[>] 0) (𝓝 A) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hε.const_sub 1).const_mul A
  have hmain : Tendsto (S f 0) atTop (𝓝 A) :=
    (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto h_event hlim
  exact hmain.congr' (Eventually.of_forall fun N => by simp [S, cumsum])

section auto_cheby

variable {f : ℕ → ℝ}

lemma norm_x_cpow_it (x t : ℝ) (hx : 0 < x) : ‖(x : ℂ) ^ (t * I)‖ = 1 := by
  rw [cpow_def_of_ne_zero <| ofReal_ne_zero.mpr hx.ne', ← ofReal_log hx.le]
  convert norm_exp_ofReal_mul_I (t * x.log) using 2
  push_cast; ring_nf

set_option backward.isDefEq.respectTransparency false in
lemma limiting_fourier_aux_gt_zero (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 0 < x) (σ' : ℝ) (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [hx])
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) :=
    (((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8).integrable_of_hasCompactSupport
      ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) *
      (↑(x ^ (σ' - 1)) * (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    have : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) *
        (↑(x ^ (σ' - 1)) * (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
      simp only [one_div, ← mul_assoc]
      exact ((continuous_const.mul (Continuous.inv₀ (by fun_prop) e2)).mul ψ.h1.continuous).mul l8
    exact this.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right.mul_left.mul_left
  simp_rw [first_fourier hf hint hx hσ', second_fourier ψ.h1.continuous.measurable hint hx hσ',
    ← integral_const_mul, ← integral_sub l4 l5]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  field_simp [e2]; norm_cast; simp [mul_assoc, ← rpow_add hx]

theorem limiting_fourier_lim2_gt_zero (A : ℝ) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
      ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
        (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by
  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  refine Tendsto.mul ?_ (tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ ↦ (by continuity : Continuous _).aestronglyMeasurable) ?_
    (limiting_fourier_lim2_aux x C) (.of_forall fun u ↦ ?_))
  · suffices Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) by
      simpa using ((continuous_ofReal.tendsto 1).comp this).const_mul ↑A
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_id.tendsto (1 : ℝ)).const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl hx.ne')
  · refine eventually_of_mem (Ioo_mem_nhdsGT_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ico 1 2)) fun σ' hσ' ↦ ?_
    obtain ⟨h1, h2⟩ := hσ'
    rw [ae_restrict_iff' measurableSet_Ici]
    refine .of_forall fun t ht ↦ ?_
    simp only [norm_mul, neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one,
      norm_exp, neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im,
      sub_self, mul_zero, sub_zero]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) ((abs_nonneg x).trans (le_max_left _ _))
    have hα0 : 0 ≤ σ' - 1 := by linarith
    have hα1 : σ' - 1 ≤ 1 := by linarith
    have hmul1 : (-x.log) * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht hα0
    calc Real.exp (-(t * (σ' - 1)))
        ≤ Real.exp (x.log * (σ' - 1)) := Real.exp_monotone (by linarith)
      _ ≤ max |x| 1 := by
          by_cases hx1 : 1 ≤ x
          · calc _ ≤ Real.exp x.log :=
                Real.exp_monotone (mul_le_of_le_one_right (Real.log_nonneg hx1) hα1)
              _ = |x| := by rw [Real.exp_log hx, abs_of_pos hx]
              _ ≤ _ := le_max_left _ _
          · calc _ ≤ 1 := (Real.exp_monotone (mul_nonpos_of_nonpos_of_nonneg
                  ((Real.log_neg_iff hx).2 (by linarith)).le hα0)).trans_eq Real.exp_zero
              _ ≤ _ := le_max_right _ _
  · suffices Tendsto (fun n ↦ ((rexp (-u * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by simpa using this.mul_const _
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous (fun n ↦ ((rexp (-u * (n - 1))) : ℂ)) := by continuity
    simpa using this.tendsto 1

theorem limiting_fourier_lim3_gt_zero
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by
  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh
  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_Icc.reProdIm (isClosed_tsupport ψ), (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded⟩
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩ (hG.mono l2).norm
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun a ↦ ‖G z‖ * ‖ψ a‖)
    (eventually_of_mem (Icc_mem_nhdsGT_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ico 1 2)) fun u hu ↦
      ((hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous).mul
        (by simpa using Continuous.const_cpow (by fun_prop) (Or.inl hxC)) |>.aestronglyMeasurable)
    (eventually_of_mem (Icc_mem_nhdsGT_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ico 1 2)) fun u hu ↦
      .of_forall fun v ↦ ?_)
    ((continuous_const.mul ψ.h1.continuous.norm).integrable_of_hasCompactSupport ψ.h2.norm.mul_left)
    (.of_forall fun t ↦ ?_)
  · by_cases h : v ∈ tsupport ψ
    · simp_rw [norm_mul, norm_x_cpow_it x v hx, mul_one]
      exact mul_le_mul_of_nonneg_right (isMaxOn_iff.mp hmax _ (by simp [S, mem_reProdIm, hu.1, hu.2, h])) (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp [Function.notMem_support.mp this]
  · exact ((hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun _ hx' ↦ by simp [(Set.mem_Ioi.mp hx').le]⟩).mul_const _ |>.mul_const _

lemma tendsto_tsum_of_monotone_convergence
    {β : Type*} {f : ℕ → β → ENNReal} {g : β → ENNReal}
    (hmono : ∀ k, Monotone (fun n => f n k))
    (hlim : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (g k))) :
    Tendsto (fun n => ∑' k, f n k) atTop (𝓝 (∑' k, g k)) := by
  let : MeasurableSpace β := ⊤
  let μ : Measure β := Measure.count
  have hg_iSup (k : β) : (⨆ n : ℕ, f n k) = g k := iSup_eq_of_tendsto (hmono k) (hlim k)
  have h_tend_lint : Tendsto (fun n => ∫⁻ k, f n k ∂μ) atTop (𝓝 (∫⁻ k, (⨆ n, f n k) ∂μ)) := by
    have hmeas : ∀ n, Measurable fun k : β => f n k := fun _ _ _ ↦ trivial
    have hmono_fn : Monotone (fun n => fun k : β => f n k) := fun _ _ hnm k ↦ hmono k hnm
    simpa [lintegral_iSup hmeas hmono_fn] using
      tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono fun k ↦ hmono k hmn
  simpa [μ, lintegral_count, hg_iSup] using h_tend_lint

lemma tendsto_tsum_of_monotone_convergence_nhdsGT_one
    {F : ℝ → ℕ → ℝ}
    (hF_nonneg : ∀ σ n, 0 ≤ F σ n)
    (hF_antitone : ∀ n, AntitoneOn (fun σ : ℝ => F σ n) (Set.Ioi (1 : ℝ)))
    (hF_tend : ∀ n, Tendsto (fun σ : ℝ => F σ n) (𝓝[>] (1 : ℝ)) (𝓝 (F 1 n)))
    (hSumm : ∀ σ, 1 < σ → Summable (fun n : ℕ => F σ n))
    (hbounded :
      BoundedAtFilter (𝓝[>] (1 : ℝ)) (fun σ : ℝ => (∑' n : ℕ, F σ n))) :
    Tendsto (fun σ : ℝ => ∑' n : ℕ, F σ n) (𝓝[>] (1 : ℝ)) (𝓝 (∑' n : ℕ, F 1 n)) := by
  let T : ℝ → ℝ := fun σ => ∑' n : ℕ, F σ n
  have hT_antitone : AntitoneOn T (Set.Ioi (1 : ℝ)) := fun a ha b hb hab ↦
    (hSumm b hb).tsum_le_tsum_of_inj (fun n ↦ n) (fun _ _ h ↦ h) (fun c hc ↦ (hc ⟨c, rfl⟩).elim)
      (fun n ↦ hF_antitone n ha hb hab) (hSumm a ha)
  have hT_bdd : BddAbove (T '' Set.Ioi (1 : ℝ)) := by
    obtain ⟨C, hC⟩ := isBigO_iff.1 hbounded
    have hC' : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), T σ ≤ C := by
      filter_upwards [hC] with σ hσ
      calc T σ ≤ |T σ| := le_abs_self _
        _ = ‖T σ‖ := (Real.norm_eq_abs _).symm
        _ ≤ C * ‖(1 : ℝ → ℝ) σ‖ := hσ
        _ = C := by simp
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_inf_iff_superset.1 hC'
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hIoi_sub : Set.Ioi (1 : ℝ) ⊆ V := Filter.mem_principal.mp hV
    have hUsub : U ∩ Set.Ioi (1 : ℝ) ⊆ {σ : ℝ | T σ ≤ C} := fun σ hσ ↦ hUV ⟨hσ.1, hIoi_sub hσ.2⟩
    have hσ0_Ioi : 1 + ε / 2 ∈ Set.Ioi (1 : ℝ) := by simp [half_pos hε]
    have hσ0_leC : T (1 + ε / 2) ≤ C :=
      hUsub ⟨hball (by simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hε)]; exact half_lt_self hε), hσ0_Ioi⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨σ, hσIoi, rfl⟩
    by_cases hσlt : σ < 1 + ε / 2
    · exact hUsub ⟨hball (by
        simp only [Metric.mem_ball, Real.dist_eq]
        rw [abs_of_pos (sub_pos.2 (Set.mem_Ioi.mp hσIoi))]
        linarith [half_lt_self hε]), hσIoi⟩
    · exact (hT_antitone hσ0_Ioi hσIoi (le_of_not_gt hσlt)).trans hσ0_leC
  have hT_tend_sup : Tendsto T (𝓝[>] (1 : ℝ)) (𝓝 (sSup (T '' Set.Ioi (1 : ℝ)))) :=
    hT_antitone.tendsto_nhdsGT hT_bdd
  let σseq : ℕ → ℝ := fun k => 1 + 1 / (k + 1 : ℝ)
  have hσseq_mem (k) : σseq k ∈ Set.Ioi (1 : ℝ) := by
    simp only [σseq, Set.mem_Ioi, lt_add_iff_pos_right]
    positivity
  have hσseq_tend_nhds : Tendsto σseq atTop (𝓝 (1 : ℝ)) := by
    have : Tendsto (fun k : ℕ => (1 : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    simp only [add_zero] at this
    convert this using 1; ext k; simp [σseq, one_div]
  have hσseq_tend_nhdsWithin : Tendsto σseq atTop (𝓝[>] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσseq_tend_nhds
      (.of_forall hσseq_mem)
  have hσseq_antitone : Antitone σseq := fun k₁ k₂ hk ↦ by simp only [σseq]; gcongr
  have hmono_seq (n) : Monotone (fun k => F (σseq k) n) := fun k₁ k₂ hk ↦
    hF_antitone n (hσseq_mem k₂) (hσseq_mem k₁) (hσseq_antitone hk)
  have htend_seq (n) : Tendsto (fun k => F (σseq k) n) atTop (𝓝 (F 1 n)) :=
    (hF_tend n).comp hσseq_tend_nhdsWithin
  have hTseq : Tendsto (fun k : ℕ => T (σseq k)) atTop (𝓝 (T 1)) := by
    have hsum1 : Summable (fun n : ℕ => F (1 : ℝ) n) := by
      obtain ⟨C, hC⟩ := hT_bdd
      refine summable_of_sum_range_le (hF_nonneg 1) fun m ↦ le_of_tendsto
        (tendsto_finsetSum _ fun i _ ↦ hF_tend i)
        (eventually_of_mem self_mem_nhdsWithin fun σ hσ ↦
          ((hSumm σ hσ).sum_le_tsum _ (fun n _ ↦ hF_nonneg σ n)).trans (hC ⟨σ, hσ, rfl⟩))
    have hg_ne_top : (∑' n : ℕ, ENNReal.ofReal (F 1 n)) ≠ ⊤ := hsum1.tsum_ofReal_ne_top
    have hENN : Tendsto (fun k => ∑' n, ENNReal.ofReal (F (σseq k) n)) atTop
        (𝓝 (∑' n, ENNReal.ofReal (F 1 n))) :=
      tendsto_tsum_of_monotone_convergence (fun n _ _ hk ↦ ENNReal.ofReal_le_ofReal (hmono_seq n hk))
        (fun n ↦ ENNReal.tendsto_ofReal (htend_seq n))
    have hrew (σ) : (∑' n, ENNReal.ofReal (F σ n)).toReal = ∑' n, F σ n := by
      rw [ENNReal.tsum_toReal_eq (fun n ↦ by simp)]
      exact tsum_congr fun n ↦ by simp [hF_nonneg σ n]
    simp only [T, ← hrew]; exact (ENNReal.tendsto_toReal hg_ne_top).comp hENN
  have hsSup_eq : sSup (T '' Set.Ioi (1 : ℝ)) = T 1 :=
    tendsto_nhds_unique (hT_tend_sup.comp hσseq_tend_nhdsWithin) hTseq
  simpa [T, hsSup_eq] using hT_tend_sup

lemma limiting_fourier_variant_lim1_aux
    {f : ℕ → ℝ} {x : ℝ} (ψ : CS 2 ℂ)
    (hpos : 0 ≤ f)
    (hf : ∀ (σ : ℝ), 1 < σ → Summable (nterm f σ))
    (hψpos : ∀ y, 0 ≤ (𝓕 (ψ : ℝ → ℂ) y).re ∧ (𝓕 (ψ : ℝ → ℂ) y).im = 0) :
    ∀ (σ : ℝ), 1 < σ →
      Summable (fun n : ℕ =>
        (if n = 0 then 0 else f n / ((n : ℝ) ^ σ)) *
          (𝓕 ψ.toFun (1 / (2 * π) * Real.log ((n : ℝ) / x))).re) := by
  intro σ hσ
  let y : ℕ → ℝ := fun n => (1 / (2 * π)) * Real.log ((n : ℝ) / x)
  let W : ℕ → ℝ := fun n => (𝓕 ψ.toFun (y n)).re
  let base : ℕ → ℝ := fun n => if n = 0 then 0 else f n / ((n : ℝ) ^ σ)
  obtain ⟨C, hC⟩ := decay_bounds_cor (W21.ofCS2 ψ)
  have hC_nonneg : 0 ≤ C := (norm_nonneg _).trans ((hC 0).trans (by simp))
  have hW_nonneg (n : ℕ) : 0 ≤ W n := (hψpos (y n)).1
  have hnorm_four (n : ℕ) : ‖𝓕 ψ.toFun (y n)‖ = W n := by
    have him0 : (𝓕 ψ.toFun (y n)).im = 0 := (hψpos (y n)).2
    rw [show 𝓕 ψ.toFun (y n) = W n by exact Complex.ext rfl him0]
    simp [abs_of_nonneg (hW_nonneg n)]
  have hW_le_C (n : ℕ) : W n ≤ C := by
    rw [← hnorm_four]; exact (hC (y n)).trans (div_le_self hC_nonneg (by nlinarith [sq_nonneg (y n)]))
  have hbase_summ : Summable base := by
    convert hf σ hσ using 1; ext n
    by_cases hn : n = 0 <;> simp [nterm, base, hn, Real.norm_eq_abs, abs_of_nonneg (hpos n)]
  refine (hbase_summ.mul_left C).of_norm_bounded fun n ↦ ?_
  by_cases hn : n = 0
  · simp [base, hn]
  · have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hbase_nonneg : 0 ≤ base n := by
      simp only [base, hn, if_false]
      exact div_nonneg (hpos n) (Real.rpow_pos_of_pos hnpos σ).le
    calc |base n * W n| = base n * W n := abs_of_nonneg (mul_nonneg hbase_nonneg (hW_nonneg n))
      _ ≤ base n * C := mul_le_mul_of_nonneg_left (hW_le_C n) hbase_nonneg
      _ = C * base n := mul_comm _ _

theorem limiting_fourier_variant_lim1
    {f : ℕ → ℝ} {x : ℝ} {ψ : CS 2 ℂ}
    (hpos : 0 ≤ f)
    (hψpos : ∀ y, 0 ≤ (𝓕 (ψ : ℝ → ℂ) y).re ∧ (𝓕 (ψ : ℝ → ℂ) y).im = 0)
    (S : ℝ → ℂ)
    (hSdef :
      ∀ σ' : ℝ,
        S σ' =
          ∑' n : ℕ,
            term (fun n ↦ (f n : ℂ)) (σ' : ℝ) n *
              𝓕 ψ.toFun (π⁻¹ * 2⁻¹ * Real.log ((n : ℝ) / x)))
    (hbounded : BoundedAtFilter (𝓝[>] (1 : ℝ)) (fun σ' : ℝ => ‖S σ'‖))
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) :
    Tendsto
      (fun σ' : ℝ =>
        ∑' n : ℕ,
          term (fun n ↦ (f n : ℂ)) (σ' : ℝ) n *
            𝓕 ψ.toFun (π⁻¹ * 2⁻¹ * Real.log ((n : ℝ) / x)))
      (𝓝[>] (1 : ℝ))
      (𝓝
        (∑' n : ℕ,
          (f n : ℂ) / (n : ℂ) *
            𝓕 ψ.toFun (π⁻¹ * 2⁻¹ * Real.log ((n : ℝ) / x)))) := by

  let y : ℕ → ℝ := fun n => (π⁻¹ * 2⁻¹) * Real.log ((n : ℝ) / x)
  let w : ℕ → ℝ := fun n => (𝓕 ψ.toFun (y n)).re

  have hw_nonneg : ∀ n, 0 ≤ w n := by
    intro n
    exact (hψpos (y n)).1

  have hFour_eq_ofReal : ∀ n, 𝓕 ψ.toFun (y n) = Complex.ofReal (w n) := by
    intro n
    have h := hψpos (y n)
    refine Complex.ext ?_ ?_
    · simp [w]
    · simp [w, h.2]

  let rterm : ℝ → ℕ → ℝ :=
    fun σ n =>
      if h0 : n = 0 then 0 else (f n) / ((n : ℝ) ^ σ) * (w n)

  have summand_eq_ofReal :
      ∀ (σ : ℝ) (n : ℕ),
        term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n)
          = Complex.ofReal (rterm σ n) := by
    intro σ n
    by_cases hn : n = 0
    · subst hn
      simp [rterm, y]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hn0 : 0 ≤ (n : ℝ) := le_of_lt hnpos
      have hcpow :
          ( (n : ℂ) ^ ((σ : ℝ) : ℂ) ) = ( ( (n : ℝ) ^ σ : ℝ) : ℂ ) := by
        simpa using (Complex.ofReal_cpow hn0 σ).symm
      have hpow_ne : ((n : ℝ) ^ σ) ≠ 0 := by
        exact (ne_of_gt (Real.rpow_pos_of_pos hnpos σ))
      calc
        term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n)
            =
          ((f n : ℂ) / ((n : ℂ) ^ ((σ : ℝ) : ℂ))) * ( (w n : ℝ) : ℂ ) := by
            simp [term, LSeries.term, hn, hFour_eq_ofReal]
        _ =
          ((f n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)) * ((w n : ℝ) : ℂ) := by
            simp [hcpow]
        _ =
          (( (f n : ℝ) : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)) * ((w n : ℝ) : ℂ) := by
            simp
        _ =
          ( ( (f n : ℝ) / ((n : ℝ) ^ σ) : ℝ) : ℂ ) * ((w n : ℝ) : ℂ) := by
            simp [Complex.ofReal_div]
        _ =
          ( ( (f n : ℝ) / ((n : ℝ) ^ σ) * (w n) : ℝ ) : ℂ ) := by
            simp [Complex.ofReal_mul]
        _ =
          Complex.ofReal (rterm σ n) := by
            simp [rterm, hn]

  let T : ℝ → ℝ := fun σ => ∑' n, rterm σ n

  have tsum_eq_ofReal_T : ∀ σ : ℝ,
      (∑' n : ℕ, term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n))
        = Complex.ofReal (T σ) := by
    intro σ
    have hcongr :
        (∑' n : ℕ, term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n))
          = ∑' n : ℕ, (Complex.ofReal (rterm σ n)) := by
      refine tsum_congr ?_
      intro n
      simpa using (summand_eq_ofReal σ n)

    calc
      (∑' n : ℕ, term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n))
          = ∑' n : ℕ, (Complex.ofReal (rterm σ n)) := hcongr
      _ = Complex.ofReal (∑' n : ℕ, rterm σ n) := by
            simpa using (Complex.ofReal_tsum (fun n : ℕ => rterm σ n)).symm
      _ = Complex.ofReal (T σ) := by rfl

  have hS_ofReal_T : ∀ σ : ℝ, S σ = Complex.ofReal (T σ) := by
    intro σ
    simpa [hSdef σ, y] using (tsum_eq_ofReal_T σ)

  have rterm_nonneg : ∀ σ n, 0 ≤ rterm σ n := by
    intro σ n
    by_cases hn : n = 0
    · subst hn; simp [rterm]
    · have hf : 0 ≤ f n := hpos n
      have hw : 0 ≤ w n := hw_nonneg n
      have hnpos : 0 < (n : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hden : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hnpos σ
      have : 0 ≤ (f n) / ((n : ℝ) ^ σ) := div_nonneg hf (le_of_lt hden)
      simp [rterm, hn, mul_nonneg this hw]

  have T_nonneg : ∀ σ, 0 ≤ T σ := by
    intro σ
    exact tsum_nonneg (fun n => rterm_nonneg σ n)

  have hT_eq_normS : ∀ σ, T σ = ‖S σ‖ := by
    intro σ
    have := hS_ofReal_T σ
    calc
      T σ = ‖Complex.ofReal (T σ)‖ := by simp [abs_of_nonneg (T_nonneg σ)]
      _ = ‖S σ‖ := by simp [this]

  have hboundedT : BoundedAtFilter (𝓝[>] (1 : ℝ)) (fun σ : ℝ => T σ) := by
    have : (fun σ : ℝ => T σ) = (fun σ : ℝ => ‖S σ‖) := by
      funext σ; exact hT_eq_normS σ
    simpa [this] using hbounded

  have rterm_antitone : ∀ n, AntitoneOn (fun σ => rterm σ n) (Set.Ioi 1) := by
    intro n σ₁ hσ₁ σ₂ hσ₂ hσ₁₂
    by_cases hn : n = 0
    · subst hn; simp [rterm]
    · have hf : 0 ≤ f n := hpos n
      have hw : 0 ≤ w n := hw_nonneg n
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      have hpow : (n : ℝ) ^ σ₁ ≤ (n : ℝ) ^ σ₂ :=
        Real.rpow_le_rpow_of_exponent_le hn1 hσ₁₂
      have hinv :
      (1 / ((n : ℝ) ^ σ₂)) ≤ (1 / ((n : ℝ) ^ σ₁)) := by
        have hpos1 : 0 < (n : ℝ) ^ σ₁ := Real.rpow_pos_of_pos hnpos σ₁
        exact one_div_le_one_div_of_le hpos1 hpow
      have hinv_inv : ((n : ℝ) ^ σ₂)⁻¹ ≤ ((n : ℝ) ^ σ₁)⁻¹ := by
        simpa [one_div] using hinv
      have hmul1 :
          (f n) * (((n : ℝ) ^ σ₂)⁻¹) ≤ (f n) * (((n : ℝ) ^ σ₁)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_inv hf
      have hmul2 :
          ((f n) * (((n : ℝ) ^ σ₂)⁻¹)) * (w n)
            ≤ ((f n) * (((n : ℝ) ^ σ₁)⁻¹)) * (w n) :=
        mul_le_mul_of_nonneg_right hmul1 hw
      simpa [rterm, hn, div_eq_mul_inv, mul_assoc] using hmul2

  have rterm_tend : ∀ n, Tendsto (fun σ : ℝ => rterm σ n) (𝓝[>] (1 : ℝ)) (𝓝 (rterm 1 n)) := by
    intro n
    have hterm :
        Tendsto (fun σ : ℝ => term (fun n ↦ (f n : ℂ)) (σ : ℝ) n)
          (𝓝[>] (1 : ℝ)) (𝓝 ((f n : ℂ) / (n : ℂ))) := by
      by_cases hn : n = 0
      · subst hn
        simp [term, LSeries.term]
      · have hden :
            Tendsto (fun σ : ℝ => ((n : ℂ) ^ ((σ : ℝ) : ℂ))) (𝓝[>] (1 : ℝ)) (𝓝 ((n : ℂ) ^ (1 : ℂ))) := by
          simpa using ((continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).const_cpow

        have hden' :
            Tendsto (fun σ : ℝ => ((n : ℂ) ^ ((σ : ℝ) : ℂ))) (𝓝[>] (1 : ℝ)) (𝓝 (n : ℂ)) := by
          simpa using hden

        have hnC : (n : ℂ) ≠ 0 := by
          exact_mod_cast hn

        have hterm :
            Tendsto (fun σ : ℝ => term (fun n ↦ (f n : ℂ)) (σ : ℝ) n)
              (𝓝[>] (1 : ℝ)) (𝓝 ((f n : ℂ) / (n : ℂ))) := by
          have hnC : (n : ℂ) ≠ 0 := by
            exact_mod_cast hn
          simp only [term, LSeries.term, hn, ↓reduceIte]
          change Tendsto (((fun _ : ℝ => (f n : ℂ)) /
              fun σ : ℝ => (n : ℂ) ^ ((σ : ℝ) : ℂ)))
            (𝓝[>] (1 : ℝ)) (𝓝 ((f n : ℂ) / (n : ℂ)))
          exact tendsto_const_nhds.div hden' hnC
        exact hterm

    have hsummand :
        Tendsto
          (fun σ : ℝ =>
            term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n))
          (𝓝[>] (1 : ℝ))
          (𝓝 (((f n : ℂ) / (n : ℂ)) * 𝓕 ψ.toFun (y n))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hterm.mul_const (𝓕 ψ.toFun (y n)))

    have hre : ∀ σ, rterm σ n =
        (term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n)).re := by
      intro σ
      have := congrArg Complex.re (summand_eq_ofReal σ n)
      simpa [Complex.ofReal_re] using this.symm

    have hRe : Tendsto
        (fun σ : ℝ =>
          (term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n)).re)
        (𝓝[>] (1 : ℝ))
        (𝓝 ((((f n : ℂ) / (n : ℂ)) * 𝓕 ψ.toFun (y n)).re)) :=
      (continuous_re.tendsto _).comp hsummand

    have hlimit_re :
      (f n / (n : ℝ)) * (𝓕 ψ.toFun (y n)).re = rterm 1 n := by
      have h0 :
          (term (fun n ↦ (f n : ℂ)) (1 : ℝ) n * 𝓕 ψ.toFun (y n)).re = rterm 1 n := by
        have := congrArg Complex.re (summand_eq_ofReal (σ := (1 : ℝ)) n)
        simpa [Complex.ofReal_re] using this

      by_cases hn : n = 0
      · subst hn
        simp [rterm, y]
      · have h1 :
            (term (fun n ↦ (f n : ℂ)) (1 : ℝ) n * 𝓕 ψ.toFun (y n)).re
              = (f n / (n : ℝ)) * (𝓕 ψ.toFun (y n)).re := by
          simp [Complex.mul_re, term, LSeries.term, hn, y,
                (hψpos (y n)).2]

        exact (h1.symm.trans h0)

    simpa [hre, hlimit_re] using hRe

  have hSumm_rterm : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ => rterm σ n) := by
    simpa [rterm] using limiting_fourier_variant_lim1_aux (ψ := ψ)
      (f := f) (x := x) hpos hf hψpos

  have hT_tend :
      Tendsto T (𝓝[>] (1 : ℝ)) (𝓝 (T 1)) := by
    have :
        Tendsto (fun σ : ℝ => ∑' n : ℕ, rterm σ n)
          (𝓝[>] (1 : ℝ))
          (𝓝 (∑' n : ℕ, rterm (1 : ℝ) n)) := by
      refine tendsto_tsum_of_monotone_convergence_nhdsGT_one
        (F := rterm)
        (hF_nonneg := rterm_nonneg)
        (hF_antitone := rterm_antitone)
        (hF_tend := rterm_tend)
        (hSumm := hSumm_rterm)
        (hbounded := hboundedT)

    simpa [T] using this

  have hToReal :
      Tendsto (fun σ => Complex.ofReal (T σ)) (𝓝[>] (1 : ℝ)) (𝓝 (Complex.ofReal (T 1))) :=
    (continuous_ofReal.tendsto _).comp hT_tend

  have hsource :
      (fun σ : ℝ =>
        ∑' n : ℕ,
          term (fun n ↦ (f n : ℂ)) (σ : ℝ) n * 𝓕 ψ.toFun (y n))
        = fun σ : ℝ => Complex.ofReal (T σ) := by
    funext σ
    exact (tsum_eq_ofReal_T σ)

  have hσ1 :
    (∑' n : ℕ, term (fun n ↦ (f n : ℂ)) (↑(1:ℝ)) n * 𝓕 ψ.toFun (y n))
      = (↑(T 1) : ℂ) :=
    by simpa using (tsum_eq_ofReal_T (σ := (1:ℝ)))
  have hterm1 :
      ∀ n : ℕ, term (fun n ↦ (f n : ℂ)) (1 : ℂ) n = (f n : ℂ) / (n : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [term, LSeries.term]
    · simp [term, LSeries.term, hn]

  have hrewrite :
      (∑' n : ℕ,
        term (fun n ↦ (f n : ℂ)) (1 : ℂ) n * 𝓕 ψ.toFun (y n))
        =
      (∑' n : ℕ,
        (f n : ℂ) / (n : ℂ) * 𝓕 ψ.toFun (y n)) := by
    refine tsum_congr ?_
    intro n
    simp [hterm1 n]

  have htarget :
      (∑' n : ℕ,
        (f n : ℂ) / (n : ℂ) * 𝓕 ψ.toFun (y n))
        = (↑(T 1) : ℂ) := by
    exact (hrewrite.symm.trans hσ1)

  simpa [hsource, htarget, y] using hToReal

lemma limiting_fourier_variant
    (hpos : 0 ≤ f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (ψ : CS 2 ℂ)
    (hψpos : ∀ y, 0 ≤ (𝓕 (ψ : ℝ → ℂ) y).re ∧ (𝓕 (ψ : ℝ → ℂ) y).im = 0)
    (hx : 0 < x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l2 := limiting_fourier_lim2_gt_zero (A := A) (x := x) ψ hx
  have l3 := limiting_fourier_lim3_gt_zero (G := G) (x := x) hG ψ hx

  let S : ℝ → ℂ := fun σ' =>
    ∑' n : ℕ,
      term (fun n ↦ (f n : ℂ)) σ' n *
        𝓕 ψ.toFun (1 / (2 * π) * Real.log ((n : ℝ) / x))
  let Pole : ℝ → ℂ := fun σ' =>
    (A : ℂ) * ((x ^ (1 - σ') : ℝ) : ℂ) *
      ∫ u in Set.Ici (-Real.log x),
        (rexp (-u * (σ' - 1)) : ℂ) *
          𝓕 (W21.ofCS2 ψ).toFun (u / (2 * π))
  let RHS : ℝ → ℂ := fun σ' =>
    ∫ t : ℝ, G (σ' + t * I) * ψ.toFun t * (x : ℂ) ^ (t * I)

  have haux :
    (fun σ' ↦
        ∑' (n : ℕ),
          term (fun n ↦ (f n : ℂ)) (σ' : ℂ) n *
            𝓕 ψ.toFun (π⁻¹ * 2⁻¹ * Real.log ((n : ℝ) / x))
        - (A : ℂ) * ((x ^ (1 - σ') : ℝ) : ℂ) *
          ∫ (u : ℝ) in Ici (-Real.log x),
            cexp (-( (u : ℂ) * ((σ' : ℂ) - 1))) *
              𝓕 (W21.ofCS2 ψ).toFun (u / (2 * π)))
      =ᶠ[𝓝[>] (1 : ℝ)]
    (fun σ' ↦
      ∫ (t : ℝ), G ((σ' : ℂ) + (t : ℂ) * I) * ψ.toFun t * (x : ℂ) ^ ((t : ℂ) * I)) := by
    rw [Filter.EventuallyEq]

    refine eventually_nhdsWithin_of_forall ?_
    intro σ' hσ'
    have hσ' : (1 : ℝ) < σ' := by
      simpa [Set.mem_Ioi] using hσ'
    simpa using (limiting_fourier_aux_gt_zero (G := G) (f := f) (A := A) hG' hf ψ hx σ' hσ')

  have haux' :
    (fun σ' : ℝ => S σ') =ᶠ[𝓝[>] (1 : ℝ)] (fun σ' : ℝ => RHS σ' + Pole σ') := by
    rw [Filter.EventuallyEq] at haux ⊢
    filter_upwards [haux] with σ' hσ'
    have hσ'' : S σ' - Pole σ' = RHS σ' := by
      simpa [S, Pole, RHS] using hσ'
    have hadd : (S σ' - Pole σ') + Pole σ' = RHS σ' + Pole σ' :=
      congrArg (fun z : ℂ => z + Pole σ') hσ''
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hadd

  let Pole₁ : ℂ := (A : ℂ) * ∫ u in Set.Ici (-Real.log x), 𝓕 (W21.ofCS2 ψ).toFun (u / (2 * π))
  let RHS₁ : ℂ := ∫ t : ℝ, G (1 + (t : ℂ) * I) * ψ.toFun t * (x : ℂ) ^ ((t : ℂ) * I)

  have hRHS_le :
      ∀ᶠ σ' : ℝ in 𝓝[>] (1 : ℝ), ‖RHS σ'‖ ≤ ‖RHS₁‖ + 1 := by
    have hball : Metric.ball RHS₁ (1 : ℝ) ∈ 𝓝 RHS₁ := by
      simpa using (Metric.ball_mem_nhds (x := RHS₁) (ε := (1 : ℝ)) (by norm_num))
    have hpre : {σ' : ℝ | RHS σ' ∈ Metric.ball RHS₁ (1 : ℝ)} ∈ (𝓝[>] (1 : ℝ)) :=
      l3 hball
    filter_upwards [hpre] with σ' hmem
    have hdist' : dist (RHS σ') RHS₁ < (1 : ℝ) := by
      simpa [Metric.mem_ball] using hmem
    have hdist : ‖RHS σ' - RHS₁‖ < (1 : ℝ) := by
      simpa [dist_eq_norm] using hdist'
    have htri : ‖RHS σ'‖ ≤ ‖RHS₁‖ + ‖RHS σ' - RHS₁‖ := by
      have h := norm_add_le (RHS σ' - RHS₁) RHS₁
      simpa [sub_add_cancel, add_comm, add_left_comm, add_assoc] using h
    have hle : ‖RHS₁‖ + ‖RHS σ' - RHS₁‖ ≤ ‖RHS₁‖ + (1 : ℝ) := by
      exact add_le_add_right (le_of_lt hdist) ‖RHS₁‖
    exact htri.trans hle

  have hPole_le :
    ∀ᶠ σ' : ℝ in 𝓝[>] (1 : ℝ), ‖Pole σ'‖ ≤ ‖Pole₁‖ + 1 := by
    have hball : Metric.ball Pole₁ 1 ∈ 𝓝 Pole₁ := by
      simpa using (Metric.ball_mem_nhds Pole₁ (by norm_num : (0 : ℝ) < 1))
    have hpre : {σ' : ℝ | Pole σ' ∈ Metric.ball Pole₁ 1} ∈ (𝓝[>] (1 : ℝ)) := l2 hball
    filter_upwards [hpre] with σ' hmem
    have hdist : ‖Pole σ' - Pole₁‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hmem
    have htri : ‖Pole σ'‖ ≤ ‖Pole₁‖ + ‖Pole σ' - Pole₁‖ := by
      have hdecomp : Pole σ' = Pole₁ + (Pole σ' - Pole₁) := by abel
      have hnorm_eq : ‖Pole σ'‖ = ‖Pole₁ + (Pole σ' - Pole₁)‖ := by
        simp [congrArg (fun z : ℂ => ‖z‖) hdecomp]
      calc
        ‖Pole σ'‖ = ‖Pole₁ + (Pole σ' - Pole₁)‖ := hnorm_eq
        _ ≤ ‖Pole₁‖ + ‖Pole σ' - Pole₁‖ := norm_add_le _ _
    have hdist_le : ‖Pole σ' - Pole₁‖ ≤ 1 := le_of_lt hdist
    have hsum : ‖Pole₁‖ + ‖Pole σ' - Pole₁‖ ≤ ‖Pole₁‖ + 1 := by
      simpa [add_comm, add_left_comm, add_assoc] using (add_le_add_left hdist_le ‖Pole₁‖)
    exact htri.trans hsum

  have hS_le :
      ∀ᶠ σ' : ℝ in 𝓝[>] (1 : ℝ),
        ‖S σ'‖ ≤ (‖RHS₁‖ + 1) + (‖Pole₁‖ + 1) := by
    rw [Filter.EventuallyEq] at haux'
    filter_upwards [haux', hRHS_le, hPole_le] with σ' hEq hR hP
    calc
      ‖S σ'‖ = ‖RHS σ' + Pole σ'‖ := by simp [hEq]
      _ ≤ ‖RHS σ'‖ + ‖Pole σ'‖ := norm_add_le _ _
      _ ≤ (‖RHS₁‖ + 1) + (‖Pole₁‖ + 1) := by
        exact add_le_add hR hP

  have hbounded : BoundedAtFilter (𝓝[>] (1 : ℝ)) (fun σ' : ℝ => ‖S σ'‖) := by
    let C : ℝ := ‖RHS₁‖ + 1 + (‖Pole₁‖ + 1)
    simp only [BoundedAtFilter, Asymptotics.IsBigO, Asymptotics.IsBigOWith]
    refine ⟨C, ?_⟩
    filter_upwards [hS_le] with σ' hσ'
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (S σ'))] using hσ'

  have hcoef : (1 / (2 * π) : ℝ) = (π⁻¹ * 2⁻¹ : ℝ) := by field_simp [pi_ne_zero]

  have l1 :=
    limiting_fourier_variant_lim1
      (f := f) (x := x) (ψ := ψ)
      hpos hψpos
      (S := S)
      (hSdef := by
        intro σ
        simp [S, hcoef] )
      hbounded
      hf
  have l1S :
    Tendsto S (𝓝[>] (1 : ℝ))
      (𝓝 (∑' n : ℕ, (f n : ℂ) / (n : ℂ) * 𝓕 ψ.toFun (1 / (2 * π) * Real.log (↑n / x)))) := by
    simpa [S, hcoef] using l1

  have l12 : Tendsto (fun σ' : ℝ => S σ' - Pole σ') (𝓝[>] (1 : ℝ))
    (𝓝 ((∑' n : ℕ, (f n : ℂ) / (n : ℂ) * 𝓕 ψ.toFun (1 / (2 * π) * Real.log (↑n / x))) - Pole₁)) :=
  l1S.sub l2

  have hPole : (Pole : ℝ → ℂ) =ᶠ[𝓝[>] (1 : ℝ)] Pole := by simp
  have haux_sub :
    (fun σ' : ℝ => S σ' - Pole σ') =ᶠ[𝓝[>] (1 : ℝ)] RHS := by
    filter_upwards [haux'] with σ' hσ'
    calc
      S σ' - Pole σ'
          = (RHS σ' + Pole σ') - Pole σ' := by simp [hσ']
      _   = RHS σ' := by simp
  have hlim :=
    tendsto_nhds_unique_of_eventuallyEq (l1S.sub l2) l3 haux_sub

  simpa [Pole₁, RHS₁] using hlim

lemma norm_mul_integral_Ici_le_integral_norm
    (A : ℂ) (F : ℝ → ℂ) (a : ℝ)
    (hF : IntegrableOn F (Set.Ici a))
    (hnorm : Integrable (fun u : ℝ => ‖F u‖)) :
    ‖A * (∫ u in Set.Ici a, F u)‖ ≤ ‖A‖ * (∫ u : ℝ, ‖F u‖) := by
  have hmul : ‖A * (∫ u in Set.Ici a, F u)‖ = ‖A‖ * ‖∫ u in Set.Ici a, F u‖ := by
    simp
  have hnormI :
      ‖∫ u in Set.Ici a, F u‖ ≤ ∫ u in Set.Ici a, ‖F u‖ := by
    have _ : Integrable F (Measure.restrict volume (Set.Ici a)) := hF
    have h :
        ‖∫ u, F u ∂Measure.restrict volume (Set.Ici a)‖
          ≤ ∫ u, ‖F u‖ ∂Measure.restrict volume (Set.Ici a) :=
      norm_integral_le_integral_norm (μ := Measure.restrict volume (Set.Ici a)) (f := F)
    simpa using h

  have hdom :
      (∫ u in Set.Ici a, ‖F u‖) ≤ ∫ u : ℝ, ‖F u‖ := by
    have hEq :
        (∫ u in Set.Ici a, ‖F u‖) =
          ∫ u : ℝ, Set.indicator (Set.Ici a) (fun u => ‖F u‖) u := by
      have h := (integral_indicator (μ := (volume : Measure ℝ))
        (s := Set.Ici a) (f := fun u => ‖F u‖))
      have h' := h measurableSet_Ici
      simpa using h'.symm
    have hind_int :
        Integrable (Set.indicator (Set.Ici a) (fun u => ‖F u‖)) :=
      hnorm.indicator measurableSet_Ici
    have hpoint :
        Set.indicator (Set.Ici a) (fun u => ‖F u‖)
            ≤ᵐ[volume] (fun u : ℝ => ‖F u‖) := by
      filter_upwards with u
      by_cases hu : u ∈ Set.Ici a
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    have hmono :=
        integral_mono_ae (μ := (volume : Measure ℝ))
          hind_int hnorm hpoint
    simpa [hEq] using hmono

  calc
    ‖A * (∫ u in Set.Ici a, F u)‖
        = ‖A‖ * ‖∫ u in Set.Ici a, F u‖ := hmul
    _   ≤ ‖A‖ * (∫ u in Set.Ici a, ‖F u‖) :=
      mul_le_mul_of_nonneg_left hnormI (by simp)
    _   ≤ ‖A‖ * (∫ u : ℝ, ‖F u‖) :=
      mul_le_mul_of_nonneg_left hdom (by simp)

lemma fourier_decay_of_CS2
    (ψ : CS 2 ℂ) :
    ∃ C : ℝ, ∀ u : ℝ, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  let ψ' : W21 := (ψ : W21)
  obtain ⟨C, hC⟩ :
      ∃ C : ℝ, ∀ u : ℝ, ‖𝓕 (ψ' : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
    simpa using (decay_bounds_cor (ψ := ψ'))
  refine ⟨C, ?_⟩
  intro u
  simpa [ψ'] using (hC u)

lemma integrable_norm_fourier_scaled_of_CS2
    (ψ : CS 2 ℂ) :
    Integrable (fun u : ℝ => ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖) := by
  obtain ⟨C, hdecay⟩ := fourier_decay_of_CS2 (ψ := ψ)
  have hC_nonneg : 0 ≤ C := by
    have h0 := hdecay 0
    have hnorm : 0 ≤ ‖𝓕 (ψ : ℝ → ℂ) 0‖ := norm_nonneg _
    have hC' : ‖𝓕 (ψ : ℝ → ℂ) 0‖ ≤ C := by simpa using h0
    exact hnorm.trans hC'
  have hmaj_int : Integrable (fun u : ℝ => (C : ℝ) / (1 + (u / (2 * Real.pi))^2)) := by
    have hbase : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
    have hscale :
        Integrable (fun u : ℝ => (1 + (u / (2 * Real.pi)) ^ 2)⁻¹) :=
      hbase.comp_div (by nlinarith [Real.pi_pos])
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, pow_two] using
      hscale.const_mul C
  have hle :
      (fun u : ℝ => ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖)
        ≤ᵐ[volume]
      (fun u : ℝ => (C : ℝ) / (1 + (u / (2 * Real.pi))^2)) := by
    refine Filter.Eventually.of_forall ?_
    intro u
    simpa using (hdecay (u / (2 * Real.pi)))
  have hle_norm :
      (fun u : ℝ => ‖‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖‖)
        ≤ᵐ[volume]
      (fun u : ℝ => ‖(C : ℝ) / (1 + (u / (2 * Real.pi))^2)‖) := by
    refine hle.mono ?_
    intro u hu
    have hden_pos : 0 < 1 + (u / (2 * Real.pi)) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (C : ℝ) / (1 + (u / (2 * Real.pi))^2) :=
      div_nonneg hC_nonneg hden_pos.le
    have hleft_nonneg : 0 ≤ ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖ := norm_nonneg _
    have hbound : ‖‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖‖ ≤
        (C : ℝ) / (1 + (u / (2 * Real.pi))^2) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hleft_nonneg] using hu
    have hC_abs : |C| = C := abs_of_nonneg hC_nonneg
    have hden_abs : |1 + (u / (2 * Real.pi))^2| = 1 + (u / (2 * Real.pi))^2 := by
      have : 0 ≤ 1 + (u / (2 * Real.pi))^2 := by nlinarith
      simpa using abs_of_nonneg this
    have hnorm :
        ‖(C : ℝ) / (1 + (u / (2 * Real.pi))^2)‖ =
          (C : ℝ) / (1 + (u / (2 * Real.pi))^2) := by
      have hrec :
          ‖(C : ℝ) / (1 + (u / (2 * Real.pi))^2)‖ =
            |C| / |1 + (u / (2 * Real.pi))^2| := by
        simp [Real.norm_eq_abs]
      simp [hC_abs, hden_abs, hrec]
    simpa [hnorm] using hbound
  have hmaj_int_norm :
      Integrable (fun u : ℝ => ‖(C : ℝ) / (1 + (u / (2 * Real.pi))^2)‖) :=
    hmaj_int.norm
  have hmeas :
      AEStronglyMeasurable (fun u : ℝ => ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖) := by
    have hcont : Continuous fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) u := by
      simpa using continuous_FourierIntegral (ψ : W21)
    have hcont_scaled : Continuous fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi)) :=
      hcont.comp (by continuity)
    exact hcont_scaled.aestronglyMeasurable.norm
  exact hmaj_int_norm.mono' hmeas hle_norm

lemma exists_bound_norm_G_on_tsupport
    (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (ψ : CS 2 ℂ) :
    ∃ K : ℝ, ∀ t : ℝ, t ∈ tsupport (ψ : ℝ → ℂ) →
      ‖G (1 + t * Complex.I)‖ ≤ K := by
  let s : Set ℝ := tsupport (ψ : ℝ → ℂ)
  have hscompact : IsCompact s := by
    simpa [s] using (ψ.h2.isCompact : IsCompact (tsupport (ψ : ℝ → ℂ)))
  have hphi_cont : Continuous (fun t : ℝ => (1 : ℂ) + t * Complex.I) := by continuity
  have hphi_maps :
      Set.MapsTo (fun t : ℝ => (1 : ℂ) + t * Complex.I) s {z : ℂ | 1 ≤ z.re} := by
    intro t ht
    simp
  have hGcomp : ContinuousOn (fun t : ℝ => G ((1 : ℂ) + t * Complex.I)) s :=
    hG.comp hphi_cont.continuousOn hphi_maps
  have hnorm_contOn : ContinuousOn (fun t : ℝ => ‖G ((1 : ℂ) + t * Complex.I)‖) s := hGcomp.norm
  have hbdd : BddAbove ((fun t : ℝ => ‖G ((1 : ℂ) + t * Complex.I)‖) '' s) :=
    (hscompact.image_of_continuousOn hnorm_contOn).bddAbove
  refine ⟨sSup ((fun t : ℝ => ‖G ((1 : ℂ) + t * Complex.I)‖) '' s), ?_⟩
  intro t ht
  have : ‖G ((1 : ℂ) + t * Complex.I)‖ ∈
      (fun t : ℝ => ‖G ((1 : ℂ) + t * Complex.I)‖) '' s := ⟨t, ht, rfl⟩
  exact le_csSup hbdd this

lemma norm_integrand_le_K_mul_norm_psi
    {x K : ℝ}
    (hx : 0 < x)
    (hK : ∀ t : ℝ, t ∈ Function.support ψ → ‖G (1 + t * Complex.I)‖ ≤ K) :
    ∀ t : ℝ,
      ‖(G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖ ≤ K * ‖ψ t‖ := by
  intro t
  by_cases ht : t ∈ Function.support ψ
  · have hxnorm : ‖((x : ℂ) ^ (t * Complex.I))‖ = 1 := norm_x_cpow_it x t hx
    calc
      ‖(G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖
          = ‖G (1 + t * Complex.I)‖ * ‖ψ t‖ * ‖((x : ℂ) ^ (t * Complex.I))‖ := by
              simp [mul_left_comm, mul_comm]
      _   = ‖G (1 + t * Complex.I)‖ * ‖ψ t‖ * 1 := by simp [hxnorm]
      _   ≤ K * ‖ψ t‖ := by
            have hGle : ‖G (1 + t * Complex.I)‖ ≤ K := hK t ht
            have : ‖G (1 + t * Complex.I)‖ * ‖ψ t‖ ≤ K * ‖ψ t‖ :=
              mul_le_mul_of_nonneg_right hGle (norm_nonneg _)
            simpa [mul_assoc, mul_left_comm, mul_comm] using this
  · have hψ0 : ψ t = 0 := by
      by_contra hψ0
      exact ht (by simpa [Function.support] using hψ0)
    simp [hψ0, mul_comm]

lemma norm_error_integral_le
    (ψ : ℝ → ℂ) (x K : ℝ)
    (hGline_meas : Measurable (fun t : ℝ => G (1 + t * I)))
    (hψ_meas : AEStronglyMeasurable ψ)
    (hx : 0 < x)
    (hK : ∀ t : ℝ, t ∈ Function.support ψ → ‖G (1 + t * Complex.I)‖ ≤ K)
    (hψ : Integrable (fun t : ℝ => ‖ψ t‖) ) :
    ‖∫ t : ℝ, (G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖
      ≤ K * (∫ t : ℝ, ‖ψ t‖) := by
  have h1 : ‖∫ t : ℝ, (G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖
        ≤ ∫ t : ℝ, ‖(G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖ := by
    simpa using (norm_integral_le_integral_norm
        (f := fun t : ℝ => (G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))))
  have hmeas_main : AEStronglyMeasurable
        (fun t : ℝ => (G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))) := by
    have hG' : AEMeasurable fun t : ℝ => G (1 + t * Complex.I) := hGline_meas.aemeasurable
    have hψ_meas' : AEMeasurable ψ := hψ_meas.aemeasurable
    have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    have hx_ne' : NeZero (x : ℂ) := ⟨hx_ne⟩
    have hxpow_meas : AEMeasurable fun t : ℝ => ((x : ℂ) ^ (t * Complex.I)) := by
      have hcontℂ : Continuous fun z : ℂ => ((x : ℂ) ^ z) :=
        continuous_const_cpow (z := (x : ℂ))
      have hcont : Continuous fun t : ℝ => ((x : ℂ) ^ ((t : ℂ) * Complex.I)) :=
        hcontℂ.comp (by
          have h : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by
            exact (continuous_ofReal.mul continuous_const).congr fun t => rfl
          simpa [mul_comm] using h)
      exact hcont.measurable.aemeasurable
    have hGψ_meas : AEMeasurable fun t : ℝ => (G (1 + t * Complex.I)) * (ψ t) := hG'.mul hψ_meas'
    have htotal : AEMeasurable (fun t : ℝ =>
            (G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))) :=
      hGψ_meas.mul hxpow_meas
    exact htotal.aestronglyMeasurable
  have hpt : (fun t : ℝ =>
          ‖(G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖)
        ≤ᵐ[volume] (fun t : ℝ => K * ‖ψ t‖) := by
    refine Eventually.of_forall ?_
    intro t
    exact norm_integrand_le_K_mul_norm_psi (hx := hx) (hK := hK) t
  have hR : Integrable (fun t : ℝ => K * ‖ψ t‖) := hψ.const_mul K
  have hL : Integrable (fun t : ℝ =>
        ‖(G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖) := by
      have hpt_norm :
          (fun t : ℝ => ‖‖(G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖‖)
            ≤ᵐ[volume] (fun t : ℝ => K * ‖ψ t‖) := hpt.mono (by
          intro t ht
          simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using ht)
      exact hR.mono' hmeas_main.norm hpt_norm
  have h2 : (∫ t : ℝ, ‖(G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖)
        ≤ ∫ t : ℝ, K * ‖ψ t‖ := integral_mono_ae (μ := (volume : Measure ℝ)) hL hR hpt
  have h3 : (∫ t : ℝ, K * ‖ψ t‖) = K * (∫ t : ℝ, ‖ψ t‖) := by
    simp [integral_const_mul]
  calc
    ‖∫ t : ℝ, (G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖
        ≤ ∫ t : ℝ, ‖(G (1 + t * Complex.I)) * (ψ t) * ((x : ℂ) ^ (t * Complex.I))‖ := h1
    _   ≤ ∫ t : ℝ, K * ‖ψ t‖ := h2
    _   = K * (∫ t : ℝ, ‖ψ t‖) := h3

lemma crude_upper_bound
    (hpos : 0 ≤ f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (ψ : CS 2 ℂ)
    (hψpos : ∀ y, 0 ≤ (𝓕 (ψ : ℝ → ℂ) y).re ∧ (𝓕 (ψ : ℝ → ℂ) y).im = 0) :
    ∃ B : ℝ, ∀ x : ℝ, 0 < x → ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤ B := by

  -- Integrability of ψ
  have hψ_int : MeasureTheory.Integrable (ψ : ℝ → ℂ) := by
    simpa using (ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2)
  have hψ_norm_int : MeasureTheory.Integrable (fun t : ℝ => ‖(ψ : ℝ → ℂ) t‖) :=
    hψ_int.norm
  have hψ_meas : MeasureTheory.AEStronglyMeasurable (ψ : ℝ → ℂ) :=
    hψ_int.aestronglyMeasurable

  -- Uniform bound K for ‖G(1+it)‖ on support ψ
  rcases exists_bound_norm_G_on_tsupport (G := G) hG ψ with ⟨K, hK_ts⟩
  have hK_support :
      ∀ t : ℝ, t ∈ Function.support (ψ : ℝ → ℂ) → ‖G (1 + t * Complex.I)‖ ≤ K := by
    have hbnG (hKts : ∀ t : ℝ, t ∈ tsupport ψ → ‖G (1 + t * Complex.I)‖ ≤ K) :
      ∀ t : ℝ, t ∈ Function.support ψ → ‖G (1 + t * Complex.I)‖ ≤ K := by
      intro t ht
      exact hKts t ((subset_tsupport ψ) ht)
    exact hbnG hK_ts

  -- Measurability of the line restriction t ↦ G(1 + t I) from continuity-on
  have hGline_meas : Measurable (fun t : ℝ => G (1 + t * Complex.I)) := by
    have hline_cont : Continuous (fun t : ℝ => (1 : ℂ) + t * Complex.I) := by
      continuity
    have hmem : ∀ t : ℝ, ((1 : ℂ) + t * Complex.I) ∈ {s : ℂ | 1 ≤ s.re} := by
      intro t
      simp
    have hcont : Continuous (G ∘ fun t : ℝ => (1 : ℂ) + t * Complex.I) :=
      hG.comp_continuous hline_cont hmem
    simpa [Function.comp_def] using hcont.measurable

  -- L¹ bound for the scaled Fourier transform norm
  have hF_norm_int :
      MeasureTheory.Integrable (fun u : ℝ => ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖) :=
    integrable_norm_fourier_scaled_of_CS2 ψ
  have hF_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))) := by
    have hcont : Continuous fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) u := by
      simpa using continuous_FourierIntegral (ψ : W21)
    have hcont_scaled : Continuous fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi)) :=
      hcont.comp (by continuity)
    exact hcont_scaled.aestronglyMeasurable
  have hF_int :
      MeasureTheory.Integrable (fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))) :=
    by
      have hfin_norm :
          MeasureTheory.HasFiniteIntegral
            (fun u : ℝ => ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖) :=
        hF_norm_int.hasFiniteIntegral
      have hfin :
          MeasureTheory.HasFiniteIntegral
            (fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))) := by
        simpa [MeasureTheory.hasFiniteIntegral_iff_norm] using hfin_norm
      exact ⟨hF_meas, hfin⟩
  refine ⟨K * (∫ t : ℝ, ‖(ψ : ℝ → ℂ) t‖)
            + ‖A‖ * (∫ u : ℝ, ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖), ?_⟩
  intro x hx
  set I : ℂ := ∫ u in Set.Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi)) with hI

  -- Lemma 12
  have hlim :=
    limiting_fourier_variant (f := f) (A := A) (G := G)
      hpos hG hG' hf ψ hψpos hx
  have hlim' :
      (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * Real.pi) * Real.log (n / x)))
        - A * I
      = ∫ (t : ℝ), (G (1 + t * Complex.I)) * (ψ t) * x ^ (t * Complex.I) := by
    simpa [hI] using hlim

  -- express the tsum as RHS + A*I
  have htsum :
      (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * Real.pi) * Real.log (n / x)))
      = (∫ (t : ℝ), (G (1 + t * Complex.I)) * (ψ t) * x ^ (t * Complex.I)) + A * I := by
    have h' :
        (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * Real.pi) * Real.log (n / x)))
          = (∫ (t : ℝ), (G (1 + t * Complex.I)) * (ψ t) * x ^ (t * Complex.I)) + A * I :=
      eq_add_of_sub_eq hlim'
    simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using h'

  -- bound the RHS integral
  have hRHS_bound :
      ‖∫ (t : ℝ), (G (1 + t * Complex.I)) * (ψ t) * x ^ (t * Complex.I)‖
        ≤ K * (∫ t : ℝ, ‖(ψ : ℝ → ℂ) t‖) :=
    norm_error_integral_le (G := G) (ψ := (ψ : ℝ → ℂ)) (x := x) (K := K)
      hGline_meas hψ_meas hx hK_support hψ_norm_int

  -- bound the A * I term
  have hA_bound :
      ‖A * I‖ ≤ ‖A‖ * (∫ u : ℝ, ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖) := by
    have hF_on : MeasureTheory.IntegrableOn
        (fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi)))
        (Set.Ici (-Real.log x)) :=
      hF_int.integrableOn
    simpa [hI] using
      norm_mul_integral_Ici_le_integral_norm (A := A)
        (F := fun u : ℝ => 𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi)))
        (a := -Real.log x) hF_on hF_norm_int

  -- combine bounds
  have htsum_std :
      (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * Real.pi) * Real.log ((n : ℝ) / x)))
        = (∫ (t : ℝ), (G (1 + t * Complex.I)) * (ψ t) * x ^ (t * Complex.I)) + A * I := by
    simpa [one_div, mul_comm, mul_left_comm, mul_assoc] using htsum

  -- bound in the normalized form
  have hbound :
      ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ)
          (1 / (2 * Real.pi) * Real.log ((n : ℝ) / x))‖
        ≤ K * (∫ t : ℝ, ‖(ψ : ℝ → ℂ) t‖)
          + ‖A‖ * (∫ u : ℝ, ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖) := by
    have hnorm :
        ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ)
            (1 / (2 * Real.pi) * Real.log ((n : ℝ) / x))‖ =
          ‖(∫ (t : ℝ), (G (1 + t * Complex.I)) * (ψ t) * x ^ (t * Complex.I)) + A * I‖ :=
      congrArg norm htsum_std
    calc
      ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ)
          (1 / (2 * Real.pi) * Real.log ((n : ℝ) / x))‖
          = ‖(∫ (t : ℝ), (G (1 + t * Complex.I)) * (ψ t) * x ^ (t * Complex.I)) + A * I‖ := hnorm
      _ ≤ ‖∫ (t : ℝ), (G (1 + t * Complex.I)) * (ψ t) * x ^ (t * Complex.I)‖ + ‖A * I‖ :=
            norm_add_le _ _
      _ ≤ K * (∫ t : ℝ, ‖(ψ : ℝ → ℂ) t‖)
          + ‖A‖ * (∫ u : ℝ, ‖𝓕 (ψ : ℝ → ℂ) (u / (2 * Real.pi))‖) :=
            add_le_add hRHS_bound hA_bound
  exact hbound

open _root_.Real in
set_option backward.isDefEq.respectTransparency false in
lemma _root_.Real.fourierIntegral_convolution {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (convolution f g (ContinuousLinearMap.mul ℝ ℂ) volume) = 𝓕 f * 𝓕 g := by
  ext y
  simp only [Pi.mul_apply, FourierTransform.fourier, MeasureTheory.convolution,
    VectorFourier.fourierIntegral, ContinuousLinearMap.mul_apply']
  have h_int : Integrable (fun p : ℝ × ℝ ↦ 𝐞 (-(y * p.1)) • (f p.2 * g (p.1 - p.2))) := by
    simp only [Circle.smul_def, smul_eq_mul]
    refine (Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hf hg).bdd_mul
      (c := 1) ?_ ?_
    · exact (by continuity : Continuous _).aestronglyMeasurable
    · filter_upwards with p; simp
  calc ∫ v, 𝐞 (-(y * v)) • ∫ t, f t * g (v - t)
      = ∫ v, ∫ t, 𝐞 (-(y * v)) • (f t * g (v - t)) := by
        simp only [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    _ = ∫ t, ∫ v, 𝐞 (-(y * v)) • (f t * g (v - t)) := integral_integral_swap h_int
    _ = ∫ t, f t • ∫ v, 𝐞 (-(y * v)) • g (v - t) := by
        simp only [Circle.smul_def, smul_eq_mul, mul_left_comm, integral_const_mul]
    _ = ∫ t, f t • ∫ u, 𝐞 (-(y * (u + t))) • g u := by
        congr 1; ext t
        rw [← integral_add_right_eq_self (fun v ↦ 𝐞 (-(y * v)) • g (v - t)) t]; simp
    _ = ∫ t, f t • ∫ u, (𝐞 (-(y * t)) * 𝐞 (-(y * u))) • g u := by
        congr 2 with t; congr 1
        simp only [mul_add, neg_add, mul_comm, Real.fourierChar.map_add_eq_mul]
    _ = ∫ t, 𝐞 (-(y * t)) • f t • ∫ u, 𝐞 (-(y * u)) • g u := by
        congr 1; ext t
        simp only [mul_smul, Circle.smul_def, smul_eq_mul, integral_const_mul]; ring
    _ = (∫ t, 𝐞 (-(y * t)) • f t) * ∫ u, 𝐞 (-(y * u)) • g u := by
        simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc, integral_mul_const]

open _root_.Real in
lemma _root_.Real.fourierIntegral_conj_neg {f : ℝ → ℂ} (y : ℝ) :
    𝓕 (fun x ↦ conj (f (-x))) y = conj (𝓕 f y) := by
  simp only [fourier_real_eq]
  have h_conj : ∀ x, 𝐞 (-(x * y)) • conj (f (-x)) = conj (𝐞 (x * y) • f (-x)) := fun x ↦ by
    simp only [Circle.smul_def, Real.fourierChar_apply, map_mul, smul_eq_mul, neg_mul,
      Complex.ofReal_neg, mul_neg]
    congr 1
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg]
  calc ∫ x, 𝐞 (-(x * y)) • conj (f (-x))
      = ∫ x, conj (𝐞 (x * y) • f (-x)) := by congr 1; ext x; exact h_conj x
    _ = conj (∫ x, 𝐞 (x * y) • f (-x)) := integral_conj
    _ = conj (∫ x, 𝐞 (-(x * y)) • f x) := by
        rw [← integral_neg_eq_self (fun x => 𝐞 (-(x * y)) • f x)]
        congr 2 with x; ring_nf

/-- Smooth compactly supported function with non-negative Fourier transform via self-convolution. -/
lemma auto_cheby_exists_smooth_nonneg_fourier_kernel :
    ∃ (ψ : ℝ → ℂ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
    (∀ y, 0 ≤ (𝓕 ψ y).re ∧ (𝓕 ψ y).im = 0) ∧ 0 < (𝓕 ψ 0).re := by
  obtain ⟨φ_real, hφSmooth, hφCompact, hφIcc, _, hφsupp⟩ :=
    smooth_urysohn_support_Ioo (a := 1/2) (b := 1) (c := 1) (d := 2) (by norm_num) (by norm_num)
  let φ : ℝ → ℂ := Complex.ofReal ∘ φ_real
  let φ_rev : ℝ → ℂ := fun x ↦ conj (φ (-x))
  let ψ_fun : ℝ → ℂ := convolution φ φ_rev (ContinuousLinearMap.mul ℝ ℂ) volume
  have hφSmooth' : ContDiff ℝ ∞ φ := contDiff_ofReal.comp hφSmooth
  have hφCompact' : HasCompactSupport φ := hφCompact.comp_left rfl
  have hφRevSmooth : ContDiff ℝ ∞ φ_rev := Complex.conjCLE.contDiff.comp (hφSmooth'.comp contDiff_neg)
  have hφRevCompact : HasCompactSupport φ_rev := (hφCompact'.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (by simp)
  have hφInt : Integrable φ := hφSmooth'.continuous.integrable_of_hasCompactSupport hφCompact'
  have hφRevInt : Integrable φ_rev := hφRevSmooth.continuous.integrable_of_hasCompactSupport hφRevCompact
  have hψSmooth : ContDiff ℝ ∞ ψ_fun := by
    convert hφRevCompact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      (hφSmooth'.continuous.locallyIntegrable (μ := volume)) hφRevSmooth
  have hψCompact : HasCompactSupport ψ_fun :=
    HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℂ) hφCompact' hφRevCompact
  refine ⟨ψ_fun, hψSmooth, hψCompact, fun y ↦ ?_, ?_⟩
  · rw [Real.fourierIntegral_convolution hφInt hφRevInt, Pi.mul_apply,
      Real.fourierIntegral_conj_neg y, mul_comm, ← Complex.normSq_eq_conj_mul_self]
    exact ⟨Complex.normSq_nonneg _, rfl⟩
  · have hφ_nonneg : ∀ x, 0 ≤ φ_real x := fun x ↦ by
      have hx := hφIcc x; by_cases h : x ∈ Set.Icc (1:ℝ) 1
      · simp only [Set.indicator_of_mem h, Pi.one_apply] at hx; linarith
      · simp only [Set.indicator_of_notMem h] at hx; exact hx
    have hvol_supp : (1 : ENNReal) ≤ volume (Function.support φ_real) := by
      have hsub : Set.Ico (1:ℝ) 2 ⊆ Function.support φ_real := fun x hx ↦
        hφsupp.symm ▸ Set.mem_Ioo.mpr ⟨by linarith [hx.1], hx.2⟩
      calc _ = volume (Set.Ico (1:ℝ) 2) := by simp [Real.volume_Ico]; norm_num
           _ ≤ _ := volume.mono hsub
    have hφint_pos : 0 < ∫ x, φ_real x :=
      (integral_pos_iff_support_of_nonneg_ae (.of_forall hφ_nonneg)
        (hφSmooth.continuous.integrable_of_hasCompactSupport hφCompact)).2
        (lt_of_lt_of_le (by simp) hvol_supp)
    have hFφ0_re : 0 < (𝓕 φ 0).re := by
      simp only [φ, fourier_real_eq, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul,
        Function.comp_apply]
      have hint : Integrable (fun x => (φ_real x : ℂ)) :=
        (hφSmooth.continuous.integrable_of_hasCompactSupport hφCompact).ofReal
      calc (∫ x, (φ_real x : ℂ)).re = ∫ x, (φ_real x : ℂ).re := (integral_re hint).symm
        _ = ∫ x, φ_real x := by simp only [Complex.ofReal_re]
        _ > 0 := hφint_pos
    rw [Real.fourierIntegral_convolution hφInt hφRevInt, Pi.mul_apply,
      Real.fourierIntegral_conj_neg 0, mul_comm, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.normSq_pos.2 (fun h ↦ (ne_of_gt hFφ0_re) (by simp [h]))

/-- The series `∑ f(n)/n · 𝓕ψ(log(n/x)/(2π))` is summable for `x ≥ 1`. -/
lemma auto_cheby_fourier_summable (hpos : 0 ≤ f) (hf : ∀ σ', 1 < σ' → Summable (nterm f σ'))
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (ψ : ℝ → ℂ) (hψSmooth : ContDiff ℝ ∞ ψ) (hψCompact : HasCompactSupport ψ)
    (hψpos : ∀ y, 0 ≤ (𝓕 ψ y).re ∧ (𝓕 ψ y).im = 0) (x : ℝ) (hx : 1 ≤ x) :
    Summable fun n ↦ (f n : ℂ) / n * 𝓕 ψ (1 / (2 * π) * Real.log (n / x)) := by
  let ψCS : CS 2 ℂ := ⟨ψ, hψSmooth.of_le (by norm_cast), hψCompact⟩
  let S : ℝ → ℂ := fun σ' ↦ ∑' n, term (f · : ℕ → ℂ) σ' n * 𝓕 ψCS.toFun (1 / (2 * π) * Real.log (n / x))
  let Pole : ℝ → ℂ := fun σ' ↦ (A : ℂ) * (x ^ (1 - σ') : ℝ) *
    ∫ u in Set.Ici (-Real.log x), (rexp (-u * (σ' - 1)) : ℂ) * 𝓕 (W21.ofCS2 ψCS).toFun (u / (2 * π))
  let RHS : ℝ → ℂ := fun σ' ↦ ∫ t : ℝ, G (σ' + t * I) * ψCS.toFun t * (x : ℂ) ^ (t * I)
  have l2 := limiting_fourier_lim2 (A := A) (x := x) ψCS hx
  have l3 := limiting_fourier_lim3 (G := G) hG ψCS hx
  have haux : (fun σ' ↦ S σ' - Pole σ') =ᶠ[𝓝[>] 1] RHS := eventually_nhdsWithin_of_forall fun σ' hσ' ↦ by
    simpa [S, Pole, RHS] using limiting_fourier_aux hG' hf ψCS hx σ' hσ'
  have hS_tendsto : Tendsto S (𝓝[>] 1) (𝓝 (RHS 1 + A * ∫ u in Set.Ici (-Real.log x),
      𝓕 (W21.ofCS2 ψCS).toFun (u / (2 * π)))) := by
    have hS_decomp :
        (fun σ' : ℝ => (S σ' - Pole σ') + Pole σ') =ᶠ[𝓝[>] 1] S := by
      exact Eventually.of_forall fun σ' => by simp
    simpa [Pole, RHS] using ((l3.congr' haux.symm).add l2).congr' hS_decomp
  have hbounded : BoundedAtFilter (𝓝[>] 1) (fun σ' ↦ ‖S σ'‖) := by
    simp only [BoundedAtFilter]
    let L := ‖RHS 1 + A * ∫ u in Set.Ici (-Real.log x), 𝓕 (W21.ofCS2 ψCS).toFun (u / (2 * π))‖
    have : ∀ᶠ σ' in 𝓝[>] 1, ‖S σ'‖ < L + 1 :=
      hS_tendsto.norm.eventually_lt tendsto_const_nhds (lt_add_one L)
    exact Asymptotics.IsBigO.of_bound (L + 1) (by filter_upwards [this] with σ h; simpa using h.le)
  let y : ℕ → ℝ := fun n ↦ (1 / (2 * π)) * Real.log (n / x)
  let w : ℕ → ℝ := fun n ↦ (𝓕 ψCS.toFun (y n)).re
  have hw : ∀ n, 0 ≤ w n := fun n ↦ (hψpos (y n)).1
  let rt : ℝ → ℕ → ℝ := fun σ n ↦ if n = 0 then 0 else f n / (n : ℝ) ^ σ * w n
  have rt_nn σ n : 0 ≤ rt σ n := by
    simp only [rt]; split_ifs with hn
    · rfl
    · exact mul_nonneg (div_nonneg (hpos n) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero hn)) σ).le) (hw n)
  have hS_eq σ' (hσ' : 1 < σ') : S σ' = ↑(∑' n, rt σ' n) := by
    rw [Complex.ofReal_tsum]; apply tsum_congr; intro n
    simp only [rt, term, LSeries.term, y, w, one_div, mul_inv_rev]
    split_ifs with hn <;> simp only [hn, CharP.cast_eq_zero, Complex.ofReal_zero, zero_mul,
      Complex.ofReal_mul, Complex.ofReal_div]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; congr 1
    exact Complex.ext rfl (hψpos _).2
  have hMono n : AntitoneOn (fun σ ↦ rt σ n) (Set.Ioi 1) := fun σ₁ _ σ₂ _ h ↦ by
    simp only [rt]; split_ifs with hn; · rfl
    apply mul_le_mul_of_nonneg_right _ (hw n)
    apply div_le_div_of_nonneg_left (hpos n) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero hn)) σ₁)
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) h
  have hT_bdd : BoundedAtFilter (𝓝[>] 1) fun σ ↦ ∑' n, rt σ n := by
    rw [BoundedAtFilter, Asymptotics.isBigO_iff] at hbounded ⊢
    obtain ⟨C, hC⟩ := hbounded
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with σ hnorm hσ
    rw [hS_eq σ hσ] at hnorm; simpa using hnorm
  have hSumm σ (hσ : 1 < σ) : Summable (rt σ ·) := by
    simpa [rt, w, y] using limiting_fourier_variant_lim1_aux ψCS hpos hf hψpos σ hσ
  have hSumm_1 : Summable (rt 1 ·) := by
    let σ_seq : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
    have hσ_gt k : 1 < σ_seq k := by simp only [σ_seq, lt_add_iff_pos_right, one_div]; positivity
    have h_tendsto : Tendsto σ_seq atTop (𝓝[>] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, by filter_upwards with k; exact hσ_gt k⟩
      have : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simp only [one_div]; exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      simpa [σ_seq] using tendsto_const_nhds.add this
    have h_ptwise n : Tendsto (fun k ↦ rt (σ_seq k) n) atTop (𝓝 (rt 1 n)) := by
      simp only [rt]; split_ifs with hn; · exact tendsto_const_nhds
      refine ((tendsto_const_nhds.rpow (tendsto_nhdsWithin_iff.mp h_tendsto).1 (Or.inl ?_)).inv₀
        (by simp [hn])).const_mul (f n) |>.mul_const (w n)
      exact (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hT_bdd.comp_tendsto h_tendsto)
    refine summable_of_sum_range_le (c := C) (rt_nn 1) fun m ↦ le_of_tendsto (tendsto_finsetSum _
        fun i _ ↦ h_ptwise i) ?_
    filter_upwards [h_tendsto.eventually self_mem_nhdsWithin, hC] with k hk hCk
    calc ∑ i ∈ Finset.range m, rt (σ_seq k) i
        ≤ ∑' n, rt (σ_seq k) n := (hSumm _ hk).sum_le_tsum _ fun n _ ↦ rt_nn _ n
      _ ≤ |∑' n, rt (σ_seq k) n| := le_abs_self _
      _ ≤ C := by simpa using hCk
  rw [show (fun n ↦ (f n : ℂ) / n * 𝓕 ψ (1 / (2 * π) * Real.log (n / x))) =
      Complex.ofRealCLM ∘ (rt 1 ·) from ?_]
  · exact hSumm_1.map Complex.ofRealCLM Complex.ofRealCLM.continuous
  ext n; simp only [rt, Real.rpow_one, one_div, w, y, Function.comp_apply]
  split_ifs with hn; · simp [hn]
  have him0 : (𝓕 ψCS.toFun ((2 * π)⁻¹ * Real.log (n / x))).im = 0 := (hψpos _).2
  have hre_eq : 𝓕 ψCS.toFun ((2 * π)⁻¹ * Real.log (n / x)) =
      Complex.ofReal ((𝓕 ψCS.toFun ((2 * π)⁻¹ * Real.log (n / x))).re) := by
    rw [← Complex.re_add_im (𝓕 ψCS.toFun _), him0]; simp
  conv_lhs => rw [show ψ = ψCS.toFun from rfl, hre_eq]
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Short interval bound from global filtered bound: if `∑ f(n)/n · 𝓕ψ(log(n/x)) ≤ B`,
then `∑_{(1-ε)x < n ≤ x} f(n) ≤ Cx` for some `ε, C > 0`. -/
lemma auto_cheby_short_interval_bound (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (B : ℝ) (ψ : ℝ → ℂ) (hψSmooth : ContDiff ℝ ∞ ψ) (hψCompact : HasCompactSupport ψ)
    (hψpos : ∀ y, 0 ≤ (𝓕 ψ y).re ∧ (𝓕 ψ y).im = 0) (hψ0 : 0 < (𝓕 ψ 0).re)
    (hB_bound : ∀ x ≥ 1, ‖∑' n, f n / n * 𝓕 ψ (1 / (2 * Real.pi) * Real.log (n / x))‖ ≤ B) :
    ∃ (ε : ℝ) (C : ℝ), ε > 0 ∧ ε < 1 ∧ C > 0 ∧ ∀ x ≥ 1,
      ∑' n, (f n) * (Set.indicator (Set.Ioc ((1 - ε) * x) x) (fun _ ↦ 1) (n : ℝ)) ≤ C * x := by
  have hF : Continuous (𝓕 ψ) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by continuity) (hψSmooth.continuous.integrable_of_hasCompactSupport hψCompact)
  have hg : Continuous fun y ↦ (𝓕 ψ y).re := Complex.continuous_re.comp hF
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.1 <|
    hg.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Ioi (half_lt_self hψ0))
  let c := (𝓕 ψ 0).re / 2
  have hcpos : 0 < c := by dsimp only [c]; linarith
  have h_psi_ge_c : ∀ y, |y| < δ → c ≤ (𝓕 ψ y).re := fun y hy ↦ (hball (mem_ball_zero_iff.mpr hy)).le
  let ε := 1 - Real.exp (-2 * π * δ)
  have hε : 0 < ε ∧ ε < 1 := by
    have h1 : Real.exp (-2 * π * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    exact ⟨by simp only [ε]; linarith, by simp only [ε]; linarith [Real.exp_pos (-2 * π * δ)]⟩
  have hB_nonneg : 0 ≤ B := (norm_nonneg _).trans (hB_bound 1 le_rfl)
  refine ⟨ε, B / c + 1, hε.1, hε.2, by positivity, fun x hx ↦ ?_⟩
  have h_summable : Summable fun n ↦ (f n : ℂ) / n * 𝓕 ψ (1 / (2 * π) * Real.log (n / x)) :=
    auto_cheby_fourier_summable hpos hf hG hG' ψ hψSmooth hψCompact hψpos x hx
  have hx_pos : 0 < x := by linarith
  have h_sum_lower : c / x * ∑' n, f n * Set.indicator (Set.Ioc ((1 - ε) * x) x) 1 (n : ℝ)
      ≤ ∑' n, f n / n * (𝓕 ψ (1 / (2 * π) * Real.log (n / x))).re := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
    · by_cases hn : (n : ℝ) ∈ Set.Ioc ((1 - ε) * x) x
      · rw [Set.indicator_of_mem hn, Pi.one_apply, mul_one]
        have hn_pos : 0 < (n : ℝ) := by nlinarith [hn.1, hε.2]
        let y := (1 / (2 * π)) * Real.log (n / x)
        have h_arg_small : |y| < δ := by
          have h2pi : 0 < 2 * π := by linarith [Real.pi_pos]
          simp only [y, abs_mul, abs_div, abs_one, abs_of_pos h2pi]
          field_simp [ne_of_gt h2pi]; rw [mul_comm, abs_lt]
          have h_log_lower : -2 * π * δ < Real.log (n / x) := by
            rw [← Real.log_exp (-2 * π * δ), Real.log_lt_log_iff (Real.exp_pos _) (by positivity)]
            have : Real.exp (-2 * π * δ) = 1 - ε := by simp only [ε]; ring
            rw [this]; field_simp; exact hn.1
          have h_log_upper : Real.log (n / x) ≤ 0 :=
            Real.log_nonpos (by positivity) (div_le_one_of_le₀ hn.2 hx_pos.le)
          constructor <;> nlinarith [Real.pi_pos]
        have h1 : x⁻¹ ≤ (n : ℝ)⁻¹ := by rw [inv_le_inv₀ hx_pos hn_pos]; exact hn.2
        have h2 : c ≤ (𝓕 ψ y).re := h_psi_ge_c y h_arg_small
        have hfn : 0 ≤ f n := hpos n
        have hre : 0 ≤ (𝓕 ψ y).re := (hψpos y).1
        have hn_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
        calc c / x * f n = c * x⁻¹ * f n := by rw [div_eq_mul_inv]
          _ ≤ c * (n : ℝ)⁻¹ * f n := by gcongr
          _ ≤ (𝓕 ψ y).re * (n : ℝ)⁻¹ * f n := by gcongr
          _ = (n : ℝ)⁻¹ * (𝓕 ψ y).re * f n := by ring
          _ = f n / n * (𝓕 ψ y).re := by ring
      · rw [Set.indicator_of_notMem hn, mul_zero, mul_zero]
        exact mul_nonneg (div_nonneg (hpos n) (Nat.cast_nonneg n)) (hψpos _).1
    · refine summable_of_hasFiniteSupport <| (Set.finite_le_nat ⌊x⌋₊).subset fun n hn ↦ ?_
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, Set.indicator_apply_ne_zero] at hn
      exact Nat.le_floor hn.2.2.1.2
    · rw [← Complex.summable_ofReal]; convert h_summable using 1; ext n
      rw [Complex.ofReal_mul, Complex.ofReal_div]
      norm_cast
      rw [Complex.ofReal_mul]
      congr 1
      apply Complex.ext
      · simp only [Complex.ofReal_re]
      · simp only [Complex.ofReal_im]; exact (hψpos _).2.symm
  have h_real_eq : ∑' n, f n / n * (𝓕 ψ (1 / (2 * π) * Real.log (n / x))).re =
      (∑' n, (f n : ℂ) / n * 𝓕 ψ (1 / (2 * π) * Real.log (n / x))).re := by
    rw [Complex.re_tsum h_summable]; congr with n
    rw [Complex.mul_re]; norm_cast; simp only [zero_mul, sub_zero]
  calc ∑' n, f n * Set.indicator (Set.Ioc ((1 - ε) * x) x) 1 (n : ℝ)
      = x / c * (c / x * ∑' n, f n * Set.indicator (Set.Ioc ((1 - ε) * x) x) 1 (n : ℝ)) := by
        field_simp [ne_of_gt hcpos, ne_of_gt hx_pos]
    _ ≤ x / c * B := by
        gcongr; rw [h_real_eq] at h_sum_lower
        exact h_sum_lower.trans ((Complex.re_le_norm _).trans (hB_bound x hx))
    _ = (B / c) * x := by field_simp [ne_of_gt hcpos]
    _ ≤ (B / c + 1) * x := by nlinarith

/-- Bootstraps short interval bounds to global Chebyshev bound via strong induction.
If `∑_{(1-ε)x < n ≤ x} f(n) ≤ Cx` for all `x ≥ 1`, then `∑_{n ≤ x} f(n) = O(x)`. -/
lemma auto_cheby_bootstrap_induction (hpos : 0 ≤ f)
    (h_short : ∃ (ε : ℝ) (C : ℝ), ε > 0 ∧ ε < 1 ∧ C > 0 ∧ ∀ x ≥ 1,
      ∑' n, (f n) * (Set.indicator (Set.Ioc ((1 - ε) * x) x) (fun _ ↦ 1) (n : ℝ)) ≤ C * x) :
    cheby f := by
  obtain ⟨ε, C₀, hε, hε1, hC₀, h_bound⟩ := h_short
  let C := C₀ / ε + f 0 + 1
  have hf0 : (0 : ℝ) ≤ f 0 := hpos 0
  have hdiv : 0 ≤ C₀ / ε := div_nonneg hC₀.le hε.le
  have hC : 0 ≤ C := by linarith
  refine ⟨C, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [cumsum]
    · simp only [cumsum, Finset.sum_range_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf0,
        Nat.cast_one, mul_one, C]
      linarith
  let x := (n : ℝ) - 1
  have hx : x ≥ 1 := by simp only [x, ge_iff_le, le_sub_iff_add_le]; norm_cast
  let m := ⌊(1 - ε) * x⌋₊ + 1
  have hm_lt : m < n := by
    simp only [m, x]
    have h1 : (1 - ε) * (n - 1 : ℝ) < (n - 1 : ℕ) := by
      calc (1 - ε) * (↑n - 1) < 1 * (↑n - 1) := by gcongr; linarith
        _ = ↑n - 1 := by ring
        _ = ↑(n - 1) := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
    have h2 : ⌊(1 - ε) * (n - 1 : ℝ)⌋₊ < n - 1 :=
      (Nat.floor_lt (mul_nonneg (by linarith) (by linarith : (0 : ℝ) ≤ n - 1))).mpr h1
    omega
  have hm_gt : (m : ℝ) > (1 - ε) * x := by
    simp only [m, Nat.cast_add, Nat.cast_one, gt_iff_lt]
    exact Nat.lt_floor_add_one ((1 - ε) * x)
  have h_decomp : cumsum (fun k ↦ ‖(f k : ℂ)‖) n = cumsum (fun k ↦ ‖(f k : ℂ)‖) m + ∑ k ∈ Finset.Ico m n, f k := by
    simp only [cumsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos _),
      Finset.sum_range_add_sum_Ico _ (by omega : m ≤ n)]
  have h_Ico : ∑ k ∈ Finset.Ico m n, f k ≤ C₀ * x := by
    calc ∑ k ∈ Finset.Ico m n, f k
        = ∑ k ∈ Finset.Ico m n, f k * Set.indicator (Set.Ioc ((1 - ε) * x) x) 1 (k : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have ⟨hkm, hkn⟩ := Finset.mem_Ico.mp hk
          have hk_gt : (k : ℝ) > (1 - ε) * x := by linarith [hm_gt, (Nat.cast_le (α := ℝ)).mpr hkm]
          have hk_le : (k : ℝ) ≤ x := by
            have h1 : k ≤ n - 1 := Nat.le_pred_of_lt hkn
            have h2 : (k : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast h1
            simp only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, x] at h2 ⊢; exact h2
          simp only [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hk_gt, hk_le⟩), Pi.one_apply, mul_one]
      _ ≤ ∑' k, f k * Set.indicator (Set.Ioc ((1 - ε) * x) x) 1 (k : ℝ) := by
          refine Summable.sum_le_tsum _ (fun k _ ↦ mul_nonneg (hpos k) (Set.indicator_nonneg (by simp) _)) ?_
          refine summable_of_hasFiniteSupport <| (Set.finite_le_nat ⌊x⌋₊).subset fun k hk ↦ ?_
          simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, Set.indicator_apply_ne_zero] at hk
          exact Nat.le_floor hk.2.1.2
      _ ≤ C₀ * x := h_bound x hx
  have hm_le : (m : ℝ) ≤ (1 - ε) * x + 1 := by
    have hpos' : 0 ≤ (1 - ε) * x := mul_nonneg (by linarith) (by linarith : (0 : ℝ) ≤ x)
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hpos']
  have hnorm : ∀ k, ‖(f k : ℂ)‖ = f k := fun k ↦ by simp [abs_of_nonneg (hpos k)]
  simp only [hnorm] at h_decomp ih ⊢
  calc cumsum f n = cumsum f m + ∑ k ∈ Finset.Ico m n, f k := h_decomp
    _ ≤ C * m + C₀ * x := by linarith [ih m hm_lt, h_Ico]
    _ ≤ C * ((1 - ε) * x + 1) + C₀ * x := by nlinarith [hC]
    _ = (C * (1 - ε) + C₀) * x + C := by ring
    _ ≤ C * x + C := by
        have : C₀ ≤ C * ε := by
          calc C₀ = (C₀ / ε) * ε := by field_simp [ne_of_gt hε]
            _ ≤ (C₀ / ε + f 0 + 1) * ε := by gcongr; linarith [hpos 0]
            _ = C * ε := by simp only [C]
        nlinarith [hε, hε1, hx]
    _ ≤ C * n := by simp only [x]; ring_nf; linarith [hC]

lemma auto_cheby (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) : cheby f := by
  obtain ⟨ψ_fun, hψSmooth, hψCompact, hψpos, hψ0⟩ := auto_cheby_exists_smooth_nonneg_fourier_kernel
  obtain ⟨B, hB⟩ := crude_upper_bound hpos hG hG' hf ⟨ψ_fun, hψSmooth.of_le ENat.LEInfty.out, hψCompact⟩ hψpos
  exact auto_cheby_bootstrap_induction hpos <| auto_cheby_short_interval_bound hpos hf hG hG' B ψ_fun
    hψSmooth hψCompact hψpos hψ0 fun x hx ↦ hB x (by linarith)

theorem WienerIkeharaTheorem'' (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) :=
  WienerIkeharaTheorem' hpos hf (auto_cheby (f := f) (A := A) (G := G) hpos hf hG hG') hG hG'

end auto_cheby

theorem WeakPNT_AP_prelim {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : Nat.Coprime a q) (ha' : a < q) :
    ∃ G: ℂ → ℂ, (ContinuousOn G {s | 1 ≤ s.re}) ∧
    (Set.EqOn G (fun s ↦ LSeries (fun n ↦ if n % q = a then Λ n else 0) s - 1 /
      ((Nat.totient q) * (s - 1))) {s | 1 < s.re}) := by
  have : NeZero q := NeZero.of_pos hq
  have hG : ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧ Set.EqOn G
      (fun s ↦ LSeries (fun n ↦ if (n : ZMod q) = a then Λ n else 0) s - (q.totient : ℂ)⁻¹ / (s - 1)) {s | 1 < s.re} := by
    use vonMangoldt.LFunctionResidueClassAux (a : ZMod q), vonMangoldt.continuousOn_LFunctionResidueClassAux (q := q) (a := a)
    have := vonMangoldt.eqOn_LFunctionResidueClassAux ((ZMod.isUnit_iff_coprime a q).mpr ha)
    convert this using 6; split <;> simp_all
  convert hG using 6
  · simp [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha']
  · rw [inv_eq_one_div, div_div]

/-- The von Mangoldt function divided by `n ^ s` is summable for `s > 1`. -/
lemma summable_vonMangoldt_div_rpow {s : ℝ} (hs : 1 < s) : Summable (fun n ↦ Λ n / n ^ s) := by
  have h_log_bound : ∀ n : ℕ, (Λ n : ℝ) ≤ Real.log n := fun n ↦ vonMangoldt_le_log
  suffices h_log_sum : Summable fun n : ℕ ↦ Real.log n / (n : ℝ) ^ s by
    exact .of_nonneg_of_le (fun n ↦ div_nonneg vonMangoldt_nonneg (by positivity))
      (fun n ↦ div_le_div_of_nonneg_right (h_log_bound n) (by positivity)) h_log_sum
  have h_log_le_n_eps : ∀ ε > 0, ∃ C > 0, ∀ n : ℕ, n ≥ 2 → Real.log n / (n : ℝ) ^ s ≤ C * (n : ℝ) ^ (ε - s) := by
    intro ε hε_pos
    obtain ⟨C, hC_pos, hC⟩ : ∃ C > 0, ∀ n : ℕ, n ≥ 2 → Real.log n ≤ C * (n : ℝ) ^ ε := by
      refine ⟨1 / ε, by positivity, fun n hn ↦ ?_⟩
      have := log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) ^ ε)
      rw [log_rpow (by positivity)] at this
      nlinarith [rpow_pos_of_pos (by positivity : 0 < (n : ℝ)) ε, mul_div_cancel₀ 1 hε_pos.ne']
    refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
    rw [rpow_sub (by positivity)]
    exact le_trans (div_le_div_of_nonneg_right (hC n hn) (by positivity)) (by rw [div_eq_mul_inv]; ring_nf; norm_num)
  obtain ⟨C, _, hC⟩ : ∃ C > 0, ∀ n : ℕ, n ≥ 2 → Real.log n / (n : ℝ) ^ s ≤ C * (n : ℝ) ^ ((s - 1) / 2 - s) :=
    h_log_le_n_eps ((s - 1) / 2) (by linarith)
  rw [← summable_nat_add_iff 2]
  exact Summable.of_nonneg_of_le (fun n ↦ div_nonneg (log_nonneg (by norm_cast; omega))
    (rpow_nonneg (by positivity) _)) (fun n ↦ hC _ (by omega)) (Summable.mul_left _ <| by
      simpa using summable_nat_add_iff 2 |>.2 <| summable_nat_rpow.2 <| by linarith)

theorem WeakPNT_AP {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : a.Coprime q) (ha' : a < q) :
    Tendsto (fun N ↦ cumsum (fun n ↦ if n % q = a then Λ n else 0) N / N) atTop (𝓝 (1 / q.totient)) := by
  have h_summable : ∀ s : ℝ, 1 < s → Summable (fun n ↦ (if n % q = a then Λ n else 0) / n ^ s) := by
    intro s hs
    refine .of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_vonMangoldt_div_rpow hs)
    · split_ifs <;> positivity
    · split_ifs <;> norm_num; exact div_nonneg vonMangoldt_nonneg (by positivity)
  obtain ⟨G, hG₁, hG₂⟩ := WeakPNT_AP_prelim hq ha ha'
  convert WienerIkeharaTheorem'' _ _ _ _ using 1
  · use G
  · intro n
    simp_all only [ge_iff_le, one_div, mul_inv_rev, Pi.ofNat_apply]
    split
    next h => subst h; simp_all only [vonMangoldt_nonneg]
    next h => simp_all only [le_refl]
  · intro σ' hσ'
    specialize h_summable σ' hσ'
    simp_all only [ge_iff_le, one_div, mul_inv_rev]
    convert h_summable using 1
    ext
    simp only [nterm, norm_real, norm_eq_abs]
    ring_nf
    split_ifs <;> simp [*, mul_comm]
  · assumption
  · convert hG₂ using 3
    · exact tsum_congr fun n ↦ by cases n <;> aesop
    · norm_num [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Consequences.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

set_option lang.lemmaCmd true

open _root_.ArithmeticFunction hiding log
open _root_.Nat hiding log
open _root_.Finset
open BigOperators _root_.Filter _root_.Real _root_.Asymptotics _root_.MeasureTheory _root_.intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega _root_.Chebyshev

open _root_.Asymptotics in
/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem _root_.Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact Asymptotics.IsEquivalent.sub_isLittleO huv hwu

/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2
      · rfl
      · rfl
      · rw [← sqrt_eq_rpow, div_sqrt, sqrt_eq_rpow]
  exact this

/-- `(⌊x⌋₊ + 1) / x → 1` as `x → ∞`. -/
lemma tendsto_floor_add_one_div_self : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ + 1 : ℝ) / x) atTop (nhds 1) := by
  have h := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have h' : IsEquivalent atTop (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) + 1) _root_.id :=
    h.add_isLittleO (isLittleO_const_id_atTop 1)
  have hne : ∀ᶠ x : ℝ in atTop, _root_.id x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact ne_of_gt hx
  convert (isEquivalent_iff_tendsto_one hne).mp h' using 1
  ext x
  rfl

/-- `x =Θ x / c` for nonzero constant `c`. -/
lemma isTheta_self_div_const {c : ℝ} (hc : c ≠ 0) : (fun x : ℝ ↦ x) =Θ[atTop] fun x ↦ x / c := by
  have : (fun x : ℝ ↦ x / c) = fun x ↦ c⁻¹ * x := by ext x; ring
  exact this ▸ (isTheta_const_mul_left (inv_ne_zero hc)).mpr (isTheta_refl ..) |>.symm

/-- Filtered sum over `Iic n` equals filtered sum over `Icc 1 n` for primes. -/
lemma filter_prime_Iic_eq_Icc (n : ℕ) : filter Prime (Iic n) = filter Prime (Icc 1 n) := by
  ext p; simp only [mem_filter, mem_Iic, mem_Icc, and_congr_left_iff]
  exact fun hp ↦ ⟨fun h ↦ ⟨hp.one_lt.le, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- `Icc 0 n = insert 0 (Icc 1 n)` -/
lemma Icc_zero_eq_insert (n : ℕ) : Icc 0 n = insert 0 (Icc 1 n) := by
  ext m; simp [mem_Icc]; omega

theorem chebyshev_asymptotic_pnt
    {q : ℕ} {a : ℕ} (hq : q ≥ 1) (ha : a.Coprime q) (ha' : a < q) :
    (fun x ↦ ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else 0) ~[atTop]
      fun x ↦ x / q.totient := by
  let ψ_aq : ℝ → ℝ := fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, if n % q = a then Λ n else 0
  have htot_pos : (0 : ℝ) < q.totient := cast_pos.mpr (totient_pos.mpr hq)
  have hψ_equiv : ψ_aq ~[atTop] fun x ↦ x / q.totient := by
    have hW := WeakPNT_AP hq ha ha'
    simp only [cumsum, ← Iio_eq_range] at hW
    have hψ_eq x : ψ_aq x = ∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0 := by
      simp only [ψ_aq, show Icc 1 ⌊x⌋₊ = (Iio (⌊x⌋₊ + 1)).filter (1 ≤ ·) by
        ext n; simp [mem_Icc, mem_filter]; tauto, sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      by_cases hn : 1 ≤ n <;> simp only [hn, ↓reduceIte]
      push Not at hn; interval_cases n; simp
    refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with x hx; exact div_ne_zero (by linarith) htot_pos.ne'
    have hlim1 : Tendsto (fun x : ℝ ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) /
        (⌊x⌋₊ + 1 : ℝ)) atTop (nhds (1 / q.totient)) := by
      have heq : (fun x : ℝ ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) /
          (⌊x⌋₊ + 1 : ℝ)) = (fun N ↦ (∑ n ∈ Iio N, if n % q = a then Λ n else 0) / N) ∘
          (fun x : ℝ ↦ ⌊x⌋₊ + 1) := by ext x; simp [Function.comp_apply]
      exact heq ▸ hW.comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    have hgoal_eq : (ψ_aq / fun x ↦ x / (q.totient : ℝ)) =
        fun x ↦ ψ_aq x / x * q.totient := by ext x; simp only [Pi.div_apply, div_div_eq_mul_div]; ring
    rw [hgoal_eq, show (1 : ℝ) = 1 / q.totient * 1 * q.totient by field_simp]
    refine Tendsto.mul ?_ tendsto_const_nhds
    have heq' : (fun x ↦ ψ_aq x / x) =ᶠ[atTop]
        fun x ↦ (∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0) / (⌊x⌋₊ + 1 : ℝ) * ((⌊x⌋₊ + 1 : ℝ) / x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [hψ_eq]; field_simp
    exact Tendsto.congr' heq'.symm (hlim1.mul tendsto_floor_add_one_div_self)
  refine hψ_equiv.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩⟩
    simp only [Pi.sub_apply, norm_eq_abs, one_mul]
    have hdiff_nonneg : 0 ≤ ψ_aq x - ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else 0 := by
      simp only [ψ_aq, sub_nonneg]
      calc (∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else (0 : ℝ))
          ≤ ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then Λ p else (0 : ℝ) :=
            sum_le_sum fun p hp ↦ by split_ifs <;> simp [vonMangoldt_apply_prime (mem_filter.mp hp).2]
        _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, if n % q = a then Λ n else (0 : ℝ) :=
            sum_le_sum_of_subset_of_nonneg
              (fun p hp ↦ by simp only [mem_filter, mem_Iic, mem_Icc] at hp ⊢; exact ⟨hp.2.one_lt.le, hp.1⟩)
              (fun n _ _ ↦ by split_ifs <;> [exact vonMangoldt_nonneg; rfl])
    have hdiff_le : ψ_aq x - (∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊), if p % q = a then log p else (0 : ℝ)) ≤ ψ x - θ x := by
      simp only [ψ_aq, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
      conv_rhs => rw [Icc_zero_eq_insert, sum_insert (by simp : (0 : ℕ) ∉ Icc 1 ⌊x⌋₊),
        show Λ 0 = 0 by simp only [ArithmeticFunction.map_zero], zero_add,
        show filter Nat.Prime (insert 0 (Icc 1 ⌊x⌋₊)) = filter Nat.Prime (Icc 1 ⌊x⌋₊) by
          simp [filter_insert, Nat.not_prime_zero]]
      rw [filter_prime_Iic_eq_Icc, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime,
        show (∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), if p % q = a then log p else (0 : ℝ)) =
          ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), if p % q = a then Λ p else (0 : ℝ) from
          sum_congr rfl fun p hp ↦ by simp only [mem_filter] at hp; split_ifs <;> simp [vonMangoldt_apply_prime hp.2],
        ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime,
        show (∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), Λ p) = ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊), log p from
          sum_congr rfl fun p hp ↦ vonMangoldt_apply_prime (mem_filter.mp hp).2]
      have h1 : (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (¬Nat.Prime ·), if n % q = a then Λ n else (0 : ℝ)) ≤
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (¬Nat.Prime ·), Λ n :=
        sum_le_sum fun n _ ↦ by split_ifs <;> [exact le_refl _; exact vonMangoldt_nonneg]
      linarith
    rw [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (by bound)]
    exact hdiff_le.trans ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)))
  · simpa only [mul_assoc] using
      (isLittleO_sqrt_mul_log.const_mul_left 2).trans_isTheta (isTheta_self_div_const htot_pos.ne')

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

open _root_.Filter _root_.Finset _root_.Asymptotics _root_.Real

namespace Erdos387

/-- Chebyshev's theta function restricted to a reduced residue class. -/
noncomputable def thetaAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
    if p % q = a then Real.log p else 0

/-- Primes in a real interval and in the residue class `a mod q`. -/
noncomputable def primeIntervalAP (q a : ℕ) (u v : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter (fun p => p.Prime ∧ p % q = a)

/-- Rewrite `thetaAP` as an unweighted finite-set restriction followed by a
logarithmic sum. -/
theorem thetaAP_eq_sum_filter (q a : ℕ) (x : ℝ) :
    thetaAP q a x =
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a),
        Real.log p := by
  classical
  unfold thetaAP
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hprime : p.Prime <;> by_cases hres : p % q = a <;>
    simp [hprime, hres]

/-- The increment of `thetaAP` is exactly the logarithmic sum over the
corresponding interval. -/
theorem thetaAP_sub_eq_sum_interval (q a : ℕ) {u v : ℝ}
    (huv : u ≤ v) :
    thetaAP q a v - thetaAP q a u =
      ∑ p ∈ primeIntervalAP q a u v, Real.log p := by
  classical
  rw [thetaAP_eq_sum_filter, thetaAP_eq_sum_filter]
  let pred : ℕ → Prop := fun p => p.Prime ∧ p % q = a
  let left := (Finset.Iic ⌊u⌋₊).filter pred
  let block := (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter pred
  have hfloor : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  have hdis : Disjoint left block := by
    exact (Finset.Iic_disjoint_Ioc le_rfl).mono
      (Finset.filter_subset pred (Finset.Iic ⌊u⌋₊))
      (Finset.filter_subset pred (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊))
  have hunion : left ∪ block = (Finset.Iic ⌊v⌋₊).filter pred := by
    dsimp [left, block]
    rw [← Finset.filter_union, Finset.Iic_union_Ioc_eq_Iic hfloor]
  have hsum := Finset.sum_union hdis (f := fun p : ℕ => Real.log p)
  rw [hunion] at hsum
  dsimp [left, block, pred] at hsum
  rw [primeIntervalAP]
  linarith

/-- Removing logarithmic weights on a dyadic interval costs only replacing
`log p` by the endpoint bounds `log x` and `log (2*x)`. -/
theorem primeIntervalAP_log_bounds (q a : ℕ) {x u v : ℝ} (hx : 0 < x)
    (hxu : x ≤ u) (huv : u ≤ v) (hvx : v ≤ 2 * x) :
    (((primeIntervalAP q a u v).card : ℕ) : ℝ) * Real.log x ≤
        thetaAP q a v - thetaAP q a u ∧
      thetaAP q a v - thetaAP q a u ≤
        (((primeIntervalAP q a u v).card : ℕ) : ℝ) * Real.log (2 * x) := by
  classical
  rw [thetaAP_sub_eq_sum_interval q a huv]
  constructor
  · calc
      (((primeIntervalAP q a u v).card : ℕ) : ℝ) * Real.log x =
          ∑ p ∈ primeIntervalAP q a u v, Real.log x := by simp
      _ ≤ ∑ p ∈ primeIntervalAP q a u v, Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        have hpI := (Finset.mem_filter.mp hp).1
        have hup : u < (p : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hpI).1
        exact Real.log_le_log hx (hxu.trans_lt hup).le
  · calc
      (∑ p ∈ primeIntervalAP q a u v, Real.log p) ≤
          ∑ p ∈ primeIntervalAP q a u v, Real.log (2 * x) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpdata := Finset.mem_filter.mp hp
        have hpI := Finset.mem_Ioc.mp hpdata.1
        have hpprime : p.Prime := hpdata.2.1
        have hpv : (p : ℝ) ≤ v :=
          (Nat.cast_le.mpr hpI.2).trans
            (Nat.floor_le (hx.le.trans (hxu.trans huv)))
        exact Real.log_le_log (by exact_mod_cast hpprime.pos) (hpv.trans hvx)
      _ = (((primeIntervalAP q a u v).card : ℕ) : ℝ) * Real.log (2 * x) := by
        simp

/-- On large dyadic blocks, replacing `log x` by `log (2*x)` has arbitrarily
small relative cost. -/
theorem eventually_log_two_mul_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log (2 * x) ≤ (1 + ρ) * Real.log x := by
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log 2 / ρ ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log 2 / ρ))
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ)] with x hxlog hx
  rw [Real.log_mul (by norm_num) hx.ne']
  have hρlog : Real.log 2 ≤ ρ * Real.log x := by
    simpa [mul_comm] using (div_le_iff₀ hρ).mp hxlog
  nlinarith

/-- The elementary coefficient inequality used when logarithmic weights are
removed. -/
private theorem one_sub_two_mul_le_ratio {ρ : ℝ} (hρ : 0 ≤ ρ) (_hρlt : ρ < 1) :
    1 - 2 * ρ ≤ (1 - ρ) / (1 + ρ) := by
  apply (le_div_iff₀ (by linarith)).2
  nlinarith [sq_nonneg ρ]

/-- Removing logarithmic weights from an assumed family of uniform theta
estimates.  Separating this elementary implication keeps the analytic input
visible. -/
theorem primeIntervalAP_card_estimate_of_theta {q a : ℕ} (hq : 1 ≤ q)
    (δ ε : ℝ) (hε : 0 < ε)
    (hTheta : ∀ η : ℝ, 0 < η →
      ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        ∀ u v : ℝ, x ≤ u → u < v → v ≤ 2 * x → δ * x ≤ v - u →
          |(thetaAP q a v - thetaAP q a u) -
              (v - u) / q.totient| ≤
            η * ((v - u) / q.totient)) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ u v : ℝ, x ≤ u → u < v → v ≤ 2 * x → δ * x ≤ v - u →
        |(((primeIntervalAP q a u v).card : ℕ) : ℝ) -
            (v - u) / q.totient / Real.log x| ≤
          ε * ((v - u) / q.totient / Real.log x) := by
  let ρ : ℝ := min (ε / 8) (1 / 8)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by positivity) (by norm_num)
  have hρ_le_eps : ρ ≤ ε / 8 := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρ_le_eighth : ρ ≤ 1 / 8 := by
    dsimp [ρ]
    exact min_le_right _ _
  have htwoρ_le_eps : 2 * ρ ≤ ε := by nlinarith
  have hρ_le_eps' : ρ ≤ ε := by nlinarith
  have hρlt : ρ < 1 := lt_of_le_of_lt hρ_le_eighth (by norm_num)
  obtain ⟨Xθ, hXθ3, hXθ⟩ := hTheta ρ hρ
  obtain ⟨Xlog, hXlog⟩ := eventually_atTop.mp (eventually_log_two_mul_le hρ)
  refine ⟨max Xθ Xlog, hXθ3.trans (le_max_left _ _), ?_⟩
  intro x hx u v hxu huv hvx hlen
  have hxθ : Xθ ≤ x := (le_max_left Xθ Xlog).trans hx
  have hxlog : Xlog ≤ x := (le_max_right Xθ Xlog).trans hx
  have hx3 : 3 ≤ x := hXθ3.trans hxθ
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx3
  have hlogpos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx3)
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  let C : ℝ := (((primeIntervalAP q a u v).card : ℕ) : ℝ)
  let A : ℝ := (v - u) / (q.totient : ℝ)
  let L : ℝ := A / Real.log x
  let S : ℝ := thetaAP q a v - thetaAP q a u
  have hApos : 0 < A := by
    dsimp [A]
    exact div_pos (sub_pos.mpr huv) hφ
  have hLpos : 0 < L := by
    dsimp [L]
    exact div_pos hApos hlogpos
  have htheta := hXθ x hxθ u v hxu huv hvx hlen
  have htheta' : |S - A| ≤ ρ * A := by
    simpa only [S, A] using htheta
  have hthetaBounds : (1 - ρ) * A ≤ S ∧ S ≤ (1 + ρ) * A := by
    rw [abs_le] at htheta'
    constructor <;> linarith
  have hlogs := primeIntervalAP_log_bounds q a hxpos hxu huv.le hvx
  have hlogs' : C * Real.log x ≤ S ∧ S ≤ C * Real.log (2 * x) := by
    simpa only [C, S] using hlogs
  have hlogDist : Real.log (2 * x) ≤ (1 + ρ) * Real.log x := hXlog x hxlog
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hSupper : S ≤ C * ((1 + ρ) * Real.log x) :=
    hlogs'.2.trans (mul_le_mul_of_nonneg_left hlogDist hCnonneg)
  have hCupper : C ≤ (1 + ρ) * L := by
    rw [show (1 + ρ) * L = ((1 + ρ) * A) / Real.log x by
      dsimp [L]
      ring]
    exact (le_div_iff₀ hlogpos).2 (hlogs'.1.trans hthetaBounds.2)
  have hRatioLower : ((1 - ρ) / (1 + ρ)) * L ≤ C := by
    rw [show ((1 - ρ) / (1 + ρ)) * L =
        ((1 - ρ) * A) / ((1 + ρ) * Real.log x) by
      dsimp [L]
      field_simp]
    apply (div_le_iff₀ (mul_pos (by linarith) hlogpos)).2
    exact hthetaBounds.1.trans hSupper
  have hClower : (1 - 2 * ρ) * L ≤ C := by
    exact (mul_le_mul_of_nonneg_right
      (one_sub_two_mul_le_ratio hρ.le hρlt) hLpos.le).trans hRatioLower
  change |C - L| ≤ ε * L
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr htwoρ_le_eps) hLpos.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hρ_le_eps') hLpos.le]

/-- The axiom-free PNT in arithmetic progressions already available in this
repository, restated using `thetaAP`. -/
theorem thetaAP_isEquivalent {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q)
    (haq : a < q) :
    thetaAP q a ~[Filter.atTop] (fun x : ℝ => x / q.totient) := by
  change
    (fun x : ℝ => ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
      if p % q = a then Real.log p else 0) ~[Filter.atTop]
        (fun x : ℝ => x / q.totient)
  exact chebyshev_asymptotic_pnt hq ha haq

/-- Arbitrarily accurate relative control of `thetaAP` beyond a fixed
threshold. -/
theorem eventually_thetaAP_ratio_close {q a : ℕ} (hq : 1 ≤ q)
    (ha : a.Coprime q) (haq : a < q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      |thetaAP q a x / (x / q.totient) - 1| < η := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hden : ∀ᶠ x : ℝ in Filter.atTop, x / (q.totient : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_ne_zero hx.ne' hφ.ne'
  have hratio : Filter.Tendsto
      (fun x : ℝ => thetaAP q a x / (x / q.totient))
      Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hden).mp
      (thetaAP_isEquivalent hq ha haq)
  exact hratio.eventually (Metric.ball_mem_nhds 1 hη)

/-- Relative ratio control rewritten as an additive error estimate. -/
theorem eventually_thetaAP_abs_sub_le {q a : ℕ} (hq : 1 ≤ q)
    (ha : a.Coprime q) (haq : a < q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      |thetaAP q a x - x / q.totient| ≤ η * (x / q.totient) := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  filter_upwards [eventually_thetaAP_ratio_close hq ha haq hη,
    eventually_gt_atTop (0 : ℝ)] with x hxclose hx
  have hmain : 0 < x / (q.totient : ℝ) := div_pos hx hφ
  have hid :
      thetaAP q a x - x / q.totient =
        (thetaAP q a x / (x / q.totient) - 1) * (x / q.totient) := by
    field_simp
  rw [hid, abs_mul, abs_of_pos hmain]
  exact mul_le_mul_of_nonneg_right hxclose.le hmain.le

/-- Uniform control of theta increments on every interval of relative length
at least `δ` inside a dyadic block.  This is the weighted fixed-modulus PNT
input used before removing logarithmic weights. -/
theorem thetaAP_dyadic_interval_estimate {q a : ℕ} (hq : 1 ≤ q)
    (ha : a.Coprime q) (haq : a < q) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ u v : ℝ, x ≤ u → u < v → v ≤ 2 * x → δ * x ≤ v - u →
        |(thetaAP q a v - thetaAP q a u) -
            (v - u) / q.totient| ≤
          ε * ((v - u) / q.totient) := by
  let η : ℝ := ε * δ / 8
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_thetaAP_abs_sub_le hq ha haq hη)
  refine ⟨max 3 X, le_max_left _ _, ?_⟩
  intro x hx u v hxu huv hvx hlen
  have hXu : X ≤ u := le_trans (le_trans (le_max_right 3 X) hx) hxu
  have hXv : X ≤ v := hXu.trans huv.le
  have huerr := hX u hXu
  have hverr := hX v hXv
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 3 X) hx)
  have hupos : 0 < u := hxpos.trans_le hxu
  have hvpos : 0 < v := hupos.trans huv
  have hrewrite :
      (thetaAP q a v - thetaAP q a u) - (v - u) / q.totient =
        (thetaAP q a v - v / q.totient) -
          (thetaAP q a u - u / q.totient) := by
    ring
  rw [hrewrite]
  calc
    |(thetaAP q a v - v / q.totient) -
        (thetaAP q a u - u / q.totient)|
        ≤ |thetaAP q a v - v / q.totient| +
            |thetaAP q a u - u / q.totient| := abs_sub _ _
    _ ≤ η * (v / q.totient) + η * (u / q.totient) :=
      add_le_add hverr huerr
    _ ≤ η * ((4 * x) / q.totient) := by
      have hu_le : u ≤ 2 * x := huv.le.trans hvx
      have huvsum : u + v ≤ 4 * x := by linarith
      rw [show η * (v / (q.totient : ℝ)) + η * (u / q.totient) =
        η * ((u + v) / q.totient) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right huvsum hφ.le) hη.le
    _ ≤ ε * ((v - u) / q.totient) := by
      rw [show η * ((4 * x) / (q.totient : ℝ)) =
        ε * ((δ * x / 2) / q.totient) by
          dsimp [η]
          ring]
      apply mul_le_mul_of_nonneg_left _ hε.le
      apply div_le_div_of_nonneg_right _ hφ.le
      nlinarith

/-- Fixed-modulus PNT on all relatively long subintervals of a dyadic block,
in the exact unweighted form needed by the covering argument. -/
theorem primeIntervalAP_card_estimate {q a : ℕ} (hq : 1 ≤ q)
    (ha : a.Coprime q) (haq : a < q) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ u v : ℝ, x ≤ u → u < v → v ≤ 2 * x → δ * x ≤ v - u →
        |(((primeIntervalAP q a u v).card : ℕ) : ℝ) -
            (v - u) / q.totient / Real.log x| ≤
          ε * ((v - u) / q.totient / Real.log x) := by
  apply primeIntervalAP_card_estimate_of_theta hq δ ε hε
  intro η hη
  exact thetaAP_dyadic_interval_estimate hq ha haq δ η hδ hη

/-- The fixed-modulus analytic input used by the public covering
formalization, now proved from `WeakPNT_AP` rather than assumed. -/
theorem PNT_fixed_modulus (q a : ℕ) (hq : 1 ≤ q) (haq : a < q)
    (hcop : a.Coprime q) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ u v : ℝ, x ≤ u → u < v → v ≤ 2 * x → δ * x ≤ v - u →
        |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
            (fun p => p.Prime ∧ p % q = a)).card : ℝ)
          - (v - u) / ((Nat.totient q : ℝ) * Real.log x)|
        ≤ ε * (v - u) / ((Nat.totient q : ℝ) * Real.log x) := by
  obtain ⟨x₀, hx₀, hmain⟩ :=
    primeIntervalAP_card_estimate hq hcop haq δ ε hδ hε
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx u v hxu huv hvx hlen
  have h := hmain x hx u v hxu huv hvx hlen
  simpa only [primeIntervalAP, div_div, mul_div_assoc] using h

/-- For every fixed modulus, reduced residue, and fixed shift, the shifted
dyadic interval `(X-h, 2X-h]` eventually contains at least a constant
multiple of the PNT main term.  The proof keeps the shorter unshifted block
`(X-h, 2(X-h)]` and applies `PNT_fixed_modulus` there.

This is the fixed-parameter precursor of the growing-modulus
Siegel--Walfisz estimate used in the BNPZ covering construction. -/
theorem eventually_fixed_shifted_dyadic_lower_real
    (Q a h : ℕ) (hQ : 2 ≤ Q) (hcop : a.Coprime Q) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (((Finset.Ioc (X - h) (2 * X - h)).filter
          (fun p => p.Prime ∧ p % Q = a % Q)).card : ℝ) ≥
        ((X - h : ℕ) : ℝ) /
          (2 * ((Nat.totient Q : ℝ) *
            Real.log ((X - h : ℕ) : ℝ))) := by
  have hQpos : 0 < Q := by omega
  have hreslt : a % Q < Q := Nat.mod_lt _ hQpos
  have hrescop : (a % Q).Coprime Q :=
    (ZMod.coprime_mod_iff_coprime a Q).2 hcop
  obtain ⟨x₀, hx₀3, hmain⟩ :=
    PNT_fixed_modulus Q (a % Q) (by omega) hreslt hrescop
      1 (by norm_num) (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (Nat.ceil x₀ + h)] with X hX
  let Y := X - h
  have hhX : h ≤ X := by omega
  have hYcast : x₀ ≤ (Y : ℝ) := by
    dsimp [Y]
    rw [Nat.cast_sub hhX]
    have hceil : x₀ ≤ (Nat.ceil x₀ : ℝ) := Nat.le_ceil x₀
    exact hceil.trans (by exact_mod_cast (Nat.le_sub_of_add_le hX))
  have hY3 : 3 ≤ Y := by
    exact_mod_cast hx₀3.trans hYcast
  have hYpos : 0 < Y := by omega
  have huvt : (Y : ℝ) < ((2 * Y : ℕ) : ℝ) := by
    exact_mod_cast (show Y < 2 * Y by omega)
  have hcast2 : ((2 * Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by norm_num
  have hvx : ((2 * Y : ℕ) : ℝ) ≤ 2 * (Y : ℝ) := hcast2.le
  have hlen : (1 : ℝ) * Y ≤ ((2 * Y : ℕ) : ℝ) - Y := by
    rw [hcast2]
    linarith
  have hestimate := hmain (Y : ℝ) hYcast (Y : ℝ) ((2 * Y : ℕ) : ℝ)
    le_rfl huvt hvx hlen
  have hestimate' :
      |((((Finset.Ioc Y (2 * Y)).filter
          (fun p => p.Prime ∧ p % Q = a % Q)).card : ℕ) : ℝ) -
          (Y : ℝ) / ((Nat.totient Q : ℝ) * Real.log Y)| ≤
        (1 / 2 : ℝ) *
          ((Y : ℝ) / ((Nat.totient Q : ℝ) * Real.log Y)) := by
    simp only [Nat.floor_natCast] at hestimate
    rw [hcast2] at hestimate
    ring_nf at hestimate ⊢
    exact hestimate
  have hsmall :
      ((Y : ℝ) / (2 * ((Nat.totient Q : ℝ) * Real.log Y))) ≤
        ((((Finset.Ioc Y (2 * Y)).filter
          (fun p => p.Prime ∧ p % Q = a % Q)).card : ℕ) : ℝ) := by
    rw [abs_le] at hestimate'
    have hhalf :
        (1 / 2 : ℝ) *
            ((Y : ℝ) / ((Nat.totient Q : ℝ) * Real.log Y)) ≤
          ((((Finset.Ioc Y (2 * Y)).filter
            (fun p => p.Prime ∧ p % Q = a % Q)).card : ℕ) : ℝ) := by
      linarith [hestimate'.1]
    rw [show (Y : ℝ) / (2 * ((Nat.totient Q : ℝ) * Real.log Y)) =
        (1 / 2 : ℝ) *
          ((Y : ℝ) / ((Nat.totient Q : ℝ) * Real.log Y)) by ring]
    exact hhalf
  have hupper : 2 * Y ≤ 2 * X - h := by
    dsimp [Y]
    omega
  have hsubset :
      (Finset.Ioc Y (2 * Y)).filter
          (fun p => p.Prime ∧ p % Q = a % Q) ⊆
        (Finset.Ioc (X - h) (2 * X - h)).filter
          (fun p => p.Prime ∧ p % Q = a % Q) := by
    dsimp [Y]
    exact Finset.filter_subset_filter _
      (Finset.Ioc_subset_Ioc le_rfl hupper)
  have hcard := Finset.card_le_card hsubset
  exact hsmall.trans (Nat.cast_le.mpr hcard)

/-- Finitely many fixed shifted residue classes have a single common
threshold.  Thus the remaining analytic gap is specifically uniformity for a
family whose moduli and shifts grow with `X`, not merely simultaneous control
of any prescribed finite family. -/
theorem eventually_finite_fixed_shifted_dyadic_lower_real
    {ι : Type*} [Finite ι] (Q a h : ι → ℕ)
    (hQ : ∀ i, 2 ≤ Q i) (hcop : ∀ i, (a i).Coprime (Q i)) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ i,
      (((Finset.Ioc (X - h i) (2 * X - h i)).filter
          (fun p => p.Prime ∧ p % Q i = a i % Q i)).card : ℝ) ≥
        ((X - h i : ℕ) : ℝ) /
          (2 * ((Nat.totient (Q i) : ℝ) *
            Real.log ((X - h i : ℕ) : ℝ))) := by
  exact Filter.eventually_all.2 fun i =>
    eventually_fixed_shifted_dyadic_lower_real
      (Q i) (a i) (h i) (hQ i) (hcop i)

end Erdos387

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

namespace Erdos387.CoverBPZ

open _root_.Finset

theorem padicValNat_factorial_eq_sum (p k : ℕ) [hp : Fact p.Prime] :
    padicValNat p k.factorial = ∑ u ∈ Ico 1 (Nat.log p k + 1), k / p^u := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  exact padicValNat_factorial (Nat.lt_succ_of_le (le_refl _))

end Erdos387.CoverBPZ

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

/-! ### Upstream module `ErdosProblems/Erdos387/DivisorTupleCRT.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# CRT residue of a residual-divisor tuple

This formalizes the congruence `n ≡ γ_d (mod d)` used throughout BNPZ
Sections 6--10 when `d = ∏ i, d_i` and `d_i ∣ n-i` are pairwise coprime.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/DivisorStructure.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The almost-prime case split in the BNPZ divisor argument

This file formalizes the elementary factorization step between Propositions
6.4 and 6.5 of Bui--Naprienko--Pratt--Zaharescu.  If an integer has no
factorization whose two factors both exceed a threshold `y`, its `y`-smooth
part is at most `y ^ 3`, and it has at most one prime factor above `y`, with
multiplicity one.  Consequently it is a small smooth factor times either
`1` or one large prime.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/ErrorClasses.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Exhaustion of the BNPZ divisor error classes

The analytic estimates use different tools according to the sizes and
factorizations of the residual-divisor components.  This file proves that the
corresponding finite cases really exhaust every tuple.  Thresholds are kept
as natural numbers so later modules can instantiate them by the required
integer floors of powers of `x`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/ErrorCounting.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite error sets for the BNPZ divisor argument

This module turns the component-level exhaustion into a literal cover of the
bad finite set and proves the resulting cardinality inequality.  The later
analytic modules therefore only need to bound the four named finite sets.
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

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/StandardStatement.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Standard weighted Bombieri--Vinogradov statement

This Mathlib-only file states the natural-endpoint specialization of the
weighted progression estimate in `Vaughan1980`, pp. 113--115, equation (9).
The final declaration is a proposition only; this file asserts no theorem
proving Bombieri--Vinogradov.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/StandardCompatibility.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Compatibility of the standard and historical weighted interfaces

This file is the finite, definitional bridge between the independent public
standard statement and the historical natural-endpoint interface.  It does
not import, or consume, any closed Bombieri--Vinogradov theorem.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/WeightedCenterBridge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Recentring the standard weighted interface

The standard source term `y / phi(q)` is converted to the internal global
Chebyshev centre `psi(y) / phi(q)` by finite triangle inequalities.  The
modulus-one term is retained explicitly; it is the global error needed by the
later logarithmic-saving argument.  This file contains no PNT-prefix or
closed Bombieri--Vinogradov theorem.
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

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/WeightedPntPrefix.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The modulus-one weighted prefix

SEM-579 gives a strong natural-endpoint estimate for `psi`.  At modulus one
the standard weighted discrepancy is `|psi(y)-y|`.  The proof below first
builds an exponential envelope uniformly over `2 <= y <= x`, splitting at
`sqrt x`, and then absorbs that envelope into an arbitrary logarithmic power.
This owner deliberately does not import any prime-counting or closed
Bombieri--Vinogradov theorem.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Proof/WeightedMainTheorem.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Unconditional standard weighted Bombieri--Vinogradov

SEM-571 supplies the all-cutoff estimate after centering at `psi(y)/phi(q)`.
The finite bridge recenters in the reverse direction, retaining its modulus-one
term; the SEM-579 prefix estimate bounds that term with one spare logarithm.
The natural exponent is chosen strictly above `A + 5`, so it also satisfies the
public `A + 4` window.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/WeightedPrimePower.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Neutral prime-power envelope for the weighted window

This file isolates the elementary square-root estimate needed when the
Chebyshev `psi` sum is converted to the prime-weighted sum.  The logarithmic
window uses a natural exponent, matching the public weighted statement.  No
Bombieri--Vinogradov or prime-counting theorem is imported here.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/WeightedCutoff.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Neutral natural cutoff adapter

The two results below are scalar facts only.  They place the natural cutoff
`floor (x ^ theta)` in the natural-exponent weighted window and establish its
nonzero branch.  This module has no dependence on a Bombieri--Vinogradov
estimate or on a prime-counting/cutoff consumer theorem.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Analytic/WeightedPrimeLevel.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Conditional weighted-to-prime level adapter

This module consumes the public weighted Bombieri--Vinogradov proposition at
the target exponent `A + 1`.  The target cutoff itself supplies the nonnegative
modulus-one summand used to recenter the estimate.  It deliberately has no
dependency on a closed weighted theorem, the PNT-prefix adapter, or the old
prime-level consumer.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Proof/StandardToNatural.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Standard weighted to natural Maynard interface

This wrapper is intentionally conditional: its only analytic input is the
public weighted proposition.  In particular it cannot see an unconditional
weighted theorem or any closed natural Bombieri--Vinogradov export.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Proof/WeightedComposition.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Unconditional standard-to-natural composition

The only edge that joins the closed weighted theorem to the conditional
normalization branch is this file.  Keeping that edge explicit makes the
conditional closure auditable on its own.
-/

end

/-! ### Upstream module `BoundedGaps/BombieriVinogradov/Proof/MainTheorem.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Unconditional Bombieri--Vinogradov theorem

This is the proof export for the exact Mathlib-only proposition frozen in
`BombieriVinogradov/Statement.lean`. Semantic review: `SEM-577`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/UniformAnalyticInputs.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Uniform shifted prime counts from Bombieri--Vinogradov

This module adapts the axiom-free Bombieri--Vinogradov theorem from the
`BoundedGaps` dependency to the growing-polylogarithmic shifted lower bound
used by the wide BNPZ cover.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/UnconditionalCover.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Unconditional BNPZ wide cover

The Bombieri--Vinogradov adapter proves the only analytic hypothesis of the
ported public cover, so its Section 6 interface is now available without a
project-local assumption.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/RefinedCover.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Unconditional refined BNPZ cover

The public covering construction removes prime divisors at most `k`.  BNPZ
also refine its progression modulo the product of the primes in `(k, 2k)`.
This file carries out that finite CRT refinement and proves the literal
`BPZSection6InputRefined` interface without any additional hypothesis.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/RefinedSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Exact sieve on the refined BNPZ progression

Section 6 of BNPZ works modulo
`M = N_k * ∏_{k < p < 2k} p`.  This file transports the exact CRT-density
calculation and the finite Brun sieve to that refined progression.  The
remaining sieving primes are those at least `2k` and below `z`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/RefinedErrorCounting.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Error-class counting on the refined BNPZ progression

This is the exact finite `S - E` interface used after imposing
`n ≡ k (mod p)` for every prime `k < p < 2k`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/RefinedDivisorCongruence.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Simultaneous progression and divisor congruences

For a refined rough candidate, every represented near-top divisor `d` is
coprime to the fixed progression modulus `M`.  Hence the conditions
`n ≡ γ (mod M)` and `n ≡ γ_d (mod d)` combine into one class modulo
`M d`, exactly as in BNPZ Sections 6--10.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/TupleCertificateCounting.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite tuple certificates for divisor-error counting

The analytic union bounds must be indexed independently of the candidate
`n`.  A `TupleCertificate k X` is a positive pairwise-coprime `k`-tuple of
integers at most `X`, together with its product and canonical CRT residue.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/DivisorSwitching.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Divisor switching for the large-component error

This file formalizes the elementary geometric step in BNPZ Proposition 6.2.
If the distinguished component `eᵢ` of a near-top divisor is large, replace
it by the complementary divisor `bᵢ` in the residual `(n-i)/gᵢ`.  If `D` is
the product of all other components, then `bᵢ < D` and the new CRT modulus is
`D*bᵢ`, rather than `D*eᵢ`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/RoughReciprocal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Reciprocal sums of switched rough tuples

This file reduces the reciprocal main sum after divisor switching to the
`k`th power of a one-dimensional reciprocal sum over `z`-rough integers.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/Distribution.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Derived prime-distribution interfaces for Maynard's reduction

The independent statement surface is `BombieriVinogradov/Statement.lean`.
This module proves order facts and packages fixed witnesses used by the sieve
consumers; it still does not assert Bombieri--Vinogradov.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardCoprimeHarmonic.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A finite coprime harmonic bound

Quotient/remainder blocks modulo `W` give an elementary upper bound with the
correct reduced-residue density.
-/

end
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

/-! ### Upstream module `BoundedGaps/Maynard/PreSievedPrimeMertens.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The pre-sieved prime Mertens interval estimate

Deleting primes dividing `D#` can only decrease the interval sum. The deleted
mass is at most the initial prime logarithmic harmonic sum at `D`, so SEM-162
gives precisely the `O(1 + log D)` lower-error parameter used by Maynard.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/PreSieveLocalSeries.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Pre-sieve local density and singular series

This evaluates the two finite arithmetic ingredients in the concrete
specialization of Maynard's weighted summation lemma.
-/

end
end

/-! ### Upstream module `BoundedGaps/Foundations/Admissible.lean` -/

section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

/-!
# The explicit 105-tuple used for the constant 600

The tuple is the one printed in the footnote following the proof of
Maynard2013v3, Theorem 1.3.  Admissibility is expressed by the equivalent
finite residue condition: for every prime `p`, the residues of the tuple
modulo `p` occupy fewer than all `p` classes.
-/

namespace BoundedGaps

def engelsmaTuple : Finset ℕ :=
  [0, 10, 12, 24, 28, 30, 34, 42, 48, 52, 54, 64, 70, 72, 78, 82, 90, 94,
    100, 112, 114, 118, 120, 124, 132, 138, 148, 154, 168, 174, 178, 180,
    184, 190, 192, 202, 204, 208, 220, 222, 232, 234, 250, 252, 258, 262,
    264, 268, 280, 288, 294, 300, 310, 322, 324, 328, 330, 334, 342, 352,
    358, 360, 364, 372, 378, 384, 390, 394, 400, 402, 408, 412, 418, 420,
    430, 432, 442, 444, 450, 454, 462, 468, 472, 478, 484, 490, 492, 498,
    504, 510, 528, 532, 534, 538, 544, 558, 562, 570, 574, 580, 582, 588,
    594, 598, 600].toFinset

theorem engelsmaTuple_card : engelsmaTuple.card = 105 := by
  decide

end BoundedGaps

end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/PreSieve.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# The pre-sieving residue class

Maynard2013v3, Section 5 outline (source lines 193--200), uses admissibility
and the Chinese remainder theorem to choose `v₀` with every `v₀+h` coprime to
the product of the small primes.
-/

end

/-! ### Upstream module `BoundedGaps/Statement.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Public statement for Maynard's bounded-gaps theorem

This file is the deliberately small, expert-facing trust surface. The source
form is Maynard2013v3, Theorem 1.3 (`thrm:Unconditional`), which is phrased
using the increasing sequence of primes and a liminf. We use the equivalent
index-free formulation `boundedGapsStatement`. This surface contains the
project-specific definitions and exact proposition, while the proved theorem
is exported from `Proof/MainTheorem.lean`, which imports this file. Analytic
implementation details remain in importing proof modules. `Audit/Statement.lean`
checks this surface, and `Audit/MainTheorem.lean` checks the final export.
-/

end

/-! ### Upstream module `BoundedGaps/Proof/TupleBridge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Transfer from prime shifts to bounded gaps

Maynard2013v3, Proposition `prpstn:Explicit` (source lines 217--231), produces
arbitrarily large translates containing several primes.  This file isolates
the elementary finite-set transfer from that output to Theorem 1.3.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/Positivity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Positivity in the improved GPY method

Maynard2013v3, Section 3, equation `eq:BasicSum` (source lines 154--175),
observes that a positive weighted excess with nonnegative weights forces a
translate containing more than the threshold number of primes.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/SquareWeights.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite multidimensional square weights

This is the finite-support form of Maynard2013v3, equation `eq:WChoice`
(source lines 171--175).  The later arithmetic restrictions on the
coefficients are deliberately separate from this elementary wrapper.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/SieveSums.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Exact finite pre-sieved sieve sums

Maynard2013v3, Section 5, lines 193--200 and the proof of
`lmm:S1Expression1` (lines 272--280), uses square weights supported on one
residue class. This file records the finite identities before asymptotics.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/Congruence.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Simultaneous congruences as one CRT class

Maynard2013v3, Section 5 (source lines 273--280), identifies compatible
congruence conditions with one residue class modulo the product of the
pairwise-coprime moduli.  This file records that finite CRT step in the
list-indexed form supplied by Mathlib.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/TupleSupport.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Arithmetic support of Maynard divisor tuples

Maynard2013v3, Section 5 (source lines 262--265), restricts the tuple product
to be below `R`, coprime to `W`, and squarefree.
-/

namespace BoundedGaps.Maynard

/-- Product of all divisor coordinates indexed by the finite shift set. -/
def divisorTupleProduct (H : Finset ℕ) (d : H → ℕ) : ℕ :=
  ∏ h : H, d h

/-- The exact cutoff, small-prime coprimality, and squarefree support from
Maynard2013v3, Section 5. -/
def IsMaynardDivisorTuple (H : Finset ℕ) (R W : ℕ) (d : H → ℕ) : Prop :=
  divisorTupleProduct H d < R ∧
    Nat.Coprime (divisorTupleProduct H d) W ∧
    Squarefree (divisorTupleProduct H d)

theorem squarefree_iff_moebius_sq_eq_one (n : ℕ) :
    Squarefree n ↔ ArithmeticFunction.moebius n ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_sq]
  by_cases h : Squarefree n <;> simp [h]

theorem divisorTupleCoordinate_dvd_product {H : Finset ℕ}
    (d : H → ℕ) (h : H) :
    d h ∣ divisorTupleProduct H d := by
  unfold divisorTupleProduct
  exact Finset.dvd_prod_of_mem d (Finset.mem_univ h)

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/CongruenceCount.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# LCM normalization for the S1 congruence system

Maynard2013v3, Section 5, in the proof of `lmm:S1Expression1` (source lines
273--277), replaces the two divisibility conditions at each shift by the
least common multiple `[d_i,e_i]`.  This file records that finite arithmetic
step before adding the pre-sieving modulus or applying CRT.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/PairSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The compatible finite S1 pair sum

Maynard2013v3, Section 5, in the proof of `lmm:S1Expression1` (source lines
277--297), restricts the expanded pair sum to compatible divisor tuples.  The
restriction is justified by the small-prime modulus `W`; this file records the
finite version with that separation hypothesis explicit.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/MainTerm.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# LCM and totient expansion of the S1 main term

Maynard2013v3, Section 5, in the proof of `lmm:S1Expression1` (source lines
298--305), factors `N/W` from the compatible pair sum and expands every
inverse lcm by a finite common-divisor totient sum.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/Mobius.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Möbius indicator for cross-coordinate compatibility

Maynard2013v3, Section 5, in the proof of `lmm:S1Expression1` (source lines
305--313), removes the cross-coordinate coprimality restriction by inserting
one finite Möbius divisor sum for each ordered off-diagonal coordinate pair.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/Growth.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Elementary logarithmic growth bounds

The modulus-count contribution in Maynard2013v3, Section 5, is absorbed by an
arbitrary logarithmic power.  This file extracts that step from Mathlib's
little-o theorem so it can be audited independently of the sieve.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/IntervalDistribution.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Interval prime discrepancies

Maynard2013v3, Section 5, defines the interval error `E(N,q)` for
`N <= n < 2N`.  This file keeps those endpoints explicit and proves the finite
count identity needed to compare it with global prime counts.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2Pair.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Exact prime-weighted pair expansion

Maynard2013v3, Section 5, defines `S₂` as the square sieve weight multiplied
by the number of prime shifts (source lines 205--216). This file records the
finite pair expansion and its compatible-pair restriction before any prime
progression estimate or Bombieri--Vinogradov input.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2PrimeSupport.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Non-reduced shifted progression support for S2

Maynard2013v3, in the proof of `lmm:S2Expression1` (source lines 351--360),
observes that a shift contribution vanishes unless the corresponding divisor
coordinates are both one. This file proves the finite prime-divisibility
version under an explicit scale inequality.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2Distribution.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Conditional distribution aggregation for shifted S2 progressions

Maynard2013v3, Section 1 and the proof of `lmm:S2Expression1` (source lines
56--60 and 395--410), bounds prime progression errors by a level-of-
distribution estimate. This file records the finite endpoint aggregation and
the subset corollary of the explicit `hasPrimeLevel` interface.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2Moduli.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Supported CRT modulus sets for S2

Maynard2013v3, in the proof of `lmm:S2Expression1` (source lines 395--410),
applies prime distribution estimates to the CRT moduli generated by supported
divisor-tuple pairs. This file packages that finite modulus image and its
uniform cutoff inclusion.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2Restricted.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Restricted compatible pair-shift indices for S2

Maynard2013v3, in the proof of `lmm:S2Expression1` (source lines 351--360),
restricts the `m`-shift contribution to supported pairs with `d_m=e_m=1`.
This file records the exact finite restricted sum and its pair/shift index.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2ReducedResidue.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Reduced CRT residues for shifted S2 progressions

Maynard2013v3, in the proof of `lmm:S2Expression1` (source lines 351--360),
uses that the translated CRT class is reduced precisely on the surviving
`d_h=e_h=1` contribution. This file proves the needed forward implication with
the pre-sieve and shift-difference hypotheses explicit.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2Multiplicity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Finite modulus-fiber multiplicities for S2

Maynard2013v3, in the error aggregation of `lmm:S2Expression1` (source lines
395--410), groups divisor-pair contributions by their CRT modulus. This file
records the exact finite fiber identity and a bound with explicit maximum fiber
cardinality.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2ConcreteDistribution.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Conditional distribution bound for the concrete S2 index

Maynard2013v3, in the error estimate of `lmm:S2Expression1` (source lines
353--369), groups the compatible divisor-pair errors by their CRT modulus.
This file instantiates the generic indexed level-of-distribution theorem for
the exact pair/shift index, retaining the fiber cap as an explicit hypothesis.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2ShiftedAggregation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Aggregating the shifted S2 endpoint discrepancies

Maynard2013v3, in the error estimate for `lmm:S2Expression1` (source lines
363--370), applies a uniform distribution estimate to the finitely many shifted
prime progressions. This file retains each shifted endpoint and performs that
finite aggregation explicitly.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2ActualError.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The actual coefficient-weighted shifted S2 error

Maynard2013v3, in the proof of `lmm:S2Expression1` (source lines 351--370),
weights each surviving shifted CRT progression error by two sieve
coefficients. This file connects that exact finite error sum to the shifted
endpoint envelope.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2ModulusSquarefree.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Squarefree S2 CRT moduli

Maynard2013v3, in the error part of `lmm:S2Expression1` (source line 363),
uses that the CRT moduli generated by supported divisor pairs are squarefree.
This file derives that property from the tuple support, cross-coordinate
coprimality, and squarefreeness of the pre-sieving modulus.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2FiberBounds.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Modulus-dependent S2 fiber bounds

Maynard2013v3, in the error part of `lmm:S2Expression1` (source lines
363--365), groups supported divisor pairs by their CRT modulus.  This file
proves the elementary arithmetic containment needed for a modulus-dependent
fiber bound.  The source's sharper `tau_{3k}` estimate remains a separate
analytic/combinatorial obligation.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2OrderedFactorFiber.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Ordered-factor S2 fiber bounds

Maynard2013v3, in the error part of `lmm:S2Expression1` (source lines
363--367), controls repeated divisor pairs by a fixed-order divisor function.
This file gives an exact gcd/quotient encoding into `Nat.finMulAntidiag` for
the CRT modulus. One extra coordinate records the fixed pre-sieving factor
`W`; removing it to match the source's `tau_{3k}` notation remains separate.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2TauFiber.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Source-shaped tau bounds for S2 modulus fibers

Maynard2013v3, in the error part of `lmm:S2Expression1` (source lines
363--367), bounds the divisor-pair multiplicity at a squarefree modulus `m`
by `tau_{3k}(m)`.  This file removes the fixed `W` coordinate from the ordered
factor encoding and obtains the corresponding `(3k)^(omega m)` bound.  The
project's combined pair/shift index retains one explicit factor `k`.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardWeights.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite Maynard divisor coefficients

Maynard2013v3, Proposition `MainProp` (source lines 202--216), defines the
multidimensional Selberg coefficient from a simplex function `F`. This module
records the finite source-shaped coefficient and its elementary support facts;
the asymptotic estimates remain separate obligations.
-/

namespace BoundedGaps.Maynard

/-- Coordinatewise finite box for the auxiliary divisor tuple `r`. -/
def maynardDivisorTupleBox (H : Finset ℕ) (R : ℕ) : Finset (H → ℕ) :=
  Fintype.piFinset (fun _ : H => (Finset.range R).filter (fun n => 0 < n))

theorem mem_maynardDivisorTupleBox_iff
    {H : Finset ℕ} {R : ℕ} {r : H → ℕ} :
    r ∈ maynardDivisorTupleBox H R ↔ ∀ h : H, 1 ≤ r h ∧ r h < R := by
  classical
  simp only [maynardDivisorTupleBox, Fintype.mem_piFinset, Finset.mem_filter,
    Finset.mem_range, Nat.succ_le_iff]
  aesop

/-- Finite divisor-tuple support consumed by the exact sieve sums. -/
noncomputable def maynardDivisorTupleSupport
    (H : Finset ℕ) (R W : ℕ) : Finset (H → ℕ) := by
  classical
  exact (maynardDivisorTupleBox H R).filter (IsMaynardDivisorTuple H R W)

theorem mem_maynardDivisorTupleSupport_iff
    {H : Finset ℕ} {R W : ℕ} {d : H → ℕ} :
    d ∈ maynardDivisorTupleSupport H R W ↔
      d ∈ maynardDivisorTupleBox H R ∧ IsMaynardDivisorTuple H R W d := by
  classical
  simp [maynardDivisorTupleSupport]

theorem isMaynardDivisorTuple_of_mem_support
    {H : Finset ℕ} {R W : ℕ} {d : H → ℕ}
    (hd : d ∈ maynardDivisorTupleSupport H R W) :
    IsMaynardDivisorTuple H R W d :=
  (mem_maynardDivisorTupleSupport_iff.mp hd).2

/-- The finite source-shaped Maynard coefficient for a function on `H`-tuples.

The positive coordinate box and explicit product cutoff keep the auxiliary sum
finite and record the support used in the source when `F` is simplex-supported.
-/
noncomputable def maynardCoefficient
    (H : Finset ℕ) (R W : ℕ) (F : (H → ℝ) → ℝ)
    (d : H → ℕ) : ℝ :=
  if Nat.Coprime (divisorTupleProduct H d) W then
    (∏ h : H, (ArithmeticFunction.moebius (d h) : ℝ) * d h) *
      ∑ r ∈ maynardDivisorTupleBox H R,
        if divisorTupleProduct H r < R ∧
            (∀ h : H, d h ∣ r h) ∧
            Nat.Coprime (divisorTupleProduct H r) W then
          ((ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
            ∏ h : H, (Nat.totient (r h) : ℝ)) *
            F (fun h => Real.log (r h) / Real.log R)
        else 0
  else 0

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardArithmeticBounds.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Elementary arithmetic bounds for Maynard coefficients

This module begins the source-strength finite coefficient estimate used in
Maynard2013v3, Proposition `MainProp` (source lines 201--216). The first
lemma isolates the squarefree reciprocal-totient inequality. The next lemmas
sum the divisor envelope and bound it by a square of the harmonic logarithmic
envelope. The final lemmas give a fixed-dimensional positive product-tuple
count with the corresponding harmonic logarithmic power.
-/

namespace BoundedGaps.Maynard

private def positiveProductPairs (R : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter
    (fun dm => dm.1 * dm.2 ≤ R)

theorem sum_card_divisors_div_le_reciprocal_sq (R : ℕ) :
    ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) / n ≤
      (∑ d ∈ Finset.Icc 1 R, (d : ℝ)⁻¹) ^ 2 := by
  calc
    ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) / n =
        ∑ n ∈ Finset.Icc 1 R, ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ = ∑ x ∈ (Finset.Icc 1 R).sigma (fun n => n.divisors),
        (x.1 : ℝ)⁻¹ := by
      rw [Finset.sum_sigma']
    _ = ∑ dm ∈ positiveProductPairs R,
        ((dm.1 * dm.2 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_bij'
        (fun x _ => (x.2, x.1 / x.2))
        (fun dm _ => ⟨dm.1 * dm.2, dm.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hmem := Finset.mem_sigma.mp hx
        have hn := Finset.mem_Icc.mp hmem.1
        have hdvd := (Nat.mem_divisors.mp hmem.2).1
        have hnpos : 0 < x.1 := zero_lt_one.trans_le hn.1
        have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hnpos
        have hdn : x.2 ≤ x.1 := Nat.le_of_dvd hnpos hdvd
        have hqpos : 0 < x.1 / x.2 := Nat.div_pos hdn hdpos
        have hprod : x.2 * (x.1 / x.2) = x.1 :=
          Nat.mul_div_cancel' hdvd
        simp only [positiveProductPairs, Finset.mem_filter,
          Finset.mem_product]
        exact ⟨⟨Finset.mem_Icc.mpr ⟨hdpos, hdn.trans hn.2⟩,
          Finset.mem_Icc.mpr
            ⟨hqpos, (Nat.div_le_self _ _).trans hn.2⟩⟩,
          hprod.trans_le hn.2⟩
      · intro dm hdm
        simp only [positiveProductPairs, Finset.mem_filter,
          Finset.mem_product] at hdm
        have hdmem := Finset.mem_Icc.mp hdm.1.1
        have hmmem := Finset.mem_Icc.mp hdm.1.2
        have hdpos : 0 < dm.1 := zero_lt_one.trans_le hdmem.1
        have hmpos : 0 < dm.2 := zero_lt_one.trans_le hmmem.1
        simp only [Finset.mem_sigma]
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdpos hmpos, hdm.2⟩,
          Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right _ _,
            (Nat.mul_pos hdpos hmpos).ne'⟩⟩
      · intro x hx
        have hmem := Finset.mem_sigma.mp hx
        have hdvd := (Nat.mem_divisors.mp hmem.2).1
        apply Sigma.ext
        · exact Nat.mul_div_cancel' hdvd
        · simp
      · intro dm hdm
        simp only [positiveProductPairs, Finset.mem_filter,
          Finset.mem_product] at hdm
        have hdmem := Finset.mem_Icc.mp hdm.1.1
        have hdpos : 0 < dm.1 := zero_lt_one.trans_le hdmem.1
        apply Prod.ext
        · rfl
        · exact Nat.mul_div_cancel_left _ hdpos
      · intro x hx
        have hmem := Finset.mem_sigma.mp hx
        have hdvd := (Nat.mem_divisors.mp hmem.2).1
        rw [Nat.mul_div_cancel' hdvd]
    _ ≤ ∑ dm ∈ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R),
        ((dm.1 * dm.2 : ℕ) : ℝ)⁻¹ := by
      rw [positiveProductPairs, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro dm hdm
      split_ifs
      · exact le_rfl
      · positivity
    _ = (∑ d ∈ Finset.Icc 1 R, (d : ℝ)⁻¹) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [Nat.cast_mul, mul_inv]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring

theorem sum_card_divisors_div_le_harmonic_sq (R : ℕ) :
    ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) / n ≤
      ((harmonic R : ℚ) : ℝ) ^ 2 := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact sum_card_divisors_div_le_reciprocal_sq R

theorem sum_card_divisors_div_le_one_add_log_sq (R : ℕ) :
    ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) / n ≤
      (1 + Real.log R) ^ 2 := by
  refine (sum_card_divisors_div_le_harmonic_sq R).trans ?_
  have hnonneg : 0 ≤ ((harmonic R : ℚ) : ℝ) := by
    by_cases hR : R = 0
    · simp [hR, harmonic]
    · rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact Finset.sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)
  have hle : ((harmonic R : ℚ) : ℝ) ≤ 1 + Real.log R :=
    harmonic_le_one_add_log R
  exact (sq_le_sq₀ hnonneg (hnonneg.trans hle)).2 hle

set_option maxHeartbeats 800000 in
theorem abs_maynardCoefficient_le_log_envelope
    (H : Finset ℕ) (R W : ℕ) (F : (H → ℝ) → ℝ)
    (d : H → ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ x, |F x| ≤ B)
    (hd : d ∈ maynardDivisorTupleSupport H R W) :
    |maynardCoefficient H R W F d| ≤
      (R : ℝ) * B * (1 + Real.log R) ^ (2 * Fintype.card H) := by
  classical
  let box : Finset (H → ℕ) := maynardDivisorTupleBox H R
  have hbox : d ∈ box := (mem_maynardDivisorTupleSupport_iff.mp hd).1
  have hprod_pos : 0 < divisorTupleProduct H d := by
    unfold divisorTupleProduct
    apply Finset.prod_pos
    intro h _
    exact_mod_cast ((mem_maynardDivisorTupleBox_iff.mp hbox) h).1
  have hprod_lt : divisorTupleProduct H d < R :=
    (isMaynardDivisorTuple_of_mem_support hd).1
  have houter :
      |∏ h : H, (ArithmeticFunction.moebius (d h) : ℝ) * d h| ≤
        (divisorTupleProduct H d : ℝ) := by
    calc
      |∏ h : H, (ArithmeticFunction.moebius (d h) : ℝ) * d h| ≤
          ∏ h : H, (d h : ℝ) := by
        rw [Finset.abs_prod]
        apply Finset.prod_le_prod
        · intro h _
          exact abs_nonneg _
        · intro h _
          have hdh : (0 : ℝ) ≤ d h := by positivity
          calc
            |(ArithmeticFunction.moebius (d h) : ℝ) * d h| =
                |(ArithmeticFunction.moebius (d h) : ℝ)| * |(d h : ℝ)| :=
              abs_mul _ _
            _ = |(ArithmeticFunction.moebius (d h) : ℝ)| * (d h : ℝ) := by
              rw [abs_of_nonneg hdh]
            _ ≤ 1 * (d h : ℝ) :=
              mul_le_mul_of_nonneg_right (by
                rcases ArithmeticFunction.moebius_eq_or (d h) with h | h | h <;>
                  simp [h]) hdh
            _ = (d h : ℝ) := one_mul _
      _ = (divisorTupleProduct H d : ℝ) := by
        simp [divisorTupleProduct]
  have hcop : Nat.Coprime (divisorTupleProduct H d) W :=
    (isMaynardDivisorTuple_of_mem_support hd).2.1
  have hinner :
      |∑ r ∈ box,
          if divisorTupleProduct H r < R ∧
              (∀ h : H, d h ∣ r h) ∧
              Nat.Coprime (divisorTupleProduct H r) W then
            ((ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
              ∏ h : H, (Nat.totient (r h) : ℝ)) *
              F (fun h : H => Real.log (r h) / Real.log R)
          else 0| ≤
      B * (1 + Real.log R) ^ (2 * Fintype.card H) := by
    let fullbox : Finset (H → ℕ) :=
      Fintype.piFinset (fun _ : H => Finset.Icc 1 R)
    let L : ℝ := 1 + Real.log R
    have hsubset : box ⊆ fullbox := by
      intro r hr
      apply Fintype.mem_piFinset.mpr
      intro h
      have hrh := (mem_maynardDivisorTupleBox_iff.mp hr) h
      exact Finset.mem_Icc.mpr ⟨hrh.1, hrh.2.le⟩
    have hweight_nonneg : ∀ r ∈ fullbox, 0 ≤
        ∏ h : H, ((r h).divisors.card : ℝ) / r h := by
      intro r hr
      apply Finset.prod_nonneg
      intro h _
      positivity
    have hterm : ∀ r ∈ box,
        |if divisorTupleProduct H r < R ∧
            (∀ h : H, d h ∣ r h) ∧
            Nat.Coprime (divisorTupleProduct H r) W then
          ((ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
            ∏ h : H, (Nat.totient (r h) : ℝ)) *
            F (fun h : H => Real.log (r h) / Real.log R)
          else 0| ≤
          B * ∏ h : H, ((r h).divisors.card : ℝ) / r h := by
      intro r hr
      by_cases hcond : divisorTupleProduct H r < R ∧
          (∀ h : H, d h ∣ r h) ∧
          Nat.Coprime (divisorTupleProduct H r) W
      · rw [if_pos hcond, abs_mul]
        by_cases hsq : Squarefree (divisorTupleProduct H r)
        · have hmu :
              (ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 = 1 := by
            exact_mod_cast (squarefree_iff_moebius_sq_eq_one _).mp hsq
          have hden_pos : 0 < ∏ h : H, (Nat.totient (r h) : ℝ) := by
            apply Finset.prod_pos
            intro h _
            apply Nat.cast_pos.mpr
            apply Nat.totient_pos.mpr
            exact Nat.zero_lt_of_lt
              ((mem_maynardDivisorTupleBox_iff.mp hr) h).1
          have hfrac :
              |(ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
                ∏ h : H, (Nat.totient (r h) : ℝ)| ≤
                ∏ h : H, ((r h).divisors.card : ℝ) / r h := by
            rw [hmu, abs_div, abs_of_pos hden_pos]
            simp only [abs_one]
            rw [one_div]
            rw [← Finset.prod_inv_distrib]
            apply Finset.prod_le_prod
            · intro h _
              positivity
            · intro h _
              exact inv_totient_le_card_divisors_div
                (hsq.squarefree_of_dvd (divisorTupleCoordinate_dvd_product r h))
          calc
            |(ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
                ∏ h : H, (Nat.totient (r h) : ℝ)| *
                |F (fun h : H => Real.log (r h) / Real.log R)| ≤
                (∏ h : H, ((r h).divisors.card : ℝ) / r h) * B :=
              calc
                |(ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
                    ∏ h : H, (Nat.totient (r h) : ℝ)| *
                    |F (fun h : H => Real.log (r h) / Real.log R)| ≤
                    (∏ h : H, ((r h).divisors.card : ℝ) / r h) *
                      |F (fun h : H => Real.log (r h) / Real.log R)| :=
                  mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
                _ ≤ (∏ h : H, ((r h).divisors.card : ℝ) / r h) * B :=
                  by
                    have hw : 0 ≤
                        ∏ h : H, ((r h).divisors.card : ℝ) / r h := by
                      apply Finset.prod_nonneg
                      intro h _
                      positivity
                    exact mul_le_mul_of_nonneg_left
                      (hF (fun h : H => Real.log (r h) / Real.log R)) hw
            _ = B * ∏ h : H, ((r h).divisors.card : ℝ) / r h := by
              rw [mul_comm]
        · have hmu : ArithmeticFunction.moebius (divisorTupleProduct H r) = 0 :=
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
          have hw : 0 ≤ ∏ h : H, ((r h).divisors.card : ℝ) / r h := by
            apply Finset.prod_nonneg
            intro h _
            positivity
          have hfrac_zero :
              |(ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
                ∏ h : H, (Nat.totient (r h) : ℝ)| = 0 := by
            rw [hmu]
            norm_num
          rw [hfrac_zero, zero_mul]
          exact mul_nonneg hB hw
      · rw [if_neg hcond]
        have hw : 0 ≤ ∏ h : H, ((r h).divisors.card : ℝ) / r h := by
          apply Finset.prod_nonneg
          intro h _
          positivity
        rw [abs_zero]
        exact mul_nonneg hB hw
    have hsum :
        (∑ r ∈ box, ∏ h : H, ((r h).divisors.card : ℝ) / r h) ≤
          L ^ (2 * Fintype.card H) := by
      calc
        (∑ r ∈ box, ∏ h : H, ((r h).divisors.card : ℝ) / r h) ≤
            ∑ r ∈ fullbox, ∏ h : H, ((r h).divisors.card : ℝ) / r h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun r hr _ => hweight_nonneg r hr)
        _ = ∏ h : H, ∑ n ∈ Finset.Icc 1 R,
            ((n.divisors.card : ℝ) / n) := by
          rw [Finset.sum_prod_piFinset (Finset.Icc 1 R)
            (fun _ n => ((n.divisors.card : ℝ) / n))]
        _ ≤ ∏ h : H, L ^ 2 := by
          apply Finset.prod_le_prod
          · intro h _
            apply Finset.sum_nonneg
            intro n _
            positivity
          · intro h _
            exact sum_card_divisors_div_le_one_add_log_sq R
        _ = L ^ (2 * Fintype.card H) := by
          rw [Finset.prod_const, Finset.card_univ]
          rw [← pow_mul]
    calc
      |∑ r ∈ box,
          if divisorTupleProduct H r < R ∧
              (∀ h : H, d h ∣ r h) ∧
              Nat.Coprime (divisorTupleProduct H r) W then
            ((ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
              ∏ h : H, (Nat.totient (r h) : ℝ)) *
              F (fun h : H => Real.log (r h) / Real.log R)
          else 0| ≤
          ∑ r ∈ box, |if divisorTupleProduct H r < R ∧
              (∀ h : H, d h ∣ r h) ∧
              Nat.Coprime (divisorTupleProduct H r) W then
            ((ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
              ∏ h : H, (Nat.totient (r h) : ℝ)) *
              F (fun h : H => Real.log (r h) / Real.log R)
          else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ box, B * ∏ h : H, ((r h).divisors.card : ℝ) / r h :=
        Finset.sum_le_sum (fun r hr => hterm r hr)
      _ = B * ∑ r ∈ box, ∏ h : H, ((r h).divisors.card : ℝ) / r h := by
        rw [Finset.mul_sum]
      _ ≤ B * L ^ (2 * Fintype.card H) :=
        mul_le_mul_of_nonneg_left hsum hB
      _ = B * (1 + Real.log R) ^ (2 * Fintype.card H) := by
        rfl
  rw [maynardCoefficient, if_pos hcop, abs_mul]
  calc
    |∏ h : H, (ArithmeticFunction.moebius (d h) : ℝ) * d h| *
          |∑ r ∈ box,
            if divisorTupleProduct H r < R ∧
                (∀ h : H, d h ∣ r h) ∧
                Nat.Coprime (divisorTupleProduct H r) W then
              ((ArithmeticFunction.moebius (divisorTupleProduct H r) : ℝ) ^ 2 /
                ∏ h : H, (Nat.totient (r h) : ℝ)) *
                F (fun h : H => Real.log (r h) / Real.log R)
            else 0| ≤
        (divisorTupleProduct H d : ℝ) *
          (B * (1 + Real.log R) ^ (2 * Fintype.card H)) := by
      exact mul_le_mul houter hinner (abs_nonneg _) (by positivity)
    _ ≤ (R : ℝ) * B * (1 + Real.log R) ^ (2 * Fintype.card H) := by
      calc
        (divisorTupleProduct H d : ℝ) *
            (B * (1 + Real.log R) ^ (2 * Fintype.card H)) ≤
            (R : ℝ) * (B * (1 + Real.log R) ^ (2 * Fintype.card H)) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hprod_lt.le
          · exact mul_nonneg hB (by positivity)
        _ = (R : ℝ) * B * (1 + Real.log R) ^ (2 * Fintype.card H) := by ring

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/ImprovedGPY/S2TauMean.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A finite squarefree tau mean bound for S2

Maynard2013v3, in the Cauchy--Schwarz estimate for the error in
`lmm:S2Expression1` (source lines 365--369), uses a fixed logarithmic-power
bound for `sum mu(r)^2 tau_d(r)^2 / phi(r)`.  This file proves an explicit
finite harmonic-power bound by reindexing ordered multiplicative
antidiagonals into a positive tuple box.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLambdaMajorant.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A fixed-logarithmic-power lambda majorant

Maynard2013v3, equation `eq:LambdaSize` (source lines 304--316), reduces the
coefficient bound to a squarefree `tau_k(u) / phi(u)` sum. This file proves a
coarse but sufficient fixed logarithmic-power estimate for that scalar sum.
The divisor/quotient reindex from the concrete coefficient remains separate.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLambdaQuotients.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Quotient tuples in the Maynard lambda bound

Maynard2013v3, equation `eq:LambdaSize` (source lines 304--316), replaces an
auxiliary tuple `r` divisible by a fixed divisor tuple `d` with the coordinate
quotient tuple. This file records the exact natural-number product and
squarefree consequences of that change of variables.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLambdaQuotientFibers.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Quotient-product fibers in the Maynard lambda bound

Maynard2013v3, equation `eq:LambdaSize` (source lines 304--316), counts the
quotient tuples of fixed product by `tau_k`. This file defines the exact finite
quotient support and embeds each product fiber into Mathlib's multiplicative
antidiagonal.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLambdaTotientRegrouping.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Totient factorization and quotient-product regrouping for lambda

Maynard2013v3, equation `eq:LambdaSize` (source lines 304--316), replaces the
tuple denominator by the totient of the total squarefree product and groups
quotient tuples by that product. This file proves those exact finite steps.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLambdaCoefficientMajorant.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The concrete Maynard coefficient and its quotient majorant

Maynard2013v3, equation `eq:LambdaSize` (source lines 304--316), bounds the
finite coefficient by first restricting its auxiliary tuple to squarefree
total product, then writing that tuple as the fixed divisor tuple times a
quotient tuple. This file proves that exact comparison.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLambdaDivisorIdentity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A coprime reciprocal-totient divisor expansion

The shared arithmetic layer proves the squarefree identity used in
Maynard2013v3, equation `eq:LambdaSize` (source lines 304--316). This file
derives its coprime two-variable specialization.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardReciprocalSquareTail.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Finite reciprocal-square tails

An elementary telescoping estimate supplies the prime reciprocal-totient tail
used in the S1 cross-correction bound.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardPreSievedTotientMean.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A pre-sieved squarefree reciprocal-totient mean

Squarefree divisor convolution separates the mean into a uniformly bounded
reciprocal-square divisor factor and a coprime harmonic factor.
-/

namespace BoundedGaps.Maynard

def squarefreeCoprimeInvTotientMean (W Q : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Icc 1 Q,
    if Squarefree n ∧ Nat.Coprime n W then
      (1 : ℝ) / Nat.totient n
    else 0

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/CoprimeHarmonicExpansion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Quantitative and coprime harmonic expansions

The Euler-Mascheroni remainder is made quantitative, and Möbius
inclusion-exclusion rewrites the coprime harmonic sum as a finite divisor sum.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/PrimorialMobiusMoments.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
end

/-! ### Upstream module `BoundedGaps/Maynard/PrimePredecessorMertens.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-! A bounded-error Mertens estimate with the Euler factor denominator `p - 1`. -/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/PrimorialCoprimeHarmonic.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-! The scalar coprime harmonic main term for a primorial pre-sieve. -/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ReciprocalTotientCorrection.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-! Exact Dirichlet-convolution correction for the squarefree reciprocal-totient mean. -/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ReciprocalTotientPrimeSquare.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! The remaining local correction coefficient at a prime square. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardSquarefreeRoughTail.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A squarefree rough reciprocal-totient-square tail

Squarefree integers are encoded by subsets of a finite prime interval.  The
resulting Euler product upgrades the prime tail to the composite tail needed
for Maynard's cross variables.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ReciprocalTotientCorrectionSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-! Uniform absolute summability of the reciprocal-totient correction. -/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ReciprocalTotientCorrectionLogMoment.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-! A uniform logarithmic first moment for the reciprocal-totient correction. -/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ReciprocalTotientCorrectionEndpoint.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! Uniform comparison of the corrected mean with its coprime harmonic endpoint. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLambdaDivisorEncoding.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Encoding divisor and quotient products in the lambda bound

Maynard2013v3, equation `eq:LambdaSize` (source lines 304--316), replaces a
divisor `a` of the fixed tuple product and a coprime quotient product `t` by
the single squarefree natural `a*t`. This file proves that the replacement is
injective on the exact finite support and preserves the required cutoff.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLambdaSharpBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The sharp logarithmic Maynard coefficient bound

Maynard2013v3, equation `eq:LambdaSize` (source lines 304--316), absorbs the
fixed divisor product into one squarefree `tau_k(u) / phi(u)` sum. This file
completes that reindex and combines it with the logarithmic scalar majorant.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardYTransform.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Maynard's finite Y-to-lambda transform

The concrete coefficient was introduced directly in the inverse-transform
form used in Maynard2013v3, equations `eq:YLambdaDef` and `eq:LambdaYDef`
(source lines 299--308). This file makes its supported `y` value explicit.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardYMobiusInterval.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Möbius cancellation on upper divisor intervals

The finite forward `lambda -> y` inversion uses Möbius cancellation over the
divisors lying between two squarefree naturals. This file proves the scalar
identity and its coordinatewise tuple lift.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardYForwardTransform.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Maynard's finite lambda-to-Y transform

This file defines the forward transform complementary to
`maynardCoefficientFromY` and proves the finite normalization needed before
Möbius cancellation.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1UnrestrictedReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Unrestricted S1 common-divisor reindexing

This file isolates the exact diagonal core of the S1 main term. The
cross-coordinate compatibility correction remains separate.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1YDiagonal.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The exact unrestricted S1 Y-diagonal

The quadratic divisor transform is evaluated on coefficients arising from a
supported Maynard `y`. This is the diagonal core only; cross-coordinate
compatibility is not discarded here.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/Parameters.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The natural triple-log pre-sieving cutoff

Maynard2013v3, Section 5 outline (source lines 193--196), chooses
`D₀ = log log log N` and `W` as the product of primes up to `D₀`.  This file
records the natural floor convention and its eventual finite consequences.
-/

namespace BoundedGaps.Maynard

def tripleLogCutoff (N : ℕ) : ℕ :=
  ⌊Real.log (Real.log (Real.log (N : ℝ)))⌋₊

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKCertificate.lean` -/

section
set_option maxRecDepth 100000
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan

noncomputable section

/-!
# Exact small-k certificate for Maynard's `M_105 > 4`

Maynard2013v3, source lines 665--790, reduces the `k = 105` choice to two
rational quadratic forms in the 42 monomials `(1-P₁)^b P₂^c` with
`b + 2c ≤ 11`. The archived ancillary notebook is
`references/primary/arXiv-1311.4600v3-source/anc/Computations.nb`.

This file records the exact formula data and a reduced rational candidate. The
notebook's decimal eigenvalue is provenance, not a proof input. The formula-
to-candidate bridge remains a separate proof obligation.
-/

namespace BoundedGaps.Maynard

def smallKExponentB : Fin 42 → ℕ := fun i => match i.1 with
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 0
  | 7 => 2 | 8 => 4 | 9 => 1 | 10 => 3 | 11 => 5 | 12 => 0 | 13 => 2
  | 14 => 4 | 15 => 6 | 16 => 1 | 17 => 3 | 18 => 5 | 19 => 7 | 20 => 0
  | 21 => 2 | 22 => 4 | 23 => 6 | 24 => 8 | 25 => 1 | 26 => 3 | 27 => 5
  | 28 => 7 | 29 => 9 | 30 => 0 | 31 => 2 | 32 => 4 | 33 => 6 | 34 => 8
  | 35 => 10 | 36 => 1 | 37 => 3 | 38 => 5 | 39 => 7 | 40 => 9 | 41 => 11
  | _ => 0

def smallKExponentC : Fin 42 → ℕ := fun i => match i.1 with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 2
  | 7 => 1 | 8 => 0 | 9 => 2 | 10 => 1 | 11 => 0 | 12 => 3 | 13 => 2
  | 14 => 1 | 15 => 0 | 16 => 3 | 17 => 2 | 18 => 1 | 19 => 0 | 20 => 4
  | 21 => 3 | 22 => 2 | 23 => 1 | 24 => 0 | 25 => 4 | 26 => 3 | 27 => 2
  | 28 => 1 | 29 => 0 | 30 => 5 | 31 => 4 | 32 => 3 | 33 => 2 | 34 => 1
  | 35 => 0 | 36 => 5 | 37 => 4 | 38 => 3 | 39 => 2 | 40 => 1 | 41 => 0
  | _ => 0

def smallKCoefficient : Fin 42 → ℚ := fun i => match i.1 with
  | 0 => -149 | 1 => -78365 | 2 => 35758 | 3 => -831891
  | 4 => 18186528 | 5 => -5576809 | 6 => -3506164 | 7 => 253091917
  | 8 => 2476996720 | 9 => -1697864367 | 10 => -3262477720
  | 11 => -6562118242 | 12 => 177457913 | 13 => -26629971689
  | 14 => -468868448020 | 15 => -325069016539 | 16 => 80537615942
  | 17 => 690191211846 | 18 => 2221700399033 | 19 => 870938285189
  | 20 => -4687324321 | 21 => 1194767370240 | 22 => 30262960788018
  | 23 => 44860090002074 | 24 => 6699008013029 | 25 => -1967874113811
  | 26 => -43513693791234 | 27 => -209219127709955
  | 28 => -110727707057853 | 29 => 29792838249425 | 30 => 51991283212
  | 31 => -19832587096191 | 32 => -687944325912208
  | 33 => -1947235482160893 | 34 => -1432457536147492
  | 35 => -371139909644199 | 36 => 20143295340893 | 37 => 923345761873697
  | 38 => 7007345831825894 | 39 => 10000000000000000
  | 40 => 4377898334267940 | 41 => 683828398233656 | _ => 0

theorem smallK_exponent_bound (i : Fin 42) :
    smallKExponentB i + 2 * smallKExponentC i ≤ 11 := by
  fin_cases i <;> decide

def smallKG104 (c : ℕ) : ℚ :=
  if h : c < 11 then
    (![1, 208, 45344, 10358400, 2479436544, 621913344000,
      163502746767360, 45074911052021760, 13040192296300216320,
      3963497946537236889600, 1267924969103825829888000] : Fin 11 → ℚ)
      ⟨c, h⟩
  else 0

def smallKNumerator : ℚ :=
  105 * ∑ i : Fin 42, ∑ j : Fin 42,
    smallKCoefficient i * smallKCoefficient j *
      (∑ cp ∈ Finset.range (smallKExponentC i + 1),
        ∑ dp ∈ Finset.range (smallKExponentC j + 1),
          ((Nat.choose (smallKExponentC i) cp : ℚ) *
              Nat.factorial (smallKExponentB i) *
              Nat.factorial (2 * smallKExponentC i - 2 * cp) /
            Nat.factorial (smallKExponentB i + 2 * smallKExponentC i -
              2 * cp + 1)) *
          ((Nat.choose (smallKExponentC j) dp : ℚ) *
              Nat.factorial (smallKExponentB j) *
              Nat.factorial (2 * smallKExponentC j - 2 * dp) /
            Nat.factorial (smallKExponentB j + 2 * smallKExponentC j -
              2 * dp + 1)) *
          ((Nat.factorial (smallKExponentB i + 2 * smallKExponentC i -
                2 * cp + 1 + smallKExponentB j +
                2 * smallKExponentC j - 2 * dp + 1) : ℚ) /
            Nat.factorial (104 + smallKExponentB i +
              2 * smallKExponentC i - 2 * cp + 1 +
              smallKExponentB j + 2 * smallKExponentC j - 2 * dp + 1 +
              2 * (cp + dp))) *
          smallKG104 (cp + dp))

/-!
The following rationals are obtained by exact external evaluation of the two
finite forms for the displayed vector. The generated denominator and numerator
certificate modules later identify them with the source definitions.
-/
end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKNumeratorGeneratedData.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
-- This file is generated by scripts/recompute_m105_candidate.py.
-- Source: `Maynard2013v3`, Section 8, source lines 716--751, and ancillary
-- `Computations.nb`, lines 468--667 and 669--906. Semantic review: `SEM-083`.

end

/-! ### Upstream module `BoundedGaps/Maynard/BalancedEncoding.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Balanced integer encodings

This module gives a kernel-checked uniqueness criterion for finite signed
base expansions. It supports the exact small-k grouped-coefficient
certificate without using a native evaluator.

Project-derived infrastructure for `Maynard2013v3`, Section 8, source lines
778--783. Semantic review: `SEM-077`.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKGrouping.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Grouped exact small-k denominator

Maynard2013v3, source lines 716--733, gives the simplex integral as a
42-by-42 rational quadratic form. This module groups its ordered terms by the
sum of their two exponent pairs, without evaluating the grouped coefficients.
-/

namespace BoundedGaps.Maynard

def smallKPairExponentSum (ij : Fin 42 × Fin 42) : ℕ × ℕ :=
  (smallKExponentB ij.1 + smallKExponentB ij.2,
    smallKExponentC ij.1 + smallKExponentC ij.2)

def smallKPairExponentSums : Finset (ℕ × ℕ) :=
  Finset.univ.image smallKPairExponentSum

def smallKIntegerCoefficient (i : Fin 42) : ℤ :=
  (smallKCoefficient i).num

theorem smallK_integerCoefficient_cast (i : Fin 42) :
    (smallKIntegerCoefficient i : ℚ) = smallKCoefficient i := by
  fin_cases i <;> norm_num [smallKIntegerCoefficient, smallKCoefficient]

set_option maxHeartbeats 2000000 in
theorem smallK_integerCoefficient_sum :
    (∑ i : Fin 42, smallKIntegerCoefficient i) = 18304414539680812 := by
  norm_num [smallKIntegerCoefficient, smallKCoefficient, Fin.sum_univ_succ]

def smallKRectanglePairs : Finset (ℕ × ℕ) :=
  (Finset.range 23).biUnion fun b =>
    (Finset.range 11).image fun c => (b, c)

/-! Every grouped exponent sum fits in the 23-by-11 rectangle. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem smallK_pairExponentSums_subset_rectangle :
    smallKPairExponentSums ⊆ smallKRectanglePairs := by
  decide

/-! The 253 rectangle slots are exactly reindexed by `Fin 253`. -/
/-!
The true 253 signed digits encode the square of the original 42-term
coefficient polynomial at the fixed balanced base.
-/
end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKNumeratorGrouping.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Scaled face grouping for the small-k numerator

The face-integrated coefficients in `Maynard2013v3`, printed Section 8,
Lemma `lmm:QuadraticForms` (source lines 716--751), have factorial
denominators bounded by `12!`. This module clears those denominators before
grouping the ordered face pairs.
-/

namespace BoundedGaps.Maynard

def smallKFaceScale : ℤ := 479001600

def smallKIntegratedRationalCoefficient (i : Fin 42) (cp : Fin 6) : ℚ :=
  if _h : cp.1 ≤ smallKExponentC i then
    ((Nat.choose (smallKExponentC i) cp.1 : ℚ) *
        Nat.factorial (smallKExponentB i) *
        Nat.factorial (2 * smallKExponentC i - 2 * cp.1)) /
      Nat.factorial (smallKExponentB i + 2 * smallKExponentC i -
        2 * cp.1 + 1)
  else 0

def smallKIntegratedIntegerCoefficient (i : Fin 42) (cp : Fin 6) : ℤ :=
  if _h : cp.1 ≤ smallKExponentC i then
    smallKIntegerCoefficient i *
      (Nat.choose (smallKExponentC i) cp.1 *
        Nat.factorial (smallKExponentB i) *
        Nat.factorial (2 * smallKExponentC i - 2 * cp.1) *
        (Nat.factorial 12 /
          Nat.factorial (smallKExponentB i + 2 * smallKExponentC i -
            2 * cp.1 + 1)) : ℕ)
  else 0

/-! Scaling by `12!` gives the exact rational face coefficient. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem smallK_integratedIntegerCoefficient_cast (i : Fin 42) (cp : Fin 6) :
    (smallKIntegratedIntegerCoefficient i cp : ℚ) =
      smallKFaceScale * (smallKIntegerCoefficient i : ℚ) *
        smallKIntegratedRationalCoefficient i cp := by
  fin_cases i <;> fin_cases cp <;>
    norm_num [smallKIntegratedIntegerCoefficient,
      smallKIntegratedRationalCoefficient, smallKFaceScale,
      smallKIntegerCoefficient, smallKCoefficient, smallKExponentB,
      smallKExponentC, Nat.choose]

def smallKIntegratedExponentPair (t : Fin 42 × Fin 6) : ℕ × ℕ :=
  (smallKExponentB t.1 + 2 * smallKExponentC t.1 - 2 * t.2.1 + 1,
    t.2.1)

def smallKIntegratedPairExponentSum
    (tu : (Fin 42 × Fin 6) × (Fin 42 × Fin 6)) : ℕ × ℕ :=
  ((smallKIntegratedExponentPair tu.1).1 +
      (smallKIntegratedExponentPair tu.2).1,
    (smallKIntegratedExponentPair tu.1).2 +
      (smallKIntegratedExponentPair tu.2).2)

def smallKGroupedIntegratedIntegerCoefficient (p : ℕ × ℕ) : ℤ :=
  ∑ tu ∈ Finset.univ.filter
      (fun tu : (Fin 42 × Fin 6) × (Fin 42 × Fin 6) =>
        smallKIntegratedPairExponentSum tu = p),
    smallKIntegratedIntegerCoefficient tu.1.1 tu.1.2 *
      smallKIntegratedIntegerCoefficient tu.2.1 tu.2.2

/-!
The grouped scaled face coefficients form the square of the transformed
single-polynomial encoding.
-/
end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKNumeratorBridge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Rational bridge for the small-k numerator

This module converts the source's dependent face ranges to the fixed `Fin 6`
index used by the scaled integer grouping certificate.

Source: `Maynard2013v3`, printed Section 8, Lemma
`lmm:QuadraticForms`, source lines 716--751. Semantic reviews: `SEM-082` and
`SEM-083`.
-/

namespace BoundedGaps.Maynard

def smallKSimplexMoment104 (b c : ℕ) : ℚ :=
  (Nat.factorial b : ℚ) / Nat.factorial (104 + b + 2 * c) * smallKG104 c

def smallKFacePairTerm (i j : Fin 42) (cp dp : ℕ) : ℚ :=
  ((Nat.choose (smallKExponentC i) cp : ℚ) *
      Nat.factorial (smallKExponentB i) *
      Nat.factorial (2 * smallKExponentC i - 2 * cp) /
    Nat.factorial (smallKExponentB i + 2 * smallKExponentC i -
      2 * cp + 1)) *
    ((Nat.choose (smallKExponentC j) dp : ℚ) *
      Nat.factorial (smallKExponentB j) *
      Nat.factorial (2 * smallKExponentC j - 2 * dp) /
    Nat.factorial (smallKExponentB j + 2 * smallKExponentC j -
      2 * dp + 1)) *
    ((Nat.factorial (smallKExponentB i + 2 * smallKExponentC i -
          2 * cp + 1 + smallKExponentB j +
          2 * smallKExponentC j - 2 * dp + 1) : ℚ) /
      Nat.factorial (104 + smallKExponentB i +
        2 * smallKExponentC i - 2 * cp + 1 +
        smallKExponentB j + 2 * smallKExponentC j - 2 * dp + 1 +
        2 * (cp + dp))) *
    smallKG104 (cp + dp)

theorem smallK_sum_range_succ_eq_fin6 {n : ℕ} (hn : n ≤ 5)
    (f : ℕ → ℚ) :
    (∑ cp ∈ Finset.range (n + 1), f cp) =
      ∑ cp : Fin 6, if cp.1 ≤ n then f cp.1 else 0 := by
  interval_cases n <;>
    norm_num [Fin.sum_univ_succ, Finset.sum_range_succ] <;>
    ring

/-! The source's dependent face ranges are exactly the bounded `Fin 6` sums. -/
theorem smallK_face_pair_sum_eq_fin6 (i j : Fin 42) :
    (∑ cp ∈ Finset.range (smallKExponentC i + 1),
      ∑ dp ∈ Finset.range (smallKExponentC j + 1),
        smallKFacePairTerm i j cp dp) =
      ∑ cp : Fin 6, ∑ dp : Fin 6,
        smallKIntegratedRationalCoefficient i cp *
          smallKIntegratedRationalCoefficient j dp *
            smallKSimplexMoment104
              (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)
              (cp.1 + dp.1) := by
  have hi : smallKExponentC i ≤ 5 := by
    have h := smallK_exponent_bound i
    omega
  have hj : smallKExponentC j ≤ 5 := by
    have h := smallK_exponent_bound j
    omega
  rw [smallK_sum_range_succ_eq_fin6 hi]
  apply Finset.sum_congr rfl
  intro cp hcp
  by_cases hcpC : cp.1 ≤ smallKExponentC i
  · simp only [if_pos hcpC]
    rw [smallK_sum_range_succ_eq_fin6 hj]
    apply Finset.sum_congr rfl
    intro dp hdp
    by_cases hdpC : dp.1 ≤ smallKExponentC j
    · simp only [if_pos hdpC]
      simp only [smallKIntegratedRationalCoefficient, dif_pos hcpC,
        dif_pos hdpC, smallKFacePairTerm, smallKSimplexMoment104]
      have hsum :
          smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
              smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1 =
            (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1) +
              (smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1) := by
        omega
      have hden :
          104 + smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
              smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1 +
              2 * (cp.1 + dp.1) =
            104 + ((smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1) +
              (smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)) +
            2 * (cp.1 + dp.1) := by
        omega
      rw [hsum, hden]
      ring
    · simp only [if_neg hdpC]
      simp [smallKIntegratedRationalCoefficient, hdpC]
  · simp only [if_neg hcpC]
    simp [smallKIntegratedRationalCoefficient, hcpC]

theorem smallK_scaled_face_pair_term (i j : Fin 42) (cp dp : Fin 6) :
    105 * smallKCoefficient i * smallKCoefficient j *
        (smallKIntegratedRationalCoefficient i cp *
          smallKIntegratedRationalCoefficient j dp *
            smallKSimplexMoment104
              ((smallKIntegratedExponentPair (i, cp)).1 +
                (smallKIntegratedExponentPair (j, dp)).1)
              (cp.1 + dp.1)) =
      (105 : ℚ) / (smallKFaceScale : ℚ) ^ 2 *
        (smallKIntegratedIntegerCoefficient i cp : ℚ) *
        (smallKIntegratedIntegerCoefficient j dp : ℚ) *
          smallKSimplexMoment104
            ((smallKIntegratedExponentPair (i, cp)).1 +
              (smallKIntegratedExponentPair (j, dp)).1)
            (cp.1 + dp.1) := by
  have hscale : (smallKFaceScale : ℚ) ≠ 0 := by
    norm_num [smallKFaceScale]
  rw [smallK_integratedIntegerCoefficient_cast,
    smallK_integratedIntegerCoefficient_cast,
    smallK_integerCoefficient_cast, smallK_integerCoefficient_cast]
  field_simp [hscale]

set_option maxHeartbeats 2000000 in
theorem smallK_numerator_eq_scaled_pair_sum :
    smallKNumerator =
      ∑ tu : (Fin 42 × Fin 6) × (Fin 42 × Fin 6),
        (105 : ℚ) / (smallKFaceScale : ℚ) ^ 2 *
          (smallKIntegratedIntegerCoefficient tu.1.1 tu.1.2 : ℚ) *
          (smallKIntegratedIntegerCoefficient tu.2.1 tu.2.2 : ℚ) *
            smallKSimplexMoment104
              (smallKIntegratedPairExponentSum tu).1
              (smallKIntegratedPairExponentSum tu).2 := by
  classical
  rw [show smallKNumerator =
      105 * ∑ i : Fin 42, ∑ j : Fin 42,
        smallKCoefficient i * smallKCoefficient j *
          (∑ cp ∈ Finset.range (smallKExponentC i + 1),
            ∑ dp ∈ Finset.range (smallKExponentC j + 1),
              smallKFacePairTerm i j cp dp) by
    simp [smallKNumerator, smallKFacePairTerm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]]
  calc
    105 * ∑ i : Fin 42, ∑ j : Fin 42,
        smallKCoefficient i * smallKCoefficient j *
          (∑ cp ∈ Finset.range (smallKExponentC i + 1),
            ∑ dp ∈ Finset.range (smallKExponentC j + 1),
              smallKFacePairTerm i j cp dp) =
        ∑ i : Fin 42, ∑ j : Fin 42, ∑ cp : Fin 6, ∑ dp : Fin 6,
          105 * smallKCoefficient i * smallKCoefficient j *
            (smallKIntegratedRationalCoefficient i cp *
                smallKIntegratedRationalCoefficient j dp *
                  smallKSimplexMoment104
                  (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                    smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)
                  (cp.1 + dp.1)) := by
      simp_rw [show (105 : ℚ) * ∑ i : Fin 42, _ =
          ∑ i : Fin 42, 105 * _ by rw [Finset.mul_sum]]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [smallK_face_pair_sum_eq_fin6]
      calc
        105 * (smallKCoefficient i * smallKCoefficient j *
            (∑ cp : Fin 6, ∑ dp : Fin 6,
              smallKIntegratedRationalCoefficient i cp *
                smallKIntegratedRationalCoefficient j dp *
                  smallKSimplexMoment104
                    (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                      smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)
                    (cp.1 + dp.1))) =
            (105 * smallKCoefficient i * smallKCoefficient j) *
              (∑ cp : Fin 6, ∑ dp : Fin 6,
                smallKIntegratedRationalCoefficient i cp *
                  smallKIntegratedRationalCoefficient j dp *
                    smallKSimplexMoment104
                      (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                        smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)
                      (cp.1 + dp.1)) := by ring
        _ = ∑ cp : Fin 6, (105 * smallKCoefficient i * smallKCoefficient j) *
              (∑ dp : Fin 6,
                smallKIntegratedRationalCoefficient i cp *
                  smallKIntegratedRationalCoefficient j dp *
                    smallKSimplexMoment104
                      (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                        smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)
                      (cp.1 + dp.1)) := by
              rw [Finset.mul_sum]
        _ = ∑ cp : Fin 6, ∑ dp : Fin 6,
              105 * smallKCoefficient i * smallKCoefficient j *
                (smallKIntegratedRationalCoefficient i cp *
                  smallKIntegratedRationalCoefficient j dp *
                    smallKSimplexMoment104
                      (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                        smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)
                      (cp.1 + dp.1)) := by
              apply Finset.sum_congr rfl
              intro cp hcp
              rw [Finset.mul_sum]
    _ = ∑ i : Fin 42, ∑ j : Fin 42, ∑ cp : Fin 6, ∑ dp : Fin 6,
        (105 : ℚ) / (smallKFaceScale : ℚ) ^ 2 *
          (smallKIntegratedIntegerCoefficient i cp : ℚ) *
          (smallKIntegratedIntegerCoefficient j dp : ℚ) *
            smallKSimplexMoment104
              (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)
              (cp.1 + dp.1) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro cp hcp
      apply Finset.sum_congr rfl
      intro dp hdp
      by_cases hcpC : cp.1 ≤ smallKExponentC i
      · by_cases hdpC : dp.1 ≤ smallKExponentC j
        · have hci : 2 * cp.1 ≤ smallKExponentB i + 2 * smallKExponentC i := by
            omega
          have hcj : 2 * dp.1 ≤ smallKExponentB j + 2 * smallKExponentC j := by
            omega
          have hpair :
              (smallKIntegratedExponentPair (i, cp)).1 +
                  (smallKIntegratedExponentPair (j, dp)).1 =
                smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                  smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1 := by
            simp [smallKIntegratedExponentPair]
            omega
          rw [← hpair]
          exact smallK_scaled_face_pair_term i j cp dp
        · simp [smallKIntegratedIntegerCoefficient,
            smallKIntegratedRationalCoefficient, hdpC]
      · simp [smallKIntegratedIntegerCoefficient,
          smallKIntegratedRationalCoefficient, hcpC]
    _ = ∑ i : Fin 42, ∑ cp : Fin 6, ∑ j : Fin 42, ∑ dp : Fin 6,
        (105 : ℚ) / (smallKFaceScale : ℚ) ^ 2 *
          (smallKIntegratedIntegerCoefficient i cp : ℚ) *
          (smallKIntegratedIntegerCoefficient j dp : ℚ) *
            smallKSimplexMoment104
              (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1)
              (cp.1 + dp.1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ tu : (Fin 42 × Fin 6) × (Fin 42 × Fin 6),
        (105 : ℚ) / (smallKFaceScale : ℚ) ^ 2 *
          (smallKIntegratedIntegerCoefficient tu.1.1 tu.1.2 : ℚ) *
          (smallKIntegratedIntegerCoefficient tu.2.1 tu.2.2 : ℚ) *
            smallKSimplexMoment104
              (smallKIntegratedPairExponentSum tu).1
              (smallKIntegratedPairExponentSum tu).2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro cp hcp
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro dp hdp
      by_cases hcpC : cp.1 ≤ smallKExponentC i
      · by_cases hdpC : dp.1 ≤ smallKExponentC j
        · simp only [smallKIntegratedPairExponentSum, smallKIntegratedExponentPair]
          have hci : 2 * cp.1 ≤ smallKExponentB i + 2 * smallKExponentC i := by
            omega
          have hcj : 2 * dp.1 ≤ smallKExponentB j + 2 * smallKExponentC j := by
            omega
          have hpair :
              smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1 +
                  smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1 =
                (smallKExponentB i + 2 * smallKExponentC i - 2 * cp.1 + 1) +
                  (smallKExponentB j + 2 * smallKExponentC j - 2 * dp.1 + 1) := by
            omega
          rw [hpair]
        · simp [smallKIntegratedIntegerCoefficient, hdpC]
      · simp [smallKIntegratedIntegerCoefficient, hcpC]

set_option maxRecDepth 100000 in
theorem smallK_groupedIntegratedIntegerCoefficient_cast (p : ℕ × ℕ) :
    (smallKGroupedIntegratedIntegerCoefficient p : ℚ) =
      ∑ tu ∈ Finset.univ.filter
        (fun tu : (Fin 42 × Fin 6) × (Fin 42 × Fin 6) =>
          smallKIntegratedPairExponentSum tu = p),
        (smallKIntegratedIntegerCoefficient tu.1.1 tu.1.2 : ℚ) *
          (smallKIntegratedIntegerCoefficient tu.2.1 tu.2.2 : ℚ) := by
  classical
  unfold smallKGroupedIntegratedIntegerCoefficient
  push_cast
  apply Finset.sum_congr rfl
  intro tu htu
  norm_num

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKNumeratorSourceRows.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Chunked source encoding for the scaled small-k numerator

The 42 source rows are checked in six seven-row chunks so the kernel never
retains the complete expanded arithmetic certificate at once.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKNumeratorGeneratedCertificate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Kernel certificate for the scaled numerator coefficient table
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKNumeratorGeneratedRows.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-! # Chunked exact row evaluation for the scaled numerator table -/

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKGeneratedData.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
-- This file is generated by scripts/recompute_m105_candidate.py.
-- Source: `Maynard2013v3`, Section 8, source lines 716--733, and ancillary
-- `Computations.nb`, lines 323--466 and 669--906. Reviews: `SEM-073`, `SEM-081`.

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKGeneratedCertificate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Kernel check for the generated small-k coefficient digits

The data module is untrusted generated input. The declarations below check its
shape, balanced bound, and exact Horner encoding before it can be related to
the true grouped coefficients.
-/

namespace BoundedGaps.Maynard

/-! The emitted coefficient list has the required fixed length. -/
/-! Every emitted signed digit satisfies the proved balanced bound. -/
/-! The emitted digits evaluate to the separately emitted exact encoding. -/
/-! The emitted encoding agrees with the exact 42-term source polynomial. -/
/-! Balanced injectivity identifies the true list with the emitted list. -/
/-! Each rectangle coefficient is the corresponding emitted digit. -/
/-! Bounded rectangle coordinates select the matching emitted list index. -/
/-! The explicit rectangle sum is the nested 23-by-11 row sum. -/
/-! Each generated row has its separately emitted exact rational value. -/
/-! The generated coefficient encoding evaluates the grouped denominator. -/
end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKNumeratorGeneratedEvaluation.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-! # Exact evaluation of the generated scaled numerator -/

end

/-! ### Upstream module `BoundedGaps/Maynard/Variational.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Maynard's variational functionals

This module fixes the measure-theoretic presentation of the functionals in
Maynard2013v3, Proposition `MainProp`.  The source uses Riemann-integrable
functions on the unit cube supported on the simplex.  We use Bochner set
integrals, with the integrability requirements kept explicit in
`MaynardAdmissible`; no analytic integral identity is hidden in a definition.
-/

namespace BoundedGaps.Maynard

open _root_.MeasureTheory _root_.Set
noncomputable section

variable {k : ℕ}

/-- The product unit cube for an arbitrary finite coordinate type. -/
def maynardCubeOf (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1)

/-- The unit cube indexed by `Fin k`. -/
def maynardCube (k : ℕ) : Set (Fin k → ℝ) := maynardCubeOf (Fin k)

/-- Maynard's simplex inside the unit cube. -/
def maynardSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {t | t ∈ maynardCube k ∧ ∑ i, t i ≤ 1}

/-! The exact polynomial candidate used by the `k = 105` certificate. -/

def smallKRealCoefficient (i : Fin 42) : ℝ := smallKCoefficient i

def smallKRealP1 (t : Fin 105 → ℝ) : ℝ := ∑ i, t i

def smallKRealP2 (t : Fin 105 → ℝ) : ℝ := ∑ i, (t i) ^ 2

def smallKRealPolynomial (t : Fin 105 → ℝ) : ℝ :=
  ∑ i : Fin 42,
    smallKRealCoefficient i *
      (1 - smallKRealP1 t) ^ smallKExponentB i *
      (smallKRealP2 t) ^ smallKExponentC i

/-- The source's zero extension outside the simplex. -/
noncomputable def smallKCandidate (t : Fin 105 → ℝ) : ℝ := by
  classical
  exact if t ∈ maynardSimplex 105 then smallKRealPolynomial t else 0

theorem maynardCubeOf_measure_lt_top (ι : Type*) [Fintype ι] :
    volume (maynardCubeOf ι) < ⊤ := by
  unfold maynardCubeOf
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top (fun i _ => measure_Icc_lt_top)

theorem maynardCube_measure_lt_top (k : ℕ) :
    volume (maynardCube k) < ⊤ := by
  exact maynardCubeOf_measure_lt_top (Fin k)

def smallKCandidateBound : ℝ :=
  ∑ i : Fin 42,
    ‖smallKRealCoefficient i‖ * (106 : ℝ) ^ smallKExponentB i *
      (105 : ℝ) ^ smallKExponentC i

theorem smallKCandidateBound_nonneg : 0 ≤ smallKCandidateBound := by
  unfold smallKCandidateBound
  positivity

theorem maynard_integrableOn_of_measurable_bounded
    {α : Type*} [MeasureSpace α]
    (s : Set α) (hs : MeasurableSet s) (hsfinite : volume s < ⊤)
    (f : α → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ x ∈ s, ‖f x‖ ≤ C) : IntegrableOn f s := by
  refine IntegrableOn.of_bound hsfinite hf.aestronglyMeasurable.restrict C ?_
  exact (ae_restrict_iff' hs).2 (ae_of_all _ (fun x hx => hC x hx))

theorem smallKRealP1_norm_le (t : Fin 105 → ℝ)
    (ht : t ∈ maynardCube 105) : ‖smallKRealP1 t‖ ≤ 105 := by
  unfold smallKRealP1
  calc
    ‖∑ i, t i‖ ≤ ∑ i, ‖t i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 105, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hti : t i ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [maynardCube, maynardCubeOf] using ht i (by simp)
      simpa [Real.norm_eq_abs] using
        (abs_le.2 ⟨by linarith [hti.1], hti.2⟩)
    _ = 105 := by simp

theorem smallKRealP2_nonneg (t : Fin 105 → ℝ) : 0 ≤ smallKRealP2 t := by
  unfold smallKRealP2
  exact Finset.sum_nonneg fun i _ => sq_nonneg (t i)

theorem smallKRealP2_le (t : Fin 105 → ℝ)
    (ht : t ∈ maynardCube 105) : smallKRealP2 t ≤ 105 := by
  unfold smallKRealP2
  calc
    ∑ i, (t i) ^ 2 ≤ ∑ _ : Fin 105, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi : t i ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [maynardCube, maynardCubeOf] using ht i (by simp)
      nlinarith [mul_nonneg hi.1 (sub_nonneg.mpr hi.2)]
    _ = 105 := by simp

theorem smallKRealPolynomial_norm_le (t : Fin 105 → ℝ)
    (ht : t ∈ maynardCube 105) :
    ‖smallKRealPolynomial t‖ ≤ smallKCandidateBound := by
  unfold smallKRealPolynomial smallKCandidateBound
  calc
    ‖∑ i : Fin 42, smallKRealCoefficient i *
        (1 - smallKRealP1 t) ^ smallKExponentB i *
        (smallKRealP2 t) ^ smallKExponentC i‖ ≤
      ∑ i : Fin 42, ‖smallKRealCoefficient i *
        (1 - smallKRealP1 t) ^ smallKExponentB i *
        (smallKRealP2 t) ^ smallKExponentC i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 42,
        ‖smallKRealCoefficient i‖ * (106 : ℝ) ^ smallKExponentB i *
          (105 : ℝ) ^ smallKExponentC i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hsub : ‖1 - smallKRealP1 t‖ ≤ (106 : ℝ) := by
        calc
          ‖1 - smallKRealP1 t‖ ≤ ‖(1 : ℝ)‖ + ‖smallKRealP1 t‖ := norm_sub_le _ _
          _ = 1 + ‖smallKRealP1 t‖ := by norm_num
          _ ≤ 106 := by linarith [smallKRealP1_norm_le t ht]
      have hp2 : ‖smallKRealP2 t‖ ≤ (105 : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (smallKRealP2_nonneg t)]
        exact smallKRealP2_le t ht
      gcongr

theorem smallKCandidate_norm_le (t : Fin 105 → ℝ) :
    ‖smallKCandidate t‖ ≤ smallKCandidateBound := by
  by_cases ht : t ∈ maynardSimplex 105
  · simpa [smallKCandidate, ht] using smallKRealPolynomial_norm_le t ht.1
  · simp [smallKCandidate, ht, smallKCandidateBound_nonneg]

end
end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/SimplexMoments.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Base case for Maynard simplex moments

This file records the checked one-dimensional base case for the simplex
monomial calculation.  The proof uses Mathlib's complex Beta integral, then
transports the `Fin 1` product volume to `ℝ`.  Higher-dimensional moments are
still an explicit analytic obligation; this theorem fixes the normalization
needed by any eventual dimension induction.
-/

namespace BoundedGaps.Maynard

open _root_.MeasureTheory _root_.Set
open scoped BigOperators Pointwise

noncomputable section

private lemma prod_nat_add_one_factorial_mul (a b : ℕ) :
    (Finset.prod (Finset.range (b + 1))
      (fun j => ((a + 1 : ℕ) : ℂ) + (j : ℂ))) *
        (a.factorial : ℂ) = ((a + b + 1).factorial : ℂ) := by
  have hn :
      Finset.prod (Finset.range (b + 1)) (fun j => (a + 1) + j) =
        (a + 1).ascFactorial (b + 1) := by
    exact (Nat.ascFactorial_eq_prod_range (a + 1) (b + 1)).symm
  have hfac : a.factorial * (a + 1).ascFactorial (b + 1) =
      (a + b + 1).factorial := by
    simpa [Nat.add_assoc] using Nat.factorial_mul_ascFactorial a (b + 1)
  have hnat :
      Finset.prod (Finset.range (b + 1)) (fun j => (a + 1) + j) * a.factorial =
        (a + b + 1).factorial := by
    rw [hn, mul_comm]
    exact hfac
  exact_mod_cast hnat

private lemma prod_nat_add_one_factorial (a b : ℕ) :
    Finset.prod (Finset.range (b + 1))
        (fun j => ((a + 1 : ℕ) : ℂ) + (j : ℂ)) =
      ((a + b + 1).factorial : ℂ) / (a.factorial : ℂ) := by
  rw [eq_div_iff]
  · exact prod_nat_add_one_factorial_mul a b
  · exact_mod_cast (Nat.factorial_ne_zero a)

theorem betaNatIntegral (a b : ℕ) :
    (∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1 - x) ^ b) =
      (a.factorial : ℝ) * b.factorial / (a + b + 1).factorial := by
  have hu : 0 < (((a + 1 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast Nat.zero_lt_succ a
  have h := Complex.betaIntegral_eval_nat_add_one_right
    (u := ((a + 1 : ℕ) : ℂ)) hu b
  rw [Complex.betaIntegral] at h
  norm_num [Complex.cpow_natCast] at h
  have hleft :
      (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ a * (1 - (x : ℂ)) ^ b) =
        ∫ x : ℝ in (0 : ℝ)..1,
          ((x ^ a * (1 - x) ^ b : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    norm_cast
  rw [hleft, intervalIntegral.integral_ofReal] at h
  simp_rw [show (a : ℂ) + 1 = ((a + 1 : ℕ) : ℂ) by push_cast; ring] at h
  rw [prod_nat_add_one_factorial] at h
  apply Complex.ofReal_inj.mp
  refine h.trans ?_
  push_cast
  field_simp

/-! The scaled-simplex API used by the higher-dimensional induction step. -/

def maynardSimplexRadius (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ r}

theorem maynardSimplexRadius_measurable (k : ℕ) (r : ℝ) :
    MeasurableSet (maynardSimplexRadius k r) := by
  unfold maynardSimplexRadius
  measurability

theorem maynardSimplex_eq_radius (k : ℕ) :
    maynardSimplex k = maynardSimplexRadius k 1 := by
  ext t
  constructor
  · intro ht
    refine ⟨fun i => (ht.1 i (by simp)).1, ht.2⟩
  · intro ht
    refine ⟨?_, ht.2⟩
    intro i hi
    refine ⟨ht.1 i, ?_⟩
    calc
      t i ≤ ∑ j, t j := Finset.single_le_sum (fun j hj => ht.1 j) (by simp)
      _ ≤ 1 := ht.2

theorem smul_simplexRadius_one (k : ℕ) {r : ℝ} (hr : 0 < r) :
    r • maynardSimplexRadius k 1 = maynardSimplexRadius k r := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => mul_nonneg hr.le (hu.1 i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hu.2 hr.le).trans_eq (mul_one r)
  · intro ht
    refine ⟨r⁻¹ • t, ?_, ?_⟩
    · refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hr.le) (ht.1 i), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      calc
        r⁻¹ * ∑ i, t i ≤ r⁻¹ * r :=
          mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · ext i
      simp [hr.ne']

def maynardSimplexRadiusMonomial (k : ℕ) (r : ℝ) (a : Fin k → ℕ) (b : ℕ)
    (t : Fin k → ℝ) : ℝ :=
  (r - ∑ i, t i) ^ b * ∏ i, (t i) ^ a i

theorem radiusMonomial_measurable (k : ℕ) (r : ℝ) (a : Fin k → ℕ) (b : ℕ) :
    Measurable (maynardSimplexRadiusMonomial k r a b) := by
  unfold maynardSimplexRadiusMonomial
  fun_prop

theorem radiusMonomial_norm_le_one (k : ℕ) (a : Fin k → ℕ) (b : ℕ)
    (t : Fin k → ℝ) (ht : t ∈ maynardSimplexRadius k 1) :
    ‖maynardSimplexRadiusMonomial k 1 a b t‖ ≤ 1 := by
  have hsimplex : t ∈ maynardSimplex k := by
    rw [maynardSimplex_eq_radius]
    exact ht
  have hsum_nonneg : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i hi => ht.1 i
  have hslack : ‖1 - ∑ i, t i‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    linarith
  have hcoord (i : Fin k) : ‖t i‖ ≤ 1 := by
    have hi := hsimplex.1 i (by simp)
    rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
    exact hi.2
  unfold maynardSimplexRadiusMonomial
  rw [norm_mul, norm_pow, norm_prod]
  simp_rw [norm_pow]
  have hpow : ‖1 - ∑ i, t i‖ ^ b ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg _) hslack
  have hprod : ∏ i, ‖t i‖ ^ a i ≤ 1 := by
    calc
      ∏ i, ‖t i‖ ^ a i ≤ ∏ _i : Fin k, (1 : ℝ) := by
        apply Finset.prod_le_prod
        · intro i hi
          positivity
        · intro i hi
          simpa using pow_le_one₀ (norm_nonneg _) (hcoord i)
      _ = 1 := by simp
  calc
    ‖1 - ∑ i, t i‖ ^ b * ∏ i, ‖t i‖ ^ a i ≤ 1 * 1 :=
      mul_le_mul hpow hprod (by positivity) (by positivity)
    _ = 1 := one_mul 1

theorem radiusMonomial_integrableOn_one (k : ℕ) (a : Fin k → ℕ) (b : ℕ) :
    IntegrableOn (maynardSimplexRadiusMonomial k 1 a b)
      (maynardSimplexRadius k 1) := by
  refine maynard_integrableOn_of_measurable_bounded
    (s := maynardSimplexRadius k 1)
    (hs := maynardSimplexRadius_measurable k 1)
    (hsfinite := ?_) (f := maynardSimplexRadiusMonomial k 1 a b)
    (radiusMonomial_measurable k 1 a b) 1 ?_
  · rw [← maynardSimplex_eq_radius]
    exact (measure_mono (show maynardSimplex k ⊆ maynardCube k from
      fun _ ht => ht.1)).trans_lt (maynardCube_measure_lt_top k)
  · intro t ht
    exact radiusMonomial_norm_le_one k a b t ht

theorem radiusMonomial_smul (k : ℕ) (r : ℝ) (a : Fin k → ℕ) (b : ℕ)
    (t : Fin k → ℝ) :
    maynardSimplexRadiusMonomial k r a b (r • t) =
      r ^ (b + ∑ i, a i) * maynardSimplexRadiusMonomial k 1 a b t := by
  unfold maynardSimplexRadiusMonomial
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [show r - r * ∑ i, t i = r * (1 - ∑ i, t i) by ring, mul_pow]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

theorem radiusMonomial_integral_scale (k : ℕ) {r : ℝ} (hr : 0 < r)
    (a : Fin k → ℕ) (b : ℕ) :
    (∫ t in maynardSimplexRadius k r,
      maynardSimplexRadiusMonomial k r a b t) =
      r ^ (k + b + ∑ i, a i) *
        ∫ t in maynardSimplexRadius k 1,
          maynardSimplexRadiusMonomial k 1 a b t := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin k → ℝ))
    (maynardSimplexRadiusMonomial k r a b) (maynardSimplexRadius k 1) hr
  rw [smul_simplexRadius_one k hr, Module.finrank_fin_fun] at h
  simp_rw [radiusMonomial_smul] at h
  rw [MeasureTheory.integral_const_mul] at h
  simp only [smul_eq_mul] at h
  have hsolve :
      (∫ t in maynardSimplexRadius k r,
        maynardSimplexRadiusMonomial k r a b t) =
        r ^ k * (r ^ (b + ∑ i, a i) *
          ∫ t in maynardSimplexRadius k 1,
            maynardSimplexRadiusMonomial k 1 a b t) := by
    field_simp [hr.ne'] at h ⊢
    exact h.symm
  rw [hsolve]
  calc
    r ^ k * (r ^ (b + ∑ i, a i) *
        ∫ t in maynardSimplexRadius k 1,
          maynardSimplexRadiusMonomial k 1 a b t) =
      (r ^ k * r ^ (b + ∑ i, a i)) *
        ∫ t in maynardSimplexRadius k 1,
          maynardSimplexRadiusMonomial k 1 a b t := by ring
    _ = r ^ (k + (b + ∑ i, a i)) *
        ∫ t in maynardSimplexRadius k 1,
          maynardSimplexRadiusMonomial k 1 a b t := by rw [← pow_add]
    _ = r ^ (k + b + ∑ i, a i) *
        ∫ t in maynardSimplexRadius k 1,
          maynardSimplexRadiusMonomial k 1 a b t := by
      congr 2
      omega

theorem simplexRadius_piFinSuccAbove_symm_mem {n : ℕ} (r x : ℝ)
    (t : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (x, t) ∈
        maynardSimplexRadius (n + 1) r ↔
      0 ≤ x ∧ t ∈ maynardSimplexRadius n (r - x) := by
  unfold maynardSimplexRadius
  simp only [Set.mem_setOf_eq]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.forall_fin_succ, Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨hx, ht⟩, hs⟩
    exact ⟨hx, ht, by linarith⟩
  · rintro ⟨hx, ht, hs⟩
    exact ⟨⟨hx, ht⟩, by linarith⟩

theorem radiusMonomial_piFinSuccAbove_symm {n : ℕ} (a : Fin (n + 1) → ℕ)
    (b : ℕ) (x : ℝ) (t : Fin n → ℝ) :
    maynardSimplexRadiusMonomial (n + 1) 1 a b
        ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) => ℝ) 0).symm (x, t)) =
      x ^ a 0 * maynardSimplexRadiusMonomial n (1 - x)
        (fun i => a i.succ) b t := by
  unfold maynardSimplexRadiusMonomial
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem simplexRadius_eq_empty_of_neg (k : ℕ) {r : ℝ} (hr : r < 0) :
    maynardSimplexRadius k r = ∅ := by
  ext t
  simp only [maynardSimplexRadius, Set.mem_setOf_eq, Set.mem_empty_iff_false,
    iff_false]
  intro ht
  have hsum : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i hi => ht.1 i
  linarith [ht.2]

theorem radiusMonomial_integral_succ_fiber {n : ℕ} (a : Fin (n + 1) → ℕ)
    (b : ℕ) :
    (∫ u in maynardSimplexRadius (n + 1) 1,
      maynardSimplexRadiusMonomial (n + 1) 1 a b u) =
      ∫ x in Set.Icc (0 : ℝ) 1,
        x ^ a 0 * (∫ t in maynardSimplexRadius n (1 - x),
          maynardSimplexRadiusMonomial n (1 - x) (fun i => a i.succ) b t) := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he := volume_preserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => ℝ) 0
  let S := maynardSimplexRadius (n + 1) 1
  let f := maynardSimplexRadiusMonomial (n + 1) 1 a b
  have hfint : Integrable (S.indicator f) :=
    (radiusMonomial_integrableOn_one (n + 1) a b).integrable_indicator
      (maynardSimplexRadius_measurable (n + 1) 1)
  have hpairint :
      Integrable (fun z : ℝ × (Fin n → ℝ) => S.indicator f (e.symm z)) := by
    change Integrable ((S.indicator f) ∘ e.symm)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
    exact ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).2 hfint
  have hpoint (x : ℝ) (t : Fin n → ℝ) :
      S.indicator f (e.symm (x, t)) =
        (Set.Ici (0 : ℝ)).indicator (fun x =>
          (maynardSimplexRadius n (1 - x)).indicator (fun t =>
            x ^ a 0 * maynardSimplexRadiusMonomial n (1 - x)
              (fun i => a i.succ) b t) t) x := by
    by_cases hx : 0 ≤ x
    · by_cases ht : t ∈ maynardSimplexRadius n (1 - x)
      · have hs : e.symm (x, t) ∈ S := by
          exact (simplexRadius_piFinSuccAbove_symm_mem 1 x t).2 ⟨hx, ht⟩
        rw [Set.indicator_of_mem hs,
          Set.indicator_of_mem (show x ∈ Set.Ici 0 by exact hx),
          Set.indicator_of_mem ht]
        exact radiusMonomial_piFinSuccAbove_symm a b x t
      · have hs : e.symm (x, t) ∉ S := by
          intro hs
          exact ht ((simplexRadius_piFinSuccAbove_symm_mem 1 x t).1 hs).2
        simp [Set.indicator, hs, hx, ht]
    · have hs : e.symm (x, t) ∉ S := by
        intro hs
        exact hx ((simplexRadius_piFinSuccAbove_symm_mem 1 x t).1 hs).1
      simp [Set.indicator, hs, hx]
  calc
    (∫ u in maynardSimplexRadius (n + 1) 1,
      maynardSimplexRadiusMonomial (n + 1) 1 a b u) =
        ∫ u, S.indicator f u := by
      exact (MeasureTheory.integral_indicator
        (maynardSimplexRadius_measurable (n + 1) 1)).symm
    _ = ∫ z : ℝ × (Fin n → ℝ), S.indicator f (e.symm z) := by
      exact ((he.symm e).integral_comp' (S.indicator f)).symm
    _ = ∫ x : ℝ, ∫ t : Fin n → ℝ, S.indicator f (e.symm (x, t)) := by
      exact integral_prod _ hpairint
    _ = ∫ x : ℝ, (Set.Ici (0 : ℝ)).indicator (fun x =>
          x ^ a 0 * (∫ t in maynardSimplexRadius n (1 - x),
            maynardSimplexRadiusMonomial n (1 - x)
              (fun i => a i.succ) b t)) x := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp_rw [hpoint]
      by_cases hx : x ∈ Set.Ici (0 : ℝ)
      · simp only [Set.indicator_of_mem hx]
        rw [MeasureTheory.integral_indicator
          (maynardSimplexRadius_measurable n (1 - x))]
        rw [MeasureTheory.integral_const_mul]
      · simp [Set.indicator, hx]
    _ = ∫ x in Set.Ici (0 : ℝ),
          x ^ a 0 * (∫ t in maynardSimplexRadius n (1 - x),
            maynardSimplexRadiusMonomial n (1 - x)
              (fun i => a i.succ) b t) := by
      rw [MeasureTheory.integral_indicator measurableSet_Ici]
    _ = ∫ x in Set.Icc (0 : ℝ) 1,
          x ^ a 0 * (∫ t in maynardSimplexRadius n (1 - x),
            maynardSimplexRadiusMonomial n (1 - x)
              (fun i => a i.succ) b t) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
        Set.Icc_subset_Ici_self
      intro x hx
      have hxgt : 1 < x := by
        have hxnot := hx.2
        simp only [Set.mem_Icc, not_and_or, not_le] at hxnot
        rcases hxnot with hneg | hgt
        · exact False.elim ((not_lt_of_ge hx.1) hneg)
        · exact hgt
      rw [simplexRadius_eq_empty_of_neg n (by linarith : 1 - x < 0)]
      simp

theorem radius_zero_dim_monomial_integral (a : Fin 0 → ℕ) (b : ℕ) :
    (∫ t in maynardSimplexRadius 0 1,
      maynardSimplexRadiusMonomial 0 1 a b t) =
      ((∏ i, (a i).factorial : ℕ) : ℝ) * b.factorial /
        (0 + b + ∑ i, a i).factorial := by
  simp [maynardSimplexRadius, maynardSimplexRadiusMonomial]
  have hcube : maynardCubeOf (Fin 0) = Set.univ := by
    ext t
    simp [maynardCubeOf]
  have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [measureReal_def]
    have h : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [← hcube]
      unfold maynardCubeOf
      rw [volume_pi_pi]
      simp
    rw [h]
    simp
  rw [hvol]
  field_simp

theorem radius_monomial_integral_formula (k : ℕ) (a : Fin k → ℕ) (b : ℕ) :
    (∫ t in maynardSimplexRadius k 1,
      maynardSimplexRadiusMonomial k 1 a b t) =
      ((∏ i, (a i).factorial : ℕ) : ℝ) * b.factorial /
        (k + b + ∑ i, a i).factorial := by
  induction k with
  | zero => exact radius_zero_dim_monomial_integral a b
  | succ n ih =>
    rw [radiusMonomial_integral_succ_fiber]
    rw [← setIntegral_congr_set (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))]
    have hpoint : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        x ^ a 0 * (∫ t in maynardSimplexRadius n (1 - x),
          maynardSimplexRadiusMonomial n (1 - x) (fun i => a i.succ) b t) =
        (x ^ a 0 * (1 - x) ^ (n + b + ∑ i : Fin n, a i.succ)) *
          (((∏ i : Fin n, ((a i.succ).factorial) : ℕ) : ℝ) * b.factorial /
            (n + b + ∑ i : Fin n, a i.succ).factorial) := by
      intro x hx
      rw [radiusMonomial_integral_scale n (sub_pos.mpr hx.2)]
      rw [ih (fun i => a i.succ)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpoint]
    rw [MeasureTheory.integral_mul_const]
    rw [setIntegral_congr_set (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))]
    rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [betaNatIntegral]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ]
    field_simp
    push_cast
    ring

theorem maynardSimplex_monomial_integral (k : ℕ) (a : Fin k → ℕ) (b : ℕ) :
    (∫ t in maynardSimplex k,
      (1 - ∑ i, t i) ^ b * ∏ i, (t i) ^ a i) =
      ((∏ i, (a i).factorial : ℕ) : ℝ) * b.factorial /
        (k + b + ∑ i, a i).factorial := by
  rw [maynardSimplex_eq_radius]
  exact radius_monomial_integral_formula k a b

end
end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/SimplexQuadraticMoments.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Quadratic-power simplex moments

The exact monomial Dirichlet formula is lifted to Maynard's
`(Σ t_i^2)^c` integrand.  Mathlib's multinomial `piAntidiag` expansion keeps
the composition sum explicit; identifying that sum with the compact `smallKG`
rows is a separate finite-combinatorial bridge.
-/

namespace BoundedGaps.Maynard

open _root_.MeasureTheory _root_.Set
noncomputable section

def simplexQuadraticIntegrand (k b c : ℕ) (t : Fin k → ℝ) : ℝ :=
  (1 - ∑ i, t i) ^ b * (∑ i, (t i) ^ 2) ^ c

theorem simplexQuadratic_monomial_integrable (k b : ℕ) (q : Fin k → ℕ) :
    IntegrableOn (fun t : Fin k → ℝ =>
      (1 - ∑ i, t i) ^ b * ∏ i, (t i) ^ (2 * q i))
      (maynardSimplex k) := by
  rw [maynardSimplex_eq_radius]
  change IntegrableOn (maynardSimplexRadiusMonomial k 1 (fun i => 2 * q i) b)
    (maynardSimplexRadius k 1)
  exact radiusMonomial_integrableOn_one k (fun i => 2 * q i) b

theorem simplexQuadratic_integrand_expansion (k b c : ℕ) (t : Fin k → ℝ) :
    simplexQuadraticIntegrand k b c t =
      ∑ q ∈ (Finset.univ : Finset (Fin k)).piAntidiag c,
        (Nat.multinomial (Finset.univ : Finset (Fin k)) q : ℝ) *
          ((1 - ∑ i, t i) ^ b * ∏ i, (t i) ^ (2 * q i)) := by
  unfold simplexQuadraticIntegrand
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  simp_rw [pow_mul]
  ring

set_option maxHeartbeats 2000000 in
theorem simplexQuadratic_moment_formula (k b c : ℕ) :
    (∫ t in maynardSimplex k, simplexQuadraticIntegrand k b c t) =
      ∑ q ∈ (Finset.univ : Finset (Fin k)).piAntidiag c,
        (Nat.multinomial (Finset.univ : Finset (Fin k)) q : ℝ) *
          (((∏ i, (2 * q i).factorial : ℕ) : ℝ) * b.factorial /
            (k + b + ∑ i, 2 * q i).factorial) := by
  rw [show (fun t => simplexQuadraticIntegrand k b c t) =
      (fun t => ∑ q ∈ (Finset.univ : Finset (Fin k)).piAntidiag c,
        (Nat.multinomial (Finset.univ : Finset (Fin k)) q : ℝ) *
          ((1 - ∑ i, t i) ^ b * ∏ i, (t i) ^ (2 * q i))) by
    funext t
    exact simplexQuadratic_integrand_expansion k b c t]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [integral_const_mul]
    rw [maynardSimplex_monomial_integral]
  · intro q hq
    exact (simplexQuadratic_monomial_integrable k b q).integrable.const_mul _

end
end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKCompositionTable.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Small-degree composition-weight table

This file kernel-checks the finite composition sums used by the archived
`smallKGFormula` for degrees at most ten.  Isolating the executable list
calculation keeps the later symbolic dimension recurrence compact.
-/

namespace BoundedGaps.Maynard

set_option maxRecDepth 100000

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/SimplexCompositionMoments.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Finite composition regrouping for Maynard moments

The multinomial moment module leaves a composition sum indexed by
`Finset.piAntidiag`.  This file proves its first-coordinate recurrence by an
explicit finite bijection, evaluates the resulting rational dynamic program,
and checks the archived `smallKGFormula` rows for dimensions 105 and 104.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/VariationalBridge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Conditional bridge from simplex pair moments to the small-k denominator

The finite certificate stores the rational monomial moments.  This module
proves the remaining finite algebra and support reduction once the corresponding
simplex pair integrals are supplied.  The pair-moment hypotheses are explicit:
they are the analytic obligations, not project axioms.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/VariationalNumeratorBridge.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Conditional bridge for the small-k numerator

The numerator is reduced to ordered face-pair integrals.  The inner expansion
and the face-pair moment equalities are explicit hypotheses; the finite square
expansion and the sum over the 105 symmetric faces are kernel-checked here.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/FaceDecomposition.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Omitted-coordinate face decomposition

The retained coordinates on a Maynard face are reindexed by `Fin n` through
`Fin.succAbove`. The induced equivalences preserve product Lebesgue volume,
transport the cube and simplex exactly, and reduce every quadratic face moment
in dimension 104 to the checked `smallKG104` simplex moment.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/FaceMonomialMoments.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Inner moments on Maynard faces

The zero-extended quadratic monomial is integrated in the omitted coordinate.
Its support becomes the residual interval, the quadratic power is expanded by
the binomial theorem, and the resulting terms are evaluated by the scaled beta
integral.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKFaceMoments.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Exact small-k face moments

The generic inner face formula is composed with the 42-term certificate. The
support reduction, 104-dimensional moment, and finite ordered pair sum close
the numerator moment hypothesis left by `VariationalNumeratorBridge`.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/VariationalBounds.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Variational norm bounds

This module records the unit-interval Cauchy estimate needed when bounding
Maynard's face functionals by the square integral.  The coordinatewise
measure-preserving face decomposition is a separate node.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/VariationalBoundedness.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Boundedness of Maynard's variational quotient

The coordinate split, Fubini, and the unit-interval `L²` bound show that each
face functional is at most the denominator. Thus the `k = 105` ratio set is
bounded above by 105, supplying the side condition needed by `sSup`.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/SmallKVariationalConclusion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-! # The checked `M_105 > 4` conclusion -/

end

/-! ### Upstream module `BoundedGaps/Maynard/LevelSelection.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Selecting the unconditional distribution level

Source: `Maynard2013v3`, printed Section 4, Propositions 4.2--4.3 and the
proof of Theorem 1.3, source lines 218--243. Semantic review: `SEM-095`.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/SieveScale.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Maynard's real cutoff and main-term scale

The source uses `R = N^(theta/2-delta)` in the asymptotic main terms. This
module records the exact real logarithm identity and positivity of the common
normalization, while leaving natural floor and modulus-cutoff comparisons
explicit elsewhere.
-/

namespace BoundedGaps.Maynard

noncomputable def maynardDivisorCutoff (alpha : ℝ) (N : ℕ) : ℕ :=
  ⌊Real.rpow (N : ℝ) alpha⌋₊

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/PreSieveGrowth.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Subpower growth of the triple-log pre-sieve

Maynard chooses `W` as the primorial at `D₀ = log log log N`. The elementary
primorial bound and logarithmic power absorption show that this `W` is smaller
than every fixed positive power of `N`.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteParameters.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Concrete Maynard parameter families

This module freezes the shifted natural parameter convention used by the
endpoint distribution estimates. It follows Maynard2013v3, Section 4
(source lines 193--216), with `N - 1` used for the cutoff base so both
cumulative endpoints share one supported-modulus bound.
-/

namespace BoundedGaps.Maynard

noncomputable def engelsmaMaynardModulus (N : ℕ) : ℕ :=
  primorial (tripleLogCutoff (N - 1))

noncomputable def engelsmaMaynardRadius (alpha : ℝ) (N : ℕ) : ℕ :=
  maynardDivisorCutoff alpha (N - 1)

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/AsymptoticPositivity.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Normalized sieve asymptotics imply positive excess

The source's Proposition `MainProp` supplies normalized limits for `S₁` and
`S₂`. This module proves the exact order-theoretic composition from those
limits to eventual positivity of the finite sieve excess, while leaving the
analytic asymptotic estimates as explicit hypotheses.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteWeights.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Concrete Maynard weights and the conditional positivity endpoint

This module instantiates the generic normalized-asymptotics bridge with the
finite coefficient and support defined from Maynard2013v3, Proposition
`MainProp` (source lines 202--216). The analytic limits and
Bombieri--Vinogradov input remain explicit hypotheses.
-/

namespace BoundedGaps.Maynard

noncomputable def maynardSupportFamily
    (H : Finset ℕ) (R W : ℕ → ℕ) : ℕ → Finset (H → ℕ) :=
  fun N => maynardDivisorTupleSupport H (R N) (W N)

noncomputable def maynardCoefficientFamily
    (H : Finset ℕ) (R W : ℕ → ℕ) (F : (H → ℝ) → ℝ) :
    ℕ → (H → ℕ) → ℝ :=
  fun N d => maynardCoefficient H (R N) (W N) F d

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/EngelsmaCandidate.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Transporting the variational candidate to the Engelsma tuple

Packet C is indexed by `Fin 105`, while the arithmetic sieve is indexed by the
subtype of the explicit Engelsma finset. This module records the checked finite
equivalence and specializes the conditional normalized-limit bridge to the
Packet C candidate and constants.
-/

namespace BoundedGaps.Maynard

noncomputable def engelsmaIndexEquiv :
    BoundedGaps.engelsmaTuple ≃ Fin 105 :=
  Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_coe] using BoundedGaps.engelsmaTuple_card)

noncomputable def engelsmaSmallKCandidate
    (t : BoundedGaps.engelsmaTuple → ℝ) : ℝ :=
  smallKCandidate (fun i => t (engelsmaIndexEquiv.symm i))

theorem engelsmaSmallKCandidate_norm_le
    (t : BoundedGaps.engelsmaTuple → ℝ) :
    ‖engelsmaSmallKCandidate t‖ ≤ smallKCandidateBound := by
  exact smallKCandidate_norm_le _

theorem engelsmaSmallKCandidate_abs_le
    (t : BoundedGaps.engelsmaTuple → ℝ) :
    |engelsmaSmallKCandidate t| ≤ smallKCandidateBound := by
  simpa only [Real.norm_eq_abs] using engelsmaSmallKCandidate_norm_le t

set_option maxRecDepth 2000 in
theorem abs_engelsmaMaynardCoefficient_le_log_envelope
    {alpha : ℝ} (N : ℕ) {d : BoundedGaps.engelsmaTuple → ℕ}
    (hd : d ∈ maynardSupportFamily BoundedGaps.engelsmaTuple
      (engelsmaMaynardRadius alpha) engelsmaMaynardModulus N) :
    |maynardCoefficientFamily BoundedGaps.engelsmaTuple
        (engelsmaMaynardRadius alpha) engelsmaMaynardModulus
        engelsmaSmallKCandidate N d| ≤
      (engelsmaMaynardRadius alpha N : ℝ) * smallKCandidateBound *
        (1 + Real.log (engelsmaMaynardRadius alpha N)) ^
          (2 * Fintype.card BoundedGaps.engelsmaTuple) := by
  simpa only [maynardCoefficientFamily] using
    (abs_maynardCoefficient_le_log_envelope
      BoundedGaps.engelsmaTuple (engelsmaMaynardRadius alpha N)
      (engelsmaMaynardModulus N) engelsmaSmallKCandidate d
      smallKCandidateBound smallKCandidateBound_nonneg
      engelsmaSmallKCandidate_abs_le (by simpa [maynardSupportFamily] using hd))

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardSupportBounds.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Cardinality bounds for Maynard divisor support

This module specializes the positive product-tuple envelope to the concrete
finite support in Maynard2013v3, Proposition `MainProp` (source lines
202--216).
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteS1.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Concrete S1 decomposition

This module instantiates the finite auxiliary-Möbius `S1` identity from
Maynard2013v3, Section 5 (`lmm:S1Expression1`, source lines 273--320), with
the frozen Engelsma candidate and parameter families.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1CrossCorrection.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Compatible S1 main term as diagonal minus cross correction

This module records the exact finite partition. Bounding the correction is a
separate analytic obligation.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteS1Diagonal.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Concrete S1 diagonal and cross correction

This specializes the exact finite split to the frozen Engelsma family.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardYDiagonalExplicit.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
namespace BoundedGaps.Maynard

/-! Remove the support predicate from the finite Y-diagonal summand. -/

end BoundedGaps.Maynard

end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1CrossPrime.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/-!
# Large prime witnesses for incompatible S1 pairs

Pre-sieving forces every prime shared by distinct tuple coordinates above the
primorial cutoff.
-/

end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1NontrivialMobius.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The nontrivial auxiliary-Moebius part of S1

The all-ones cross tuple gives the unrestricted diagonal. Every other cross
tuple forms the signed correction.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1CrossBoxes.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Fixed boxes for S1 cross variables

Dependent gcd-divisor supports are identified with filters of one global
positive radius box.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1GlobalCrossReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Global-box reindexing of the nontrivial S1 correction

This is an exact finite interchange and factorization. Starred coprimality
restrictions and estimates are deliberately deferred.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardYDivisorSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Supported divisor sums from the forward Y transform

The forward transform is solved for its divisor sum, including lower tuples
outside Maynard support.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1CrossLowerTuples.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Lower tuples generated by common and cross divisors

Finite lcm gives the exact lower tuple before Maynard's starred coprimality
restrictions are imposed.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1CrossYTransform.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Y-substitution in the nontrivial S1 cross sum

Both factored coefficient sums are replaced by their exact lower-tuple Y
expressions.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1StarredCross.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Starred coprimality for surviving S1 cross terms

Nonzero left and right Y factors force the coprimality restrictions denoted by
Maynard's starred cross-variable sum.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1StarredYSum.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Restriction of the S1 cross sum to starred tuples

Every nonstarred summand vanishes through at least one lower Y factor.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1StarredFactorization.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Totient factorization for starred S1 cross tuples

The starred coprimality conditions turn every row and column lcm into a
product.  Consequently both lower-tuple totient products factor into one
totient for each common variable and one for each cross variable.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1CrossTupleTail.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The rough tail over all S1 cross coordinates

The finite cross-coordinate sum is an exact power of the one-coordinate
mass.  Removing the all-one tuple leaves a difference of powers, which keeps
the scalar rough tail's inverse-cutoff decay.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1StarredRoughSupport.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Rough support of nonzero starred Y cross terms

A nonzero lower Y factor transfers squarefreeness and primorial coprimality
to every cross divisor.  Thus the starred auxiliary sum may be restricted to
the rough cross box used by the tuple tail estimate.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1StarredSummandBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# A pointwise majorant for starred S1 cross terms

The factored lower denominators cancel one common-variable totient product.
The remaining majorant separates into a common reciprocal-totient weight and
a cross reciprocal-totient-square weight.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardYDiagonalBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! A finite product envelope for the explicit Y-diagonal. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/PrimorialMainTermBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-! The prime-log lower-order term in the primorial coprime-harmonic main term. -/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ReciprocalTotientPrimorialMainTerm.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! Primorial main term after inserting the exact correction endpoint. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardS1CrossCorrectionBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# An explicit bound for the S1 cross correction

The exact rough starred sum is restricted to pre-sieved common variables.
Its absolute value then factors into the rough cross tail and the common
reciprocal-totient mean.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteS1CrossBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# The finite concrete S1 cross-correction bound

The generic logarithmic estimate is specialized to the frozen Engelsma Y
family while retaining its explicit eventual arithmetic hypotheses.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteS1CrossGrowth.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Growth conditions for the concrete S1 cross bound

The exact triple logarithm gives a sharper primorial estimate than the generic
subpower bound.  This is enough to compare the pre-sieve modulus with the
logarithm of the natural divisor cutoff.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteCoprimeEndpoint.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-! The concrete Engelsma/Maynard radius satisfies the primorial endpoint condition. -/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteSquarefreeMeanEndpoint.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! The scalar squarefree mean estimate at the frozen Engelsma endpoint. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteModulusQuarterLog.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! A modulus bound with exponent strictly below one half. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteModulusLogLimit.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! The squared concrete modulus is negligible against the radius logarithm. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteSquarefreeMeanLimit.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! The frozen scalar squarefree mean has its expected normalized main term. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardLogSimplex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! Arithmetic form of the logarithmic simplex cutoff. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardYDiagonalPairExpansion.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! Expand the concrete diagonal into the certified 42-by-42 pair terms. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardYDiagonalCollision.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! The independent tuple support and its excluded coordinate collisions. -/

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/MaynardPrimeDivisorMean.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

namespace BoundedGaps.Maynard

/-! Quotient reindex for the scalar reciprocal-totient mean. -/

def squarefreeCoprimePrimeDivisorSupport
    (W Q p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Q).filter fun n =>
    Squarefree n ∧ Nat.Coprime n W ∧ p ∣ n

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/WirsingPrimeDivisorReindex.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Wirsing prime-divisor reindex

The reciprocal-totient mass of squarefree multiples of a new prime is
reindexed exactly by division by that prime. This is the finite
prime-divisor step below GGPY2009, Lemma `L:Wirsing`, source lines 803--842.
-/

namespace BoundedGaps.Maynard

set_option maxRecDepth 3000 in
theorem squarefreeCoprimePrimeDivisorMean_eq
    {W Q p : ℕ} (hp : p.Prime) (hpW : ¬p ∣ W) :
    (∑ n ∈ squarefreeCoprimePrimeDivisorSupport W Q p,
        (1 : ℝ) / Nat.totient n) =
      (1 : ℝ) / Nat.totient p *
        squarefreeCoprimeInvTotientMean (W * p) (Q / p) := by
  classical
  let S := squarefreeCoprimePrimeDivisorSupport W Q p
  let T := (Finset.Icc 1 (Q / p)).filter fun m =>
    Squarefree m ∧ Nat.Coprime m (W * p)
  have hpWcop : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hpW
  have hreindex :
      (∑ n ∈ S, (1 : ℝ) / Nat.totient n) =
        (1 : ℝ) / Nat.totient p *
          ∑ m ∈ T, (1 : ℝ) / Nat.totient m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij'
      (fun n _ => n / p) (fun m _ => p * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      have hnData := Finset.mem_filter.mp hn
      have hnBounds := Finset.mem_Icc.mp hnData.1
      have hnPos : 0 < n := zero_lt_one.trans_le hnBounds.1
      have hpdvd : p ∣ n := hnData.2.2.2
      have hmPos : 0 < n / p :=
        Nat.div_pos (Nat.le_of_dvd hnPos hpdvd) hp.pos
      have hmDvd : n / p ∣ n := Nat.div_dvd_of_dvd hpdvd
      have hmSquarefree : Squarefree (n / p) :=
        hnData.2.1.squarefree_of_dvd hmDvd
      have hmW : Nat.Coprime (n / p) W :=
        Nat.Coprime.of_dvd_left hmDvd hnData.2.2.1
      have hprod : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
      have hpm : Nat.Coprime p (n / p) := by
        apply Nat.coprime_of_squarefree_mul
        simpa [hprod] using hnData.2.1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hmPos, Nat.div_le_div_right hnBounds.2⟩,
        hmSquarefree, ?_⟩
      exact Nat.coprime_mul_iff_right.mpr ⟨hmW, hpm.symm⟩
    · intro m hm
      have hmData := Finset.mem_filter.mp hm
      have hmBounds := Finset.mem_Icc.mp hmData.1
      have hmCoprime := Nat.coprime_mul_iff_right.mp hmData.2.2
      have hpm : Nat.Coprime p m := hmCoprime.2.symm
      have hmulSquarefree : Squarefree (p * m) :=
        (Nat.squarefree_mul hpm).mpr ⟨hp.squarefree, hmData.2.1⟩
      have hmulLe : p * m ≤ Q := by
        have h := (Nat.le_div_iff_mul_le hp.pos).mp hmBounds.2
        simpa [Nat.mul_comm] using h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hp.pos (zero_lt_one.trans_le hmBounds.1), hmulLe⟩,
        hmulSquarefree, hpWcop.mul_left hmCoprime.1, Nat.dvd_mul_right p m⟩
    · intro n hn
      have hnData := Finset.mem_filter.mp hn
      exact Nat.mul_div_cancel' hnData.2.2.2
    · intro m hm
      exact Nat.mul_div_cancel_left m hp.pos
    · intro n hn
      have hnData := Finset.mem_filter.mp hn
      have hpdvd : p ∣ n := hnData.2.2.2
      have hprod : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
      have hpm : Nat.Coprime p (n / p) := by
        apply Nat.coprime_of_squarefree_mul
        simpa [hprod] using hnData.2.1
      rw [← hprod, Nat.totient_mul hpm]
      push_cast
      rw [Nat.mul_div_cancel_left (n / p) hp.pos]
      ring
  rw [show squarefreeCoprimePrimeDivisorSupport W Q p = S by rfl,
    hreindex]
  unfold squarefreeCoprimeInvTotientMean
  dsimp [T]
  rw [Finset.sum_filter]

private theorem log_eq_sum_primeFactors_of_squarefree
    {n : ℕ} (hn : Squarefree n) :
    Real.log n = ∑ p ∈ n.primeFactors, Real.log p := by
  calc
    Real.log n = Real.log (∏ p ∈ n.primeFactors, (p : ℝ)) := by
      congr 1
      rw [← Nat.cast_prod]
      exact_mod_cast (Nat.prod_primeFactors_of_squarefree hn).symm
    _ = ∑ p ∈ n.primeFactors, Real.log p := by
      rw [Real.log_prod]
      intro p hpMem
      exact_mod_cast (Nat.prime_of_mem_primeFactors hpMem).ne_zero

noncomputable def squarefreeCoprimeInvTotientLogMean
    (W Q : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 Q).filter fun n =>
      Squarefree n ∧ Nat.Coprime n W,
    Real.log n / Nat.totient n

set_option maxRecDepth 4000 in
theorem squarefreeCoprimeInvTotientLogMean_eq_prime_sum
    (W Q : ℕ) :
    squarefreeCoprimeInvTotientLogMean W Q =
      ∑ p ∈ Q.primesLE.filter (fun p => ¬p ∣ W),
        (Real.log p / Nat.totient p) *
          squarefreeCoprimeInvTotientMean (W * p) (Q / p) := by
  classical
  let S := (Finset.Icc 1 Q).filter fun n =>
    Squarefree n ∧ Nat.Coprime n W
  let P := Q.primesLE.filter fun p => ¬p ∣ W
  have hfactor : ∀ n ∈ S,
      P.filter (fun p => p ∣ n) = n.primeFactors := by
    intro n hn
    have hnData := Finset.mem_filter.mp hn
    have hnBounds := Finset.mem_Icc.mp hnData.1
    have hnPos : 0 < n := zero_lt_one.trans_le hnBounds.1
    ext p
    simp only [P, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpLE, hpW⟩, hpn⟩
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primesLE hpLE, hpn, hnPos.ne'⟩
    · intro hpMem
      have hp := Nat.prime_of_mem_primeFactors hpMem
      have hpn := Nat.dvd_of_mem_primeFactors hpMem
      have hpLeN := Nat.le_of_dvd hnPos hpn
      have hpCopW := Nat.Coprime.of_dvd_left hpn hnData.2.2
      exact ⟨⟨Nat.mem_primesLE.mpr ⟨hpLeN.trans hnBounds.2, hp⟩,
        hp.coprime_iff_not_dvd.mp hpCopW⟩, hpn⟩
  have hpoint : ∀ n ∈ S,
      Real.log n / Nat.totient n =
        ∑ p ∈ P.filter (fun p => p ∣ n),
          Real.log p / Nat.totient n := by
    intro n hn
    have hnSquarefree := (Finset.mem_filter.mp hn).2.1
    rw [hfactor n hn, ← Finset.sum_div,
      ← log_eq_sum_primeFactors_of_squarefree hnSquarefree]
  have hswap :
      (∑ n ∈ S, ∑ p ∈ P.filter (fun p => p ∣ n),
          Real.log p / Nat.totient n) =
        ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
          Real.log p / Nat.totient n := by
    calc
      (∑ n ∈ S, ∑ p ∈ P.filter (fun p => p ∣ n),
          Real.log p / Nat.totient n) =
          ∑ n ∈ S, ∑ p ∈ P,
            if p ∣ n then Real.log p / Nat.totient n else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.sum_filter]
      _ = ∑ p ∈ P, ∑ n ∈ S,
          if p ∣ n then Real.log p / Nat.totient n else 0 := by
        exact Finset.sum_comm
      _ = ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
          Real.log p / Nat.totient n := by
        apply Finset.sum_congr rfl
        intro p hpMem
        exact (Finset.sum_filter (s := S) (p := fun n => p ∣ n)
          (f := fun n => Real.log p / Nat.totient n)).symm
  unfold squarefreeCoprimeInvTotientLogMean
  rw [show (Finset.Icc 1 Q).filter
      (fun n => Squarefree n ∧ Nat.Coprime n W) = S by rfl]
  calc
    (∑ n ∈ S, Real.log n / Nat.totient n) =
        ∑ n ∈ S, ∑ p ∈ P.filter (fun p => p ∣ n),
          Real.log p / Nat.totient n := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hpoint n hn
    _ = ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
        Real.log p / Nat.totient n := hswap
    _ = ∑ p ∈ P,
        (Real.log p / Nat.totient p) *
          squarefreeCoprimeInvTotientMean (W * p) (Q / p) := by
      apply Finset.sum_congr rfl
      intro p hpMem
      have hpData := Finset.mem_filter.mp hpMem
      have hp := Nat.prime_of_mem_primesLE hpData.1
      have hsupport : S.filter (fun n => p ∣ n) =
          squarefreeCoprimePrimeDivisorSupport W Q p := by
        ext n
        simp [S, squarefreeCoprimePrimeDivisorSupport, and_assoc]
      rw [hsupport]
      calc
        (∑ n ∈ squarefreeCoprimePrimeDivisorSupport W Q p,
            Real.log p / Nat.totient n) =
            Real.log p *
              ∑ n ∈ squarefreeCoprimePrimeDivisorSupport W Q p,
                (1 : ℝ) / Nat.totient n := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          ring
        _ = Real.log p *
            ((1 : ℝ) / Nat.totient p *
              squarefreeCoprimeInvTotientMean (W * p) (Q / p)) := by
          rw [squarefreeCoprimePrimeDivisorMean_eq hp hpData.2]
        _ = (Real.log p / Nat.totient p) *
            squarefreeCoprimeInvTotientMean (W * p) (Q / p) := by ring
    _ = ∑ p ∈ Q.primesLE.filter (fun p => ¬p ∣ W),
        (Real.log p / Nat.totient p) *
          squarefreeCoprimeInvTotientMean (W * p) (Q / p) := by rfl

set_option maxRecDepth 3500 in
theorem squarefreeCoprimeInvTotientMean_mul_prime
    {W Q p : ℕ} (hp : p.Prime) (hpW : Nat.Coprime p W) :
    squarefreeCoprimeInvTotientMean (W * p) Q =
      squarefreeCoprimeInvTotientMean W Q -
        (1 : ℝ) / Nat.totient p *
          squarefreeCoprimeInvTotientMean (W * p) (Q / p) := by
  classical
  let S := (Finset.Icc 1 Q).filter fun n =>
    Squarefree n ∧ Nat.Coprime n W
  let T := S.filter (fun n => Nat.Coprime n p)
  have hleft :
      (Finset.Icc 1 Q).filter (fun n =>
          Squarefree n ∧ Nat.Coprime n (W * p)) = T := by
    ext n
    simp only [T, S, Finset.mem_filter, Nat.coprime_mul_iff_right]
    tauto
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (Nat.Coprime · p)
    (fun n => (1 : ℝ) / Nat.totient n)
  have hbad :
      (∑ n ∈ S.filter (fun n => ¬Nat.Coprime n p),
          (1 : ℝ) / Nat.totient n) =
        (1 : ℝ) / Nat.totient p *
          squarefreeCoprimeInvTotientMean (W * p) (Q / p) := by
    have hnotcop : ∀ n : ℕ, (¬Nat.Coprime n p) ↔ p ∣ n := by
      intro n
      constructor
      · intro h
        by_contra hnot
        exact h (hp.coprime_iff_not_dvd.mpr hnot).symm
      · intro hpdvd hcop
        exact (hp.coprime_iff_not_dvd.mp hcop.symm) hpdvd
    have hsupport : S.filter (fun n => ¬Nat.Coprime n p) =
        squarefreeCoprimePrimeDivisorSupport W Q p := by
      ext n
      simp [S, squarefreeCoprimePrimeDivisorSupport, hnotcop, and_assoc]
    rw [hsupport]
    exact
      squarefreeCoprimePrimeDivisorMean_eq hp
        (hp.coprime_iff_not_dvd.mp hpW)
  have hmeanLeft :
      squarefreeCoprimeInvTotientMean (W * p) Q =
        ∑ n ∈ (Finset.Icc 1 Q).filter (fun n =>
          Squarefree n ∧ Nat.Coprime n (W * p)),
          (1 : ℝ) / Nat.totient n := by
    unfold squarefreeCoprimeInvTotientMean
    rw [Finset.sum_filter]
  have hmeanS :
      squarefreeCoprimeInvTotientMean W Q =
        ∑ n ∈ S, (1 : ℝ) / Nat.totient n := by
    unfold squarefreeCoprimeInvTotientMean
    rw [show S = (Finset.Icc 1 Q).filter (fun n =>
      Squarefree n ∧ Nat.Coprime n W) by rfl, Finset.sum_filter]
  rw [hmeanLeft, hleft, hmeanS]
  rw [← hbad]
  change _ = (∑ n ∈ S, (1 : ℝ) / Nat.totient n) -
    ∑ n ∈ S.filter (fun n => ¬Nat.Coprime n p),
      (1 : ℝ) / Nat.totient n
  linarith

end BoundedGaps.Maynard

end
end

/-! ### Upstream module `BoundedGaps/Maynard/AugmentedPreSievedPrimeMertens.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Prime Mertens intervals with an extra coprimality modulus

Maynard's S2 coordinate fiber excludes primes dividing both the primorial
pre-sieve and the varying off-coordinate product.  This file isolates the
additional deleted prime mass and retains it explicitly in the interval
estimate used at source lines 524--527.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/RoughModulusPrimeLogMass.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Prime-log mass of a squarefree varying modulus

The extra modulus in the S2 coordinate fiber is squarefree.  Splitting its
prime divisors at a positive threshold bounds the small primes by the ordinary
prime Mertens sum and the large primes by `log(P) / T`.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/ConcreteRoughModulusPrimeLogMass.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Logarithmic threshold for the varying S2 modulus

Choosing the natural threshold `floor (log R)` turns the rough-modulus
prime-log mass into the `O(log log R)` parameter used in Maynard2013v3,
source line 526.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/CoprimeHarmonicPrimeAdjunction.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Prime adjunction for coprime harmonic sums

Adjoining a new prime to the coprimality modulus removes exactly the positive
multiples of that prime. Reindexing those multiples gives the finite
recurrence used in the specialized cumulative summation argument.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/RoughModulusPrimePredecessorMass.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Prime-predecessor mass of a varying squarefree modulus

The `log p / (p - 1)` mass splits into the existing rough-modulus
`log p / p` mass and one uniformly bounded convergent correction.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/CoprimeHarmonicMainTerm.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Smooth main term for coprime harmonic sums

The density, Euler constant, and prime-predecessor mass are packaged at a
positive real endpoint. The resulting main term has the same exact prime
adjunction recurrence as the finite coprime harmonic sum.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/CoprimeHarmonicQuotientEndpoint.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Natural-versus-real quotient endpoints

The finite prime-adjunction recurrence uses natural division, while the smooth
main term uses a real quotient. This file isolates the floor loss and carries
it into an exact discrepancy recurrence.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/WirsingLogMomentBalance.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Finite logarithmic balance for the squarefree reciprocal-totient mean

This is the next finite arithmetic step below GGPY2009, Lemma `L:Wirsing`.
It isolates the prime-prefix convolution and its squarefree correction; no
uniform cumulative asymptotic is asserted here.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/WirsingQuotientBalance.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Quotient-floor balance for the squarefree reciprocal-totient mean

This is the finite logarithmic balance below GGPY2009, Lemma `L:Wirsing`,
source lines 803--842. It converts the natural quotient in SEM-378 to the real
logarithmic complement and absorbs the bounded prime-square correction. No
cumulative asymptotic is asserted here.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/AugmentedPreSieveLocalSeries.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Local density for an augmented pre-sieve

This evaluates the local gamma weight and singular series after adjoining the
varying S2 off-coordinate product to the primorial modulus.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/AugmentedReciprocalTotientLocalData.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Reciprocal-totient arithmetic function for the augmented modulus

The concrete squarefree reciprocal-totient weight is exposed as public
multiplicative data and matched to the augmented gamma prime weight.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/WirsingCumulativeVolterra.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Cumulative Volterra balance for the squarefree reciprocal-totient mean

This is the exact finite summation-by-parts form of the logarithmic balance
below GGPY2009, Lemma `L:Wirsing`, source lines 803--842.  It exposes the
all-previous-cutoff recurrence needed by the later cumulative argument; it
does not assert the source's asymptotic normalization.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/VolterraIncrement.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Discrete logarithmic Volterra increments

This packages the finite logarithmic increment sum and its elementary
one-step and positivity properties for the `kappa = 1` Wirsing recurrence.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/VolterraStability.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Stability of the discrete Wirsing Volterra recurrence

This proves the explicit large-endpoint stability lemma below the corrected
`kappa = 1` Wirsing estimate in FordSieve2023, Theorem 4.4, pp. 47--51.
Ford supplies the source-scale motivation; the discrete monotone ratios and
constant seven are proved here directly.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/VolterraStabilityGlobal.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Global stability of the discrete Wirsing Volterra recurrence

SEM-384 extends the large-endpoint SEM-382 estimate to every natural endpoint.
Monotonicity controls the finite initial segment through one explicit ceiling
endpoint; the resulting constant ten is proved here and is not quoted from
FordSieve2023.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/CoprimeHarmonicErrorBound.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Squarefree coprime-harmonic error bound

The divisor expansion from Maynard2013v3/GGPY2009 is evaluated for an
arbitrary squarefree modulus. At endpoints containing every divisor of the
modulus, the Euler--Mascheroni and natural-quotient errors give an explicit
finite discrepancy envelope.
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/WirsingFixedModulusNormalization.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# Fixed-modulus normalization for the squarefree reciprocal-totient mean

This identifies the normalization constant left undetermined by the finite
Volterra balance.  It is pointwise in a fixed squarefree modulus and does not
provide the uniform varying-modulus error required by GGPY2009, Lemma
`L:Wirsing` (source lines 803--842).
-/

end
end

/-! ### Upstream module `BoundedGaps/Maynard/WirsingAllEndpoints.lean` -/

section
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
noncomputable section

/-!
# All-endpoint squarefree reciprocal-totient estimate

SEM-385 instantiates the global Volterra stability theorem. The constant is
uniform in the primorial cutoff, augmented modulus, and endpoint. Its
`K = K₀ + 1` choice retains FordSieve2023's corrected `kappa = 1` error term.
-/

end
end

/-! ### Upstream module `ErdosProblems/Erdos387/RoughHarmonicEstimate.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A uniform harmonic estimate for rough integers

This file connects the rough reciprocal mass arising after divisor switching
to the all-endpoint Wirsing estimate already available in `BoundedGaps`.
The elementary Euler-product lemma below supplies the uniform inequality
`V(D) * log (D+1) <= 1` for the primorial density `V(D)`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/RoughIntervalEstimate.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Rough integers in a short multiplicative interval

The large-component divisor switch in BNPZ needs more than a cumulative
rough harmonic bound.  Its complementary divisor lies in a multiplicative
interval, and the reciprocal mass of that interval must gain one factor of
`1 / log z`.

This file starts from the elementary least-prime-factor injection
`m ↦ (m / minFac m, minFac m)`.  The quotient is still `z`-rough, while the
prime fiber is controlled by Chebyshev's upper bound for `π(x)`.  This gives
the required short-interval estimate using the cumulative rough harmonic
bound already proved in `RoughHarmonicEstimate.lean`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/LocalizedSwitchingEstimate.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Localized reciprocal sum after divisor switching

For fixed `B`, the exact switching inequalities put the complementary
factor `b` in a multiplicative interval whose endpoints depend on the
product `D` of the other coordinates.  This file tensors the one-dimensional
short-interval estimate over those other coordinates.  It is the finite,
fixed-parameter counterpart of the dyadic localization in BNPZ §7.2.
-/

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

/-! ### Upstream module `ErdosProblems/Erdos387/SwitchedClassSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Brun sieve inside a switched CRT class

The large-component divisor switch fixes an additional congruence class
modulo the switched tuple value.  This file transports the exact local
density calculation to that thinner progression.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/CoprimeClassSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Brun sieve in an arbitrary rough refined CRT class

`SwitchedClassSieve` established this construction for certificates produced
by divisor switching.  The comparable-prime estimate needs the same sieve
for a two-prime certificate.  This file isolates the exact weaker hypothesis:
the certificate value is `z`-rough.  No switching inequalities are used.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/AlmostPrimeExhaustion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The final elementary exhaustion in the BNPZ divisor argument

This file refines the almost-prime error class into the two alternatives of
Propositions 6.5 and 6.6.  The thresholds are kept integral.  The two explicit
scale inequalities below are the exact finite substitutes for the exponent
comparisons at the end of Section 6 of the source.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/ComparablePrimeCertificates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Two-prime CRT certificates

The comparable-prime event supplies distinct primes `q,r` and forbidden
residues `i,j`.  Their product is represented as a `TupleCertificate`: if
the residues agree, `q*r` occupies one coordinate; otherwise the two primes
occupy their respective coordinates.  This lets the generic rough-class
sieve count every resulting progression.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/ParameterScale.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# An integral parameter scale for the BNPZ divisor estimates

Using powers of one natural parameter avoids all floor and real-power
rounding in the final specialization.  The exponents below represent exactly
`z = X^(3⁻ᵏ)`, the `101/300` and `101/200` thresholds, and the
`1/k^100`, `1/(2k)`, and `1/k^4` thresholds from the source.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/PrimeReciprocalBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A uniform Chebyshev bound and prime reciprocal shells

This module develops the sharper logarithmic-depth Brun truncation needed
when the roughness threshold grows.  The first step upgrades the eventual
Chebyshev estimate to every natural endpoint at least two.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/ComparablePrimeEstimate.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The reciprocal estimate for comparable prime pairs

The two-prime CRT reduction leaves the sum of `1/(q*r)` over primes with
`r < q < gap*r`.  We group both primes into binary logarithmic shells.
Chebyshev gives `O(1/j)` reciprocal mass in shell `j`; comparability leaves
only `O(log₂ gap)` adjacent inner shells, and the remaining outer sum is a
convergent inverse-square tail.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/RefinedLogarithmicSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Logarithmic-depth Brun bounds on the refined progression

This module transfers the uniform dyadic prime-reciprocal estimate to the
exact refined sieve used in Section 6.  For fixed `k`, one odd depth of size
`O(log log z)` controls the main-term tail at every endpoint, while the
finite CRT remainder remains explicit.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/SubpowerScale.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A subpower roughness scale

The paper takes `z` to be a small fixed power of `X` because `k` grows.
For the logically sufficient fixed-`B` specialization we instead let
`log X / log z = N^2`.  This preserves all fixed fractional-power divisor
thresholds while making a Brun support of depth `O(log log z)` subpower.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/SubpowerAnalytic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Analytic estimates on the subpower scale

This file records the elementary logarithmic identities and polynomial
envelopes needed to specialize the finite Section 6 estimates.  Separating
these facts from the combinatorial counting statements keeps all rounding
and coercion issues local to the powers-of-two parameterization.
-/

namespace Erdos387

namespace SubpowerScale

/-! Small sign lemmas used when the three asymptotic estimates are assembled.
Keeping their finite-sum unfolding out of that assembly avoids expensive
repeated normalization. -/

end SubpowerScale

end Erdos387

end

/-! ### Upstream module `ErdosProblems/Erdos387/SubpowerLargeError.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The large-component estimate on the subpower scale

This module assembles the localized switched-class sieve with the odd/even
logarithmic Brun depths.  All three normalized contributions (reciprocal
main term, certificate count, and certificate-times-CRT endpoint) tend to
zero.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/SubpowerComparable.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The comparable-prime estimate on the subpower scale

This file specializes the abstract binary-shell estimate to the exact
power-of-two thresholds used in `SubpowerScale`.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/ReciprocalEnergy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Reciprocal-energy arithmetic

The high-moment argument for the convenient-factorization error separates
the diagonal solutions of an equality between two sums of reciprocals.  Once
denominators are cleared, every prime in the total product must occur in at
least two coordinates.  This file proves that exact finite statement.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos387/RoughDivisorBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
attribute [-instance] FunLike.toDecidableEq
attribute [-simp] Complex.ofReal_arctan
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Divisor bounds for rough integers

These elementary estimates complement the squarefull reduction in
`ReciprocalEnergy.lean`.  They keep track of prime factors with multiplicity:
a `z`-rough integer has `z ^ Ω(n) ≤ n`, while its divisor count is at most
`2 ^ Ω(n)`.
-/

namespace Erdos387

/-- The square part formed by taking half of every prime exponent. -/
def factorizationSquarePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

/-- The squarefree parity remainder of the prime exponents. -/
def factorizationOddPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

theorem factorizationSquarePart_sq_mul_oddPart {n : ℕ} (hn : n ≠ 0) :
    factorizationSquarePart n ^ 2 * factorizationOddPart n = n := by
  rw [factorizationSquarePart, factorizationOddPart,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc
    ∏ p ∈ n.primeFactors,
        (p ^ (n.factorization p / 2)) ^ 2 *
          p ^ (n.factorization p % 2) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

end Erdos387

end

/-! ### Upstream module `ErdosProblems/Erdos444/RepeatedPrimes.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Repeated large prime factors for Erdős Problem 444

This file formalizes the square-divisor exceptional-set estimate in the
Erdős--Sárközy product argument.  If the multiplicity of prime factors above
`y` exceeds their distinct count by more than `2 * B`, the canonical square
part of the integer is larger than `y ^ B`.  A finite union bound over square
divisors then gives an explicit `U / L` bound for integers up to `U` with a
square divisor larger than `L`.
-/

noncomputable section

/-- Distinct prime factors of `n` which are larger than `y`. -/
def largePrimeSupport (n y : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p ↦ y < p)

/-- Number of distinct prime factors of `n` which are larger than `y`. -/
def largePrimeDistinctCount (n y : ℕ) : ℕ :=
  (largePrimeSupport n y).card

/-- Number of prime factors of `n` larger than `y`, counted with
multiplicity. -/
def largePrimeMultiplicity (n y : ℕ) : ℕ :=
  ∑ p ∈ largePrimeSupport n y, n.factorization p

/-- Excess multiplicity beyond the number of distinct large prime factors. -/
def repeatedPrimeExcess (n y : ℕ) : ℕ :=
  largePrimeMultiplicity n y - largePrimeDistinctCount n y

/-- Sum of the half-exponents of the large prime factors.  This is the
exponent count contributed to the canonical square-root divisor. -/
def largePrimeHalfExponentSum (n y : ℕ) : ℕ :=
  ∑ p ∈ largePrimeSupport n y, n.factorization p / 2

@[simp] theorem mem_largePrimeSupport {n y p : ℕ} (hn : n ≠ 0) :
    p ∈ largePrimeSupport n y ↔ y < p ∧ p.Prime ∧ p ∣ n := by
  simp only [largePrimeSupport, Finset.mem_filter, Nat.mem_primeFactors]
  aesop

private theorem one_le_factorization_of_mem_largePrimeSupport
    {n y p : ℕ} (hp : p ∈ largePrimeSupport n y) :
    1 ≤ n.factorization p := by
  have hpSupport : p ∈ n.factorization.support := by
    simpa [largePrimeSupport, Nat.support_factorization] using
      (Finset.mem_filter.mp hp).1
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpSupport)

/-- The excess multiplicity is at most twice the sum of the half-exponents. -/
theorem repeatedPrimeExcess_le_two_mul_halfExponentSum (n y : ℕ) :
    repeatedPrimeExcess n y ≤ 2 * largePrimeHalfExponentSum n y := by
  rw [repeatedPrimeExcess, Nat.sub_le_iff_le_add]
  unfold largePrimeMultiplicity largePrimeDistinctCount
  rw [Finset.card_eq_sum_ones]
  calc
    (∑ p ∈ largePrimeSupport n y, n.factorization p) ≤
        ∑ p ∈ largePrimeSupport n y,
          (1 + 2 * (n.factorization p / 2)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpos := one_le_factorization_of_mem_largePrimeSupport hp
      omega
    _ = (∑ _p ∈ largePrimeSupport n y, 1) +
        2 * largePrimeHalfExponentSum n y := by
      rw [Finset.sum_add_distrib]
      unfold largePrimeHalfExponentSum
      rw [Finset.mul_sum]
    _ = 2 * largePrimeHalfExponentSum n y +
        ∑ _p ∈ largePrimeSupport n y, 1 := Nat.add_comm _ _

private theorem pow_halfExponent_product_le_squarePart
    (n y : ℕ) :
    (∏ p ∈ largePrimeSupport n y, p ^ (n.factorization p / 2)) ≤
      Erdos387.factorizationSquarePart n := by
  unfold Erdos387.factorizationSquarePart
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · exact Finset.filter_subset _ _
  · intro p hp _
    exact Nat.one_le_pow _ p (Nat.pos_of_mem_primeFactors hp)

private theorem pow_halfExponentSum_le_product
    {n y : ℕ} :
    y ^ largePrimeHalfExponentSum n y ≤
      ∏ p ∈ largePrimeSupport n y, p ^ (n.factorization p / 2) := by
  unfold largePrimeHalfExponentSum
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro p hp
    exact Nat.zero_le _
  · intro p hp
    have hyp : y ≤ p := (Finset.mem_filter.mp hp).2.le
    exact Nat.pow_le_pow_left hyp _

/-- Large excess multiplicity produces a large square divisor.

The integer `j` is the canonical square part formed by taking half of every
prime exponent.  The hypotheses imply `y ^ B < j`, while the standard
square-part factorization gives `j ^ 2 ∣ n`. -/
theorem exists_large_squareDivisor_of_two_mul_lt_repeatedPrimeExcess
    {n y B : ℕ} (hn : n ≠ 0) (hy : 1 < y)
    (hexcess : 2 * B < repeatedPrimeExcess n y) :
    ∃ j : ℕ, y ^ B < j ∧ j ^ 2 ∣ n := by
  let j := Erdos387.factorizationSquarePart n
  refine ⟨j, ?_, ?_⟩
  · have hB : B < largePrimeHalfExponentSum n y := by
      have htwo : 2 * B < 2 * largePrimeHalfExponentSum n y :=
        hexcess.trans_le (repeatedPrimeExcess_le_two_mul_halfExponentSum n y)
      omega
    have hpow : y ^ B < y ^ largePrimeHalfExponentSum n y :=
      Nat.pow_lt_pow_right hy hB
    exact hpow.trans_le
      ((pow_halfExponentSum_le_product (n := n) (y := y)).trans
        (pow_halfExponent_product_le_squarePart n y))
  · refine ⟨Erdos387.factorizationOddPart n, ?_⟩
    dsimp [j]
    exact (Erdos387.factorizationSquarePart_sq_mul_oddPart hn).symm

/-- Positive integers at most `U` which possess a square divisor strictly
larger than `L`. -/
noncomputable def largeSquareDivisorNumbers (L U : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 U).filter fun n ↦ ∃ j : ℕ, L < j ∧ j ^ 2 ∣ n

@[simp] theorem mem_largeSquareDivisorNumbers {L U n : ℕ} :
    n ∈ largeSquareDivisorNumbers L U ↔
      1 ≤ n ∧ n ≤ U ∧ ∃ j : ℕ, L < j ∧ j ^ 2 ∣ n := by
  simp [largeSquareDivisorNumbers, and_assoc]

private theorem largeSquareDivisorNumbers_subset_biUnion
    {L U : ℕ} (hL : 1 ≤ L) :
    largeSquareDivisorNumbers L U ⊆
      (Finset.Icc (L + 1) U).biUnion
        (fun j ↦ Erdos285.RoughCounts.multiplesUpTo U (j ^ 2)) := by
  intro n hn
  obtain ⟨hn1, hnU, j, hLj, hjn⟩ := mem_largeSquareDivisorNumbers.mp hn
  have hjpos : 0 < j := by omega
  have hjSqPos : 0 < j ^ 2 := pow_pos hjpos 2
  have hjSqLeN : j ^ 2 ≤ n := Nat.le_of_dvd (by omega) hjn
  have hjLeSq : j ≤ j ^ 2 := by nlinarith
  have hjU : j ≤ U := hjLeSq.trans (hjSqLeN.trans hnU)
  rw [Finset.mem_biUnion]
  refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjU⟩, ?_⟩
  exact Erdos285.RoughCounts.mem_multiplesUpTo.mpr ⟨hn1, hnU, hjn⟩

private theorem card_multiplesUpTo_square (U j : ℕ) (hj : 0 < j) :
    (Erdos285.RoughCounts.multiplesUpTo U (j ^ 2)).card = U / j ^ 2 := by
  exact UnitFractions.count_multiples (pow_pos hj 2)

/-- Square-divisor union bound.  Integers `n ≤ U` divisible by `j²` for
some `j > L` have cardinality at most `U / L`. -/
theorem card_largeSquareDivisorNumbers_le_div
    {L U : ℕ} (hL : 1 ≤ L) :
    ((largeSquareDivisorNumbers L U).card : ℝ) ≤ (U : ℝ) / L := by
  have hcardNat : (largeSquareDivisorNumbers L U).card ≤
      ∑ j ∈ Finset.Icc (L + 1) U, U / j ^ 2 := by
    calc
      (largeSquareDivisorNumbers L U).card ≤
          ((Finset.Icc (L + 1) U).biUnion
            (fun j ↦ Erdos285.RoughCounts.multiplesUpTo U (j ^ 2))).card :=
        Finset.card_le_card (largeSquareDivisorNumbers_subset_biUnion hL)
      _ ≤ ∑ j ∈ Finset.Icc (L + 1) U,
          (Erdos285.RoughCounts.multiplesUpTo U (j ^ 2)).card :=
        Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.Icc (L + 1) U, U / j ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact card_multiplesUpTo_square U j (by
          have := (Finset.mem_Icc.mp hj).1
          omega)
  calc
    ((largeSquareDivisorNumbers L U).card : ℝ) ≤
        ((∑ j ∈ Finset.Icc (L + 1) U, U / j ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcardNat
    _ = ∑ j ∈ Finset.Icc (L + 1) U, ((U / j ^ 2 : ℕ) : ℝ) := by
      norm_cast
    _ ≤ ∑ j ∈ Finset.Icc (L + 1) U, (U : ℝ) / (j : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [Nat.cast_pow] using
        (Nat.cast_div_le :
          ((U / j ^ 2 : ℕ) : ℝ) ≤ (U : ℝ) / (j ^ 2 : ℕ))
    _ = (U : ℝ) *
        ∑ j ∈ Finset.Icc (L + 1) U, ((j : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv]
    _ ≤ (U : ℝ) * (L : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left
      · exact Erdos285.RoughCounts.sum_Icc_inv_sq_le_inv L U hL
      · positivity
    _ = (U : ℝ) / L := by rw [div_eq_mul_inv]

/-- Integers at most `U` for which the excess multiplicity of primes above
`y` is larger than `2 * B`. -/
def repeatedPrimeExceptionalUpTo (y B U : ℕ) : Finset ℕ :=
  (Finset.Icc 1 U).filter fun n ↦ 2 * B < repeatedPrimeExcess n y

@[simp] theorem mem_repeatedPrimeExceptionalUpTo {y B U n : ℕ} :
    n ∈ repeatedPrimeExceptionalUpTo y B U ↔
      1 ≤ n ∧ n ≤ U ∧ 2 * B < repeatedPrimeExcess n y := by
  simp [repeatedPrimeExceptionalUpTo, and_assoc]

theorem repeatedPrimeExceptionalUpTo_subset_largeSquareDivisorNumbers
    {y B U : ℕ} (hy : 1 < y) :
    repeatedPrimeExceptionalUpTo y B U ⊆
      largeSquareDivisorNumbers (y ^ B) U := by
  intro n hn
  obtain ⟨hn1, hnU, hexcess⟩ := mem_repeatedPrimeExceptionalUpTo.mp hn
  obtain ⟨j, hj, hjdvd⟩ :=
    exists_large_squareDivisor_of_two_mul_lt_repeatedPrimeExcess
      (by omega : n ≠ 0) hy hexcess
  exact mem_largeSquareDivisorNumbers.mpr
    ⟨hn1, hnU, j, hj, hjdvd⟩

/-- Direct cardinality estimate for the repeated-prime exceptional set. -/
theorem card_repeatedPrimeExceptionalUpTo_le_div
    {y B U : ℕ} (hy : 1 < y) :
    ((repeatedPrimeExceptionalUpTo y B U).card : ℝ) ≤
      (U : ℝ) / y ^ B := by
  have hsubset :=
    repeatedPrimeExceptionalUpTo_subset_largeSquareDivisorNumbers
      (y := y) (B := B) (U := U) hy
  calc
    ((repeatedPrimeExceptionalUpTo y B U).card : ℝ) ≤
        ((largeSquareDivisorNumbers (y ^ B) U).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    _ ≤ (U : ℝ) / (y ^ B : ℕ) :=
      card_largeSquareDivisorNumbers_le_div
        (Nat.one_le_pow B y (by omega : 0 < y))
    _ = (U : ℝ) / y ^ B := by norm_num

end

end

/-! ### Upstream module `ErdosProblems/Erdos444/SupportSplit.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Splitting a product-representation support

Every represented integer is divisible by the product of one tuple from the
chosen finite set.  If every tuple entry has at least `t` distinct prime
factors above `y`, the represented integer therefore has at least `r * t`
such factors counted with multiplicity.  When the entries are at most `X`,
all of these factors lie in the prime window `(y, X]`.

The main theorem splits the representation support into the repeated-prime
exceptional set and the set of integers divisible by many distinct primes
from that window.  It is an exact finite statement; the later analytic
estimates only have to bound the cardinalities of those two sets.
-/

noncomputable section

/-- Multiplicity, in `n`, of primes in the finite window `(y, X]`. -/
def largePrimeWindowMultiplicity (n y X : ℕ) : ℕ :=
  ∑ p ∈ Erdos697.PrimeWindow.primes y X, n.factorization p

private theorem largePrimeSupport_subset_window
    {a y X : ℕ} (ha : a ≠ 0) (haX : a ≤ X) :
    largePrimeSupport a y ⊆ Erdos697.PrimeWindow.primes y X := by
  intro p hp
  have hpData := mem_largePrimeSupport ha |>.mp hp
  have hpX : p ≤ X :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hpData.2.2).trans haX
  exact Erdos697.PrimeWindow.mem_primes.mpr
    ⟨hpData.1, hpX, hpData.2.1⟩

private theorem distinctCount_le_windowMultiplicity
    {a y X : ℕ} (ha : a ≠ 0) (haX : a ≤ X) :
    largePrimeDistinctCount a y ≤
      ∑ p ∈ Erdos697.PrimeWindow.primes y X, a.factorization p := by
  have hsubset := largePrimeSupport_subset_window (y := y) ha haX
  unfold largePrimeDistinctCount
  rw [Finset.card_eq_sum_ones]
  calc
    (∑ _p ∈ largePrimeSupport a y, 1) ≤
        ∑ p ∈ largePrimeSupport a y, a.factorization p := by
      apply Finset.sum_le_sum
      intro p hp
      have hpData := mem_largePrimeSupport ha |>.mp hp
      exact hpData.2.1.factorization_pos_of_dvd ha hpData.2.2
    _ ≤ ∑ p ∈ Erdos697.PrimeWindow.primes y X,
        a.factorization p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p hpWindow hpNot
      exact Nat.zero_le _

private theorem exists_representingTuple
    {Astar : Finset ℕ} {r N n : ℕ}
    (hn : n ∈ representationSupport Astar r N) :
    ∃ a ∈ orderedTuples Astar r, tupleProduct a ∣ n := by
  have hrep := (mem_representationSupport_iff.mp hn).2.2
  unfold representationCount at hrep
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hrep
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

/-- Stronger window form of the preceding lemma.  The bound on tuple
entries ensures that every large prime contributed by a tuple lies in
`(y, X]`. -/
theorem mul_le_largePrimeWindowMultiplicity_of_mem_representationSupport
    {Astar : Finset ℕ} {r N n y t X : ℕ}
    (hpos : ∀ a ∈ Astar, 0 < a)
    (hle : ∀ a ∈ Astar, a ≤ X)
    (hrich : ∀ a ∈ Astar, t ≤ largePrimeDistinctCount a y)
    (hn : n ∈ representationSupport Astar r N) :
    r * t ≤ largePrimeWindowMultiplicity n y X := by
  obtain ⟨a, haTuple, haDvd⟩ := exists_representingTuple hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_representationSupport_iff.mp hn).1
  have hprod0 : tupleProduct a ≠ 0 :=
    (tupleProduct_pos haTuple hpos).ne'
  have hfactLe : (tupleProduct a).factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd hprod0 hn0).mpr haDvd
  calc
    r * t = ∑ _i : Fin r, t := by simp
    _ ≤ ∑ i : Fin r, largePrimeDistinctCount (a i) y := by
      apply Finset.sum_le_sum
      intro i hi
      exact hrich (a i) (mem_orderedTuples_iff.mp haTuple i)
    _ ≤ ∑ i : Fin r,
        ∑ p ∈ Erdos697.PrimeWindow.primes y X,
          (a i).factorization p := by
      apply Finset.sum_le_sum
      intro i hi
      have hai : a i ∈ Astar := mem_orderedTuples_iff.mp haTuple i
      exact distinctCount_le_windowMultiplicity
        (hpos (a i) hai).ne'
        (hle (a i) hai)
    _ = ∑ p ∈ Erdos697.PrimeWindow.primes y X,
        ∑ i : Fin r, (a i).factorization p := by
      rw [Finset.sum_comm]
    _ = ∑ p ∈ Erdos697.PrimeWindow.primes y X,
        (tupleProduct a).factorization p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (Nat.factorization_prod_apply
        (fun i hi ↦ (hpos (a i)
          (mem_orderedTuples_iff.mp haTuple i)).ne')).symm
    _ ≤ ∑ p ∈ Erdos697.PrimeWindow.primes y X,
        n.factorization p := by
      apply Finset.sum_le_sum
      intro p hp
      exact hfactLe p
    _ = largePrimeWindowMultiplicity n y X := by
      rfl

private theorem subset_factorization_sum_le_card_add_excess
    {n y : ℕ} (hn : n ≠ 0) (W : Finset ℕ)
    (hW : W ⊆ largePrimeSupport n y) :
    (∑ p ∈ W, n.factorization p) ≤
      W.card + repeatedPrimeExcess n y := by
  let S := largePrimeSupport n y
  let O := S \ W
  have hdisj : Disjoint W O := Finset.disjoint_sdiff
  have hunion : W ∪ O = S := Finset.union_sdiff_of_subset hW
  have hcardO : O.card ≤ ∑ p ∈ O, n.factorization p := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro p hp
    have hpS : p ∈ largePrimeSupport n y := by
      exact (Finset.mem_sdiff.mp hp).1
    have hpData := mem_largePrimeSupport hn |>.mp hpS
    exact hpData.2.1.factorization_pos_of_dvd hn hpData.2.2
  have hsumSplit : largePrimeMultiplicity n y =
      (∑ p ∈ W, n.factorization p) +
        ∑ p ∈ O, n.factorization p := by
    unfold largePrimeMultiplicity
    change (∑ p ∈ S, n.factorization p) = _
    rw [← hunion, Finset.sum_union hdisj]
  have hcardSplit : largePrimeDistinctCount n y = W.card + O.card := by
    unfold largePrimeDistinctCount
    change S.card = _
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  unfold repeatedPrimeExcess
  rw [hsumSplit, hcardSplit]
  omega

/-- Prime-window multiplicity is bounded by the number of distinct window
prime divisors plus the total repeated-prime excess above `y`. -/
theorem largePrimeWindowMultiplicity_le_count_add_excess
    {n y X : ℕ} (hn : n ≠ 0) :
    largePrimeWindowMultiplicity n y X ≤
      primeDivisorCount (Erdos697.PrimeWindow.primes y X) n +
        repeatedPrimeExcess n y := by
  let P := Erdos697.PrimeWindow.primes y X
  let W := P.filter fun p ↦ p ∣ n
  have hWsub : W ⊆ largePrimeSupport n y := by
    intro p hp
    have hpData := Finset.mem_filter.mp hp
    have hpWindow := Erdos697.PrimeWindow.mem_primes.mp hpData.1
    exact mem_largePrimeSupport hn |>.mpr
      ⟨hpWindow.1, hpWindow.2.2, hpData.2⟩
  have hsum : largePrimeWindowMultiplicity n y X =
      ∑ p ∈ W, n.factorization p := by
    unfold largePrimeWindowMultiplicity
    change (∑ p ∈ P, n.factorization p) = _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hpP hpNot
    have hpNotDvd : ¬ p ∣ n := by
      intro hpDvd
      exact hpNot (Finset.mem_filter.mpr ⟨hpP, hpDvd⟩)
    exact Nat.factorization_eq_zero_of_not_dvd hpNotDvd
  have hmain := subset_factorization_sum_le_card_add_excess hn W hWsub
  rw [hsum]
  simpa [primeDivisorCount, P, W, Nat.add_comm] using hmain

/-- Exact structural split of the product-representation support.

If `2 * B + K ≤ r * t`, a represented integer is either exceptional
because its repeated-prime excess is greater than `2 * B`, or it has at
least `K` distinct prime divisors in `(y, X]`. -/
theorem representationSupport_subset_repeatedPrime_union_manyPrime
    {Astar : Finset ℕ} {r X y t B K : ℕ}
    (hpos : ∀ a ∈ Astar, 0 < a)
    (hle : ∀ a ∈ Astar, a ≤ X)
    (hrich : ∀ a ∈ Astar, t ≤ largePrimeDistinctCount a y)
    (hBK : 2 * B + K ≤ r * t) :
    representationSupport Astar r (X ^ r) ⊆
      repeatedPrimeExceptionalUpTo y B (X ^ r) ∪
        manyPrimeDivisorsUpTo
          (Erdos697.PrimeWindow.primes y X) K (X ^ r) := by
  intro n hn
  have hnData := mem_representationSupport_iff.mp hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hnData.1
  have hmult :=
    mul_le_largePrimeWindowMultiplicity_of_mem_representationSupport
      hpos hle hrich hn
  by_cases hexcess : 2 * B < repeatedPrimeExcess n y
  · exact Finset.mem_union_left _ <|
      mem_repeatedPrimeExceptionalUpTo.mpr
        ⟨hnData.1, hnData.2.1, hexcess⟩
  · apply Finset.mem_union_right
    apply mem_manyPrimeDivisorsUpTo.mpr
    refine ⟨hnData.1, hnData.2.1, ?_⟩
    have hwindow := largePrimeWindowMultiplicity_le_count_add_excess
      (y := y) (X := X) hn0
    omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos444/FiniteLargeValue.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A coarse finite Erdős--Sárközy large-value lemma

This module assembles the exact tuple moment, the few-large-prime estimate,
and the support split.  All asymptotic choices have been reduced to two
simple hypotheses: the discarded reciprocal mass is at most half of the
full prefix mass, and the reciprocal mass of the prime window is at most the
integer parameter `m`.
-/

noncomputable section

open Erdos697.Factorization

/-- Prefix members having at least `t` distinct prime factors above `y`. -/
def richPrefix (A : Set ℕ) (X y t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter fun a ↦
    a ∈ A ∧ t ≤ (roughPrimes y a).card

@[simp] theorem mem_richPrefix_iff {A : Set ℕ} {X y t a : ℕ} :
    a ∈ richPrefix A X y t ↔
      1 ≤ a ∧ a ≤ X ∧ a ∈ A ∧ t ≤ (roughPrimes y a).card := by
  simp [richPrefix, and_assoc]

theorem largePrimeDistinctCount_eq_card_roughPrimes
    {n y : ℕ} :
    largePrimeDistinctCount n y = (roughPrimes y n).card := by
  unfold largePrimeDistinctCount largePrimeSupport roughPrimes
  rw [Nat.support_factorization]

/-- The strict prefix at `X+1` splits into the rich part and the discarded
few-large-prime part. -/
theorem reciprocalMassNat_succ_eq_rich_add_few
    (A : Set ℕ) (X y t : ℕ) :
    reciprocalMassNat A (X + 1) =
      (∑ a ∈ richPrefix A X y t, (a : ℝ)⁻¹) +
      ∑ a ∈ fewRoughFactorsUpTo A X y t, (a : ℝ)⁻¹ := by
  classical
  let P := (positiveBelowNat (X + 1)).filter (fun a ↦ a ∈ A)
  have hP : P = richPrefix A X y t ∪ fewRoughFactorsUpTo A X y t := by
    ext a
    simp only [P, Finset.mem_filter, mem_positiveBelowNat_iff,
      Finset.mem_union, mem_richPrefix_iff, mem_fewRoughFactorsUpTo]
    constructor
    · rintro ⟨⟨ha1, haX⟩, haA⟩
      by_cases hrich : t ≤ (roughPrimes y a).card
      · exact Or.inl ⟨ha1, by omega, haA, hrich⟩
      · exact Or.inr ⟨ha1, by omega, haA, by omega⟩
    · rintro (⟨ha1, haX, haA, _⟩ | ⟨ha1, haX, haA, _⟩)
      · exact ⟨⟨ha1, by omega⟩, haA⟩
      · exact ⟨⟨ha1, by omega⟩, haA⟩
  have hdisj : Disjoint (richPrefix A X y t)
      (fewRoughFactorsUpTo A X y t) := by
    rw [Finset.disjoint_left]
    intro a har haf
    have hr := mem_richPrefix_iff.mp har
    have hf := mem_fewRoughFactorsUpTo.mp haf
    omega
  unfold reciprocalMassNat
  change (∑ a ∈ P, (a : ℝ)⁻¹) = _
  rw [hP, Finset.sum_union hdisj]

/-- Coarse finite large-value theorem with fully explicit discrete
parameters.  The moment order and prime cutoff are both `m²`; the richness
threshold is `8*b`, while the two support thresholds are `m²*b` and
`4*m²*b`. -/
theorem finite_large_value
    (A : Set ℕ) (X m b q : ℕ)
    (hm : 2 ≤ m) (hmX : m ^ 2 ≤ X) (hb : q + 2 ≤ b)
    (hwindow : Erdos697.PrimeWindow.reciprocalMass (m ^ 2) X ≤ m)
    (hretain :
      (∑ a ∈ fewRoughFactorsUpTo A X (m ^ 2) (8 * b), (a : ℝ)⁻¹) ≤
        reciprocalMassNat A (X + 1) / 2)
    (hmass : 0 < reciprocalMassNat A (X + 1)) :
    (((m ^ 2 : ℕ) : ℝ) ^ q) * reciprocalMassNat A (X + 1) ≤
      (maxDivisorCountNat A (X ^ (m ^ 2) + 1) : ℝ) := by
  let r : ℕ := m ^ 2
  let y : ℕ := m ^ 2
  let t : ℕ := 8 * b
  let B : ℕ := r * b
  let K : ℕ := 4 * r * b
  let Astar : Finset ℕ := richPrefix A X y t
  let N : ℕ := X ^ r
  let P : Finset ℕ := Erdos697.PrimeWindow.primes y X
  let μ : ℝ := Erdos697.PrimeWindow.reciprocalMass y X
  have hr : 0 < r := by dsimp [r]; positivity
  have hX : 0 < X := by omega
  have hy : 1 < y := by dsimp [y]; nlinarith
  have hpos : ∀ a ∈ Astar, 0 < a := by
    intro a ha
    exact (mem_richPrefix_iff.mp ha).1
  have hle : ∀ a ∈ Astar, a ≤ X := by
    intro a ha
    exact (mem_richPrefix_iff.mp ha).2.1
  have hsub : ∀ a ∈ Astar, a ∈ A := by
    intro a ha
    exact (mem_richPrefix_iff.mp ha).2.2.1
  have hrich : ∀ a ∈ Astar, t ≤ largePrimeDistinctCount a y := by
    intro a ha
    have ha' := mem_richPrefix_iff.mp ha
    rw [largePrimeDistinctCount_eq_card_roughPrimes]
    exact ha'.2.2.2
  have hBK : 2 * B + K ≤ r * t := by
    dsimp [B, K, t]
    nlinarith
  have hsupportSub : representationSupport Astar r N ⊆
      repeatedPrimeExceptionalUpTo y B N ∪ manyPrimeDivisorsUpTo P K N := by
    simpa [N, P] using
      (representationSupport_subset_repeatedPrime_union_manyPrime
        hpos hle hrich hBK)
  have hsupportCardNat : (representationSupport Astar r N).card ≤
      (repeatedPrimeExceptionalUpTo y B N).card +
        (manyPrimeDivisorsUpTo P K N).card := by
    exact (Finset.card_le_card hsupportSub).trans
      (Finset.card_union_le _ _)
  have hsupportCard : ((representationSupport Astar r N).card : ℝ) ≤
      ((repeatedPrimeExceptionalUpTo y B N).card : ℝ) +
        (manyPrimeDivisorsUpTo P K N).card := by
    exact_mod_cast hsupportCardNat
  have hrepeat : ((repeatedPrimeExceptionalUpTo y B N).card : ℝ) ≤
      (N : ℝ) / y ^ B := card_repeatedPrimeExceptionalUpTo_le_div hy
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (Erdos697.PrimeWindow.mem_primes.mp hp).2.2
  have hmanych : ((manyPrimeDivisorsUpTo P K N).card : ℝ) ≤
      (N : ℝ) * (μ ^ K / (K.factorial : ℝ)) := by
    simpa [P, μ, Erdos697.PrimeWindow.reciprocalMass] using
      card_manyPrimeDivisorsUpTo_le hPprime K N
  have hsupportBound : ((representationSupport Astar r N).card : ℝ) ≤
      (N : ℝ) / y ^ B + (N : ℝ) * (μ ^ K / (K.factorial : ℝ)) :=
    hsupportCard.trans (add_le_add hrepeat hmanych)
  have hμ0 : 0 ≤ μ := by
    dsimp [μ, Erdos697.PrimeWindow.reciprocalMass]
    positivity
  have hμm : μ ≤ m := by simpa [μ, y] using hwindow
  have hscale : 2 * ((representationSupport Astar r N).card : ℝ) *
      (2 * (((m ^ 2 : ℕ) : ℝ) ^ q)) ^ r ≤ (N : ℝ) := by
    have := support_scale_bound (N : ℝ)
      ((representationSupport Astar r N).card : ℝ) μ m b q
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hμ0 hμm hm hb
    simpa [r, y, B, K] using this hsupportBound
  have hmassSplit := reciprocalMassNat_succ_eq_rich_add_few A X y t
  have hnonnegFew : 0 ≤
      ∑ a ∈ fewRoughFactorsUpTo A X y t, (a : ℝ)⁻¹ := by positivity
  have hretain' : reciprocalMassNat A (X + 1) ≤
      2 * ∑ a ∈ Astar, (a : ℝ)⁻¹ := by
    have hret : (∑ a ∈ fewRoughFactorsUpTo A X y t, (a : ℝ)⁻¹) ≤
        reciprocalMassNat A (X + 1) / 2 := by
      simpa [y, t] using hretain
    dsimp [Astar]
    rw [hmassSplit]
    nlinarith
  have hstar : 0 < ∑ a ∈ Astar, (a : ℝ)⁻¹ := by
    nlinarith [hmass]
  have hlarge := large_maxDivisorCountNat_of_support_bound
    (A := A) (Astar := Astar) (r := r) (U := X)
    (F := reciprocalMassNat A (X + 1))
    (Z := (((m ^ 2 : ℕ) : ℝ) ^ q)) hr hX hpos hle hsub
    (reciprocalMassNat_nonneg A (X + 1)) hretain' hstar (by positivity) ?_
  · simpa [r, N] using hlarge
  · simpa [r, N] using hscale

end

end

/-! ### Upstream module `ErdosProblems/Erdos444/Regular.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Regular tail points for Erdős Problem 444

The analytic argument needs a point whose future normalized reciprocal mass
does not jump by more than a fixed factor.  This file isolates the underlying
order lemma: a positive, bounded real sequence has a point on every relevant
tail whose value is within a factor two of every later value.
-/

end

/-! ### Upstream module `ErdosProblems/Erdos444/Growth.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Elementary growth bounds for Erdős Problem 444

The reciprocal mass of an arbitrary set is bounded by the full harmonic
sum.  Consequently its logarithm, normalized by `log log x`, is uniformly
bounded on a sufficiently large tail.  This is the only growth input needed
to select regular cutoffs in the divergent-mass argument.
-/

/-- Every reciprocal prefix is bounded by the full harmonic sum, and hence
by `1 + log x`. -/
theorem reciprocalMassNat_le_one_add_log (A : Set ℕ) (x : ℕ) :
    reciprocalMassNat A x ≤ 1 + Real.log (x : ℝ) := by
  classical
  have hsub : (positiveBelowNat x).filter (fun a ↦ a ∈ A) ⊆
      Finset.Icc 1 x := by
    intro a ha
    have ha' := mem_positiveBelowNat_iff.mp (Finset.mem_filter.mp ha).1
    exact Finset.mem_Icc.mpr ⟨ha'.1, ha'.2.le⟩
  calc
    reciprocalMassNat A x
        ≤ ∑ a ∈ Finset.Icc 1 x, (a : ℝ)⁻¹ := by
          unfold reciprocalMassNat
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun a _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg a))
    _ = (harmonic x : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
            Rat.cast_natCast]
    _ ≤ 1 + Real.log (x : ℝ) := harmonic_le_one_add_log x

end

/-! ### Upstream module `ErdosProblems/Erdos444/ScaleBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Base-four scale bounds for Erdős Problem 444

This file packages the elementary eventual comparisons for the finite
large-value argument.  At cutoff `X`, its principal parameter is
`m = Nat.log 4 X`; the moment order and prime cutoff are both `m²`.
-/

open _root_.Filter

/-- The elementary inequality `m² ≤ 4^m`. -/
theorem sq_le_four_pow (m : ℕ) : m ^ 2 ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      cases m with
      | zero => norm_num
      | succ n =>
          have hstep : (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
            have hlin : n + 2 ≤ 2 * (n + 1) := by omega
            calc
              (n + 2) ^ 2 ≤ (2 * (n + 1)) ^ 2 := by gcongr
              _ = 4 * (n + 1) ^ 2 := by ring
          calc
            (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 := hstep
            _ ≤ 4 * 4 ^ (n + 1) := Nat.mul_le_mul_left 4 ih
            _ = 4 ^ (n + 2) := by ring

/-- The base-four logarithmic parameter is eventually at least five. -/
theorem eventually_five_le_baseFourLog :
    ∀ᶠ X : ℕ in atTop, 5 ≤ Nat.log 4 X := by
  filter_upwards [eventually_ge_atTop (4 ^ 5)] with X hX
  have hmono := Nat.log_mono_right (b := 4) hX
  have heq : Nat.log 4 (4 ^ 5) = 5 := Nat.log_pow (by norm_num) 5
  rw [heq] at hmono
  exact hmono

/-- In fact the square of the logarithmic parameter never exceeds `X`
once `X` is positive. -/
theorem baseFourLog_sq_le {X : ℕ} (hX : 0 < X) :
    (Nat.log 4 X) ^ 2 ≤ X := by
  exact (sq_le_four_pow (Nat.log 4 X)).trans
    (Nat.pow_log_le_self 4 hX.ne')

theorem eventually_two_le_baseFourLog :
    ∀ᶠ X : ℕ in atTop, 2 ≤ Nat.log 4 X :=
  eventually_five_le_baseFourLog.mono fun _ h ↦ by omega

theorem eventually_baseFourLog_sq_le :
    ∀ᶠ X : ℕ in atTop, (Nat.log 4 X) ^ 2 ≤ X := by
  filter_upwards [eventually_gt_atTop 0] with X hX
  exact baseFourLog_sq_le hX

/-- The twice-iterated base-four natural logarithm tends to infinity. -/
theorem tendsto_iteratedBaseFourLog_atTop :
    Tendsto (fun X : ℕ ↦ Nat.log 4 (Nat.log 4 X)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro J
  refine ⟨4 ^ (4 ^ J), ?_⟩
  intro X hX
  have houter := Nat.log_mono_right (b := 4) hX
  have hinner : 4 ^ J ≤ Nat.log 4 X := by
    simpa [Nat.log_pow (by norm_num : 1 < 4)] using houter
  have hsecond := Nat.log_mono_right (b := 4) hinner
  simpa [Nat.log_pow (by norm_num : 1 < 4)] using hsecond

theorem tendsto_iteratedBaseFourLog_cast_atTop :
    Tendsto (fun X : ℕ ↦ (Nat.log 4 (Nat.log 4 X) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_iteratedBaseFourLog_atTop

/-- A fixed affine function of the iterated logarithm is eventually at
most the first base-four logarithm. -/
theorem eventually_const_mul_iteratedBaseFourLog_add_le_baseFourLog
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∀ᶠ X : ℕ in atTop,
      C * ((Nat.log 4 (Nat.log 4 X) : ℝ) + 1) + D ≤
        (Nat.log 4 X : ℝ) := by
  let K : ℝ := 2 * C + D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpolyReal := eventually_const_mul_pow_lt_exp K 1
  have hpoly := tendsto_iteratedBaseFourLog_cast_atTop.eventually hpolyReal
  have hjone := tendsto_iteratedBaseFourLog_atTop.eventually
    (eventually_ge_atTop 1)
  filter_upwards [hpoly, hjone] with X hpolyX hj
  let m := Nat.log 4 X
  let j := Nat.log 4 m
  change 1 ≤ j at hj
  have hm0 : m ≠ 0 := by
    intro hm
    have : j = 0 := by simp [j, hm]
    omega
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have htargetK : C * ((j : ℝ) + 1) + D ≤ K * (j : ℝ) := by
    dsimp [K]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hjR),
      mul_nonneg hD (sub_nonneg.mpr hjR)]
  have hexp4 : Real.exp (j : ℝ) ≤ (4 : ℝ) ^ j := by
    rw [show Real.exp (j : ℝ) = (Real.exp 1) ^ j by
      simpa only [mul_one] using Real.exp_nat_mul 1 j]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_three.le.trans (by norm_num)) j
  have hpowm : (4 : ℝ) ^ j ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 4 hm0
  change K * (j : ℝ) ^ 1 < Real.exp (j : ℝ) at hpolyX
  simp only [pow_one] at hpolyX
  change C * ((j : ℝ) + 1) + D ≤ (m : ℝ)
  exact htargetK.trans (hpolyX.le.trans (hexp4.trans hpowm))

/-- The reciprocal mass of the moving prime window `(m²,X]` is eventually
at most `m`. -/
theorem eventually_primeWindowMass_baseFourLog_sq_le :
    ∀ᶠ X : ℕ in atTop,
      Erdos697.PrimeWindow.reciprocalMass ((Nat.log 4 X) ^ 2) X ≤
        (Nat.log 4 X : ℝ) := by
  let C : ℝ := Real.log 4 + Real.log (Real.log 4)
  have hC : 0 ≤ C := by
    have hlog4 : 1 < Real.log (4 : ℝ) := by
      exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).2
        (Real.exp_one_lt_three.trans (by norm_num))
    dsimp [C]
    exact add_nonneg (zero_lt_one.trans hlog4).le
      (Real.log_nonneg hlog4.le)
  have hscale :=
    eventually_const_mul_iteratedBaseFourLog_add_le_baseFourLog C
      Erdos444.PrimeBounds.mertensConstant hC
      Erdos444.PrimeBounds.mertensConstant_nonneg
  filter_upwards [eventually_ge_atTop 9, eventually_baseFourLog_sq_le,
      hscale] with X hX9 hmX hscaleX
  let m := Nat.log 4 X
  have hX2 : 2 ≤ X := by omega
  have hMertens := Erdos444.PrimeBounds.primeWindowMass_le_log_log_add
    hX2 hmX
  have hloglog := log_log_le_baseFourIterate X hX9
  change Erdos697.PrimeWindow.reciprocalMass (m ^ 2) X ≤ (m : ℝ)
  dsimp [C] at hscaleX
  have hsum : Real.log (Real.log (X : ℝ)) +
      Erdos444.PrimeBounds.mertensConstant ≤
        (Real.log 4 + Real.log (Real.log 4)) *
            ((Nat.log 4 (Nat.log 4 X) + 1 : ℕ) : ℝ) +
          Erdos444.PrimeBounds.mertensConstant :=
    by simpa [add_comm] using
      add_le_add_right hloglog Erdos444.PrimeBounds.mertensConstant
  norm_num only [Nat.cast_add, Nat.cast_one] at hsum
  change (Real.log 4 + Real.log (Real.log 4)) *
      ((Nat.log 4 (Nat.log 4 X) : ℝ) + 1) +
        Erdos444.PrimeBounds.mertensConstant ≤ (m : ℝ) at hscaleX
  exact hMertens.trans (hsum.trans hscaleX)

/-- The reciprocal mass at the product cutoff used by the `m²`-nd moment
is eventually bounded by `m⁴`. -/
theorem eventually_reciprocalMassNat_pow_baseFourLog_sq_le_four
    (A : Set ℕ) :
    ∀ᶠ X : ℕ in atTop,
      reciprocalMassNat A
          (X ^ ((Nat.log 4 X) ^ 2) + 1) ≤
        (Nat.log 4 X : ℝ) ^ 4 := by
  filter_upwards [eventually_five_le_baseFourLog,
      eventually_gt_atTop 0] with X hm5 hX
  let m := Nat.log 4 X
  let N := X ^ (m ^ 2)
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm5
  have hm0 : (0 : ℝ) < m := by positivity
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hNposNat : 0 < N := by dsimp [N]; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNposNat
  have hXpowNat : X ≤ 4 ^ (m + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) X).le
  have hXpow : (X : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
    exact_mod_cast hXpowNat
  have hlogX : Real.log (X : ℝ) ≤ 4 * (m : ℝ) := by
    have hfirst : Real.log (X : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * Real.log 4 := by
      calc
        Real.log (X : ℝ) ≤ Real.log ((4 : ℝ) ^ (m + 1)) :=
          Real.log_le_log hXpos hXpow
        _ = ((m + 1 : ℕ) : ℝ) * Real.log 4 := by rw [Real.log_pow]
    have hlog4 : Real.log (4 : ℝ) < 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9]
    norm_num only [Nat.cast_add, Nat.cast_one] at hfirst
    nlinarith
  have hYle : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hNposNat
    linarith
  have hlogY : Real.log ((N + 1 : ℕ) : ℝ) ≤
      Real.log 2 + ((m : ℝ) ^ 2) * Real.log (X : ℝ) := by
    calc
      Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by positivity) hYle
      _ = Real.log 2 + Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
      _ = Real.log 2 + ((m : ℝ) ^ 2) * Real.log (X : ℝ) := by
        dsimp [N]
        norm_num only [Nat.cast_pow]
        rw [Real.log_pow]
        norm_num [Nat.cast_pow]
  have hlogYcoarse : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤
      2 + 4 * (m : ℝ) ^ 3 := by
    have hlog2 : Real.log (2 : ℝ) < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hlogX (sq_nonneg (m : ℝ))
    calc
      1 + Real.log ((N + 1 : ℕ) : ℝ) ≤
          1 + (Real.log 2 + (m : ℝ) ^ 2 * Real.log (X : ℝ)) :=
        by simpa [add_comm, add_left_comm] using add_le_add_right hlogY 1
      _ ≤ 2 + 4 * (m : ℝ) ^ 3 := by
        nlinarith
  have hpoly : 2 + 4 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    have hm3 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by
      nlinarith [pow_pos hm0 3]
    have hfour : (5 : ℝ) * (m : ℝ) ^ 3 ≤
        (m : ℝ) * (m : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hmR (pow_nonneg hm0.le 3)
    calc
      2 + 4 * (m : ℝ) ^ 3 ≤ 5 * (m : ℝ) ^ 3 := by linarith
      _ ≤ (m : ℝ) * (m : ℝ) ^ 3 := hfour
      _ = (m : ℝ) ^ 4 := by ring
  change reciprocalMassNat A (N + 1) ≤ (m : ℝ) ^ 4
  exact (reciprocalMassNat_le_one_add_log A (N + 1)).trans
    (hlogYcoarse.trans hpoly)

end

/-! ### Upstream module `ErdosProblems/Erdos444/HighGrowthScales.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Cofinal high-growth scales for Erdős Problem 444

This file packages the routine asymptotic and algebraic passage from the
finite large-value theorem to tail-unbounded power-normalized ratios.  The
only problem-specific hypothesis left is the existence of cofinally many
cutoffs at which the few-large-prime part has at most half of the reciprocal
mass.  The high-growth branch supplies exactly that retention estimate.
-/

open _root_.Filter

/-- The base-four natural logarithm tends to infinity. -/
theorem tendsto_baseFourLog_atTop :
    Tendsto (fun X : ℕ ↦ Nat.log 4 X) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro J
  refine ⟨4 ^ J, ?_⟩
  intro X hX
  have hmono := Nat.log_mono_right (b := 4) hX
  simpa [Nat.log_pow (by norm_num : 1 < 4)] using hmono

theorem tendsto_baseFourLog_cast_atTop :
    Tendsto (fun X : ℕ ↦ (Nat.log 4 X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_baseFourLog_atTop

/-- Every positive fixed power of the real-cast base-four logarithm tends
to infinity. -/
theorem tendsto_baseFourLog_cast_pow_atTop (d : ℕ) (hd : d ≠ 0) :
    Tendsto (fun X : ℕ ↦ (Nat.log 4 X : ℝ) ^ d) atTop atTop :=
  (tendsto_pow_atTop hd).comp tendsto_baseFourLog_cast_atTop

/-- The exact exponent identity used with moment order `m²` and
`q = 2*k+2`. -/
theorem baseFourScale_power_identity (m k : ℕ) :
    (m : ℝ) ^ 4 * (m : ℝ) ^ (4 * k) =
      (((m ^ 2 : ℕ) : ℝ) ^ (2 * k + 2)) := by
  norm_num only [Nat.cast_pow]
  rw [← pow_add, ← pow_mul]
  congr 1
  omega

/-- Abstract high-growth-scale transfer.

For `q = 2*k+2` and `b = q+2`, suppose the few-large-prime mass is retained
at cofinally many cutoffs.  The remaining hypotheses of `finite_large_value`
hold eventually by `ScaleBounds`.  Its numerator contributes `m^(4*k+4)`,
whereas the reciprocal mass at the product cutoff contributes at most
`m^(4*k)` to the denominator.  The spare factor `m^4` tends to infinity. -/
theorem tailUnbounded_ratioNat_of_cofinal_finite_large_value_retention
    (A : Set ℕ) (k : ℕ)
    (hdiv : tailUnbounded (reciprocalMassNat A))
    (hretain : ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      let m := Nat.log 4 X
      let q := 2 * k + 2
      let b := q + 2
      (∑ a ∈ fewRoughFactorsUpTo A X (m ^ 2) (8 * b), (a : ℝ)⁻¹) ≤
        reciprocalMassNat A (X + 1) / 2) :
    tailUnbounded (ratioNat A k) := by
  intro C Z
  by_cases hC : C < 0
  · exact ⟨Z, le_rfl, hC.trans_le (ratioNat_nonneg A k Z)⟩
  have hC0 : 0 ≤ C := le_of_not_gt hC
  obtain ⟨S, -, hS⟩ := hdiv 1 0
  have hpow : ∀ᶠ X : ℕ in atTop, C < (Nat.log 4 X : ℝ) ^ 4 :=
    (tendsto_baseFourLog_cast_pow_atTop 4 (by norm_num)).eventually_gt_atTop C
  have hevent : ∀ᶠ X : ℕ in atTop,
      2 ≤ Nat.log 4 X ∧
      (Nat.log 4 X) ^ 2 ≤ X ∧
      Erdos697.PrimeWindow.reciprocalMass ((Nat.log 4 X) ^ 2) X ≤
        (Nat.log 4 X : ℝ) ∧
      reciprocalMassNat A (X ^ ((Nat.log 4 X) ^ 2) + 1) ≤
        (Nat.log 4 X : ℝ) ^ 4 ∧
      Z ≤ X ∧ S ≤ X ∧ C < (Nat.log 4 X : ℝ) ^ 4 := by
    filter_upwards [eventually_two_le_baseFourLog,
      eventually_baseFourLog_sq_le,
      eventually_primeWindowMass_baseFourLog_sq_le,
      eventually_reciprocalMassNat_pow_baseFourLog_sq_le_four A,
      eventually_ge_atTop Z, eventually_ge_atTop S, hpow] with X hm hmX hwindow hmassY hZX hSX hCX
    exact ⟨hm, hmX, hwindow, hmassY, hZX, hSX, hCX⟩
  rw [eventually_atTop] at hevent
  obtain ⟨N, hN⟩ := hevent
  obtain ⟨X, hNX, hretained⟩ := hretain N
  have hdata := hN X hNX
  let m := Nat.log 4 X
  let q := 2 * k + 2
  let b := q + 2
  let Y := X ^ (m ^ 2) + 1
  have hm : 2 ≤ m := hdata.1
  have hmX : m ^ 2 ≤ X := hdata.2.1
  have hwindow : Erdos697.PrimeWindow.reciprocalMass (m ^ 2) X ≤ (m : ℝ) :=
    hdata.2.2.1
  have hmassY : reciprocalMassNat A Y ≤ (m : ℝ) ^ 4 := hdata.2.2.2.1
  have hZX : Z ≤ X := hdata.2.2.2.2.1
  have hSX : S ≤ X := hdata.2.2.2.2.2.1
  have hCX : C < (m : ℝ) ^ 4 := hdata.2.2.2.2.2.2
  have hXpos : 0 < X := by nlinarith
  have hXpow : X ≤ X ^ (m ^ 2) := by
    have hexp : 1 ≤ m ^ 2 := by nlinarith
    simpa using Nat.pow_le_pow_right hXpos hexp
  have hXY : X + 1 ≤ Y := Nat.add_le_add_right hXpow 1
  have hFone : 1 ≤ reciprocalMassNat A (X + 1) := by
    exact hS.le.trans ((reciprocalMassNat_mono A) (hSX.trans (Nat.le_succ X)))
  have hFpos : 0 < reciprocalMassNat A (X + 1) := zero_lt_one.trans_le hFone
  have hb : q + 2 ≤ b := le_rfl
  have hlarge : (((m ^ 2 : ℕ) : ℝ) ^ q) * reciprocalMassNat A (X + 1) ≤
      (maxDivisorCountNat A Y : ℝ) := by
    exact finite_large_value A X m b q hm hmX hb hwindow hretained hFpos
  have hmassYpos : 0 < reciprocalMassNat A Y :=
    hFpos.trans_le (reciprocalMassNat_mono A hXY)
  have hdenpos : 0 < reciprocalMassNat A Y ^ k := pow_pos hmassYpos k
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hdenle : reciprocalMassNat A Y ^ k ≤ (m : ℝ) ^ (4 * k) := by
    calc
      reciprocalMassNat A Y ^ k ≤ ((m : ℝ) ^ 4) ^ k :=
        pow_le_pow_left₀ (reciprocalMassNat_nonneg A Y) hmassY k
      _ = (m : ℝ) ^ (4 * k) := by rw [pow_mul]
  have hscale : C * reciprocalMassNat A Y ^ k < ((m ^ 2 : ℕ) : ℝ) ^ q := by
    calc
      C * reciprocalMassNat A Y ^ k ≤ C * (m : ℝ) ^ (4 * k) :=
        mul_le_mul_of_nonneg_left hdenle hC0
      _ < (m : ℝ) ^ 4 * (m : ℝ) ^ (4 * k) :=
        mul_lt_mul_of_pos_right hCX (pow_pos hm0 (4 * k))
      _ = ((m ^ 2 : ℕ) : ℝ) ^ q := by
        exact baseFourScale_power_identity m k
  have hnum : C * reciprocalMassNat A Y ^ k <
      (maxDivisorCountNat A Y : ℝ) := by
    calc
      C * reciprocalMassNat A Y ^ k < ((m ^ 2 : ℕ) : ℝ) ^ q := hscale
      _ ≤ ((m ^ 2 : ℕ) : ℝ) ^ q * reciprocalMassNat A (X + 1) := by
        exact le_mul_of_one_le_right (by positivity) hFone
      _ ≤ (maxDivisorCountNat A Y : ℝ) := hlarge
  refine ⟨Y, hZX.trans (hXpow.trans (Nat.le_succ _)), ?_⟩
  rw [ratioNat]
  exact (lt_div_iff₀ hdenpos).mpr hnum

/-- Failure of the shifted iterated-log bound gives the cofinal retention
hypothesis required by
`tailUnbounded_ratioNat_of_cofinal_finite_large_value_retention`.

The analytic few-factor bound has degree `t+1`, where
`t = 8 * ((2*k+2)+2)`.  Applying failure of the corresponding global bound
with coefficient twice the analytic constant makes the discarded mass at
most half of the full mass. -/
theorem cofinal_finite_large_value_retention_of_not_shifted_bound
    (A : Set ℕ) (k : ℕ)
    (hhigh : ¬ ∃ D : ℝ, 0 ≤ D ∧ ∃ U : ℕ, ∀ X : ℕ, U ≤ X →
      reciprocalMassNat A X ≤
        D * ((Nat.log 4 (Nat.log 4 X) : ℝ) + 1) ^
          (8 * ((2 * k + 2) + 2) + 1)) :
    ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      let m := Nat.log 4 X
      let q := 2 * k + 2
      let b := q + 2
      (∑ a ∈ fewRoughFactorsUpTo A X (m ^ 2) (8 * b), (a : ℝ)⁻¹) ≤
        reciprocalMassNat A (X + 1) / 2 := by
  let q := 2 * k + 2
  let b := q + 2
  let t := 8 * b
  obtain ⟨D, hD, U, hanalytic⟩ :=
    exists_smallPrimeEulerProduct_mul_truncatedPrimePowerExp_le_baseFourPow t
  have hfail : ∀ V : ℕ, ¬ ∀ X : ℕ, V ≤ X →
      reciprocalMassNat A X ≤
        (2 * D) * ((Nat.log 4 (Nat.log 4 X) : ℝ) + 1) ^ (t + 1) := by
    intro V hV
    apply hhigh
    refine ⟨2 * D, mul_nonneg (by norm_num) hD, V, ?_⟩
    simpa [q, b, t, Nat.cast_add, Nat.cast_one] using hV
  intro N
  have hnot := hfail (max N U)
  push Not at hnot
  obtain ⟨X, hX, hmass⟩ := hnot
  have hNX : N ≤ X := (le_max_left N U).trans hX
  have hUX : U ≤ X := (le_max_right N U).trans hX
  refine ⟨X, hNX, ?_⟩
  dsimp only
  have hfew := fewRoughFactorsUpTo_reciprocalMass_le
    A X ((Nat.log 4 X) ^ 2) t
  have han := hanalytic X hUX
  let s : ℝ := ((Nat.log 4 (Nat.log 4 X) + 1 : ℕ) : ℝ)
  have hdiscard :
      (∑ a ∈ fewRoughFactorsUpTo A X ((Nat.log 4 X) ^ 2) t, (a : ℝ)⁻¹) ≤
        D * s ^ (t + 1) := by
    simpa [one_div, s, Nat.cast_add, Nat.cast_one] using hfew.trans han
  have hmass' : 2 * D * s ^ (t + 1) < reciprocalMassNat A X := by
    simpa [s, Nat.cast_add, Nat.cast_one] using hmass
  have hmono : reciprocalMassNat A X ≤ reciprocalMassNat A (X + 1) :=
    reciprocalMassNat_mono A (Nat.le_succ X)
  change (∑ a ∈ fewRoughFactorsUpTo A X ((Nat.log 4 X) ^ 2)
      (8 * ((2 * k + 2) + 2)), (a : ℝ)⁻¹) ≤
    reciprocalMassNat A (X + 1) / 2
  dsimp [q, b, t] at hdiscard hmass' s ⊢
  exact hdiscard.trans (by linarith)

/-- High-growth branch in its final convenient form: failure of the one
fixed shifted iterated-log bound needed for moment order `2*k+2` implies
tail-unbounded ratios. -/
theorem tailUnbounded_ratioNat_of_not_shifted_iteratedLog_bound
    (A : Set ℕ) (k : ℕ)
    (hdiv : tailUnbounded (reciprocalMassNat A))
    (hhigh : ¬ ∃ D : ℝ, 0 ≤ D ∧ ∃ U : ℕ, ∀ X : ℕ, U ≤ X →
      reciprocalMassNat A X ≤
        D * ((Nat.log 4 (Nat.log 4 X) : ℝ) + 1) ^
          (8 * ((2 * k + 2) + 2) + 1)) :
    tailUnbounded (ratioNat A k) :=
  tailUnbounded_ratioNat_of_cofinal_finite_large_value_retention A k hdiv
    (cofinal_finite_large_value_retention_of_not_shifted_bound A k hhigh)

end

/-! ### Upstream module `ErdosProblems/Erdos444/Sparse.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Prefix products for Erdős Problem 444

This file records the elementary part of a possible sparse-set argument.
The reciprocal mass of a prefix is at most its cardinality, and all members
of a finite prefix divide the product of that prefix.  Thus a divergent
reciprocal mass forces arbitrarily large prefix cardinalities, and those
cardinalities give lower bounds for the maximal divisor count at the
corresponding product cutoffs.

The final comparison deliberately evaluates the reciprocal mass at the
product cutoff.  Controlling that later mass is the genuinely additional
input required to turn this elementary construction into the full divergent
case of Problem 444.
-/

/-- The positive members of `A` below a natural cutoff. -/
noncomputable def prefixMembersNat (A : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (positiveBelowNat x).filter fun a ↦ a ∈ A

/-- The number of positive members of `A` below a natural cutoff. -/
noncomputable def prefixCardNat (A : Set ℕ) (x : ℕ) : ℕ :=
  (prefixMembersNat A x).card

/-- The product of the positive members of `A` below a natural cutoff. -/
noncomputable def prefixProductNat (A : Set ℕ) (x : ℕ) : ℕ :=
  ∏ a ∈ prefixMembersNat A x, a

@[simp]
theorem mem_prefixMembersNat_iff {A : Set ℕ} {x a : ℕ} :
    a ∈ prefixMembersNat A x ↔ 1 ≤ a ∧ a < x ∧ a ∈ A := by
  classical
  simp [prefixMembersNat, and_assoc]

/-- For the monotone reciprocal-mass sequence, ordinary unboundedness above
already implies unboundedness on every tail. -/
theorem tailUnbounded_reciprocalMassNat_of_unbounded
    (A : Set ℕ) (hA : ∀ C : ℝ, ∃ x : ℕ, C < reciprocalMassNat A x) :
    tailUnbounded (reciprocalMassNat A) := by
  intro C X
  obtain ⟨y, hy⟩ := hA C
  refine ⟨max X y, le_max_left _ _, hy.trans_le ?_⟩
  exact reciprocalMassNat_mono A (le_max_right X y)

/-- A prefix product is nonzero because every factor in the prefix is
positive. -/
theorem prefixProductNat_ne_zero (A : Set ℕ) (x : ℕ) :
    prefixProductNat A x ≠ 0 := by
  classical
  unfold prefixProductNat
  exact Finset.prod_ne_zero_iff.mpr fun a ha ↦ by
    exact Nat.ne_of_gt (mem_prefixMembersNat_iff.mp ha).1

/-- Every prefix member divides the prefix product, so the prefix cardinality
is a lower bound for the maximal divisor count at any cutoff past that
product.  The `max` makes the resulting cutoff lie beyond an arbitrary `X`. -/
theorem prefixCardNat_le_maxDivisorCountNat_productCutoff
    (A : Set ℕ) (y X : ℕ) :
    prefixCardNat A y ≤
      maxDivisorCountNat A (max X (prefixProductNat A y + 1)) := by
  classical
  let S := prefixMembersNat A y
  let p := prefixProductNat A y
  have hS : ∀ a ∈ S, a ∈ A ∧ a ≠ 0 := by
    intro a ha
    have ha' := mem_prefixMembersNat_iff.mp ha
    exact ⟨ha'.2.2, Nat.ne_of_gt ha'.1⟩
  have hp : 0 < p := Nat.pos_of_ne_zero (prefixProductNat_ne_zero A y)
  have hproduct : (∏ a ∈ S, a) = p := by
    rfl
  have hcut : p < max X (p + 1) :=
    (Nat.lt_succ_self p).trans_le (le_max_right X (p + 1))
  change S.card ≤ maxDivisorCountNat A (max X (p + 1))
  exact (card_le_divisorCount_prod A S hS).trans
    (hproduct ▸ divisorCount_le_maxDivisorCountNat hp hcut)

/-- Quantitative real-valued form of the prefix-product lower bound. -/
theorem prefixProduct_weight_le_ratioNat
    (A : Set ℕ) (k y X : ℕ) :
    (prefixCardNat A y : ℝ) /
        reciprocalMassNat A (max X (prefixProductNat A y + 1)) ^ k ≤
      ratioNat A k (max X (prefixProductNat A y + 1)) := by
  unfold ratioNat
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast prefixCardNat_le_maxDivisorCountNat_productCutoff A y X)
    (pow_nonneg (reciprocalMassNat_nonneg A _) k)

/-! ## A base-four density consequence of divergent reciprocal mass -/

/-- Members of `A` in the base-four shell `[4^j, 4^(j+1))`. -/
noncomputable def fourShellNat (A : Set ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (4 ^ j) (4 ^ (j + 1))).filter fun a ↦ a ∈ A

/-- Reciprocal mass in one base-four shell. -/
noncomputable def fourShellMassNat (A : Set ℕ) (j : ℕ) : ℝ :=
  ∑ a ∈ fourShellNat A j, (a : ℝ)⁻¹

@[simp]
theorem mem_fourShellNat_iff {A : Set ℕ} {j a : ℕ} :
    a ∈ fourShellNat A j ↔ 4 ^ j ≤ a ∧ a < 4 ^ (j + 1) ∧ a ∈ A := by
  classical
  simp [fourShellNat, and_assoc]

private theorem fourShell_pairwiseDisjoint (A : Set ℕ) (J : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range J)) (fourShellNat A) := by
  classical
  intro i hi j hj hij
  change Disjoint (fourShellNat A i) (fourShellNat A j)
  rw [Finset.disjoint_left]
  intro a hai haj
  have hi' := mem_fourShellNat_iff.mp hai
  have hj' := mem_fourShellNat_iff.mp haj
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · have hp : 4 ^ (i + 1) ≤ 4 ^ j := by
      exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_iff.mpr hijlt)
    exact (not_le_of_gt hi'.2.1) (hp.trans hj'.1)
  · have hp : 4 ^ (j + 1) ≤ 4 ^ i := by
      exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_iff.mpr hjilt)
    exact (not_le_of_gt hj'.2.1) (hp.trans hi'.1)

private theorem prefixMembersNat_four_pow_eq_biUnion (A : Set ℕ) (J : ℕ) :
    prefixMembersNat A (4 ^ J) =
      (Finset.range J).biUnion (fourShellNat A) := by
  classical
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · intro ha
    have ha' := mem_prefixMembersNat_iff.mp ha
    let j := Nat.log 4 a
    have ha0 : a ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ha'.1)
    have hjJ : j < J := Nat.log_lt_of_lt_pow ha0 ha'.2.1
    have hlow : 4 ^ j ≤ a := Nat.pow_log_le_self 4 ha0
    have hupp : a < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
    exact ⟨j, hjJ, mem_fourShellNat_iff.mpr ⟨hlow, hupp, ha'.2.2⟩⟩
  · rintro ⟨j, hjJ, ha⟩
    have ha' := mem_fourShellNat_iff.mp ha
    have hpow : 4 ^ (j + 1) ≤ 4 ^ J :=
      Nat.pow_le_pow_right (by norm_num) hjJ
    exact mem_prefixMembersNat_iff.mpr
      ⟨(Nat.one_le_pow j 4 (by norm_num)).trans ha'.1,
        ha'.2.1.trans_le hpow, ha'.2.2⟩

/-- A prefix ending at a power of four is the disjoint sum of its base-four
shells. -/
theorem reciprocalMassNat_four_pow_eq_sum_shells (A : Set ℕ) (J : ℕ) :
    reciprocalMassNat A (4 ^ J) =
      ∑ j ∈ Finset.range J, fourShellMassNat A j := by
  classical
  unfold reciprocalMassNat fourShellMassNat
  change (∑ a ∈ prefixMembersNat A (4 ^ J), (a : ℝ)⁻¹) = _
  rw [prefixMembersNat_four_pow_eq_biUnion A J]
  exact Finset.sum_biUnion (fourShell_pairwiseDisjoint A J)

/-- Under the density bound at the next base-four endpoint, one shell has
mass at most twice the corresponding geometric-series term. -/
theorem fourShellMassNat_le_geometric
    (A : Set ℕ) (j : ℕ)
    (hcard : prefixCardNat A (4 ^ (j + 1)) ≤ 2 ^ (j + 1)) :
    fourShellMassNat A j ≤ 2 * ((1 : ℝ) / 2) ^ j := by
  classical
  have hterm : ∀ a ∈ fourShellNat A j, (a : ℝ)⁻¹ ≤ ((4 ^ j : ℕ) : ℝ)⁻¹ := by
    intro a ha
    have ha' := mem_fourShellNat_iff.mp ha
    exact inv_anti₀ (by positivity) (by exact_mod_cast ha'.1)
  have hcardShell : (fourShellNat A j).card ≤ prefixCardNat A (4 ^ (j + 1)) := by
    apply Finset.card_le_card
    intro a ha
    exact mem_prefixMembersNat_iff.mpr
      ⟨(Nat.one_le_pow j 4 (by norm_num)).trans
          (mem_fourShellNat_iff.mp ha).1,
        (mem_fourShellNat_iff.mp ha).2.1, (mem_fourShellNat_iff.mp ha).2.2⟩
  calc
    fourShellMassNat A j
        ≤ ∑ _a ∈ fourShellNat A j, ((4 ^ j : ℕ) : ℝ)⁻¹ := by
          unfold fourShellMassNat
          exact Finset.sum_le_sum hterm
    _ = ((fourShellNat A j).card : ℝ) / (4 : ℝ) ^ j := by
      simp [div_eq_mul_inv]
    _ ≤ (2 ^ (j + 1) : ℕ) / (4 : ℝ) ^ j := by
      gcongr
      exact_mod_cast hcardShell.trans hcard
    _ = 2 * ((1 : ℝ) / 2) ^ j := by
      norm_num only [Nat.cast_pow, Nat.cast_ofNat]
      rw [show (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j by
        rw [← mul_pow]
        norm_num, pow_succ, div_pow]
      field_simp [pow_ne_zero]
      simp

/-- If every sufficiently late base-four prefix had cardinality at most
`2^j`, the reciprocal masses would be uniformly bounded.  Hence divergent
reciprocal mass forces base-four prefixes exceeding that square-root scale
at arbitrarily large exponents. -/
theorem arbitrarily_large_prefixCardNat_four_pow_gt_two_pow
    (A : Set ℕ) (hdiv : tailUnbounded (reciprocalMassNat A)) :
    ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ 2 ^ j < prefixCardNat A (4 ^ j) := by
  intro J
  by_contra hcontra
  push Not at hcontra
  have hbound : ∀ x : ℕ,
      reciprocalMassNat A x ≤ reciprocalMassNat A (4 ^ J) + 4 := by
    intro x
    let L := max J (Nat.log 4 x + 1)
    have hJL : J ≤ L := le_max_left _ _
    have hxpow : x ≤ 4 ^ L := by
      exact (Nat.lt_pow_succ_log_self (by norm_num) x).le.trans
        (Nat.pow_le_pow_right (by norm_num) (le_max_right J (Nat.log 4 x + 1)))
    have hmono : reciprocalMassNat A x ≤ reciprocalMassNat A (4 ^ L) :=
      reciprocalMassNat_mono A hxpow
    rw [reciprocalMassNat_four_pow_eq_sum_shells A L] at hmono
    rw [reciprocalMassNat_four_pow_eq_sum_shells A J]
    have hsplit :
        ∑ j ∈ Finset.range L, fourShellMassNat A j =
          (∑ j ∈ Finset.range J, fourShellMassNat A j) +
            ∑ j ∈ Finset.Ico J L, fourShellMassNat A j := by
      exact (Finset.sum_range_add_sum_Ico (fourShellMassNat A) hJL).symm
    rw [hsplit] at hmono
    refine hmono.trans ?_
    gcongr
    calc
      (∑ j ∈ Finset.Ico J L, fourShellMassNat A j)
          ≤ ∑ j ∈ Finset.Ico J L, 2 * ((1 : ℝ) / 2) ^ j := by
            apply Finset.sum_le_sum
            intro j hj
            apply fourShellMassNat_le_geometric
            exact hcontra (j + 1) (by
              have hj' := Finset.mem_Ico.mp hj
              omega)
      _ ≤ ∑ j ∈ Finset.range L, 2 * ((1 : ℝ) / 2) ^ j := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj
              exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
            · intro j hj hjnot
              positivity
      _ = 2 * ∑ j ∈ Finset.range L, ((1 : ℝ) / 2) ^ j := by
            rw [Finset.mul_sum]
      _ ≤ 2 * 2 := by
            gcongr
            exact sum_geometric_two_le L
      _ = 4 := by norm_num
  obtain ⟨x, -, hx⟩ := hdiv (reciprocalMassNat A (4 ^ J) + 4) 0
  exact (not_le_of_gt hx) (hbound x)

/-! ## Prefix products at a base-four density spike -/

theorem prefixCardNat_le_cutoff (A : Set ℕ) (y : ℕ) :
    prefixCardNat A y ≤ y := by
  classical
  calc
    prefixCardNat A y ≤ (positiveBelowNat y).card := by
      unfold prefixCardNat prefixMembersNat
      exact Finset.card_filter_le _ _
    _ ≤ y := by
      simp [positiveBelowNat]

theorem prefixProductNat_le_pow_card (A : Set ℕ) (y : ℕ) :
    prefixProductNat A y ≤ y ^ prefixCardNat A y := by
  classical
  unfold prefixProductNat prefixCardNat
  calc
    (∏ a ∈ prefixMembersNat A y, a)
        ≤ ∏ _a ∈ prefixMembersNat A y, y := by
          apply Finset.prod_le_prod
          · intro a ha
            exact Nat.zero_le a
          · intro a ha
            exact (mem_prefixMembersNat_iff.mp ha).2.1.le
    _ = y ^ (prefixMembersNat A y).card := by simp

/-- A deliberately coarse tower bound for a prefix-product cutoff.  Its
double base-four logarithm is nevertheless only linear in `j`. -/
theorem prefixProductCutoff_le_four_tower
    (A : Set ℕ) {j X : ℕ} (hj : 1 ≤ j) (hX : X ≤ 4 ^ j) :
    max X (prefixProductNat A (4 ^ j) + 1) ≤ 4 ^ (4 ^ (2 * j + 2)) := by
  let m := prefixCardNat A (4 ^ j)
  let p := prefixProductNat A (4 ^ j)
  have hm : m ≤ 4 ^ j := prefixCardNat_le_cutoff A (4 ^ j)
  have hp₁ : p ≤ (4 ^ j) ^ m := prefixProductNat_le_pow_card A (4 ^ j)
  have hp₂ : (4 ^ j) ^ m ≤ (4 ^ j) ^ (4 ^ j) :=
    Nat.pow_le_pow_right (by positivity) hm
  have hrewrite : (4 ^ j) ^ (4 ^ j) = 4 ^ (j * 4 ^ j) := by
    rw [← pow_mul]
  have hp : p ≤ 4 ^ (j * 4 ^ j) := hp₁.trans (hp₂.trans_eq hrewrite)
  have hpowpos : 1 ≤ 4 ^ (j * 4 ^ j) := Nat.one_le_pow _ _ (by norm_num)
  have hpadd : p + 1 ≤ 4 ^ (j * 4 ^ j + 1) := by
    rw [pow_succ]
    omega
  have hjpow : j ≤ 4 ^ j :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have hexp : j * 4 ^ j + 1 ≤ 4 ^ (2 * j + 2) := by
    have hmul : j * 4 ^ j ≤ 4 ^ (2 * j) := by
      calc
        j * 4 ^ j ≤ 4 ^ j * 4 ^ j := Nat.mul_le_mul_right _ hjpow
        _ = 4 ^ (2 * j) := by rw [← pow_add]; congr 1; omega
    have hstep : 4 ^ (2 * j) + 1 ≤ 4 ^ (2 * j + 2) := by
      have hone : 1 ≤ 4 ^ (2 * j) := Nat.one_le_pow _ _ (by norm_num)
      rw [show 2 * j + 2 = (2 * j) + 2 by omega, pow_add]
      norm_num
    exact (Nat.add_le_add_right hmul 1).trans hstep
  have hpTower : p + 1 ≤ 4 ^ (4 ^ (2 * j + 2)) :=
    hpadd.trans (Nat.pow_le_pow_right (by norm_num) hexp)
  have hXTower : X ≤ 4 ^ (4 ^ (2 * j + 2)) := by
    refine hX.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact hjpow.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact max_le hXTower hpTower

theorem iteratedLog_four_prefixProductCutoff_le
    (A : Set ℕ) {j X : ℕ} (hj : 1 ≤ j) (hX : X ≤ 4 ^ j) :
    Nat.log 4 (Nat.log 4 (max X (prefixProductNat A (4 ^ j) + 1))) ≤
      2 * j + 2 := by
  have h := prefixProductCutoff_le_four_tower A hj hX
  calc
    Nat.log 4 (Nat.log 4 (max X (prefixProductNat A (4 ^ j) + 1)))
        ≤ Nat.log 4 (Nat.log 4 (4 ^ (4 ^ (2 * j + 2)))) :=
      Nat.log_monotone (Nat.log_monotone h)
    _ = 2 * j + 2 := by simp [Nat.log_pow (by norm_num : 1 < 4)]

/-- An exponential eventually dominates any fixed power of the affine
function `2*j+2`, including after multiplication by a fixed constant. -/
theorem eventually_const_mul_two_mul_add_pow_lt_two_pow (C : ℝ) (d : ℕ) :
    ∀ᶠ j : ℕ in (Filter.atTop : Filter ℕ),
      C * (2 * (j : ℝ) + 2) ^ d < (2 : ℝ) ^ j := by
  by_cases hC : C ≤ 0
  · filter_upwards [] with j
    exact (mul_nonpos_of_nonpos_of_nonneg hC (pow_nonneg (by positivity) d)).trans_lt
      (pow_pos (by norm_num) j)
  have hCpos : 0 < C := lt_of_not_ge hC
  let ε : ℝ := 1 / (C * 2 ^ (d + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).eventually
      (gt_mem_nhds hε))
  filter_upwards [Filter.eventually_ge_atTop N] with j hjN
  have hsmall := hN (j + 1) (hjN.trans (Nat.le_succ j))
  have hdenpos : 0 < (2 : ℝ) ^ (j + 1) := pow_pos (by norm_num) _
  have hsmall' : ((j + 1 : ℕ) : ℝ) ^ d < ε * 2 ^ (j + 1) :=
    (div_lt_iff₀ hdenpos).mp hsmall
  have hmul := mul_lt_mul_of_pos_left hsmall'
    (mul_pos hCpos (pow_pos (by norm_num : (0 : ℝ) < 2) d))
  dsimp [ε] at hmul
  norm_num only [Nat.cast_add, Nat.cast_one] at hmul ⊢
  rw [show 2 * (j : ℝ) + 2 = 2 * ((j : ℝ) + 1) by ring, mul_pow]
  rw [pow_succ] at hmul
  field_simp [hCpos.ne', pow_ne_zero] at hmul
  rw [show (2 : ℝ) ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ]] at hmul
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j,
    pow_pos (by norm_num : (0 : ℝ) < 2) d]

/-- Constant-factor and shifted version of the low-growth branch.

This is the form naturally produced by an asymptotic dichotomy: an arbitrary
nonnegative constant multiplies a fixed power of `log log + 1`. -/
theorem tailUnbounded_ratioNat_of_shifted_iteratedLog_growth
    (A : Set ℕ) (k M : ℕ) (D : ℝ) (U : ℕ) (hD : 0 ≤ D)
    (hdiv : tailUnbounded (reciprocalMassNat A))
    (hgrowth : ∀ u : ℕ, U ≤ u → reciprocalMassNat A u ≤
      D * ((Nat.log 4 (Nat.log 4 u) : ℝ) + 1) ^ M) :
    tailUnbounded (ratioNat A k) := by
  intro C X
  by_cases hC : C < 0
  · exact ⟨X, le_rfl, hC.trans_le (ratioNat_nonneg A k X)⟩
  have hC0 : 0 ≤ C := le_of_not_gt hC
  let d := M * k
  let E := C * D ^ k * 2 ^ d
  have hdomEventually := eventually_const_mul_two_mul_add_pow_lt_two_pow E d
  rw [Filter.eventually_atTop] at hdomEventually
  obtain ⟨Jdom, hdom⟩ := hdomEventually
  let X₀ := max X U
  let J₀ := max 1 (max Jdom (Nat.log 4 X₀ + 1))
  obtain ⟨j, hJj, hjcard⟩ :=
    arbitrarily_large_prefixCardNat_four_pow_gt_two_pow A hdiv J₀
  have hj : 1 ≤ j := (le_max_left 1 (max Jdom (Nat.log 4 X₀ + 1))).trans hJj
  have hJdomj : Jdom ≤ j :=
    (le_max_left Jdom (Nat.log 4 X₀ + 1)).trans
      ((le_max_right 1 (max Jdom (Nat.log 4 X₀ + 1))).trans hJj)
  have hlogXj : Nat.log 4 X₀ + 1 ≤ j :=
    (le_max_right Jdom (Nat.log 4 X₀ + 1)).trans
      ((le_max_right 1 (max Jdom (Nat.log 4 X₀ + 1))).trans hJj)
  have hX₀pow : X₀ ≤ 4 ^ j := by
    exact (Nat.lt_pow_succ_log_self (by norm_num) X₀).le.trans
      (Nat.pow_le_pow_right (by norm_num) hlogXj)
  let x := max X₀ (prefixProductNat A (4 ^ j) + 1)
  refine ⟨x, (le_max_left X U).trans (le_max_left X₀ _), ?_⟩
  have hUx : U ≤ x := (le_max_right X U).trans (le_max_left X₀ _)
  have hlog : Nat.log 4 (Nat.log 4 x) ≤ 2 * j + 2 :=
    iteratedLog_four_prefixProductCutoff_le A hj hX₀pow
  have hmass : reciprocalMassNat A x ≤ D * (2 * (j : ℝ) + 3) ^ M := by
    calc
      reciprocalMassNat A x ≤
          D * ((Nat.log 4 (Nat.log 4 x) : ℝ) + 1) ^ M := hgrowth x hUx
      _ ≤ D * (((2 * j + 2 : ℕ) : ℝ) + 1) ^ M := by
        gcongr
      _ = D * (2 * (j : ℝ) + 3) ^ M := by
        congr 2
        norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
  have hmassPow : reciprocalMassNat A x ^ k ≤
      D ^ k * 2 ^ d * (2 * (j : ℝ) + 2) ^ d := by
    have haffine : 2 * (j : ℝ) + 3 ≤ 2 * (2 * (j : ℝ) + 2) := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    calc
      reciprocalMassNat A x ^ k
          ≤ (D * (2 * (j : ℝ) + 3) ^ M) ^ k :=
        pow_le_pow_left₀ (reciprocalMassNat_nonneg A x) hmass k
      _ = D ^ k * (2 * (j : ℝ) + 3) ^ d := by
        simp only [mul_pow, d, pow_mul]
      _ ≤ D ^ k * (2 * (2 * (j : ℝ) + 2)) ^ d := by
        gcongr
      _ = D ^ k * 2 ^ d * (2 * (j : ℝ) + 2) ^ d := by
        rw [mul_pow]
        ring
  have hdomj : E * (2 * (j : ℝ) + 2) ^ d < (2 : ℝ) ^ j := hdom j hJdomj
  have hscaledDom :
      C * (D ^ k * 2 ^ d * (2 * (j : ℝ) + 2) ^ d) < (2 : ℝ) ^ j := by
    simpa [E, mul_assoc] using hdomj
  have hcardReal : (2 : ℝ) ^ j < prefixCardNat A (4 ^ j) := by
    exact_mod_cast hjcard
  have hcardpos : 0 < prefixCardNat A (4 ^ j) :=
    (Nat.pow_pos (by norm_num : 0 < 2)).trans hjcard
  have hmasspos : 0 < reciprocalMassNat A x := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcardpos
    have ha' := mem_prefixMembersNat_iff.mp ha
    have hp : 0 < prefixProductNat A (4 ^ j) :=
      Nat.pos_of_ne_zero (prefixProductNat_ne_zero A (4 ^ j))
    have hadiv : a ∣ prefixProductNat A (4 ^ j) := by
      unfold prefixProductNat
      exact Finset.dvd_prod_of_mem id ha
    have hap : a ≤ prefixProductNat A (4 ^ j) := Nat.le_of_dvd hp hadiv
    have hax : a < x := hap.trans_lt <|
      (Nat.lt_succ_self _).trans_le (le_max_right X₀ _)
    exact reciprocalMassNat_pos_of_mem ha'.2.2 (lt_of_lt_of_le Nat.zero_lt_one ha'.1) hax
  have hdenpos : 0 < reciprocalMassNat A x ^ k := pow_pos hmasspos k
  have hnumerator : C * reciprocalMassNat A x ^ k <
      (prefixCardNat A (4 ^ j) : ℝ) :=
    (mul_le_mul_of_nonneg_left hmassPow hC0).trans_lt
      (hscaledDom.trans hcardReal)
  have hweight : C < (prefixCardNat A (4 ^ j) : ℝ) /
      reciprocalMassNat A x ^ k := (lt_div_iff₀ hdenpos).mpr hnumerator
  exact hweight.trans_le (prefixProduct_weight_le_ratioNat A k (4 ^ j) X₀)

/-- Existential wrapper for the constant-factor shifted low-growth branch. -/
theorem tailUnbounded_ratioNat_of_exists_shifted_iteratedLog_growth
    (A : Set ℕ) (k M : ℕ)
    (hdiv : tailUnbounded (reciprocalMassNat A))
    (hgrowth : ∃ D : ℝ, 0 ≤ D ∧ ∃ U : ℕ, ∀ u : ℕ, U ≤ u →
      reciprocalMassNat A u ≤
        D * ((Nat.log 4 (Nat.log 4 u) : ℝ) + 1) ^ M) :
    tailUnbounded (ratioNat A k) := by
  obtain ⟨D, hD, U, hU⟩ := hgrowth
  exact tailUnbounded_ratioNat_of_shifted_iteratedLog_growth A k M D U hD hdiv hU

end

/-! ### Upstream module `ErdosProblems/Erdos444/Divergent.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Completion of the natural-cutoff proof of Erdős Problem 444

The unbounded reciprocal-mass case is split according to whether the mass is
eventually bounded by a fixed polynomial in the twice-iterated base-four
logarithm.  `Sparse` handles the low branch and `HighGrowth` handles its
negation.  The bounded-mass branch is the elementary finite-product argument.
-/

noncomputable section

/-- An unbounded reciprocal mass forces the required quotient to be unbounded
on every natural tail. -/
theorem tailUnbounded_ratioNat_of_reciprocalMass_tailUnbounded
    (A : Set ℕ) (k : ℕ)
    (hdiv : tailUnbounded (reciprocalMassNat A)) :
    tailUnbounded (ratioNat A k) := by
  let M : ℕ := 8 * ((2 * k + 2) + 2) + 1
  by_cases hlow : ∃ D : ℝ, 0 ≤ D ∧ ∃ U : ℕ, ∀ X : ℕ, U ≤ X →
      reciprocalMassNat A X ≤
        D * ((Nat.log 4 (Nat.log 4 X) : ℝ) + 1) ^ M
  · exact tailUnbounded_ratioNat_of_exists_shifted_iteratedLog_growth
      A k M hdiv hlow
  · exact tailUnbounded_ratioNat_of_not_shifted_iteratedLog_bound
      A k hdiv (by simpa [M] using hlow)

/-- The exact natural-cutoff quotient is tail-unbounded for every infinite
set, whether or not its reciprocal series converges. -/
theorem tailUnbounded_ratioNat_of_infinite
    (A : Set ℕ) (hA : A.Infinite) (k : ℕ) :
    tailUnbounded (ratioNat A k) := by
  by_cases hbounded : ∃ B : ℝ, ∀ x : ℕ, reciprocalMassNat A x ≤ B
  · obtain ⟨B, hB⟩ := hbounded
    exact tailUnbounded_ratioNat_of_reciprocalMass_bounded A hA k B hB
  · have hunbounded : ∀ C : ℝ, ∃ x : ℕ, C < reciprocalMassNat A x := by
      intro C
      by_contra hnone
      apply hbounded
      refine ⟨C, ?_⟩
      intro x
      exact le_of_not_gt fun hx ↦ hnone ⟨x, hx⟩
    exact tailUnbounded_ratioNat_of_reciprocalMass_tailUnbounded A k
      (tailUnbounded_reciprocalMassNat_of_unbounded A hunbounded)

/-- Transfer tail-unboundedness from integral to real cutoffs. -/
theorem tailUnbounded_ratio_of_infinite
    (A : Set ℕ) (hA : A.Infinite) (k : ℕ) :
    tailUnbounded (ratio A k) := by
  have hnat := tailUnbounded_ratioNat_of_infinite A hA k
  intro C X
  obtain ⟨N, hXN⟩ := exists_nat_ge X
  obtain ⟨n, hNn, hn⟩ := hnat C N
  refine ⟨(n : ℝ), hXN.trans ?_, ?_⟩
  · exact_mod_cast hNn
  · simpa using hn

end

end

/-! ### Upstream module `ErdosProblems/Erdos444.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 444.
https://www.erdosproblems.com/forum/thread/444

Informal authors:
- Paul Erdős
- András Sárközy

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos444.md
-/

/-!
# Erdős Problem 444

For an infinite set `A ⊆ ℕ`, let `d_A(n)` count the positive elements of
`A` dividing `n`.  This file proves that for every natural exponent `k`,

`limsup (max_{1 ≤ n < x} d_A(n)) / (∑_{a ∈ A, 1 ≤ a < x} 1/a)^k = ∞`.

The half-open real cutoff is represented literally by `positiveBelow`; the
limsup takes values in `EReal`, so equality to `⊤` is the exact formal
meaning of infinity.  A detailed mathematical proof and Leanization guide are
in `tex/444.tex`.
-/

open _root_.Filter _root_.Set

/-- The answer to Erdős Problem 444 is yes. -/
theorem erdos_444 :
    ∀ (A : Set ℕ), A.Infinite → ∀ k : ℕ,
      atTop.limsup (fun x : ℝ ↦ (ratio A k x : EReal)) = ⊤ := by
  refine Iff.mp ?_ trivial
  constructor
  · intro _ A hA k
    exact limsup_coe_eq_top_of_tailUnbounded (ratio A k)
      (tailUnbounded_ratio_of_infinite A hA k)
  · intro _
    trivial

end

#print axioms erdos_444
-- 'Erdos444.erdos_444' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos444
