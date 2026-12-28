import Mathlib
set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false

namespace Erdos851

/-
# Erdős Problem 851

Let $\epsilon>0$. Is there some $r\ll_\epsilon 1$ such that the density of integers of the form
$2^k+n$, where $k\geq 0$ and $n$ has at most $r$ prime divisors, is at least $1-\epsilon$?

The answer is **yes**: `erdos_851` shows that for every $0 < \epsilon < 1$ there is an $r$ such that
these integers have lower density at least $1 - \epsilon$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos851.lean`), with Codex and GPT-5.6
Sol as formal authors; the 69 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_851` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos851/RosserCore.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

section

open _root_.List

/-- Every possible next element of a list, paired with the suffix strictly
after it.  For `[p₁, p₂, p₃]` this is
`[(p₁,[p₂,p₃]), (p₂,[p₃]), (p₃,[])]`. -/
def buchstabChildren {α : Type*} : List α → List (α × List α)
  | [] => []
  | p :: ps => (p, ps) :: buchstabChildren ps

@[simp]
theorem buchstabChildren_nil {α : Type*} :
    buchstabChildren ([] : List α) = [] := rfl

@[simp]
theorem buchstabChildren_cons {α : Type*} (p : α) (ps : List α) :
    buchstabChildren (p :: ps) = (p, ps) :: buchstabChildren ps := rfl

/-- A child suffix is strictly shorter than its parent list. -/
theorem length_snd_lt_of_mem_buchstabChildren {α : Type*}
    {l : List α} {q : α × List α} (hq : q ∈ buchstabChildren l) :
    q.2.length < l.length := by
  induction l with
  | nil => simp at hq
  | cons p ps ih =>
      simp only [buchstabChildren_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp
      · exact (ih hq).trans (Nat.lt_succ_self _)

/-- The Euler product over an ordered finite list. -/
def buchstabProduct {α : Type*} (x : α → ℝ) (l : List α) : ℝ :=
  (l.map fun p => 1 - x p).prod

/-- Exact finite Buchstab identity for an Euler product. -/
theorem buchstabProduct_eq_one_sub_sum {α : Type*}
    (x : α → ℝ) (l : List α) :
    buchstabProduct x l =
      1 - ((buchstabChildren l).map fun q =>
        x q.1 * buchstabProduct x q.2).sum := by
  induction l with
  | nil => simp [buchstabProduct]
  | cons p ps ih =>
      simp only [buchstabProduct, List.map_cons, List.prod_cons,
        buchstabChildren_cons, List.sum_cons]
      change (1 - x p) * buchstabProduct x ps =
        1 - (x p * buchstabProduct x ps +
          ((buchstabChildren ps).map fun q =>
            x q.1 * buchstabProduct x q.2).sum)
      rw [ih]
      ring

mutual

  /-- Upper Rosser--Buchstab evaluator with structural fuel.  The stopping
  predicate is tested only at upper nodes; its argument is the complete
  selected prefix, in descending order. -/
  def rosserUpperEval {α : Type*} (stop : List α → Bool) (x : α → ℝ) :
      ℕ → List α → List α → ℝ
    | 0, _selected, _remaining => 1
    | fuel + 1, selected, remaining =>
        1 - ((buchstabChildren remaining).map fun q =>
          if stop (selected ++ [q.1]) then
            x q.1 * rosserLowerEval stop x fuel (selected ++ [q.1]) q.2
          else 0).sum

  /-- Lower Rosser--Buchstab evaluator with structural fuel.  All children
  are retained at lower nodes. -/
  def rosserLowerEval {α : Type*} (stop : List α → Bool) (x : α → ℝ) :
      ℕ → List α → List α → ℝ
    | 0, _selected, _remaining => 1
    | fuel + 1, selected, remaining =>
        1 - ((buchstabChildren remaining).map fun q =>
          x q.1 * rosserUpperEval stop x fuel (selected ++ [q.1]) q.2).sum

end

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaSieveTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Finite beta-sieve weights

This file turns the recursive Buchstab evaluators in `RosserCore` into
explicit finite coefficient lists.  It is the algebraic layer needed before
the quantitative Rosser boundary estimate is applied.
-/

section

open _root_.List

private theorem sum_map_sub {α : Type*} (f g : α → ℝ) :
    ∀ l : List α,
      (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, sum_map_sub f g l]
      ring

mutual

  /-- Positive first-failure mass for the upper recursion. -/
  def rosserUpperBoundary {α : Type*} (stop : List α → Bool)
      (x : α → ℝ) : ℕ → List α → List α → ℝ
    | 0, _selected, _remaining => 0
    | fuel + 1, selected, remaining =>
        ((buchstabChildren remaining).map fun q =>
          if stop (selected ++ [q.1]) then
            x q.1 * rosserLowerBoundary stop x fuel (selected ++ [q.1]) q.2
          else x q.1 * buchstabProduct x q.2).sum

  /-- Positive propagated boundary mass for the lower recursion. -/
  def rosserLowerBoundary {α : Type*} (stop : List α → Bool)
      (x : α → ℝ) : ℕ → List α → List α → ℝ
    | 0, _selected, _remaining => 0
    | fuel + 1, selected, remaining =>
        ((buchstabChildren remaining).map fun q =>
          x q.1 * rosserUpperBoundary stop x fuel (selected ++ [q.1]) q.2).sum

end

/-- Exact recursive version of the two first-failure identities in the
general combinatorial sieve. -/
theorem rosser_eval_sub_product_eq_boundary {α : Type*}
    (stop : List α → Bool) (x : α → ℝ) :
    ∀ (fuel : ℕ) (selected remaining : List α),
      remaining.length ≤ fuel →
      rosserUpperEval stop x fuel selected remaining -
            buchstabProduct x remaining =
          rosserUpperBoundary stop x fuel selected remaining ∧
        buchstabProduct x remaining -
            rosserLowerEval stop x fuel selected remaining =
          rosserLowerBoundary stop x fuel selected remaining := by
  intro fuel
  induction fuel with
  | zero =>
      intro selected remaining hlen
      have hzero : remaining.length = 0 := Nat.eq_zero_of_le_zero hlen
      have hnil : remaining = [] := List.length_eq_zero_iff.mp hzero
      subst remaining
      simp [rosserUpperEval, rosserLowerEval, rosserUpperBoundary,
        rosserLowerBoundary, buchstabProduct]
  | succ fuel ih =>
      intro selected remaining hlen
      have htail : ∀ q ∈ buchstabChildren remaining, q.2.length ≤ fuel := by
        intro q hq
        exact Nat.lt_succ_iff.mp
          ((length_snd_lt_of_mem_buchstabChildren hq).trans_le hlen)
      constructor
      · rw [rosserUpperEval, rosserUpperBoundary,
          buchstabProduct_eq_one_sub_sum]
        ring_nf
        rw [add_comm]
        rw [← sub_eq_add_neg]
        apply congrArg (fun y : ℝ => y)
        rw [← sum_map_sub]
        apply congrArg List.sum
        apply List.map_congr_left
        intro q hq
        cases hstop : stop (selected ++ [q.1])
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        · simp only [↓reduceIte]
          rw [← mul_sub, (ih (selected ++ [q.1]) q.2 (htail q hq)).2]
      · rw [rosserLowerEval, rosserLowerBoundary,
          buchstabProduct_eq_one_sub_sum]
        ring_nf
        rw [add_comm]
        rw [← sub_eq_add_neg]
        apply congrArg (fun y : ℝ => y)
        rw [← sum_map_sub]
        apply congrArg List.sum
        apply List.map_congr_left
        intro q hq
        rw [← mul_sub, (ih (selected ++ [q.1]) q.2 (htail q hq)).1]

namespace BetaSieveFundamental

/-- The loss `(β + 1) / (β - 1)` occurring in a Rosser boundary chain for
the stopping convention `p₁⋯p_{r-1}p_r^(β+1) ≤ D`, at `β = 100`. -/
noncomputable def betaRatio : ℝ := 101 / 99

/-- The actual (depth-dependent) normalized boundary-chain majorant.  In
particular, the logarithmic factor depends on `r`; it cannot be replaced by
a fixed constant before estimating the tail. -/
noncomputable def betaDepthMajorant (A κ : ℝ) (r : ℕ) : ℝ :=
  A * Real.rpow betaRatio (κ * r) *
    (Real.log A + κ * r * Real.log betaRatio) ^ r /
      (r.factorial : ℝ)

/-- The analytic core of the product-ratio-to-depth estimate.  If `I` is
an inverse Euler-product ratio, `L` is a nonnegative upper bound for the
sum of the local densities in the same interval, and

`I ≤ A * betaRatio ^ (κ*r)`, `L ≤ log I`,

then the usual elementary-symmetric depth term is bounded by the concrete
beta-depth majorant.  This lemma is deliberately stated without
`HasDepthProductRatio`: it is the numerical conversion used after the
finite chain family has been embedded into the interval Euler product. -/
theorem productRatio_factorialTerm_le_betaDepthMajorant
    {A κ I L : ℝ} (r : ℕ)
    (hA : 1 ≤ A) (hI : 0 < I) (hL : 0 ≤ L)
    (hproduct : I ≤ A * Real.rpow betaRatio (κ * r))
    (hsum : L ≤ Real.log I) :
    I * L ^ r / (r.factorial : ℝ) ≤ betaDepthMajorant A κ r := by
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hratioPos : 0 < betaRatio := by norm_num [betaRatio]
  have htargetPos : 0 < A * Real.rpow betaRatio (κ * (r : ℝ)) :=
    mul_pos hApos (Real.rpow_pos_of_pos hratioPos _)
  have hlogI : Real.log I ≤
      Real.log (A * Real.rpow betaRatio (κ * (r : ℝ))) :=
    Real.log_le_log hI hproduct
  have hlogTarget :
      Real.log (A * Real.rpow betaRatio (κ * (r : ℝ))) =
        Real.log A + κ * (r : ℝ) * Real.log betaRatio := by
    calc
      Real.log (A * Real.rpow betaRatio (κ * (r : ℝ))) =
          Real.log A + Real.log (Real.rpow betaRatio (κ * (r : ℝ))) :=
        Real.log_mul hApos.ne' (Real.rpow_pos_of_pos hratioPos _).ne'
      _ = Real.log A + κ * (r : ℝ) * Real.log betaRatio := by
        congr 1
        simpa only [Real.rpow_eq_pow] using
          Real.log_rpow hratioPos (κ * (r : ℝ))
  have hbase : L ≤ Real.log A + κ * (r : ℝ) * Real.log betaRatio := by
    rw [← hlogTarget]
    exact hsum.trans hlogI
  have hbase0 : 0 ≤
      Real.log A + κ * (r : ℝ) * Real.log betaRatio :=
    hL.trans hbase
  unfold betaDepthMajorant
  gcongr

theorem log_betaRatio_le : Real.log betaRatio ≤ 2 / 99 := by
  calc
    Real.log betaRatio ≤ betaRatio - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num [betaRatio])
    _ = 2 / 99 := by norm_num [betaRatio]

theorem betaRatio_rpow_dimension_le_twenty_one_div_twenty {κ : ℝ}
    (_hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) :
    Real.rpow betaRatio κ ≤ 21 / 20 := by
  calc
    Real.rpow betaRatio κ ≤ Real.rpow betaRatio (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num [betaRatio]) hκ2
    _ = betaRatio ^ (2 : ℕ) := Real.rpow_natCast _ _
    _ ≤ 21 / 20 := by norm_num [betaRatio]

theorem betaRatio_rpow_dimension_mul_le {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (r : ℕ) :
    Real.rpow betaRatio (κ * r) ≤ (21 / 20 : ℝ) ^ r := by
  calc
    Real.rpow betaRatio (κ * r) = (Real.rpow betaRatio κ) ^ r :=
      Real.rpow_mul_natCast (by norm_num [betaRatio]) κ r
    _ ≤ (21 / 20 : ℝ) ^ r := pow_le_pow_left₀
      (Real.rpow_nonneg (by norm_num [betaRatio]) _)
      (betaRatio_rpow_dimension_le_twenty_one_div_twenty hκ0 hκ2) r

/-- The elementary estimate `r^r / r! ≤ e^r < (11/4)^r`. -/
theorem self_pow_div_factorial_le_eleven_quarters_pow (r : ℕ) :
    (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (11 / 4 : ℝ) ^ r := by
  calc
    (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
      Real.pow_div_factorial_le_exp (r : ℝ) (by positivity) r
    _ = Real.exp 1 ^ r := (Real.exp_one_pow r).symm
    _ ≤ (11 / 4 : ℝ) ^ r :=
      pow_le_pow_left₀ (Real.exp_pos 1).le
        (Real.exp_one_lt_d9.le.trans (by norm_num)) r

/-- In sieve dimension at most two, once `r` is large enough that
`log A ≤ 2κr / 99`, the full depth-dependent chain majorant is at most
`A · 4⁻ʳ`. -/
theorem betaDepthMajorant_le_quarter_pow
    {A κ : ℝ} (r : ℕ) (hA : 1 ≤ A)
    (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hlogA : Real.log A ≤ 2 * κ * r / 99) :
    betaDepthMajorant A κ r ≤ A * (1 / 4 : ℝ) ^ r := by
  have hlogc0 : 0 ≤ Real.log betaRatio :=
    Real.log_nonneg (by norm_num [betaRatio])
  have hkr0 : 0 ≤ κ * (r : ℝ) := mul_nonneg hκ0 (by positivity)
  have hlogterm :
      κ * (r : ℝ) * Real.log betaRatio ≤ 2 * κ * (r : ℝ) / 99 := by
    calc
      κ * (r : ℝ) * Real.log betaRatio ≤
          κ * (r : ℝ) * (2 / 99) :=
        mul_le_mul_of_nonneg_left log_betaRatio_le hkr0
      _ = 2 * κ * (r : ℝ) / 99 := by ring
  have hbase0 : 0 ≤ Real.log A + κ * (r : ℝ) * Real.log betaRatio :=
    add_nonneg (Real.log_nonneg hA) (mul_nonneg hkr0 hlogc0)
  have hbase : Real.log A + κ * (r : ℝ) * Real.log betaRatio ≤
      4 * κ * (r : ℝ) / 99 := by linarith
  have hpowbase :
      (Real.log A + κ * (r : ℝ) * Real.log betaRatio) ^ r ≤
        (4 * κ * (r : ℝ) / 99) ^ r :=
    pow_le_pow_left₀ hbase0 hbase r
  have hratio := betaRatio_rpow_dimension_mul_le hκ0 hκ2 r
  have hfac := self_pow_div_factorial_le_eleven_quarters_pow r
  have hA0 : 0 ≤ A := hA.trans' (by norm_num)
  have hpowers :
      (21 / 20 : ℝ) ^ r * (4 * κ * (r : ℝ) / 99) ^ r =
        (7 * κ / 165 : ℝ) ^ r * (r : ℝ) ^ r := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hpowers' :
      (7 * κ / 165 : ℝ) ^ r * (11 / 4 : ℝ) ^ r =
        (77 * κ / 660 : ℝ) ^ r := by
    rw [← mul_pow]
    congr 1
    ring
  have hbaseQuarter : (77 * κ / 660 : ℝ) ≤ 1 / 4 := by
    linarith
  have hbaseFinal0 : 0 ≤ (77 * κ / 660 : ℝ) := by positivity
  unfold betaDepthMajorant
  calc
    A * Real.rpow betaRatio (κ * ↑r) *
          (Real.log A + κ * ↑r * Real.log betaRatio) ^ r /
          ↑r.factorial ≤
        A * (21 / 20 : ℝ) ^ r * (4 * κ * (r : ℝ) / 99) ^ r /
          (r.factorial : ℝ) := by
      gcongr
    _ = A * (7 * κ / 165 : ℝ) ^ r *
          ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
      rw [mul_assoc, hpowers]
      ring
    _ ≤ A * (7 * κ / 165 : ℝ) ^ r * (11 / 4 : ℝ) ^ r := by
      gcongr
    _ = A * (77 * κ / 660 : ℝ) ^ r := by
      rw [mul_assoc, hpowers']
    _ ≤ A * (1 / 4 : ℝ) ^ r := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hbaseFinal0 hbaseQuarter r) hA0

/-! ### Explicit first-failure chains and the quantitative bridge -/

mutual
  /-- Upper first-failure chains, paired with the unselected suffix whose
  Euler product multiplies the chain. -/
  def upperFailureTerms {α : Type*} (stop : List α → Bool) :
      ℕ → List α → List α → List (List α × List α)
    | 0, _selected, _remaining => []
    | fuel + 1, selected, remaining =>
        (buchstabChildren remaining).flatMap fun q =>
          if stop (selected ++ [q.1]) then
            (lowerFailureTerms stop fuel (selected ++ [q.1]) q.2).map
              fun t => (q.1 :: t.1, t.2)
          else [([q.1], q.2)]

  /-- Lower first-failure chains. -/
  def lowerFailureTerms {α : Type*} (stop : List α → Bool) :
      ℕ → List α → List α → List (List α × List α)
    | 0, _selected, _remaining => []
    | fuel + 1, selected, remaining =>
        (buchstabChildren remaining).flatMap fun q =>
          (upperFailureTerms stop fuel (selected ++ [q.1]) q.2).map
            fun t => (q.1 :: t.1, t.2)
end

/-- Mass of a finite list of first-failure chains. -/
def evalFailureTerms {α : Type*} (x : α → ℝ)
    (terms : List (List α × List α)) : ℝ :=
  (terms.map fun t => (t.1.map x).prod * buchstabProduct x t.2).sum

private theorem evalFailureTerms_map_cons {α : Type*}
    (x : α → ℝ) (p : α) (terms : List (List α × List α)) :
    evalFailureTerms x (terms.map fun t => (p :: t.1, t.2)) =
      x p * evalFailureTerms x terms := by
  induction terms with
  | nil => simp [evalFailureTerms]
  | cons t terms ih =>
      unfold evalFailureTerms at ih ⊢
      simp only [List.map_map, List.map_cons, List.sum_cons, List.prod_cons]
      have ih' :
          (terms.map ((fun t => (t.1.map x).prod * buchstabProduct x t.2) ∘
            fun t => (p :: t.1, t.2))).sum =
            x p * (terms.map fun t =>
              (t.1.map x).prod * buchstabProduct x t.2).sum := by
        simpa only [List.map_map] using ih
      rw [ih']
      ring

private theorem evalFailureTerms_flatMap {α β : Type*}
    (x : α → ℝ) (l : List β) (f : β → List (List α × List α)) :
    evalFailureTerms x (l.flatMap f) =
      (l.map fun b => evalFailureTerms x (f b)).sum := by
  induction l with
  | nil => simp [evalFailureTerms]
  | cons b l ih =>
      unfold evalFailureTerms at ih ⊢
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      exact congrArg (fun y =>
        (List.map (fun t => (List.map x t.1).prod * buchstabProduct x t.2)
          (f b)).sum + y) ih

/-- The explicit chain lists evaluate to the recursive boundary masses. -/
theorem eval_failureTerms_eq_boundary {α : Type*}
    (stop : List α → Bool) (x : α → ℝ) :
    ∀ (fuel : ℕ) (selected remaining : List α),
      evalFailureTerms x (upperFailureTerms stop fuel selected remaining) =
          rosserUpperBoundary stop x fuel selected remaining ∧
        evalFailureTerms x (lowerFailureTerms stop fuel selected remaining) =
          rosserLowerBoundary stop x fuel selected remaining := by
  intro fuel
  induction fuel with
  | zero =>
      intro selected remaining
      simp [upperFailureTerms, lowerFailureTerms, evalFailureTerms,
        rosserUpperBoundary, rosserLowerBoundary]
  | succ fuel ih =>
      intro selected remaining
      constructor
      · rw [upperFailureTerms, rosserUpperBoundary, evalFailureTerms_flatMap]
        apply congrArg List.sum
        apply List.map_congr_left
        intro q _hq
        cases hstop : stop (selected ++ [q.1])
        · simp only [Bool.false_eq_true, ↓reduceIte, evalFailureTerms,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.prod_cons, List.prod_nil, mul_one, add_zero]
        · simp only [↓reduceIte, evalFailureTerms_map_cons]
          rw [(ih (selected ++ [q.1]) q.2).2]
      · rw [lowerFailureTerms, rosserLowerBoundary, evalFailureTerms_flatMap]
        apply congrArg List.sum
        apply List.map_congr_left
        intro q _hq
        rw [evalFailureTerms_map_cons,
          (ih (selected ++ [q.1]) q.2).1]

theorem failureTerms_length_bounds {α : Type*}
    (stop : List α → Bool) :
    ∀ (fuel : ℕ) (selected remaining : List α),
      (∀ t ∈ upperFailureTerms stop fuel selected remaining,
          1 ≤ t.1.length ∧ t.1.length ≤ fuel) ∧
        (∀ t ∈ lowerFailureTerms stop fuel selected remaining,
          1 ≤ t.1.length ∧ t.1.length ≤ fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro selected remaining
      simp [upperFailureTerms, lowerFailureTerms]
  | succ fuel ih =>
      intro selected remaining
      constructor
      · intro t ht
        simp only [upperFailureTerms, List.mem_flatMap] at ht
        obtain ⟨q, _hq, ht⟩ := ht
        cases hstop : stop (selected ++ [q.1])
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte,
            List.mem_singleton] at ht
          subst t
          simp
        · simp only [hstop, ↓reduceIte, List.mem_map] at ht
          obtain ⟨u, hu, rfl⟩ := ht
          have hub := (ih (selected ++ [q.1]) q.2).2 u hu
          simp only [List.length_cons]
          omega
      · intro t ht
        simp only [lowerFailureTerms, List.mem_flatMap] at ht
        obtain ⟨q, _hq, ht⟩ := ht
        simp only [List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        have hub := (ih (selected ++ [q.1]) q.2).1 u hu
        simp only [List.length_cons]
        omega

/-- First-failure mass at one exact chain depth.  `zipIdx` retains repeated
terms while permitting a finite fiber decomposition by depth. -/
noncomputable def depthFailureMass {α : Type*} (x : α → ℝ)
    (terms : List (List α × List α)) (r : ℕ) : ℝ := by
  classical
  exact ∑ z ∈ terms.zipIdx.toFinset with z.1.1.length = r,
    (z.1.1.map x).prod * buchstabProduct x z.1.2

theorem sum_depthFailureMass_eq_eval {α : Type*}
    (x : α → ℝ) (terms : List (List α × List α)) (fuel : ℕ)
    (hlen : ∀ t ∈ terms, t.1.length ≤ fuel) :
    (∑ r ∈ Finset.range (fuel + 1), depthFailureMass x terms r) =
      evalFailureTerms x terms := by
  classical
  unfold depthFailureMass evalFailureTerms
  have hmaps : ∀ z ∈ terms.zipIdx.toFinset,
      z.1.1.length ∈ Finset.range (fuel + 1) := by
    intro z hz
    have hzlist : z ∈ terms.zipIdx := List.mem_toFinset.mp hz
    have hzterm : z.1 ∈ terms := by
      have : z.1 ∈ terms.zipIdx.map Prod.fst :=
        List.mem_map.mpr ⟨z, hzlist, rfl⟩
      simpa using this
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hlen z.1 hzterm))
  rw [Finset.sum_fiberwise_of_maps_to hmaps]
  have hnodup : terms.zipIdx.Nodup :=
    List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd terms)
  have hsum := List.sum_toFinset
    (fun z => (z.1.1.map x).prod * buchstabProduct x z.1.2) hnodup
  rw [hsum]
  let F : (List α × List α) → ℝ := fun t =>
    (t.1.map x).prod * buchstabProduct x t.2
  have hzipAux : ∀ (l : List (List α × List α)) (n : ℕ),
      (l.zipIdx n).map (fun z => F z.1) = l.map F := by
    intro l
    induction l with
    | nil => intro n; simp
    | cons a l ih =>
        intro n
        simp only [List.zipIdx, List.map_cons]
        rw [ih]
  exact congrArg List.sum (hzipAux terms 0)

/-- The finite per-depth consequence of the dimension/product-ratio
hypothesis.  Depths below `start` have no first failure; at later depths the
normalized mass is bounded by the full beta-chain majorant. -/
def HasDepthProductRatio {α : Type*} (x : α → ℝ)
    (terms : List (List α × List α)) (V A κ : ℝ)
    (start fuel : ℕ) : Prop :=
  ∀ r ≤ fuel, depthFailureMass x terms r ≤
    if start ≤ r then V * betaDepthMajorant A κ r else 0

/-- The product-ratio depth bounds imply the quantitative fundamental-lemma
error, with the corrected depth-dependent majorant. -/
theorem evalFailureTerms_le_geometric_of_depthProductRatio
    {α : Type*} (x : α → ℝ)
    (terms : List (List α × List α))
    {V A κ : ℝ} {start fuel : ℕ}
    (hV : 0 ≤ V) (hA : 1 ≤ A) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hlen : ∀ t ∈ terms, t.1.length ≤ fuel)
    (hratio : HasDepthProductRatio x terms V A κ start fuel)
    (hlogA : ∀ r, start ≤ r → r ≤ fuel →
      Real.log A ≤ 2 * κ * r / 99) :
    evalFailureTerms x terms ≤
      V * ((4 * A / 3) * (1 / 4 : ℝ) ^ start) := by
  rw [← sum_depthFailureMass_eq_eval x terms fuel hlen]
  calc
    (∑ r ∈ Finset.range (fuel + 1), depthFailureMass x terms r) ≤
        ∑ r ∈ Finset.range (fuel + 1),
          if start ≤ r then V * betaDepthMajorant A κ r else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      exact hratio r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    _ ≤ ∑ r ∈ Finset.range (fuel + 1),
          if start ≤ r then V * (A * (1 / 4 : ℝ) ^ r) else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      split
      · gcongr
        exact betaDepthMajorant_le_quarter_pow r hA hκ0 hκ2
          (hlogA r (by assumption)
            (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
      · rfl
    _ = V * A * ∑ r ∈ Finset.Ico start (fuel + 1),
          (1 / 4 : ℝ) ^ r := by
      rw [← Finset.sum_filter]
      have hfilter :
          (Finset.range (fuel + 1)).filter (fun r => start ≤ r) =
            Finset.Ico start (fuel + 1) := by
        ext r
        simp [and_comm]
      rw [hfilter]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      ring
    _ ≤ V * A * ((1 / 4 : ℝ) ^ start / (1 - 1 / 4)) := by
      gcongr
      exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = V * ((4 * A / 3) * (1 / 4 : ℝ) ^ start) := by
      ring

/-- Quantitative beta-sieve boundary bound, exported in the recursive
`RosserCore` representation. -/
theorem rosserBoundaries_le_geometric_of_depthProductRatio
    {α : Type*} (stop : List α → Bool) (x : α → ℝ)
    {V A κ : ℝ} {start fuel : ℕ} (selected remaining : List α)
    (hV : 0 ≤ V) (hA : 1 ≤ A) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hupper : HasDepthProductRatio x
      (upperFailureTerms stop fuel selected remaining) V A κ start fuel)
    (hlower : HasDepthProductRatio x
      (lowerFailureTerms stop fuel selected remaining) V A κ start fuel)
    (hlogA : ∀ r, start ≤ r → r ≤ fuel →
      Real.log A ≤ 2 * κ * r / 99) :
    rosserUpperBoundary stop x fuel selected remaining ≤
          V * ((4 * A / 3) * (1 / 4 : ℝ) ^ start) ∧
      rosserLowerBoundary stop x fuel selected remaining ≤
          V * ((4 * A / 3) * (1 / 4 : ℝ) ^ start) := by
  rw [← (eval_failureTerms_eq_boundary stop x fuel selected remaining).1,
    ← (eval_failureTerms_eq_boundary stop x fuel selected remaining).2]
  constructor
  · exact evalFailureTerms_le_geometric_of_depthProductRatio x _ hV hA
      hκ0 hκ2
      (fun t ht => (failureTerms_length_bounds stop fuel selected remaining).1
        t ht |>.2)
      hupper hlogA
  · exact evalFailureTerms_le_geometric_of_depthProductRatio x _ hV hA
      hκ0 hκ2
      (fun t ht => (failureTerms_length_bounds stop fuel selected remaining).2
        t ht |>.2)
      hlower hlogA

end BetaSieveFundamental

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaParameterChoice.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Choosing the beta-sieve depth

The concrete fundamental lemma has two numerical side conditions.  The
starting depth must dominate the fixed logarithmic Mertens constant, and its
quarter-geometric tail must be below the requested relative error.  Both
conditions hold simultaneously at a sufficiently large natural depth.
-/

open _root_.Filter
/-- A single beta depth makes both the logarithmic Rosser condition and the
geometric boundary error as small as required. -/
theorem exists_betaDepth
    {A theta : ℝ} (_hA : 1 ≤ A) (htheta : 0 < theta) :
    ∃ S : ℕ, 101 ≤ S ∧
      Real.log A ≤ 2 * ((S - 100 : ℕ) : ℝ) / 99 ∧
      (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100) < theta := by
  have hlinear : Tendsto (fun r : ℕ ↦ (2 / 99 : ℝ) * (r : ℝ))
      atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 99)
  have hlog : ∀ᶠ r : ℕ in atTop,
      Real.log A ≤ 2 * (r : ℝ) / 99 := by
    have h := hlinear.eventually_ge_atTop (Real.log A)
    filter_upwards [h] with r hr
    nlinarith
  have htailTendsto : Tendsto
      (fun r : ℕ ↦ (4 * A / 3) * (1 / 4 : ℝ) ^ r)
      atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (4 * A / 3)
  have htail : ∀ᶠ r : ℕ in atTop,
      (4 * A / 3) * (1 / 4 : ℝ) ^ r < theta :=
    (tendsto_order.1 htailTendsto).2 theta htheta
  have hexists : ∃ r : ℕ,
      1 ≤ r ∧ Real.log A ≤ 2 * (r : ℝ) / 99 ∧
        (4 * A / 3) * (1 / 4 : ℝ) ^ r < theta :=
    (eventually_ge_atTop 1 |>.and (hlog.and htail)).exists
  obtain ⟨r, hr, hlogr, htailr⟩ := hexists
  refine ⟨r + 100, by omega, ?_, ?_⟩
  · simpa using hlogr
  · simpa using htailr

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

namespace BetaChainRatio

/-- The beta-100 inflation factor. -/
noncomputable def inflation : ℝ := 101 / 99

lemma inflation_pos : 0 < inflation := by
  norm_num [inflation]

lemma inflation_one_le : 1 ≤ inflation := by
  norm_num [inflation]

/-- Abstract backwards-budget induction.  Index `0` is the terminal failed
prefix, and increasing indices move backwards through the tested prefixes.
The two conclusions are proved simultaneously because the budget estimate
at the next step uses the logarithm estimate at that step. -/
theorem backward_budget_bound
    (a B : ℕ → ℝ) (m : ℕ)
    (ha0 : 0 < a 0)
    (hterminal : B 0 < 101 * a 0)
    (hpass : ∀ k < m, 101 * a (k + 1) ≤ B (k + 1))
    (hstep : ∀ k < m, B (k + 1) ≤ B k + 2 * a (k + 1)) :
    B m < 101 * inflation ^ m * a 0 ∧
      a m ≤ inflation ^ m * a 0 := by
  induction m with
  | zero =>
      simpa using And.intro hterminal (le_refl (a 0))
  | succ m ih =>
      have hm : m < m + 1 := by omega
      have ih' := ih (fun k hk => hpass k (by omega))
        (fun k hk => hstep k (by omega))
      have hbudget := hstep m hm
      have hpassing := hpass m hm
      have hlog : a (m + 1) < inflation ^ (m + 1) * a 0 := by
        have h99 : 99 * a (m + 1) ≤ B m := by linarith
        have hpow0 : 0 < inflation ^ m * a 0 :=
          mul_pos (pow_pos inflation_pos _) ha0
        rw [pow_succ]
        norm_num [inflation] at *
        nlinarith
      constructor
      · rw [pow_succ]
        norm_num [inflation] at *
        nlinarith
      · exact hlog.le

/-- The stopping functional at depth `j`. -/
noncomputable def functional (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range j, a i) + 101 * a j

/-- The beta-100 chain inequality when the failed depth is even.  In fact the
proof gives the stronger exponent `m`, one inflation factor for each
two-position backwards move. -/
theorem even_terminal_ratio
    (a : ℕ → ℝ) (L S : ℝ) (m : ℕ)
    (hS : 101 ≤ S)
    (hpos : ∀ i ≤ 2 * m, 0 < a i)
    (hcap : ∀ i ≤ 2 * m, a i ≤ L)
    (hdesc : ∀ i < 2 * m, a (i + 1) ≤ a i)
    (hproper : ∀ j < 2 * m, j % 2 = 0 → functional a j ≤ S * L)
    (hterminal : S * L < functional a (2 * m)) :
    L / a (2 * m) < inflation ^ m := by
  let ar : ℕ → ℝ := fun k => a (2 * (m - k))
  let B : ℕ → ℝ := fun k =>
    S * L - ∑ i ∈ Finset.range (2 * (m - k)), a i
  have har0 : ar 0 = a (2 * m) := by simp [ar]
  have hB0 : B 0 < 101 * ar 0 := by
    simp only [B, ar, Nat.sub_zero]
    unfold functional at hterminal
    linarith
  have hpass : ∀ k < m, 101 * ar (k + 1) ≤ B (k + 1) := by
    intro k hk
    have hsub : m - (k + 1) < m := by omega
    have hjlt : 2 * (m - (k + 1)) < 2 * m := by omega
    have hp := hproper (2 * (m - (k + 1))) hjlt (by omega)
    simp only [functional, ar, B] at hp ⊢
    linarith
  have hstep : ∀ k < m, B (k + 1) ≤ B k + 2 * ar (k + 1) := by
    intro k hk
    have hidx : 2 * (m - k) = 2 * (m - (k + 1)) + 2 := by omega
    let j := 2 * (m - (k + 1))
    have hj : j + 1 < 2 * m := by
      dsimp [j]
      omega
    have hmono : a (j + 1) ≤ a j := hdesc j (by omega)
    have hsum :
        (∑ i ∈ Finset.range (j + 2), a i) =
          (∑ i ∈ Finset.range j, a i) + a j + a (j + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [B, ar]
    rw [hidx, hsum]
    dsimp [j] at hmono ⊢
    linarith
  have hback := backward_budget_bound ar B m
    (by simpa [har0] using hpos (2 * m) (by omega)) hB0 hpass hstep
  have hBm : B m = S * L := by simp [B]
  have hL0 : 0 < L := lt_of_lt_of_le (hpos (2 * m) (by omega))
    (hcap (2 * m) (by omega))
  have hSL : 101 * L ≤ S * L :=
    mul_le_mul_of_nonneg_right hS hL0.le
  have hmain : L < inflation ^ m * a (2 * m) := by
    rw [hBm, har0] at hback
    nlinarith
  exact (div_lt_iff₀ (hpos (2 * m) (by omega))).2 (by
    simpa [mul_comm] using hmain)

/-- The beta-100 chain inequality when the failed depth is odd.  The untested
index-zero logarithm costs a factor `101 / 100`, which is smaller than
`inflation`; hence the displayed exponent is `m + 1`. -/
theorem odd_terminal_ratio
    (a : ℕ → ℝ) (L S : ℝ) (m : ℕ)
    (hS : 101 ≤ S)
    (hpos : ∀ i ≤ 2 * m + 1, 0 < a i)
    (hcap : ∀ i ≤ 2 * m + 1, a i ≤ L)
    (hdesc : ∀ i < 2 * m + 1, a (i + 1) ≤ a i)
    (hproper : ∀ j < 2 * m + 1, j % 2 = 1 → functional a j ≤ S * L)
    (hterminal : S * L < functional a (2 * m + 1)) :
    L / a (2 * m + 1) < inflation ^ (m + 1) := by
  let ar : ℕ → ℝ := fun k => a (2 * (m - k) + 1)
  let B : ℕ → ℝ := fun k =>
    S * L - ∑ i ∈ Finset.range (2 * (m - k) + 1), a i
  have har0 : ar 0 = a (2 * m + 1) := by simp [ar]
  have hB0 : B 0 < 101 * ar 0 := by
    simp only [B, ar, Nat.sub_zero]
    unfold functional at hterminal
    linarith
  have hpass : ∀ k < m, 101 * ar (k + 1) ≤ B (k + 1) := by
    intro k hk
    have hjlt : 2 * (m - (k + 1)) + 1 < 2 * m + 1 := by omega
    have hp := hproper (2 * (m - (k + 1)) + 1) hjlt (by omega)
    simp only [functional, ar, B] at hp ⊢
    linarith
  have hstep : ∀ k < m, B (k + 1) ≤ B k + 2 * ar (k + 1) := by
    intro k hk
    have hidx :
        2 * (m - k) + 1 = 2 * (m - (k + 1)) + 1 + 2 := by
      omega
    let j := 2 * (m - (k + 1)) + 1
    have hj : j + 1 < 2 * m + 1 := by
      dsimp [j]
      omega
    have hmono : a (j + 1) ≤ a j := hdesc j (by omega)
    have hsum :
        (∑ i ∈ Finset.range (j + 2), a i) =
          (∑ i ∈ Finset.range j, a i) + a j + a (j + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [B, ar]
    rw [hidx, hsum]
    dsimp [j] at hmono ⊢
    linarith
  have hback := backward_budget_bound ar B m
    (by simpa [har0] using hpos (2 * m + 1) (by omega)) hB0 hpass hstep
  have hBm : B m = S * L - a 0 := by simp [B]
  have hL0 : 0 < L := lt_of_lt_of_le (hpos (2 * m + 1) (by omega))
    (hcap (2 * m + 1) (by omega))
  have ha0cap : a 0 ≤ L := hcap 0 (by omega)
  have h100 : 100 * L < 101 * inflation ^ m * a (2 * m + 1) := by
    rw [hBm, har0] at hback
    have hSL : 101 * L ≤ S * L :=
      mul_le_mul_of_nonneg_right hS hL0.le
    nlinarith
  have hpow0 : 0 < inflation ^ m * a (2 * m + 1) :=
    mul_pos (pow_pos inflation_pos _) (hpos (2 * m + 1) (by omega))
  have hmain : L < inflation ^ (m + 1) * a (2 * m + 1) := by
    rw [pow_succ]
    norm_num [inflation] at *
    nlinarith
  exact (div_lt_iff₀ (hpos (2 * m + 1) (by omega))).2 (by
    simpa [mul_comm] using hmain)

/-- Parity-unified form of the beta-100 least-logarithm bound.  The assumptions
say precisely that every proper prefix tested at the same parity as the
terminal prefix passes, while the terminal prefix fails. -/
theorem terminal_ratio
    (a : ℕ → ℝ) (L S : ℝ) (r : ℕ)
    (hS : 101 ≤ S)
    (hpos : ∀ i ≤ r, 0 < a i)
    (hcap : ∀ i ≤ r, a i ≤ L)
    (hdesc : ∀ i < r, a (i + 1) ≤ a i)
    (hproper : ∀ j < r, j % 2 = r % 2 → functional a j ≤ S * L)
    (hterminal : S * L < functional a r) :
    L / a r < inflation ^ r := by
  rcases r.even_or_odd' with ⟨m, hr | hr⟩
  · subst r
    have hstrong := even_terminal_ratio a L S m hS hpos hcap hdesc
      (fun j hj hpar => hproper j hj (by omega)) hterminal
    exact hstrong.trans_le
      (pow_le_pow_right₀ inflation_one_le (by omega))
  · subst r
    have hstrong := odd_terminal_ratio a L S m hS hpos hcap hdesc
      (fun j hj hpar => hproper j hj (by omega)) hterminal
    exact hstrong.trans_le
      (pow_le_pow_right₀ inflation_one_le (by omega))

end BetaChainRatio

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaSieveFailureCombinatorics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Combinatorics of beta-sieve first-failure chains

This file contains the purely finite facts needed to pass from the explicit
`upperFailureTerms` and `lowerFailureTerms` lists to elementary-symmetric
majorants.  No density or product-ratio assumption occurs here.
-/

namespace BetaSieveFundamental

open _root_.List

/-- Membership in `buchstabChildren` records an element together with the
literal suffix following that occurrence. -/
theorem mem_buchstabChildren_iff_split {α : Type*}
    {q : α × List α} {l : List α} :
    q ∈ buchstabChildren l ↔ ∃ before, l = before ++ q.1 :: q.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [buchstabChildren_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨before, rfl⟩)
        · exact ⟨[], rfl⟩
        · exact ⟨a :: before, by simp⟩
      · rintro ⟨before, h⟩
        cases before with
        | nil =>
            simp only [List.nil_append] at h
            exact Or.inl (Prod.ext (List.cons.inj h).1.symm
              (List.cons.inj h).2.symm)
        | cons b before =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact Or.inr ⟨before, h.2⟩

theorem buchstabChild_cons_suffix_sublist {α : Type*}
    {q : α × List α} {l : List α} (hq : q ∈ buchstabChildren l) :
    q.1 :: q.2 <+ l := by
  obtain ⟨before, rfl⟩ := mem_buchstabChildren_iff_split.mp hq
  exact List.sublist_append_right before (q.1 :: q.2)

theorem buchstabChild_suffix_isSuffix {α : Type*}
    {q : α × List α} {l : List α} (hq : q ∈ buchstabChildren l) :
    q.2 <:+ l := by
  obtain ⟨before, rfl⟩ := mem_buchstabChildren_iff_split.mp hq
  exact ⟨before ++ [q.1], by simp [List.append_assoc]⟩

/-- Complete structural information carried by one failure term.  Besides
being an ordered sublist, its second component is *exactly* the suffix after
the final selected element, not merely some suffix of the input. -/
def FailureTermStructure {α : Type*}
    (remaining : List α) (t : List α × List α) : Prop :=
  t.1 ++ t.2 <+ remaining ∧
    ∃ init last before,
      t.1 = init ++ [last] ∧ remaining = before ++ last :: t.2

theorem failureTerms_structure {α : Type*} (stop : List α → Bool) :
    ∀ (fuel : ℕ) (selected remaining : List α),
      (∀ t ∈ upperFailureTerms stop fuel selected remaining,
          FailureTermStructure remaining t) ∧
        (∀ t ∈ lowerFailureTerms stop fuel selected remaining,
          FailureTermStructure remaining t) := by
  intro fuel
  induction fuel with
  | zero =>
      intro selected remaining
      simp [upperFailureTerms, lowerFailureTerms]
  | succ fuel ih =>
      intro selected remaining
      constructor
      · intro t ht
        simp only [upperFailureTerms, List.mem_flatMap] at ht
        obtain ⟨q, hq, ht⟩ := ht
        obtain ⟨beforeq, hsplitq⟩ := mem_buchstabChildren_iff_split.mp hq
        cases hstop : stop (selected ++ [q.1])
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte,
            List.mem_singleton] at ht
          subst t
          constructor
          · exact buchstabChild_cons_suffix_sublist hq
          · exact ⟨[], q.1, beforeq, by simp, hsplitq⟩
        · simp only [hstop, ↓reduceIte, List.mem_map] at ht
          obtain ⟨u, hu, rfl⟩ := ht
          obtain ⟨husub, init, last, before, hchain, hsuffix⟩ :=
            (ih (selected ++ [q.1]) q.2).2 u hu
          constructor
          · exact (husub.cons_cons q.1).trans
              (buchstabChild_cons_suffix_sublist hq)
          · refine ⟨q.1 :: init, last, beforeq ++ q.1 :: before, ?_, ?_⟩
            · simp [hchain]
            · simp [hsplitq, hsuffix, List.append_assoc]
      · intro t ht
        simp only [lowerFailureTerms, List.mem_flatMap] at ht
        obtain ⟨q, hq, ht⟩ := ht
        obtain ⟨beforeq, hsplitq⟩ := mem_buchstabChildren_iff_split.mp hq
        simp only [List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        obtain ⟨husub, init, last, before, hchain, hsuffix⟩ :=
          (ih (selected ++ [q.1]) q.2).1 u hu
        constructor
        · exact (husub.cons_cons q.1).trans
            (buchstabChild_cons_suffix_sublist hq)
        · refine ⟨q.1 :: init, last, beforeq ++ q.1 :: before, ?_, ?_⟩
          · simp [hchain]
          · simp [hsplitq, hsuffix, List.append_assoc]

/-- The full first-failure recursion invariant. Upper failure chains have odd
length and lower failure chains have even length. The full selected chain
fails `stop`, while every earlier nonempty tested prefix (that is, a prefix of
the same parity) passes it. -/
theorem failureTerms_parity_prefixes_final {α : Type*}
    (stop : List α → Bool) :
    ∀ (fuel : ℕ) (selected remaining : List α),
      (∀ t ∈ upperFailureTerms stop fuel selected remaining,
          Odd t.1.length ∧
            stop (selected ++ t.1) = false ∧
            ∀ n, 0 < n → n < t.1.length → Odd n →
              stop (selected ++ t.1.take n) = true) ∧
        (∀ t ∈ lowerFailureTerms stop fuel selected remaining,
          Even t.1.length ∧
            stop (selected ++ t.1) = false ∧
            ∀ n, 0 < n → n < t.1.length → Even n →
              stop (selected ++ t.1.take n) = true) := by
  intro fuel
  induction fuel with
  | zero =>
      intro selected remaining
      simp [upperFailureTerms, lowerFailureTerms]
  | succ fuel ih =>
      intro selected remaining
      constructor
      · intro t ht
        simp only [upperFailureTerms, List.mem_flatMap] at ht
        obtain ⟨q, _hq, ht⟩ := ht
        cases hstop : stop (selected ++ [q.1])
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte,
            List.mem_singleton] at ht
          subst t
          refine ⟨by simp, by simpa using hstop, ?_⟩
          intro n _hnpos hnlt hnodd
          obtain ⟨k, hk⟩ := hnodd
          simp only [List.length_singleton] at hnlt
          omega
        · simp only [hstop, ↓reduceIte, List.mem_map] at ht
          obtain ⟨u, hu, rfl⟩ := ht
          obtain ⟨huEven, huFinal, huPrefixes⟩ :=
            (ih (selected ++ [q.1]) q.2).2 u hu
          refine ⟨?_, ?_, ?_⟩
          · simpa using huEven.add_one
          · simpa [List.append_assoc] using huFinal
          · intro n hnpos hnlt hnodd
            cases n with
            | zero => simp at hnpos
            | succ k =>
                have hklt : k < u.1.length := by
                  simp only [List.length_cons] at hnlt
                  omega
                by_cases hkzero : k = 0
                · subst k
                  simpa using hstop
                · have hkeven : Even k := by
                    obtain ⟨j, hj⟩ := hnodd
                    exact ⟨j, by omega⟩
                  have hkpos : 0 < k := Nat.zero_lt_of_ne_zero hkzero
                  have hpass := huPrefixes k hkpos hklt hkeven
                  simpa [List.append_assoc] using hpass
      · intro t ht
        simp only [lowerFailureTerms, List.mem_flatMap] at ht
        obtain ⟨q, _hq, ht⟩ := ht
        simp only [List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        obtain ⟨huOdd, huFinal, huPrefixes⟩ :=
          (ih (selected ++ [q.1]) q.2).1 u hu
        refine ⟨?_, ?_, ?_⟩
        · simpa using huOdd.add_one
        · simpa [List.append_assoc] using huFinal
        · intro n hnpos hnlt hneven
          cases n with
          | zero => simp at hnpos
          | succ k =>
              have hklt : k < u.1.length := by
                simp only [List.length_cons] at hnlt
                omega
              have hkodd : Odd k := by
                obtain ⟨j, hj⟩ := hneven
                cases j with
                | zero => omega
                | succ j => exact ⟨j, by omega⟩
              obtain ⟨j, hj⟩ := hkodd
              have hkpos : 0 < k := by omega
              have hpass := huPrefixes k hkpos hklt ⟨j, hj⟩
              simpa [List.append_assoc] using hpass

theorem upperFailureTerms_chain_length_odd {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    {t : List α × List α}
    (ht : t ∈ upperFailureTerms stop fuel selected remaining) :
    Odd t.1.length :=
  ((failureTerms_parity_prefixes_final stop fuel selected remaining).1 t ht).1

theorem lowerFailureTerms_chain_length_even {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    {t : List α × List α}
    (ht : t ∈ lowerFailureTerms stop fuel selected remaining) :
    Even t.1.length :=
  ((failureTerms_parity_prefixes_final stop fuel selected remaining).2 t ht).1

theorem upperFailureTerms_terminal_failure {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    {t : List α × List α}
    (ht : t ∈ upperFailureTerms stop fuel selected remaining) :
    stop (selected ++ t.1) = false :=
  ((failureTerms_parity_prefixes_final stop fuel selected remaining).1 t ht).2.1

theorem lowerFailureTerms_terminal_failure {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    {t : List α × List α}
    (ht : t ∈ lowerFailureTerms stop fuel selected remaining) :
    stop (selected ++ t.1) = false :=
  ((failureTerms_parity_prefixes_final stop fuel selected remaining).2 t ht).2.1

/-- Every nonempty proper prefix of an upper failure chain having the same
parity as that (necessarily odd) chain passed `stop`. -/
theorem upperFailureTerms_sameParity_prefix_passes {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    {t : List α × List α}
    (ht : t ∈ upperFailureTerms stop fuel selected remaining)
    {n : ℕ} (hnpos : 0 < n) (hnlt : n < t.1.length) (hnodd : Odd n) :
    stop (selected ++ t.1.take n) = true :=
  ((failureTerms_parity_prefixes_final stop fuel selected remaining).1 t ht).2.2
    n hnpos hnlt hnodd

/-- Every nonempty proper prefix of a lower failure chain having the same
parity as that (necessarily even) chain passed `stop`. -/
theorem lowerFailureTerms_sameParity_prefix_passes {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    {t : List α × List α}
    (ht : t ∈ lowerFailureTerms stop fuel selected remaining)
    {n : ℕ} (hnpos : 0 < n) (hnlt : n < t.1.length) (hneven : Even n) :
    stop (selected ++ t.1.take n) = true :=
  ((failureTerms_parity_prefixes_final stop fuel selected remaining).2 t ht).2.2
    n hnpos hnlt hneven

theorem upperFailureTerms_chain_sublist {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    {t : List α × List α}
    (ht : t ∈ upperFailureTerms stop fuel selected remaining) :
    t.1 <+ remaining :=
  (List.sublist_append_left t.1 t.2).trans
    ((failureTerms_structure stop fuel selected remaining).1 t ht).1

theorem lowerFailureTerms_chain_sublist {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    {t : List α × List α}
    (ht : t ∈ lowerFailureTerms stop fuel selected remaining) :
    t.1 <+ remaining :=
  (List.sublist_append_left t.1 t.2).trans
    ((failureTerms_structure stop fuel selected remaining).2 t ht).1

@[simp]
theorem buchstabChildren_map_fst {α : Type*} (l : List α) :
    (buchstabChildren l).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Failure chains do not occur with multiplicity when the ambient ordered
list has no repeated entries.  This is the injectivity input needed when a
chain sum is enlarged to all members of `sublistsLen`. -/
theorem failureTerms_chains_nodup {α : Type*} (stop : List α → Bool) :
    ∀ (fuel : ℕ) (selected remaining : List α), remaining.Nodup →
      ((upperFailureTerms stop fuel selected remaining).map Prod.fst).Nodup ∧
        ((lowerFailureTerms stop fuel selected remaining).map Prod.fst).Nodup := by
  intro fuel
  induction fuel with
  | zero =>
      intro selected remaining _hrem
      simp [upperFailureTerms, lowerFailureTerms]
  | succ fuel ih =>
      intro selected remaining hrem
      let U : (α × List α) → List (List α) := fun q =>
        if stop (selected ++ [q.1]) then
          (lowerFailureTerms stop fuel (selected ++ [q.1]) q.2).map
            (fun t => q.1 :: t.1)
        else [[q.1]]
      let L : (α × List α) → List (List α) := fun q =>
        (upperFailureTerms stop fuel (selected ++ [q.1]) q.2).map
          (fun t => q.1 :: t.1)
      have hupperEq :
          (upperFailureTerms stop (fuel + 1) selected remaining).map Prod.fst =
            (buchstabChildren remaining).flatMap U := by
        simp only [upperFailureTerms, List.map_flatMap]
        apply List.flatMap_congr
        intro q _hq
        simp only [U]
        split <;> simp [List.map_map, Function.comp_def]
      have hlowerEq :
          (lowerFailureTerms stop (fuel + 1) selected remaining).map Prod.fst =
            (buchstabChildren remaining).flatMap L := by
        simp only [lowerFailureTerms, List.map_flatMap]
        apply List.flatMap_congr
        intro q _hq
        simp [L, List.map_map, Function.comp_def]
      have hchildren :
          (buchstabChildren remaining).Pairwise
            (fun q q' => q.1 ≠ q'.1) := by
        have hmapped :
            ((buchstabChildren remaining).map Prod.fst).Nodup := by
          simpa using hrem
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hmapped
        exact hmapped
      have hUnodup : ∀ q ∈ buchstabChildren remaining, (U q).Nodup := by
        intro q hq
        have hqnodup : q.2.Nodup :=
          hrem.sublist (buchstabChild_suffix_isSuffix hq).sublist
        have hi := ih (selected ++ [q.1]) q.2 hqnodup
        simp only [U]
        split
        · simpa only [List.map_map, Function.comp_def] using
            (List.nodup_map_iff
              (fun _ _ h => List.cons.inj h |>.2)).mpr hi.2
        · simp
      have hLnodup : ∀ q ∈ buchstabChildren remaining, (L q).Nodup := by
        intro q hq
        have hqnodup : q.2.Nodup :=
          hrem.sublist (buchstabChild_suffix_isSuffix hq).sublist
        have hi := ih (selected ++ [q.1]) q.2 hqnodup
        simp only [L]
        simpa only [List.map_map, Function.comp_def] using
          (List.nodup_map_iff
            (fun _ _ h => List.cons.inj h |>.2)).mpr hi.1
      have hUhead : ∀ q, ∀ c ∈ U q, ∃ tail, c = q.1 :: tail := by
        intro q c hc
        simp only [U] at hc
        split at hc
        · obtain ⟨t, _ht, rfl⟩ := List.mem_map.mp hc
          exact ⟨t.1, rfl⟩
        · simp only [List.mem_singleton] at hc
          subst c
          exact ⟨[], rfl⟩
      have hLhead : ∀ q, ∀ c ∈ L q, ∃ tail, c = q.1 :: tail := by
        intro q c hc
        obtain ⟨t, _ht, rfl⟩ := List.mem_map.mp hc
        exact ⟨t.1, rfl⟩
      rw [hupperEq, hlowerEq]
      constructor
      · apply List.nodup_flatMap.mpr
        refine ⟨hUnodup, hchildren.imp ?_⟩
        intro q q' hqq'
        change List.Disjoint (U q) (U q')
        rw [List.disjoint_left]
        intro c hc hc'
        obtain ⟨ct, hcEq⟩ := hUhead q c hc
        obtain ⟨dt, hcEq'⟩ := hUhead q' c hc'
        exact hqq' (List.cons.inj (hcEq.symm.trans hcEq')).1
      · apply List.nodup_flatMap.mpr
        refine ⟨hLnodup, hchildren.imp ?_⟩
        intro q q' hqq'
        change List.Disjoint (L q) (L q')
        rw [List.disjoint_left]
        intro c hc hc'
        obtain ⟨ct, hcEq⟩ := hLhead q c hc
        obtain ⟨dt, hcEq'⟩ := hLhead q' c hc'
        exact hqq' (List.cons.inj (hcEq.symm.trans hcEq')).1

/-- Selected chains at one exact depth, forgetting their terminal suffixes. -/
def failureChainsAtDepth {α : Type*}
    (terms : List (List α × List α)) (r : ℕ) : List (List α) :=
  (terms.map Prod.fst).filter fun c => c.length = r

theorem upper_failureChainsAtDepth_nodup {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    (hrem : remaining.Nodup) (r : ℕ) :
    (failureChainsAtDepth
      (upperFailureTerms stop fuel selected remaining) r).Nodup :=
  (failureTerms_chains_nodup stop fuel selected remaining hrem).1.filter _

theorem lower_failureChainsAtDepth_nodup {α : Type*}
    (stop : List α → Bool) (fuel : ℕ) (selected remaining : List α)
    (hrem : remaining.Nodup) (r : ℕ) :
    (failureChainsAtDepth
      (lowerFailureTerms stop fuel selected remaining) r).Nodup :=
  (failureTerms_chains_nodup stop fuel selected remaining hrem).2.filter _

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

/-- Chain-product mass at one exact depth, before inserting the terminal
Euler-product factor. -/
def failureChainMassAtDepth {α : Type*} (x : α → ℝ)
    (terms : List (List α × List α)) (r : ℕ) : ℝ :=
  ((failureChainsAtDepth terms r).map fun c => (c.map x).prod).sum

/-- The list-filter presentation of the already-exported `depthFailureMass`.
Unlike its `zipIdx` definition, this form is convenient for termwise bounds. -/
def failureTermMassAtDepth {α : Type*} (x : α → ℝ)
    (terms : List (List α × List α)) (r : ℕ) : ℝ :=
  ((terms.filter fun t => t.1.length = r).map fun t =>
    (t.1.map x).prod * buchstabProduct x t.2).sum

theorem depthFailureMass_eq_failureTermMassAtDepth {α : Type*}
    (x : α → ℝ) (terms : List (List α × List α)) (r : ℕ) :
    depthFailureMass x terms r = failureTermMassAtDepth x terms r := by
  classical
  unfold depthFailureMass failureTermMassAtDepth
  let F : (List α × List α) → ℝ := fun t =>
    (t.1.map x).prod * buchstabProduct x t.2
  have hnodup : terms.zipIdx.Nodup :=
    List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd terms)
  have hfilter :
      (terms.zipIdx.toFinset.filter fun z => z.1.1.length = r) =
        (terms.zipIdx.filter fun z => z.1.1.length = r).toFinset := by
    ext z
    simp
  rw [hfilter, List.sum_toFinset (fun z => F z.1) (hnodup.filter _)]
  have hzipAux : ∀ (l : List (List α × List α)) (n : ℕ),
      ((l.zipIdx n).filter fun z => z.1.1.length = r).map
          (fun z => F z.1) =
        (l.filter fun t => t.1.length = r).map F := by
    intro l
    induction l with
    | nil => intro n; simp
    | cons a l ih =>
        intro n
        simp only [List.zipIdx, List.filter_cons]
        split <;> simp [ih]
  exact congrArg List.sum (hzipAux terms 0)

theorem depthFailureMass_le_mul_failureChainMassAtDepth {α : Type*}
    (x : α → ℝ) (hx : ∀ a, 0 ≤ x a)
    (terms : List (List α × List α)) (r : ℕ) (B : ℝ)
    (hsuffix : ∀ t ∈ terms, t.1.length = r →
      buchstabProduct x t.2 ≤ B) :
    depthFailureMass x terms r ≤ B * failureChainMassAtDepth x terms r := by
  rw [depthFailureMass_eq_failureTermMassAtDepth]
  unfold failureTermMassAtDepth failureChainMassAtDepth failureChainsAtDepth
  rw [List.filter_map]
  calc
    ((terms.filter fun t => t.1.length = r).map fun t =>
        (t.1.map x).prod * buchstabProduct x t.2).sum ≤
        ((terms.filter fun t => t.1.length = r).map fun t =>
          B * (t.1.map x).prod).sum := by
      apply List.sum_le_sum
      intro t ht
      simp only [List.mem_filter] at ht
      have hlen : t.1.length = r := by
        simpa only [decide_eq_true_eq] using ht.2
      rw [mul_comm (t.1.map x).prod]
      exact mul_le_mul_of_nonneg_right (hsuffix t ht.1 hlen)
        (List.prod_nonneg fun y hy => by
          obtain ⟨a, _ha, rfl⟩ := List.mem_map.mp hy
          exact hx a)
    _ = B *
        (((terms.filter fun t => t.1.length = r).map fun t =>
          (t.1.map x).prod).sum) := by
      exact List.sum_map_mul_left _ _ B
    _ = B *
        (((terms.filter ((fun c => c.length = r) ∘ Prod.fst)).map Prod.fst).map
          (fun c => (c.map x).prod)).sum := by
      simp [List.map_map, Function.comp_def]

end BetaSieveFundamental

end

/-! ### Upstream module `ErdosProblems/Erdos851/FiniteCombinatorialSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A finite combinatorial lower sieve

This file isolates the stopping identity behind the lower half of the
Rosser--Iwaniec combinatorial sieve.  The list of local factors is written in
increasing order.  Thus the prefixes of the usual decreasing chain are the
suffixes of a selected sublist.
-/

namespace FiniteCombinatorialSieve

variable {ι : Type*}

private theorem sum_sublists_cons (f : List ι → ℝ) (p : ι) (P : List ι) :
    ((p :: P).sublists.map f).sum =
      (P.sublists.map f).sum + (P.sublists.map fun s => f (p :: s)).sum := by
  have hp := (List.sublists_cons_perm_append p P).map f
  simpa [List.map_append, Function.comp_def] using hp.sum_eq

/-- A selected increasing chain is lower-admissible when every even suffix
passes the stopping predicate.  These suffixes are exactly the even prefixes
when the chain is read in decreasing order. -/
def LowerAdmissible (A : List ι → Prop) : List ι → Prop
  | [] => True
  | p :: ps =>
      LowerAdmissible A ps ∧ (Even (p :: ps).length → A (p :: ps))

@[simp] theorem lowerAdmissible_nil (A : List ι → Prop) :
    LowerAdmissible A [] := by
  simp [LowerAdmissible]

@[simp] theorem lowerAdmissible_cons (A : List ι → Prop) (p : ι) (ps : List ι) :
    LowerAdmissible A (p :: ps) ↔
      LowerAdmissible A ps ∧ (Even (p :: ps).length → A (p :: ps)) := by
  rfl

/-- The beta-sieve stopping test, expressed on an increasing chain.  If `p`
is its smallest element, this is the usual decreasing-chain condition
`p₁⋯p_{r-1} p_r^(β+1) ≤ D`. -/
def rosserStoppingPredicate (β D : ℕ) : List ℕ → Prop
  | [] => True
  | p :: ps => ps.prod * p ^ (β + 1) ≤ D

/-- Product of the local weights along a selected chain. -/
def chainWeight (g : ι → ℝ) (s : List ι) : ℝ :=
  (s.map g).prod

@[simp] theorem chainWeight_nil (g : ι → ℝ) : chainWeight g [] = 1 := by
  simp [chainWeight]

@[simp] theorem chainWeight_cons (g : ι → ℝ) (p : ι) (ps : List ι) :
    chainWeight g (p :: ps) = g p * chainWeight g ps := by
  simp [chainWeight]

/-- The lower combinatorial-sieve main term: sum `(-1)^|s| g(s)` over all
lower-admissible selected sublists. -/
noncomputable def lowerTerm (A : List ι → Prop) (g : ι → ℝ)
    (s : List ι) : ℝ := by
  classical
  exact if LowerAdmissible A s
    then (-1 : ℝ) ^ s.length * chainWeight g s else 0

noncomputable def lowerMainTerm (A : List ι → Prop) (g : ι → ℝ)
    (P : List ι) : ℝ := by
  exact (P.sublists.map (lowerTerm A g)).sum

/-- The summand belonging to a boundary chain whose smallest factor is `p`. -/
noncomputable def lowerBoundaryTerm (A : List ι → Prop) (g : ι → ℝ)
    (p : ι) (s : List ι) : ℝ := by
  classical
  exact if LowerAdmissible A s ∧ Odd s.length ∧ ¬ A (p :: s)
    then chainWeight g s else 0

/-- At the smallest local factor `p`, this is the mass of odd admissible
tails for which adjoining `p` creates the first failed even stopping test. -/
noncomputable def lowerBoundaryMassAt (A : List ι → Prop) (g : ι → ℝ)
    (p : ι) (P : List ι) : ℝ := by
  exact (P.sublists.map (lowerBoundaryTerm A g p)).sum

/-- Total lower boundary error.  Earlier boundary chains are multiplied by
`1-g(p)` when a new smaller factor is inserted; the second summand consists
of the new boundary chains ending at `p`. -/
noncomputable def lowerBoundaryError (A : List ι → Prop) (g : ι → ℝ) :
    List ι → ℝ
  | [] => 0
  | p :: P =>
      (1 - g p) * lowerBoundaryError A g P +
        g p * lowerBoundaryMassAt A g p P

/-- The corresponding finite Euler product. -/
def finiteEulerProduct (g : ι → ℝ) (P : List ι) : ℝ :=
  (P.map fun p => 1 - g p).prod

@[simp] theorem lowerMainTerm_nil (A : List ι → Prop) (g : ι → ℝ) :
    lowerMainTerm A g [] = 1 := by
  simp [lowerMainTerm, lowerTerm, chainWeight, LowerAdmissible]

@[simp] theorem lowerBoundaryError_nil (A : List ι → Prop) (g : ι → ℝ) :
    lowerBoundaryError A g [] = 0 := by
  rfl

@[simp] theorem finiteEulerProduct_nil (g : ι → ℝ) :
    finiteEulerProduct g [] = 1 := by
  simp [finiteEulerProduct]

@[simp] theorem finiteEulerProduct_cons (g : ι → ℝ) (p : ι) (P : List ι) :
    finiteEulerProduct g (p :: P) =
      (1 - g p) * finiteEulerProduct g P := by
  simp [finiteEulerProduct]

private theorem lowerTerm_add_cons (A : List ι → Prop) (g : ι → ℝ)
    (p : ι) (s : List ι) :
    lowerTerm A g s + lowerTerm A g (p :: s) =
      (1 - g p) * lowerTerm A g s - g p * lowerBoundaryTerm A g p s := by
  classical
  by_cases hadm : LowerAdmissible A s
  · by_cases heven : Even s.length
    · have hnotOdd : ¬ Odd s.length := Nat.not_odd_iff_even.mpr heven
      simp [lowerTerm, lowerBoundaryTerm, hadm, heven, hnotOdd,
        heven.neg_one_pow, chainWeight_cons]
      ring
    · have hodd : Odd s.length := Nat.not_even_iff_odd.mp heven
      by_cases hA : A (p :: s)
      · simp [lowerTerm, lowerBoundaryTerm, hadm, hodd, hA,
          hodd.neg_one_pow, chainWeight_cons]
        ring
      · simp [lowerTerm, lowerBoundaryTerm, hadm, hodd, hA,
          hodd.neg_one_pow]
        ring
  · have hnotCons : ¬ LowerAdmissible A (p :: s) := by
      simp only [lowerAdmissible_cons, not_and_or]
      exact Or.inl hadm
    simp [lowerTerm, lowerBoundaryTerm, hadm, hnotCons]

/-- The cancellation at the smallest factor.  A tail of even length cancels
unconditionally with the same tail with `p` adjoined.  A tail of odd length
also cancels unless adjoining `p` fails the new even stopping test. -/
theorem lowerMainTerm_cons (A : List ι → Prop) (g : ι → ℝ)
    (p : ι) (P : List ι) :
    lowerMainTerm A g (p :: P) =
      (1 - g p) * lowerMainTerm A g P -
        g p * lowerBoundaryMassAt A g p P := by
  classical
  simp only [lowerMainTerm, lowerBoundaryMassAt]
  rw [sum_sublists_cons]
  generalize P.sublists = L
  induction L with
  | nil => simp
  | cons s L ih =>
      simp only [List.map_cons, List.sum_cons]
      have hs := lowerTerm_add_cons A g p s
      let a := lowerTerm A g s
      let b := lowerTerm A g (p :: s)
      let c := lowerBoundaryTerm A g p s
      let u := (L.map (lowerTerm A g)).sum
      let v := (L.map fun t => lowerTerm A g (p :: t)).sum
      let w := (L.map (lowerBoundaryTerm A g p)).sum
      change a + u + (b + v) = (1 - g p) * (a + u) - g p * (c + w)
      change a + b = (1 - g p) * a - g p * c at hs
      change u + v = (1 - g p) * u - g p * w at ih
      rw [show a + u + (b + v) = (a + b) + (u + v) by ring, hs, ih]
      ring

/-- The weighted mass of every chain is nonnegative when all local weights
are nonnegative. -/
theorem chainWeight_nonneg (g : ι → ℝ) (hg : ∀ p, 0 ≤ g p) (s : List ι) :
    0 ≤ chainWeight g s := by
  induction s with
  | nil => simp
  | cons p s ih =>
      rw [chainWeight_cons]
      exact mul_nonneg (hg p) ih

/-- Boundary mass created at a single smallest factor is nonnegative. -/
theorem lowerBoundaryMassAt_nonneg (A : List ι → Prop) (g : ι → ℝ)
    (hg : ∀ p, 0 ≤ g p) (p : ι) (P : List ι) :
    0 ≤ lowerBoundaryMassAt A g p P := by
  classical
  unfold lowerBoundaryMassAt
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  by_cases hboundary : LowerAdmissible A s ∧ Odd s.length ∧ ¬ A (p :: s)
  · simp only [lowerBoundaryTerm, if_pos hboundary]
    exact chainWeight_nonneg g hg s
  · simp [lowerBoundaryTerm, hboundary]

/-- Proposition 14(iii), lower side: the stopped main term is exactly the
full Euler product minus the total mass of the even stopping boundary. -/
theorem lowerMainTerm_eq_euler_sub_boundary
    (A : List ι → Prop) (g : ι → ℝ) (P : List ι) :
    lowerMainTerm A g P =
      finiteEulerProduct g P - lowerBoundaryError A g P := by
  induction P with
  | nil => simp
  | cons p P ih =>
      rw [lowerMainTerm_cons, finiteEulerProduct_cons]
      simp only [lowerBoundaryError]
      rw [ih]
      ring

/-- If `0 ≤ g(p) ≤ 1`, all boundary chains in the exact identity have
nonnegative mass. -/
theorem lowerBoundaryError_nonneg
    (A : List ι → Prop) (g : ι → ℝ)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) (P : List ι) :
    0 ≤ lowerBoundaryError A g P := by
  induction P with
  | nil => simp
  | cons p P ih =>
      simp only [lowerBoundaryError]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr (hg1 p)) ih)
        (mul_nonneg (hg0 p) (lowerBoundaryMassAt_nonneg A g hg0 p P))

/-- Weighted lower combinatorial-sieve inequality. -/
theorem lowerMainTerm_le_euler
    (A : List ι → Prop) (g : ι → ℝ)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) (P : List ι) :
    lowerMainTerm A g P ≤ finiteEulerProduct g P := by
  rw [lowerMainTerm_eq_euler_sub_boundary]
  exact sub_le_self _ (lowerBoundaryError_nonneg A g hg0 hg1 P)

/-- Local `0/1` weight attached to a bad event. -/
def eventWeight (bad : ι → Prop) [DecidablePred bad] (p : ι) : ℝ :=
  if bad p then 1 else 0

/-- For event weights the Euler product is precisely the indicator that no
bad event occurs. -/
theorem finiteEulerProduct_eventWeight (bad : ι → Prop) [DecidablePred bad]
    (P : List ι) :
    finiteEulerProduct (eventWeight bad) P =
      if ∀ p ∈ P, ¬ bad p then 1 else 0 := by
  induction P with
  | nil => simp [finiteEulerProduct]
  | cons p P ih =>
      rw [finiteEulerProduct_cons, ih]
      by_cases hp : bad p
      · simp [eventWeight, hp]
      · simp [eventWeight, hp]

/-- Proposition 14(i), lower side, in pointwise divisor-sum form.  The left
side is the alternating sum over admissible products of bad-event
indicators; it never exceeds the indicator that no bad event occurs. -/
theorem lowerSieve_pointwise (A : List ι → Prop)
    (bad : ι → Prop) [DecidablePred bad] (P : List ι) :
    lowerMainTerm A (eventWeight bad) P ≤
      if ∀ p ∈ P, ¬ bad p then 1 else 0 := by
  rw [← finiteEulerProduct_eventWeight]
  apply lowerMainTerm_le_euler
  · intro p
    by_cases hp : bad p <;> simp [eventWeight, hp]
  · intro p
    by_cases hp : bad p <;> simp [eventWeight, hp]

/-- Rosser support lemma.  Every lower-admissible increasing chain is
supported below the sieve level `D`.  For an even chain the final stopping
test gives the result directly.  For an odd chain of length at least three,
the even tail gives it; monotonicity of the chain and `1 ≤ β` absorb the
extra smallest factor. -/
theorem prod_le_of_lowerAdmissible_rosserStoppingPredicate
    {β D : ℕ} (hβ : 1 ≤ β) (hD : 1 ≤ D) {s : List ℕ}
    (hsort : s.Pairwise (· ≤ ·))
    (hone : ∀ p ∈ s, 1 ≤ p)
    (hlevel : ∀ p ∈ s, p ≤ D)
    (hadm : LowerAdmissible (rosserStoppingPredicate β D) s) :
    s.prod ≤ D := by
  cases s with
  | nil => simpa using hD
  | cons p ps =>
      cases ps with
      | nil =>
          simpa using hlevel p (by simp)
      | cons q qs =>
          by_cases heven : Even (p :: q :: qs).length
          · have hstop := hadm.2 heven
            simp only [rosserStoppingPredicate] at hstop
            have hpPow : p ≤ p ^ (β + 1) :=
              le_self_pow (hone p (by simp)) (by omega)
            calc
              (p :: q :: qs).prod = (q :: qs).prod * p := by
                simp only [List.prod_cons]
                ring
              _ ≤ (q :: qs).prod * p ^ (β + 1) :=
                Nat.mul_le_mul_left _ hpPow
              _ ≤ D := hstop
          · have hodd : Odd (p :: q :: qs).length :=
              Nat.not_even_iff_odd.mp heven
            have hevenTail : Even (q :: qs).length := by
              rw [List.length_cons] at hodd
              exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
            have hstop := hadm.1.2 hevenTail
            simp only [rosserStoppingPredicate] at hstop
            have hpq : p ≤ q := by
              exact (List.pairwise_cons.mp hsort).1 q (by simp)
            have hqOne : 1 ≤ q := hone q (by simp)
            have hqPow : q ^ 2 ≤ q ^ (β + 1) :=
              pow_le_pow_right' hqOne (by omega)
            have hpqPow : p * q ≤ q ^ (β + 1) := by
              calc
                p * q ≤ q * q := Nat.mul_le_mul_right q hpq
                _ = q ^ 2 := by ring
                _ ≤ q ^ (β + 1) := hqPow
            calc
              (p :: q :: qs).prod = qs.prod * (p * q) := by
                simp only [List.prod_cons]
                ring
              _ ≤ qs.prod * q ^ (β + 1) :=
                Nat.mul_le_mul_left _ hpqPow
              _ ≤ D := hstop

/-! ## The mirrored upper combinatorial sieve -/

/-- A selected increasing chain is upper-admissible when every odd suffix
passes the stopping predicate.  These are precisely the odd prefixes when
the chain is read in decreasing order. -/
def UpperAdmissible (A : List ι → Prop) : List ι → Prop
  | [] => True
  | p :: ps =>
      UpperAdmissible A ps ∧ (Odd (p :: ps).length → A (p :: ps))

@[simp] theorem upperAdmissible_nil (A : List ι → Prop) :
    UpperAdmissible A [] := by
  simp [UpperAdmissible]

@[simp] theorem upperAdmissible_cons (A : List ι → Prop) (p : ι) (ps : List ι) :
    UpperAdmissible A (p :: ps) ↔
      UpperAdmissible A ps ∧ (Odd (p :: ps).length → A (p :: ps)) := by
  rfl

/-- One summand of the upper combinatorial-sieve main term. -/
noncomputable def upperTerm (A : List ι → Prop) (g : ι → ℝ)
    (s : List ι) : ℝ := by
  classical
  exact if UpperAdmissible A s
    then (-1 : ℝ) ^ s.length * chainWeight g s else 0

/-- The upper main term, summed over all upper-admissible selected sublists. -/
noncomputable def upperMainTerm (A : List ι → Prop) (g : ι → ℝ)
    (P : List ι) : ℝ :=
  (P.sublists.map (upperTerm A g)).sum

/-- The summand belonging to a failed odd boundary chain whose smallest
factor is `p`. -/
noncomputable def upperBoundaryTerm (A : List ι → Prop) (g : ι → ℝ)
    (p : ι) (s : List ι) : ℝ := by
  classical
  exact if UpperAdmissible A s ∧ Even s.length ∧ ¬ A (p :: s)
    then chainWeight g s else 0

/-- Mass of the new failed odd boundary chains ending at the smallest factor
`p`. -/
noncomputable def upperBoundaryMassAt (A : List ι → Prop) (g : ι → ℝ)
    (p : ι) (P : List ι) : ℝ :=
  (P.sublists.map (upperBoundaryTerm A g p)).sum

/-- Total upper boundary error. -/
noncomputable def upperBoundaryError (A : List ι → Prop) (g : ι → ℝ) :
    List ι → ℝ
  | [] => 0
  | p :: P =>
      (1 - g p) * upperBoundaryError A g P +
        g p * upperBoundaryMassAt A g p P

@[simp] theorem upperMainTerm_nil (A : List ι → Prop) (g : ι → ℝ) :
    upperMainTerm A g [] = 1 := by
  simp [upperMainTerm, upperTerm, chainWeight, UpperAdmissible]

@[simp] theorem upperBoundaryError_nil (A : List ι → Prop) (g : ι → ℝ) :
    upperBoundaryError A g [] = 0 := by
  rfl

private theorem upperTerm_add_cons (A : List ι → Prop) (g : ι → ℝ)
    (p : ι) (s : List ι) :
    upperTerm A g s + upperTerm A g (p :: s) =
      (1 - g p) * upperTerm A g s + g p * upperBoundaryTerm A g p s := by
  classical
  by_cases hadm : UpperAdmissible A s
  · by_cases hodd : Odd s.length
    · have hnotEven : ¬ Even s.length := Nat.not_even_iff_odd.mpr hodd
      simp [upperTerm, upperBoundaryTerm, hadm, hodd, hnotEven,
        hodd.neg_one_pow, chainWeight_cons]
      ring
    · have heven : Even s.length := Nat.not_odd_iff_even.mp hodd
      by_cases hA : A (p :: s)
      · simp [upperTerm, upperBoundaryTerm, hadm, heven, hA,
          heven.neg_one_pow, chainWeight_cons]
        ring
      · simp [upperTerm, upperBoundaryTerm, hadm, heven, hA,
          heven.neg_one_pow]
        ring
  · have hnotCons : ¬ UpperAdmissible A (p :: s) := by
      simp only [upperAdmissible_cons, not_and_or]
      exact Or.inl hadm
    simp [upperTerm, upperBoundaryTerm, hadm, hnotCons]

/-- Cancellation recurrence for the upper main term. -/
theorem upperMainTerm_cons (A : List ι → Prop) (g : ι → ℝ)
    (p : ι) (P : List ι) :
    upperMainTerm A g (p :: P) =
      (1 - g p) * upperMainTerm A g P +
        g p * upperBoundaryMassAt A g p P := by
  classical
  simp only [upperMainTerm, upperBoundaryMassAt]
  rw [sum_sublists_cons]
  generalize P.sublists = L
  induction L with
  | nil => simp
  | cons s L ih =>
      simp only [List.map_cons, List.sum_cons]
      have hs := upperTerm_add_cons A g p s
      let a := upperTerm A g s
      let b := upperTerm A g (p :: s)
      let c := upperBoundaryTerm A g p s
      let u := (L.map (upperTerm A g)).sum
      let v := (L.map fun t => upperTerm A g (p :: t)).sum
      let w := (L.map (upperBoundaryTerm A g p)).sum
      change a + u + (b + v) = (1 - g p) * (a + u) + g p * (c + w)
      change a + b = (1 - g p) * a + g p * c at hs
      change u + v = (1 - g p) * u + g p * w at ih
      rw [show a + u + (b + v) = (a + b) + (u + v) by ring, hs, ih]
      ring

/-- Every upper boundary mass is nonnegative for nonnegative local weights. -/
theorem upperBoundaryMassAt_nonneg (A : List ι → Prop) (g : ι → ℝ)
    (hg : ∀ p, 0 ≤ g p) (p : ι) (P : List ι) :
    0 ≤ upperBoundaryMassAt A g p P := by
  classical
  unfold upperBoundaryMassAt
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  by_cases hboundary : UpperAdmissible A s ∧ Even s.length ∧ ¬ A (p :: s)
  · simp only [upperBoundaryTerm, if_pos hboundary]
    exact chainWeight_nonneg g hg s
  · simp [upperBoundaryTerm, hboundary]

/-- Proposition 14(iii), upper side: the stopped main term is the full Euler
product plus the total mass of the failed odd stopping boundary. -/
theorem upperMainTerm_eq_euler_add_boundary
    (A : List ι → Prop) (g : ι → ℝ) (P : List ι) :
    upperMainTerm A g P =
      finiteEulerProduct g P + upperBoundaryError A g P := by
  induction P with
  | nil => simp
  | cons p P ih =>
      rw [upperMainTerm_cons, finiteEulerProduct_cons]
      simp only [upperBoundaryError]
      rw [ih]
      ring

/-- The total upper boundary error is nonnegative when `0 ≤ g(p) ≤ 1`. -/
theorem upperBoundaryError_nonneg
    (A : List ι → Prop) (g : ι → ℝ)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) (P : List ι) :
    0 ≤ upperBoundaryError A g P := by
  induction P with
  | nil => simp
  | cons p P ih =>
      simp only [upperBoundaryError]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr (hg1 p)) ih)
        (mul_nonneg (hg0 p) (upperBoundaryMassAt_nonneg A g hg0 p P))

/-- Weighted upper combinatorial-sieve inequality. -/
theorem euler_le_upperMainTerm
    (A : List ι → Prop) (g : ι → ℝ)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) (P : List ι) :
    finiteEulerProduct g P ≤ upperMainTerm A g P := by
  rw [upperMainTerm_eq_euler_add_boundary]
  exact le_add_of_nonneg_right (upperBoundaryError_nonneg A g hg0 hg1 P)

/-- Proposition 14(i), upper side, in pointwise divisor-sum form. -/
theorem upperSieve_pointwise (A : List ι → Prop)
    (bad : ι → Prop) [DecidablePred bad] (P : List ι) :
    (if ∀ p ∈ P, ¬ bad p then 1 else 0) ≤
      upperMainTerm A (eventWeight bad) P := by
  rw [← finiteEulerProduct_eventWeight]
  apply euler_le_upperMainTerm
  · intro p
    by_cases hp : bad p <;> simp [eventWeight, hp]
  · intro p
    by_cases hp : bad p <;> simp [eventWeight, hp]

/-- Upper Rosser support lemma.  An upper-admissible chain is supported below
`D`: an odd chain supplies its own stopping test, while for an even chain the
odd tail supplies the test and sortedness absorbs the extra smallest factor. -/
theorem prod_le_of_upperAdmissible_rosserStoppingPredicate
    {β D : ℕ} (hβ : 1 ≤ β) (hD : 1 ≤ D) {s : List ℕ}
    (hsort : s.Pairwise (· ≤ ·))
    (hone : ∀ p ∈ s, 1 ≤ p)
    (hadm : UpperAdmissible (rosserStoppingPredicate β D) s) :
    s.prod ≤ D := by
  cases s with
  | nil => simpa using hD
  | cons p ps =>
      cases ps with
      | nil =>
          have hodd : Odd [p].length := by simp
          have hstop := hadm.2 hodd
          simp only [rosserStoppingPredicate, List.prod_nil, one_mul] at hstop
          simpa using (le_self_pow (hone p (by simp)) (by omega)).trans hstop
      | cons q qs =>
          by_cases hodd : Odd (p :: q :: qs).length
          · have hstop := hadm.2 hodd
            simp only [rosserStoppingPredicate] at hstop
            have hpPow : p ≤ p ^ (β + 1) :=
              le_self_pow (hone p (by simp)) (by omega)
            calc
              (p :: q :: qs).prod = (q :: qs).prod * p := by
                simp only [List.prod_cons]
                ring
              _ ≤ (q :: qs).prod * p ^ (β + 1) :=
                Nat.mul_le_mul_left _ hpPow
              _ ≤ D := hstop
          · have heven : Even (p :: q :: qs).length :=
              Nat.not_odd_iff_even.mp hodd
            have hoddTail : Odd (q :: qs).length := by
              rw [List.length_cons] at heven
              exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
            have hstop := hadm.1.2 hoddTail
            simp only [rosserStoppingPredicate] at hstop
            have hpq : p ≤ q :=
              (List.pairwise_cons.mp hsort).1 q (by simp)
            have hqOne : 1 ≤ q := hone q (by simp)
            have hqPow : q ^ 2 ≤ q ^ (β + 1) :=
              pow_le_pow_right' hqOne (by omega)
            have hpqPow : p * q ≤ q ^ (β + 1) := by
              calc
                p * q ≤ q * q := Nat.mul_le_mul_right q hpq
                _ = q ^ 2 := by ring
                _ ≤ q ^ (β + 1) := hqPow
            calc
              (p :: q :: qs).prod = qs.prod * (p * q) := by
                simp only [List.prod_cons]
                ring
              _ ≤ qs.prod * q ^ (β + 1) :=
                Nat.mul_le_mul_left _ hpqPow
              _ ≤ D := hstop

end FiniteCombinatorialSieve

end

/-! ### Upstream module `UnitFractions/ForMathlib/IntegralRPow.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

lemma chebyshev_second_nonneg : 0 ≤ chebyshev_second := by
  intro x
  exact Chebyshev.psi_nonneg x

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

/-- Primes in the half-open sieve interval `(z, y]`. -/
def sievePrimes (z y : ℕ) : Finset ℕ :=
  (Finset.Ioc z y).filter Nat.Prime

/-- The one-shift local sieve density. -/
noncomputable def oneShiftDensity (p : ℕ) : ℝ :=
  (p : ℝ)⁻¹

/-- The two-shift local sieve density for shifts separated by `h`. -/
noncomputable def pairShiftDensity (h p : ℕ) : ℝ :=
  if p ∣ h then (p : ℝ)⁻¹ else 2 * (p : ℝ)⁻¹

/-- A finite local Euler product over primes in `(z,y]`. -/
def localEulerProduct (g : ℕ → ℝ) (z y : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes z y, (1 - g p)

/-- The corresponding inverse Euler product. -/
noncomputable def inverseLocalEulerProduct (g : ℕ → ℝ) (z y : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes z y, (1 - g p)⁻¹

/-- The usual truncated singular factor for a difference `h`. -/
noncomputable def singularFactor (h z y : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes z y,
    if p ∣ h then (p : ℝ) / ((p : ℝ) - 1) else 1

/-- The exact local correction after extracting two one-shift factors. -/
noncomputable def pairDirectCorrection (h p : ℕ) : ℝ :=
  if p ∣ h then (p : ℝ) / ((p : ℝ) - 1)
  else 1 - (((p : ℝ) - 1) ^ 2)⁻¹

theorem mem_sievePrimes {z y p : ℕ} :
    p ∈ sievePrimes z y ↔ z < p ∧ p ≤ y ∧ p.Prime := by
  simp [sievePrimes, and_assoc]

theorem oneShiftDensity_pos {p : ℕ} (hp : p.Prime) :
    0 < oneShiftDensity p := by
  simp only [oneShiftDensity]
  exact inv_pos.mpr (by exact_mod_cast hp.pos)

theorem oneShiftDensity_lt_one {p : ℕ} (hp : p.Prime) :
    oneShiftDensity p < 1 := by
  simp only [oneShiftDensity]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem pairShiftDensity_pos {h p : ℕ} (hp : p.Prime) :
    0 < pairShiftDensity h p := by
  simp only [pairShiftDensity]
  split_ifs
  · exact inv_pos.mpr (by exact_mod_cast hp.pos)
  · exact mul_pos (by norm_num) (inv_pos.mpr (by exact_mod_cast hp.pos))

theorem pairShiftDensity_lt_one {h p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) : pairShiftDensity h p < 1 := by
  simp only [pairShiftDensity]
  split_ifs
  · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  · have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).2 hpR

theorem oneShift_localFactor_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 - oneShiftDensity p :=
  sub_pos.mpr (oneShiftDensity_lt_one hp)

theorem pairShift_localFactor_pos {h p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) : 0 < 1 - pairShiftDensity h p :=
  sub_pos.mpr (pairShiftDensity_lt_one hp hp2)

theorem oneShift_localEulerProduct_pos {z y : ℕ} :
    0 < localEulerProduct oneShiftDensity z y := by
  apply Finset.prod_pos
  intro p hp
  exact oneShift_localFactor_pos (mem_sievePrimes.mp hp).2.2

theorem pairShift_localEulerProduct_pos (h : ℕ) {z y : ℕ} (hz : 2 ≤ z) :
    0 < localEulerProduct (pairShiftDensity h) z y := by
  apply Finset.prod_pos
  intro p hp
  have hp' := mem_sievePrimes.mp hp
  exact pairShift_localFactor_pos hp'.2.2 (by omega)

/-- Exact extraction of the square of the one-shift factor from one
two-shift local factor. -/
theorem pairShift_localFactor_eq {h p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    1 - pairShiftDensity h p =
      (1 - oneShiftDensity p) ^ 2 * pairDirectCorrection h p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpR1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpm1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr hpR1).ne'
  simp only [pairShiftDensity, oneShiftDensity, pairDirectCorrection]
  split_ifs
  all_goals field_simp [hpR.ne', hpm1] <;> ring

/-- Exact finite-product form of the pair singular-series decomposition. -/
theorem pairShift_localEulerProduct_eq (h : ℕ) {z y : ℕ} (hz : 2 ≤ z) :
    localEulerProduct (pairShiftDensity h) z y =
      localEulerProduct oneShiftDensity z y ^ 2 *
        ∏ p ∈ sievePrimes z y, pairDirectCorrection h p := by
  simp only [localEulerProduct]
  calc
    (∏ p ∈ sievePrimes z y, (1 - pairShiftDensity h p)) =
        ∏ p ∈ sievePrimes z y,
          ((1 - oneShiftDensity p) ^ 2 * pairDirectCorrection h p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' := mem_sievePrimes.mp hp
      exact pairShift_localFactor_eq hp'.2.2 (by omega)
    _ = (∏ p ∈ sievePrimes z y, (1 - oneShiftDensity p) ^ 2) *
          ∏ p ∈ sievePrimes z y, pairDirectCorrection h p := by
      rw [Finset.prod_mul_distrib]
    _ = (∏ p ∈ sievePrimes z y, (1 - oneShiftDensity p)) ^ 2 *
          ∏ p ∈ sievePrimes z y, pairDirectCorrection h p := by
      rw [Finset.prod_pow]

theorem pairDirectCorrection_nonneg {h p : ℕ} (hp2 : 2 < p) :
    0 ≤ pairDirectCorrection h p := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
  simp only [pairDirectCorrection]
  split_ifs
  · exact div_nonneg (by positivity) (by linarith)
  · have hpm1 : (1 : ℝ) < (p : ℝ) - 1 := by linarith
    have hinv : (((p : ℝ) - 1) ^ 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ hpm1 (by norm_num))
    linarith

theorem pairDirectCorrection_le_singularLocal {h p : ℕ} :
    pairDirectCorrection h p ≤
      (if p ∣ h then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
  simp only [pairDirectCorrection]
  split_ifs
  · exact le_rfl
  · exact sub_le_self _ (inv_nonneg.mpr (sq_nonneg _))

/-- The two-shift local Euler product is at most the square of the one-shift
product times the truncated singular factor. -/
theorem pairShift_localEulerProduct_le (h : ℕ) {z y : ℕ} (hz : 2 ≤ z) :
    localEulerProduct (pairShiftDensity h) z y ≤
      localEulerProduct oneShiftDensity z y ^ 2 * singularFactor h z y := by
  rw [pairShift_localEulerProduct_eq h hz, singularFactor]
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod
    · intro p hp
      exact pairDirectCorrection_nonneg (by
        have hp' := mem_sievePrimes.mp hp
        omega)
    · intro p hp
      exact pairDirectCorrection_le_singularLocal
  · exact sq_nonneg _

/-! ## Uniform second-order correction -/

/-- The second-order loss incurred when a two-shift inverse factor is
majorized by the square of the one-shift inverse factor. -/
noncomputable def secondOrderCorrection (p : ℕ) : ℝ :=
  1 + ((p : ℝ) * ((p : ℝ) - 2))⁻¹

theorem one_le_secondOrderCorrection {p : ℕ} (hp2 : 2 < p) :
    1 ≤ secondOrderCorrection p := by
  have hpR2 : (2 : ℝ) < p := by exact_mod_cast hp2
  simp only [secondOrderCorrection]
  exact le_add_of_nonneg_right
    (inv_nonneg.mpr (mul_nonneg (by positivity) (by linarith)))

/-- For every prime above `2`, a pair inverse factor is bounded by two
one-shift inverse factors and one second-order correction. -/
theorem pairShift_inverseLocalFactor_le {h p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    (1 - pairShiftDensity h p)⁻¹ ≤
      (1 - oneShiftDensity p)⁻¹ ^ 2 * secondOrderCorrection p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpR2 : (2 : ℝ) < p := by exact_mod_cast hp2
  have honePos : 0 < 1 - (p : ℝ)⁻¹ := by
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  simp only [pairShiftDensity, oneShiftDensity, secondOrderCorrection]
  split_ifs with hdiv
  · have honeInv : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      exact (one_le_inv₀ honePos).2
        (sub_le_self _ (inv_nonneg.mpr hpR.le))
    have hcorr : 1 ≤ 1 + ((p : ℝ) * ((p : ℝ) - 2))⁻¹ := by
      exact le_add_of_nonneg_right (inv_nonneg.mpr (mul_nonneg hpR.le (by linarith)))
    calc
      (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 := by
        nlinarith [inv_pos.mpr honePos]
      _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 *
          (1 + ((p : ℝ) * ((p : ℝ) - 2))⁻¹) := by
        exact le_mul_of_one_le_right (sq_nonneg _) hcorr
  · have hpairPos : 0 < 1 - 2 * (p : ℝ)⁻¹ := by
      have : 2 * (p : ℝ)⁻¹ < 1 := by
        rw [← div_eq_mul_inv]
        exact (div_lt_one hpR).2 hpR2
      linarith
    have hpm1 : 0 < (p : ℝ) - 1 := by linarith
    have hpm2 : 0 < (p : ℝ) - 2 := by linarith
    have honeEq :
        (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp [honePos.ne', hpR.ne', hpm1.ne']
    have hpairEq :
        (1 - 2 * (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 2) := by
      field_simp [hpairPos.ne', hpR.ne', hpm2.ne']
    have hcorrEq :
        1 + ((p : ℝ) * ((p : ℝ) - 2))⁻¹ =
          ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      field_simp [hpR.ne', hpm2.ne']
      ring
    apply le_of_eq
    rw [hpairEq, honeEq, hcorrEq]
    field_simp [hpR.ne', hpm1.ne', hpm2.ne']

theorem pairShift_inverseLocalEulerProduct_le (h : ℕ) {z y : ℕ}
    (hz : 2 ≤ z) :
    inverseLocalEulerProduct (pairShiftDensity h) z y ≤
      inverseLocalEulerProduct oneShiftDensity z y ^ 2 *
        ∏ p ∈ sievePrimes z y, secondOrderCorrection p := by
  simp only [inverseLocalEulerProduct]
  calc
    (∏ p ∈ sievePrimes z y, (1 - pairShiftDensity h p)⁻¹) ≤
        ∏ p ∈ sievePrimes z y,
          ((1 - oneShiftDensity p)⁻¹ ^ 2 * secondOrderCorrection p) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact (inv_nonneg.mpr (pairShift_localFactor_pos
          (mem_sievePrimes.mp hp).2.2 (by
            have hp' := mem_sievePrimes.mp hp
            omega)).le)
      · intro p hp
        exact pairShift_inverseLocalFactor_le
          (mem_sievePrimes.mp hp).2.2 (by
            have hp' := mem_sievePrimes.mp hp
            omega)
    _ = (∏ p ∈ sievePrimes z y, (1 - oneShiftDensity p)⁻¹) ^ 2 *
          ∏ p ∈ sievePrimes z y, secondOrderCorrection p := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]

/-- The correction factor is the telescoping quotient
`(p-1)^2 / (p(p-2))`. -/
theorem secondOrderCorrection_eq {p : ℕ} (hp2 : 2 < p) :
    secondOrderCorrection p =
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  have hpR : (0 : ℝ) < p := by positivity
  have hpR2 : (2 : ℝ) < p := by exact_mod_cast hp2
  simp only [secondOrderCorrection]
  field_simp [hpR.ne', (sub_pos.mpr hpR2).ne']
  ring

/-- The all-integer correction product from `3` through `k+3` telescopes. -/
theorem integerSecondOrderCorrection_formula (k : ℕ) :
    (∏ n ∈ Finset.Icc 3 (k + 3), secondOrderCorrection n) =
      2 * ((k + 2 : ℕ) : ℝ) / (k + 3 : ℕ) := by
  induction k with
  | zero =>
      norm_num [secondOrderCorrection]
  | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega,
        Finset.prod_Icc_succ_top (show 3 ≤ k + 3 + 1 by omega), ih,
        secondOrderCorrection_eq (show 2 < k + 3 + 1 by omega)]
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      have hk4 : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
      norm_num [Nat.cast_add] at hk2 hk3 hk4 ⊢
      rw [show (k : ℝ) + 3 + 1 - 2 = (k : ℝ) + 2 by ring,
        show (k : ℝ) + 3 + 1 = (k : ℝ) + 4 by ring,
        show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring]
      change
        (2 * ((k : ℝ) + 2) / ((k : ℝ) + 3)) *
            (((k : ℝ) + 3) ^ 2 /
              (((k : ℝ) + 4) * ((k : ℝ) + 2))) =
          2 * ((k : ℝ) + 3) / ((k : ℝ) + 4)
      field_simp [hk2.ne', hk3.ne', hk4.ne']

theorem integerSecondOrderCorrection_le_two {y : ℕ} (hy : 3 ≤ y) :
    (∏ n ∈ Finset.Icc 3 y, secondOrderCorrection n) ≤ 2 := by
  rw [← Nat.sub_add_cancel hy, integerSecondOrderCorrection_formula]
  have hyR : (0 : ℝ) < (((y - 3) + 3 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hyR]
  norm_num [Nat.cast_add]

/-- The prime `p⁻²` correction is uniformly bounded independently of both
endpoints of the sieve interval. -/
theorem secondOrderCorrection_product_le_two {z y : ℕ} (hz : 2 ≤ z) :
    (∏ p ∈ sievePrimes z y, secondOrderCorrection p) ≤ 2 := by
  by_cases hy : 3 ≤ y
  · calc
      (∏ p ∈ sievePrimes z y, secondOrderCorrection p) ≤
          ∏ n ∈ Finset.Icc 3 y, secondOrderCorrection n := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          have hp' := mem_sievePrimes.mp hp
          exact Finset.mem_Icc.mpr ⟨by omega, hp'.2.1⟩
        · intro p hp
          exact le_trans (by norm_num : (0 : ℝ) ≤ 1)
            (one_le_secondOrderCorrection (by
              have hp' := mem_sievePrimes.mp hp
              omega))
        · intro p hp hpnot
          exact one_le_secondOrderCorrection (by
            have hp' := Finset.mem_Icc.mp hp
            omega)
      _ ≤ 2 := integerSecondOrderCorrection_le_two hy
  · have hempty : sievePrimes z y = ∅ := by
      ext p
      simp only [mem_sievePrimes, Finset.notMem_empty, iff_false]
      omega
    simp [hempty]

/-! ## Mertens product ratios and sieve dimension -/

private theorem primeSet_decomposition {z y : ℕ} (hzy : z ≤ y) :
    ((Finset.Icc 1 z).filter Nat.Prime) ∪ sievePrimes z y =
      (Finset.Icc 1 y).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
    mem_sievePrimes]
  constructor
  · rintro (⟨⟨hp1, hpz⟩, hpPrime⟩ | ⟨hzp, hpy, hpPrime⟩)
    · exact ⟨⟨hp1, hpz.trans hzy⟩, hpPrime⟩
    · exact ⟨⟨by omega, hpy⟩, hpPrime⟩
  · rintro ⟨⟨hp1, hpy⟩, hpPrime⟩
    by_cases hpz : p ≤ z
    · exact Or.inl ⟨⟨hp1, hpz⟩, hpPrime⟩
    · exact Or.inr ⟨by omega, hpy, hpPrime⟩

private theorem primeSet_disjoint (z y : ℕ) :
    Disjoint ((Finset.Icc 1 z).filter Nat.Prime) (sievePrimes z y) := by
  rw [Finset.disjoint_left]
  intro p hpz hprange
  have hpz' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpz).1).2
  have hprange' := (mem_sievePrimes.mp hprange).1
  omega

/-- The one-shift inverse product over `(z,y]` is exactly the quotient of
the two partial Mertens products. -/
theorem oneShift_inverseLocalEulerProduct_eq {z y : ℕ} (hzy : z ≤ y) :
    inverseLocalEulerProduct oneShiftDensity z y =
      partial_euler_product y / partial_euler_product z := by
  have hprod :
      partial_euler_product z *
          inverseLocalEulerProduct oneShiftDensity z y =
        partial_euler_product y := by
    simp only [partial_euler_product, inverseLocalEulerProduct, oneShiftDensity]
    rw [← Finset.prod_union (primeSet_disjoint z y),
      primeSet_decomposition hzy]
  apply (eq_div_iff (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (partial_euler_trivial_lower_bound (n := z))))).2
  simpa [mul_comm] using hprod

/-- Weak Mertens gives the dimension-one product-ratio condition, uniformly for
all natural endpoints `2 ≤ z ≤ y`. -/
theorem exists_oneShift_dimension_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z y : ℕ, 2 ≤ z → z ≤ y →
      inverseLocalEulerProduct oneShiftDensity z y ≤
        C * (Real.log (y : ℝ) / Real.log (z : ℝ)) := by
  obtain ⟨Cu, hCu, hupper⟩ := weak_mertens_third_upper_all
  obtain ⟨Cl, hCl, hlower⟩ := weak_mertens_third_lower_all
  refine ⟨Cu / Cl, div_pos hCu hCl, ?_⟩
  intro z y hz hzy
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hz.trans hzy
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hz))
  have hlogy : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hPEPz : 0 < partial_euler_product z :=
    lt_of_lt_of_le (by norm_num) partial_euler_trivial_lower_bound
  have hupper' : partial_euler_product y ≤ Cu * Real.log (y : ℝ) := by
    simpa [Real.norm_of_nonneg hlogy,
      Real.norm_of_nonneg (zero_le_one.trans
        (partial_euler_trivial_lower_bound (n := y)))]
      using hupper (y : ℝ) hyR
  have hlower' : Cl * Real.log (z : ℝ) ≤ partial_euler_product z := by
    simpa [Real.norm_of_nonneg hlogz.le,
      Real.norm_of_nonneg (zero_le_one.trans
        (partial_euler_trivial_lower_bound (n := z)))]
      using hlower (z : ℝ) (by exact_mod_cast (show 1 ≤ z by omega))
  rw [oneShift_inverseLocalEulerProduct_eq hzy]
  calc
    partial_euler_product y / partial_euler_product z ≤
        (Cu * Real.log (y : ℝ)) / (Cl * Real.log (z : ℝ)) := by
      exact div_le_div₀ (by positivity) hupper'
        (mul_pos hCl hlogz) hlower'
    _ = (Cu / Cl) * (Real.log (y : ℝ) / Real.log (z : ℝ)) := by
      field_simp [hCl.ne', hlogz.ne']

/-- Weak Mertens plus the uniformly convergent correction gives the
dimension-two product-ratio condition for every pair of shifts. -/
theorem exists_pairShift_dimension_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ h z y : ℕ, 2 ≤ z → z ≤ y →
      inverseLocalEulerProduct (pairShiftDensity h) z y ≤
        C * (Real.log (y : ℝ) / Real.log (z : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hdimensionOne⟩ := exists_oneShift_dimension_bound
  refine ⟨2 * C ^ 2, by positivity, ?_⟩
  intro h z y hz hzy
  have hone := hdimensionOne z y hz hzy
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogy : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hratio : 0 ≤ Real.log (y : ℝ) / Real.log (z : ℝ) :=
    div_nonneg hlogy hlogz.le
  have hinv : 0 ≤ inverseLocalEulerProduct oneShiftDensity z y := by
    simp only [inverseLocalEulerProduct]
    apply Finset.prod_nonneg
    intro p hp
    exact inv_nonneg.mpr
      (oneShift_localFactor_pos (mem_sievePrimes.mp hp).2.2).le
  have htarget :
      0 ≤ C * (Real.log (y : ℝ) / Real.log (z : ℝ)) :=
    mul_nonneg hC.le hratio
  have hsquare : inverseLocalEulerProduct oneShiftDensity z y ^ 2 ≤
      (C * (Real.log (y : ℝ) / Real.log (z : ℝ))) ^ 2 :=
    (sq_le_sq₀ hinv htarget).2 hone
  calc
    inverseLocalEulerProduct (pairShiftDensity h) z y ≤
        inverseLocalEulerProduct oneShiftDensity z y ^ 2 *
          ∏ p ∈ sievePrimes z y, secondOrderCorrection p :=
      pairShift_inverseLocalEulerProduct_le h hz
    _ ≤ inverseLocalEulerProduct oneShiftDensity z y ^ 2 * 2 := by
      exact mul_le_mul_of_nonneg_left
        (secondOrderCorrection_product_le_two hz) (sq_nonneg _)
    _ ≤ (C * (Real.log (y : ℝ) / Real.log (z : ℝ))) ^ 2 * 2 := by
      exact mul_le_mul_of_nonneg_right hsquare (by norm_num)
    _ = (2 * C ^ 2) *
        (Real.log (y : ℝ) / Real.log (z : ℝ)) ^ 2 := by ring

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

namespace BetaSieveFundamental

open Erdos851.FiniteCombinatorialSieve
/-- The finite-sieve stopping predicate transported to the decreasing chains
used by `RosserCore`. -/
def descendingRosserStoppingPredicate (beta D : ℕ) (chain : List ℕ) : Prop :=
  rosserStoppingPredicate beta D chain.reverse

/-- Boolean form of `descendingRosserStoppingPredicate`, suitable for the
recursive Rosser evaluators. -/
noncomputable def descendingRosserStop (beta D : ℕ) (chain : List ℕ) : Bool := by
  classical
  exact decide (descendingRosserStoppingPredicate beta D chain)

@[simp] theorem descendingRosserStop_eq_true {beta D : ℕ} {chain : List ℕ} :
    descendingRosserStop beta D chain = true ↔
      descendingRosserStoppingPredicate beta D chain := by
  simp [descendingRosserStop]

@[simp] theorem descendingRosserStop_eq_false {beta D : ℕ} {chain : List ℕ} :
    descendingRosserStop beta D chain = false ↔
      ¬ descendingRosserStoppingPredicate beta D chain := by
  simp [descendingRosserStop]

/-- On a nonempty decreasing chain, the transported predicate puts the large
power on the final (and hence smallest) selected prime. -/
theorem descendingRosserStoppingPredicate_append_singleton
    (beta D q : ℕ) (head : List ℕ) :
    descendingRosserStoppingPredicate beta D (head ++ [q]) ↔
      head.prod * q ^ (beta + 1) ≤ D := by
  simp [descendingRosserStoppingPredicate, rosserStoppingPredicate]

/-- Every explicit first-failure term really ends at a prefix on which the
Boolean stopping test is false.  The statement is simultaneous for the upper
and lower recursions because those recursions alternate. -/
theorem failureTerms_final_failure {alpha : Type*} (stop : List alpha → Bool) :
    ∀ (fuel : ℕ) (selected remaining : List alpha),
      (∀ t ∈ upperFailureTerms stop fuel selected remaining,
          stop (selected ++ t.1) = false) ∧
        (∀ t ∈ lowerFailureTerms stop fuel selected remaining,
          stop (selected ++ t.1) = false) := by
  intro fuel
  induction fuel with
  | zero =>
      intro selected remaining
      simp [upperFailureTerms, lowerFailureTerms]
  | succ fuel ih =>
      intro selected remaining
      constructor
      · intro t ht
        simp only [upperFailureTerms, List.mem_flatMap] at ht
        obtain ⟨q, _hq, ht⟩ := ht
        cases hstop : stop (selected ++ [q.1])
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte,
              List.mem_singleton] at ht
          subst t
          simpa using hstop
        · simp only [hstop, ↓reduceIte, List.mem_map] at ht
          obtain ⟨u, hu, rfl⟩ := ht
          have hfinal := (ih (selected ++ [q.1]) q.2).2 u hu
          simpa [List.append_assoc] using hfinal
      · intro t ht
        simp only [lowerFailureTerms, List.mem_flatMap] at ht
        obtain ⟨q, _hq, ht⟩ := ht
        simp only [List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        have hfinal := (ih (selected ++ [q.1]) q.2).1 u hu
        simpa [List.append_assoc] using hfinal

/-- Root upper first-failure terms fail the transported arithmetic stopping
predicate on their selected chain. -/
theorem upperFailureTerms_not_descendingRosserStoppingPredicate
    {beta D fuel : ℕ} {remaining : List ℕ}
    {t : List ℕ × List ℕ}
    (ht : t ∈ upperFailureTerms (descendingRosserStop beta D)
      fuel [] remaining) :
    ¬ descendingRosserStoppingPredicate beta D t.1 := by
  have hfalse :=
    (failureTerms_final_failure (descendingRosserStop beta D)
      fuel [] remaining).1 t ht
  simpa using hfalse

/-- Root lower first-failure terms fail the transported arithmetic stopping
predicate on their selected chain. -/
theorem lowerFailureTerms_not_descendingRosserStoppingPredicate
    {beta D fuel : ℕ} {remaining : List ℕ}
    {t : List ℕ × List ℕ}
    (ht : t ∈ lowerFailureTerms (descendingRosserStop beta D)
      fuel [] remaining) :
    ¬ descendingRosserStoppingPredicate beta D t.1 := by
  have hfalse :=
    (failureTerms_final_failure (descendingRosserStop beta D)
      fuel [] remaining).2 t ht
  simpa using hfalse

/-! ## Smallest-prime and two-step geometry -/

/-! ## Euler-product bounds at a logarithmic cutoff -/

/-- The dimension-one Mertens estimate with its constant enlarged to be at
least one, as required by `betaDepthMajorant`. -/
theorem exists_oneShift_dimension_bound_one_le :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z y : ℕ, 2 ≤ z → z ≤ y →
      inverseLocalEulerProduct oneShiftDensity z y ≤
        A * (Real.log (y : ℝ) / Real.log (z : ℝ)) := by
  obtain ⟨C, hC, hdimension⟩ := exists_oneShift_dimension_bound
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro z y hz hzy
  have hratio : 0 ≤ Real.log (y : ℝ) / Real.log (z : ℝ) := by
    have hlogz : 0 < Real.log (z : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlogy : 0 ≤ Real.log (y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
    exact div_nonneg hlogy hlogz.le
  exact (hdimension z y hz hzy).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) hratio)

/-- The dimension-two estimate with its constant enlarged to be at least
one. -/
theorem exists_pairShift_dimension_bound_one_le :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ h z y : ℕ, 2 ≤ z → z ≤ y →
      inverseLocalEulerProduct (pairShiftDensity h) z y ≤
        A * (Real.log (y : ℝ) / Real.log (z : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hdimension⟩ := exists_pairShift_dimension_bound
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro h z y hz hzy
  have hratioSq : 0 ≤ (Real.log (y : ℝ) / Real.log (z : ℝ)) ^ 2 :=
    sq_nonneg _
  exact (hdimension h z y hz hzy).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) hratioSq)

/-! ## Concrete product-ratio depth estimates -/

end BetaSieveFundamental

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

namespace BetaSieveFundamental

private theorem sum_range_getD_eq_sum_map_take
    {alpha M : Type*} [AddCommMonoid M]
    (f : alpha → M) (fallback : alpha) (l : List alpha) :
    ∀ {n : ℕ}, n ≤ l.length →
      (∑ i ∈ Finset.range n, f (l.getD i fallback)) =
        (l.take n |>.map f).sum := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
      have hnlt : n < l.length := by omega
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [List.map_take]
      rw [List.take_add_one]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnlt]

/-- The beta-chain real functional is the logarithm of the corresponding
natural stopping product. -/
theorem betaFunctional_log_getD_eq
    {chain : List ℕ} (hlarge : ∀ q ∈ chain, 1 < q)
    {j : ℕ} (hj : j < chain.length) :
    Erdos851.BetaChainRatio.functional
        (fun i ↦ Real.log (chain.getD i 2 : ℝ)) j =
      Real.log (((chain.take j).prod * (chain.getD j 2) ^ 101 : ℕ) : ℝ) := by
  have hget : chain.getD j 2 = chain[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hprodne : ∀ x ∈ (chain.take j).map (fun q : ℕ ↦ (q : ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hqmem : q ∈ chain := List.mem_of_mem_take hq
    exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hlarge q hqmem)))
  rw [Erdos851.BetaChainRatio.functional]
  rw [sum_range_getD_eq_sum_map_take (fun q : ℕ ↦ Real.log (q : ℝ)) 2
    chain hj.le]
  rw [hget]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_list_prod]
  rw [Real.log_mul]
  · rw [Real.log_list_prod hprodne, Real.log_pow]
    simp [List.map_map, Function.comp_def]
  · exact List.prod_ne_zero (fun hz ↦ hprodne 0 hz rfl)
  · have hjlarge : 1 < chain[j] :=
      hlarge chain[j] (List.getElem_mem hj)
    apply pow_ne_zero
    exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hjlarge))

/-- A passing transported Rosser decision on a prefix of length `j+1`
becomes the non-strict beta-chain functional inequality at index `j`. -/
theorem betaFunctional_le_of_descendingRosserStop_take
    {chain : List ℕ} {y S j : ℕ}
    (hlarge : ∀ q ∈ chain, 1 < q) (_hy : 1 < y)
    (hj : j < chain.length)
    (hpass : descendingRosserStop 100 (y ^ S) (chain.take (j + 1)) = true) :
    Erdos851.BetaChainRatio.functional
        (fun i ↦ Real.log (chain.getD i 2 : ℝ)) j ≤
      (S : ℝ) * Real.log (y : ℝ) := by
  have hpred : descendingRosserStoppingPredicate 100 (y ^ S)
      (chain.take (j + 1)) := descendingRosserStop_eq_true.mp hpass
  have htake : chain.take (j + 1) = chain.take j ++ [chain[j]] :=
    (List.take_append_getElem hj).symm
  have hnat : (chain.take j).prod * chain[j] ^ 101 ≤ y ^ S := by
    rw [htake, descendingRosserStoppingPredicate_append_singleton] at hpred
    simpa using hpred
  have hcast :
      (((chain.take j).prod * chain[j] ^ 101 : ℕ) : ℝ) ≤
        ((y ^ S : ℕ) : ℝ) := by exact_mod_cast hnat
  have hleft : (0 : ℝ) <
      (((chain.take j).prod * chain[j] ^ 101 : ℕ) : ℝ) := by
    have hprod : (chain.take j).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hz
      have hzmem : 0 ∈ chain := List.mem_of_mem_take hz
      exact (Nat.not_succ_le_zero 1) (hlarge 0 hzmem)
    have hq : chain[j] ≠ 0 := by
      exact Nat.ne_of_gt (lt_trans Nat.zero_lt_one
        (hlarge chain[j] (List.getElem_mem hj)))
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero hprod (pow_ne_zero 101 hq))
  have hlog := Real.log_le_log hleft hcast
  rw [betaFunctional_log_getD_eq hlarge hj]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Nat.cast_pow, Real.log_pow] using hlog

/-- A failed transported Rosser decision on a prefix of length `j+1`
becomes the strict terminal beta-chain functional inequality. -/
theorem betaFunctional_gt_of_not_descendingRosserStop_take
    {chain : List ℕ} {y S j : ℕ}
    (hlarge : ∀ q ∈ chain, 1 < q) (hy : 1 < y)
    (hj : j < chain.length)
    (hfail : descendingRosserStop 100 (y ^ S) (chain.take (j + 1)) = false) :
    (S : ℝ) * Real.log (y : ℝ) <
      Erdos851.BetaChainRatio.functional
        (fun i ↦ Real.log (chain.getD i 2 : ℝ)) j := by
  have hnot : ¬ descendingRosserStoppingPredicate 100 (y ^ S)
      (chain.take (j + 1)) := descendingRosserStop_eq_false.mp hfail
  have htake : chain.take (j + 1) = chain.take j ++ [chain[j]] :=
    (List.take_append_getElem hj).symm
  have hnat : y ^ S < (chain.take j).prod * chain[j] ^ 101 := by
    rw [htake, descendingRosserStoppingPredicate_append_singleton] at hnot
    norm_num at hnot
    omega
  have hcast : ((y ^ S : ℕ) : ℝ) <
      (((chain.take j).prod * chain[j] ^ 101 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hleft : (0 : ℝ) < ((y ^ S : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (lt_trans Nat.zero_lt_one hy) S
  have hlog := Real.log_lt_log hleft hcast
  rw [betaFunctional_log_getD_eq hlarge hj]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Nat.cast_pow, Real.log_pow] using hlog

/-- The rigorous logarithmic cutoff furnished by a decreasing first-failure
chain.  Proper tested prefixes are recorded at lengths of the same parity as
the terminal chain; `BetaChainRatio` uses the equivalent zero-based indices.
-/
theorem log_ratio_lt_inflation_pow_of_firstFailureChain
    {chain : List ℕ} {y S : ℕ}
    (hnonempty : chain ≠ [])
    (hlarge : ∀ q ∈ chain, 1 < q)
    (hupper : ∀ q ∈ chain, q ≤ y)
    (hdesc : chain.Pairwise (fun p q ↦ q < p))
    (hS : 101 ≤ S)
    (hproper : ∀ n, 0 < n → n < chain.length →
      n % 2 = chain.length % 2 →
      descendingRosserStop 100 (y ^ S) (chain.take n) = true)
    (hterminal : descendingRosserStop 100 (y ^ S) chain = false) :
    Real.log (y : ℝ) /
        Real.log (chain.getD (chain.length - 1) 2 : ℝ) <
      Erdos851.BetaChainRatio.inflation ^ (chain.length - 1) := by
  let r := chain.length - 1
  let a : ℕ → ℝ := fun i ↦ Real.log (chain.getD i 2 : ℝ)
  have hlenpos : 0 < chain.length := by
    apply Nat.pos_of_ne_zero
    simpa [List.length_eq_zero_iff] using hnonempty
  have hfirstmem : chain[0] ∈ chain := List.getElem_mem hlenpos
  have hy : 1 < y := (hlarge chain[0] hfirstmem).trans_le
    (hupper chain[0] hfirstmem)
  have hrlt : r < chain.length := by
    dsimp [r]
    omega
  have hget (i : ℕ) (hi : i < chain.length) : chain.getD i 2 = chain[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hpos : ∀ i ≤ r, 0 < a i := by
    intro i hi
    have hil : i < chain.length := by
      dsimp [r] at hi
      omega
    have himem : chain[i] ∈ chain := List.getElem_mem hil
    have hilarge : 1 < chain[i] := hlarge chain[i] himem
    dsimp [a]
    rw [hget i hil]
    exact Real.log_pos (by exact_mod_cast hilarge)
  have hcap : ∀ i ≤ r, a i ≤ Real.log (y : ℝ) := by
    intro i hi
    have hil : i < chain.length := by
      dsimp [r] at hi
      omega
    have himem : chain[i] ∈ chain := List.getElem_mem hil
    have hiupper : chain[i] ≤ y := hupper chain[i] himem
    have hilarge : 1 < chain[i] := hlarge chain[i] himem
    dsimp [a]
    rw [hget i hil]
    apply Real.log_le_log
    · exact_mod_cast (lt_trans Nat.zero_lt_one hilarge)
    · exact_mod_cast hiupper
  have hmono : ∀ i < r, a (i + 1) ≤ a i := by
    intro i hi
    have hi0 : i < chain.length := by
      dsimp [r] at hi
      omega
    have hi1 : i + 1 < chain.length := by
      dsimp [r] at hi
      omega
    have hpq : chain[i + 1] < chain[i] :=
      (List.pairwise_iff_getElem.mp hdesc i (i + 1) hi0 hi1 (by omega))
    dsimp [a]
    rw [hget i hi0, hget (i + 1) hi1]
    apply Real.log_le_log
    · have hi1large : 1 < chain[i + 1] :=
        hlarge chain[i + 1] (List.getElem_mem hi1)
      exact_mod_cast (lt_trans Nat.zero_lt_one hi1large)
    · exact_mod_cast hpq.le
  have hproper' : ∀ j < r, j % 2 = r % 2 →
      Erdos851.BetaChainRatio.functional a j ≤
        (S : ℝ) * Real.log (y : ℝ) := by
    intro j hj hjpar
    have hjl : j < chain.length := by omega
    apply betaFunctional_le_of_descendingRosserStop_take hlarge hy hjl
    apply hproper (j + 1) (by omega) (by omega)
    dsimp [r] at hjpar
    omega
  have hterminalTake :
      descendingRosserStop 100 (y ^ S) (chain.take (r + 1)) = false := by
    have hrlen : r + 1 = chain.length := by
      dsimp [r]
      omega
    simpa [hrlen] using hterminal
  have hterminal' : (S : ℝ) * Real.log (y : ℝ) <
      Erdos851.BetaChainRatio.functional a r := by
    exact betaFunctional_gt_of_not_descendingRosserStop_take
      hlarge hy hrlt hterminalTake
  exact Erdos851.BetaChainRatio.terminal_ratio a (Real.log (y : ℝ))
    (S : ℝ) r (by exact_mod_cast hS) hpos hcap hmono hproper' hterminal'

/-- Every upper Rosser boundary term inherits the logarithmic endpoint cutoff
from its complete same-parity stopping history. -/
theorem upperFailureTerm_log_ratio_lt_betaRatio_pow
    {fuel y S : ℕ} {remaining : List ℕ} {t : List ℕ × List ℕ}
    (ht : t ∈ upperFailureTerms (descendingRosserStop 100 (y ^ S))
      fuel [] remaining)
    (hlarge : ∀ q ∈ remaining, 1 < q)
    (hupper : ∀ q ∈ remaining, q ≤ y)
    (hdesc : remaining.Pairwise (fun p q ↦ q < p))
    (hS : 101 ≤ S) :
    Real.log (y : ℝ) /
        Real.log (t.1.getD (t.1.length - 1) 2 : ℝ) <
      betaRatio ^ (t.1.length - 1) := by
  have hsub := upperFailureTerms_chain_sublist
    (descendingRosserStop 100 (y ^ S)) fuel [] remaining ht
  have htodd := upperFailureTerms_chain_length_odd
    (descendingRosserStop 100 (y ^ S)) fuel [] remaining ht
  have hnonempty : t.1 ≠ [] := by
    intro hempty
    obtain ⟨k, hk⟩ := htodd
    rw [hempty] at hk
    simp at hk
  have hproper : ∀ n, 0 < n → n < t.1.length →
      n % 2 = t.1.length % 2 →
      descendingRosserStop 100 (y ^ S) (t.1.take n) = true := by
    intro n hnpos hnlt hpar
    have hnodd : Odd n := by
      apply Nat.odd_iff.mpr
      rw [hpar]
      exact Nat.odd_iff.mp htodd
    simpa using upperFailureTerms_sameParity_prefix_passes
      (descendingRosserStop 100 (y ^ S)) fuel [] remaining ht
      hnpos hnlt hnodd
  have hterminal : descendingRosserStop 100 (y ^ S) t.1 = false := by
    simpa using upperFailureTerms_terminal_failure
      (descendingRosserStop 100 (y ^ S)) fuel [] remaining ht
  have hcut := log_ratio_lt_inflation_pow_of_firstFailureChain
    hnonempty (fun q hq ↦ hlarge q (hsub.subset hq))
    (fun q hq ↦ hupper q (hsub.subset hq))
    (hdesc.sublist hsub) hS hproper hterminal
  simpa [Erdos851.BetaChainRatio.inflation, betaRatio] using hcut

/-- Lower Rosser boundary terms satisfy the same concrete logarithmic
endpoint cutoff. -/
theorem lowerFailureTerm_log_ratio_lt_betaRatio_pow
    {fuel y S : ℕ} {remaining : List ℕ} {t : List ℕ × List ℕ}
    (ht : t ∈ lowerFailureTerms (descendingRosserStop 100 (y ^ S))
      fuel [] remaining)
    (hlarge : ∀ q ∈ remaining, 1 < q)
    (hupper : ∀ q ∈ remaining, q ≤ y)
    (hdesc : remaining.Pairwise (fun p q ↦ q < p))
    (hS : 101 ≤ S) :
    Real.log (y : ℝ) /
        Real.log (t.1.getD (t.1.length - 1) 2 : ℝ) <
      betaRatio ^ (t.1.length - 1) := by
  have hsub := lowerFailureTerms_chain_sublist
    (descendingRosserStop 100 (y ^ S)) fuel [] remaining ht
  have hteven := lowerFailureTerms_chain_length_even
    (descendingRosserStop 100 (y ^ S)) fuel [] remaining ht
  have hnonempty : t.1 ≠ [] := by
    obtain ⟨_init, _last, _before, hchain, _hrem⟩ :=
      ((failureTerms_structure (descendingRosserStop 100 (y ^ S))
        fuel [] remaining).2 t ht).2
    rw [hchain]
    simp
  have hproper : ∀ n, 0 < n → n < t.1.length →
      n % 2 = t.1.length % 2 →
      descendingRosserStop 100 (y ^ S) (t.1.take n) = true := by
    intro n hnpos hnlt hpar
    have hneven : Even n := by
      apply Nat.even_iff.mpr
      rw [hpar]
      exact Nat.even_iff.mp hteven
    simpa using lowerFailureTerms_sameParity_prefix_passes
      (descendingRosserStop 100 (y ^ S)) fuel [] remaining ht
      hnpos hnlt hneven
  have hterminal : descendingRosserStop 100 (y ^ S) t.1 = false := by
    simpa using lowerFailureTerms_terminal_failure
      (descendingRosserStop 100 (y ^ S)) fuel [] remaining ht
  have hcut := log_ratio_lt_inflation_pow_of_firstFailureChain
    hnonempty (fun q hq ↦ hlarge q (hsub.subset hq))
    (fun q hq ↦ hupper q (hsub.subset hq))
    (hdesc.sublist hsub) hS hproper hterminal
  simpa [Erdos851.BetaChainRatio.inflation, betaRatio] using hcut

end BetaSieveFundamental

end

/-! ### Upstream module `ErdosProblems/Erdos851/EulerLogBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Logarithmic bounds for finite sieve products

The beta-sieve boundary estimate needs the elementary comparison between
the sum of local densities and the logarithm of the corresponding inverse
Euler product.  This file keeps that real-analysis bookkeeping independent
of the ordered-chain combinatorics.
-/

section

open FiniteCombinatorialSieve

/-- For a local density in `[0,1)`, its value is at most the negative
logarithm of the complementary local factor. -/
theorem le_neg_log_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ≤ -Real.log (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

/-- The sum of local densities over a finite ordered list is at most the
logarithm of its inverse Euler product. -/
theorem list_sum_le_log_finiteEulerProduct_inv
    {ι : Type*} (g : ι → ℝ) (P : List ι)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg1 : ∀ p ∈ P, g p < 1) :
    (P.map g).sum ≤ Real.log (finiteEulerProduct g P)⁻¹ := by
  have hterm : ∀ x ∈ P.map g, x ≤ -Real.log (1 - x) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact le_neg_log_one_sub (hg0 p hp) (hg1 p hp)
  have hfactor : ∀ x ∈ P.map (fun p => 1 - g p), x ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (sub_pos.mpr (hg1 p hp)).ne'
  have hneg : ∀ Q : List ι,
      ((Q.map g).map fun x => -Real.log (1 - x)).sum =
        -((Q.map fun p => Real.log (1 - g p)).sum) := by
    intro Q
    induction Q with
    | nil => simp
    | cons p Q ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
  have hsum : ∀ Q : List ℝ,
      (∀ x ∈ Q, x ≤ -Real.log (1 - x)) →
      Q.sum ≤ (Q.map fun x => -Real.log (1 - x)).sum := by
    intro Q hQ
    induction Q with
    | nil => simp
    | cons x Q ih =>
        simp only [List.sum_cons, List.map_cons]
        exact add_le_add (hQ x (by simp))
          (ih fun y hy => hQ y (by simp [hy]))
  calc
    (P.map g).sum ≤ ((P.map g).map fun x => -Real.log (1 - x)).sum :=
      hsum (P.map g) hterm
    _ = -((P.map fun p => Real.log (1 - g p)).sum) := hneg P
    _ = -Real.log (finiteEulerProduct g P) := by
      have hmap :
          (P.map fun p => Real.log (1 - g p)).sum =
            ((P.map fun p => 1 - g p).map Real.log).sum := by
        rw [List.map_map]
        apply congrArg List.sum
        exact List.map_congr_left fun _ _ => rfl
      rw [finiteEulerProduct, Real.log_list_prod hfactor]
      rw [hmap]
    _ = Real.log (finiteEulerProduct g P)⁻¹ := by
      rw [Real.log_inv]

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/BetaProductRatioDepth.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Product ratios imply beta-sieve depth bounds

This file supplies the missing finite bridge between an actual inverse
Euler-product estimate on a prefix of the ordered prime list and the mass of
the explicit first-failure terms at one depth.  In particular, the exported
theorems do not assume `HasDepthProductRatio`; they prove its pointwise
content from a product-ratio inequality.
-/

namespace BetaSieveFundamental

open Erdos851.FiniteCombinatorialSieve
open _root_.List

private theorem buchstabProduct_pos_of_lt_one {α : Type*}
    (x : α → ℝ) (l : List α) (hx1 : ∀ a ∈ l, x a < 1) :
    0 < buchstabProduct x l := by
  unfold buchstabProduct
  apply List.prod_pos
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  exact sub_pos.mpr (hx1 a ha)

private theorem buchstabProduct_nonneg_of_le_one {α : Type*}
    (x : α → ℝ) (l : List α) (hx1 : ∀ a ∈ l, x a ≤ 1) :
    0 ≤ buchstabProduct x l := by
  unfold buchstabProduct
  apply List.prod_nonneg
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  exact sub_nonneg.mpr (hx1 a ha)

private theorem buchstabProduct_le_one {α : Type*}
    (x : α → ℝ) (l : List α)
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a ∈ l, x a ≤ 1) :
    buchstabProduct x l ≤ 1 := by
  induction l with
  | nil => simp [buchstabProduct]
  | cons a l ih =>
      rw [buchstabProduct]
      simp only [List.map_cons, List.prod_cons]
      change (1 - x a) * buchstabProduct x l ≤ 1
      exact mul_le_one₀ (by linarith [hx0 a])
        (buchstabProduct_nonneg_of_le_one x l
          (fun b hb => hx1 b (by simp [hb])))
        (ih (fun b hb => hx1 b (by simp [hb])))

/-- If `Q` is a prefix of a noduplicate list `P`, and a selected chain ending
in `last` is contained in `Q`, then the residual tail of `P` after `Q` is a
suffix of the residual tail after `last`. -/
private theorem prefix_residual_isSuffix_of_chain {α : Type*}
    {P Q before suffix chain : List α} {last : α}
    (hPnodup : P.Nodup) (hQ : Q <+: P)
    (hchain : chain <+ Q) (hchainLast : ∃ init, chain = init ++ [last])
    (hP : P = before ++ last :: suffix) :
    ∃ residual, P = Q ++ residual ∧ residual <:+ suffix := by
  classical
  obtain ⟨init, rfl⟩ := hchainLast
  have hlastQ : last ∈ Q := hchain.subset (by simp)
  have hbeforeNot : last ∉ before := by
    rw [hP] at hPnodup
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hPnodup
    intro hlast
    exact (hPnodup.2.2 last hlast last (by simp)) rfl
  have hidx : List.idxOf last P = before.length := by
    rw [hP, List.idxOf_append_of_notMem hbeforeNot]
    simp
  have hlen : before.length + 1 ≤ Q.length := by
    have hmemidx := (hQ.mem_iff_idxOf_lt_length last).mp hlastQ
    rw [hidx] at hmemidx
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlen
  obtain ⟨residual, hQR⟩ := hQ
  refine ⟨residual, hQR.symm, ?_⟩
  use suffix.take k
  have hdrop : residual = suffix.drop k := by
    have hR : residual = P.drop Q.length := by
      rw [← hQR]
      simp
    rw [hR, hP, hk]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
    simp only [List.nil_append]
    have hsub : before.length + 1 + k - before.length = 1 + k := by omega
    rw [hsub, Nat.one_add]
    exact List.drop_succ_cons
  rw [hdrop]
  exact List.take_append_drop k suffix

/-- The terminal Buchstab factor is bounded by the full Euler product times
the inverse Euler product of any prefix containing the selected chain. -/
private theorem failureTerm_suffix_le_prefix_ratio {α : Type*}
    (x : α → ℝ) {P Q : List α}
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a ∈ P, x a < 1)
    (hPnodup : P.Nodup) (hQ : Q <+: P)
    {t : List α × List α} (hstructure : FailureTermStructure P t)
    (hchain : t.1 <+ Q) :
    buchstabProduct x t.2 ≤
      buchstabProduct x P * (buchstabProduct x Q)⁻¹ := by
  classical
  obtain ⟨_hsub, init, last, before, hselected, hremaining⟩ := hstructure
  obtain ⟨residual, hPQR, hresidual⟩ :=
    prefix_residual_isSuffix_of_chain hPnodup hQ hchain
      ⟨init, hselected⟩ hremaining
  have hsuffix : buchstabProduct x t.2 ≤ buchstabProduct x residual := by
    obtain ⟨extra, hextra⟩ := hresidual
    have htSuffix : t.2 <:+ P := by
      use before ++ [last]
      simpa [List.append_assoc] using hremaining.symm
    have hextraP : ∀ a ∈ extra, a ∈ P := by
      intro a ha
      apply htSuffix.subset
      rw [← hextra]
      exact List.mem_append_left _ ha
    have hresidualP : ∀ a ∈ residual, a ∈ P := by
      intro a ha
      rw [hPQR]
      exact List.mem_append_right Q ha
    rw [← hextra]
    simp only [buchstabProduct, List.map_append, List.prod_append]
    simpa [buchstabProduct] using
      (mul_le_mul_of_nonneg_right
        (buchstabProduct_le_one x extra hx0
          (fun a ha => (hx1 a (hextraP a ha)).le))
        (buchstabProduct_pos_of_lt_one x residual
          (fun a ha => hx1 a (hresidualP a ha))).le)
  have hQpos : 0 < buchstabProduct x Q :=
    buchstabProduct_pos_of_lt_one x Q
      (fun a ha => hx1 a (hQ.subset ha))
  have hsplit : buchstabProduct x P =
      buchstabProduct x Q * buchstabProduct x residual := by
    rw [hPQR]
    simp [buchstabProduct]
  have hratio : buchstabProduct x P * (buchstabProduct x Q)⁻¹ =
      buchstabProduct x residual := by
    rw [hsplit]
    calc
      (buchstabProduct x Q * buchstabProduct x residual) *
            (buchstabProduct x Q)⁻¹ =
          buchstabProduct x Q * (buchstabProduct x Q)⁻¹ *
            buchstabProduct x residual := by ring
      _ = buchstabProduct x residual := by
        rw [mul_inv_cancel₀ hQpos.ne', one_mul]
  simpa [hratio] using hsuffix

private theorem sum_map_le_sum_map_of_nodup_subset_v1 {α : Type*}
    (f : α → ℝ) (l₁ l₂ : List α)
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hsub : ∀ a ∈ l₁, a ∈ l₂) (hf : ∀ a ∈ l₂, 0 ≤ f a) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  classical
  rw [← List.sum_toFinset f h₁, ← List.sum_toFinset f h₂]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha))
  · intro a ha _ha'
    exact hf a (List.mem_toFinset.mp ha)

/-- A noduplicate family of depth-`r` chains contained in a cutoff prefix
obeys the elementary-symmetric factorial estimate on that prefix. -/
private theorem failureChainMassAtDepth_le_prefix {α : Type*}
    (x : α → ℝ) (hx0 : ∀ a, 0 ≤ x a)
    (terms : List (List α × List α)) (Q : List α) (r : ℕ)
    (hchainsNodup : (failureChainsAtDepth terms r).Nodup)
    (hQnodup : Q.Nodup)
    (hchain : ∀ t ∈ terms, t.1.length = r → t.1 <+ Q) :
    failureChainMassAtDepth x terms r ≤
      (Q.map x).sum ^ r / (r.factorial : ℝ) := by
  calc
    failureChainMassAtDepth x terms r ≤ sublistsLenMass x Q r := by
      apply sum_map_le_sum_map_of_nodup_subset_v1
      · exact hchainsNodup
      · exact List.nodup_sublistsLen r hQnodup
      · intro c hc
        simp only [failureChainsAtDepth, List.mem_filter, List.mem_map] at hc
        obtain ⟨⟨t, ht, rfl⟩, hlen⟩ := hc
        simp only [decide_eq_true_eq] at hlen
        exact List.mem_sublistsLen.mpr ⟨hchain t ht hlen, hlen⟩
      · intro c _hc
        exact List.prod_nonneg fun y hy => by
          obtain ⟨a, _ha, rfl⟩ := List.mem_map.mp hy
          exact hx0 a
    _ ≤ (Q.map x).sum ^ r / (r.factorial : ℝ) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < r.factorial)).2
      simpa [mul_comm] using factorial_mul_sublistsLenMass_le_sum_pow x hx0 Q r

/-- The generic one-depth product-ratio bridge.  `Q` is the common cutoff
prefix forced by stopping geometry at depth `r`; the only analytic premise
is the genuine inverse Euler-product estimate on `Q`. -/
theorem depthFailureMass_le_of_prefix_productRatio {α : Type*}
    (x : α → ℝ) (terms : List (List α × List α))
    {P Q : List α} {A κ : ℝ} {r : ℕ}
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a ∈ P, x a < 1)
    (hPnodup : P.Nodup) (hQ : Q <+: P)
    (hchainsNodup : (failureChainsAtDepth terms r).Nodup)
    (hstructure : ∀ t ∈ terms, t.1.length = r → FailureTermStructure P t)
    (hchain : ∀ t ∈ terms, t.1.length = r → t.1 <+ Q)
    (hA : 1 ≤ A)
    (hproduct : (buchstabProduct x Q)⁻¹ ≤
      A * Real.rpow betaRatio (κ * r)) :
    depthFailureMass x terms r ≤
      buchstabProduct x P * betaDepthMajorant A κ r := by
  classical
  let I : ℝ := (buchstabProduct x Q)⁻¹
  let L : ℝ := (Q.map x).sum
  have hQpos : 0 < buchstabProduct x Q :=
    buchstabProduct_pos_of_lt_one x Q
      (fun a ha => hx1 a (hQ.subset ha))
  have hIpos : 0 < I := inv_pos.mpr hQpos
  have hL0 : 0 ≤ L :=
    List.sum_nonneg fun y hy => by
      obtain ⟨a, _ha, rfl⟩ := List.mem_map.mp hy
      exact hx0 a
  have hsum : L ≤ Real.log I := by
    simpa [I, L, finiteEulerProduct, buchstabProduct] using
      (Erdos851.list_sum_le_log_finiteEulerProduct_inv x Q
        (fun a ha => hx0 a) (fun a ha => hx1 a (hQ.subset ha)))
  have hfactorial : I * L ^ r / (r.factorial : ℝ) ≤
      betaDepthMajorant A κ r :=
    productRatio_factorialTerm_le_betaDepthMajorant r hA hIpos hL0
      (by simpa [I] using hproduct) hsum
  have hP0 : 0 ≤ buchstabProduct x P :=
    (buchstabProduct_pos_of_lt_one x P hx1).le
  have hdepth : depthFailureMass x terms r ≤
      (buchstabProduct x P * I) * failureChainMassAtDepth x terms r := by
    apply depthFailureMass_le_mul_failureChainMassAtDepth x hx0 terms r
    intro t ht hlen
    simpa [I] using failureTerm_suffix_le_prefix_ratio x hx0 hx1
      hPnodup hQ (hstructure t ht hlen) (hchain t ht hlen)
  have hchainMass : failureChainMassAtDepth x terms r ≤
      L ^ r / (r.factorial : ℝ) := by
    simpa [L] using failureChainMassAtDepth_le_prefix x hx0 terms Q r
      hchainsNodup (hQ.nodup hPnodup) hchain
  calc
    depthFailureMass x terms r ≤
        (buchstabProduct x P * I) * failureChainMassAtDepth x terms r := hdepth
    _ ≤ (buchstabProduct x P * I) *
          (L ^ r / (r.factorial : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hchainMass (mul_nonneg hP0 hIpos.le)
    _ = buchstabProduct x P * (I * L ^ r / (r.factorial : ℝ)) := by ring
    _ ≤ buchstabProduct x P * betaDepthMajorant A κ r :=
      mul_le_mul_of_nonneg_left hfactorial hP0

/-- Upper first-failure specialization of
`depthFailureMass_le_of_prefix_productRatio`. -/
theorem upper_depthFailureMass_le_of_prefix_productRatio {α : Type*}
    (stop : List α → Bool) (x : α → ℝ)
    (fuel : ℕ) (selected : List α) {P Q : List α}
    {A κ : ℝ} {r : ℕ}
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a ∈ P, x a < 1)
    (hPnodup : P.Nodup) (hQ : Q <+: P)
    (hchain : ∀ t ∈ upperFailureTerms stop fuel selected P,
      t.1.length = r → t.1 <+ Q)
    (hA : 1 ≤ A)
    (hproduct : (buchstabProduct x Q)⁻¹ ≤
      A * Real.rpow betaRatio (κ * r)) :
    depthFailureMass x (upperFailureTerms stop fuel selected P) r ≤
      buchstabProduct x P * betaDepthMajorant A κ r := by
  classical
  apply depthFailureMass_le_of_prefix_productRatio x _ hx0 hx1 hPnodup hQ
    (upper_failureChainsAtDepth_nodup stop fuel selected P hPnodup r)
  · intro t ht _hlen
    exact (failureTerms_structure stop fuel selected P).1 t ht
  · exact hchain
  · exact hA
  · exact hproduct

/-- Lower first-failure specialization of
`depthFailureMass_le_of_prefix_productRatio`. -/
theorem lower_depthFailureMass_le_of_prefix_productRatio {α : Type*}
    (stop : List α → Bool) (x : α → ℝ)
    (fuel : ℕ) (selected : List α) {P Q : List α}
    {A κ : ℝ} {r : ℕ}
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a ∈ P, x a < 1)
    (hPnodup : P.Nodup) (hQ : Q <+: P)
    (hchain : ∀ t ∈ lowerFailureTerms stop fuel selected P,
      t.1.length = r → t.1 <+ Q)
    (hA : 1 ≤ A)
    (hproduct : (buchstabProduct x Q)⁻¹ ≤
      A * Real.rpow betaRatio (κ * r)) :
    depthFailureMass x (lowerFailureTerms stop fuel selected P) r ≤
      buchstabProduct x P * betaDepthMajorant A κ r := by
  classical
  apply depthFailureMass_le_of_prefix_productRatio x _ hx0 hx1 hPnodup hQ
    (lower_failureChainsAtDepth_nodup stop fuel selected P hPnodup r)
  · intro t ht _hlen
    exact (failureTerms_structure stop fuel selected P).2 t ht
  · exact hchain
  · exact hA
  · exact hproduct

/-- No first-failure chain can contribute below a common lower bound for the
lengths of all chains in the term list. -/
theorem depthFailureMass_eq_zero_of_min_length {α : Type*}
    (x : α → ℝ) (terms : List (List α × List α)) {start r : ℕ}
    (hstart : ∀ t ∈ terms, start ≤ t.1.length) (hr : r < start) :
    depthFailureMass x terms r = 0 := by
  rw [depthFailureMass_eq_failureTermMassAtDepth]
  unfold failureTermMassAtDepth
  have hfilter : terms.filter (fun t => t.1.length = r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    simp only [Bool.not_eq_true, decide_eq_false_iff_not]
    intro hlen
    exact (Nat.not_le_of_gt hr) (by simpa [hlen] using hstart t ht)
  rw [hfilter]
  simp

/-- A family of genuine prefix product-ratio bounds constructs the full
upper `HasDepthProductRatio` conclusion.  This is an adapter for the existing
geometric summation theorem; callers supply cutoff prefixes and inverse Euler
products, not the desired depth estimate itself. -/
theorem upper_hasDepthProductRatio_of_prefixProductRatio {α : Type*}
    (stop : List α → Bool) (x : α → ℝ)
    (fuel : ℕ) (selected : List α) {P : List α}
    (cutoff : ℕ → List α) {V A κ : ℝ} {start : ℕ}
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a ∈ P, x a < 1)
    (hPnodup : P.Nodup) (hV : V = buchstabProduct x P)
    (hprefix : ∀ r ≤ fuel, cutoff r <+: P)
    (hchain : ∀ r ≤ fuel,
      ∀ t ∈ upperFailureTerms stop fuel selected P,
        t.1.length = r → t.1 <+ cutoff r)
    (hstart : ∀ t ∈ upperFailureTerms stop fuel selected P,
      start ≤ t.1.length)
    (hA : 1 ≤ A)
    (hproduct : ∀ r ≤ fuel, start ≤ r →
      (buchstabProduct x (cutoff r))⁻¹ ≤
        A * Real.rpow betaRatio (κ * r)) :
    HasDepthProductRatio x (upperFailureTerms stop fuel selected P)
      V A κ start fuel := by
  classical
  intro r hr
  split_ifs with hsr
  · rw [hV]
    exact upper_depthFailureMass_le_of_prefix_productRatio
      stop x fuel selected hx0 hx1 hPnodup (hprefix r hr)
      (hchain r hr) hA (hproduct r hr hsr)
  · have hrstart : r < start := Nat.lt_of_not_ge hsr
    rw [depthFailureMass_eq_zero_of_min_length x _ hstart hrstart]

/-- Lower analogue of
`upper_hasDepthProductRatio_of_prefixProductRatio`. -/
theorem lower_hasDepthProductRatio_of_prefixProductRatio {α : Type*}
    (stop : List α → Bool) (x : α → ℝ)
    (fuel : ℕ) (selected : List α) {P : List α}
    (cutoff : ℕ → List α) {V A κ : ℝ} {start : ℕ}
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a ∈ P, x a < 1)
    (hPnodup : P.Nodup) (hV : V = buchstabProduct x P)
    (hprefix : ∀ r ≤ fuel, cutoff r <+: P)
    (hchain : ∀ r ≤ fuel,
      ∀ t ∈ lowerFailureTerms stop fuel selected P,
        t.1.length = r → t.1 <+ cutoff r)
    (hstart : ∀ t ∈ lowerFailureTerms stop fuel selected P,
      start ≤ t.1.length)
    (hA : 1 ≤ A)
    (hproduct : ∀ r ≤ fuel, start ≤ r →
      (buchstabProduct x (cutoff r))⁻¹ ≤
        A * Real.rpow betaRatio (κ * r)) :
    HasDepthProductRatio x (lowerFailureTerms stop fuel selected P)
      V A κ start fuel := by
  classical
  intro r hr
  split_ifs with hsr
  · rw [hV]
    exact lower_depthFailureMass_le_of_prefix_productRatio
      stop x fuel selected hx0 hx1 hPnodup (hprefix r hr)
      (hchain r hr) hA (hproduct r hr hsr)
  · have hrstart : r < start := Nat.lt_of_not_ge hsr
    rw [depthFailureMass_eq_zero_of_min_length x _ hstart hrstart]

end BetaSieveFundamental

end

/-! ### Upstream module `ErdosProblems/Erdos851/FiniteRecursiveBridge.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The finite/recursive Rosser bridge

This file identifies the finite alternating sublist sums with the recursive
Buchstab evaluators.  The finite list is read in increasing order, while the
recursive evaluator reads its reverse.
-/

section

open _root_.List

namespace FiniteRecursiveBridge

open FiniteCombinatorialSieve

variable {α : Type*}

private theorem lowerAdmissible_of_append_right
    (A : List α → Prop) (u v : List α)
    (h : LowerAdmissible A (u ++ v)) :
    LowerAdmissible A v := by
  induction u with
  | nil => simpa using h
  | cons p u ih =>
      exact ih ((lowerAdmissible_cons A p (u ++ v)).mp h).1

private theorem upperAdmissible_of_append_right
    (A : List α → Prop) (u v : List α)
    (h : UpperAdmissible A (u ++ v)) :
    UpperAdmissible A v := by
  induction u with
  | nil => simpa using h
  | cons p u ih =>
      exact ih ((upperAdmissible_cons A p (u ++ v)).mp h).1

private noncomputable def lowerContinuationTerm
    (A : List α → Prop) (g : α → ℝ)
    (selected future : List α) : ℝ := by
  classical
  exact if LowerAdmissible A (selected ++ future).reverse then
    (-1 : ℝ) ^ future.length * chainWeight g future
  else 0

private noncomputable def upperContinuationTerm
    (A : List α → Prop) (g : α → ℝ)
    (selected future : List α) : ℝ := by
  classical
  exact if UpperAdmissible A (selected ++ future).reverse then
    (-1 : ℝ) ^ future.length * chainWeight g future
  else 0

private noncomputable def lowerContinuation
    (A : List α → Prop) (g : α → ℝ)
    (selected remaining : List α) : ℝ :=
  (remaining.sublists'.map (lowerContinuationTerm A g selected)).sum

private noncomputable def upperContinuation
    (A : List α → Prop) (g : α → ℝ)
    (selected remaining : List α) : ℝ :=
  (remaining.sublists'.map (upperContinuationTerm A g selected)).sum

private theorem lowerContinuationTerm_cons
    (A : List α → Prop) (g : α → ℝ)
    (selected : List α) (p : α) (future : List α) :
    lowerContinuationTerm A g selected (p :: future) =
      -(g p * lowerContinuationTerm A g (selected ++ [p]) future) := by
  classical
  unfold lowerContinuationTerm
  have happ : selected ++ p :: future = (selected ++ [p]) ++ future := by
    simp
  rw [happ]
  simp only [List.length_cons, chainWeight_cons, pow_succ]
  split <;> ring

private theorem upperContinuationTerm_cons
    (A : List α → Prop) (g : α → ℝ)
    (selected : List α) (p : α) (future : List α) :
    upperContinuationTerm A g selected (p :: future) =
      -(g p * upperContinuationTerm A g (selected ++ [p]) future) := by
  classical
  unfold upperContinuationTerm
  have happ : selected ++ p :: future = (selected ++ [p]) ++ future := by
    simp
  rw [happ]
  simp only [List.length_cons, chainWeight_cons, pow_succ]
  split <;> ring

private theorem sum_map_neg_mul {β : Type*} (c : ℝ) (f : β → ℝ) :
    ∀ l : List β, (l.map fun a => -(c * f a)).sum = -c * (l.map f).sum
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, sum_map_neg_mul c f l]
      ring

private theorem lowerContinuation_cons
    (A : List α → Prop) (g : α → ℝ)
    (selected : List α) (p : α) (remaining : List α) :
    lowerContinuation A g selected (p :: remaining) =
      lowerContinuation A g selected remaining -
        g p * lowerContinuation A g (selected ++ [p]) remaining := by
  classical
  simp only [lowerContinuation, List.sublists'_cons, List.map_append,
    List.sum_append, List.map_map, Function.comp_def,
    lowerContinuationTerm_cons, sum_map_neg_mul]
  ring

private theorem upperContinuation_cons
    (A : List α → Prop) (g : α → ℝ)
    (selected : List α) (p : α) (remaining : List α) :
    upperContinuation A g selected (p :: remaining) =
      upperContinuation A g selected remaining -
        g p * upperContinuation A g (selected ++ [p]) remaining := by
  classical
  simp only [upperContinuation, List.sublists'_cons, List.map_append,
    List.sum_append, List.map_map, Function.comp_def,
    upperContinuationTerm_cons, sum_map_neg_mul]
  ring

private theorem lowerContinuation_eq_zero_of_selected
    (A : List α → Prop) (g : α → ℝ)
    (selected remaining : List α)
    (hselected : ¬ LowerAdmissible A selected.reverse) :
    lowerContinuation A g selected remaining = 0 := by
  classical
  unfold lowerContinuation
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨future, _hfuture, rfl⟩ := List.mem_map.mp hy
  have hfull : ¬ LowerAdmissible A (selected ++ future).reverse := by
    intro h
    rw [List.reverse_append] at h
    exact hselected
      (lowerAdmissible_of_append_right A future.reverse selected.reverse h)
  unfold lowerContinuationTerm
  rw [if_neg hfull]

private theorem upperContinuation_eq_zero_of_selected
    (A : List α → Prop) (g : α → ℝ)
    (selected remaining : List α)
    (hselected : ¬ UpperAdmissible A selected.reverse) :
    upperContinuation A g selected remaining = 0 := by
  classical
  unfold upperContinuation
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨future, _hfuture, rfl⟩ := List.mem_map.mp hy
  have hfull : ¬ UpperAdmissible A (selected ++ future).reverse := by
    intro h
    rw [List.reverse_append] at h
    exact hselected
      (upperAdmissible_of_append_right A future.reverse selected.reverse h)
  unfold upperContinuationTerm
  rw [if_neg hfull]

private theorem rosserLowerEval_cons
    (stop : List α → Bool) (g : α → ℝ) (fuel : ℕ)
    (selected : List α) (p : α) (remaining : List α) :
    rosserLowerEval stop g (fuel + 1) selected (p :: remaining) =
      rosserLowerEval stop g (fuel + 1) selected remaining -
        g p * rosserUpperEval stop g fuel (selected ++ [p]) remaining := by
  simp only [rosserLowerEval, buchstabChildren_cons, List.map_cons, List.sum_cons]
  ring

private theorem rosserUpperEval_cons
    (stop : List α → Bool) (g : α → ℝ) (fuel : ℕ)
    (selected : List α) (p : α) (remaining : List α) :
    rosserUpperEval stop g (fuel + 1) selected (p :: remaining) =
      rosserUpperEval stop g (fuel + 1) selected remaining -
        (if stop (selected ++ [p]) then
          g p * rosserLowerEval stop g fuel (selected ++ [p]) remaining
        else 0) := by
  simp only [rosserUpperEval, buchstabChildren_cons, List.map_cons, List.sum_cons]
  ring

private theorem lowerContinuation_eq_evals
    (A : List α → Prop) [DecidablePred A] (g : α → ℝ) :
    ∀ remaining : List α, ∀ fuel selected,
      remaining.length ≤ fuel →
      (Even selected.length → LowerAdmissible A selected.reverse →
        lowerContinuation A g selected remaining =
          rosserLowerEval (fun s => decide (A s.reverse)) g fuel selected remaining) ∧
      (Odd selected.length → LowerAdmissible A selected.reverse →
        lowerContinuation A g selected remaining =
          rosserUpperEval (fun s => decide (A s.reverse)) g fuel selected remaining) := by
  intro remaining
  induction remaining with
  | nil =>
      intro fuel selected _hlen
      constructor <;> intro _hpar hadm <;> cases fuel <;>
        simp [lowerContinuation, lowerContinuationTerm, hadm,
          rosserLowerEval, rosserUpperEval]
  | cons p remaining ih =>
      intro fuel selected hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          simp only [List.length_cons] at hlen
          have htail : remaining.length ≤ fuel := by omega
          have htailSucc : remaining.length ≤ fuel + 1 := htail.trans (Nat.le_succ _)
          constructor
          · intro heven hadm
            have hodd : Odd (selected ++ [p]).length := by
              simpa using heven.add_one
            have hnewAdm : LowerAdmissible A (selected ++ [p]).reverse := by
              have hrev : (selected ++ [p]).reverse = p :: selected.reverse := by
                simp
              rw [hrev, lowerAdmissible_cons]
              refine ⟨hadm, ?_⟩
              intro he
              exact False.elim ((Nat.not_even_iff_odd.mpr (by simpa using hodd)) he)
            rw [lowerContinuation_cons, rosserLowerEval_cons,
              (ih (fuel + 1) selected htailSucc).1 heven hadm,
              (ih fuel (selected ++ [p]) htail).2 hodd hnewAdm]
          · intro hodd hadm
            rw [lowerContinuation_cons, rosserUpperEval_cons,
              (ih (fuel + 1) selected htailSucc).2 hodd hadm]
            cases hstop : decide (A (selected ++ [p]).reverse)
            · have hnotA : ¬ A (selected ++ [p]).reverse :=
                of_decide_eq_false hstop
              have heven : Even (selected ++ [p]).length := by
                simpa using hodd.add_one
              have hbad : ¬ LowerAdmissible A (selected ++ [p]).reverse := by
                have hrev : (selected ++ [p]).reverse = p :: selected.reverse := by
                  simp
                rw [hrev, lowerAdmissible_cons]
                intro hnew
                apply hnotA
                rw [hrev]
                exact hnew.2 (by simpa using heven)
              rw [lowerContinuation_eq_zero_of_selected A g
                (selected ++ [p]) remaining hbad]
              simp
            · have hA : A (selected ++ [p]).reverse :=
                of_decide_eq_true hstop
              have heven : Even (selected ++ [p]).length := by
                simpa using hodd.add_one
              have hnewAdm : LowerAdmissible A (selected ++ [p]).reverse := by
                have hrev : (selected ++ [p]).reverse = p :: selected.reverse := by
                  simp
                rw [hrev, lowerAdmissible_cons]
                refine ⟨hadm, fun _ => ?_⟩
                rwa [hrev] at hA
              rw [(ih fuel (selected ++ [p]) htail).1 heven hnewAdm]
              simp

private theorem upperContinuation_eq_evals
    (A : List α → Prop) [DecidablePred A] (g : α → ℝ) :
    ∀ remaining : List α, ∀ fuel selected,
      remaining.length ≤ fuel →
      (Even selected.length → UpperAdmissible A selected.reverse →
        upperContinuation A g selected remaining =
          rosserUpperEval (fun s => decide (A s.reverse)) g fuel selected remaining) ∧
      (Odd selected.length → UpperAdmissible A selected.reverse →
        upperContinuation A g selected remaining =
          rosserLowerEval (fun s => decide (A s.reverse)) g fuel selected remaining) := by
  intro remaining
  induction remaining with
  | nil =>
      intro fuel selected _hlen
      constructor <;> intro _hpar hadm <;> cases fuel <;>
        simp [upperContinuation, upperContinuationTerm, hadm,
          rosserLowerEval, rosserUpperEval]
  | cons p remaining ih =>
      intro fuel selected hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          simp only [List.length_cons] at hlen
          have htail : remaining.length ≤ fuel := by omega
          have htailSucc : remaining.length ≤ fuel + 1 := htail.trans (Nat.le_succ _)
          constructor
          · intro heven hadm
            rw [upperContinuation_cons, rosserUpperEval_cons,
              (ih (fuel + 1) selected htailSucc).1 heven hadm]
            cases hstop : decide (A (selected ++ [p]).reverse)
            · have hnotA : ¬ A (selected ++ [p]).reverse :=
                of_decide_eq_false hstop
              have hodd : Odd (selected ++ [p]).length := by
                simpa using heven.add_one
              have hbad : ¬ UpperAdmissible A (selected ++ [p]).reverse := by
                have hrev : (selected ++ [p]).reverse = p :: selected.reverse := by
                  simp
                rw [hrev, upperAdmissible_cons]
                intro hnew
                apply hnotA
                rw [hrev]
                exact hnew.2 (by simpa using hodd)
              rw [upperContinuation_eq_zero_of_selected A g
                (selected ++ [p]) remaining hbad]
              simp
            · have hA : A (selected ++ [p]).reverse :=
                of_decide_eq_true hstop
              have hodd : Odd (selected ++ [p]).length := by
                simpa using heven.add_one
              have hnewAdm : UpperAdmissible A (selected ++ [p]).reverse := by
                have hrev : (selected ++ [p]).reverse = p :: selected.reverse := by
                  simp
                rw [hrev, upperAdmissible_cons]
                refine ⟨hadm, fun _ => ?_⟩
                rwa [hrev] at hA
              rw [(ih fuel (selected ++ [p]) htail).2 hodd hnewAdm]
              simp
          · intro hodd hadm
            have heven : Even (selected ++ [p]).length := by
              simpa using hodd.add_one
            have hnewAdm : UpperAdmissible A (selected ++ [p]).reverse := by
              have hrev : (selected ++ [p]).reverse = p :: selected.reverse := by
                simp
              rw [hrev, upperAdmissible_cons]
              refine ⟨hadm, ?_⟩
              intro ho
              exact False.elim ((Nat.not_odd_iff_even.mpr (by simpa using heven)) ho)
            rw [upperContinuation_cons, rosserLowerEval_cons,
              (ih (fuel + 1) selected htailSucc).2 hodd hadm,
              (ih fuel (selected ++ [p]) htail).1 heven hnewAdm]

private theorem lowerContinuation_reverse
    (A : List α → Prop) (g : α → ℝ) (P : List α) :
    lowerContinuation A g [] P.reverse = lowerMainTerm A g P := by
  classical
  simp only [lowerContinuation, List.sublists'_reverse, List.map_map,
    lowerMainTerm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  simp [lowerContinuationTerm, lowerTerm, chainWeight]

private theorem upperContinuation_reverse
    (A : List α → Prop) (g : α → ℝ) (P : List α) :
    upperContinuation A g [] P.reverse = upperMainTerm A g P := by
  classical
  simp only [upperContinuation, List.sublists'_reverse, List.map_map,
    upperMainTerm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  simp [upperContinuationTerm, upperTerm, chainWeight]

/-- The finite lower main term is exactly the lower Buchstab evaluator on the
reversed list, with the stopping predicate transported by reversal. -/
theorem lowerMainTerm_eq_rosserLowerEval
    (A : List α → Prop) [DecidablePred A] (g : α → ℝ) (P : List α) :
    lowerMainTerm A g P =
      rosserLowerEval (fun s => decide (A s.reverse)) g P.length [] P.reverse := by
  rw [← lowerContinuation_reverse A g P]
  exact (lowerContinuation_eq_evals A g P.reverse P.length [] (by simp)).1
    (by simp) (by simp)

/-- The finite upper main term is exactly the upper Buchstab evaluator on the
reversed list, with the stopping predicate transported by reversal. -/
theorem upperMainTerm_eq_rosserUpperEval
    (A : List α → Prop) [DecidablePred A] (g : α → ℝ) (P : List α) :
    upperMainTerm A g P =
      rosserUpperEval (fun s => decide (A s.reverse)) g P.length [] P.reverse := by
  rw [← upperContinuation_reverse A g P]
  exact (upperContinuation_eq_evals A g P.reverse P.length [] (by simp)).1
    (by simp) (by simp)

end FiniteRecursiveBridge

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/GeometricBetaTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

namespace RosserBoundaryEstimate

open Erdos851.FiniteCombinatorialSieve

/-- A failed Rosser stopping test at level `y^S` cannot occur before depth
`S - beta`.  The exponent in the stopping predicate is `beta + 1`, while a
chain of length `r` has `r - 1` factors in its tail, giving the exponent
`r + beta` on the right. -/
theorem stopping_failure_forces_depth
    {beta D y S : ℕ} {t : List ℕ}
    (hy : 1 < y) (hD : D = y ^ S)
    (ht : ∀ q ∈ t, q ≤ y)
    (hfail : ¬ rosserStoppingPredicate beta D t) :
    S < t.length + beta := by
  cases t with
  | nil =>
      simp [rosserStoppingPredicate] at hfail
  | cons p ps =>
      have hp : p ≤ y := ht p (by simp)
      have hps : ps.prod ≤ y ^ ps.length := by
        calc
          ps.prod ≤ (ps.map fun _ => y).prod := by
            simpa using (List.prod_le_prod' (l := ps)
              (f := id) (g := fun _ => y) (fun q hq => ht q (by simp [hq])))
          _ = y ^ ps.length := by simp
      have hpow : p ^ (beta + 1) ≤ y ^ (beta + 1) :=
        Nat.pow_le_pow_left hp _
      have hprod : ps.prod * p ^ (beta + 1) ≤
          y ^ (ps.length + (beta + 1)) := by
        calc
          ps.prod * p ^ (beta + 1) ≤
              y ^ ps.length * y ^ (beta + 1) :=
            Nat.mul_le_mul hps hpow
          _ = y ^ (ps.length + (beta + 1)) := by
            simp [pow_add]
      have hlt : y ^ S < ps.prod * p ^ (beta + 1) := by
        rw [hD] at hfail
        simpa [rosserStoppingPredicate] using hfail
      have hexp : S < ps.length + (beta + 1) :=
        (Nat.pow_lt_pow_iff_right hy).mp (hlt.trans_le hprod)
      simp only [List.length_cons]
      omega

end RosserBoundaryEstimate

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

namespace BetaSieveFundamental

open Erdos851.FiniteCombinatorialSieve

/-- The prime interval `(z,y]`, listed in provably decreasing order.  We use
`Finset.sort` rather than `Finset.toList`, whose order is unspecified. -/
def descendingSievePrimes (z y : ℕ) : List ℕ :=
  (sievePrimes z y).sort (fun a b ↦ a ≤ b) |>.reverse

private theorem pairwise_lt_of_pairwise_le_nodup :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
  intro l hle hnodup
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.pairwise_cons] at hle ⊢
      simp only [List.nodup_cons] at hnodup
      refine ⟨?_, ih hle.2 hnodup.2⟩
      intro b hb
      exact lt_of_le_of_ne (hle.1 b hb) (Ne.symm (fun hab ↦ hnodup.1 (hab ▸ hb)))

theorem descendingSievePrimes_pairwise (z y : ℕ) :
    (descendingSievePrimes z y).Pairwise (fun p q ↦ q < p) := by
  rw [descendingSievePrimes, List.pairwise_reverse]
  exact pairwise_lt_of_pairwise_le_nodup
    ((sievePrimes z y).sort (fun a b ↦ a ≤ b))
    (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)

theorem descendingSievePrimes_nodup (z y : ℕ) :
    (descendingSievePrimes z y).Nodup := by
  simp [descendingSievePrimes, Finset.sort_nodup]

@[simp] theorem mem_descendingSievePrimes {z y p : ℕ} :
    p ∈ descendingSievePrimes z y ↔ p ∈ sievePrimes z y := by
  simp [descendingSievePrimes, Finset.mem_sort]

/-- The strict logarithmic eligibility condition at depth `r`. -/
def betaEligible (y r p : ℕ) : Prop :=
  Real.log (y : ℝ) / Real.log (p : ℝ) < betaRatio ^ (r - 1)

/-- The common depth-`r` cutoff prefix. -/
noncomputable def betaCutoffPrefix (z y r : ℕ) : List ℕ := by
  classical
  exact (descendingSievePrimes z y).filter fun p ↦
    decide (1 < p ∧ betaEligible y r p)

theorem betaEligible_of_lt {y r p q : ℕ}
    (hy : 1 ≤ y) (hq : 1 < q) (hqp : q < p)
    (hqEligible : betaEligible y r q) : betaEligible y r p := by
  have hlogy : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy)
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hlogqp : Real.log (q : ℝ) ≤ Real.log (p : ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hqp.le
  exact (div_le_div_of_nonneg_left hlogy hlogq hlogqp).trans_lt hqEligible

private theorem filter_isPrefix_of_pairwise_upward
    {alpha : Type*} {R : alpha → alpha → Prop}
    (keep : alpha → Bool)
    (hup : ∀ {a b}, R a b → keep b = true → keep a = true) :
    ∀ {l : List alpha}, l.Pairwise R → l.filter keep <+: l := by
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.pairwise_cons] at hl
      cases ha : keep a
      · have hnone : l.filter keep = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro b hb
          simp only [List.mem_filter] at hb
          have hab := hup (hl.1 b hb.1) hb.2
          simp [ha] at hab
        simp [ha, hnone]
      · simp only [List.filter_cons, ha, ↓reduceIte]
        obtain ⟨rest, hrest⟩ := ih hl.2
        exact ⟨rest, by simp [hrest]⟩

theorem betaCutoffPrefix_isPrefix (z y r : ℕ) (hy : 1 ≤ y) :
    betaCutoffPrefix z y r <+: descendingSievePrimes z y := by
  classical
  apply filter_isPrefix_of_pairwise_upward
    (fun p ↦ decide (1 < p ∧ betaEligible y r p))
    (fun {p q} hqp hq ↦ by
      simp only [decide_eq_true_eq] at hq ⊢
      exact ⟨hq.1.trans hqp, betaEligible_of_lt hy hq.1 hqp hq.2⟩)
    (descendingSievePrimes_pairwise z y)

private theorem getLast_le_of_pairwise_desc :
    ∀ {l : List ℕ} (hn : l ≠ []),
      l.Pairwise (fun p q ↦ q < p) →
      ∀ p ∈ l, l.getLast hn ≤ p := by
  intro l hn hdesc
  induction l with
  | nil => contradiction
  | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · have htail := (List.pairwise_cons.mp hdesc).1
                ((b :: l).getLast (by simp)) (List.getLast_mem (by simp))
            simpa using htail.le
          · have htaildesc := (List.pairwise_cons.mp hdesc).2
            simpa using ih (by simp) htaildesc p (by simpa using hp)

private theorem chain_sublist_betaCutoffPrefix_of_terminal
    {z y r : ℕ} {chain : List ℕ}
    (hy : 1 ≤ y) (hsub : chain.Sublist (descendingSievePrimes z y))
    (hnonempty : chain ≠ [])
    (hterminal : Real.log (y : ℝ) /
        Real.log (chain.getD (chain.length - 1) 2 : ℝ) <
      betaRatio ^ (r - 1)) :
    chain.Sublist (betaCutoffPrefix z y r) := by
  classical
  have hdesc : chain.Pairwise (fun p q ↦ q < p) :=
    (descendingSievePrimes_pairwise z y).sublist hsub
  let q := chain.getLast hnonempty
  have hlenpos : 0 < chain.length := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hnonempty (List.length_eq_zero_iff.mp hz)
  have hqmem : q ∈ chain := List.getLast_mem hnonempty
  have hqLarge : 1 < q := by
    have hqP : q ∈ descendingSievePrimes z y := hsub.subset hqmem
    exact (mem_sievePrimes.mp (mem_descendingSievePrimes.mp hqP)).2.2.one_lt
  have hget : chain.getD (chain.length - 1) 2 = q := by
    calc
      chain.getD (chain.length - 1) 2 = chain[chain.length - 1] := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : chain.length - 1 < chain.length)]
      _ = q := (List.getLast_eq_getElem hnonempty).symm
  have hqEligible : betaEligible y r q := by
    unfold betaEligible
    rw [hget] at hterminal
    exact hterminal
  have hchainEligible : ∀ p ∈ chain, 1 < p ∧ betaEligible y r p := by
    intro p hp
    have hpP : p ∈ descendingSievePrimes z y := hsub.subset hp
    have hpLarge : 1 < p :=
      (mem_sievePrimes.mp (mem_descendingSievePrimes.mp hpP)).2.2.one_lt
    refine ⟨hpLarge, ?_⟩
    have hqp := getLast_le_of_pairwise_desc hnonempty hdesc p hp
    rcases hqp.eq_or_lt with hEq | hlt
    · exact hEq ▸ hqEligible
    · exact betaEligible_of_lt hy hqLarge hlt hqEligible
  have hfiltered : chain.filter
      (fun p ↦ decide (1 < p ∧ betaEligible y r p)) = chain :=
    List.filter_eq_self.mpr (fun p hp ↦ by simp [hchainEligible p hp])
  have hf := hsub.filter
    (fun p ↦ decide (1 < p ∧ betaEligible y r p))
  simpa only [hfiltered, betaCutoffPrefix] using hf

/-- Every upper depth-`r` first-failure chain lies in the common concrete
cutoff prefix. -/
theorem upperFailureTerm_chain_sublist_betaCutoffPrefix
    {z y S fuel r : ℕ} {t : List ℕ × List ℕ}
    (ht : t ∈ upperFailureTerms (descendingRosserStop 100 (y ^ S))
      fuel [] (descendingSievePrimes z y))
    (hS : 101 ≤ S) (hlen : t.1.length = r) :
    t.1.Sublist (betaCutoffPrefix z y r) := by
  have hsub := upperFailureTerms_chain_sublist
    (descendingRosserStop 100 (y ^ S)) fuel []
      (descendingSievePrimes z y) ht
  have hlarge : ∀ p ∈ descendingSievePrimes z y, 1 < p := by
    intro p hp
    exact (mem_sievePrimes.mp (mem_descendingSievePrimes.mp hp)).2.2.one_lt
  have hupper : ∀ p ∈ descendingSievePrimes z y, p ≤ y := by
    intro p hp
    exact (mem_sievePrimes.mp (mem_descendingSievePrimes.mp hp)).2.1
  have hcut := upperFailureTerm_log_ratio_lt_betaRatio_pow ht hlarge hupper
    (descendingSievePrimes_pairwise z y) hS
  have hnonempty : t.1 ≠ [] := by
    obtain ⟨k, hk⟩ := upperFailureTerms_chain_length_odd
      (descendingRosserStop 100 (y ^ S)) fuel []
        (descendingSievePrimes z y) ht
    intro hempty
    rw [hempty] at hk
    simp at hk
  have hy : 1 ≤ y := by
    have hlastmem := List.getLast_mem hnonempty
    exact (hlarge _ (hsub.subset hlastmem)).le.trans
      (hupper _ (hsub.subset hlastmem))
  apply chain_sublist_betaCutoffPrefix_of_terminal
    hy hsub hnonempty
  simpa [hlen] using hcut

/-- Every lower depth-`r` first-failure chain lies in the same cutoff
prefix. -/
theorem lowerFailureTerm_chain_sublist_betaCutoffPrefix
    {z y S fuel r : ℕ} {t : List ℕ × List ℕ}
    (ht : t ∈ lowerFailureTerms (descendingRosserStop 100 (y ^ S))
      fuel [] (descendingSievePrimes z y))
    (hS : 101 ≤ S) (hlen : t.1.length = r) :
    t.1.Sublist (betaCutoffPrefix z y r) := by
  have hsub := lowerFailureTerms_chain_sublist
    (descendingRosserStop 100 (y ^ S)) fuel []
      (descendingSievePrimes z y) ht
  have hlarge : ∀ p ∈ descendingSievePrimes z y, 1 < p := by
    intro p hp
    exact (mem_sievePrimes.mp (mem_descendingSievePrimes.mp hp)).2.2.one_lt
  have hupper : ∀ p ∈ descendingSievePrimes z y, p ≤ y := by
    intro p hp
    exact (mem_sievePrimes.mp (mem_descendingSievePrimes.mp hp)).2.1
  have hcut := lowerFailureTerm_log_ratio_lt_betaRatio_pow ht hlarge hupper
    (descendingSievePrimes_pairwise z y) hS
  have hnonempty : t.1 ≠ [] := by
    obtain ⟨_init, _last, _before, hchain, _hrem⟩ :=
      ((failureTerms_structure (descendingRosserStop 100 (y ^ S))
        fuel [] (descendingSievePrimes z y)).2 t ht).2
    rw [hchain]
    simp
  have hy : 1 ≤ y := by
    have hlastmem := List.getLast_mem hnonempty
    exact (hlarge _ (hsub.subset hlastmem)).le.trans
      (hupper _ (hsub.subset hlastmem))
  apply chain_sublist_betaCutoffPrefix_of_terminal
    hy hsub hnonempty
  simpa [hlen] using hcut

private theorem inverse_buchstabProduct_le_three_mul_inverseLocalEulerProduct
    {g : ℕ → ℝ} {Q : List ℕ} {q y : ℕ}
    (hQnodup : Q.Nodup) (hqmem : q ∈ Q)
    (hqmin : ∀ p ∈ Q, q ≤ p)
    (hQprime : ∀ p ∈ Q, p.Prime)
    (hQupper : ∀ p ∈ Q, p ≤ y)
    (hq2 : 2 < q)
    (hg : ∀ p, p.Prime → 2 < p → 0 ≤ g p ∧ g p < 1)
    (hqfactor : (1 - g q)⁻¹ ≤ 3) :
    (buchstabProduct g Q)⁻¹ ≤
      3 * inverseLocalEulerProduct g q y := by
  classical
  let F := Q.toFinset
  let T := insert q (sievePrimes q y)
  let invFactor : ℕ → ℝ := fun p ↦ (1 - g p)⁻¹
  have hFsub : F ⊆ T := by
    intro p hp
    have hpQ : p ∈ Q := List.mem_toFinset.mp hp
    by_cases hpq : p = q
    · simp [T, hpq]
    · have hqp : q < p := lt_of_le_of_ne (hqmin p hpQ) (Ne.symm hpq)
      have hpS : p ∈ sievePrimes q y := mem_sievePrimes.mpr
        ⟨hqp, hQupper p hpQ, hQprime p hpQ⟩
      simp [T, hpS]
  have hF0 : ∀ p ∈ F, 0 ≤ invFactor p := by
    intro p hp
    have hpQ : p ∈ Q := List.mem_toFinset.mp hp
    have hp2 : 2 < p := hq2.trans_le (hqmin p hpQ)
    exact (inv_pos.mpr (sub_pos.mpr (hg p (hQprime p hpQ) hp2).2)).le
  have hTone : ∀ p ∈ T, p ∉ F → 1 ≤ invFactor p := by
    intro p hpT _hpF
    have hpCases : p = q ∨ p ∈ sievePrimes q y := by simpa [T] using hpT
    have hpPrime : p.Prime := by
      rcases hpCases with rfl | hpS
      · exact hQprime p hqmem
      · exact (mem_sievePrimes.mp hpS).2.2
    have hp2 : 2 < p := by
      rcases hpCases with rfl | hpS
      · exact hq2
      · exact hq2.trans (mem_sievePrimes.mp hpS).1
    have hgp := hg p hpPrime hp2
    exact (one_le_inv₀ (sub_pos.mpr hgp.2)).2 (by linarith)
  have hprod : (∏ p ∈ F, invFactor p) ≤ ∏ p ∈ T, invFactor p :=
    Finset.prod_le_prod_of_subset_of_one_le hFsub hF0 hTone
  calc
    (buchstabProduct g Q)⁻¹ = ∏ p ∈ F, invFactor p := by
      unfold buchstabProduct invFactor F
      rw [← List.prod_toFinset (fun p ↦ 1 - g p) hQnodup]
      rw [← Finset.prod_inv_distrib]
    _ ≤ ∏ p ∈ T, invFactor p := hprod
    _ = (1 - g q)⁻¹ * inverseLocalEulerProduct g q y := by
      simp [T, invFactor, inverseLocalEulerProduct, mem_sievePrimes, mul_comm]
    _ ≤ 3 * inverseLocalEulerProduct g q y := by
      apply mul_le_mul_of_nonneg_right hqfactor
      unfold inverseLocalEulerProduct
      apply Finset.prod_nonneg
      intro p hp
      have hp' := mem_sievePrimes.mp hp
      exact (inv_pos.mpr (sub_pos.mpr (hg p hp'.2.2 (by omega)).2)).le

private theorem oneShift_inverseFactor_le_three {q : ℕ} (hq : 3 ≤ q) :
    (1 - oneShiftDensity q)⁻¹ ≤ (3 : ℝ) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hinv : (q : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hqR
  have hden : 0 < 1 - oneShiftDensity q := by
    unfold oneShiftDensity
    have : (q : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by norm_num) hqR)
    linarith
  apply (inv_le_comm₀ hden (by norm_num : (0 : ℝ) < 3)).2
  norm_num [oneShiftDensity] at hinv ⊢
  linarith

private theorem pairShift_inverseFactor_le_three (h : ℕ)
    {q : ℕ} (hq : 3 ≤ q) :
    (1 - pairShiftDensity h q)⁻¹ ≤ (3 : ℝ) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hinv : (q : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hqR
  have hg : pairShiftDensity h q ≤ 2 / 3 := by
    unfold pairShiftDensity
    split_ifs <;> norm_num at hinv ⊢ <;> linarith
  have hden : 0 < 1 - pairShiftDensity h q := by linarith
  apply (inv_le_comm₀ hden (by norm_num : (0 : ℝ) < 3)).2
  norm_num at hg ⊢
  linarith

/-- Dimension-one inverse product bound on the concrete cutoff prefix. -/
theorem oneShift_betaCutoffPrefix_inverse_bound
    {C : ℝ} (hC : 1 ≤ C)
    (hdimension : ∀ z y : ℕ, 2 ≤ z → z ≤ y →
      inverseLocalEulerProduct oneShiftDensity z y ≤
        C * (Real.log (y : ℝ) / Real.log (z : ℝ)))
    {z y r : ℕ} (hz : 2 ≤ z) (hzy : z ≤ y) :
    (buchstabProduct oneShiftDensity (betaCutoffPrefix z y r))⁻¹ ≤
      (3 * C) * Real.rpow betaRatio ((1 : ℝ) * r) := by
  classical
  let Q := betaCutoffPrefix z y r
  change (buchstabProduct oneShiftDensity Q)⁻¹ ≤
    (3 * C) * Real.rpow betaRatio ((1 : ℝ) * r)
  by_cases hQ : Q = []
  · rw [hQ]
    simp only [buchstabProduct, List.map_nil, List.prod_nil, inv_one]
    have hrpow : 1 ≤ Real.rpow betaRatio ((1 : ℝ) * r) :=
      Real.one_le_rpow (by norm_num [betaRatio]) (by positivity)
    calc
      (1 : ℝ) ≤ 3 * C := by nlinarith
      _ ≤ (3 * C) * Real.rpow betaRatio ((1 : ℝ) * r) := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ (3 : ℝ) * C))
  · let q := Q.getLast hQ
    have hqQ : q ∈ Q := List.getLast_mem hQ
    have hQsub : Q.Sublist (descendingSievePrimes z y) := by
      exact (betaCutoffPrefix_isPrefix z y r (by omega)).sublist
    have hqS := mem_sievePrimes.mp
      (mem_descendingSievePrimes.mp (hQsub.subset hqQ))
    have hQdesc : Q.Pairwise (fun p q ↦ q < p) :=
      (descendingSievePrimes_pairwise z y).sublist hQsub
    have hqmin : ∀ p ∈ Q, q ≤ p :=
      getLast_le_of_pairwise_desc hQ hQdesc
    have hqEligible : betaEligible y r q := by
      have hqCut : q ∈ betaCutoffPrefix z y r := by simpa [Q] using hqQ
      have hqBoth : 1 < q ∧ betaEligible y r q := by
        simpa [betaCutoffPrefix] using (List.mem_filter.mp hqCut).2
      exact hqBoth.2
    have hcut : Real.log (y : ℝ) / Real.log (q : ℝ) ≤ betaRatio ^ r := by
      have hpow : betaRatio ^ (r - 1) ≤ betaRatio ^ r :=
        pow_le_pow_right₀ (by norm_num [betaRatio]) (by omega)
      exact hqEligible.le.trans hpow
    have hbase := inverse_buchstabProduct_le_three_mul_inverseLocalEulerProduct
      (g := oneShiftDensity) (Q := Q) (q := q) (y := y)
      (hQsub.nodup (descendingSievePrimes_nodup z y)) hqQ hqmin
      (fun p hp ↦ (mem_sievePrimes.mp
        (mem_descendingSievePrimes.mp (hQsub.subset hp))).2.2)
      (fun p hp ↦ (mem_sievePrimes.mp
        (mem_descendingSievePrimes.mp (hQsub.subset hp))).2.1)
      (by omega)
      (fun p hp _hp2 ↦ ⟨(oneShiftDensity_pos hp).le,
        oneShiftDensity_lt_one hp⟩)
      (oneShift_inverseFactor_le_three (by omega))
    calc
      (buchstabProduct oneShiftDensity Q)⁻¹ ≤
          3 * inverseLocalEulerProduct oneShiftDensity q y := hbase
      _ ≤ 3 * (C * (Real.log (y : ℝ) / Real.log (q : ℝ))) := by
        gcongr
        exact hdimension q y (by omega) hqS.2.1
      _ ≤ (3 * C) * betaRatio ^ r := by
        nlinarith
      _ = (3 * C) * Real.rpow betaRatio ((1 : ℝ) * r) := by
        congr 1
        rw [one_mul]
        exact (Real.rpow_natCast betaRatio r).symm

/-- Dimension-two inverse product bound on the concrete cutoff prefix. -/
theorem pairShift_betaCutoffPrefix_inverse_bound
    {C : ℝ} (hC : 1 ≤ C)
    (hdimension : ∀ h z y : ℕ, 2 ≤ z → z ≤ y →
      inverseLocalEulerProduct (pairShiftDensity h) z y ≤
        C * (Real.log (y : ℝ) / Real.log (z : ℝ)) ^ 2)
    (h : ℕ) {z y r : ℕ} (hz : 2 ≤ z) (hzy : z ≤ y) :
    (buchstabProduct (pairShiftDensity h) (betaCutoffPrefix z y r))⁻¹ ≤
      (3 * C) * Real.rpow betaRatio ((2 : ℝ) * r) := by
  classical
  let Q := betaCutoffPrefix z y r
  change (buchstabProduct (pairShiftDensity h) Q)⁻¹ ≤
    (3 * C) * Real.rpow betaRatio ((2 : ℝ) * r)
  by_cases hQ : Q = []
  · rw [hQ]
    simp only [buchstabProduct, List.map_nil, List.prod_nil, inv_one]
    have hrpow : 1 ≤ Real.rpow betaRatio ((2 : ℝ) * r) :=
      Real.one_le_rpow (by norm_num [betaRatio]) (by positivity)
    calc
      (1 : ℝ) ≤ 3 * C := by nlinarith
      _ ≤ (3 * C) * Real.rpow betaRatio ((2 : ℝ) * r) := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ (3 : ℝ) * C))
  · let q := Q.getLast hQ
    have hqQ : q ∈ Q := List.getLast_mem hQ
    have hQsub : Q.Sublist (descendingSievePrimes z y) :=
      (betaCutoffPrefix_isPrefix z y r (by omega)).sublist
    have hqS := mem_sievePrimes.mp
      (mem_descendingSievePrimes.mp (hQsub.subset hqQ))
    have hQdesc : Q.Pairwise (fun p q ↦ q < p) :=
      (descendingSievePrimes_pairwise z y).sublist hQsub
    have hqmin : ∀ p ∈ Q, q ≤ p :=
      getLast_le_of_pairwise_desc hQ hQdesc
    have hqEligible : betaEligible y r q := by
      have hqCut : q ∈ betaCutoffPrefix z y r := by simpa [Q] using hqQ
      have hqBoth : 1 < q ∧ betaEligible y r q := by
        simpa [betaCutoffPrefix] using (List.mem_filter.mp hqCut).2
      exact hqBoth.2
    have hratio0 : 0 ≤ Real.log (y : ℝ) / Real.log (q : ℝ) := by
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega)))
        (Real.log_pos (by exact_mod_cast hqS.2.2.one_lt)).le
    have hcut : Real.log (y : ℝ) / Real.log (q : ℝ) ≤ betaRatio ^ r := by
      exact hqEligible.le.trans
        (pow_le_pow_right₀ (by norm_num [betaRatio]) (by omega))
    have hbase := inverse_buchstabProduct_le_three_mul_inverseLocalEulerProduct
      (g := pairShiftDensity h) (Q := Q) (q := q) (y := y)
      (hQsub.nodup (descendingSievePrimes_nodup z y)) hqQ hqmin
      (fun p hp ↦ (mem_sievePrimes.mp
        (mem_descendingSievePrimes.mp (hQsub.subset hp))).2.2)
      (fun p hp ↦ (mem_sievePrimes.mp
        (mem_descendingSievePrimes.mp (hQsub.subset hp))).2.1)
      (by omega)
      (fun p hp hp2 ↦ ⟨(pairShiftDensity_pos hp).le,
        pairShiftDensity_lt_one hp hp2⟩)
      (pairShift_inverseFactor_le_three h (by omega))
    calc
      (buchstabProduct (pairShiftDensity h) Q)⁻¹ ≤
          3 * inverseLocalEulerProduct (pairShiftDensity h) q y := hbase
      _ ≤ 3 * (C * (Real.log (y : ℝ) / Real.log (q : ℝ)) ^ 2) := by
        gcongr
        exact hdimension h q y (by omega) hqS.2.1
      _ ≤ 3 * (C * (betaRatio ^ r) ^ 2) := by
        gcongr
      _ = (3 * C) * Real.rpow betaRatio ((2 : ℝ) * r) := by
        have hrpow : Real.rpow betaRatio ((2 : ℝ) * r) =
            betaRatio ^ (2 * r) := by
          rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by norm_num]
          exact Real.rpow_natCast betaRatio (2 * r)
        rw [hrpow]
        rw [← pow_mul]
        ring

theorem buchstabProduct_descendingSievePrimes
    (g : ℕ → ℝ) (z y : ℕ) :
    buchstabProduct g (descendingSievePrimes z y) =
      localEulerProduct g z y := by
  classical
  unfold buchstabProduct localEulerProduct descendingSievePrimes
  rw [List.map_reverse, List.prod_reverse]
  symm
  simpa using List.prod_toFinset (fun p ↦ 1 - g p)
    (Finset.sort_nodup (sievePrimes z y) (fun a b : ℕ ↦ a ≤ b))

/-- The stopping failure forces every upper boundary term to start at depth
`S-100`. -/
theorem upperFailureTerm_start_depth
    {z y S fuel : ℕ} {t : List ℕ × List ℕ}
    (hy : 1 < y)
    (ht : t ∈ upperFailureTerms (descendingRosserStop 100 (y ^ S))
      fuel [] (descendingSievePrimes z y)) :
    S - 100 ≤ t.1.length := by
  have hfail : ¬ rosserStoppingPredicate 100 (y ^ S) t.1.reverse :=
    upperFailureTerms_not_descendingRosserStoppingPredicate ht
  have hupper : ∀ p ∈ t.1.reverse, p ≤ y := by
    intro p hp
    have hpChain : p ∈ t.1 := by simpa using hp
    have hsub := upperFailureTerms_chain_sublist
      (descendingRosserStop 100 (y ^ S)) fuel []
        (descendingSievePrimes z y) ht
    exact (mem_sievePrimes.mp
      (mem_descendingSievePrimes.mp (hsub.subset hpChain))).2.1
  have hdepth := Erdos851.RosserBoundaryEstimate.stopping_failure_forces_depth
    hy rfl hupper hfail
  simp only [List.length_reverse] at hdepth
  omega

/-- Lower boundary terms have the same forced starting depth. -/
theorem lowerFailureTerm_start_depth
    {z y S fuel : ℕ} {t : List ℕ × List ℕ}
    (hy : 1 < y)
    (ht : t ∈ lowerFailureTerms (descendingRosserStop 100 (y ^ S))
      fuel [] (descendingSievePrimes z y)) :
    S - 100 ≤ t.1.length := by
  have hfail : ¬ rosserStoppingPredicate 100 (y ^ S) t.1.reverse :=
    lowerFailureTerms_not_descendingRosserStoppingPredicate ht
  have hupper : ∀ p ∈ t.1.reverse, p ≤ y := by
    intro p hp
    have hpChain : p ∈ t.1 := by simpa using hp
    have hsub := lowerFailureTerms_chain_sublist
      (descendingRosserStop 100 (y ^ S)) fuel []
        (descendingSievePrimes z y) ht
    exact (mem_sievePrimes.mp
      (mem_descendingSievePrimes.mp (hsub.subset hpChain))).2.1
  have hdepth := Erdos851.RosserBoundaryEstimate.stopping_failure_forces_depth
    hy rfl hupper hfail
  simp only [List.length_reverse] at hdepth
  omega

/-- The LocalEulerProducts dimension-one estimate constructs both concrete
upper and lower per-depth product-ratio bounds, with no abstract sieve
hypothesis remaining. -/
theorem exists_oneShift_concrete_hasDepthProductRatio :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ z y S fuel : ℕ, 2 ≤ z → z ≤ y → 1 < y → 101 ≤ S →
        let P := descendingSievePrimes z y
        let stop := descendingRosserStop 100 (y ^ S)
        HasDepthProductRatio oneShiftDensity
            (upperFailureTerms stop fuel [] P)
            (localEulerProduct oneShiftDensity z y) A 1 (S - 100) fuel ∧
          HasDepthProductRatio oneShiftDensity
            (lowerFailureTerms stop fuel [] P)
            (localEulerProduct oneShiftDensity z y) A 1 (S - 100) fuel := by
  obtain ⟨C, hC, hdimension⟩ := exists_oneShift_dimension_bound_one_le
  refine ⟨3 * C, by nlinarith, ?_⟩
  intro z y S fuel hz hzy hy hS
  dsimp only
  let P := descendingSievePrimes z y
  let stop := descendingRosserStop 100 (y ^ S)
  have hx0 : ∀ p, 0 ≤ oneShiftDensity p := by
    intro p
    unfold oneShiftDensity
    positivity
  have hx1 : ∀ p ∈ P, oneShiftDensity p < 1 := by
    intro p hp
    exact oneShiftDensity_lt_one
      (mem_sievePrimes.mp (mem_descendingSievePrimes.mp hp)).2.2
  have hV : localEulerProduct oneShiftDensity z y =
      buchstabProduct oneShiftDensity P := by
    exact (buchstabProduct_descendingSievePrimes oneShiftDensity z y).symm
  have hprefix : ∀ r ≤ fuel, betaCutoffPrefix z y r <+: P := by
    intro r _hr
    exact betaCutoffPrefix_isPrefix z y r hy.le
  constructor
  · apply upper_hasDepthProductRatio_of_prefixProductRatio
      stop oneShiftDensity fuel [] (betaCutoffPrefix z y)
      hx0 hx1 (descendingSievePrimes_nodup z y) hV hprefix
    · intro r _hr t ht hlen
      exact upperFailureTerm_chain_sublist_betaCutoffPrefix ht hS hlen
    · intro t ht
      exact upperFailureTerm_start_depth hy ht
    · nlinarith
    · intro r _hr _hstart
      exact oneShift_betaCutoffPrefix_inverse_bound hC hdimension hz hzy
  · apply lower_hasDepthProductRatio_of_prefixProductRatio
      stop oneShiftDensity fuel [] (betaCutoffPrefix z y)
      hx0 hx1 (descendingSievePrimes_nodup z y) hV hprefix
    · intro r _hr t ht hlen
      exact lowerFailureTerm_chain_sublist_betaCutoffPrefix ht hS hlen
    · intro t ht
      exact lowerFailureTerm_start_depth hy ht
    · nlinarith
    · intro r _hr _hstart
      exact oneShift_betaCutoffPrefix_inverse_bound hC hdimension hz hzy

/-- Uniform dimension-two analogue, independent of the shift difference. -/
theorem exists_pairShift_concrete_hasDepthProductRatio :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ h z y S fuel : ℕ, 2 ≤ z → z ≤ y → 1 < y → 101 ≤ S →
        let P := descendingSievePrimes z y
        let stop := descendingRosserStop 100 (y ^ S)
        HasDepthProductRatio (pairShiftDensity h)
            (upperFailureTerms stop fuel [] P)
            (localEulerProduct (pairShiftDensity h) z y)
            A 2 (S - 100) fuel ∧
          HasDepthProductRatio (pairShiftDensity h)
            (lowerFailureTerms stop fuel [] P)
            (localEulerProduct (pairShiftDensity h) z y)
            A 2 (S - 100) fuel := by
  obtain ⟨C, hC, hdimension⟩ := exists_pairShift_dimension_bound_one_le
  refine ⟨3 * C, by nlinarith, ?_⟩
  intro h z y S fuel hz hzy hy hS
  dsimp only
  let P := descendingSievePrimes z y
  let stop := descendingRosserStop 100 (y ^ S)
  have hx0 : ∀ p, 0 ≤ pairShiftDensity h p := by
    intro p
    unfold pairShiftDensity
    split_ifs <;> positivity
  have hx1 : ∀ p ∈ P, pairShiftDensity h p < 1 := by
    intro p hp
    have hp' := mem_sievePrimes.mp (mem_descendingSievePrimes.mp hp)
    exact pairShiftDensity_lt_one hp'.2.2 (by omega)
  have hV : localEulerProduct (pairShiftDensity h) z y =
      buchstabProduct (pairShiftDensity h) P := by
    exact (buchstabProduct_descendingSievePrimes (pairShiftDensity h) z y).symm
  have hprefix : ∀ r ≤ fuel, betaCutoffPrefix z y r <+: P := by
    intro r _hr
    exact betaCutoffPrefix_isPrefix z y r hy.le
  constructor
  · apply upper_hasDepthProductRatio_of_prefixProductRatio
      stop (pairShiftDensity h) fuel [] (betaCutoffPrefix z y)
      hx0 hx1 (descendingSievePrimes_nodup z y) hV hprefix
    · intro r _hr t ht hlen
      exact upperFailureTerm_chain_sublist_betaCutoffPrefix ht hS hlen
    · intro t ht
      exact upperFailureTerm_start_depth hy ht
    · nlinarith
    · intro r _hr _hstart
      exact pairShift_betaCutoffPrefix_inverse_bound hC hdimension h hz hzy
  · apply lower_hasDepthProductRatio_of_prefixProductRatio
      stop (pairShiftDensity h) fuel [] (betaCutoffPrefix z y)
      hx0 hx1 (descendingSievePrimes_nodup z y) hV hprefix
    · intro r _hr t ht hlen
      exact lowerFailureTerm_chain_sublist_betaCutoffPrefix ht hS hlen
    · intro t ht
      exact lowerFailureTerm_start_depth hy ht
    · nlinarith
    · intro r _hr _hstart
      exact pairShift_betaCutoffPrefix_inverse_bound hC hdimension h hz hzy

/-- Concrete dimension-one finite fundamental lemma in recursive main-term
form.  The displayed logarithmic threshold is the only largeness condition
on `S`; all product-ratio and boundary hypotheses have been discharged. -/
theorem exists_oneShift_concrete_mainTerm_bounds :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ z y S fuel : ℕ, 2 ≤ z → z ≤ y → 1 < y → 101 ≤ S →
        (descendingSievePrimes z y).length ≤ fuel →
        Real.log A ≤ 2 * (S - 100 : ℕ) / 99 →
        let P := descendingSievePrimes z y
        let stop := descendingRosserStop 100 (y ^ S)
        let V := localEulerProduct oneShiftDensity z y
        let eta := (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)
        (1 - eta) * V ≤ rosserLowerEval stop oneShiftDensity fuel [] P ∧
          rosserUpperEval stop oneShiftDensity fuel [] P ≤ (1 + eta) * V := by
  obtain ⟨A, hA, hdepth⟩ := exists_oneShift_concrete_hasDepthProductRatio
  refine ⟨A, hA, ?_⟩
  intro z y S fuel hz hzy hy hS hfuel hlog
  dsimp only
  let P := descendingSievePrimes z y
  let stop := descendingRosserStop 100 (y ^ S)
  let V := localEulerProduct oneShiftDensity z y
  have hratios := hdepth z y S fuel hz hzy hy hS
  have hbounds := rosserBoundaries_le_geometric_of_depthProductRatio
    stop oneShiftDensity ([] : List ℕ) P
    (oneShift_localEulerProduct_pos (z := z) (y := y)).le
    hA (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
    hratios.1 hratios.2 (by
      intro r hrstart _hrfuel
      have hstartR : ((S - 100 : ℕ) : ℝ) ≤ r := by exact_mod_cast hrstart
      norm_num
      nlinarith)
  have heq := rosser_eval_sub_product_eq_boundary
    stop oneShiftDensity fuel [] P hfuel
  have hV : buchstabProduct oneShiftDensity P = V := by
    exact buchstabProduct_descendingSievePrimes oneShiftDensity z y
  rw [hV] at heq
  change
    (1 - (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) * V ≤
        rosserLowerEval stop oneShiftDensity fuel [] P ∧
      rosserUpperEval stop oneShiftDensity fuel [] P ≤
        (1 + (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) * V
  constructor
  · nlinarith [hbounds.2, heq.2]
  · nlinarith [hbounds.1, heq.1]

/-- Uniform concrete dimension-two finite fundamental lemma. -/
theorem exists_pairShift_concrete_mainTerm_bounds :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ h z y S fuel : ℕ, 2 ≤ z → z ≤ y → 1 < y → 101 ≤ S →
        (descendingSievePrimes z y).length ≤ fuel →
        Real.log A ≤ 4 * (S - 100 : ℕ) / 99 →
        let P := descendingSievePrimes z y
        let stop := descendingRosserStop 100 (y ^ S)
        let V := localEulerProduct (pairShiftDensity h) z y
        let eta := (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)
        (1 - eta) * V ≤
            rosserLowerEval stop (pairShiftDensity h) fuel [] P ∧
          rosserUpperEval stop (pairShiftDensity h) fuel [] P ≤
            (1 + eta) * V := by
  obtain ⟨A, hA, hdepth⟩ := exists_pairShift_concrete_hasDepthProductRatio
  refine ⟨A, hA, ?_⟩
  intro h z y S fuel hz hzy hy hS hfuel hlog
  dsimp only
  let P := descendingSievePrimes z y
  let stop := descendingRosserStop 100 (y ^ S)
  let V := localEulerProduct (pairShiftDensity h) z y
  have hratios := hdepth h z y S fuel hz hzy hy hS
  have hbounds := rosserBoundaries_le_geometric_of_depthProductRatio
    stop (pairShiftDensity h) ([] : List ℕ) P
    (pairShift_localEulerProduct_pos h (z := z) (y := y) hz).le
    hA (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 2)
    hratios.1 hratios.2 (by
      intro r hrstart _hrfuel
      have hstartR : ((S - 100 : ℕ) : ℝ) ≤ r := by exact_mod_cast hrstart
      norm_num
      nlinarith)
  have heq := rosser_eval_sub_product_eq_boundary
    stop (pairShiftDensity h) fuel [] P hfuel
  have hV : buchstabProduct (pairShiftDensity h) P = V := by
    exact buchstabProduct_descendingSievePrimes (pairShiftDensity h) z y
  rw [hV] at heq
  change
    (1 - (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) * V ≤
        rosserLowerEval stop (pairShiftDensity h) fuel [] P ∧
      rosserUpperEval stop (pairShiftDensity h) fuel [] P ≤
        (1 + (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) * V
  constructor
  · nlinarith [hbounds.2, heq.2]
  · nlinarith [hbounds.1, heq.1]

/-! ### Finite ascending-list formulation -/

/-- Concrete one-dimensional beta-sieve fundamental lemma in the finite
combinatorial-sieve convention.  The input primes are sorted increasingly;
the recursive proof above reads exactly their reverse. -/
theorem exists_oneShift_concrete_finiteMainTerm_bounds :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ z y S : ℕ, 2 ≤ z → z ≤ y → 1 < y → 101 ≤ S →
        Real.log A ≤ 2 * (S - 100 : ℕ) / 99 →
        let P := (sievePrimes z y).sort (fun a b ↦ a ≤ b)
        let V := localEulerProduct oneShiftDensity z y
        let eta := (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)
        (1 - eta) * V ≤
            lowerMainTerm (rosserStoppingPredicate 100 (y ^ S))
              oneShiftDensity P ∧
          upperMainTerm (rosserStoppingPredicate 100 (y ^ S))
              oneShiftDensity P ≤ (1 + eta) * V := by
  classical
  obtain ⟨A, hA, hmain⟩ := exists_oneShift_concrete_mainTerm_bounds
  refine ⟨A, hA, ?_⟩
  intro z y S hz hzy hy hS hlog
  dsimp only
  let P := (sievePrimes z y).sort (fun a b ↦ a ≤ b)
  have hrecursive := hmain z y S P.length hz hzy hy hS (by
    simp [P, descendingSievePrimes]) hlog
  have hstop : descendingRosserStop 100 (y ^ S) =
      (fun s ↦ decide (rosserStoppingPredicate 100 (y ^ S) s.reverse)) := by
    funext s
    rw [Bool.eq_iff_iff]
    simp [descendingRosserStoppingPredicate]
  rw [Erdos851.FiniteRecursiveBridge.lowerMainTerm_eq_rosserLowerEval,
    Erdos851.FiniteRecursiveBridge.upperMainTerm_eq_rosserUpperEval]
  rw [← hstop]
  simpa [P, descendingSievePrimes] using hrecursive

/-- Concrete two-dimensional finite beta-sieve fundamental lemma, uniformly
in the shift difference `h`. -/
theorem exists_pairShift_concrete_finiteMainTerm_bounds :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ h z y S : ℕ, 2 ≤ z → z ≤ y → 1 < y → 101 ≤ S →
        Real.log A ≤ 4 * (S - 100 : ℕ) / 99 →
        let P := (sievePrimes z y).sort (fun a b ↦ a ≤ b)
        let V := localEulerProduct (pairShiftDensity h) z y
        let eta := (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)
        (1 - eta) * V ≤
            lowerMainTerm (rosserStoppingPredicate 100 (y ^ S))
              (pairShiftDensity h) P ∧
          upperMainTerm (rosserStoppingPredicate 100 (y ^ S))
              (pairShiftDensity h) P ≤ (1 + eta) * V := by
  classical
  obtain ⟨A, hA, hmain⟩ := exists_pairShift_concrete_mainTerm_bounds
  refine ⟨A, hA, ?_⟩
  intro h z y S hz hzy hy hS hlog
  dsimp only
  let P := (sievePrimes z y).sort (fun a b ↦ a ≤ b)
  have hrecursive := hmain h z y S P.length hz hzy hy hS (by
    simp [P, descendingSievePrimes]) hlog
  have hstop : descendingRosserStop 100 (y ^ S) =
      (fun s ↦ decide (rosserStoppingPredicate 100 (y ^ S) s.reverse)) := by
    funext s
    rw [Bool.eq_iff_iff]
    simp [descendingRosserStoppingPredicate]
  rw [Erdos851.FiniteRecursiveBridge.lowerMainTerm_eq_rosserLowerEval,
    Erdos851.FiniteRecursiveBridge.upperMainTerm_eq_rosserUpperEval]
  rw [← hstop]
  simpa [P, descendingSievePrimes] using hrecursive

end BetaSieveFundamental

end

/-! ### Upstream module `ErdosProblems/Erdos851/FiniteBetaProductRatio.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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
/-!
# Applying the finite combinatorial sieve

This file performs the finite coefficient and remainder bookkeeping needed
to apply the stopped lower and upper inclusion--exclusion sums to a weighted
finite set.  It is deliberately independent of the analytic estimate for
the beta-sieve boundary.
-/

namespace FiniteSieveApplication

open Erdos851.FiniteCombinatorialSieve

variable {ι Ω : Type*}

/-- A fixed classical `0/1` representative of a bad-event indicator. -/
noncomputable def badWeight (bad : Ω → ι → Prop) (x : Ω) (p : ι) : ℝ := by
  classical
  exact if bad x p then 1 else 0

/-- The weighted mass of the simultaneous bad events indexed by a chain. -/
noncomputable def intersectionMass (S : Finset Ω) (w : Ω → ℝ)
    (bad : Ω → ι → Prop) (t : List ι) : ℝ := by
  classical
  exact ∑ x ∈ S, w x * chainWeight (badWeight bad x) t

/-- The weighted mass left after all bad events in `P` have been removed. -/
noncomputable def siftedMass (S : Finset Ω) (w : Ω → ℝ)
    (bad : Ω → ι → Prop) (P : List ι) : ℝ := by
  classical
  exact ∑ x ∈ S, w x * if ∀ p ∈ P, ¬ bad x p then 1 else 0

/-- The result of summing the pointwise lower combinatorial weight over the
finite weighted set. -/
noncomputable def lowerWeightedExpansion (S : Finset Ω) (w : Ω → ℝ)
    (bad : Ω → ι → Prop) (A : List ι → Prop) (P : List ι) : ℝ := by
  classical
  exact ∑ x ∈ S, w x * lowerMainTerm A (badWeight bad x) P

/-- The corresponding upper combinatorial expansion. -/
noncomputable def upperWeightedExpansion (S : Finset Ω) (w : Ω → ℝ)
    (bad : Ω → ι → Prop) (A : List ι → Prop) (P : List ι) : ℝ := by
  classical
  exact ∑ x ∈ S, w x * upperMainTerm A (badWeight bad x) P

/-- Absolute remainder mass over those sublists satisfying a chosen support
condition. -/
noncomputable def admissibleRemainderAbs (Adm : List ι → Prop)
    (R : List ι → ℝ) (P : List ι) : ℝ := by
  classical
  exact (P.sublists.map fun t => if Adm t then |R t| else 0).sum

noncomputable def lowerSignedRemainder (A : List ι → Prop)
    (R : List ι → ℝ) (P : List ι) : ℝ := by
  classical
  exact (P.sublists.map fun t =>
    if LowerAdmissible A t then (-1 : ℝ) ^ t.length * R t else 0).sum

private noncomputable def lowerSignedRemainderTerm (A : List ι → Prop)
    (R : List ι → ℝ) (t : List ι) : ℝ := by
  classical
  exact if LowerAdmissible A t then (-1 : ℝ) ^ t.length * R t else 0

noncomputable def upperSignedRemainder (A : List ι → Prop)
    (R : List ι → ℝ) (P : List ι) : ℝ := by
  classical
  exact (P.sublists.map fun t =>
    if UpperAdmissible A t then (-1 : ℝ) ^ t.length * R t else 0).sum

private noncomputable def upperSignedRemainderTerm (A : List ι → Prop)
    (R : List ι → ℝ) (t : List ι) : ℝ := by
  classical
  exact if UpperAdmissible A t then (-1 : ℝ) ^ t.length * R t else 0

private theorem finset_sum_mul_list_sum_swap
    (S : Finset Ω) (w : Ω → ℝ) (L : List ι) (f : Ω → ι → ℝ) :
    (∑ x ∈ S, w x * (L.map (f x)).sum) =
      (L.map fun t => ∑ x ∈ S, w x * f x t).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      rw [ih]

private theorem lower_expansion_term
    (S : Finset Ω) (w : Ω → ℝ) (bad : Ω → ι → Prop)
    (A : List ι → Prop) (g : ι → ℝ) (X : ℝ) (R : List ι → ℝ)
    (t : List ι)
    (happrox : intersectionMass S w bad t =
      X * chainWeight g t + R t) :
    (∑ x ∈ S, w x * lowerTerm A (badWeight bad x) t) =
      X * lowerTerm A g t +
        lowerSignedRemainderTerm A R t := by
  classical
  by_cases ht : LowerAdmissible A t
  · simp only [lowerTerm, lowerSignedRemainderTerm, if_pos ht]
    calc
      (∑ x ∈ S, w x * ((-1 : ℝ) ^ t.length *
          chainWeight (badWeight bad x) t)) =
          (-1 : ℝ) ^ t.length * intersectionMass S w bad t := by
            rw [intersectionMass, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            exact mul_left_comm (w x) ((-1 : ℝ) ^ t.length)
              (chainWeight (badWeight bad x) t)
      _ = X * ((-1 : ℝ) ^ t.length * chainWeight g t) +
          (-1 : ℝ) ^ t.length * R t := by rw [happrox]; ring
  · simp [lowerTerm, lowerSignedRemainderTerm, ht]

private theorem upper_expansion_term
    (S : Finset Ω) (w : Ω → ℝ) (bad : Ω → ι → Prop)
    (A : List ι → Prop) (g : ι → ℝ) (X : ℝ) (R : List ι → ℝ)
    (t : List ι)
    (happrox : intersectionMass S w bad t =
      X * chainWeight g t + R t) :
    (∑ x ∈ S, w x * upperTerm A (badWeight bad x) t) =
      X * upperTerm A g t +
        upperSignedRemainderTerm A R t := by
  classical
  by_cases ht : UpperAdmissible A t
  · simp only [upperTerm, upperSignedRemainderTerm, if_pos ht]
    calc
      (∑ x ∈ S, w x * ((-1 : ℝ) ^ t.length *
          chainWeight (badWeight bad x) t)) =
          (-1 : ℝ) ^ t.length * intersectionMass S w bad t := by
            rw [intersectionMass, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            exact mul_left_comm (w x) ((-1 : ℝ) ^ t.length)
              (chainWeight (badWeight bad x) t)
      _ = X * ((-1 : ℝ) ^ t.length * chainWeight g t) +
          (-1 : ℝ) ^ t.length * R t := by rw [happrox]; ring
  · simp [upperTerm, upperSignedRemainderTerm, ht]

/-- Exact lower main-term/remainder decomposition, before any absolute-value
estimate is made. -/
theorem lowerWeightedExpansion_eq
    (S : Finset Ω) (w : Ω → ℝ) (bad : Ω → ι → Prop)
    (A : List ι → Prop) (g : ι → ℝ) (X : ℝ) (R : List ι → ℝ)
    (P : List ι)
    (happrox : ∀ t ∈ P.sublists, intersectionMass S w bad t =
      X * chainWeight g t + R t) :
    lowerWeightedExpansion S w bad A P =
      X * lowerMainTerm A g P + lowerSignedRemainder A R P := by
  classical
  unfold lowerWeightedExpansion lowerMainTerm lowerSignedRemainder
  rw [finset_sum_mul_list_sum_swap]
  have haux : ∀ L : List (List ι),
      (∀ t ∈ L, intersectionMass S w bad t = X * chainWeight g t + R t) →
      (L.map fun t => ∑ x ∈ S,
          w x * lowerTerm A (badWeight bad x) t).sum =
        X * (L.map (lowerTerm A g)).sum +
          (L.map fun t => lowerSignedRemainderTerm A R t).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons t L ih =>
        have htail : ∀ u ∈ L, intersectionMass S w bad u =
            X * chainWeight g u + R u := by
          intro u hu
          exact hL u (by simp [hu])
        simp only [List.map_cons, List.sum_cons]
        rw [lower_expansion_term S w bad A g X R t (hL t (by simp)), ih htail]
        ring
  simpa [lowerSignedRemainderTerm] using haux P.sublists happrox

/-- Exact upper main-term/remainder decomposition. -/
theorem upperWeightedExpansion_eq
    (S : Finset Ω) (w : Ω → ℝ) (bad : Ω → ι → Prop)
    (A : List ι → Prop) (g : ι → ℝ) (X : ℝ) (R : List ι → ℝ)
    (P : List ι)
    (happrox : ∀ t ∈ P.sublists, intersectionMass S w bad t =
      X * chainWeight g t + R t) :
    upperWeightedExpansion S w bad A P =
      X * upperMainTerm A g P + upperSignedRemainder A R P := by
  classical
  unfold upperWeightedExpansion upperMainTerm upperSignedRemainder
  rw [finset_sum_mul_list_sum_swap]
  have haux : ∀ L : List (List ι),
      (∀ t ∈ L, intersectionMass S w bad t = X * chainWeight g t + R t) →
      (L.map fun t => ∑ x ∈ S,
          w x * upperTerm A (badWeight bad x) t).sum =
        X * (L.map (upperTerm A g)).sum +
          (L.map fun t => upperSignedRemainderTerm A R t).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons t L ih =>
        have htail : ∀ u ∈ L, intersectionMass S w bad u =
            X * chainWeight g u + R u := by
          intro u hu
          exact hL u (by simp [hu])
        simp only [List.map_cons, List.sum_cons]
        rw [upper_expansion_term S w bad A g X R t (hL t (by simp)), ih htail]
        ring
  simpa [upperSignedRemainderTerm] using haux P.sublists happrox

theorem neg_admissibleRemainderAbs_le_lowerSignedRemainder
    (A : List ι → Prop) (R : List ι → ℝ) (P : List ι) :
    -admissibleRemainderAbs (LowerAdmissible A) R P ≤
      lowerSignedRemainder A R P := by
  classical
  unfold admissibleRemainderAbs lowerSignedRemainder
  generalize P.sublists = L
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hadm : LowerAdmissible A t
      · simp only [if_pos hadm]
        have ht := neg_abs_le ((-1 : ℝ) ^ t.length * R t)
        have ht' : -|R t| ≤ (-1 : ℝ) ^ t.length * R t := by
          simpa [abs_mul] using ht
        linarith
      · simp [hadm, ih]

theorem upperSignedRemainder_le_admissibleRemainderAbs
    (A : List ι → Prop) (R : List ι → ℝ) (P : List ι) :
    upperSignedRemainder A R P ≤
      admissibleRemainderAbs (UpperAdmissible A) R P := by
  classical
  unfold admissibleRemainderAbs upperSignedRemainder
  apply List.sum_le_sum
  intro t ht
  by_cases hadm : UpperAdmissible A t
  · simp only [if_pos hadm]
    have h := le_abs_self ((-1 : ℝ) ^ t.length * R t)
    simpa [abs_mul] using h
  · simp [hadm]

/-- Summing the pointwise lower combinatorial-sieve inequality over a
nonnegatively weighted finite set. -/
theorem lowerWeightedExpansion_le_siftedMass
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : Ω → ι → Prop) (A : List ι → Prop) (P : List ι) :
    lowerWeightedExpansion S w bad A P ≤ siftedMass S w bad P := by
  classical
  unfold lowerWeightedExpansion siftedMass
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hw x)
  have hweight : badWeight bad x = eventWeight (bad x) := by
    funext p
    by_cases hp : bad x p <;> simp [badWeight, eventWeight, hp]
  rw [hweight]
  exact lowerSieve_pointwise A (bad x) P

/-- Summing the pointwise upper combinatorial-sieve inequality. -/
theorem siftedMass_le_upperWeightedExpansion
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : Ω → ι → Prop) (A : List ι → Prop) (P : List ι) :
    siftedMass S w bad P ≤ upperWeightedExpansion S w bad A P := by
  classical
  unfold siftedMass upperWeightedExpansion
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hw x)
  have hweight : badWeight bad x = eventWeight (bad x) := by
    funext p
    by_cases hp : bad x p <;> simp [badWeight, eventWeight, hp]
  rw [hweight]
  exact upperSieve_pointwise A (bad x) P

/-- Abstract finite lower-sieve application with the complete accumulated
remainder displayed explicitly. -/
theorem lowerMain_sub_remainder_le_siftedMass
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : Ω → ι → Prop) (A : List ι → Prop)
    (g : ι → ℝ) (X : ℝ) (R : List ι → ℝ) (P : List ι)
    (happrox : ∀ t ∈ P.sublists, intersectionMass S w bad t =
      X * chainWeight g t + R t) :
    X * lowerMainTerm A g P -
        admissibleRemainderAbs (LowerAdmissible A) R P ≤
      siftedMass S w bad P := by
  have hexact := lowerWeightedExpansion_eq S w bad A g X R P happrox
  have hrem := neg_admissibleRemainderAbs_le_lowerSignedRemainder A R P
  have hpoint := lowerWeightedExpansion_le_siftedMass S w hw bad A P
  rw [hexact] at hpoint
  linarith

/-- Abstract finite upper-sieve application. -/
theorem siftedMass_le_upperMain_add_remainder
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : Ω → ι → Prop) (A : List ι → Prop)
    (g : ι → ℝ) (X : ℝ) (R : List ι → ℝ) (P : List ι)
    (happrox : ∀ t ∈ P.sublists, intersectionMass S w bad t =
      X * chainWeight g t + R t) :
    siftedMass S w bad P ≤
      X * upperMainTerm A g P +
        admissibleRemainderAbs (UpperAdmissible A) R P := by
  have hexact := upperWeightedExpansion_eq S w bad A g X R P happrox
  have hrem := upperSignedRemainder_le_admissibleRemainderAbs A R P
  have hpoint := siftedMass_le_upperWeightedExpansion S w hw bad A P
  rw [hexact] at hpoint
  linarith

/-! ## Bounding the accumulated remainder by the square of the level -/

private theorem pairwise_lt_of_pairwise_le_of_nodup (P : List ℕ)
    (hsort : P.Pairwise (· ≤ ·)) (hnodup : P.Nodup) :
    P.Pairwise (· < ·) := by
  induction P with
  | nil => simp
  | cons p P ih =>
      rw [List.pairwise_cons] at hsort ⊢
      rw [List.nodup_cons] at hnodup
      refine ⟨?_, ih hsort.2 hnodup.2⟩
      intro q hq
      exact lt_of_le_of_ne (hsort.1 q hq) fun hpq =>
        hnodup.1 (hpq ▸ hq)

/-- On sublists of one sorted list of distinct primes, taking the product is
injective.  This is the finite unique-factorization input in the `D²`
remainder bound. -/
theorem prod_injective_on_sublists (P : List ℕ)
    (hsort : P.Pairwise (· ≤ ·)) (hnodup : P.Nodup)
    (hprime : ∀ p ∈ P, p.Prime) :
    ∀ ⦃t⦄, t ∈ P.sublists → ∀ ⦃u⦄, u ∈ P.sublists →
      t.prod = u.prod → t = u := by
  classical
  intro t ht u hu hprod
  have htsub : List.Sublist t P := List.mem_sublists.mp ht
  have husub : List.Sublist u P := List.mem_sublists.mp hu
  have htnodup : t.Nodup := hnodup.sublist htsub
  have hunodup : u.Nodup := hnodup.sublist husub
  have htprime : ∀ p ∈ t, p.Prime := by
    intro p hp
    exact hprime p (htsub.subset hp)
  have huprime : ∀ p ∈ u, p.Prime := by
    intro p hp
    exact hprime p (husub.subset hp)
  have htpf : t.prod.primeFactors = t.toFinset := by
    have htprod : t.toFinset.prod id = t.prod := by
      simpa using List.prod_toFinset id htnodup
    rw [← htprod]
    simpa using Nat.primeFactors_prod
      (s := t.toFinset) (fun p hp => htprime p (List.mem_toFinset.mp hp))
  have hupf : u.prod.primeFactors = u.toFinset := by
    have huprod : u.toFinset.prod id = u.prod := by
      simpa using List.prod_toFinset id hunodup
    rw [← huprod]
    simpa using Nat.primeFactors_prod
      (s := u.toFinset) (fun p hp => huprime p (List.mem_toFinset.mp hp))
  have hfin : t.toFinset = u.toFinset := by
    rw [← htpf, ← hupf, hprod]
  have hstrict := pairwise_lt_of_pairwise_le_of_nodup P hsort hnodup
  apply (hstrict.sublist htsub).eq_of_mem_iff (hstrict.sublist husub)
  intro p
  constructor
  · intro hp
    have hpfin : p ∈ t.toFinset := List.mem_toFinset.mpr hp
    rw [hfin] at hpfin
    exact List.mem_toFinset.mp hpfin
  · intro hp
    have hpfin : p ∈ u.toFinset := List.mem_toFinset.mpr hp
    rw [← hfin] at hpfin
    exact List.mem_toFinset.mp hpfin

private noncomputable def admissibilityFlag (Adm : List ι → Prop)
    (t : List ι) : Bool := by
  classical
  exact if Adm t then true else false

@[simp] private theorem admissibilityFlag_eq_true
    (Adm : List ι → Prop) (t : List ι) :
    admissibilityFlag Adm t = true ↔ Adm t := by
  classical
  simp [admissibilityFlag]

private theorem admissibleRemainderAbs_eq_filter
    (Adm : List ι → Prop) (R : List ι → ℝ) (P : List ι) :
    admissibleRemainderAbs Adm R P =
      (((P.sublists.filter (admissibilityFlag Adm)).map fun t => |R t|).sum) := by
  classical
  unfold admissibleRemainderAbs
  generalize P.sublists = L
  induction L with
  | nil => simp
  | cons t L ih =>
      by_cases ht : Adm t <;> simp [admissibilityFlag, ht, ih]

/-- If admissible chains have distinct positive integral products at most
`D`, and the remainder at a chain is at most its product, their accumulated
absolute remainder is at most `D²`. -/
theorem admissibleRemainderAbs_le_sq
    (P : List ℕ) (Adm : List ℕ → Prop) (R : List ℕ → ℝ) (D : ℕ)
    (hsort : P.Pairwise (· ≤ ·)) (hnodup : P.Nodup)
    (hprime : ∀ p ∈ P, p.Prime)
    (hsupport : ∀ t ∈ P.sublists, Adm t → t.prod ≤ D)
    (hrem : ∀ t ∈ P.sublists, Adm t → |R t| ≤ (t.prod : ℝ)) :
    admissibleRemainderAbs Adm R P ≤ (D : ℝ) ^ 2 := by
  classical
  let L := P.sublists.filter (admissibilityFlag Adm)
  have hLsub : ∀ t ∈ L, t ∈ P.sublists := by
    intro t ht
    exact (List.mem_filter.mp ht).1
  have hLadm : ∀ t ∈ L, Adm t := by
    intro t ht
    exact (admissibilityFlag_eq_true Adm t).mp (List.mem_filter.mp ht).2
  have hLnodup : L.Nodup := hnodup.sublists.filter _
  have hprodNodup : (L.map List.prod).Nodup := by
    apply hLnodup.map_on
    intro t ht u hu htu
    exact prod_injective_on_sublists P hsort hnodup hprime
      (hLsub t ht) (hLsub u hu) htu
  have hproducts : (L.map List.prod).toFinset ⊆ Finset.Icc 1 D := by
    intro d hd
    rw [List.mem_toFinset] at hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
    rw [Finset.mem_Icc]
    constructor
    · apply List.one_le_prod
      intro p hp
      exact (hprime p ((List.mem_sublists.mp (hLsub t ht)).subset hp)).one_le
    · exact hsupport t (hLsub t ht) (hLadm t ht)
  have hlength : L.length ≤ D := by
    have hcard := Finset.card_le_card hproducts
    rw [List.toFinset_card_of_nodup hprodNodup, Nat.card_Icc] at hcard
    simpa using hcard
  rw [admissibleRemainderAbs_eq_filter]
  change (L.map fun t => |R t|).sum ≤ (D : ℝ) ^ 2
  calc
    (L.map fun t => |R t|).sum ≤ (L.map fun _ => (D : ℝ)).sum := by
      apply List.sum_le_sum
      intro t ht
      exact (hrem t (hLsub t ht) (hLadm t ht)).trans
        (Nat.cast_le.mpr (hsupport t (hLsub t ht) (hLadm t ht)))
    _ = (L.length : ℝ) * D := by simp
    _ ≤ (D : ℝ) * D := by
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlength) (Nat.cast_nonneg D)
    _ = (D : ℝ) ^ 2 := by ring

/-- Lower application with the standard square-level remainder loss. -/
theorem lowerMain_sub_sq_le_siftedMass
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : Ω → ℕ → Prop) (A : List ℕ → Prop)
    (g : ℕ → ℝ) (X : ℝ) (R : List ℕ → ℝ)
    (P : List ℕ) (D : ℕ)
    (happrox : ∀ t ∈ P.sublists, intersectionMass S w bad t =
      X * chainWeight g t + R t)
    (hsort : P.Pairwise (· ≤ ·)) (hnodup : P.Nodup)
    (hprime : ∀ p ∈ P, p.Prime)
    (hsupport : ∀ t ∈ P.sublists, LowerAdmissible A t → t.prod ≤ D)
    (hrem : ∀ t ∈ P.sublists, LowerAdmissible A t →
      |R t| ≤ (t.prod : ℝ)) :
    X * lowerMainTerm A g P - (D : ℝ) ^ 2 ≤
      siftedMass S w bad P := by
  have hbase := lowerMain_sub_remainder_le_siftedMass
    S w hw bad A g X R P happrox
  have herr := admissibleRemainderAbs_le_sq P (LowerAdmissible A) R D
    hsort hnodup hprime hsupport hrem
  linarith

/-- Upper application with the standard square-level remainder loss. -/
theorem siftedMass_le_upperMain_add_sq
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : Ω → ℕ → Prop) (A : List ℕ → Prop)
    (g : ℕ → ℝ) (X : ℝ) (R : List ℕ → ℝ)
    (P : List ℕ) (D : ℕ)
    (happrox : ∀ t ∈ P.sublists, intersectionMass S w bad t =
      X * chainWeight g t + R t)
    (hsort : P.Pairwise (· ≤ ·)) (hnodup : P.Nodup)
    (hprime : ∀ p ∈ P, p.Prime)
    (hsupport : ∀ t ∈ P.sublists, UpperAdmissible A t → t.prod ≤ D)
    (hrem : ∀ t ∈ P.sublists, UpperAdmissible A t →
      |R t| ≤ (t.prod : ℝ)) :
    siftedMass S w bad P ≤
      X * upperMainTerm A g P + (D : ℝ) ^ 2 := by
  have hbase := siftedMass_le_upperMain_add_remainder
    S w hw bad A g X R P happrox
  have herr := admissibleRemainderAbs_le_sq P (UpperAdmissible A) R D
    hsort hnodup hprime hsupport hrem
  linarith

/-! ## Specialization to `BoundingSieve` -/

/-- A product of pairwise distinct primes divides `n` exactly when every
prime in the list divides `n`. -/
theorem prod_dvd_iff_forall_dvd {t : List ℕ} {n : ℕ}
    (hnodup : t.Nodup) (hprime : ∀ p ∈ t, p.Prime) :
    t.prod ∣ n ↔ ∀ p ∈ t, p ∣ n := by
  induction t with
  | nil => simp
  | cons p t ih =>
      rw [List.nodup_cons] at hnodup
      have hp := hprime p (by simp)
      have htprime : ∀ q ∈ t, q.Prime := by
        intro q hq
        exact hprime q (by simp [hq])
      have hcop : p.Coprime t.prod := by
        rw [Nat.coprime_list_prod_right_iff]
        intro q hq
        exact (Nat.coprime_primes hp (htprime q hq)).mpr fun hpq =>
          hnodup.1 (hpq ▸ hq)
      rw [List.prod_cons, List.forall_mem_cons, ← ih hnodup.2 htprime]
      constructor
      · intro h
        exact ⟨(dvd_mul_right p t.prod).trans h,
          (dvd_mul_left t.prod p).trans h⟩
      · rintro ⟨hpdiv, htdiv⟩
        have hlcm : Nat.lcm p t.prod ∣ n := Nat.lcm_dvd hpdiv htdiv
        rwa [hcop.lcm_eq_mul] at hlcm

private noncomputable def simultaneousBadWeight
    (bad : Ω → ι → Prop) (x : Ω) (t : List ι) : ℝ := by
  classical
  exact if ∀ p ∈ t, bad x p then 1 else 0

/-- The product of the fixed classical bad-event indicators is the indicator
of their simultaneous occurrence. -/
theorem chainWeight_badWeight (bad : Ω → ι → Prop) (x : Ω) (t : List ι) :
    chainWeight (badWeight bad x) t =
      simultaneousBadWeight bad x t := by
  classical
  induction t with
  | nil => simp [simultaneousBadWeight]
  | cons p t ih =>
      rw [chainWeight_cons, ih]
      by_cases hp : bad x p
      · by_cases ht : ∀ q ∈ t, bad x q <;>
          simp [badWeight, simultaneousBadWeight, hp, ht]
      · simp [badWeight, simultaneousBadWeight, hp]

theorem forall_not_dvd_iff_coprime_prod (P : List ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∀ p ∈ P, ¬p ∣ n) ↔ P.prod.Coprime n := by
  rw [Nat.coprime_list_prod_left_iff]
  constructor
  · intro h p hp
    exact (hprime p hp).coprime_iff_not_dvd.mpr (h p hp)
  · intro h p hp
    exact (hprime p hp).coprime_iff_not_dvd.mp (h p hp)

/-- Simultaneous divisibility mass is exactly `BoundingSieve.multSum` at the
product of the selected prime chain. -/
theorem intersectionMass_dvd_eq_multSum (s : BoundingSieve)
    (t : List ℕ) (hnodup : t.Nodup) (hprime : ∀ p ∈ t, p.Prime) :
    intersectionMass s.support s.weights (fun n p => p ∣ n) t =
      s.multSum t.prod := by
  classical
  unfold intersectionMass BoundingSieve.multSum
  apply Finset.sum_congr rfl
  intro n hn
  rw [chainWeight_badWeight]
  have hdvd := prod_dvd_iff_forall_dvd (n := n) hnodup hprime
  by_cases h : t.prod ∣ n
  · have hall := hdvd.mp h
    have hweight : simultaneousBadWeight (fun n p => p ∣ n) n t = 1 := by
      unfold simultaneousBadWeight
      rw [if_pos hall]
    rw [hweight, if_pos h]
    ring
  · have hnall : ¬∀ p ∈ t, p ∣ n := fun hall => h (hdvd.mpr hall)
    have hweight : simultaneousBadWeight (fun n p => p ∣ n) n t = 0 := by
      unfold simultaneousBadWeight
      rw [if_neg hnall]
    rw [hweight, if_neg h]
    ring

/-- The abstract sifted mass agrees with `BoundingSieve.siftedSum` when the
prime list has the sieve's prime product. -/
theorem siftedMass_dvd_eq_siftedSum (s : BoundingSieve) (P : List ℕ)
    (hprod : P.prod = s.prodPrimes) (hprime : ∀ p ∈ P, p.Prime) :
    siftedMass s.support s.weights (fun n p => p ∣ n) P = s.siftedSum := by
  classical
  unfold siftedMass BoundingSieve.siftedSum
  apply Finset.sum_congr rfl
  intro n hn
  have hiff := forall_not_dvd_iff_coprime_prod P hprime n
  rw [hprod] at hiff
  by_cases hcop : s.prodPrimes.Coprime n
  · have hall := hiff.mpr hcop
    rw [if_pos hall, if_pos hcop]
    ring
  · have hnall : ¬∀ p ∈ P, ¬p ∣ n := fun hall => hcop (hiff.mp hall)
    rw [if_neg hnall, if_neg hcop]
    ring

/-- Multiplicativity of `BoundingSieve.nu` along a list of distinct primes. -/
theorem nu_prod_eq_chainWeight (s : BoundingSieve) (t : List ℕ)
    (hnodup : t.Nodup) (hprime : ∀ p ∈ t, p.Prime) :
    s.nu t.prod = chainWeight (fun p => s.nu p) t := by
  classical
  have htprod : t.toFinset.prod id = t.prod := by
    simpa using List.prod_toFinset id hnodup
  calc
    s.nu t.prod = s.nu (t.toFinset.prod id) := congrArg s.nu htprod.symm
    _ = t.toFinset.prod (fun p => s.nu p) :=
      s.nu_mult.map_prod_of_prime t.toFinset
        (fun p hp => hprime p (List.mem_toFinset.mp hp))
    _ = chainWeight (fun p => s.nu p) t := by
      simpa [chainWeight] using
        List.prod_toFinset (fun p => s.nu p) hnodup

/-- Complete lower combinatorial-sieve application to a `BoundingSieve`.
Only the interval-specific remainder estimate and the stopped support bound
remain as hypotheses. -/
theorem boundingSieve_lowerMain_sub_sq_le_siftedSum
    (s : BoundingSieve) (P : List ℕ) (A : List ℕ → Prop) (D : ℕ)
    (hprod : P.prod = s.prodPrimes)
    (hsort : P.Pairwise (· ≤ ·)) (hnodup : P.Nodup)
    (hprime : ∀ p ∈ P, p.Prime)
    (hsupport : ∀ t ∈ P.sublists, LowerAdmissible A t → t.prod ≤ D)
    (hrem : ∀ d : ℕ, d ∣ s.prodPrimes → d ≤ D →
      |s.rem d| ≤ (d : ℝ)) :
    s.totalMass * lowerMainTerm A (fun p => s.nu p) P - (D : ℝ) ^ 2 ≤
      s.siftedSum := by
  have happrox : ∀ t ∈ P.sublists,
      intersectionMass s.support s.weights (fun n p => p ∣ n) t =
        s.totalMass * chainWeight (fun p => s.nu p) t + s.rem t.prod := by
    intro t ht
    have htsub := List.mem_sublists.mp ht
    have htnodup := hnodup.sublist htsub
    have htprime : ∀ p ∈ t, p.Prime := by
      intro p hp
      exact hprime p (htsub.subset hp)
    rw [intersectionMass_dvd_eq_multSum s t htnodup htprime,
      s.multSum_eq_main_err, nu_prod_eq_chainWeight s t htnodup htprime]
    ring
  have hlower := lowerMain_sub_sq_le_siftedMass s.support s.weights
    s.weights_nonneg (fun n p => p ∣ n) A (fun p => s.nu p) s.totalMass
    (fun t => s.rem t.prod) P D happrox hsort hnodup hprime hsupport
    (fun t ht hadm => hrem t.prod (by
      rw [← hprod]
      exact (List.mem_sublists.mp ht).prod_dvd_prod) (hsupport t ht hadm))
  rw [siftedMass_dvd_eq_siftedSum s P hprod hprime] at hlower
  exact hlower

/-- Complete upper combinatorial-sieve application to a `BoundingSieve`. -/
theorem boundingSieve_siftedSum_le_upperMain_add_sq
    (s : BoundingSieve) (P : List ℕ) (A : List ℕ → Prop) (D : ℕ)
    (hprod : P.prod = s.prodPrimes)
    (hsort : P.Pairwise (· ≤ ·)) (hnodup : P.Nodup)
    (hprime : ∀ p ∈ P, p.Prime)
    (hsupport : ∀ t ∈ P.sublists, UpperAdmissible A t → t.prod ≤ D)
    (hrem : ∀ d : ℕ, d ∣ s.prodPrimes → d ≤ D →
      |s.rem d| ≤ (d : ℝ)) :
    s.siftedSum ≤
      s.totalMass * upperMainTerm A (fun p => s.nu p) P + (D : ℝ) ^ 2 := by
  have happrox : ∀ t ∈ P.sublists,
      intersectionMass s.support s.weights (fun n p => p ∣ n) t =
        s.totalMass * chainWeight (fun p => s.nu p) t + s.rem t.prod := by
    intro t ht
    have htsub := List.mem_sublists.mp ht
    have htnodup := hnodup.sublist htsub
    have htprime : ∀ p ∈ t, p.Prime := by
      intro p hp
      exact hprime p (htsub.subset hp)
    rw [intersectionMass_dvd_eq_multSum s t htnodup htprime,
      s.multSum_eq_main_err, nu_prod_eq_chainWeight s t htnodup htprime]
    ring
  have hupper := siftedMass_le_upperMain_add_sq s.support s.weights
    s.weights_nonneg (fun n p => p ∣ n) A (fun p => s.nu p) s.totalMass
    (fun t => s.rem t.prod) P D happrox hsort hnodup hprime hsupport
    (fun t ht hadm => hrem t.prod (by
      rw [← hprod]
      exact (List.mem_sublists.mp ht).prod_dvd_prod) (hsupport t ht hadm))
  rw [siftedMass_dvd_eq_siftedSum s P hprod hprime] at hupper
  exact hupper

end FiniteSieveApplication

end

/-! ### Upstream module `ErdosProblems/Erdos387/BrunMainTerm.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` -/

/-! ### Upstream module `PrimeNumberTheoremAnd/Sobolev.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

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

/-! ### Upstream module `PrimeNumberTheoremAnd/Defs.lean` -/

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean` -/

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean` -/

/-! ### Upstream module `PrimeNumberTheoremAnd/SmoothExistence.lean` -/

/-! ### Upstream module `PrimeNumberTheoremAnd/Wiener.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

set_option lang.lemmaCmd true
set_option backward.isDefEq.respectTransparency false

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open _root_.Real BigOperators _root_.ArithmeticFunction _root_.MeasureTheory _root_.Filter _root_.Set FourierTransform LSeries
  Asymptotics SchwartzMap
attribute [fun_prop] Real.continuous_fourierChar

@[continuity]
lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩

set_option backward.isDefEq.respectTransparency false in
@[continuity, fun_prop] lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Consequences.lean` -/

/-! ### Upstream module `ErdosProblems/Erdos387/AnalyticInputs.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Local sieve density for binomial coefficients

For a prime `p > k`, the denominator `k!` is invertible modulo `p`.
Consequently `p ∣ n.choose k` exactly when `n` lies in one of the `k`
classes `0, ..., k - 1` modulo `p`.  This is the exact local-density input in
BNPZ Proposition 6.1.
-/

namespace Erdos387

/-- A prime divides a finite product exactly when it divides one factor. -/
theorem prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime)
    {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul, ih]
      simp

/-- Distinct members of `g.primeFactors` are coprime. -/
theorem primeFactors_pairwise_coprime (g : ℕ) :
    Set.Pairwise (↑g.primeFactors : Set ℕ) Nat.Coprime := by
  intro p hp q hq hpq
  have pp := (Nat.mem_primeFactors.mp hp).1
  have pq := (Nat.mem_primeFactors.mp hq).1
  rw [pp.coprime_iff_not_dvd]
  intro hpd
  exact hpq ((pq.dvd_iff_eq pp.ne_one).mp hpd).symm

/-- Congruence modulo the radical of `g` is equivalent to congruence modulo
every prime factor of `g`.  This is the finite CRT uniqueness statement used
to identify the residue classes counted by the sieve. -/
theorem modEq_prod_primeFactors_iff (g a b : ℕ) :
    a ≡ b [MOD ∏ p ∈ g.primeFactors, p] ↔
      ∀ p ∈ g.primeFactors, a ≡ b [MOD p] := by
  let l := g.primeFactors.toList
  have hl : l.Pairwise Nat.Coprime := by
    have hlnodup : l.Nodup := Finset.nodup_toList g.primeFactors
    apply hlnodup.pairwise_of_forall_ne
    intro p hp q hq hpq
    apply primeFactors_pairwise_coprime g
    · simpa [l] using hp
    · simpa [l] using hq
    · exact hpq
  simpa [l] using (Nat.modEq_list_map_prod_iff
    (s := fun p : ℕ => p) (l := l) hl)

/-- A squarefree natural divides `m` exactly when each of its prime factors
does. -/
theorem squarefree_dvd_iff_primeFactors_dvd {g m : ℕ} (hg : Squarefree g) :
    g ∣ m ↔ ∀ p ∈ g.primeFactors, p ∣ m := by
  constructor
  · intro h p hp
    exact (Nat.dvd_of_mem_primeFactors hp).trans h
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hg]
    by_cases hm : m = 0
    · simp [hm]
    rw [Nat.prod_primeFactors_dvd_iff hm]
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp hp).1, h p hp, hm⟩

/-- The integers below `X` whose residues modulo `g` lie in `A`. -/
def modularPreimage (X g : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.range X).filter fun n => n % g ∈ A

/-- Exact count of a union of distinct residue classes in an initial
interval.  The second term is the incomplete final block, so this also gives
an error at most `A.card` without any analytic input. -/
theorem card_modularPreimage {X g : ℕ} (hg : 0 < g) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < g) :
    (modularPreimage X g A).card =
      A.card * (X / g) + (A.filter fun a => a < X % g).card := by
  classical
  unfold modularPreimage
  rw [← Finset.sum_card_fiberwise_eq_card_filter
    (Finset.range X) A (fun n => n % g)]
  calc
    ∑ a ∈ A, ((Finset.range X).filter fun n => n % g = a).card =
        ∑ a ∈ A, X.count (fun n => n ≡ a [MOD g]) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Nat.count_eq_card_filter_range]
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _
      simp [Nat.ModEq, Nat.mod_eq_of_lt (hA a ha)]
    _ = ∑ a ∈ A, (X / g + if a < X % g then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Nat.count_modEq_card X hg a, Nat.mod_eq_of_lt (hA a ha)]
    _ = A.card * (X / g) + (A.filter fun a => a < X % g).card := by
      rw [Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_const_nat (fun _ _ => rfl)
      · rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The count in an initial interval differs from its density main term by
at most the number of selected residue classes. -/
theorem abs_card_modularPreimage_sub_density {X g : ℕ} (hg : 0 < g)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a < g) :
    |((modularPreimage X g A).card : ℝ) -
        (A.card : ℝ) * (X : ℝ) / g| ≤ A.card := by
  let r := (A.filter fun a => a < X % g).card
  have hrle : r ≤ A.card := Finset.card_filter_le _ _
  have hslt : X % g < g := Nat.mod_lt X hg
  have hgReal : (0 : ℝ) < g := by exact_mod_cast hg
  have hsNonneg : (0 : ℝ) ≤ (X % g : ℕ) := by positivity
  have hfracNonneg :
      (0 : ℝ) ≤ (A.card : ℝ) * (X % g : ℕ) / g := by positivity
  have hfracLe :
      (A.card : ℝ) * (X % g : ℕ) / g ≤ A.card := by
    have hsle : ((X % g : ℕ) : ℝ) / g ≤ 1 :=
      (div_le_one hgReal).mpr (by exact_mod_cast hslt.le)
    calc
      (A.card : ℝ) * (X % g : ℕ) / g =
          (A.card : ℝ) * (((X % g : ℕ) : ℝ) / g) := by ring
      _ ≤ (A.card : ℝ) * 1 := by gcongr
      _ = A.card := by ring
  have hxNat : g * (X / g) + X % g = X := by
    simpa [add_comm, mul_comm] using Nat.mod_add_div X g
  have hxReal : (X : ℝ) =
      (g : ℝ) * (X / g : ℕ) + (X % g : ℕ) := by
    exact_mod_cast hxNat.symm
  have hrewrite :
      ((modularPreimage X g A).card : ℝ) -
          (A.card : ℝ) * (X : ℝ) / g =
        (r : ℝ) - (A.card : ℝ) * (X % g : ℕ) / g := by
    rw [card_modularPreimage hg A hA]
    push_cast
    rw [hxReal]
    field_simp
    ring
  have hrleReal : (r : ℝ) ≤ A.card := by
    exact_mod_cast hrle
  have hrNonneg : (0 : ℝ) ≤ r := by positivity
  rw [hrewrite, abs_le]
  constructor <;> linarith

/-- The integers in `(L,U]` whose residues modulo `g` lie in `A`. -/
def modularPreimageIoc (L U g : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Ioc L U).filter fun n => n % g ∈ A

end Erdos387

end

/-! ### Upstream module `ErdosProblems/Erdos387/CoverBPZConditional.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Instantiating the lower sieve on the covered binomial progression

This file constructs the literal `BoundingSieve` whose support consists of
the binomial coefficients attached to the unsifted progression candidates.
Its local density at a sieving prime is `k / p`.
-/

namespace Erdos387

open _root_.Finset _root_.Nat _root_.ArithmeticFunction

/-- The primes strictly between `k` and the roughness threshold `z`. -/
def sievePrimes (k z : ℕ) : Finset ℕ :=
  (Finset.range z).filter fun p => p.Prime ∧ k < p

theorem mem_sievePrimes {k z p : ℕ} :
    p ∈ sievePrimes k z ↔ p.Prime ∧ k < p ∧ p < z := by
  simp only [sievePrimes, Finset.mem_filter, Finset.mem_range]
  aesop

/-- Squarefree product of the sieving primes. -/
def sievePrimeProduct (k z : ℕ) : ℕ :=
  ∏ p ∈ sievePrimes k z, p

theorem sievePrimeProduct_squarefree (k z : ℕ) :
    Squarefree (sievePrimeProduct k z) := by
  unfold sievePrimeProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (coprime_primes (mem_sievePrimes.mp hp).1
      (mem_sievePrimes.mp hq).1).mpr hpq
  · intro p hp
    exact (mem_sievePrimes.mp hp).1.squarefree

theorem prime_mem_sievePrimes_of_dvd_product {k z p : ℕ}
    (hp : p.Prime) (hdiv : p ∣ sievePrimeProduct k z) :
    p ∈ sievePrimes k z := by
  unfold sievePrimeProduct at hdiv
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdiv
  have hqPrime := (mem_sievePrimes.mp hq).1
  have hpEq : p = q := ((hqPrime.dvd_iff_eq hp.ne_one).mp hpq).symm
  simpa [hpEq] using hq

theorem sievePrimeProduct_pos (k z : ℕ) :
    0 < sievePrimeProduct k z := by
  unfold sievePrimeProduct
  exact Finset.prod_pos fun p hp => (mem_sievePrimes.mp hp).1.pos

theorem pos_of_dvd_sievePrimeProduct {k z d : ℕ}
    (hd : d ∣ sievePrimeProduct k z) : 0 < d :=
  Nat.pos_of_dvd_of_pos hd (sievePrimeProduct_pos k z)

end Erdos387

end

/-! ### Upstream module `ErdosProblems/Erdos387/QualitativeSieve.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The fixed-parameter sieve on an unconditional absorber progression

The quantitative BNPZ argument needs estimates uniform while `k` grows.  For
Erdős Problem 387 we may instead freeze one unconditional absorber cover and
let only its progression parameter grow.  This file records the exact local
density and endpoint-error interface for that qualitative sieve.
-/

end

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
theorem _root_.Set.partialDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : S.partialDensity A b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact mod_cast Set.ncard_le_ncard <| Set.inter_subset_inter_left _ inter_subset_right

open _root_.Set in
/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def _root_.Set.lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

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

/-- Integers representable as a power of two plus a natural number having at
most `r` distinct prime divisors. -/
def TwoPowAddSet (r : ℕ) : Set ℕ :=
  {(2 ^ k + n) | (k : ℕ) (n : ℕ) (_ : n.primeFactors.card ≤ r)}

@[simp]
theorem mem_twoPowAddSet {r m : ℕ} :
    m ∈ TwoPowAddSet r ↔
      ∃ k n : ℕ, n.primeFactors.card ≤ r ∧ 2 ^ k + n = m := by
  simp only [TwoPowAddSet]
  constructor
  · rintro ⟨k, n, hn, rfl⟩
    exact ⟨k, n, hn, rfl⟩
  · rintro ⟨k, n, hn, rfl⟩
    exact ⟨k, n, hn, rfl⟩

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

/-- The integer points in the dyadic shell `(X, 2 * X]`. -/
def dyadicInterval (X : ℕ) : Finset ℕ := Finset.Ioc X (2 * X)

/-- The primes strictly between two cutoffs. -/
def mediumPrimes (z Y : ℕ) : Finset ℕ :=
  (Finset.Ioo z Y).filter Nat.Prime

/-- Product of the primes strictly between two cutoffs. -/
def mediumPrimeProduct (z Y : ℕ) : ℕ :=
  (mediumPrimes z Y).prod id

/-- The primes at most `z`. -/
def primesUpTo (z : ℕ) : Finset ℕ :=
  (Finset.range (z + 1)).filter Nat.Prime

/-- Prime factors of `n` which are at least `Y`. -/
def largePrimeFactors (Y n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => Y ≤ p

/-- The product of the large distinct prime factors bounds a power of their
cutoff. -/
theorem pow_card_largePrimeFactors_le {Y n : ℕ} (hn : n ≠ 0) :
    Y ^ (largePrimeFactors Y n).card ≤ n := by
  let s := largePrimeFactors Y n
  have hs : s ⊆ n.primeFactors := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hpow : Y ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id Y (by
      intro p hp
      exact (Finset.mem_filter.mp hp).2)
  have hprodDvd : (∏ p ∈ s, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset s n.primeFactors id hs).trans
      (Nat.prod_primeFactors_dvd n)
  exact hpow.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hprodDvd)

/-- A size bound controls the number of prime factors above a cutoff. -/
theorem card_largePrimeFactors_le {Y n L : ℕ}
    (hY : 1 < Y) (hn : n ≠ 0) (hnPow : n < Y ^ (L + 1)) :
    (largePrimeFactors Y n).card ≤ L := by
  by_contra h
  have hcard : L + 1 ≤ (largePrimeFactors Y n).card := by omega
  have hpow : Y ^ (L + 1) ≤ Y ^ (largePrimeFactors Y n).card :=
    Nat.pow_le_pow_right hY.le hcard
  exact (not_lt_of_ge (hpow.trans (pow_card_largePrimeFactors_le hn))) hnPow

/-- Coprimality to the medium-prime product says that each prime factor lies
on one side of the excluded interval. -/
theorem primeFactor_le_or_ge_of_coprime_medium
    {m z Y p : ℕ} (hcop : Nat.Coprime m (mediumPrimeProduct z Y))
    (hp : p ∈ m.primeFactors) : p ≤ z ∨ Y ≤ p := by
  by_contra h
  push Not at h
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpMedium : p ∈ mediumPrimes z Y := by
    simp [mediumPrimes, h.1, h.2, hpPrime]
  have hpProd : p ∣ mediumPrimeProduct z Y := by
    exact Finset.dvd_prod_of_mem id hpMedium
  have hpM : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hpGcd : p ∣ Nat.gcd m (mediumPrimeProduct z Y) :=
    Nat.dvd_gcd hpM hpProd
  rw [hcop] at hpGcd
  exact hpPrime.not_dvd_one hpGcd

/-- A positive integer avoiding all medium primes has only boundedly many
distinct prime factors once the large factors are bounded by size. -/
theorem primeFactors_card_le_of_coprime_medium
    {m z Y L : ℕ} (hY : 1 < Y) (hm : m ≠ 0)
    (hmPow : m < Y ^ (L + 1))
    (hcop : Nat.Coprime m (mediumPrimeProduct z Y)) :
    m.primeFactors.card ≤ (primesUpTo z).card + L := by
  let small := m.primeFactors.filter fun p => p ≤ z
  let large := largePrimeFactors Y m
  have hcover : m.primeFactors ⊆ small ∪ large := by
    intro p hp
    rcases primeFactor_le_or_ge_of_coprime_medium hcop hp with hpz | hYp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpz⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hYp⟩)
  have hsmall : small ⊆ primesUpTo z := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.prime_of_mem_primeFactors hp'.1⟩
  calc
    m.primeFactors.card ≤ (small ∪ large).card := Finset.card_le_card hcover
    _ ≤ small.card + large.card := Finset.card_union_le _ _
    _ ≤ (primesUpTo z).card + L := Nat.add_le_add
      (Finset.card_le_card hsmall)
      (card_largePrimeFactors_le hY hm hmPow)

/-- The rough-residual certificate in the form used on a dyadic interval. -/
theorem rough_residual_primeFactors_card_le
    {a h z Y L : ℕ} (hha : h < a) (hY : 1 < Y)
    (hsize : a - h < Y ^ (L + 1))
    (hcop : Nat.Coprime (a - h) (mediumPrimeProduct z Y)) :
    (a - h).primeFactors.card ≤ (primesUpTo z).card + L := by
  exact primeFactors_card_le_of_coprime_medium hY
    (Nat.ne_of_gt (Nat.sub_pos_iff_lt.mpr hha))
    hsize hcop

end

/-! ### Upstream module `ErdosProblems/Erdos851/ShiftCandidates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-! Basic shifted products and sifted candidate sets used by both moments and sieves. -/

namespace ShiftSieve

/-- The product whose prime divisors encode the forbidden shifted classes. -/
def shiftedProduct (shifts : Finset ℕ) (a : ℕ) : ℕ :=
  ∏ s ∈ shifts, (a - s)

/-- Points in `(X,2X]` for which every shifted residual avoids all primes in `(z,Y)`. -/
def siftedShiftCandidates (shifts : Finset ℕ) (X z Y : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun a ↦
    Nat.Coprime (Erdos387.sievePrimeProduct z Y) (shiftedProduct shifts a)

end ShiftSieve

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

section

open _root_.Finset _root_.Nat _root_.ArithmeticFunction

namespace ShiftSieve

/-- The distinct residues modulo `p` represented by a finite shift set. -/
def shiftResidues (shifts : Finset ℕ) (p : ℕ) : Finset ℕ :=
  shifts.image fun s ↦ s % p

/-- Number of distinct local bad classes at a modulus. -/
def localNu (shifts : Finset ℕ) (p : ℕ) : ℕ :=
  (shiftResidues shifts p).card

theorem localNu_pos {shifts : Finset ℕ} (hshifts : shifts.Nonempty)
    (p : ℕ) : 0 < localNu shifts p := by
  obtain ⟨s, hs⟩ := hshifts
  exact Finset.card_pos.mpr ⟨s % p, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩

theorem localNu_le_card (shifts : Finset ℕ) (p : ℕ) :
    localNu shifts p ≤ shifts.card := by
  exact Finset.card_image_le

theorem localNu_singleton (s p : ℕ) : localNu {s} p = 1 := by
  simp [localNu, shiftResidues]

theorem localNu_pair_eq_one_iff {s t p : ℕ} :
    localNu {s, t} p = 1 ↔ s % p = t % p := by
  classical
  simp only [localNu, shiftResidues, Finset.image_insert,
    Finset.image_singleton]
  by_cases h : s % p = t % p
  · simp [h]
  · simp [h]

theorem localNu_pair_eq_two_iff {s t p : ℕ} :
    localNu {s, t} p = 2 ↔ s % p ≠ t % p := by
  classical
  simp only [localNu, shiftResidues, Finset.image_insert,
    Finset.image_singleton]
  by_cases h : s % p = t % p
  · simp [h]
  · simp [h]

/-- The number of simultaneous CRT classes for a squarefree modulus. -/
def nuClasses (shifts : Finset ℕ) (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, localNu shifts p

/-- Multiplicative real local density. -/
noncomputable def shiftNu (shifts : Finset ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p ↦ (localNu shifts p : ℝ) / p

theorem shiftNu_mult (shifts : Finset ℕ) :
    (shiftNu shifts).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem shiftNu_prime {shifts : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    shiftNu shifts p = (localNu shifts p : ℝ) / p := by
  rw [shiftNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero]
  simp [hp]

theorem shiftNu_squarefree {shifts : Finset ℕ} {d : ℕ}
    (hd : Squarefree d) :
    shiftNu shifts d = (nuClasses shifts d : ℝ) / d := by
  rw [shiftNu, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,
    Finset.prod_div_distrib]
  unfold nuClasses
  rw [← Nat.cast_prod]
  congr 1
  rw [← Nat.cast_prod]
  norm_cast
  exact Nat.prod_primeFactors_of_squarefree hd

/-- A local choice is one of the distinct shift residues modulo `p`. -/
abbrev LocalChoice (shifts : Finset ℕ) (p : ℕ) :=
  {r : ℕ // r ∈ shiftResidues shifts p}

theorem localChoice_lt {shifts : Finset ℕ} {p : ℕ}
    (hp : 0 < p) (r : LocalChoice shifts p) : (r : ℕ) < p := by
  have hr := r.property
  change (r : ℕ) ∈ shifts.image (fun s ↦ s % p) at hr
  rw [Finset.mem_image] at hr
  obtain ⟨s, _hs, hrs⟩ := hr
  rw [← hrs]
  exact Nat.mod_lt _ hp

/-- CRT representative attached to one allowed local residue at every prime
factor of `d`. -/
noncomputable def assignmentResidue (shifts : Finset ℕ) (d : ℕ)
    (A : (p : ↑d.primeFactors) → LocalChoice shifts p) : ℕ :=
  Nat.chineseRemainderOfFinset
    (fun p : ↑d.primeFactors ↦ (A p : ℕ))
    (fun p : ↑d.primeFactors ↦ (p : ℕ)) Finset.univ
    (by intro p _; exact (Nat.mem_primeFactors.mp p.property).1.ne_zero)
    (by
      intro p _ q _ hpq
      exact Erdos387.primeFactors_pairwise_coprime d p.property q.property
        (fun h ↦ hpq (Subtype.ext h)))

theorem assignmentResidue_mod (shifts : Finset ℕ) (d : ℕ)
    (A : (p : ↑d.primeFactors) → LocalChoice shifts p)
    (p : ↑d.primeFactors) :
    assignmentResidue shifts d A ≡ (A p : ℕ) [MOD (p : ℕ)] := by
  exact (Nat.chineseRemainderOfFinset
    (fun p : ↑d.primeFactors ↦ (A p : ℕ))
    (fun p : ↑d.primeFactors ↦ (p : ℕ)) Finset.univ
    (by intro p _; exact (Nat.mem_primeFactors.mp p.property).1.ne_zero)
    (by
      intro p _ q _ hpq
      exact Erdos387.primeFactors_pairwise_coprime d p.property q.property
        (fun h ↦ hpq (Subtype.ext h)))).prop p (Finset.mem_univ p)

theorem assignmentResidue_injective (shifts : Finset ℕ) (d : ℕ) :
    Function.Injective (assignmentResidue shifts d) := by
  intro A B hAB
  funext p
  apply Subtype.ext
  have hA := assignmentResidue_mod shifts d A p
  have hB := assignmentResidue_mod shifts d B p
  have hp : 0 < (p : ℕ) := (Nat.mem_primeFactors.mp p.property).1.pos
  have hAlt := Nat.mod_eq_of_modEq hA (localChoice_lt hp (A p))
  have hBlt := Nat.mod_eq_of_modEq hB (localChoice_lt hp (B p))
  rw [hAB] at hAlt
  omega

/-- The finite set of simultaneous shifted residue classes modulo `d`. -/
noncomputable def assignmentResidues (shifts : Finset ℕ) (d : ℕ) :
    Finset ℕ := by
  classical
  exact Finset.univ.image (assignmentResidue shifts d)

theorem card_assignmentResidues (shifts : Finset ℕ) (d : ℕ) :
    (assignmentResidues shifts d).card = nuClasses shifts d := by
  classical
  rw [assignmentResidues, Finset.card_image_of_injective _
    (assignmentResidue_injective shifts d), Finset.card_univ,
    Fintype.card_pi]
  unfold nuClasses localNu
  rw [Finset.univ_eq_attach]
  simp only [Fintype.card_coe]
  exact Finset.prod_attach d.primeFactors
    (fun p ↦ (shiftResidues shifts p).card)

theorem assignmentResidue_lt {shifts : Finset ℕ} {d : ℕ}
    (hd : Squarefree d)
    (A : (p : ↑d.primeFactors) → LocalChoice shifts p) :
    assignmentResidue shifts d A < d := by
  have hlt :=
    Nat.chineseRemainderOfFinset_lt_prod
      (fun p : ↑d.primeFactors ↦ (A p : ℕ))
      (fun p : ↑d.primeFactors ↦ (p : ℕ)) (t := Finset.univ)
      (by intro p _; exact (Nat.mem_primeFactors.mp p.property).1.ne_zero)
      (by
        intro p _ q _ hpq
        exact Erdos387.primeFactors_pairwise_coprime d p.property q.property
          (fun h ↦ hpq (Subtype.ext h)))
  calc
    assignmentResidue shifts d A < ∏ p : ↑d.primeFactors, (p : ℕ) := by
      simpa [assignmentResidue] using hlt
    _ = ∏ p ∈ d.primeFactors, p := by
      simpa using Finset.prod_attach d.primeFactors (fun p : ℕ ↦ p)
    _ = d := Nat.prod_primeFactors_of_squarefree hd

theorem assignmentResidues_lt {shifts : Finset ℕ} {d : ℕ}
    (hd : Squarefree d) {r : ℕ} (hr : r ∈ assignmentResidues shifts d) :
    r < d := by
  classical
  rw [assignmentResidues, Finset.mem_image] at hr
  obtain ⟨A, _hA, rfl⟩ := hr
  exact assignmentResidue_lt hd A

/-- For a squarefree modulus, the number of simultaneous bad residue
classes is at most the modulus itself. -/
theorem nuClasses_le {shifts : Finset ℕ} {d : ℕ}
    (hd : Squarefree d) : nuClasses shifts d ≤ d := by
  rw [← card_assignmentResidues]
  simpa only [Finset.card_range] using
    Finset.card_le_card (show assignmentResidues shifts d ⊆ Finset.range d by
      intro r hr
      exact Finset.mem_range.mpr (assignmentResidues_lt hd hr))

/-- A prime divides the product of shifted residuals exactly when the point
lies in one of the corresponding residue classes. -/
theorem prime_dvd_shiftedProduct_iff {shifts : Finset ℕ} {a p : ℕ}
    (hp : p.Prime) (hsa : ∀ s ∈ shifts, s ≤ a) :
    p ∣ shiftedProduct shifts a ↔ ∃ s ∈ shifts, a % p = s % p := by
  rw [shiftedProduct, Erdos387.prime_dvd_finset_prod_iff hp]
  constructor
  · rintro ⟨s, hs, hdiv⟩
    have hmod : s ≡ a [MOD p] :=
      (Nat.modEq_iff_dvd' (hsa s hs)).mpr hdiv
    exact ⟨s, hs, hmod.symm⟩
  · rintro ⟨s, hs, hmod⟩
    refine ⟨s, hs, ?_⟩
    exact (Nat.modEq_iff_dvd' (hsa s hs)).mp hmod.symm

/-- Squarefree divisibility by the shifted product is membership in the
explicit set of simultaneous CRT classes. -/
theorem squarefree_dvd_shiftedProduct_iff_mod_mem
    {shifts : Finset ℕ} {a d : ℕ} (hd : Squarefree d)
    (hsa : ∀ s ∈ shifts, s ≤ a) :
    d ∣ shiftedProduct shifts a ↔
      a % d ∈ assignmentResidues shifts d := by
  classical
  constructor
  · intro hdiv
    have hlocal : ∀ p : ↑d.primeFactors,
        a % (p : ℕ) ∈ shiftResidues shifts p := by
      intro p
      have hpPrime := (Nat.mem_primeFactors.mp p.property).1
      have hpDiv : (p : ℕ) ∣ shiftedProduct shifts a :=
        (Nat.dvd_of_mem_primeFactors p.property).trans hdiv
      obtain ⟨s, hs, has⟩ :=
        (prime_dvd_shiftedProduct_iff hpPrime hsa).mp hpDiv
      exact Finset.mem_image.mpr ⟨s, hs, has.symm⟩
    let A : (p : ↑d.primeFactors) → LocalChoice shifts p :=
      fun p ↦ ⟨a % (p : ℕ), hlocal p⟩
    have hmod : a ≡ assignmentResidue shifts d A [MOD d] := by
      have hmod' :
          a ≡ assignmentResidue shifts d A
            [MOD ∏ p ∈ d.primeFactors, p] := by
        rw [Erdos387.modEq_prod_primeFactors_iff]
        intro p hp
        let p' : ↑d.primeFactors := ⟨p, hp⟩
        exact (Nat.mod_modEq a p).symm.trans
          (assignmentResidue_mod shifts d A p').symm
      simpa only [Nat.prod_primeFactors_of_squarefree hd] using hmod'
    have heq : a % d = assignmentResidue shifts d A :=
      Nat.mod_eq_of_modEq hmod (assignmentResidue_lt hd A)
    rw [assignmentResidues, Finset.mem_image]
    exact ⟨A, Finset.mem_univ A, heq.symm⟩
  · intro hmem
    rw [assignmentResidues, Finset.mem_image] at hmem
    obtain ⟨A, _hA, hAeq⟩ := hmem
    apply (Erdos387.squarefree_dvd_iff_primeFactors_dvd hd).mpr
    intro p hp
    have hpPrime := (Nat.mem_primeFactors.mp hp).1
    let p' : ↑d.primeFactors := ⟨p, hp⟩
    have hmodD : a ≡ assignmentResidue shifts d A [MOD d] := by
      change a % d = assignmentResidue shifts d A % d
      rw [Nat.mod_eq_of_lt (assignmentResidue_lt hd A)]
      exact hAeq.symm
    have hmodP : a ≡ (A p' : ℕ) [MOD p] :=
      (hmodD.of_dvd (Nat.dvd_of_mem_primeFactors hp)).trans
        (assignmentResidue_mod shifts d A p')
    have hp' := (A p').property
    change (A p' : ℕ) ∈ shifts.image (fun s ↦ s % p) at hp'
    rw [Finset.mem_image] at hp'
    obtain ⟨s, hs, hsA⟩ := hp'
    apply (prime_dvd_shiftedProduct_iff hpPrime hsa).mpr
    refine ⟨s, hs, ?_⟩
    have hAltp : (A p' : ℕ) < p :=
      localChoice_lt hpPrime.pos (A p')
    have hsmod : s % p = (A p' : ℕ) := by
      exact hsA
    exact (Nat.mod_eq_of_modEq hmodP hAltp).trans hsmod.symm

/-! ### A sharp interval-counting lemma -/

/-- Translate canonical residues by `-c` in `ZMod d`, returning their
canonical natural representatives. -/
noncomputable def translatedResidues (c d : ℕ) (A : Finset ℕ) :
    Finset ℕ := by
  classical
  exact (A.image fun r : ℕ ↦ (r : ZMod d) - (c : ZMod d)).image ZMod.val

theorem card_translatedResidues {c d : ℕ} {A : Finset ℕ}
    (hA : ∀ r ∈ A, r < d) :
    (translatedResidues c d A).card = A.card := by
  classical
  by_cases hd : d = 0
  · subst d
    have hAempty : A = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨r, hr⟩
      exact (Nat.not_lt_zero r) (hA r hr)
    simp [hAempty, translatedResidues]
  · let : NeZero d := ⟨hd⟩
    rw [translatedResidues]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_image_of_injOn]
      intro r hr s hs hrs
      have hrs' : (r : ZMod d) = (s : ZMod d) := sub_left_inj.mp hrs
      have hv := congrArg ZMod.val hrs'
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hA r hr),
        Nat.mod_eq_of_lt (hA s hs)] using hv
    · intro r hr s hs hrs
      apply ZMod.val_injective
      exact hrs

theorem translatedResidues_lt {c d : ℕ} (hd : 0 < d)
    {A : Finset ℕ} {r : ℕ} (hr : r ∈ translatedResidues c d A) :
    r < d := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  rw [translatedResidues, Finset.mem_image] at hr
  obtain ⟨x, _hx, rfl⟩ := hr
  exact ZMod.val_lt x

theorem mod_mem_translatedResidues_iff {c d t : ℕ} (hd : 0 < d)
    {A : Finset ℕ} (hA : ∀ r ∈ A, r < d) :
    t % d ∈ translatedResidues c d A ↔ (c + t) % d ∈ A := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  constructor
  · intro ht
    rw [translatedResidues, Finset.mem_image] at ht
    obtain ⟨x, hx, hxt⟩ := ht
    rw [Finset.mem_image] at hx
    obtain ⟨r, hr, hrx⟩ := hx
    subst x
    have hcast : (t : ZMod d) = (r : ZMod d) - (c : ZMod d) := by
      rw [← ZMod.natCast_zmod_val
        ((r : ZMod d) - (c : ZMod d)), hxt]
      simp
    have hsum : ((c + t : ℕ) : ZMod d) = (r : ZMod d) := by
      push_cast
      rw [hcast]
      ring
    have hmod := (ZMod.natCast_eq_natCast_iff (c + t) r d).mp hsum
    have hreduced : (c + t) % d = r := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (hA r hr)] using hmod
    simpa [hreduced] using hr
  · intro hct
    let r := (c + t) % d
    have hr : r ∈ A := hct
    have hrlt : r < d := Nat.mod_lt _ hd
    rw [translatedResidues, Finset.mem_image]
    refine ⟨(r : ZMod d) - (c : ZMod d), ?_, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨r, hr, rfl⟩
    · have hcastR : (r : ZMod d) = c + t := by
        dsimp [r]
        simp
      have hz : ((r : ZMod d) - (c : ZMod d)) = (t : ZMod d) := by
        rw [hcastR]
        ring
      simp only [hz, ZMod.val_natCast]

/-- Translation by `X+1` identifies `(X,2X]` with an initial interval of
length `X`, while rotating the selected residue classes. -/
theorem card_modularPreimageIoc_dyadic_eq
    {X d : ℕ} (hd : 0 < d) (A : Finset ℕ)
    (hA : ∀ r ∈ A, r < d) :
    (Erdos387.modularPreimageIoc X (2 * X) d A).card =
      (Erdos387.modularPreimage X d
        (translatedResidues (X + 1) d A)).card := by
  classical
  apply Finset.card_bij (fun a _ ↦ a - (X + 1))
  · intro a ha
    rw [Erdos387.modularPreimageIoc, Finset.mem_filter,
      Finset.mem_Ioc] at ha
    rw [Erdos387.modularPreimage, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · rw [mod_mem_translatedResidues_iff hd hA]
      have haLower : X + 1 ≤ a := by omega
      rw [Nat.add_sub_of_le haLower]
      exact ha.2
  · intro a ha b hb hab
    rw [Erdos387.modularPreimageIoc, Finset.mem_filter,
      Finset.mem_Ioc] at ha hb
    omega
  · intro t ht
    rw [Erdos387.modularPreimage, Finset.mem_filter] at ht
    refine ⟨X + 1 + t, ?_, ?_⟩
    · rw [Erdos387.modularPreimageIoc, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_Ioc]
        rw [Finset.mem_range] at ht
        omega
      · exact (mod_mem_translatedResidues_iff hd hA).mp ht.2
    · omega

/-- A union of canonical residue classes in `(X,2X]` differs from its exact
density main term by at most one point per class. -/
theorem abs_card_modularPreimageIoc_dyadic_sub_density
    {X d : ℕ} (hd : 0 < d) (A : Finset ℕ)
    (hA : ∀ r ∈ A, r < d) :
    |↑(Erdos387.modularPreimageIoc X (2 * X) d A).card -
        (A.card : ℝ) * X / d| ≤ A.card := by
  rw [card_modularPreimageIoc_dyadic_eq hd A hA,
    ← card_translatedResidues hA]
  exact Erdos387.abs_card_modularPreimage_sub_density hd _
    (fun r hr ↦ translatedResidues_lt hd hr)

/-! ### `BoundingSieve` specialization -/

/-- Points in the dyadic interval for which a sieve divisor divides the
product of shifted residuals. -/
def divisibleShiftCandidates (shifts : Finset ℕ) (X d : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun a ↦ d ∣ shiftedProduct shifts a

/-- The interval sieve attached to at most two shifted residuals.  Fiber
weights avoid any injectivity requirement for the product map. -/
noncomputable def boundingSieve (shifts : Finset ℕ)
    (hshifts : shifts.Nonempty) (hcard : shifts.card ≤ 2)
    (X z Y : ℕ) (hz : 2 ≤ z) : BoundingSieve := by
  classical
  let I := Finset.Ioc X (2 * X)
  exact
    { support := I.image (shiftedProduct shifts)
      prodPrimes := Erdos387.sievePrimeProduct z Y
      prodPrimes_squarefree := Erdos387.sievePrimeProduct_squarefree z Y
      weights := fun q ↦
        ((I.filter fun a ↦ shiftedProduct shifts a = q).card : ℝ)
      weights_nonneg := fun _ ↦ by positivity
      totalMass := X
      nu := shiftNu shifts
      nu_mult := shiftNu_mult shifts
      nu_pos_of_prime := by
        intro p hp _hpDiv
        rw [shiftNu_prime hp]
        exact div_pos (by exact_mod_cast localNu_pos hshifts p)
          (by exact_mod_cast hp.pos)
      nu_lt_one_of_prime := by
        intro p hp hpDiv
        rw [shiftNu_prime hp]
        have hpMem := Erdos387.prime_mem_sievePrimes_of_dvd_product hp hpDiv
        have hzp : z < p := (Erdos387.mem_sievePrimes.mp hpMem).2.1
        have hlocal : localNu shifts p < p :=
          (localNu_le_card shifts p).trans_lt
            (hcard.trans_lt (hz.trans_lt hzp))
        exact (div_lt_one (by exact_mod_cast hp.pos)).mpr
          (by exact_mod_cast hlocal) }

theorem boundingSieve_totalMass {shifts : Finset ℕ}
    {hshifts : shifts.Nonempty} {hcard : shifts.card ≤ 2}
    {X z Y : ℕ} {hz : 2 ≤ z} :
    (boundingSieve shifts hshifts hcard X z Y hz).totalMass = X := rfl

/-- The abstract multiple sum is exactly the cardinality of the corresponding
divisibility subset of `(X,2X]`. -/
theorem boundingSieve_multSum {shifts : Finset ℕ}
    {hshifts : shifts.Nonempty} {hcard : shifts.card ≤ 2}
    {X z Y d : ℕ} {hz : 2 ≤ z} :
    (boundingSieve shifts hshifts hcard X z Y hz).multSum d =
      ((divisibleShiftCandidates shifts X d).card : ℝ) := by
  classical
  let I := Finset.Ioc X (2 * X)
  let f := shiftedProduct shifts
  rw [BoundingSieve.multSum]
  change (∑ q ∈ I.image f,
      if d ∣ q then ((I.filter fun a ↦ f a = q).card : ℝ) else 0) = _
  simp_rw [← Finset.sum_filter]
  have hcount :
      (∑ q ∈ (I.image f).filter fun q ↦ d ∣ q,
          (I.filter fun a ↦ f a = q).card) =
        (I.filter fun a ↦ d ∣ f a).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_image]
    aesop
  rw [← Nat.cast_sum, hcount]
  norm_cast

/-- The weighted sifted sum is exactly the number of interval points for
which every shifted residual avoids all sieving primes. -/
theorem boundingSieve_siftedSum {shifts : Finset ℕ}
    {hshifts : shifts.Nonempty} {hcard : shifts.card ≤ 2}
    {X z Y : ℕ} {hz : 2 ≤ z} :
    (boundingSieve shifts hshifts hcard X z Y hz).siftedSum =
      ((siftedShiftCandidates shifts X z Y).card : ℝ) := by
  classical
  let I := Finset.Ioc X (2 * X)
  let f := shiftedProduct shifts
  rw [BoundingSieve.siftedSum]
  change (∑ q ∈ I.image f,
      if Nat.Coprime (Erdos387.sievePrimeProduct z Y) q then
        ((I.filter fun a ↦ f a = q).card : ℝ) else 0) = _
  simp_rw [← Finset.sum_filter]
  have hcount :
      (∑ q ∈ (I.image f).filter fun q ↦
          Nat.Coprime (Erdos387.sievePrimeProduct z Y) q,
          (I.filter fun a ↦ f a = q).card) =
        (I.filter fun a ↦
          Nat.Coprime (Erdos387.sievePrimeProduct z Y) (f a)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_image]
    aesop
  rw [← Nat.cast_sum, hcount]
  norm_cast

/-- Exact CRT interpretation of the multiple subset. -/
theorem divisibleShiftCandidates_eq_modularPreimage
    {shifts : Finset ℕ} {X z Y d : ℕ}
    (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hd : d ∣ Erdos387.sievePrimeProduct z Y) :
    divisibleShiftCandidates shifts X d =
      Erdos387.modularPreimageIoc X (2 * X) d
        (assignmentResidues shifts d) := by
  classical
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd
      (Erdos387.sievePrimeProduct_squarefree z Y)
  ext a
  simp only [divisibleShiftCandidates, Erdos387.modularPreimageIoc,
    Finset.mem_filter, Finset.mem_Ioc]
  refine and_congr_right fun ha ↦ ?_
  apply squarefree_dvd_shiftedProduct_iff_mod_mem hsq
  intro s hs
  exact (hshiftX s hs).trans ha.1.le

/-- The interval multiple count has the expected local-density main term and
sharp error: at most one point per simultaneous CRT class. -/
theorem abs_card_divisibleShiftCandidates_sub_density
    {shifts : Finset ℕ} {X z Y d : ℕ}
    (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hd : d ∣ Erdos387.sievePrimeProduct z Y) :
    |↑(divisibleShiftCandidates shifts X d).card -
        (nuClasses shifts d : ℝ) * X / d| ≤ nuClasses shifts d := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd
      (Erdos387.sievePrimeProduct_squarefree z Y)
  have hdPos : 0 < d := Erdos387.pos_of_dvd_sievePrimeProduct hd
  rw [divisibleShiftCandidates_eq_modularPreimage hshiftX hd,
    ← card_assignmentResidues shifts d]
  exact abs_card_modularPreimageIoc_dyadic_sub_density hdPos _
    (fun _r hr ↦ assignmentResidues_lt hsq hr)

/-- The `BoundingSieve` remainder is exactly the endpoint discrepancy and is
bounded by the number of simultaneous bad classes. -/
theorem boundingSieve_abs_rem_le_nuClasses
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty}
    {hcard : shifts.card ≤ 2} {X z Y d : ℕ} {hz : 2 ≤ z}
    (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hd : d ∣ Erdos387.sievePrimeProduct z Y) :
    |(boundingSieve shifts hshifts hcard X z Y hz).rem d| ≤
      nuClasses shifts d := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd
      (Erdos387.sievePrimeProduct_squarefree z Y)
  rw [BoundingSieve.rem, boundingSieve_multSum,
    boundingSieve_totalMass]
  change
    |↑(divisibleShiftCandidates shifts X d).card -
        shiftNu shifts d * (X : ℝ)| ≤ (nuClasses shifts d : ℝ)
  rw [shiftNu_squarefree hsq]
  simpa [mul_div_assoc, mul_comm, mul_left_comm] using
    abs_card_divisibleShiftCandidates_sub_density hshiftX hd

/-! ### Named one- and two-shift constructors -/

/-! ### Finite lower- and upper-sieve cardinality interfaces -/

end ShiftSieve

end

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

/-- The open sieve interval `(z,y+1)` equals the half-open local-product
interval `(z,y]`. -/
theorem erdos387_sievePrimes_succ (z y : ℕ) :
    Erdos387.sievePrimes z (y + 1) = sievePrimes z y := by
  ext p
  simp only [Erdos387.mem_sievePrimes, mem_sievePrimes]
  constructor
  · rintro ⟨hp, hzp, hpy⟩
    exact ⟨hzp, by omega, hp⟩
  · rintro ⟨hzp, hpy, hp⟩
    exact ⟨hp, hzp, by omega⟩

/-- The corresponding products of sieving primes agree. -/
theorem erdos387_sievePrimeProduct_succ (z y : ℕ) :
    Erdos387.sievePrimeProduct z (y + 1) =
      ∏ p ∈ sievePrimes z y, p := by
  simp only [Erdos387.sievePrimeProduct, erdos387_sievePrimes_succ]

/-- Congruence of two shifts modulo `p` is divisibility of their natural
distance by `p`. -/
theorem mod_eq_iff_dvd_dist (s t p : ℕ) :
    s % p = t % p ↔ p ∣ Nat.dist s t := by
  by_cases hst : s ≤ t
  · rw [Nat.dist_eq_sub_of_le hst]
    exact Nat.modEq_iff_dvd' hst
  · have hts : t ≤ s := by omega
    rw [Nat.dist_eq_sub_of_le_right hts]
    simpa [Nat.ModEq, eq_comm] using (Nat.modEq_iff_dvd' hts :
      t % p = s % p ↔ p ∣ s - t)

/-- A singleton shift has the one-shift local density at every prime. -/
theorem shiftNu_singleton_prime (s : ℕ) {p : ℕ} (hp : p.Prime) :
    ShiftSieve.shiftNu {s} p = oneShiftDensity p := by
  rw [ShiftSieve.shiftNu_prime hp, ShiftSieve.localNu_singleton]
  simp [oneShiftDensity, div_eq_mul_inv]

/-- A pair of shifts has density `1/p` when the prime divides their
difference and `2/p` otherwise. -/
theorem shiftNu_pair_prime (s t : ℕ) {p : ℕ} (hp : p.Prime) :
    ShiftSieve.shiftNu {s, t} p = pairShiftDensity (Nat.dist s t) p := by
  rw [ShiftSieve.shiftNu_prime hp]
  simp only [pairShiftDensity]
  split_ifs with hdiv
  · have hmod : s % p = t % p := (mod_eq_iff_dvd_dist s t p).2 hdiv
    rw [(ShiftSieve.localNu_pair_eq_one_iff).2 hmod]
    simp [div_eq_mul_inv]
  · have hmod : s % p ≠ t % p := by
      intro heq
      exact hdiv ((mod_eq_iff_dvd_dist s t p).1 heq)
    rw [(ShiftSieve.localNu_pair_eq_two_iff).2 hmod]
    simp [div_eq_mul_inv]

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

section
open FiniteCombinatorialSieve
open _root_.List
open ShiftSieve
open FiniteSieveApplication

/-- Finite lower main terms depend only on the values of the local density
on the ambient prime list. -/
theorem lowerMainTerm_congr_on {alpha : Type*}
    (A : List alpha → Prop) (g g' : alpha → ℝ) (P : List alpha)
    (h : ∀ p ∈ P, g p = g' p) :
    lowerMainTerm A g P = lowerMainTerm A g' P := by
  unfold lowerMainTerm
  congr 1
  apply List.map_congr_left
  intro t ht
  have hsub : t <+ P := List.mem_sublists.mp ht
  by_cases hadm : LowerAdmissible A t
  · simp only [lowerTerm, hadm, if_pos]
    apply congrArg ((-1 : ℝ) ^ t.length * ·)
    unfold chainWeight
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    exact h p (hsub.subset hp)
  · simp [lowerTerm, hadm]

/-- Finite upper main terms depend only on the values of the local density
on the ambient prime list. -/
theorem upperMainTerm_congr_on {alpha : Type*}
    (A : List alpha → Prop) (g g' : alpha → ℝ) (P : List alpha)
    (h : ∀ p ∈ P, g p = g' p) :
    upperMainTerm A g P = upperMainTerm A g' P := by
  unfold upperMainTerm
  congr 1
  apply List.map_congr_left
  intro t ht
  have hsub : t <+ P := List.mem_sublists.mp ht
  by_cases hadm : UpperAdmissible A t
  · simp only [upperTerm, hadm, if_pos]
    apply congrArg ((-1 : ℝ) ^ t.length * ·)
    unfold chainWeight
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    exact h p (hsub.subset hp)
  · simp [upperTerm, hadm]

/-- The local sieve interval `(z,y]`, listed increasingly as required by the
finite combinatorial sieve. -/
def ascendingSievePrimes (z y : ℕ) : List ℕ :=
  (sievePrimes z y).sort (fun a b ↦ a ≤ b)

theorem ascendingSievePrimes_prod (z y : ℕ) :
    (ascendingSievePrimes z y).prod =
      Erdos387.sievePrimeProduct z (y + 1) := by
  classical
  rw [erdos387_sievePrimeProduct_succ]
  unfold ascendingSievePrimes
  symm
  simpa using List.prod_toFinset id
    (Finset.sort_nodup (sievePrimes z y) (fun a b : ℕ ↦ a ≤ b))

theorem ascendingSievePrimes_pairwise (z y : ℕ) :
    (ascendingSievePrimes z y).Pairwise (· ≤ ·) := by
  exact Finset.pairwise_sort (sievePrimes z y) (fun a b : ℕ ↦ a ≤ b)

theorem ascendingSievePrimes_nodup (z y : ℕ) :
    (ascendingSievePrimes z y).Nodup := by
  exact Finset.sort_nodup (sievePrimes z y) (fun a b : ℕ ↦ a ≤ b)

@[simp] theorem mem_ascendingSievePrimes {z y p : ℕ} :
    p ∈ ascendingSievePrimes z y ↔ p ∈ sievePrimes z y := by
  simp [ascendingSievePrimes]

theorem ascendingSievePrimes_prime {z y : ℕ} :
    ∀ p ∈ ascendingSievePrimes z y, p.Prime := by
  intro p hp
  exact (mem_sievePrimes.mp (mem_ascendingSievePrimes.mp hp)).2.2

/-- The Rosser lower and upper main terms bound the actual sifted shifted
candidate cardinality, with the completely explicit square-level loss. -/
theorem boundingSieve_cardinality_between_mainTerms
    {shifts : Finset ℕ} (hshifts : shifts.Nonempty)
    (hcard : shifts.card ≤ 2) {X z y S : ℕ}
    (hz : 2 ≤ z) (hzy : z ≤ y) (hS : 1 ≤ S)
    (hshiftX : ∀ s ∈ shifts, s ≤ X) :
    let P := ascendingSievePrimes z y
    let D := y ^ S
    let stop := rosserStoppingPredicate 100 D
    (X : ℝ) * lowerMainTerm stop (shiftNu shifts) P - (D : ℝ) ^ 2 ≤
        ((siftedShiftCandidates shifts X z (y + 1)).card : ℝ) ∧
      ((siftedShiftCandidates shifts X z (y + 1)).card : ℝ) ≤
        (X : ℝ) * upperMainTerm stop (shiftNu shifts) P + (D : ℝ) ^ 2 := by
  classical
  dsimp only
  let P := ascendingSievePrimes z y
  let D := y ^ S
  let stop := rosserStoppingPredicate 100 D
  let sieve := boundingSieve shifts hshifts hcard X z (y + 1) hz
  have hprod : P.prod = sieve.prodPrimes := by
    change P.prod = Erdos387.sievePrimeProduct z (y + 1)
    exact ascendingSievePrimes_prod z y
  have hsort : P.Pairwise (· ≤ ·) :=
    ascendingSievePrimes_pairwise z y
  have hnodup : P.Nodup := ascendingSievePrimes_nodup z y
  have hprime : ∀ p ∈ P, p.Prime := ascendingSievePrimes_prime
  have hD : 1 ≤ D := by
    dsimp [D]
    exact one_le_pow₀ (by omega)
  have hlevel : ∀ p ∈ P, p ≤ D := by
    intro p hp
    have hpy : p ≤ y :=
      (mem_sievePrimes.mp (mem_ascendingSievePrimes.mp hp)).2.1
    exact hpy.trans (le_self_pow (by omega : 1 ≤ y) (by omega))
  have hrem : ∀ d : ℕ, d ∣ sieve.prodPrimes → d ≤ D →
      |sieve.rem d| ≤ (d : ℝ) := by
    intro d hd _hdD
    have hsq : Squarefree d :=
      Squarefree.squarefree_of_dvd hd sieve.prodPrimes_squarefree
    exact (boundingSieve_abs_rem_le_nuClasses hshiftX hd).trans
      (by exact_mod_cast nuClasses_le hsq)
  have hlower := boundingSieve_lowerMain_sub_sq_le_siftedSum
    sieve P stop D hprod hsort hnodup hprime
    (by
      intro t ht hadm
      apply prod_le_of_lowerAdmissible_rosserStoppingPredicate
        (by norm_num : 1 ≤ 100) hD
        (hsort.sublist (List.mem_sublists.mp ht))
        (by
          intro p hp
          exact (hprime p ((List.mem_sublists.mp ht).subset hp)).one_le)
        (by
          intro p hp
          exact hlevel p ((List.mem_sublists.mp ht).subset hp)) hadm)
    hrem
  have hupper := boundingSieve_siftedSum_le_upperMain_add_sq
    sieve P stop D hprod hsort hnodup hprime
    (by
      intro t ht hadm
      apply prod_le_of_upperAdmissible_rosserStoppingPredicate
        (by norm_num : 1 ≤ 100) hD
        (hsort.sublist (List.mem_sublists.mp ht))
        (by
          intro p hp
          exact (hprime p ((List.mem_sublists.mp ht).subset hp)).one_le)
        hadm)
    hrem
  change
    sieve.totalMass * lowerMainTerm stop (fun p ↦ sieve.nu p) P -
        (D : ℝ) ^ 2 ≤ _ at hlower
  change _ ≤ sieve.totalMass * upperMainTerm stop (fun p ↦ sieve.nu p) P +
        (D : ℝ) ^ 2 at hupper
  rw [show sieve.totalMass = (X : ℝ) by exact boundingSieve_totalMass,
    show sieve.siftedSum =
        ((siftedShiftCandidates shifts X z (y + 1)).card : ℝ) by
      exact boundingSieve_siftedSum] at hlower hupper
  exact ⟨hlower, hupper⟩

open BetaSieveFundamental

/-- End-to-end dimension-one finite beta-sieve estimate for the actual
singleton-shift candidate set. -/
theorem exists_oneShift_concrete_cardinality_bounds :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ s X z y S : ℕ, s ≤ X → 2 ≤ z → z ≤ y → 1 < y → 101 ≤ S →
        Real.log A ≤ 2 * (S - 100 : ℕ) / 99 →
        let V := localEulerProduct oneShiftDensity z y
        let eta := (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)
        let D := y ^ S
        (X : ℝ) * ((1 - eta) * V) - (D : ℝ) ^ 2 ≤
            ((siftedShiftCandidates {s} X z (y + 1)).card : ℝ) ∧
          ((siftedShiftCandidates {s} X z (y + 1)).card : ℝ) ≤
            (X : ℝ) * ((1 + eta) * V) + (D : ℝ) ^ 2 := by
  classical
  obtain ⟨A, hA, hmain⟩ := exists_oneShift_concrete_finiteMainTerm_bounds
  refine ⟨A, hA, ?_⟩
  intro s X z y S hsX hz hzy hy hS hlog
  dsimp only
  let P := ascendingSievePrimes z y
  let D := y ^ S
  let stop := rosserStoppingPredicate 100 D
  have hm := hmain z y S hz hzy hy hS hlog
  dsimp only at hm
  have hb := boundingSieve_cardinality_between_mainTerms
    (shifts := ({s} : Finset ℕ)) (X := X) (z := z) (y := y) (S := S)
    (by simp) (by simp)
    hz hzy (by omega) (by simpa using hsX)
  dsimp only at hb
  have hnu : ∀ p ∈ P, shiftNu {s} p = oneShiftDensity p := by
    intro p hp
    exact shiftNu_singleton_prime s
      (ascendingSievePrimes_prime p hp)
  rw [lowerMainTerm_congr_on stop (shiftNu {s}) oneShiftDensity P hnu,
    upperMainTerm_congr_on stop (shiftNu {s}) oneShiftDensity P hnu] at hb
  change
    (1 - (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
          localEulerProduct oneShiftDensity z y ≤
        lowerMainTerm stop oneShiftDensity P ∧
      upperMainTerm stop oneShiftDensity P ≤
        (1 + (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
          localEulerProduct oneShiftDensity z y at hm
  change
    (X : ℝ) * lowerMainTerm stop oneShiftDensity P - (D : ℝ) ^ 2 ≤
        ((siftedShiftCandidates {s} X z (y + 1)).card : ℝ) ∧
      ((siftedShiftCandidates {s} X z (y + 1)).card : ℝ) ≤
        (X : ℝ) * upperMainTerm stop oneShiftDensity P + (D : ℝ) ^ 2 at hb
  constructor
  · calc
      (X : ℝ) *
              ((1 - (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
                localEulerProduct oneShiftDensity z y) - (D : ℝ) ^ 2 ≤
          (X : ℝ) * lowerMainTerm stop oneShiftDensity P - (D : ℝ) ^ 2 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hm.1 (by positivity)) _
      _ ≤ ((siftedShiftCandidates {s} X z (y + 1)).card : ℝ) := hb.1
  · calc
      ((siftedShiftCandidates {s} X z (y + 1)).card : ℝ) ≤
          (X : ℝ) * upperMainTerm stop oneShiftDensity P + (D : ℝ) ^ 2 := hb.2
      _ ≤ (X : ℝ) *
              ((1 + (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
                localEulerProduct oneShiftDensity z y) + (D : ℝ) ^ 2 :=
        add_le_add
          (show (X : ℝ) * upperMainTerm stop oneShiftDensity P ≤
              (X : ℝ) *
                ((1 + (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
                  localEulerProduct oneShiftDensity z y) from
            mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg X)) le_rfl

/-- End-to-end uniform dimension-two finite beta-sieve estimate for the
actual pair-shift candidate set. -/
theorem exists_pairShift_concrete_cardinality_bounds :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ s t X z y S : ℕ, s ≤ X → t ≤ X →
        2 ≤ z → z ≤ y → 1 < y → 101 ≤ S →
        Real.log A ≤ 4 * (S - 100 : ℕ) / 99 →
        let V := localEulerProduct (pairShiftDensity (Nat.dist s t)) z y
        let eta := (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)
        let D := y ^ S
        (X : ℝ) * ((1 - eta) * V) - (D : ℝ) ^ 2 ≤
            ((siftedShiftCandidates {s, t} X z (y + 1)).card : ℝ) ∧
          ((siftedShiftCandidates {s, t} X z (y + 1)).card : ℝ) ≤
            (X : ℝ) * ((1 + eta) * V) + (D : ℝ) ^ 2 := by
  classical
  obtain ⟨A, hA, hmain⟩ := exists_pairShift_concrete_finiteMainTerm_bounds
  refine ⟨A, hA, ?_⟩
  intro s t X z y S hsX htX hz hzy hy hS hlog
  dsimp only
  let P := ascendingSievePrimes z y
  let D := y ^ S
  let stop := rosserStoppingPredicate 100 D
  have hm := hmain (Nat.dist s t) z y S hz hzy hy hS hlog
  dsimp only at hm
  have hb := boundingSieve_cardinality_between_mainTerms
    (shifts := ({s, t} : Finset ℕ)) (X := X) (z := z) (y := y) (S := S)
    (by simp) Finset.card_le_two
    hz hzy (by omega) (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hsX
      · exact htX)
  dsimp only at hb
  have hnu : ∀ p ∈ P,
      shiftNu {s, t} p = pairShiftDensity (Nat.dist s t) p := by
    intro p hp
    exact shiftNu_pair_prime s t
      (ascendingSievePrimes_prime p hp)
  rw [lowerMainTerm_congr_on stop (shiftNu {s, t})
      (pairShiftDensity (Nat.dist s t)) P hnu,
    upperMainTerm_congr_on stop (shiftNu {s, t})
      (pairShiftDensity (Nat.dist s t)) P hnu] at hb
  change
    (1 - (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
          localEulerProduct (pairShiftDensity (Nat.dist s t)) z y ≤
        lowerMainTerm stop (pairShiftDensity (Nat.dist s t)) P ∧
      upperMainTerm stop (pairShiftDensity (Nat.dist s t)) P ≤
        (1 + (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
          localEulerProduct (pairShiftDensity (Nat.dist s t)) z y at hm
  change
    (X : ℝ) * lowerMainTerm stop (pairShiftDensity (Nat.dist s t)) P -
          (D : ℝ) ^ 2 ≤
        ((siftedShiftCandidates {s, t} X z (y + 1)).card : ℝ) ∧
      ((siftedShiftCandidates {s, t} X z (y + 1)).card : ℝ) ≤
        (X : ℝ) * upperMainTerm stop (pairShiftDensity (Nat.dist s t)) P +
          (D : ℝ) ^ 2 at hb
  constructor
  · calc
      (X : ℝ) *
              ((1 - (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
                localEulerProduct (pairShiftDensity (Nat.dist s t)) z y) -
              (D : ℝ) ^ 2 ≤
          (X : ℝ) * lowerMainTerm stop
              (pairShiftDensity (Nat.dist s t)) P - (D : ℝ) ^ 2 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hm.1 (by positivity)) _
      _ ≤ ((siftedShiftCandidates {s, t} X z (y + 1)).card : ℝ) := hb.1
  · calc
      ((siftedShiftCandidates {s, t} X z (y + 1)).card : ℝ) ≤
          (X : ℝ) * upperMainTerm stop
              (pairShiftDensity (Nat.dist s t)) P + (D : ℝ) ^ 2 := hb.2
      _ ≤ (X : ℝ) *
              ((1 + (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
                localEulerProduct (pairShiftDensity (Nat.dist s t)) z y) +
              (D : ℝ) ^ 2 :=
        add_le_add
          (show (X : ℝ) * upperMainTerm stop
                (pairShiftDensity (Nat.dist s t)) P ≤
              (X : ℝ) *
                ((1 + (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)) *
                  localEulerProduct (pairShiftDensity (Nat.dist s t)) z y) from
            mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg X)) le_rfl

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/DyadicDensity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# From dyadic exceptional-set estimates to lower density

The analytic part of the argument supplies a bound on every sufficiently
large dyadic shell.  This file turns that hypothesis into a bound for every
large prefix, and then into a lower-density estimate for the complement.
-/

open _root_.Filter
/-- Number of exceptional integers in the half-open prefix `[0,N)`. -/
noncomputable def exceptionalPrefixCount (B : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun n => n ∈ B).card

/-- Number of exceptional integers in the dyadic shell `(X,2X]`. -/
noncomputable def exceptionalDyadicCount (B : Set ℕ) (X : ℕ) : ℕ := by
  classical
  exact ((dyadicInterval X).filter fun n => n ∈ B).card

/-- A computable-predicate view of `exceptionalDyadicCount`.  This bridge is
useful because the noncomputable definition and a local `classical` block may
choose proposition-decision procedures which are not definitionally equal. -/
theorem exceptionalDyadicCount_eq_filter_card (B : Set ℕ)
    [DecidablePred (fun n => n ∈ B)] (X : ℕ) :
    exceptionalDyadicCount B X =
      ((dyadicInterval X).filter fun n => n ∈ B).card := by
  classical
  unfold exceptionalDyadicCount
  apply congrArg Finset.card
  apply Finset.ext
  intro n
  simp

/-- A prefix splits into a prefix of essentially half the length and one
dyadic shell. -/
theorem exceptionalPrefixCount_le_half_add_dyadic
    (B : Set ℕ) (N : ℕ) (_hN : 4 ≤ N) :
    exceptionalPrefixCount B N ≤
      exceptionalPrefixCount B (N / 2 + 1) + exceptionalDyadicCount B (N / 2) := by
  classical
  let P := (Finset.range N).filter fun n => n ∈ B
  let Q := (Finset.range (N / 2 + 1)).filter fun n => n ∈ B
  let D := (dyadicInterval (N / 2)).filter fun n => n ∈ B
  have hsubset : P ⊆ Q ∪ D := by
    intro n hn
    have hnP := Finset.mem_filter.mp hn
    have hnN := Finset.mem_range.mp hnP.1
    by_cases hnHalf : n ≤ N / 2
    · exact Finset.mem_union_left D (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hnP.2⟩)
    · apply Finset.mem_union_right Q
      apply Finset.mem_filter.mpr
      refine ⟨?_, hnP.2⟩
      simp only [dyadicInterval, Finset.mem_Ioc]
      omega
  calc
    exceptionalPrefixCount B N = P.card := by
      simp only [exceptionalPrefixCount, P]
    _ ≤ (Q ∪ D).card := Finset.card_le_card hsubset
    _ ≤ Q.card + D.card := Finset.card_union_le Q D
    _ = exceptionalPrefixCount B (N / 2 + 1) +
        exceptionalDyadicCount B (N / 2) := by
      simp only [exceptionalPrefixCount, exceptionalDyadicCount, Q, D]

/-- The exceptional count in a prefix never exceeds the prefix length. -/
theorem exceptionalPrefixCount_le (B : Set ℕ) (N : ℕ) :
    exceptionalPrefixCount B N ≤ N := by
  classical
  rw [exceptionalPrefixCount]
  have hsub : ((Finset.range N).filter fun n => n ∈ B) ⊆ Finset.range N := by
    intro n hn
    exact (Finset.mem_filter.mp hn).1
  simpa using Finset.card_le_card hsub

/-- A shell estimate with slope `δ` gives a uniform affine prefix estimate
with any larger slope `c`.  The explicit cutoff hypotheses isolate all
Archimedean bookkeeping from the induction. -/
theorem exceptionalPrefixCount_le_affine_of_dyadic
    (B : Set ℕ) {δ c C : ℝ} {M : ℕ}
    (hM : 2 ≤ M) (hδc : δ < c) (hc : 0 ≤ c)
    (hgap : c ≤ (c - δ) * M)
    (hshell : ∀ X, M ≤ X →
      (exceptionalDyadicCount B X : ℝ) ≤ δ * X)
    (hbase : ∀ N, N < 2 * M →
      (exceptionalPrefixCount B N : ℝ) ≤ c * N + C) :
    ∀ N, (exceptionalPrefixCount B N : ℝ) ≤ c * N + C := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      by_cases hsmall : N < 2 * M
      · exact hbase N hsmall
      · have hN : 4 ≤ N := by omega
        let X := N / 2
        have hXM : M ≤ X := by
          dsimp [X]
          omega
        have hnext : X + 1 < N := by
          dsimp [X]
          omega
        have hrec := exceptionalPrefixCount_le_half_add_dyadic B N hN
        have hrec' :
            (exceptionalPrefixCount B N : ℝ) ≤
              exceptionalPrefixCount B (X + 1) + exceptionalDyadicCount B X := by
          exact_mod_cast hrec
        have hind := ih (X + 1) hnext
        have hind' :
            (exceptionalPrefixCount B (X + 1) : ℝ) ≤ c * ((X : ℝ) + 1) + C := by
          norm_num at hind ⊢
          exact hind
        have hs := hshell X hXM
        have hcoef : 0 ≤ c - δ := (sub_pos.mpr hδc).le
        have hXM' : (M : ℝ) ≤ X := by exact_mod_cast hXM
        have hgapX : c ≤ (c - δ) * X :=
          hgap.trans (mul_le_mul_of_nonneg_left hXM' hcoef)
        have hdouble : (2 : ℝ) * X ≤ N := by
          exact_mod_cast (show 2 * X ≤ N by
            dsimp [X]
            omega)
        calc
          (exceptionalPrefixCount B N : ℝ) ≤
              exceptionalPrefixCount B (X + 1) + exceptionalDyadicCount B X := hrec'
          _ ≤ (c * ((X : ℝ) + 1) + C) + δ * X := add_le_add hind' hs
          _ ≤ c * N + C := by
            nlinarith

/-- An eventual dyadic-shell bound with slope `δ` gives an eventual prefix
bound with every strictly larger slope. -/
theorem eventually_exceptionalPrefixCount_le_of_dyadic
    (B : Set ℕ) {δ η : ℝ} (hδ : 0 ≤ δ) (hδη : δ < η)
    (hshell : ∀ᶠ X : ℕ in atTop,
      (exceptionalDyadicCount B X : ℝ) ≤ δ * X) :
    ∀ᶠ N : ℕ in atTop, (exceptionalPrefixCount B N : ℝ) ≤ η * N := by
  let c : ℝ := (δ + η) / 2
  have hδc : δ < c := by
    dsimp [c]
    linarith
  have hcη : c < η := by
    dsimp [c]
    linarith
  have hc : 0 ≤ c := hδ.trans (le_of_lt hδc)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hshell
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (c / (c - δ))
  let M := max 2 (max X₀ M₁)
  have hM : 2 ≤ M := le_max_left _ _
  have hX₀M : X₀ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₁M : M₁ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hden : 0 < c - δ := sub_pos.mpr hδc
  have hratio : c / (c - δ) ≤ (M : ℝ) := by
    exact hM₁.trans (by exact_mod_cast hM₁M)
  have hgap : c ≤ (c - δ) * M := by
    have := (div_le_iff₀ hden).mp hratio
    simpa [mul_comm] using this
  have hshellM : ∀ X, M ≤ X →
      (exceptionalDyadicCount B X : ℝ) ≤ δ * X := by
    intro X hMX
    exact hX₀ X (hX₀M.trans hMX)
  let C : ℝ := 2 * M
  have hbase : ∀ N, N < 2 * M →
      (exceptionalPrefixCount B N : ℝ) ≤ c * N + C := by
    intro N hNM
    have hcount : (exceptionalPrefixCount B N : ℝ) ≤ N := by
      exact_mod_cast exceptionalPrefixCount_le B N
    have hNM' : (N : ℝ) ≤ 2 * M := by exact_mod_cast (Nat.le_of_lt hNM)
    have hcN : 0 ≤ c * (N : ℝ) := mul_nonneg hc (Nat.cast_nonneg N)
    dsimp [C]
    nlinarith
  have hall : ∀ N, (exceptionalPrefixCount B N : ℝ) ≤ c * N + C :=
    exceptionalPrefixCount_le_affine_of_dyadic B hM hδc hc hgap hshellM hbase
  obtain ⟨K, hK⟩ := exists_nat_ge (C / (η - c))
  refine eventually_atTop.mpr ⟨K, ?_⟩
  intro N hKN
  have hpos : 0 < η - c := sub_pos.mpr hcη
  have hratioN : C / (η - c) ≤ (N : ℝ) :=
    hK.trans (by exact_mod_cast hKN)
  have habsorb : C ≤ (η - c) * N := by
    have := (div_le_iff₀ hpos).mp hratioN
    simpa [mul_comm] using this
  have hglobal := hall N
  nlinarith

/-- Prefix count as the `ncard` appearing in `Set.partialDensity`. -/
theorem exceptionalPrefixCount_eq_ncard (B : Set ℕ) (N : ℕ) :
    exceptionalPrefixCount B N = (B ∩ Set.Iio N).ncard := by
  classical
  rw [exceptionalPrefixCount]
  have hset : B ∩ Set.Iio N =
      ↑((Finset.range N).filter fun n => n ∈ B) := by
    ext n
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

/-- The prefix counts of a set and its complement partition the prefix. -/
theorem exceptionalPrefixCount_compl_add (B : Set ℕ) (N : ℕ) :
    exceptionalPrefixCount Bᶜ N + exceptionalPrefixCount B N = N := by
  classical
  simpa only [exceptionalPrefixCount, Set.mem_compl_iff,
    Finset.card_range, add_comm] using
    (Finset.card_filter_add_card_filter_not (s := Finset.range N)
      (p := fun n ↦ n ∈ B))

/-- Over the natural numbers, partial density is the exceptional prefix count
divided by the prefix length. -/
theorem partialDensity_eq_exceptionalPrefixCount (B : Set ℕ) (N : ℕ) :
    B.partialDensity Set.univ N = (exceptionalPrefixCount B N : ℝ) / N := by
  rw [Set.partialDensity]
  simp only [Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  rw [exceptionalPrefixCount_eq_ncard]

/-- The final generic transfer: an eventual dyadic-shell exceptional bound
of slope `δ` implies lower density at least `1-δ` for the good set. -/
theorem one_sub_le_lowerDensity_compl_of_dyadic
    (B : Set ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hshell : ∀ᶠ X : ℕ in atTop,
      (exceptionalDyadicCount B X : ℝ) ≤ δ * X) :
    1 - δ ≤ Bᶜ.lowerDensity := by
  rw [Set.lowerDensity]
  refine (Filter.le_liminf_iff'
    (isCoboundedUnder_ge_of_le atTop fun N =>
      Set.partialDensity_le_one Bᶜ Set.univ N)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun N =>
      show 0 ≤ Bᶜ.partialDensity Set.univ N by positivity))).2 ?_
  intro y hy
  let η : ℝ := (δ + (1 - y)) / 2
  have hδη : δ < η := by
    dsimp [η]
    linarith
  have hηy : η < 1 - y := by
    dsimp [η]
    linarith
  have hpref := eventually_exceptionalPrefixCount_le_of_dyadic B hδ hδη hshell
  filter_upwards [hpref, eventually_gt_atTop 0] with N hN hNpos
  rw [partialDensity_eq_exceptionalPrefixCount]
  have hpartition := exceptionalPrefixCount_compl_add B N
  have hpartition' :
      (exceptionalPrefixCount Bᶜ N : ℝ) + exceptionalPrefixCount B N = N := by
    exact_mod_cast hpartition
  have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
  apply (le_div_iff₀ hNpos').2
  nlinarith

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

/-- The left endpoint of the `J`th dyadic shell. -/
def dyadicScale (J : ℕ) : ℕ := 2 ^ J

/-- The divisor level used for the interval congruence estimates. -/
def distributionLevel (J : ℕ) : ℕ := 2 ^ (J / 4)

/-- The moving upper endpoint of the medium-prime interval. -/
def roughCutoff (S J : ℕ) : ℕ := 2 ^ (J / (8 * S))

/-- The exponents used at scale `J`.  Their cardinality is exactly `J`. -/
def powIndices (J : ℕ) : Finset ℕ := Finset.range J

/-- The largest dyadic exponent whose power of two does not exceed `X`. -/
def logIndex (X : ℕ) : ℕ := Nat.log 2 X

@[simp] theorem card_powIndices (J : ℕ) : (powIndices J).card = J := by
  simp [powIndices]

theorem pow_lt_dyadicScale_of_mem_powIndices {J k : ℕ}
    (hk : k ∈ powIndices J) :
    2 ^ k < dyadicScale J := by
  rw [powIndices, Finset.mem_range] at hk
  simpa [dyadicScale] using Nat.pow_lt_pow_right (by norm_num : 1 < 2) hk

/-- The dyadic scale selected by `logIndex` lies below `X`. -/
theorem pow_logIndex_le {X : ℕ} (hX : 0 < X) :
    2 ^ logIndex X ≤ X := by
  exact Nat.pow_log_le_self 2 hX.ne'

/-- The next dyadic scale after `logIndex X` lies strictly above `X`. -/
theorem lt_pow_logIndex_succ {X : ℕ} (_hX : 0 < X) :
    X < 2 ^ (logIndex X + 1) := by
  simpa [logIndex, Nat.succ_eq_add_one] using
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X

/-- Every exponent selected at the logarithmic scale gives a power of two
bounded by the ambient interval scale. -/
theorem pow_le_of_mem_powIndices_logIndex {X k : ℕ} (hX : 0 < X)
    (hk : k ∈ powIndices (logIndex X)) :
    2 ^ k ≤ X := by
  exact (pow_lt_dyadicScale_of_mem_powIndices hk).le.trans
    (pow_logIndex_le hX)

/-- The beta-sieve cutoff raised to the stopping depth lies below the
divisor level. -/
theorem roughCutoff_pow_le_distributionLevel {S J : ℕ} (_hS : 0 < S) :
    roughCutoff S J ^ S ≤ distributionLevel J := by
  rw [roughCutoff, distributionLevel, ← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num : 0 < 2)
  calc
    (J / (8 * S)) * S ≤ J / 8 := by
      apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).2
      calc
        (J / (8 * S)) * S * 8 = (J / (8 * S)) * (8 * S) := by ring
        _ ≤ J := Nat.div_mul_le_self J (8 * S)
    _ ≤ J / 4 := Nat.div_le_div_left (by norm_num : 4 ≤ 8) (by norm_num)

/-- The square of the divisor level is still at most the square-root scale
`2^(J/2)`, which is negligible compared with `2^J`. -/
theorem distributionLevel_sq_le (J : ℕ) :
    distributionLevel J ^ 2 ≤ 2 ^ (J / 2) := by
  rw [distributionLevel, ← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num : 0 < 2)
  omega

/-- Twice an arbitrary interval scale is below the roughness power selected
at its logarithmic scale.  The `32*S` budget absorbs the single dyadic gap. -/
theorem two_mul_lt_roughCutoff_logIndex_pow
    {S X : ℕ} (hS : 0 < S) (hX : 0 < X)
    (hJ : 16 * S ≤ logIndex X) :
    2 * X < roughCutoff S (logIndex X) ^ (32 * S + 1) := by
  have hscale : 2 * X < 2 ^ (logIndex X + 2) := by
    calc
      2 * X < 2 * 2 ^ (logIndex X + 1) := by
        have := lt_pow_logIndex_succ hX
        omega
      _ = 2 ^ (logIndex X + 2) := by
        rw [show logIndex X + 2 = (logIndex X + 1) + 1 by omega, pow_succ]
        ring
  rw [roughCutoff, ← pow_mul]
  refine hscale.trans_le ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).2 ?_)
  have hden : 0 < 8 * S := Nat.mul_pos (by norm_num) hS
  let q := logIndex X / (8 * S)
  have hq : 2 ≤ q := by
    dsimp [q]
    apply (Nat.le_div_iff_mul_le hden).2
    omega
  have hJlt : logIndex X < 8 * S * (q + 1) := by
    dsimp [q]
    exact Nat.lt_mul_div_succ (logIndex X) hden
  calc
    logIndex X + 2 ≤ 8 * S * (q + 1) + 1 := by omega
    _ ≤ q * (32 * S + 1) := by nlinarith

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

section

open _root_.Filter
/-- The inverse Euler product really is the inverse of the direct product. -/
theorem inverseLocalEulerProduct_eq_inv (g : ℕ → ℝ) (z y : ℕ) :
    inverseLocalEulerProduct g z y = (localEulerProduct g z y)⁻¹ := by
  simp only [inverseLocalEulerProduct, localEulerProduct,
    Finset.prod_inv_distrib]

/-- A logarithmic upper bound for the moving endpoint converts the
dimension-one inverse-product estimate into a positive lower bound for the
Euler mass.  The constant `C` is uniform in all endpoints and in `A`. -/
theorem exists_oneShift_eulerMass_lower_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : ℝ} {z Y J : ℕ}, 0 < A → 2 ≤ z → z ≤ Y → 0 < J →
        Real.log (Y : ℝ) ≤ A * (J : ℝ) →
        Real.log (z : ℝ) / (C * A) ≤
          (J : ℝ) * localEulerProduct oneShiftDensity z Y := by
  obtain ⟨C, hC, hdimension⟩ := exists_oneShift_dimension_bound
  refine ⟨C, hC, ?_⟩
  intro A z Y J hA hz hzY hJ hlog
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hVpos : 0 < localEulerProduct oneShiftDensity z Y :=
    oneShift_localEulerProduct_pos
  have hinverse := hdimension z Y hz hzY
  rw [inverseLocalEulerProduct_eq_inv] at hinverse
  let B : ℝ := C * (A * (J : ℝ) / Real.log (z : ℝ))
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hinverseB :
      (localEulerProduct oneShiftDensity z Y)⁻¹ ≤ B := by
    refine hinverse.trans ?_
    dsimp [B]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlog hlogz.le) hC.le
  have hVlower : B⁻¹ ≤ localEulerProduct oneShiftDensity z Y :=
    (inv_le_comm₀ hVpos hBpos).mp hinverseB
  calc
    Real.log (z : ℝ) / (C * A) = (J : ℝ) * B⁻¹ := by
      dsimp [B]
      field_simp [hC.ne', hA.ne', hJr.ne', hlogz.ne']
    _ ≤ (J : ℝ) * localEulerProduct oneShiftDensity z Y :=
      mul_le_mul_of_nonneg_left hVlower hJr.le

/-- The rough cutoff eventually dominates any fixed lower endpoint.  The
hypothesis is an explicit sufficient threshold. -/
theorem le_roughCutoff_of_scale_le {S z J : ℕ} (hS : 0 < S)
    (hJ : 8 * S * (Nat.log 2 z + 1) ≤ J) :
    z ≤ roughCutoff S J := by
  have hden : 0 < 8 * S := Nat.mul_pos (by norm_num) hS
  have hquot : Nat.log 2 z + 1 ≤ J / (8 * S) := by
    apply (Nat.le_div_iff_mul_le hden).2
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hJ
  rw [roughCutoff]
  calc
    z ≤ 2 ^ (Nat.log 2 z + 1) :=
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z).le
    _ ≤ 2 ^ (J / (8 * S)) :=
      Nat.pow_le_pow_right (by norm_num) hquot

/-- The moving cutoff tends to infinity for every fixed positive sieve
depth parameter. -/
theorem tendsto_roughCutoff_atTop (S : ℕ) (hS : 0 < S) :
    Tendsto (roughCutoff S) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro z
  refine ⟨8 * S * (Nat.log 2 z + 1), ?_⟩
  intro J hJ
  exact le_roughCutoff_of_scale_le hS hJ

/-- The logarithm of the moving cutoff is at most `J * log 2 / (8*S)`. -/
theorem log_roughCutoff_le {S J : ℕ} (hS : 0 < S) :
    Real.log (roughCutoff S J : ℝ) ≤
      (J : ℝ) * Real.log 2 / ((8 * S : ℕ) : ℝ) := by
  rw [roughCutoff, Nat.cast_pow, Real.log_pow]
  have hden : 0 < 8 * S := Nat.mul_pos (by norm_num) hS
  have hdenR : (0 : ℝ) < ((8 * S : ℕ) : ℝ) := by exact_mod_cast hden
  have hmul : (J / (8 * S)) * (8 * S) ≤ J :=
    Nat.div_mul_le_self J (8 * S)
  have hmulR :
      ((J / (8 * S) : ℕ) : ℝ) * ((8 * S : ℕ) : ℝ) ≤ (J : ℝ) := by
    exact_mod_cast hmul
  have hquotR :
      ((J / (8 * S) : ℕ) : ℝ) ≤ (J : ℝ) / ((8 * S : ℕ) : ℝ) :=
    (le_div_iff₀ hdenR).2 hmulR
  calc
    ((J / (8 * S) : ℕ) : ℝ) * Real.log (2 : ℝ) ≤
        ((J : ℝ) / ((8 * S : ℕ) : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hquotR (Real.log_nonneg (by norm_num))
    _ = (J : ℝ) * Real.log 2 / ((8 * S : ℕ) : ℝ) := by ring

/-- At the rough cutoff, the one-shift Euler mass has a lower bound growing
linearly in `S`, once the explicit scale threshold is met. -/
theorem exists_oneShift_roughCutoff_mass_lower_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S z J : ℕ}, 0 < S → 2 ≤ z →
        8 * S * (Nat.log 2 z + 1) ≤ J →
        ((8 * S : ℕ) : ℝ) * Real.log (z : ℝ) /
            (C * Real.log 2) ≤
          (J : ℝ) * localEulerProduct oneShiftDensity z
            (roughCutoff S J) := by
  obtain ⟨C, hC, hmass⟩ := exists_oneShift_eulerMass_lower_bound
  refine ⟨C, hC, ?_⟩
  intro S z J hS hz hJ
  have hthreshold : 0 < 8 * S * (Nat.log 2 z + 1) := by positivity
  have hJpos : 0 < J := hthreshold.trans_le hJ
  have hden : (0 : ℝ) < ((8 * S : ℕ) : ℝ) := by positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA : 0 < Real.log 2 / ((8 * S : ℕ) : ℝ) :=
    div_pos hlogTwo hden
  have hlog : Real.log (roughCutoff S J : ℝ) ≤
      (Real.log 2 / ((8 * S : ℕ) : ℝ)) * (J : ℝ) := by
    calc
      Real.log (roughCutoff S J : ℝ) ≤
          (J : ℝ) * Real.log 2 / ((8 * S : ℕ) : ℝ) :=
        log_roughCutoff_le hS
      _ = (Real.log 2 / ((8 * S : ℕ) : ℝ)) * (J : ℝ) := by ring
  have hmain := hmass hA hz (le_roughCutoff_of_scale_le hS hJ) hJpos hlog
  calc
    ((8 * S : ℕ) : ℝ) * Real.log (z : ℝ) / (C * Real.log 2) =
        Real.log (z : ℝ) /
          (C * (Real.log 2 / ((8 * S : ℕ) : ℝ))) := by
      field_simp [hC.ne', hlogTwo.ne', hden.ne']
    _ ≤ (J : ℝ) * localEulerProduct oneShiftDensity z
          (roughCutoff S J) := hmain

/-- Eventual form of the rough-cutoff mass bound for fixed `S` and `z`. -/
theorem exists_eventually_oneShift_roughCutoff_mass_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {S z : ℕ}, 0 < S → 2 ≤ z →
      ∀ᶠ J : ℕ in atTop,
        ((8 * S : ℕ) : ℝ) * Real.log (z : ℝ) /
            (C * Real.log 2) ≤
          (J : ℝ) * localEulerProduct oneShiftDensity z
            (roughCutoff S J) := by
  obtain ⟨C, hC, hmass⟩ :=
    exists_oneShift_roughCutoff_mass_lower_bound
  refine ⟨C, hC, ?_⟩
  intro S z hS hz
  filter_upwards
    [Filter.eventually_ge_atTop (8 * S * (Nat.log 2 z + 1))] with J hJ
  exact hmass hS hz hJ

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/RoughMoments.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Rough representation counts and their finite moments

This file connects the one- and two-shift sieve counts to the first and
second moments of the number of admissible powers of two.  The identities are
pure finite double-counting and work for an arbitrary interval scale `X` and
an arbitrary exponent cutoff `J`.
-/

section

open ShiftSieve

/-- Number of powers `2^k`, `k < J`, for which the residual avoids every
prime in the medium interval `(z,Y)`. -/
noncomputable def roughCount (z Y J a : ℕ) : ℕ := by
  classical
  exact ((powIndices J).filter fun k =>
    Nat.Coprime (a - 2 ^ k) (mediumPrimeProduct z Y)).card

/-- The two definitions of the product of primes in `(z,Y)` used by the
elementary and sieve layers agree. -/
theorem mediumPrimeProduct_eq_sievePrimeProduct (z Y : ℕ) :
    mediumPrimeProduct z Y = Erdos387.sievePrimeProduct z Y := by
  have hprimes : mediumPrimes z Y = Erdos387.sievePrimes z Y := by
    ext p
    simp only [mediumPrimes, Erdos387.sievePrimes, Finset.mem_filter,
      Finset.mem_Ioo, Finset.mem_range]
    tauto
  simp [mediumPrimeProduct, Erdos387.sievePrimeProduct, hprimes]

/-- A positive rough count supplies a representation with a bounded number
of distinct prime factors.  The hypotheses are deliberately stated for an
arbitrary shell `(X,2X]`; in applications `J` is a logarithmic scale for `X`.
-/
theorem mem_twoPowAddSet_of_roughCount_pos
    {z Y J L X a : ℕ} (ha : a ∈ dyadicInterval X)
    (hscale : 2 ^ J ≤ X) (hY : 1 < Y)
    (hsize : 2 * X ≤ Y ^ (L + 1))
    (hrough : 0 < roughCount z Y J a) :
    a ∈ TwoPowAddSet ((primesUpTo z).card + L) := by
  classical
  rw [roughCount, Finset.card_pos] at hrough
  obtain ⟨k, hk⟩ := hrough
  have hk' := Finset.mem_filter.mp hk
  have hkJ : k ∈ powIndices J := hk'.1
  have hkX : 2 ^ k < X :=
    (pow_lt_dyadicScale_of_mem_powIndices hkJ).trans_le hscale
  have hXa : X < a := (Finset.mem_Ioc.mp ha).1
  have hka : 2 ^ k < a := hkX.trans hXa
  have haUpper : a ≤ 2 * X := (Finset.mem_Ioc.mp ha).2
  have hresSize : a - 2 ^ k < Y ^ (L + 1) := by
    exact (Nat.sub_lt (Nat.zero_lt_of_lt hXa) (pow_pos (by norm_num) k)).trans_le
      (haUpper.trans hsize)
  have hresFactors :
      (a - 2 ^ k).primeFactors.card ≤ (primesUpTo z).card + L :=
    rough_residual_primeFactors_card_le hka hY hresSize hk'.2
  rw [mem_twoPowAddSet]
  refine ⟨k, a - 2 ^ k, hresFactors, ?_⟩
  omega

/-- First moment of the rough representation count, as a sum of one-shift
sifted interval counts. -/
theorem sum_roughCount_eq_sum_card_siftedShiftCandidates
    (z Y J X : ℕ) :
    ∑ a ∈ dyadicInterval X, roughCount z Y J a =
      ∑ k ∈ powIndices J,
        (siftedShiftCandidates {2 ^ k} X z Y).card := by
  classical
  simp only [roughCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [siftedShiftCandidates, dyadicInterval, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mediumPrimeProduct_eq_sievePrimeProduct]
  simp [shiftedProduct, Nat.coprime_comm]

/-- Pointwise expansion of the square of `roughCount` as a count of ordered
pairs of admissible exponents. -/
theorem roughCount_sq_eq_pair_sum (z Y J a : ℕ) :
    roughCount z Y J a ^ 2 =
      ∑ k ∈ powIndices J, ∑ l ∈ powIndices J,
        if Nat.Coprime (a - 2 ^ k) (mediumPrimeProduct z Y) ∧
            Nat.Coprime (a - 2 ^ l) (mediumPrimeProduct z Y) then 1 else 0 := by
  classical
  let F := (powIndices J).filter fun k =>
    Nat.Coprime (a - 2 ^ k) (mediumPrimeProduct z Y)
  have hproduct : F ×ˢ F =
      ((powIndices J) ×ˢ (powIndices J)).filter fun kl =>
        Nat.Coprime (a - 2 ^ kl.1) (mediumPrimeProduct z Y) ∧
          Nat.Coprime (a - 2 ^ kl.2) (mediumPrimeProduct z Y) := by
    ext kl
    simp [F]
    tauto
  calc
    roughCount z Y J a ^ 2 = F.card ^ 2 := by
      simp only [roughCount, F]
    _ = (F ×ˢ F).card := by simp [pow_two]
    _ = (((powIndices J) ×ˢ (powIndices J)).filter fun kl =>
        Nat.Coprime (a - 2 ^ kl.1) (mediumPrimeProduct z Y) ∧
          Nat.Coprime (a - 2 ^ kl.2) (mediumPrimeProduct z Y)).card := by
      rw [hproduct]
    _ = ∑ kl ∈ (powIndices J) ×ˢ (powIndices J),
        if Nat.Coprime (a - 2 ^ kl.1) (mediumPrimeProduct z Y) ∧
            Nat.Coprime (a - 2 ^ kl.2) (mediumPrimeProduct z Y) then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ k ∈ powIndices J, ∑ l ∈ powIndices J,
        if Nat.Coprime (a - 2 ^ k) (mediumPrimeProduct z Y) ∧
            Nat.Coprime (a - 2 ^ l) (mediumPrimeProduct z Y) then 1 else 0 := by
      simp only [Finset.sum_product]

/-- Second moment of the rough representation count, as a double sum of
two-shift sifted interval counts. -/
theorem sum_roughCount_sq_eq_sum_card_siftedShiftCandidates
    (z Y J X : ℕ) :
    ∑ a ∈ dyadicInterval X, roughCount z Y J a ^ 2 =
      ∑ k ∈ powIndices J, ∑ l ∈ powIndices J,
        (siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card := by
  classical
  simp_rw [roughCount_sq_eq_pair_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [siftedShiftCandidates, dyadicInterval]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mediumPrimeProduct_eq_sievePrimeProduct]
  by_cases hkl : 2 ^ k = 2 ^ l
  · simp [shiftedProduct, hkl, Nat.coprime_comm]
  · have hprod : shiftedProduct {2 ^ k, 2 ^ l} a =
        (a - 2 ^ k) * (a - 2 ^ l) := by
      simp [shiftedProduct, hkl]
    rw [hprod]
    simp only [Nat.coprime_mul_iff_right]
    simp [Nat.coprime_comm]

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/FiniteSecondMoment.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Finite second-moment support bounds for Erdős problem 851

This file isolates the elementary Cauchy--Schwarz step in the second-moment
method.  If `R a` counts representations of `a`, its positive support is the
set of integers having at least one representation.  The lemmas below turn a
lower bound for the first moment and an upper bound for the second moment into
a lower bound for that support.
-/

/-- Cauchy--Schwarz applied only to the nonzero support of a function. -/
theorem sq_sum_le_card_ne_zero_mul_sum_sq
    {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i) ^ 2 ≤
      ((S.filter fun i => f i ≠ 0).card : ℝ) * ∑ i ∈ S, f i ^ 2 := by
  classical
  let T := S.filter fun i => f i ≠ 0
  have hsum : (∑ i ∈ T, f i) = ∑ i ∈ S, f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hiS hiT
    simp only [Finset.mem_filter, hiS, true_and, not_not] at hiT
    exact hiT
  have hsumSq : (∑ i ∈ T, f i ^ 2) = ∑ i ∈ S, f i ^ 2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hiS hiT
    simp only [Finset.mem_filter, hiS, true_and, not_not] at hiT
    simp [hiT]
  calc
    (∑ i ∈ S, f i) ^ 2 = (∑ i ∈ T, f i) ^ 2 := by rw [hsum]
    _ ≤ (T.card : ℝ) * ∑ i ∈ T, f i ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = ((S.filter fun i => f i ≠ 0).card : ℝ) * ∑ i ∈ S, f i ^ 2 := by
      rw [hsumSq]

/-- The support form of Cauchy--Schwarz for a natural-valued counting
function. -/
theorem sq_sum_natCast_le_card_pos_mul_sum_sq
    {ι : Type*} (S : Finset ι) (R : ι → ℕ) :
    (∑ i ∈ S, (R i : ℝ)) ^ 2 ≤
      ((S.filter fun i => 0 < R i).card : ℝ) *
        ∑ i ∈ S, (R i : ℝ) ^ 2 := by
  classical
  have hfilter :
      S.filter (fun i => (R i : ℝ) ≠ 0) = S.filter fun i => 0 < R i := by
    ext i
    simp [Nat.pos_iff_ne_zero]
  have h := sq_sum_le_card_ne_zero_mul_sum_sq S fun i => (R i : ℝ)
  rw [hfilter] at h
  exact h

/-- Finite second-moment method.  A first moment at least `L` and a second
moment at most `U` force `L² ≤ U` times the size of the positive support. -/
theorem lower_sq_le_card_pos_mul_upper
    {ι : Type*} (S : Finset ι) (R : ι → ℕ) {L U : ℝ}
    (hL : 0 ≤ L)
    (hfirst : L ≤ ∑ i ∈ S, (R i : ℝ))
    (hsecond : (∑ i ∈ S, (R i : ℝ) ^ 2) ≤ U) :
    L ^ 2 ≤ ((S.filter fun i => 0 < R i).card : ℝ) * U := by
  classical
  calc
    L ^ 2 ≤ (∑ i ∈ S, (R i : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hL hfirst 2
    _ ≤ ((S.filter fun i => 0 < R i).card : ℝ) *
        ∑ i ∈ S, (R i : ℝ) ^ 2 :=
      sq_sum_natCast_le_card_pos_mul_sum_sq S R
    _ ≤ ((S.filter fun i => 0 < R i).card : ℝ) * U := by
      exact mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)

end

/-! ### Upstream module `ErdosProblems/Erdos851/MomentAlgebra.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Numerical second-moment assembly for Erdős problem 851

This packages the only real-algebra calculation used after the arithmetic
first- and second-moment estimates.  The constants are intentionally loose:
an error parameter `η` yields exceptional proportion at most `6η`.
-/

/-- A large mean and nearly independent second moment force positive support
on at least a `1-6η` proportion of a finite set. -/
theorem one_sub_six_mul_le_positiveSupport
    {ι : Type*} (S : Finset ι) (R : ι → ℕ)
    {η μ X : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 6)
    (hμ : 0 < μ) (hlarge : 1 ≤ η * μ)
    (hX : 0 < X)
    (hfirst : (1 - η) * μ * X ≤ ∑ i ∈ S, (R i : ℝ))
    (hsecond : (∑ i ∈ S, (R i : ℝ) ^ 2) ≤
      (1 + 2 * η) * μ ^ 2 * X + μ * X) :
    (1 - 6 * η) * X ≤ ((S.filter fun i ↦ 0 < R i).card : ℝ) := by
  classical
  let L : ℝ := (1 - η) * μ * X
  let U : ℝ := (1 + 2 * η) * μ ^ 2 * X + μ * X
  have hL : 0 ≤ L := by
    dsimp [L]
    have : 0 ≤ 1 - η := by linarith
    positivity
  have hU : 0 < U := by
    dsimp [U]
    have hcoef : 0 < 1 + 2 * η := by linarith
    positivity
  have hpaley : L ^ 2 ≤
      ((S.filter fun i ↦ 0 < R i).card : ℝ) * U :=
    lower_sq_le_card_pos_mul_upper S R hL hfirst hsecond
  have hmuAbsorb : μ ≤ η * μ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hlarge hμ.le]
  have hUbound : U ≤ (1 + 3 * η) * μ ^ 2 * X := by
    dsimp [U]
    nlinarith [mul_le_mul_of_nonneg_right hmuAbsorb hX.le]
  have hcoef : (1 - 6 * η) * (1 + 3 * η) ≤ (1 - η) ^ 2 := by
    nlinarith [sq_nonneg η]
  have hnumeric : (1 - 6 * η) * X * U ≤ L ^ 2 := by
    have htarget : 0 ≤ 1 - 6 * η := by linarith
    calc
      (1 - 6 * η) * X * U ≤
          (1 - 6 * η) * X * ((1 + 3 * η) * μ ^ 2 * X) :=
        mul_le_mul_of_nonneg_left hUbound (mul_nonneg htarget hX.le)
      _ = ((1 - 6 * η) * (1 + 3 * η)) * μ ^ 2 * X ^ 2 := by ring
      _ ≤ (1 - η) ^ 2 * μ ^ 2 * X ^ 2 := by
        have hmuSq :
            ((1 - 6 * η) * (1 + 3 * η)) * μ ^ 2 ≤
              (1 - η) ^ 2 * μ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg μ)
        exact mul_le_mul_of_nonneg_right hmuSq (sq_nonneg X)
      _ = L ^ 2 := by dsimp [L]; ring
  have hmul : (1 - 6 * η) * X * U ≤
      ((S.filter fun i ↦ 0 < R i).card : ℝ) * U :=
    hnumeric.trans hpaley
  exact (mul_le_mul_iff_of_pos_right hU).mp hmul

end

/-! ### Upstream module `ErdosProblems/Erdos851/MomentEstimate.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Assembly of arithmetic moment estimates

This file is the interface between the analytic sieve estimates and
`MomentAlgebra`.  All analytic inputs are explicit hypotheses.  In
particular, the endpoint errors `E₁` and `E₂` are retained until the final
two absorption inequalities.
-/

section

open ShiftSieve

/-- Sum over ordered distinct pairs from a finite set. -/
def offDiagonalSum (K : Finset ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ K, ∑ l ∈ K.erase k, f k l

/-- A double sum is its diagonal part plus its ordered off-diagonal part. -/
theorem sum_sum_eq_diagonal_add_offDiagonal
    (K : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ K, ∑ l ∈ K, f k l) =
      (∑ k ∈ K, f k k) + offDiagonalSum K f := by
  classical
  rw [offDiagonalSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [add_comm, Finset.sum_erase_add _ _ hk]

/-- Summing pointwise lower estimates with a common additive error. -/
theorem card_mul_sub_error_le_sum_of_forall
    (K : Finset ℕ) (f : ℕ → ℝ) {A E : ℝ}
    (h : ∀ k ∈ K, A - E ≤ f k) :
    (K.card : ℝ) * A - (K.card : ℝ) * E ≤ ∑ k ∈ K, f k := by
  calc
    (K.card : ℝ) * A - (K.card : ℝ) * E =
        ∑ _k ∈ K, (A - E) := by simp
    _ ≤ ∑ k ∈ K, f k := Finset.sum_le_sum fun k hk => h k hk

/-- Summing pointwise upper estimates with a common additive error. -/
theorem sum_le_card_mul_add_error_of_forall
    (K : Finset ℕ) (f : ℕ → ℝ) {A E : ℝ}
    (h : ∀ k ∈ K, f k ≤ A + E) :
    (∑ k ∈ K, f k) ≤
      (K.card : ℝ) * A + (K.card : ℝ) * E := by
  calc
    (∑ k ∈ K, f k) ≤ ∑ _k ∈ K, (A + E) :=
      Finset.sum_le_sum fun k hk => h k hk
    _ = (K.card : ℝ) * A + (K.card : ℝ) * E := by simp

/-- There are at most `|K|²` ordered off-diagonal pairs. -/
theorem offDiagonalSum_const_le (K : Finset ℕ) {E : ℝ} (hE : 0 ≤ E) :
    offDiagonalSum K (fun _ _ => E) ≤ (K.card : ℝ) ^ 2 * E := by
  classical
  rw [offDiagonalSum]
  calc
    (∑ k ∈ K, ∑ _l ∈ K.erase k, E) ≤
        ∑ _k ∈ K, (K.card : ℝ) * E := by
      apply Finset.sum_le_sum
      intro k hk
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_erase_le : (K.erase k).card ≤ K.card)) hE
    _ = (K.card : ℝ) ^ 2 * E := by simp; ring

/-- Pointwise two-shift estimates aggregate over all ordered distinct pairs.
The factor `M` is kept abstract; in the application it is `V² X`. -/
theorem offDiagonalSum_le_of_forall
    (K : Finset ℕ) (f σ : ℕ → ℕ → ℝ) {M E : ℝ}
    (hE : 0 ≤ E)
    (h : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → f k l ≤ M * σ k l + E) :
    offDiagonalSum K f ≤
      M * offDiagonalSum K σ + (K.card : ℝ) ^ 2 * E := by
  classical
  calc
    offDiagonalSum K f ≤ offDiagonalSum K (fun k l => M * σ k l + E) := by
      rw [offDiagonalSum, offDiagonalSum]
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Finset.mem_erase.mp hl
      exact h k hk l hl'.2 hl'.1.symm
    _ = M * offDiagonalSum K σ + offDiagonalSum K (fun _ _ => E) := by
      simp only [offDiagonalSum, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ M * offDiagonalSum K σ + (K.card : ℝ) ^ 2 * E :=
      add_le_add_right (offDiagonalSum_const_le K hE) _

/-- One scale of usable one- and two-shift sieve bounds, together with the
full off-diagonal singular average, gives exactly the two inequalities used
by `one_sub_six_mul_le_positiveSupport`.

Here `V` is the one-shift Euler mass and `μ = J V`. `E₁` is the endpoint
error for one shift and `E₂` the endpoint error for a pair. -/
theorem roughMoment_bounds_of_cardinal_estimates
    (z Y J X : ℕ) {η V E₁ E₂ : ℝ} (σ : ℕ → ℕ → ℝ)
    (hE₂ : 0 ≤ E₂)
    (honeLower : ∀ k ∈ powIndices J,
      V * X - E₁ ≤ ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ))
    (honeUpper : ∀ k ∈ powIndices J,
      ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) ≤ V * X + E₁)
    (htwoUpper : ∀ k ∈ powIndices J, ∀ l ∈ powIndices J, k ≠ l →
      ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) ≤
        V ^ 2 * X * σ k l + E₂)
    (hsingular : offDiagonalSum (powIndices J) σ ≤
      (1 + η) * (J : ℝ) ^ 2)
    (hfirstError : (J : ℝ) * E₁ ≤ η * ((J : ℝ) * V) * X)
    (hsecondError : (J : ℝ) * E₁ + (J : ℝ) ^ 2 * E₂ ≤
      η * ((J : ℝ) * V) ^ 2 * X) :
    ((1 - η) * ((J : ℝ) * V) * X ≤
        ∑ a ∈ dyadicInterval X, (roughCount z Y J a : ℝ)) ∧
      ((∑ a ∈ dyadicInterval X, (roughCount z Y J a : ℝ) ^ 2) ≤
        (1 + 2 * η) * ((J : ℝ) * V) ^ 2 * X +
          ((J : ℝ) * V) * X) := by
  classical
  let K := powIndices J
  have hKcard : (K.card : ℝ) = J := by simp [K]
  have hfirstRaw :
      (J : ℝ) * (V * X) - (J : ℝ) * E₁ ≤
        ∑ k ∈ K, ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) := by
    simpa only [hKcard] using
      card_mul_sub_error_le_sum_of_forall K
        (fun k => ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ))
        (fun k hk => honeLower k (by simpa [K] using hk))
  have hfirst : (1 - η) * ((J : ℝ) * V) * X ≤
      ∑ k ∈ K, ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) := by
    nlinarith
  have hdiag :
      (∑ k ∈ K, ((siftedShiftCandidates {2 ^ k, 2 ^ k} X z Y).card : ℝ)) ≤
        ((J : ℝ) * V) * X + (J : ℝ) * E₁ := by
    have hdiag' :
        (∑ k ∈ K, ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ)) ≤
          (J : ℝ) * (V * X) + (J : ℝ) * E₁ := by
      simpa only [hKcard] using
        sum_le_card_mul_add_error_of_forall K
          (fun k => ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ))
          (fun k hk => honeUpper k (by simpa [K] using hk))
    calc
      (∑ k ∈ K,
          ((siftedShiftCandidates {2 ^ k, 2 ^ k} X z Y).card : ℝ)) =
          ∑ k ∈ K,
            ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        congr 2
        ext s
        simp
      _ ≤ (J : ℝ) * (V * X) + (J : ℝ) * E₁ := hdiag'
      _ = ((J : ℝ) * V) * X + (J : ℝ) * E₁ := by ring
  let pairCard : ℕ → ℕ → ℝ := fun k l =>
    ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ)
  have hoff : offDiagonalSum K pairCard ≤
      (V ^ 2 * X) * offDiagonalSum K σ + (J : ℝ) ^ 2 * E₂ := by
    simpa only [hKcard] using
      offDiagonalSum_le_of_forall K pairCard σ hE₂
        (fun k hk l hl hkl => htwoUpper k (by simpa [K] using hk)
          l (by simpa [K] using hl) hkl)
  have hmainNonneg : 0 ≤ V ^ 2 * (X : ℝ) :=
    mul_nonneg (sq_nonneg V) (Nat.cast_nonneg X)
  have hoff' : offDiagonalSum K pairCard ≤
      (1 + η) * ((J : ℝ) * V) ^ 2 * X + (J : ℝ) ^ 2 * E₂ := by
    calc
      offDiagonalSum K pairCard ≤
          (V ^ 2 * X) * offDiagonalSum K σ + (J : ℝ) ^ 2 * E₂ := hoff
      _ ≤ (V ^ 2 * X) * ((1 + η) * (J : ℝ) ^ 2) +
          (J : ℝ) ^ 2 * E₂ := by
        gcongr
      _ = (1 + η) * ((J : ℝ) * V) ^ 2 * X +
          (J : ℝ) ^ 2 * E₂ := by ring
  constructor
  · have hid :
        (∑ a ∈ dyadicInterval X, (roughCount z Y J a : ℝ)) =
          ∑ k ∈ powIndices J,
            ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) := by
      exact_mod_cast sum_roughCount_eq_sum_card_siftedShiftCandidates z Y J X
    rw [hid]
    simpa only [K] using hfirst
  · have hid :
        (∑ a ∈ dyadicInterval X, (roughCount z Y J a : ℝ) ^ 2) =
          ∑ k ∈ powIndices J, ∑ l ∈ powIndices J,
            ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) := by
      exact_mod_cast sum_roughCount_sq_eq_sum_card_siftedShiftCandidates z Y J X
    rw [hid]
    have hsplit := sum_sum_eq_diagonal_add_offDiagonal K pairCard
    have htotal :
        (∑ k ∈ K, ∑ l ∈ K, pairCard k l) ≤
          (((J : ℝ) * V) * X + (J : ℝ) * E₁) +
            ((1 + η) * ((J : ℝ) * V) ^ 2 * X + (J : ℝ) ^ 2 * E₂) := by
      rw [hsplit]
      exact add_le_add hdiag hoff'
    change (∑ k ∈ K, ∑ l ∈ K, pairCard k l) ≤ _
    nlinarith

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/ScaleErrors.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Exponential absorption of interval-sieve errors

The one- and two-shift endpoint errors are polynomial in the logarithmic
number of shifts and at most quadratic in the divisor level.  These elementary
integer estimates make their decay against the shell length explicit.
-/

/-- A deliberately coarse polynomial-versus-exponential estimate. -/
theorem eight_mul_add_seven_sq_le_two_pow {q : ℕ} (hq : 24 ≤ q) :
    (8 * q + 7) ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
      have hstep : (8 * (q + 1) + 7) ^ 2 ≤ 2 * (8 * q + 7) ^ 2 := by
        nlinarith
      calc
        (8 * (q + 1) + 7) ^ 2 ≤ 2 * (8 * q + 7) ^ 2 := hstep
        _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (q + 1) := by rw [pow_succ]; ring

/-- Once `J ≥ 192`, its square is absorbed by `2^(J/8)`. -/
theorem sq_le_two_pow_div_eight {J : ℕ} (hJ : 192 ≤ J) :
    J ^ 2 ≤ 2 ^ (J / 8) := by
  let q := J / 8
  have hq : 24 ≤ q := by
    dsimp [q]
    omega
  have hJq : J ≤ 8 * q + 7 := by
    dsimp [q]
    omega
  exact (Nat.pow_le_pow_left hJq 2).trans
    (eight_mul_add_seven_sq_le_two_pow hq)

/-- After multiplying by an arbitrary fixed power `2^N`, the total pair
endpoint error still lies below the dyadic shell scale. -/
theorem pow_mul_sq_mul_distributionLevel_sq_le
    {N J : ℕ} (hJlarge : 192 ≤ J) (hJN : 8 * N ≤ J) :
    2 ^ N * (J ^ 2 * distributionLevel J ^ 2) ≤ 2 ^ J := by
  have hpoly := sq_le_two_pow_div_eight hJlarge
  have hlevel := distributionLevel_sq_le J
  have hexp : N + J / 8 + J / 2 ≤ J := by omega
  calc
    2 ^ N * (J ^ 2 * distributionLevel J ^ 2) ≤
        2 ^ N * (2 ^ (J / 8) * 2 ^ (J / 2)) := by
      gcongr
    _ = 2 ^ (N + J / 8 + J / 2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hexp

/-- The same explicit error bound relative to an arbitrary shell endpoint
whose preceding dyadic scale is `2^J`. -/
theorem pow_mul_sq_mul_distributionLevel_sq_le_scale
    {N J X : ℕ} (hJlarge : 192 ≤ J) (hJN : 8 * N ≤ J)
    (hscale : 2 ^ J ≤ X) :
    2 ^ N * (J ^ 2 * distributionLevel J ^ 2) ≤ X :=
  (pow_mul_sq_mul_distributionLevel_sq_le hJlarge hJN).trans hscale

/-- The logarithmic scale tends to infinity with the interval endpoint. -/
theorem tendsto_logIndex_atTop :
    Filter.Tendsto logIndex Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro J
  refine ⟨2 ^ J, ?_⟩
  intro X hX
  exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) hX

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffBlockTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

namespace RomanoffBlockTail

/-- The mass in a finite set carried by indices of order at most `X`. -/
def prefixMass (f : ℕ → ℝ) (order : ℕ → ℕ) (S : Finset ℕ) (X : ℕ) : ℝ :=
  ∑ q ∈ S with order q ≤ X, f q

/-- The indices in `S` whose order lies in the half-open `32`-adic block
`[32^j, 32^(j+1))`. -/
def orderBlock (order : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter fun q ↦ 32 ^ j ≤ order q ∧ order q < 32 ^ (j + 1)

/-- A `32`-adic block is contained in the prefix ending at the upper
endpoint of the block. -/
theorem sum_orderBlock_le_prefixMass
    {f : ℕ → ℝ} {order : ℕ → ℕ} (S : Finset ℕ) (j : ℕ)
    (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ orderBlock order S j, f q ≤
      prefixMass f order S (32 ^ (j + 1)) := by
  classical
  unfold orderBlock prefixMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.2.le⟩
  · intro q hq hnot
    exact hf q

/-- Replacing each denominator in one order block by the lower endpoint can
only increase the weighted sum. -/
theorem weighted_orderBlock_le_mass_div
    {f : ℕ → ℝ} {order : ℕ → ℕ} (S : Finset ℕ) (j : ℕ)
    (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ orderBlock order S j, f q / (order q : ℝ) ≤
      (∑ q ∈ orderBlock order S j, f q) / (32 : ℝ) ^ j := by
  classical
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q hq
  have hq' := (Finset.mem_filter.mp hq).2.1
  have hdenPos : (0 : ℝ) < order q := by
    exact_mod_cast (lt_of_lt_of_le (pow_pos (by norm_num : 0 < (32 : ℕ)) j) hq')
  have hbasePos : (0 : ℝ) < (32 : ℝ) ^ j := by positivity
  exact div_le_div_of_nonneg_left (hf q) hbasePos
    (by exact_mod_cast hq')

/-- The numerical fifth-power comparison used to avoid taking real fifth
roots. -/
theorem fifthMoment_numerical_bound (j : ℕ) :
    8 * ((32 : ℝ) ^ (j + 1)) ^ 4 ≤
      (32 * (16 : ℝ) ^ j) ^ 5 := by
  have hpowers : (((32 : ℝ) ^ j) ^ 4) = (((16 : ℝ) ^ j) ^ 5) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm j 4, Nat.mul_comm j 5,
      pow_mul, pow_mul]
    norm_num
  rw [pow_add, pow_one, mul_pow, mul_pow, hpowers]
  have hnonneg : 0 ≤ ((16 : ℝ) ^ j) ^ 5 := by positivity
  nlinarith

/-- A fifth-moment prefix bound implies the geometric weighted-block bound
`32 * 2^(-j)`.  The constant is deliberately not optimized. -/
theorem weighted_orderBlock_le_geometric
    {f : ℕ → ℝ} {order : ℕ → ℕ} (S : Finset ℕ) (j : ℕ)
    (hf : ∀ q, 0 ≤ f q)
    (hFifth :
      (prefixMass f order S (32 ^ (j + 1))) ^ 5 ≤
        8 * ((32 : ℝ) ^ (j + 1)) ^ 4) :
    ∑ q ∈ orderBlock order S j, f q / (order q : ℝ) ≤
      32 * (1 / 2 : ℝ) ^ j := by
  have hprefix : prefixMass f order S (32 ^ (j + 1)) ≤
      32 * (16 : ℝ) ^ j := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity)
    exact hFifth.trans (fifthMoment_numerical_bound j)
  calc
    ∑ q ∈ orderBlock order S j, f q / (order q : ℝ) ≤
        (∑ q ∈ orderBlock order S j, f q) / (32 : ℝ) ^ j :=
      weighted_orderBlock_le_mass_div S j hf
    _ ≤ prefixMass f order S (32 ^ (j + 1)) / (32 : ℝ) ^ j := by
      gcongr
      exact sum_orderBlock_le_prefixMass S j hf
    _ ≤ (32 * (16 : ℝ) ^ j) / (32 : ℝ) ^ j := by
      gcongr
    _ = 32 * (1 / 2 : ℝ) ^ j := by
      rw [mul_div_assoc, ← div_pow]
      norm_num

/-- A uniform fifth-moment estimate supplies the geometric bound for every
`32`-adic order block. -/
theorem weighted_orderBlock_le_geometric_of_all_prefixes
    {f : ℕ → ℝ} {order : ℕ → ℕ} (S : Finset ℕ)
    (hf : ∀ q, 0 ≤ f q)
    (hFifth : ∀ X : ℕ,
      (prefixMass f order S X) ^ 5 ≤ 8 * (X : ℝ) ^ 4) (j : ℕ) :
    ∑ q ∈ orderBlock order S j, f q / (order q : ℝ) ≤
      32 * (1 / 2 : ℝ) ^ j := by
  apply weighted_orderBlock_le_geometric S j hf
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hFifth (32 ^ (j + 1))

/-- For a positive order, membership in the `j`th block is equivalent to
having base-`32` logarithm equal to `j`. -/
theorem mem_orderBlock_iff_log_eq
    {order : ℕ → ℕ} {S : Finset ℕ} {q j : ℕ} (hq : 0 < order q) :
    q ∈ orderBlock order S j ↔
      q ∈ S ∧ Nat.log 32 (order q) = j := by
  classical
  simp only [orderBlock, Finset.mem_filter]
  constructor
  · rintro ⟨hqS, hlo, hhi⟩
    exact ⟨hqS, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi⟩
  · rintro ⟨hqS, hlog⟩
    subst j
    exact ⟨hqS, Nat.pow_log_le_self 32 hq.ne',
      Nat.lt_pow_succ_log_self (by norm_num) (order q)⟩

/-- The fifth-moment hypothesis gives a uniform bound for the weighted sum
over an arbitrary finite set.  Terms with zero mass are harmless; positivity
of `order` is needed only on the support of `f`. -/
theorem sum_weighted_le_64
    {f : ℕ → ℝ} {order : ℕ → ℕ}
    (hf : ∀ q, 0 ≤ f q)
    (horder : ∀ q, f q ≠ 0 → 0 < order q)
    (hFifth : ∀ (S : Finset ℕ) (X : ℕ),
      (prefixMass f order S X) ^ 5 ≤ 8 * (X : ℝ) ^ 4)
    (S : Finset ℕ) :
    ∑ q ∈ S, f q / (order q : ℝ) ≤ 64 := by
  classical
  let T := S.filter fun q ↦ f q ≠ 0
  let blockIndex := fun q ↦ Nat.log 32 (order q)
  have hsumT :
      ∑ q ∈ S, f q / (order q : ℝ) =
        ∑ q ∈ T, f q / (order q : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hqS hqT
    have hfq : f q = 0 := by
      by_contra hfq
      exact hqT (Finset.mem_filter.mpr ⟨hqS, hfq⟩)
    simp [hfq]
  have hmaps : ∀ q ∈ T, blockIndex q ∈ T.image blockIndex :=
    fun q hq ↦ Finset.mem_image_of_mem blockIndex hq
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun q ↦ f q / (order q : ℝ))
  have hblock (j : ℕ) :
      T.filter (fun q ↦ blockIndex q = j) = orderBlock order T j := by
    ext q
    by_cases hqT : q ∈ T
    · have hfq : f q ≠ 0 := (Finset.mem_filter.mp hqT).2
      rw [mem_orderBlock_iff_log_eq (horder q hfq)]
      simp only [Finset.mem_filter, hqT, true_and]
      rfl
    · simp [orderBlock, hqT]
  have hgeomSummable : Summable (fun j : ℕ ↦ 32 * (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two.mul_left 32
  calc
    ∑ q ∈ S, f q / (order q : ℝ) =
        ∑ q ∈ T, f q / (order q : ℝ) := hsumT
    _ = ∑ j ∈ T.image blockIndex,
        (∑ q ∈ orderBlock order T j, f q / (order q : ℝ)) := by
      rw [← hfiber]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hblock]
    _ ≤ ∑ j ∈ T.image blockIndex, 32 * (1 / 2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact weighted_orderBlock_le_geometric_of_all_prefixes T hf (hFifth T) j
    _ ≤ ∑' j : ℕ, 32 * (1 / 2 : ℝ) ^ j := by
      exact hgeomSummable.sum_le_tsum _ (fun j hj ↦ by positivity)
    _ = 64 := by
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num

/-- Abstract Romanoff block summability criterion.  No finiteness assumption
on order fibers is needed: the moment bound is required uniformly for every
finite set, exactly as in `summable_of_sum_le`. -/
theorem summable_weighted_of_fifthMoment
    {f : ℕ → ℝ} {order : ℕ → ℕ}
    (hf : ∀ q, 0 ≤ f q)
    (horder : ∀ q, f q ≠ 0 → 0 < order q)
    (hFifth : ∀ (S : Finset ℕ) (X : ℕ),
      (prefixMass f order S X) ^ 5 ≤ 8 * (X : ℝ) ^ 4) :
    Summable (fun q ↦ f q / (order q : ℝ)) := by
  apply summable_of_sum_le (fun q ↦ div_nonneg (hf q) (by positivity))
  exact sum_weighted_le_64 hf horder hFifth

end RomanoffBlockTail

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffSeries.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# The order function in Romanoff's series

This file develops the elementary multiplicative-order interface used in the
Romanoff-series estimate for Erdős problem 851.  For an odd modulus `q`,
`twoOrder q` is the multiplicative order of `2` modulo `q`.
-/

section

/-- The multiplicative order of `2` modulo `q`.  The intended domain is the
odd positive moduli; keeping the definition total makes finite sums easier to
state. -/
noncomputable def twoOrder (q : ℕ) : ℕ := orderOf (2 : ZMod q)

/-- Two is a unit modulo every odd modulus. -/
theorem isUnit_two_zmod {q : ℕ} (hq : Odd q) : IsUnit (2 : ZMod q) := by
  exact (ZMod.isUnit_iff_coprime 2 q).2 hq.coprime_two_left

/-- The order of two modulo an odd modulus is positive. -/
theorem twoOrder_pos {q : ℕ} (hq : Odd q) : 0 < twoOrder q := by
  rw [twoOrder, orderOf_pos_iff]
  exact (isUnit_two_zmod hq).isOfFinOrder

/-- Divisibility by `2^h - 1` is exactly periodicity of the powers of two
modulo `q`. -/
theorem dvd_two_pow_sub_one_iff_pow_eq_one {q h : ℕ} :
    q ∣ 2 ^ h - 1 ↔ (2 : ZMod q) ^ h = 1 := by
  have hle : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
  constructor
  · intro hdvd
    have hmod : 2 ^ h ≡ 1 [MOD q] :=
      ((Nat.modEq_iff_dvd' hle).2 hdvd).symm
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (2 ^ h) 1 q).2 hmod
  · intro hpow
    have hmod : 2 ^ h ≡ 1 [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff (2 ^ h) 1 q).1
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hpow
    exact (Nat.modEq_iff_dvd' hle).1 hmod.symm

/-- The fundamental order/divisibility equivalence used to average the
singular factor. -/
theorem twoOrder_dvd_iff_dvd_two_pow_sub_one {q h : ℕ} :
    twoOrder q ∣ h ↔ q ∣ 2 ^ h - 1 := by
  rw [twoOrder, orderOf_dvd_iff_pow_eq_one,
    dvd_two_pow_sub_one_iff_pow_eq_one]

/-- An odd modulus is strictly smaller than `2` raised to the order of `2`
modulo that modulus. -/
theorem lt_two_pow_twoOrder {q : ℕ} (hq : Odd q) :
    q < 2 ^ twoOrder q := by
  have hord : 0 < twoOrder q := twoOrder_pos hq
  have hdvd : q ∣ 2 ^ twoOrder q - 1 :=
    twoOrder_dvd_iff_dvd_two_pow_sub_one.mp (dvd_refl _)
  have hpow : 1 < 2 ^ twoOrder q :=
    one_lt_pow₀ (by norm_num : (1 : ℕ) < 2) hord.ne'
  have hsub : 0 < 2 ^ twoOrder q - 1 := Nat.sub_pos_iff_lt.mpr hpow
  have hle : q ≤ 2 ^ twoOrder q - 1 := Nat.le_of_dvd hsub hdvd
  omega

/-- The moduli occurring in Romanoff's Euler-product expansion are odd and
squarefree. -/
def IsRomanoffModulus (q : ℕ) : Prop := Squarefree q ∧ Odd q

noncomputable local instance instDecidableIsRomanoffModulus (q : ℕ) :
    Decidable (IsRomanoffModulus q) := Classical.propDecidable _

/-- The unweighted coefficient in the Romanoff series.  It is extended by
zero away from odd squarefree moduli. -/
noncomputable def romanoffCoeff (q : ℕ) : ℝ :=
  if IsRomanoffModulus q then 1 / (q.totient : ℝ) else 0

/-- The summand in the Romanoff series. -/
noncomputable def romanoffTerm (q : ℕ) : ℝ :=
  romanoffCoeff q / (twoOrder q : ℝ)

theorem romanoffCoeff_nonneg (q : ℕ) : 0 ≤ romanoffCoeff q := by
  unfold romanoffCoeff
  split_ifs
  · positivity
  · exact le_rfl

theorem romanoffTerm_nonneg (q : ℕ) : 0 ≤ romanoffTerm q := by
  exact div_nonneg (romanoffCoeff_nonneg q) (by positivity)

theorem romanoffCoeff_eq_zero_of_not_modulus {q : ℕ}
    (hq : ¬ IsRomanoffModulus q) : romanoffCoeff q = 0 := by
  simp [romanoffCoeff, hq]

theorem romanoffCoeff_eq_inv_totient {q : ℕ}
    (hq : IsRomanoffModulus q) :
    romanoffCoeff q = 1 / (q.totient : ℝ) := by
  simp [romanoffCoeff, hq]

theorem romanoffTerm_eq_inv_mul {q : ℕ}
    (hq : IsRomanoffModulus q) :
    romanoffTerm q = 1 / ((q.totient : ℝ) * (twoOrder q : ℝ)) := by
  rw [romanoffTerm, romanoffCoeff_eq_inv_totient hq]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Odd moduli of order at most `X` form an explicitly finite set. -/
noncomputable def romanoffModuliUpToOrder (X : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ X)).filter fun q ↦
    IsRomanoffModulus q ∧ twoOrder q ≤ X

theorem mem_romanoffModuliUpToOrder_iff {X q : ℕ} :
    q ∈ romanoffModuliUpToOrder X ↔
      IsRomanoffModulus q ∧ twoOrder q ≤ X := by
  simp only [romanoffModuliUpToOrder, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have hlt : q < 2 ^ twoOrder q := lt_two_pow_twoOrder h.1.2
    have hpow : 2 ^ twoOrder q ≤ 2 ^ X := Nat.pow_le_pow_right (by omega) h.2
    exact ⟨hlt.trans_le hpow, h⟩

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffEulerBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# A divisor Euler-product bound for Erdős problem 851

An odd squarefree divisor of a positive integer `D` is determined by a subset
of `D.primeFactors`.  Euler's product formula therefore bounds the sum of the
reciprocals of the totients of any finite collection of such divisors by the
full Euler product over `D.primeFactors`.
-/

private theorem totient_eq_primeFactors_sub_one_prod {q : ℕ}
    (hq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,
    Nat.prod_primeFactors_of_squarefree hq]
  rw [Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]

private theorem inv_totient_eq_primeFactors_prod {q : ℕ}
    (hq : Squarefree q) :
    1 / (q.totient : ℝ) =
      ∏ p ∈ q.primeFactors, (1 / ((p : ℝ) - 1)) := by
  rw [totient_eq_primeFactors_sub_one_prod hq, Nat.cast_prod]
  rw [one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
  simp only [Nat.cast_one, one_div]

/-- If every member of `S` is an odd squarefree divisor of the positive
integer `D`, then the reciprocal-totient sum over `S` is at most the complete
Euler product over the prime factors of `D`.

The oddness hypothesis records the application to Romanoff's series.  The
finite combinatorial estimate itself only uses squarefreeness and divisibility.
-/
theorem sum_inv_totient_le_primeFactors_product {D : ℕ} (hD : 0 < D)
    (S : Finset ℕ)
    (hS : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ q ∣ D) :
    (∑ q ∈ S, 1 / (q.totient : ℝ)) ≤
      ∏ p ∈ D.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  let weight : Finset ℕ → ℝ := fun t ↦
    ∏ p ∈ t, (1 / ((p : ℝ) - 1))
  have hinj : Set.InjOn Nat.primeFactors S := by
    intro q hq r hr hqr
    rw [← Nat.prod_primeFactors_of_squarefree (hS q hq).2.1,
      ← Nat.prod_primeFactors_of_squarefree (hS r hr).2.1, hqr]
  have hsub : S.image Nat.primeFactors ⊆ D.primeFactors.powerset := by
    intro t ht
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (hS q hqS).2.2 hD.ne'
  have hweight_nonneg : ∀ t ∈ D.primeFactors.powerset, 0 ≤ weight t := by
    intro t ht
    apply Finset.prod_nonneg
    intro p hp
    have hpD : p ∈ D.primeFactors := (Finset.mem_powerset.mp ht) hp
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hpD).one_lt
    positivity
  calc
    (∑ q ∈ S, 1 / (q.totient : ℝ)) =
        ∑ t ∈ S.image Nat.primeFactors, weight t := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro q hq
      exact inv_totient_eq_primeFactors_prod (hS q hq).2.1
    _ ≤ ∑ t ∈ D.primeFactors.powerset, weight t := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun t ht _htImage ↦ hweight_nonneg t ht)
    _ = ∏ p ∈ D.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      simpa only [weight] using
        (Finset.prod_one_add (R := ℝ) D.primeFactors
          (f := fun p : ℕ ↦ 1 / ((p : ℝ) - 1))).symm
    _ = ∏ p ∈ D.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp1 : (1 : ℝ) < p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have hne : (p : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
      calc
        1 + 1 / ((p : ℝ) - 1) =
            ((p : ℝ) - 1) / ((p : ℝ) - 1) +
              1 / ((p : ℝ) - 1) := by rw [div_self hne]
        _ = (((p : ℝ) - 1) + 1) / ((p : ℝ) - 1) := by
          rw [add_div]
        _ = (p : ℝ) / ((p : ℝ) - 1) := by
          rw [sub_add_cancel]

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffProductBound.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# A finite Euler-product bound for Erdős problem 851

We prove the elementary estimate

`(∏ p ∈ P, p / (p - 1)) ^ 5 ≤ 8 * |P| ^ 2`

for every nonempty finite set of odd primes.  The proof inducts on the largest
prime.  Its only counting input is an injection that compresses the odd primes
below `a` into `Finset.range (a / 3)`.
-/

open _root_.Finset
/-- Compress the exceptional prime `3` to zero and every other odd prime to
its block of three consecutive natural numbers. -/
private def primeCompress (q : ℕ) : ℕ := if q = 3 then 0 else q / 3

private lemma primeCompress_injOn (P : Finset ℕ)
    (hprime : ∀ q ∈ P, q.Prime) (hne2 : ∀ q ∈ P, q ≠ 2) :
    Set.InjOn primeCompress P := by
  intro q hq r hr heq
  have hqp := hprime q hq
  have hrp := hprime r hr
  have hq2 := hne2 q hq
  have hr2 := hne2 r hr
  by_cases hq3 : q = 3
  · subst q
    by_cases hr3 : r = 3
    · exact hr3.symm
    · simp [primeCompress, hr3] at heq
      have hr2le := hrp.two_le
      have hrge : 3 ≤ r := by omega
      omega
  · by_cases hr3 : r = 3
    · subst r
      simp [primeCompress, hq3] at heq
      have hq2le := hqp.two_le
      have hqge : 3 ≤ q := by omega
      omega
    · have hqodd := hqp.odd_of_ne_two hq2
      have hrodd := hrp.odd_of_ne_two hr2
      obtain ⟨uq, huq⟩ := hqodd
      obtain ⟨ur, hur⟩ := hrodd
      have hqmod : q % 3 ≠ 0 := by
        intro hz
        have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
        rcases (Nat.dvd_prime hqp).mp hdvd with h31 | h3q
        · omega
        · exact hq3 h3q.symm
      have hrmod : r % 3 ≠ 0 := by
        intro hz
        have hdvd : 3 ∣ r := Nat.dvd_of_mod_eq_zero hz
        rcases (Nat.dvd_prime hrp).mp hdvd with h31 | h3r
        · omega
        · exact hr3 h3r.symm
      simp [primeCompress, hq3, hr3] at heq
      omega

private lemma primeCompress_lt_div_of_lt {q a : ℕ}
    (hqp : q.Prime) (hq2 : q ≠ 2) (hap : a.Prime) (ha2 : a ≠ 2)
    (hqa : q < a) : primeCompress q < a / 3 := by
  by_cases hq3 : q = 3
  · subst q
    have ha2le := hap.two_le
    simp [primeCompress]
    omega
  · have hq2le := hqp.two_le
    have hq3le : 3 ≤ q := by omega
    have ha3 : a ≠ 3 := by omega
    have hqodd := hqp.odd_of_ne_two hq2
    have haodd := hap.odd_of_ne_two ha2
    obtain ⟨uq, huq⟩ := hqodd
    obtain ⟨ua, hua⟩ := haodd
    have hqmod : q % 3 ≠ 0 := by
      intro hz
      have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hqp).mp hdvd with h31 | h3q
      · omega
      · exact hq3 h3q.symm
    have hamod : a % 3 ≠ 0 := by
      intro hz
      have hdvd : 3 ∣ a := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hap).mp hdvd with h31 | h3a
      · omega
      · exact ha3 h3a.symm
    simp [primeCompress, hq3]
    omega

/-- If `a` is an odd prime strictly larger than every odd prime in the
nonempty set `s`, then `a` is strictly larger than `3 * s.card`. -/
private lemma three_mul_card_lt_max_insert
    (a : ℕ) (s : Finset ℕ) (hlt : ∀ q ∈ s, q < a)
    (ha : a.Prime) (ha2 : a ≠ 2)
    (hsprime : ∀ q ∈ s, q.Prime) (hs2 : ∀ q ∈ s, q ≠ 2)
    (hsne : s.Nonempty) : 3 * s.card < a := by
  have himage : image primeCompress s ⊆ range (a / 3) := by
    rw [image_subset_iff]
    intro q hq
    simp only [mem_range]
    exact primeCompress_lt_div_of_lt (hsprime q hq) (hs2 q hq) ha ha2 (hlt q hq)
  have hcardimage : (image primeCompress s).card = s.card :=
    card_image_iff.mpr (primeCompress_injOn s hsprime hs2)
  have hcard : s.card ≤ a / 3 := by
    rw [← hcardimage]
    exact (card_le_card himage).trans_eq (card_range _)
  have hweak : 3 * s.card ≤ a := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mp hcard
    omega
  by_contra hnlt
  have heq : 3 * s.card = a := by omega
  have h3dvd : 3 ∣ a := by
    use s.card
    omega
  have ha3 : a = 3 := by
    rcases (Nat.dvd_prime ha).mp h3dvd with h31 | h3a
    · omega
    · exact h3a.symm
  obtain ⟨q, hq⟩ := hsne
  have hq2le := (hsprime q hq).two_le
  have hq2 := hs2 q hq
  have hq3le : 3 ≤ q := by omega
  have hqa := hlt q hq
  omega

private lemma model_ratio_pow_five (x : ℝ) (hx : 2 ≤ x) :
    (((3 * x + 1) / (3 * x)) ^ 5) * x ^ 2 ≤ (x + 1) ^ 2 := by
  have hden : 0 < (3 * x) ^ 5 := by positivity
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hden]
  have hy : 0 ≤ x - 2 := by linarith
  have hpoly :
      0 ≤ 81 * (x - 2) ^ 6 + 945 * (x - 2) ^ 5 +
          4500 * (x - 2) ^ 4 + 11145 * (x - 2) ^ 3 +
          15029 * (x - 2) ^ 2 + 10328 * (x - 2) + 2756 := by
    positivity
  calc
    (3 * x + 1) ^ 5 * x ^ 2 ≤
        (3 * x) ^ 5 * (x + 1) ^ 2 := by
      nlinarith [hpoly]
    _ = (x + 1) ^ 2 * (3 * x) ^ 5 := by ring

private lemma prime_ratio_step (a m : ℕ) (ha : a.Prime) (ha2 : a ≠ 2)
    (hm : 0 < m) (hmax : 3 * m < a) :
    (((a : ℝ) / (a - 1)) ^ 5) * (8 * (m : ℝ) ^ 2) ≤
      8 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
  by_cases hm1 : m = 1
  · subst m
    have haodd := ha.odd_of_ne_two ha2
    obtain ⟨u, hu⟩ := haodd
    have ha5 : 5 ≤ a := by omega
    have haR : (5 : ℝ) ≤ a := by exact_mod_cast ha5
    have hden : (0 : ℝ) < a - 1 := by
      nlinarith
    have hratio : (a : ℝ) / (a - 1) ≤ (5 : ℝ) / 4 := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hnonneg : 0 ≤ (a : ℝ) / (a - 1) := by positivity
    have hp := pow_le_pow_left₀ hnonneg hratio 5
    norm_num at hp ⊢
    nlinarith
  · have hm2 : 2 ≤ m := by omega
    have hma : 3 * m + 1 ≤ a := by omega
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hmaR : (3 * (m : ℝ) + 1) ≤ a := by exact_mod_cast hma
    have hdena : (0 : ℝ) < a - 1 := by
      nlinarith
    have hdenm : (0 : ℝ) < 3 * m := by positivity
    have hratio : (a : ℝ) / (a - 1) ≤
        (3 * (m : ℝ) + 1) / (3 * m) := by
      rw [div_le_div_iff₀ hdena hdenm]
      nlinarith
    have hnonneg : 0 ≤ (a : ℝ) / (a - 1) := by positivity
    have hp := pow_le_pow_left₀ hnonneg hratio 5
    have hmodel := model_ratio_pow_five (m : ℝ) hmR
    calc
      ((a : ℝ) / (a - 1)) ^ 5 * (8 * (m : ℝ) ^ 2) ≤
          ((3 * (m : ℝ) + 1) / (3 * m)) ^ 5 *
            (8 * (m : ℝ) ^ 2) := by gcongr
      _ ≤ 8 * ((m : ℝ) + 1) ^ 2 := by nlinarith
      _ = 8 * ((m + 1 : ℕ) : ℝ) ^ 2 := by norm_num

private theorem oddPrimeProduct_fifth_le_ne_two (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hne2 : ∀ p ∈ P, p ≠ 2)
    (hPne : P.Nonempty) :
    (∏ p ∈ P, (p : ℝ) / (p - 1)) ^ 5 ≤ 8 * (P.card : ℝ) ^ 2 := by
  induction P using Finset.induction_on_max with
  | empty => simp at hPne
  | @insert a s hlt ih =>
      have has : a ∉ s := by
        intro haS
        exact Nat.lt_irrefl a (hlt a haS)
      have ha := hprime a (mem_insert_self a s)
      have ha2 := hne2 a (mem_insert_self a s)
      have hsprime : ∀ q ∈ s, q.Prime := by
        intro q hq
        exact hprime q (mem_insert_of_mem hq)
      have hs2 : ∀ q ∈ s, q ≠ 2 := by
        intro q hq
        exact hne2 q (mem_insert_of_mem hq)
      by_cases hsne : s.Nonempty
      · have hih := ih hsprime hs2 hsne
        have hmax := three_mul_card_lt_max_insert a s hlt ha ha2 hsprime hs2 hsne
        have hstep := prime_ratio_step a s.card ha ha2 (card_pos.mpr hsne) hmax
        have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha.two_le
        have hafac_nonneg : 0 ≤ (a : ℝ) / (a - 1) := by
          exact div_nonneg (by positivity) (by linarith)
        rw [prod_insert has, card_insert_of_notMem has]
        calc
          (((a : ℝ) / (a - 1)) *
              ∏ p ∈ s, (p : ℝ) / (p - 1)) ^ 5 =
              ((a : ℝ) / (a - 1)) ^ 5 *
                (∏ p ∈ s, (p : ℝ) / (p - 1)) ^ 5 := by ring
          _ ≤ ((a : ℝ) / (a - 1)) ^ 5 *
                (8 * (s.card : ℝ) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hih (pow_nonneg hafac_nonneg 5)
          _ ≤ 8 * ((s.card + 1 : ℕ) : ℝ) ^ 2 := hstep
      · have hs0 : s = ∅ := not_nonempty_iff_eq_empty.mp hsne
        subst s
        have ha2le := ha.two_le
        have ha3 : 3 ≤ a := by omega
        have ha3R : (3 : ℝ) ≤ a := by exact_mod_cast ha3
        have hden : (0 : ℝ) < a - 1 := by
          nlinarith
        have hratio : (a : ℝ) / (a - 1) ≤ (3 : ℝ) / 2 := by
          rw [div_le_iff₀ hden]
          nlinarith
        have hnonneg : 0 ≤ (a : ℝ) / (a - 1) := by positivity
        have hp := pow_le_pow_left₀ hnonneg hratio 5
        have hfinal := hp.trans (by norm_num : ((3 : ℝ) / 2) ^ 5 ≤ 8)
        simpa using hfinal

/-- The finite product estimate underlying the elementary proof of convergence
of Romanoff's series. -/
theorem oddPrimeProduct_fifth_le (P : Finset ℕ) (hPne : P.Nonempty)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) ^ 5 ≤ 8 * (P.card : ℝ) ^ 2 := by
  apply oddPrimeProduct_fifth_le_ne_two P (fun p hp ↦ (hP p hp).1)
  · intro p hp hp2
    obtain ⟨k, hk⟩ := (hP p hp).2
    omega
  · exact hPne

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffPartialSum.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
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

section

noncomputable local instance instDecidableIsRomanoffModulusPartial (q : ℕ) :
    Decidable (IsRomanoffModulus q) := Classical.propDecidable _

/-- The product which contains every odd modulus whose order of two is at
most `X`. -/
def romanoffOrderProduct (X : ℕ) : ℕ :=
  ∏ r ∈ Finset.Icc 1 X, (2 ^ r - 1)

/-- Every factor occurring in `romanoffOrderProduct` is positive. -/
theorem romanoffOrderProduct_pos (X : ℕ) :
    0 < romanoffOrderProduct X := by
  unfold romanoffOrderProduct
  apply Finset.prod_pos
  intro r hr
  have hr1 : 0 < r := by
    have := (Finset.mem_Icc.mp hr).1
    omega
  exact Nat.sub_pos_iff_lt.mpr
    (one_lt_pow₀ (by norm_num : 1 < (2 : ℕ)) hr1.ne')

/-- An odd modulus of order at most `X` divides the universal product
`romanoffOrderProduct X`.  Squarefreeness is deliberately not needed here. -/
theorem dvd_romanoffOrderProduct_of_twoOrder_le {q X : ℕ}
    (hq : Odd q) (hord : twoOrder q ≤ X) :
    q ∣ romanoffOrderProduct X := by
  have hordPos : 0 < twoOrder q := twoOrder_pos hq
  have hmem : twoOrder q ∈ Finset.Icc 1 X := by
    exact Finset.mem_Icc.mpr ⟨hordPos, hord⟩
  have hfactor : q ∣ 2 ^ twoOrder q - 1 :=
    twoOrder_dvd_iff_dvd_two_pow_sub_one.mp (dvd_refl _)
  exact hfactor.trans (Finset.dvd_prod_of_mem
    (fun r : ℕ ↦ 2 ^ r - 1) hmem)

/-- The exponents in the definition of `romanoffOrderProduct` have total at
most `X²`.  The deliberately coarse square bound is convenient downstream. -/
theorem sum_Icc_one_le_sq (X : ℕ) :
    (∑ r ∈ Finset.Icc 1 X, r) ≤ X ^ 2 := by
  calc
    (∑ r ∈ Finset.Icc 1 X, r) ≤
        ∑ _r ∈ Finset.Icc 1 X, X := by
      apply Finset.sum_le_sum
      intro r hr
      exact (Finset.mem_Icc.mp hr).2
    _ = (Finset.Icc 1 X).card * X := by simp
    _ ≤ X * X := by
      gcongr
      simp
    _ = X ^ 2 := by simp [pow_two]

/-- The universal product is at most `2^(X²)`. -/
theorem romanoffOrderProduct_le_two_pow_sq (X : ℕ) :
    romanoffOrderProduct X ≤ 2 ^ (X ^ 2) := by
  calc
    romanoffOrderProduct X =
        ∏ r ∈ Finset.Icc 1 X, (2 ^ r - 1) := rfl
    _ ≤ ∏ r ∈ Finset.Icc 1 X, 2 ^ r := by
      gcongr with r hr
      exact Nat.sub_le _ _
    _ = 2 ^ (∑ r ∈ Finset.Icc 1 X, r) := by
      exact Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ (X ^ 2) := by
      exact Nat.pow_le_pow_right (by norm_num) (sum_Icc_one_le_sq X)

/-- A positive integer has at least `2^ω(n)` elements in the product of
its distinct prime factors. -/
theorem two_pow_primeFactors_card_le {n : ℕ} (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n := by
  calc
    2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
      apply Finset.pow_card_le_prod
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- The universal product has only polynomially many distinct prime
divisors. -/
theorem romanoffOrderProduct_primeFactors_card_le_sq (X : ℕ) :
    (romanoffOrderProduct X).primeFactors.card ≤ X ^ 2 := by
  apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2 : ℕ))).mp
  exact (two_pow_primeFactors_card_le (romanoffOrderProduct_pos X)).trans
    (romanoffOrderProduct_le_two_pow_sq X)

/-- The universal order product is odd. -/
theorem romanoffOrderProduct_odd (X : ℕ) : Odd (romanoffOrderProduct X) := by
  unfold romanoffOrderProduct
  apply Finset.prod_induction (fun r : ℕ ↦ 2 ^ r - 1) Odd
  · intro a b ha hb
    exact ha.mul hb
  · exact odd_one
  · intro r hr
    have hrPos : 0 < r := by
      have := (Finset.mem_Icc.mp hr).1
      omega
    have heven : Even (2 ^ r) := even_two.pow_of_ne_zero hrPos.ne'
    exact Nat.Even.sub_odd (Nat.one_le_pow _ _ (by norm_num)) heven odd_one

/-- When the universal product has a prime divisor, the elementary finite
Euler-product estimate is controlled by `X⁴`.  The empty-prime-factor edge
case is kept separate because its Euler product equals one. -/
theorem romanoffOrderProduct_eulerProduct_fifth_le_sq
    (X : ℕ) (hne : (romanoffOrderProduct X).primeFactors.Nonempty) :
    (∏ p ∈ (romanoffOrderProduct X).primeFactors,
        (p : ℝ) / ((p : ℝ) - 1)) ^ 5 ≤
      8 * (((X ^ 2 : ℕ) : ℝ) ^ 2) := by
  have hprimeOdd : ∀ p ∈ (romanoffOrderProduct X).primeFactors,
      p.Prime ∧ Odd p := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    apply Nat.not_even_iff_odd.mp
    intro hpEven
    have htwoP : 2 ∣ p := even_iff_two_dvd.mp hpEven
    have htwoD : 2 ∣ romanoffOrderProduct X :=
      htwoP.trans (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.not_even_iff_odd.mpr (romanoffOrderProduct_odd X))
      (even_iff_two_dvd.mpr htwoD)
  calc
    (∏ p ∈ (romanoffOrderProduct X).primeFactors,
        (p : ℝ) / ((p : ℝ) - 1)) ^ 5 ≤
        8 * (((romanoffOrderProduct X).primeFactors.card : ℕ) : ℝ) ^ 2 :=
      oddPrimeProduct_fifth_le _ hne hprimeOdd
    _ ≤ 8 * (((X ^ 2 : ℕ) : ℝ) ^ 2) := by
      gcongr
      exact_mod_cast romanoffOrderProduct_primeFactors_card_le_sq X

/-- Odd squarefree divisors of the universal product.  The divisor `1` is
retained, matching the totalized convention used by `romanoffCoeff`. -/
noncomputable def romanoffOrderDivisors (X : ℕ) : Finset ℕ :=
  by
    classical
    exact (romanoffOrderProduct X).divisors.filter fun q ↦
      IsRomanoffModulus q

/-- Every odd squarefree modulus of order at most `X` occurs in
`romanoffOrderDivisors X`. -/
theorem mem_romanoffOrderDivisors_of_twoOrder_le {q X : ℕ}
    (hq : IsRomanoffModulus q) (hord : twoOrder q ≤ X) :
    q ∈ romanoffOrderDivisors X := by
  classical
  unfold romanoffOrderDivisors
  rw [Finset.mem_filter]
  refine ⟨Nat.mem_divisors.mpr ⟨?_, (romanoffOrderProduct_pos X).ne'⟩,
    hq⟩
  exact dvd_romanoffOrderProduct_of_twoOrder_le hq.2 hord

/-- The order-bounded moduli used by `RomanoffSeries` are all divisors of the
single universal product. -/
theorem romanoffModuliUpToOrder_subset_orderDivisors (X : ℕ) :
    romanoffModuliUpToOrder X ⊆ romanoffOrderDivisors X := by
  intro q hq
  rw [mem_romanoffModuliUpToOrder_iff] at hq
  exact mem_romanoffOrderDivisors_of_twoOrder_le hq.1 hq.2

/-- Consequently the finite cumulative Romanoff coefficient is bounded by a
squarefree-divisor sum of one fixed integer. -/
theorem sum_romanoffCoeff_moduli_le_sum_orderDivisors (X : ℕ) :
    (∑ q ∈ romanoffModuliUpToOrder X, romanoffCoeff q) ≤
      ∑ q ∈ romanoffOrderDivisors X, 1 / (q.totient : ℝ) := by
  calc
    (∑ q ∈ romanoffModuliUpToOrder X, romanoffCoeff q) =
        ∑ q ∈ romanoffModuliUpToOrder X, 1 / (q.totient : ℝ) := by
      apply Finset.sum_congr rfl
      intro q hq
      apply romanoffCoeff_eq_inv_totient
      exact (mem_romanoffModuliUpToOrder_iff.mp hq).1
    _ ≤ ∑ q ∈ romanoffOrderDivisors X, 1 / (q.totient : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (romanoffModuliUpToOrder_subset_orderDivisors X)
      intro q hq _hqNot
      positivity

/-- The divisor sum in the cumulative Romanoff bound is at most the full
squarefree-divisor Euler product. -/
theorem sum_orderDivisors_inv_totient_le_product (X : ℕ) :
    (∑ q ∈ romanoffOrderDivisors X, 1 / (q.totient : ℝ)) ≤
      ∏ p ∈ (romanoffOrderProduct X).primeFactors,
        (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  apply sum_inv_totient_le_primeFactors_product
    (romanoffOrderProduct_pos X)
  intro q hq
  change q ∈ (romanoffOrderProduct X).divisors.filter IsRomanoffModulus at hq
  rw [Finset.mem_filter] at hq
  exact ⟨hq.2.2, hq.2.1, (Nat.mem_divisors.mp hq.1).1⟩

/-- Combined finite bound: every coefficient of order at most `X` is
controlled by the prime Euler product of `romanoffOrderProduct X`. -/
theorem sum_romanoffCoeff_moduli_le_product (X : ℕ) :
    (∑ q ∈ romanoffModuliUpToOrder X, romanoffCoeff q) ≤
      ∏ p ∈ (romanoffOrderProduct X).primeFactors,
        (p : ℝ) / ((p : ℝ) - 1) := by
  exact (sum_romanoffCoeff_moduli_le_sum_orderDivisors X).trans
    (sum_orderDivisors_inv_totient_le_product X)

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/RomanoffConvergence.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Convergence of Romanoff's series

This file combines the finite Euler-product estimate with the geometric
order-block argument.  The result is the summability, with a quantitative
order tail, of

`1 / (phi(q) * ord_q(2))`

over odd squarefree moduli.
-/

section

open RomanoffBlockTail

noncomputable local instance instDecidableIsRomanoffModulusConvergence (q : ℕ) :
    Decidable (IsRomanoffModulus q) := Classical.propDecidable _

private theorem prefixMass_romanoffCoeff_nonneg (S : Finset ℕ) (X : ℕ) :
    0 ≤ prefixMass romanoffCoeff twoOrder S X := by
  unfold prefixMass
  exact Finset.sum_nonneg fun q _ ↦ romanoffCoeff_nonneg q

/-- A finite prefix of the Romanoff coefficients is dominated by the full
order-product Euler product. -/
theorem prefixMass_romanoffCoeff_le_product (S : Finset ℕ) (X : ℕ) :
    prefixMass romanoffCoeff twoOrder S X ≤
      ∏ p ∈ (romanoffOrderProduct X).primeFactors,
        (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  let U := S.filter fun q ↦ twoOrder q ≤ X
  let T := U.filter IsRomanoffModulus
  have hsumUT :
      ∑ q ∈ U, romanoffCoeff q = ∑ q ∈ T, romanoffCoeff q := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hqU hqT
    apply romanoffCoeff_eq_zero_of_not_modulus
    intro hq
    exact hqT (Finset.mem_filter.mpr ⟨hqU, hq⟩)
  have hTsub : T ⊆ romanoffModuliUpToOrder X := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqU := Finset.mem_filter.mp hq'.1
    exact mem_romanoffModuliUpToOrder_iff.mpr ⟨hq'.2, hqU.2⟩
  calc
    prefixMass romanoffCoeff twoOrder S X =
        ∑ q ∈ U, romanoffCoeff q := by rfl
    _ = ∑ q ∈ T, romanoffCoeff q := hsumUT
    _ ≤ ∑ q ∈ romanoffModuliUpToOrder X, romanoffCoeff q := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hTsub
        (fun q _ _ ↦ romanoffCoeff_nonneg q)
    _ ≤ ∏ p ∈ (romanoffOrderProduct X).primeFactors,
          (p : ℝ) / ((p : ℝ) - 1) :=
      sum_romanoffCoeff_moduli_le_product X

/-- The cumulative Romanoff coefficient has the fifth-moment bound needed
for geometric order blocks. -/
theorem prefixMass_romanoffCoeff_fifth_le (S : Finset ℕ) (X : ℕ) :
    (prefixMass romanoffCoeff twoOrder S X) ^ 5 ≤
      8 * (X : ℝ) ^ 4 := by
  by_cases hX : X = 0
  · subst X
    have hzero : prefixMass romanoffCoeff twoOrder S 0 = 0 := by
      unfold prefixMass
      apply Finset.sum_eq_zero
      intro q hq
      have hord := (Finset.mem_filter.mp hq).2
      by_cases hmod : IsRomanoffModulus q
      · have hpos := twoOrder_pos hmod.2
        omega
      · exact romanoffCoeff_eq_zero_of_not_modulus hmod
    simp [hzero]
  have hXpos : 0 < X := Nat.pos_of_ne_zero hX
  let P := (romanoffOrderProduct X).primeFactors
  have hprefix := prefixMass_romanoffCoeff_le_product S X
  have hprefixNonneg := prefixMass_romanoffCoeff_nonneg S X
  by_cases hP : P.Nonempty
  · have hpow :
        (prefixMass romanoffCoeff twoOrder S X) ^ 5 ≤
          (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) ^ 5 :=
      pow_le_pow_left₀ hprefixNonneg hprefix 5
    calc
      (prefixMass romanoffCoeff twoOrder S X) ^ 5 ≤
          (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) ^ 5 := hpow
      _ ≤ 8 * (((X ^ 2 : ℕ) : ℝ) ^ 2) := by
        exact romanoffOrderProduct_eulerProduct_fifth_le_sq X hP
      _ = 8 * (X : ℝ) ^ 4 := by
        norm_num [Nat.cast_pow]
        ring
  · have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    have hprefixOne : prefixMass romanoffCoeff twoOrder S X ≤ 1 := by
      simpa [P, hPempty] using hprefix
    have hpow : (prefixMass romanoffCoeff twoOrder S X) ^ 5 ≤ (1 : ℝ) ^ 5 :=
      pow_le_pow_left₀ hprefixNonneg hprefixOne 5
    have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
    have hXpow : (1 : ℝ) ≤ (X : ℝ) ^ 4 := one_le_pow₀ hXR
    calc
      (prefixMass romanoffCoeff twoOrder S X) ^ 5 ≤ 1 := by simpa using hpow
      _ ≤ 8 * (X : ℝ) ^ 4 := by nlinarith

private theorem twoOrder_pos_of_romanoffCoeff_ne_zero (q : ℕ)
    (hq : romanoffCoeff q ≠ 0) : 0 < twoOrder q := by
  apply twoOrder_pos
  by_contra hodd
  have hmod : ¬ IsRomanoffModulus q := fun hm ↦ hodd hm.2
  exact hq (romanoffCoeff_eq_zero_of_not_modulus hmod)

/-- Romanoff's reciprocal-totient multiplicative-order series converges. -/
theorem summable_romanoffTerm : Summable romanoffTerm := by
  change Summable (fun q ↦ romanoffCoeff q / (twoOrder q : ℝ))
  exact summable_weighted_of_fifthMoment romanoffCoeff_nonneg
    twoOrder_pos_of_romanoffCoeff_ne_zero prefixMass_romanoffCoeff_fifth_le

end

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

/-- All products of subsets of the primes in `(z,y]`.  The empty subset
contributes `1`. -/
def singularPrimeProducts (z y : ℕ) : Finset ℕ :=
  (sievePrimes z y).powerset.image fun t ↦ ∏ p ∈ t, p

theorem mem_singularPrimeProducts {q z y : ℕ} :
    q ∈ singularPrimeProducts z y ↔
      ∃ t : Finset ℕ, t ⊆ sievePrimes z y ∧ (∏ p ∈ t, p) = q := by
  classical
  simp only [singularPrimeProducts, Finset.mem_image, Finset.mem_powerset]

private theorem primeProduct_injOn_powerset (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun t : Finset ℕ ↦ ∏ p ∈ t, p) P.powerset := by
  intro t ht u hu htu
  have htPrime : ∀ p ∈ t, p.Prime := fun p hp ↦
    hP p (Finset.mem_powerset.mp ht hp)
  have huPrime : ∀ p ∈ u, p.Prime := fun p hp ↦
    hP p (Finset.mem_powerset.mp hu hp)
  calc
    t = (∏ p ∈ t, p).primeFactors := (Nat.primeFactors_prod htPrime).symm
    _ = (∏ p ∈ u, p).primeFactors := congrArg Nat.primeFactors htu
    _ = u := Nat.primeFactors_prod huPrime

private theorem squarefree_primeProduct {t : Finset ℕ}
    (ht : ∀ p ∈ t, p.Prime) : Squarefree (∏ p ∈ t, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp ↦ (ht p hp).squarefree
  intro p hp q hq hpq
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (ht p hp) (ht q hq)).mpr hpq

private theorem odd_primeProduct {t : Finset ℕ}
    (ht : ∀ p ∈ t, Odd p) : Odd (∏ p ∈ t, p) := by
  induction t using Finset.induction with
  | empty => exact odd_one
  | @insert p t hp ih =>
      rw [Finset.prod_insert hp]
      exact (ht p (by simp)).mul (ih fun q hq ↦ ht q (by simp [hq]))

/-- Above the prime `2`, every subset product is odd. -/
theorem odd_of_mem_singularPrimeProducts {q z y : ℕ} (hz : 2 ≤ z)
    (hq : q ∈ singularPrimeProducts z y) : Odd q := by
  obtain ⟨t, ht, rfl⟩ := mem_singularPrimeProducts.mp hq
  apply odd_primeProduct
  intro p hp
  have hp' := mem_sievePrimes.mp (ht hp)
  exact hp'.2.2.odd_of_ne_two (by omega)

/-- Every nonempty subset product is larger than the lower sieve cutoff. -/
theorem z_lt_of_mem_singularPrimeProducts_of_ne_one {q z y : ℕ}
    (hq : q ∈ singularPrimeProducts z y) (hq1 : q ≠ 1) : z < q := by
  obtain ⟨t, ht, hprod⟩ := mem_singularPrimeProducts.mp hq
  have htne : t.Nonempty := by
    by_contra h
    have htEmpty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst t
    simp at hprod
    exact hq1 hprod.symm
  obtain ⟨p, hp⟩ := htne
  have hpSieve := mem_sievePrimes.mp (ht hp)
  have hprodPos : 0 < ∏ r ∈ t, r := by
    apply Finset.prod_pos
    intro r hr
    exact (mem_sievePrimes.mp (ht hr)).2.2.pos
  have hpLe : p ≤ ∏ r ∈ t, r :=
    Nat.le_of_dvd hprodPos (Finset.dvd_prod_of_mem id hp)
  rw [← hprod]
  exact hpSieve.1.trans_le hpLe

private theorem romanoffCoeff_primeProduct {t : Finset ℕ} {z y : ℕ}
    (hz : 2 ≤ z) (ht : t ⊆ sievePrimes z y) :
    romanoffCoeff (∏ p ∈ t, p) =
      ∏ p ∈ t, (1 / ((p : ℝ) - 1)) := by
  have htPrime : ∀ p ∈ t, p.Prime := fun p hp ↦
    (mem_sievePrimes.mp (ht hp)).2.2
  have htOdd : ∀ p ∈ t, Odd p := fun p hp ↦ by
    have hp' := mem_sievePrimes.mp (ht hp)
    exact hp'.2.2.odd_of_ne_two (by omega)
  have hprodPos : 0 < ∏ p ∈ t, p :=
    Finset.prod_pos fun p hp ↦ (htPrime p hp).pos
  have hmod : IsRomanoffModulus (∏ p ∈ t, p) :=
    ⟨squarefree_primeProduct htPrime, odd_primeProduct htOdd⟩
  have htotient :
      (∏ p ∈ t, p).totient = ∏ p ∈ t, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod htPrime,
      Nat.div_self hprodPos, one_mul]
  rw [romanoffCoeff_eq_inv_totient hmod, htotient, Nat.cast_prod,
    one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (htPrime p hp).one_le]
  simp only [Nat.cast_one, one_div]

/-- Exact expansion of the truncated singular Euler product into Romanoff
coefficients. -/
theorem singularFactor_eq_sum_romanoffCoeff (h z y : ℕ) (hz : 2 ≤ z) :
    singularFactor h z y =
      ∑ q ∈ singularPrimeProducts z y with q ∣ h, romanoffCoeff q := by
  classical
  let P := sievePrimes z y
  let A := P.filter fun p ↦ p ∣ h
  let prodPrimes : Finset ℕ → ℕ := fun t ↦ ∏ p ∈ t, p
  have hPPrime : ∀ p ∈ P, p.Prime := fun p hp ↦
    (mem_sievePrimes.mp hp).2.2
  have hAPrime : ∀ p ∈ A, p.Prime := fun p hp ↦
    hPPrime p (Finset.mem_filter.mp hp).1
  have hinj : Set.InjOn prodPrimes A.powerset := by
    exact primeProduct_injOn_powerset A hAPrime
  have himage : A.powerset.image prodPrimes =
      (singularPrimeProducts z y).filter fun q ↦ q ∣ h := by
    ext q
    constructor
    · intro hq
      obtain ⟨t, htA, rfl⟩ := Finset.mem_image.mp hq
      have htASub : t ⊆ A := Finset.mem_powerset.mp htA
      have htPSub : t ⊆ P := fun p hp ↦
        (Finset.mem_filter.mp (htASub hp)).1
      apply Finset.mem_filter.mpr
      constructor
      · apply mem_singularPrimeProducts.mpr
        exact ⟨t, htPSub, rfl⟩
      · apply Finset.prod_primes_dvd h
        · intro p hp
          exact (hAPrime p (htASub hp)).prime
        · intro p hp
          exact (Finset.mem_filter.mp (htASub hp)).2
    · intro hq
      have hq' := Finset.mem_filter.mp hq
      obtain ⟨t, htPSub, hprod⟩ := mem_singularPrimeProducts.mp hq'.1
      subst q
      apply Finset.mem_image.mpr
      refine ⟨t, Finset.mem_powerset.mpr ?_, rfl⟩
      intro p hp
      apply Finset.mem_filter.mpr
      exact ⟨htPSub hp, (Finset.dvd_prod_of_mem id hp).trans hq'.2⟩
  calc
    singularFactor h z y =
        ∏ p ∈ A, (p : ℝ) / ((p : ℝ) - 1) := by
      unfold singularFactor
      exact (Finset.prod_filter (s := P) (fun p ↦ p ∣ h)
        (fun p ↦ (p : ℝ) / ((p : ℝ) - 1))).symm
    _ = ∏ p ∈ A, (1 + 1 / ((p : ℝ) - 1)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (hAPrime p hp).one_lt
      have hne : (p : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
      calc
        (p : ℝ) / ((p : ℝ) - 1) =
            (((p : ℝ) - 1) + 1) / ((p : ℝ) - 1) := by
          rw [sub_add_cancel]
        _ = ((p : ℝ) - 1) / ((p : ℝ) - 1) +
              1 / ((p : ℝ) - 1) := by rw [add_div]
        _ = 1 + 1 / ((p : ℝ) - 1) := by rw [div_self hne]
    _ = ∑ t ∈ A.powerset, ∏ p ∈ t, (1 / ((p : ℝ) - 1)) := by
      exact Finset.prod_one_add A
    _ = ∑ q ∈ singularPrimeProducts z y with q ∣ h,
          romanoffCoeff q := by
      rw [← himage, Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro t ht
      exact (romanoffCoeff_primeProduct hz
        (fun p hp ↦ (Finset.mem_filter.mp
          ((Finset.mem_powerset.mp ht) hp)).1)).symm

end

/-! ### Upstream module `ErdosProblems/Erdos851/SingularAverage.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Averaging the singular factor along differences of powers of two

For an odd modulus, divisibility of `2^(ℓ+h) - 2^ℓ` depends only on the
gap `h` and occurs once per multiplicative-order period.  This turns a
finite singular-factor average into a finite partial sum of Romanoff's
convergent series.
-/

open _root_.Filter
/-- The modulus tail of Romanoff's series.  This is independent of the
finite upper endpoint in the local Euler product. -/
noncomputable def romanoffTail (z : ℕ) : ℝ :=
  ∑' q : ℕ, if z < q then romanoffTerm q else 0

theorem romanoffTail_nonneg (z : ℕ) : 0 ≤ romanoffTail z := by
  unfold romanoffTail
  exact tsum_nonneg fun q ↦ by
    split_ifs
    · exact romanoffTerm_nonneg q
    · exact le_rfl

/-- Every modulus is eventually absent from the ordinary magnitude tail;
dominated convergence applies because Romanoff's series is summable. -/
theorem romanoffTail_tendsto_zero :
    Tendsto romanoffTail atTop (nhds 0) := by
  have hpoint (q : ℕ) :
      Tendsto (fun z : ℕ ↦ if z < q then romanoffTerm q else 0)
        atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop q] with z hz
    rw [if_neg (not_lt_of_ge hz)]
  have hbound : ∀ᶠ z : ℕ in atTop, ∀ q,
      ‖(if z < q then romanoffTerm q else 0)‖ ≤ romanoffTerm q := by
    filter_upwards [] with z q
    split_ifs
    · simp [abs_of_nonneg (romanoffTerm_nonneg q)]
    · simpa using romanoffTerm_nonneg q
  have ht := tendsto_tsum_of_dominated_convergence
    summable_romanoffTerm hpoint hbound
  change Tendsto
    (fun z : ℕ ↦ ∑' q : ℕ, if z < q then romanoffTerm q else 0)
    atTop (nhds 0)
  simpa only [tsum_zero] using ht

@[simp] theorem romanoffTerm_one : romanoffTerm 1 = 1 := by
  have hmod : IsRomanoffModulus 1 := ⟨squarefree_one, odd_one⟩
  rw [romanoffTerm_eq_inv_mul hmod, twoOrder, Subsingleton.orderOf_eq]
  norm_num

/-- A finite set consisting only of `1` and moduli above `z` has total
Romanoff mass at most `1 + romanoffTail z`. -/
theorem sum_romanoffTerm_le_one_add_tail
    (Q : Finset ℕ) (z : ℕ) (hQ : ∀ q ∈ Q, q = 1 ∨ z < q) :
    ∑ q ∈ Q, romanoffTerm q ≤ 1 + romanoffTail z := by
  classical
  let T := Q.erase 1
  have hsplit :
      ∑ q ∈ Q, romanoffTerm q =
        (if 1 ∈ Q then romanoffTerm 1 else 0) +
          ∑ q ∈ T, romanoffTerm q := by
    by_cases h1 : 1 ∈ Q
    · rw [if_pos h1, ← Finset.sum_erase_add _ _ h1]
      simp [T, add_comm]
    · rw [if_neg h1]
      simp [T, h1]
  have hTlarge : ∀ q ∈ T, z < q := by
    intro q hq
    have hqQ := Finset.mem_of_mem_erase hq
    have hq1 : q ≠ 1 := (Finset.mem_erase.mp hq).1
    exact (hQ q hqQ).resolve_left hq1
  have htailSummable : Summable (fun q : ℕ ↦
      if z < q then romanoffTerm q else 0) := by
    exact Summable.of_nonneg_of_le
      (fun q ↦ by
        split_ifs
        · exact romanoffTerm_nonneg q
        · exact le_rfl)
      (fun q ↦ by split_ifs <;> simp [romanoffTerm_nonneg])
      summable_romanoffTerm
  calc
    ∑ q ∈ Q, romanoffTerm q =
        (if 1 ∈ Q then romanoffTerm 1 else 0) +
          ∑ q ∈ T, romanoffTerm q := hsplit
    _ ≤ 1 + ∑ q ∈ T, romanoffTerm q := by
      gcongr
      split_ifs <;> simp
    _ = 1 + ∑ q ∈ T, (if z < q then romanoffTerm q else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      rw [if_pos (hTlarge q hq)]
    _ ≤ 1 + ∑' q : ℕ, (if z < q then romanoffTerm q else 0) := by
      gcongr
      exact htailSummable.sum_le_tsum T (fun q hq ↦ by
        split_ifs
        · exact romanoffTerm_nonneg q
        · exact le_rfl)
    _ = 1 + romanoffTail z := rfl

/-- Divisibility of a difference of two powers of two is controlled exactly
by the multiplicative order.  The common lower power can be cancelled
because the modulus is odd. -/
theorem dvd_two_pow_add_sub_two_pow_iff_twoOrder_dvd
    {q ℓ h : ℕ} (hq : Odd q) :
    q ∣ 2 ^ (ℓ + h) - 2 ^ ℓ ↔ twoOrder q ∣ h := by
  have hfactor : 2 ^ (ℓ + h) - 2 ^ ℓ = 2 ^ ℓ * (2 ^ h - 1) := by
    rw [pow_add, Nat.mul_sub_left_distrib, mul_one]
  have hcop : q.Coprime (2 ^ ℓ) := by
    exact Nat.Coprime.pow_right ℓ (Nat.coprime_two_right.mpr hq)
  rw [hfactor, hcop.dvd_mul_left]
  exact twoOrder_dvd_iff_dvd_two_pow_sub_one.symm

/-- Averaged singular-factor estimate for the differences
`2^(ℓ+h) - 2^ℓ`.  Each modulus occurs once per multiplicative-order
period, and the resulting majorant is precisely Romanoff's series. -/
theorem average_powDifference_singularSum_le
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Odd q) (ℓ H : ℕ) :
    (∑ h ∈ Finset.Ioc 0 H,
        ∑ q ∈ Q with q ∣ 2 ^ (ℓ + h) - 2 ^ ℓ, romanoffCoeff q) ≤
      (H : ℝ) * ∑ q ∈ Q, romanoffTerm q := by
  classical
  have hcard (q : ℕ) (hq : q ∈ Q) :
      ((Finset.Ioc 0 H).filter
          (fun h ↦ q ∣ 2 ^ (ℓ + h) - 2 ^ ℓ)).card =
        H / twoOrder q := by
    have hfilter :
        (Finset.Ioc 0 H).filter
            (fun h ↦ q ∣ 2 ^ (ℓ + h) - 2 ^ ℓ) =
          (Finset.Ioc 0 H).filter (fun h ↦ twoOrder q ∣ h) := by
      ext h
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦
        dvd_two_pow_add_sub_two_pow_iff_twoOrder_dvd (hQ q hq)
    rw [hfilter]
    exact Nat.Ioc_filter_dvd_card_eq_div H (twoOrder q)
  calc
    (∑ h ∈ Finset.Ioc 0 H,
        ∑ q ∈ Q with q ∣ 2 ^ (ℓ + h) - 2 ^ ℓ, romanoffCoeff q) =
        ∑ q ∈ Q, romanoffCoeff q *
          (((Finset.Ioc 0 H).filter
            (fun h ↦ q ∣ 2 ^ (ℓ + h) - 2 ^ ℓ)).card : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ = ∑ q ∈ Q, romanoffCoeff q * ((H / twoOrder q : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hcard q hq]
    _ ≤ ∑ q ∈ Q,
        (H : ℝ) * (romanoffCoeff q / (twoOrder q : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        romanoffCoeff q * ((H / twoOrder q : ℕ) : ℝ) ≤
            romanoffCoeff q * ((H : ℝ) / (twoOrder q : ℝ)) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le (romanoffCoeff_nonneg q)
        _ = (H : ℝ) * (romanoffCoeff q / (twoOrder q : ℝ)) := by ring
    _ = (H : ℝ) * ∑ q ∈ Q, romanoffTerm q := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rfl

/-- Reindex the powers above a fixed lower exponent by their positive gap. -/
private theorem upperSlice_eq_gapSum (z y ℓ J : ℕ) :
    (∑ k ∈ Finset.range J with ℓ < k,
        singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y) =
      ∑ h ∈ Finset.Ioc 0 (J - 1 - ℓ),
        singularFactor (2 ^ (ℓ + h) - 2 ^ ℓ) z y := by
  classical
  apply Finset.sum_bij (fun k _ ↦ k - ℓ)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_Ioc]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    omega
  · intro h hh
    simp only [Finset.mem_Ioc] at hh
    refine ⟨ℓ + h, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hpows : 2 ^ ℓ ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) hk.2.le
    rw [Nat.dist_eq_sub_of_le_right hpows]
    rw [Nat.add_sub_of_le hk.2.le]

/-- The ordered off-diagonal sum is twice the sum over pairs whose first
exponent is the larger one. -/
private theorem orderedOffDiagonal_eq_two_upper (z y J : ℕ) :
    (∑ k ∈ Finset.range J,
        ∑ ℓ ∈ Finset.range J with k ≠ ℓ,
          singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y) =
      2 * (∑ ℓ ∈ Finset.range J,
        ∑ k ∈ Finset.range J with ℓ < k,
          singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y) := by
  classical
  let F : ℕ → ℕ → ℝ := fun k ℓ ↦
    singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y
  have hsplit (k ℓ : ℕ) :
      (if k ≠ ℓ then F k ℓ else 0) =
        (if ℓ < k then F k ℓ else 0) +
          (if k < ℓ then F k ℓ else 0) := by
    by_cases h₁ : ℓ < k <;> by_cases h₂ : k < ℓ <;>
      simp [h₁, h₂] <;> omega
  have hsymm (k ℓ : ℕ) : F k ℓ = F ℓ k := by
    simp only [F, Nat.dist_comm]
  change
    (∑ k ∈ Finset.range J, ∑ ℓ ∈ Finset.range J with k ≠ ℓ, F k ℓ) =
      2 * (∑ ℓ ∈ Finset.range J, ∑ k ∈ Finset.range J with ℓ < k, F k ℓ)
  simp_rw [Finset.sum_filter, hsplit, Finset.sum_add_distrib]
  have hfirst :
      (∑ k ∈ Finset.range J, ∑ ℓ ∈ Finset.range J,
          if ℓ < k then F k ℓ else 0) =
        ∑ ℓ ∈ Finset.range J, ∑ k ∈ Finset.range J,
          if ℓ < k then F k ℓ else 0 := by
    rw [Finset.sum_comm]
  rw [hfirst]
  have hsecond :
      (∑ k ∈ Finset.range J, ∑ ℓ ∈ Finset.range J,
          if k < ℓ then F k ℓ else 0) =
        ∑ ℓ ∈ Finset.range J, ∑ k ∈ Finset.range J,
          if ℓ < k then F k ℓ else 0 := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : ℓ < k
    · simp [h, hsymm]
    · simp [h]
  rw [hsecond]
  ring

/-- Exact finite local-product estimate used in the second moment.  The
bound is uniform in the upper sieve endpoint `y`; all dependence on the
lower endpoint is through the convergent Romanoff tail. -/
theorem orderedOffDiagonal_singularFactor_le (z y J : ℕ) (hz : 2 ≤ z) :
    (∑ k ∈ Finset.range J,
        ∑ ℓ ∈ Finset.range J with k ≠ ℓ,
          singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y) ≤
      (J : ℝ) ^ 2 * (1 + romanoffTail z) := by
  classical
  let Q := singularPrimeProducts z y
  let R : ℝ := ∑ q ∈ Q, romanoffTerm q
  let S : ℕ := ∑ ℓ ∈ Finset.range J, (J - 1 - ℓ)
  have hQodd : ∀ q ∈ Q, Odd q := by
    intro q hq
    exact odd_of_mem_singularPrimeProducts hz hq
  have hRnonneg : 0 ≤ R := by
    exact Finset.sum_nonneg fun q _ ↦ romanoffTerm_nonneg q
  have hRtail : R ≤ 1 + romanoffTail z := by
    apply sum_romanoffTerm_le_one_add_tail Q z
    intro q hq
    by_cases hq1 : q = 1
    · exact Or.inl hq1
    · exact Or.inr (z_lt_of_mem_singularPrimeProducts_of_ne_one hq hq1)
  have hslice (ℓ : ℕ) (hℓ : ℓ ∈ Finset.range J) :
      (∑ k ∈ Finset.range J with ℓ < k,
          singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y) ≤
        ((J - 1 - ℓ : ℕ) : ℝ) * R := by
    rw [upperSlice_eq_gapSum]
    calc
      (∑ h ∈ Finset.Ioc 0 (J - 1 - ℓ),
          singularFactor (2 ^ (ℓ + h) - 2 ^ ℓ) z y) =
          ∑ h ∈ Finset.Ioc 0 (J - 1 - ℓ),
            ∑ q ∈ Q with q ∣ 2 ^ (ℓ + h) - 2 ^ ℓ,
              romanoffCoeff q := by
        apply Finset.sum_congr rfl
        intro h hh
        exact singularFactor_eq_sum_romanoffCoeff
          (2 ^ (ℓ + h) - 2 ^ ℓ) z y hz
      _ ≤ ((J - 1 - ℓ : ℕ) : ℝ) * R :=
        average_powDifference_singularSum_le Q hQodd ℓ (J - 1 - ℓ)
  have hupper :
      (∑ ℓ ∈ Finset.range J,
        ∑ k ∈ Finset.range J with ℓ < k,
          singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y) ≤
        (S : ℝ) * R := by
    calc
      (∑ ℓ ∈ Finset.range J,
        ∑ k ∈ Finset.range J with ℓ < k,
          singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y) ≤
          ∑ ℓ ∈ Finset.range J,
            ((J - 1 - ℓ : ℕ) : ℝ) * R := by
        exact Finset.sum_le_sum fun ℓ hℓ ↦ hslice ℓ hℓ
      _ = (S : ℝ) * R := by
        rw [← Finset.sum_mul, ← Nat.cast_sum]
  have hStwo : S * 2 = J * (J - 1) := by
    calc
      S * 2 = (∑ ℓ ∈ Finset.range J, ℓ) * 2 := by
        congr 1
        exact Finset.sum_range_reflect (fun ℓ : ℕ ↦ ℓ) J
      _ = J * (J - 1) := Finset.sum_range_id_mul_two J
  rw [orderedOffDiagonal_eq_two_upper]
  calc
    2 * (∑ ℓ ∈ Finset.range J,
        ∑ k ∈ Finset.range J with ℓ < k,
          singularFactor (Nat.dist (2 ^ k) (2 ^ ℓ)) z y) ≤
        2 * ((S : ℝ) * R) :=
      mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = ((J * (J - 1) : ℕ) : ℝ) * R := by
      have hStwoR : (S : ℝ) * 2 = ((J * (J - 1) : ℕ) : ℝ) := by
        exact_mod_cast hStwo
      rw [show 2 * ((S : ℝ) * R) = ((S : ℝ) * 2) * R by ring,
        hStwoR]
    _ ≤ (J : ℝ) ^ 2 * R := by
      apply mul_le_mul_of_nonneg_right _ hRnonneg
      rw [pow_two, Nat.cast_mul]
      exact_mod_cast Nat.mul_le_mul_left J (Nat.sub_le J 1)
    _ ≤ (J : ℝ) ^ 2 * (1 + romanoffTail z) := by
      exact mul_le_mul_of_nonneg_left hRtail (sq_nonneg (J : ℝ))

end

/-! ### Upstream module `ErdosProblems/Erdos851/FinalAssembly.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Final assembly for Erdős problem 851

This file deliberately isolates the one remaining beta-sieve input.  Its
statement is already specialized to the one- and two-shift interval counts;
everything after that input (the singular average, moment method, roughness
certificate, and lower-density passage) is proved here.
-/

open _root_.Filter
section

open ShiftSieve

/-- The concrete one- and two-shift estimates supplied by the beta sieve at
one fixed accuracy, depth, and lower Euler-product endpoint.  The abstract
sieve uses the open prime interval `(z,Y)`, so `Y = y+1` aligns it with the
local Euler product over `(z,y]`.

The additive error is the square of the distribution level. -/
def BetaCardinalEstimatesAt (theta : ℝ) (S z : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let J := logIndex X
    let y := roughCutoff S J
    let Y := y + 1
    let D := distributionLevel J
    let V := localEulerProduct oneShiftDensity z y
    (∀ k ∈ powIndices J,
        (1 - theta) * V * X - (D : ℝ) ^ 2 ≤
          ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ)) ∧
      (∀ k ∈ powIndices J,
        ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) ≤
          (1 + theta) * V * X + (D : ℝ) ^ 2) ∧
      (∀ k ∈ powIndices J, ∀ l ∈ powIndices J, k ≠ l →
        ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) ≤
          (1 + theta) *
              localEulerProduct
                (pairShiftDensity (Nat.dist (2 ^ k) (2 ^ l))) z y * X +
            (D : ℝ) ^ 2)

/-- The sole analytic interface still required by the final assembly.
Increasing the beta depth `S` makes the relative beta-sieve error arbitrarily
small, uniformly in the fixed lower endpoint `z`. -/
def UniformBetaCardinalEstimates : Prop :=
  ∀ theta : ℝ, 0 < theta → theta ≤ 1 →
    ∃ S : ℕ, 0 < S ∧ ∀ z : ℕ, 2 ≤ z →
      BetaCardinalEstimatesAt theta S z

/-- The local moment assembly at fixed parameters.  A beta relative error
`theta`, a Romanoff tail at most `theta`, and the lower mass bound
`1 ≤ theta * J*V` leave a positive support of relative size
`1 - 18*theta` on every sufficiently large dyadic shell. -/
theorem eventually_roughSupport_of_betaCardinalEstimates
    {theta : ℝ} {S z : ℕ}
    (htheta : 0 < theta) (hthetaSmall : theta ≤ 1 / 18)
    (hz : 2 ≤ z) (htail : romanoffTail z ≤ theta)
    (hbeta : BetaCardinalEstimatesAt theta S z)
    (hmass : ∀ᶠ X : ℕ in atTop,
      1 ≤ theta * ((logIndex X : ℝ) *
        localEulerProduct oneShiftDensity z
          (roughCutoff S (logIndex X)))) :
    ∀ᶠ X : ℕ in atTop,
      (1 - 18 * theta) * X ≤
        (((dyadicInterval X).filter fun a ↦
          0 < roughCount z (roughCutoff S (logIndex X) + 1)
            (logIndex X) a).card : ℝ) := by
  have hthetaNonneg : 0 ≤ theta := htheta.le
  have hthetaOne : theta ≤ 1 := hthetaSmall.trans (by norm_num)
  have htailNonneg : 0 ≤ romanoffTail z := romanoffTail_nonneg z
  have hscale : ∀ᶠ X : ℕ in atTop,
      let J := logIndex X
      let D := distributionLevel J
      (J : ℝ) ^ 2 * (D : ℝ) ^ 2 ≤ X := by
    have hJlarge : ∀ᶠ X : ℕ in atTop, 192 ≤ logIndex X :=
      tendsto_logIndex_atTop.eventually (eventually_ge_atTop 192)
    have hXpos : ∀ᶠ X : ℕ in atTop, 0 < X := eventually_gt_atTop 0
    filter_upwards [hJlarge, hXpos] with X hJlargeX hXposX
    dsimp
    have hnat := pow_mul_sq_mul_distributionLevel_sq_le_scale
      (N := 0) (J := logIndex X) (X := X) hJlargeX (by omega)
        (pow_logIndex_le hXposX)
    norm_num at hnat
    exact_mod_cast hnat
  filter_upwards [hbeta, hmass, hscale, eventually_gt_atTop 0,
      tendsto_logIndex_atTop.eventually (eventually_ge_atTop 1)] with
      X hbetaX hmassX hscaleX hXpos hJpos
  let J := logIndex X
  let y := roughCutoff S J
  let Y := y + 1
  let D := distributionLevel J
  let V := localEulerProduct oneShiftDensity z y
  let mu : ℝ := (J : ℝ) * V
  let E1 : ℝ := theta * V * X + (D : ℝ) ^ 2
  let E2 : ℝ := (D : ℝ) ^ 2
  let sigma : ℕ → ℕ → ℝ := fun k l ↦
    (1 + theta) *
      singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y
  have hmuMass : 1 ≤ theta * mu := by
    simpa only [J, y, V, mu] using hmassX
  have hmuOne : 1 ≤ mu := by
    nlinarith
  have hE2 : 0 ≤ E2 := by positivity
  have honeLower : ∀ k ∈ powIndices J,
      V * X - E1 ≤
        ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) := by
    intro k hk
    have h := hbetaX.1 k hk
    dsimp [E1]
    nlinarith
  have honeUpper : ∀ k ∈ powIndices J,
      ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) ≤
        V * X + E1 := by
    intro k hk
    have h := hbetaX.2.1 k hk
    dsimp [E1]
    nlinarith
  have htwoUpper : ∀ k ∈ powIndices J, ∀ l ∈ powIndices J, k ≠ l →
      ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) ≤
        V ^ 2 * X * sigma k l + E2 := by
    intro k hk l hl hkl
    have hcard := hbetaX.2.2 k hk l hl hkl
    have hpair := pairShift_localEulerProduct_le
      (Nat.dist (2 ^ k) (2 ^ l)) (z := z) (y := y) hz
    have hfactor : 0 ≤ (1 + theta) * (X : ℝ) := by positivity
    have hmain := mul_le_mul_of_nonneg_right hpair hfactor
    dsimp [V, sigma, E2]
    calc
      ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) ≤
          (1 + theta) *
              localEulerProduct
                (pairShiftDensity (Nat.dist (2 ^ k) (2 ^ l))) z y * X +
            (D : ℝ) ^ 2 := by
        simpa only [J, y, Y, D] using hcard
      _ ≤ (1 + theta) *
              (localEulerProduct oneShiftDensity z y ^ 2 *
                singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) * X +
            (D : ℝ) ^ 2 := by
        gcongr
      _ = localEulerProduct oneShiftDensity z y ^ 2 * X *
              ((1 + theta) *
                singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) +
            (D : ℝ) ^ 2 := by ring
  have hsingular : offDiagonalSum (powIndices J) sigma ≤
      (1 + 3 * theta) * (J : ℝ) ^ 2 := by
    have hraw := orderedOffDiagonal_singularFactor_le z y J hz
    have hraw' :
        offDiagonalSum (powIndices J)
            (fun k l ↦ singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) ≤
          (J : ℝ) ^ 2 * (1 + romanoffTail z) := by
      simpa only [offDiagonalSum, powIndices, Finset.filter_ne] using hraw
    have htailMul : theta * romanoffTail z ≤ theta := by
      calc
        theta * romanoffTail z ≤ theta * theta :=
          mul_le_mul_of_nonneg_left htail hthetaNonneg
        _ ≤ theta := by
          nlinarith [mul_nonneg hthetaNonneg (sub_nonneg.mpr hthetaOne)]
    have hcoef :
        (1 + theta) * (1 + romanoffTail z) ≤ 1 + 3 * theta := by
      nlinarith
    calc
      offDiagonalSum (powIndices J) sigma =
          (1 + theta) * offDiagonalSum (powIndices J)
            (fun k l ↦
              singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) := by
        simp only [offDiagonalSum, sigma, Finset.mul_sum]
      _ ≤ (1 + theta) * ((J : ℝ) ^ 2 *
            (1 + romanoffTail z)) := by
        exact mul_le_mul_of_nonneg_left hraw' (by positivity)
      _ ≤ (1 + 3 * theta) * (J : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (J : ℝ)]
  have hJnonneg : (0 : ℝ) ≤ J := by positivity
  have hDnonneg : (0 : ℝ) ≤ D := by positivity
  have hXnonneg : (0 : ℝ) ≤ X := by positivity
  have hscaleReal : (J : ℝ) ^ 2 * (D : ℝ) ^ 2 ≤ X := by
    simpa only [J, D] using hscaleX
  have hJD : (J : ℝ) * (D : ℝ) ^ 2 ≤ X := by
    have hJone : (1 : ℝ) ≤ J := by exact_mod_cast hJpos
    nlinarith [mul_nonneg (mul_nonneg hJnonneg hJnonneg)
      (sq_nonneg (D : ℝ))]
  have hfirstError : (J : ℝ) * E1 ≤
      (3 * theta) * ((J : ℝ) * V) * X := by
    dsimp [E1, mu] at hmuMass
    dsimp [E1]
    nlinarith [mul_nonneg hXnonneg (sub_nonneg.mpr hmuMass)]
  have hsecondError : (J : ℝ) * E1 + (J : ℝ) ^ 2 * E2 ≤
      (3 * theta) * ((J : ℝ) * V) ^ 2 * X := by
    have hmuNonneg : 0 ≤ mu := (by linarith : (0 : ℝ) ≤ mu)
    have hmuGrow : mu ≤ mu ^ 2 := by nlinarith
    have hrawError : (J : ℝ) * E1 + (J : ℝ) ^ 2 * E2 ≤
        (3 * theta) * mu * X := by
      dsimp [E1, E2, mu] at hmuMass ⊢
      nlinarith [mul_nonneg hXnonneg (sub_nonneg.mpr hmuMass)]
    have hgrow : (3 * theta) * mu * X ≤
        (3 * theta) * mu ^ 2 * X := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmuGrow (by positivity)) hXnonneg
    simpa only [mu] using hrawError.trans hgrow
  have hmoments := roughMoment_bounds_of_cardinal_estimates
    z Y J X sigma hE2 honeLower honeUpper htwoUpper hsingular
      hfirstError hsecondError
  have hsupport := one_sub_six_mul_le_positiveSupport
    (dyadicInterval X) (roughCount z Y J)
    (η := 3 * theta) (μ := mu) (X := X)
    (by positivity) (by nlinarith) (by nlinarith)
    (by nlinarith) (by positivity)
    (by simpa only [mu] using hmoments.1)
    (by simpa only [mu] using hmoments.2)
  dsimp [J, y, Y, mu] at hsupport ⊢
  convert hsupport using 1
  all_goals ring

/-- Conditional source-faithful theorem.  Once the uniform beta-cardinality
interface is filled, every `epsilon ∈ (0,1)` admits one fixed factor budget
whose representation set has lower density at least `1-epsilon`. -/
theorem erdos_851_of_uniformBetaCardinalEstimates
    (hbeta : UniformBetaCardinalEstimates) :
    ∀ epsilon : ℝ, epsilon ∈ Set.Ioo 0 1 →
      ∃ r : ℕ, 1 - epsilon ≤ (TwoPowAddSet r).lowerDensity := by
  intro epsilon hepsilon
  let theta : ℝ := epsilon / 36
  have htheta : 0 < theta := by dsimp [theta]; linarith [hepsilon.1]
  have hthetaSmall : theta ≤ 1 / 18 := by
    dsimp [theta]
    linarith [hepsilon.2]
  have hthetaOne : theta ≤ 1 := hthetaSmall.trans (by norm_num)
  obtain ⟨S, hS, hbetaS⟩ := hbeta theta htheta hthetaOne
  obtain ⟨C, hC, hmassBound⟩ :=
    exists_eventually_oneShift_roughCutoff_mass_lower_bound
  have hlogTop : Tendsto (fun z : ℕ ↦ Real.log (z : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htailEventually : ∀ᶠ z : ℕ in atTop, romanoffTail z ≤ theta := by
    have hnhds : Set.Iic theta ∈ nhds (0 : ℝ) := by
      exact Iic_mem_nhds htheta
    exact (romanoffTail_tendsto_zero.eventually hnhds)
  have hlogEventually : ∀ᶠ z : ℕ in atTop,
      C * Real.log 2 ≤
        theta * (((8 * S : ℕ) : ℝ) * Real.log (z : ℝ)) := by
    have hthreshold := hlogTop.eventually
      (eventually_ge_atTop
        (C * Real.log 2 /
          (theta * (((8 * S : ℕ) : ℝ))))
        )
    filter_upwards [hthreshold] with z hzlog
    have hden : 0 < theta * (((8 * S : ℕ) : ℝ)) := by positivity
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      (div_le_iff₀ hden).mp hzlog
  have hzEventually : ∀ᶠ z : ℕ in atTop, 2 ≤ z := eventually_ge_atTop 2
  obtain ⟨z, htail, hlog, hz⟩ :=
    (htailEventually.and (hlogEventually.and hzEventually)).exists
  have hbetaAt := hbetaS z hz
  have hmassJ := hmassBound hS hz
  have hmassJ' : ∀ᶠ J : ℕ in atTop,
      1 ≤ theta * ((J : ℝ) *
        localEulerProduct oneShiftDensity z (roughCutoff S J)) := by
    filter_upwards [hmassJ] with J hJ
    have hden : 0 < C * Real.log 2 := by positivity
    have hbase : 1 ≤ theta *
        ((((8 * S : ℕ) : ℝ) * Real.log (z : ℝ)) /
          (C * Real.log 2)) := by
      have hbase' : 1 ≤
          (theta * (((8 * S : ℕ) : ℝ) * Real.log (z : ℝ))) /
            (C * Real.log 2) :=
        (le_div_iff₀ hden).2 (by simpa using hlog)
      convert hbase' using 1
      all_goals ring
    exact hbase.trans (mul_le_mul_of_nonneg_left hJ htheta.le)
  have hmassX : ∀ᶠ X : ℕ in atTop,
      1 ≤ theta * ((logIndex X : ℝ) *
        localEulerProduct oneShiftDensity z
          (roughCutoff S (logIndex X))) :=
    tendsto_logIndex_atTop.eventually hmassJ'
  have hsupport := eventually_roughSupport_of_betaCardinalEstimates
    htheta hthetaSmall hz htail hbetaAt hmassX
  let r := (primesUpTo z).card + 32 * S
  refine ⟨r, ?_⟩
  have hJlarge : ∀ᶠ X : ℕ in atTop, 16 * S ≤ logIndex X :=
    tendsto_logIndex_atTop.eventually (eventually_ge_atTop (16 * S))
  have hXpos : ∀ᶠ X : ℕ in atTop, 0 < X := eventually_gt_atTop 0
  have hcertificate : ∀ᶠ X : ℕ in atTop,
      ∀ a, a ∈ dyadicInterval X →
        0 < roughCount z (roughCutoff S (logIndex X) + 1)
          (logIndex X) a → a ∈ TwoPowAddSet r := by
    filter_upwards [hJlarge, hXpos] with X hJX hX a ha hrough
    apply mem_twoPowAddSet_of_roughCount_pos
      (z := z) (Y := roughCutoff S (logIndex X) + 1)
      (J := logIndex X) (L := 32 * S) (X := X) (a := a) ha
      (pow_logIndex_le hX)
      (by
        have hy : 0 < roughCutoff S (logIndex X) := by
          simp only [roughCutoff]
          positivity
        omega)
    · have hsize := two_mul_lt_roughCutoff_logIndex_pow hS hX hJX
      exact hsize.le.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    · simpa only [r] using hrough
  have hdensity : 1 - 18 * theta ≤ (TwoPowAddSet r).lowerDensity := by
    have hbad : ∀ᶠ X : ℕ in atTop,
        (exceptionalDyadicCount (TwoPowAddSet r)ᶜ X : ℝ) ≤
          (18 * theta) * X := by
      filter_upwards [hsupport, hcertificate] with X hsupportX hcertificateX
      classical
      let good := (dyadicInterval X).filter fun a ↦
        0 < roughCount z (roughCutoff S (logIndex X) + 1)
          (logIndex X) a
      let bad := (dyadicInterval X).filter fun a ↦ a ∈ (TwoPowAddSet r)ᶜ
      have hdisjoint : Disjoint good bad := by
        rw [Finset.disjoint_left]
        intro a hagood habad
        have hg := Finset.mem_filter.mp hagood
        have hb := Finset.mem_filter.mp habad
        exact hb.2 (hcertificateX a hg.1 hg.2)
      have hunion : good ∪ bad ⊆ dyadicInterval X := by
        intro a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact (Finset.mem_filter.mp ha).1
        · exact (Finset.mem_filter.mp ha).1
      have hcard : good.card + bad.card ≤ X := by
        calc
          good.card + bad.card = (good ∪ bad).card :=
            (Finset.card_union_of_disjoint hdisjoint).symm
          _ ≤ (dyadicInterval X).card := Finset.card_le_card hunion
          _ = X := by simp [dyadicInterval, two_mul]
      have hcard' : (good.card : ℝ) + bad.card ≤ X := by exact_mod_cast hcard
      have hsupportX' : (1 - 18 * theta) * X ≤ (good.card : ℝ) := by
        simpa only [good] using hsupportX
      rw [exceptionalDyadicCount_eq_filter_card]
      change (bad.card : ℝ) ≤ (18 * theta) * X
      nlinarith
    simpa using (one_sub_le_lowerDensity_compl_of_dyadic
      (TwoPowAddSet r)ᶜ (mul_nonneg (by norm_num) htheta.le) hbad)
  have hloss : 18 * theta ≤ epsilon := by
    dsimp [theta]
    linarith [hepsilon.1]
  exact (sub_le_sub_left hloss 1).trans hdensity

end

end

/-! ### Upstream module `ErdosProblems/Erdos851/UniformBetaEstimates.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/

/-!
# Uniform beta-sieve cardinal estimates

This file discharges the last analytic interface of `FinalAssembly`.  A
single Rosser depth is chosen from the two Mertens constants, and the moving
prime cutoff is then eventually beyond every fixed lower endpoint.
-/

open _root_.Filter
section

open ShiftSieve

/-- The concrete beta sieve supplies the one- and two-shift interval bounds
uniformly in the fixed lower prime endpoint. -/
theorem uniform_beta_cardinal_estimates : UniformBetaCardinalEstimates := by
  obtain ⟨A₁, hA₁, hone⟩ := exists_oneShift_concrete_cardinality_bounds
  obtain ⟨A₂, hA₂, hpair⟩ := exists_pairShift_concrete_cardinality_bounds
  intro theta htheta _hthetaOne
  let A := max A₁ A₂
  have hA : 1 ≤ A := hA₁.trans (le_max_left A₁ A₂)
  obtain ⟨S, hS, hlogA, heta⟩ := exists_betaDepth hA htheta
  have hSpos : 0 < S := by omega
  have hlogA₁ : Real.log A₁ ≤ 2 * ((S - 100 : ℕ) : ℝ) / 99 := by
    exact (Real.log_le_log (by positivity) (le_max_left A₁ A₂)).trans hlogA
  have hlogA₂ : Real.log A₂ ≤ 4 * ((S - 100 : ℕ) : ℝ) / 99 := by
    have hle := Real.log_le_log (by positivity) (le_max_right A₁ A₂)
    have hstart : (0 : ℝ) ≤ (S - 100 : ℕ) := by positivity
    calc
      Real.log A₂ ≤ Real.log A := hle
      _ ≤ 2 * ((S - 100 : ℕ) : ℝ) / 99 := hlogA
      _ ≤ 4 * ((S - 100 : ℕ) : ℝ) / 99 := by nlinarith
  let eta₁ : ℝ := (4 * A₁ / 3) * (1 / 4 : ℝ) ^ (S - 100)
  let eta₂ : ℝ := (4 * A₂ / 3) * (1 / 4 : ℝ) ^ (S - 100)
  have heta₁ : eta₁ < theta := by
    apply lt_of_le_of_lt _ heta
    dsimp [eta₁, A]
    gcongr
    exact le_max_left A₁ A₂
  have heta₂ : eta₂ < theta := by
    apply lt_of_le_of_lt _ heta
    dsimp [eta₂, A]
    gcongr
    exact le_max_right A₁ A₂
  refine ⟨S, hSpos, ?_⟩
  intro z hz
  unfold BetaCardinalEstimatesAt
  have hyTendsto : Tendsto
      (fun X : ℕ ↦ roughCutoff S (logIndex X)) atTop atTop :=
    (tendsto_roughCutoff_atTop S hSpos).comp tendsto_logIndex_atTop
  have hzyEventually : ∀ᶠ X : ℕ in atTop,
      z ≤ roughCutoff S (logIndex X) :=
    hyTendsto.eventually (eventually_ge_atTop z)
  have hyEventually : ∀ᶠ X : ℕ in atTop,
      2 ≤ roughCutoff S (logIndex X) :=
    hyTendsto.eventually (eventually_ge_atTop 2)
  filter_upwards [hzyEventually, hyEventually, eventually_gt_atTop 0] with
      X hzy hy hX
  dsimp only
  let J := logIndex X
  let y := roughCutoff S J
  let D := distributionLevel J
  have hzy' : z ≤ y := by simpa [y, J] using hzy
  have hy' : 1 < y := by
    have : 2 ≤ y := by simpa [y, J] using hy
    omega
  have hcutoffPow : y ^ S ≤ D := by
    exact roughCutoff_pow_le_distributionLevel hSpos
  have hcutoffSq : ((y ^ S : ℕ) : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left hcutoffPow 2
  have hV₁ : 0 ≤ localEulerProduct oneShiftDensity z y :=
    oneShift_localEulerProduct_pos.le
  have hXnonneg : (0 : ℝ) ≤ X := by positivity
  have honeEta : eta₁ ≤ theta := heta₁.le
  have hpairEta : eta₂ ≤ theta := heta₂.le
  have honeLowerCoeff :
      (1 - theta) * localEulerProduct oneShiftDensity z y ≤
        (1 - eta₁) * localEulerProduct oneShiftDensity z y :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left honeEta 1) hV₁
  have honeUpperCoeff :
      (1 + eta₁) * localEulerProduct oneShiftDensity z y ≤
        (1 + theta) * localEulerProduct oneShiftDensity z y :=
    mul_le_mul_of_nonneg_right
      (by simpa [add_comm] using add_le_add_left honeEta 1) hV₁
  constructor
  · intro k hk
    have hkX : 2 ^ k ≤ X :=
      pow_le_of_mem_powIndices_logIndex hX hk
    have hb := hone (2 ^ k) X z y S hkX hz hzy' hy' hS hlogA₁
    dsimp only at hb
    change
      (1 - theta) * localEulerProduct oneShiftDensity z y * (X : ℝ) -
          (D : ℝ) ^ 2 ≤
        ((siftedShiftCandidates {2 ^ k} X z (y + 1)).card : ℝ)
    calc
      (1 - theta) * localEulerProduct oneShiftDensity z y * (X : ℝ) -
            (D : ℝ) ^ 2 ≤
          (X : ℝ) * ((1 - eta₁) *
            localEulerProduct oneShiftDensity z y) -
              ((y ^ S : ℕ) : ℝ) ^ 2 := by
        exact sub_le_sub
          (by simpa [mul_comm, mul_left_comm, mul_assoc] using
            mul_le_mul_of_nonneg_left honeLowerCoeff hXnonneg)
          hcutoffSq
      _ ≤ ((siftedShiftCandidates {2 ^ k} X z (y + 1)).card : ℝ) := by
        simpa [eta₁] using hb.1
  · constructor
    · intro k hk
      have hkX : 2 ^ k ≤ X :=
        pow_le_of_mem_powIndices_logIndex hX hk
      have hb := hone (2 ^ k) X z y S hkX hz hzy' hy' hS hlogA₁
      dsimp only at hb
      change
        ((siftedShiftCandidates {2 ^ k} X z (y + 1)).card : ℝ) ≤
          (1 + theta) * localEulerProduct oneShiftDensity z y * (X : ℝ) +
            (D : ℝ) ^ 2
      calc
        ((siftedShiftCandidates {2 ^ k} X z (y + 1)).card : ℝ) ≤
            (X : ℝ) * ((1 + eta₁) *
              localEulerProduct oneShiftDensity z y) +
                ((y ^ S : ℕ) : ℝ) ^ 2 := by
          simpa [eta₁] using hb.2
        _ ≤ (1 + theta) * localEulerProduct oneShiftDensity z y *
              (X : ℝ) + (D : ℝ) ^ 2 := by
          exact add_le_add
            (by simpa [mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_left honeUpperCoeff hXnonneg)
            hcutoffSq
    · intro k hk l hl hkl
      have hkX : 2 ^ k ≤ X :=
        pow_le_of_mem_powIndices_logIndex hX hk
      have hlX : 2 ^ l ≤ X :=
        pow_le_of_mem_powIndices_logIndex hX hl
      have hb := hpair (2 ^ k) (2 ^ l) X z y S hkX hlX hz hzy'
        hy' hS hlogA₂
      dsimp only at hb
      have hV₂ : 0 ≤ localEulerProduct
          (pairShiftDensity (Nat.dist (2 ^ k) (2 ^ l))) z y :=
        (pairShift_localEulerProduct_pos
          (Nat.dist (2 ^ k) (2 ^ l)) hz).le
      have hpairUpperCoeff :
          (1 + eta₂) * localEulerProduct
              (pairShiftDensity (Nat.dist (2 ^ k) (2 ^ l))) z y ≤
            (1 + theta) * localEulerProduct
              (pairShiftDensity (Nat.dist (2 ^ k) (2 ^ l))) z y :=
        mul_le_mul_of_nonneg_right
          (by simpa [add_comm] using add_le_add_left hpairEta 1) hV₂
      change
        ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z (y + 1)).card : ℝ) ≤
          (1 + theta) * localEulerProduct
              (pairShiftDensity (Nat.dist (2 ^ k) (2 ^ l))) z y * (X : ℝ) +
            (D : ℝ) ^ 2
      calc
        ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z (y + 1)).card : ℝ) ≤
            (X : ℝ) * ((1 + eta₂) * localEulerProduct
              (pairShiftDensity (Nat.dist (2 ^ k) (2 ^ l))) z y) +
                ((y ^ S : ℕ) : ℝ) ^ 2 := by
          simpa [eta₂] using hb.2
        _ ≤ (1 + theta) * localEulerProduct
              (pairShiftDensity (Nat.dist (2 ^ k) (2 ^ l))) z y *
                (X : ℝ) + (D : ℝ) ^ 2 := by
          exact add_le_add
            (by simpa [mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_left hpairUpperCoeff hXnonneg)
            hcutoffSq

end

end

/-! ### Upstream module `ErdosProblems/Erdos851.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 851.
https://www.erdosproblems.com/forum/thread/851

Informal authors:
- Lisa Price
- GPT-5.2 Pro

Statement authors:
- Formal Conjectures authors

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos851.md
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/851.lean
-/

/-!
# Erdős Problem 851

The source-faithful formulation asks for lower density.  The analytic proof
uses the Price--Tao rough-residual sieve, first and second moments, and the
averaged Romanoff singular-series estimate.  The detailed mathematical proof
and the map from its lemmas to this development are in `tex/851.tex`.
-/

/-- For every positive error below one, integers representable as a power of
two plus a number with boundedly many distinct prime factors have lower
density at least `1 - ε`. -/
theorem erdos_851 (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ r : ℕ, 1 - ε ≤ (TwoPowAddSet r).lowerDensity :=
  erdos_851_of_uniformBetaCardinalEstimates
    uniform_beta_cardinal_estimates ε hε

end

#print axioms erdos_851
-- 'Erdos851.erdos_851' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos851
