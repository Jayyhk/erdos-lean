import Mathlib

namespace Erdos524

/-
# Erdős Problem 524

For any $t\in (0,1)$ let $t=\sum_{k=1}^\infty \epsilon_k(t)2^{-k}$ (where $\epsilon_k(t)\in
\{0,1\}$). What is the correct order of magnitude (for almost all $t\in(0,1)$) for
\[M_n(t)=\max_{x\in [-1,1]}\left\lvert \sum_{k\leq n}(-1)^{\epsilon_k(t)}x^k\right\rvert?\]

`erdos_524` proves that, for almost all $t$,
\[\limsup_{n\to\infty} \frac{M_n(t)}{\sqrt{2n\log\log n}}=1\]
and
\[\liminf_{n\to\infty} \frac{M_n(t)}{\sqrt{n}\,\exp\left(-(3\pi^2/4)^{1/3}(\log\log n)^{1/3}\right)}=K\]
for some constant $K>0$.

Formalised by Sigurd Høystad in `saasom/Erdos524` (`Solution.lean`); the 116 modules forming its
import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. The final theorem `erdos_524` is upstream's `erdos524_exactConstant`. No mathematical
content is changed.

Declarations that `erdos_524` does not depend on have been removed.
-/
/-! ### Upstream module `Erdos/Shared/Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Shared/Basic.lean
-/

end

/-! ### Upstream module `Erdos/Problem524/Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/Basic.lean
-/

namespace Erdos
namespace Problem524

/-- The one-indexed polynomial sum `∑_{k=1}^n a_k x^k`. -/
noncomputable def poly (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, a (k + 1) * x ^ (k + 1)

/-- The one-indexed partial sum `∑_{k=1}^n a_k`. -/
noncomputable def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, a (k + 1)

/-- The alternating partial sum `∑_{k=1}^n (-1)^k a_k`.

This is the random walk controlling the negative half of the interval. -/
noncomputable def alternatingPartialSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  partialSum (fun k => (-1 : ℝ) ^ k * a k) n

theorem partialSum_succ (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  simp [partialSum, Finset.sum_range_succ]

theorem poly_zero (a : ℕ → ℝ) (x : ℝ) : poly a 0 x = 0 := by
  simp [poly]

theorem poly_succ (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    poly a (n + 1) x = poly a n x + a (n + 1) * x ^ (n + 1) := by
  simp [poly, Finset.sum_range_succ]

/-- Abel summation in the form that exposes nonnegative weights on `[0,1]`.

The usual final term `S_n x^n` has been absorbed into an equivalent identity
with weights on `S_1, ..., S_n` and a terminal weight `x^(n+1)`. -/
theorem abel_identity (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    poly a n x =
      (1 - x) * (∑ k ∈ Finset.range n, partialSum a (k + 1) * x ^ (k + 1)) +
        partialSum a n * x ^ (n + 1) := by
  induction n with
  | zero =>
      simp [poly, partialSum]
  | succ n ih =>
      rw [poly_succ, ih]
      rw [Finset.sum_range_succ]
      rw [partialSum_succ]
      ring_nf

/-- The Abel weights have total mass `x`. -/
theorem abel_weight_sum (n : ℕ) (x : ℝ) :
    (1 - x) * (∑ k ∈ Finset.range n, x ^ (k + 1)) + x ^ (n + 1) = x := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [mul_add]
      calc
        (1 - x) * ∑ k ∈ Finset.range n, x ^ (k + 1) +
              (1 - x) * x ^ (n + 1) + x ^ (n + 1 + 1)
            = (1 - x) * ∑ k ∈ Finset.range n, x ^ (k + 1) + x ^ (n + 1) := by
              rw [pow_succ]
              ring
        _ = x := ih

/-- Deterministic domination on the positive half-interval.

This is the formal core behind the Salem-Zygmund problem: on `[0,1]`, the
polynomial is an Abel average of the ordinary partial sums, so no extra
entropy factor comes from the continuum of `x`. -/
theorem abs_poly_le_of_partial_bound
    (a : ℕ → ℝ) (n : ℕ) {x B : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hB : ∀ m, m ≤ n → |partialSum a m| ≤ B) :
    |poly a n x| ≤ B := by
  have hB0 : 0 ≤ B := by
    have h := hB 0 (Nat.zero_le n)
    simpa [partialSum] using h
  have hxpow_nonneg : ∀ k : ℕ, 0 ≤ x ^ k := fun k => pow_nonneg hx0 k
  have hcoeff_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  rw [abel_identity]
  calc
    |(1 - x) * (∑ k ∈ Finset.range n, partialSum a (k + 1) * x ^ (k + 1)) +
        partialSum a n * x ^ (n + 1)|
        ≤ |(1 - x) * (∑ k ∈ Finset.range n, partialSum a (k + 1) * x ^ (k + 1))| +
            |partialSum a n * x ^ (n + 1)| := by
          exact abs_add_le _ _
    _ ≤ (1 - x) * (∑ k ∈ Finset.range n, B * x ^ (k + 1)) +
          B * x ^ (n + 1) := by
          apply add_le_add
          · rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
            apply mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
            calc
              |∑ k ∈ Finset.range n, partialSum a (k + 1) * x ^ (k + 1)|
                  ≤ ∑ k ∈ Finset.range n, |partialSum a (k + 1) * x ^ (k + 1)| := by
                    exact Finset.abs_sum_le_sum_abs _ _
              _ = ∑ k ∈ Finset.range n, |partialSum a (k + 1)| * x ^ (k + 1) := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    rw [abs_mul, abs_of_nonneg (hxpow_nonneg (k + 1))]
              _ ≤ ∑ k ∈ Finset.range n, B * x ^ (k + 1) := by
                    apply Finset.sum_le_sum
                    intro k hk
                    exact mul_le_mul_of_nonneg_right
                      (hB (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
                      (hxpow_nonneg (k + 1))
          · rw [abs_mul, abs_of_nonneg (hxpow_nonneg (n + 1))]
            exact mul_le_mul_of_nonneg_right (hB n (le_rfl)) (hxpow_nonneg (n + 1))
    _ = B * ((1 - x) * (∑ k ∈ Finset.range n, x ^ (k + 1)) + x ^ (n + 1)) := by
          rw [← Finset.mul_sum]
          ring
    _ = B * x := by
          rw [abel_weight_sum]
    _ ≤ B := by
          calc
            B * x ≤ B * 1 := mul_le_mul_of_nonneg_left hx1 hB0
            _ = B := by ring

/-- Rewrite the polynomial on the negative half-interval as the positive
polynomial of the deterministically sign-changed coefficients. -/
theorem poly_neg_eq_alternating_poly (a : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    poly a n (-y) = poly (fun k => (-1 : ℝ) ^ k * a k) n y := by
  unfold poly
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc]
  nth_rewrite 1 [show (-y) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * y ^ (k + 1) by
    rw [neg_eq_neg_one_mul, mul_pow]]
  ring

/-- The endpoint `x = 1` recovers the ordinary partial sum. -/
theorem poly_one_eq_partialSum (a : ℕ → ℝ) (n : ℕ) :
    poly a n 1 = partialSum a n := by
  simp [poly, partialSum]

/-- Deterministic domination on the negative half-interval, controlled by the
alternating partial sums. -/
theorem abs_poly_le_of_alternating_partial_bound
    (a : ℕ → ℝ) (n : ℕ) {x B : ℝ}
    (hx0 : -1 ≤ x) (hx1 : x ≤ 0)
    (hB : ∀ m, m ≤ n → |alternatingPartialSum a m| ≤ B) :
    |poly a n x| ≤ B := by
  let y := -x
  have hy0 : 0 ≤ y := by
    dsimp [y]
    exact neg_nonneg.mpr hx1
  have hy1 : y ≤ 1 := by
    dsimp [y]
    linarith
  have hB' :
      ∀ m, m ≤ n → |partialSum (fun k => (-1 : ℝ) ^ k * a k) m| ≤ B := by
    intro m hm
    exact hB m hm
  have hx : x = -y := by
    dsimp [y]
    ring
  rw [hx, poly_neg_eq_alternating_poly]
  exact abs_poly_le_of_partial_bound
    (fun k => (-1 : ℝ) ^ k * a k) n hy0 hy1 hB'

/-- Combined deterministic bound on `[-1,1]`.

The full almost-sure theorem follows by applying this pointwise inequality to
Rademacher coefficients, then using the Hartman-Wintner LIL for the ordinary
and alternating random walks. -/
theorem abs_poly_le_of_two_partial_bounds
    (a : ℕ → ℝ) (n : ℕ) {x B : ℝ}
    (hx0 : -1 ≤ x) (hx1 : x ≤ 1)
    (hS : ∀ m, m ≤ n → |partialSum a m| ≤ B)
    (hT : ∀ m, m ≤ n → |alternatingPartialSum a m| ≤ B) :
    |poly a n x| ≤ B := by
  by_cases hx_nonneg : 0 ≤ x
  · exact abs_poly_le_of_partial_bound a n hx_nonneg hx1 hS
  · have hx_nonpos : x ≤ 0 := le_of_not_ge hx_nonneg
    exact abs_poly_le_of_alternating_partial_bound a n hx0 hx_nonpos hT

end Problem524
end Erdos

end

/-! ### Upstream module `Erdos/Problem1144/Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/Basic.lean
-/

namespace Erdos
namespace Problem1144

/-!
Common namespace for Erdős problem #1144.

The problem-specific architecture is split across:

* `Model`: the coin space, infinite product measure, and random
  multiplicative function.
* `Statistics`: `S`, the square-subsequence normalization `Y`, and the
  logarithmic quadratic/cubic statistics.
* `Targets`: the final target and square-subsequence target.
* `PositiveBlockCertificate`: the active positive-block closure interface.
* `Deterministic`: the cubic-over-quadratic certificate.
* `MomentConcentration`: the finite moment concentration bridge.
* `Orthogonality` and `Counting`: the algebraic-probabilistic/counting layer.
* `SquareConvolution` and `Resonator`: research scaffolds for removing the
  active resonator block-estimate axiom.
* `Final`: the theorem wiring, currently using the resonator block-estimate
  axiom.
-/

end Problem1144
end Erdos

end

/-! ### Upstream module `Erdos/Problem1144/Model.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/Model.lean
-/

section

open _root_.MeasureTheory
open _root_.ProbabilityTheory
open scoped BigOperators _root_.ENNReal

namespace Erdos
namespace Problem1144

/-- Coin-flip sample space, indexed by natural numbers.

Prime coordinates carry the random multiplicative function. Non-prime
coordinates are harmless noise that keep the index type simple.
-/
abbrev Omega := ℕ → Bool

/-- The fair coin law on `Bool`.

The infinite product construction is isolated as `mu` below, so downstream
work can proceed before the product-measure API is finalized.
-/
noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- The fair coin law is a probability measure. -/
instance coin_isProbabilityMeasure : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin, ENNReal.inv_two_add_inv_two]

/-- Product law for independent fair coins indexed by `ℕ`. -/
noncomputable def mu : Measure Omega :=
  Measure.infinitePi fun _ : ℕ => coin

/-- The infinite fair-coin product is a probability measure. -/
instance mu_isProbabilityMeasure : IsProbabilityMeasure mu := by
  dsimp [mu]
  infer_instance

/-- The coordinate coin flips are independent under the infinite product law. -/
theorem iIndepFun_coordinates :
    iIndepFun (fun p (omega : Omega) => omega p) mu := by
  simpa [mu] using
    (iIndepFun_infinitePi
      (P := fun _ : ℕ => coin)
      (X := fun _ : ℕ => id)
      (by fun_prop))

/-- Each coordinate has the fair coin law. -/
theorem map_eval_mu (p : ℕ) :
    mu.map (fun omega : Omega => omega p) = coin := by
  simpa [mu] using
    (Measure.infinitePi_map_eval (fun _ : ℕ => coin) p)

/-- Rademacher sign attached to the coordinate `p`. -/
def eps (omega : Omega) (p : ℕ) : ℝ :=
  if omega p then 1 else -1

/-- The same Rademacher sign as a function on one Boolean coordinate. -/
noncomputable def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Coordinate signs are Boolean signs after evaluation. -/
theorem eps_eq_boolSign (omega : Omega) (p : ℕ) :
    eps omega p = boolSign (omega p) := rfl

/-- Powers of the Boolean sign are integrable under the fair coin law. -/
theorem integrable_boolSign_pow (k : ℕ) :
    Integrable (fun b : Bool => boolSign b ^ k) coin := by
  refine
    Integrable.of_bound
      (by
        exact
          (measurable_of_finite fun b : Bool => boolSign b ^ k).aestronglyMeasurable)
      1 ?_
  exact ae_of_all _ fun b => by
    cases b <;> simp [boolSign]

/-- One-coordinate Rademacher orthogonality. -/
theorem integral_boolSign_pow (k : ℕ) :
    ∫ b : Bool, boolSign b ^ k ∂coin = if Even k then 1 else 0 := by
  rw [integral_fintype (integrable_boolSign_pow k)]
  by_cases hk : Even k
  · rw [if_pos hk]
    simp [boolSign, coin, measureReal_def, ENNReal.toReal_inv, hk.neg_one_pow]
    norm_num
  · rw [if_neg hk]
    have hok : Odd k := Nat.not_even_iff_odd.mp hk
    simp [boolSign, coin, measureReal_def, ENNReal.toReal_inv, hok.neg_one_pow]

/-- The Boolean sign has mean zero. -/
theorem integral_boolSign :
    ∫ b : Bool, boolSign b ∂coin = 0 := by
  simpa using integral_boolSign_pow 1

/-- Each coordinate sign is measurable. -/
theorem measurable_eps (p : ℕ) :
    Measurable fun omega : Omega => eps omega p := by
  exact
    (measurable_of_finite boolSign).comp
      (measurable_pi_apply p)

end Problem1144
end Erdos

end
end

/-! ### Upstream module `Erdos/Problem1144/Statistics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/Statistics.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/Orthogonality.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/Orthogonality.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/RademacherConcentration.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/RademacherConcentration.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory
namespace Erdos
namespace Problem1144

/-!
Reusable concentration facts for the fair-coin Rademacher model.

The active Track B small-product tail reduces to a weighted sum of independent
prime signs.  This file connects the project-specific `eps` coordinates to
mathlib's sub-Gaussian Hoeffding API.
-/

/-- A single Rademacher coordinate has mean zero. -/
theorem integral_eps (p : ℕ) :
    ∫ omega, eps omega p ∂mu = 0 := by
  have hmap : mu.map (fun omega : Omega => omega p) = coin := map_eval_mu p
  calc
    ∫ omega, eps omega p ∂mu = ∫ omega, boolSign (omega p) ∂mu := by rfl
    _ = ∫ b, boolSign b ∂(mu.map fun omega : Omega => omega p) := by
      exact (integral_map (μ := mu) (φ := fun omega : Omega => omega p)
        (measurable_pi_apply p).aemeasurable
        ((measurable_of_finite boolSign).aestronglyMeasurable)).symm
    _ = ∫ b, boolSign b ∂coin := by rw [hmap]
    _ = 0 := integral_boolSign

/-- A single Rademacher coordinate is `1`-sub-Gaussian. -/
theorem hasSubgaussianMGF_eps (p : ℕ) :
    HasSubgaussianMGF (fun omega : Omega => eps omega p) (1 : NNReal) mu := by
  have hb : ∀ᵐ omega ∂mu, eps omega p ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_of_all _ fun omega => by
      unfold eps
      by_cases h : omega p <;> simp [h]
  convert
    (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := mu) (X := fun omega : Omega => eps omega p) (a := -1) (b := 1)
      (measurable_eps p).aemeasurable hb (integral_eps p)) using 1
  norm_num

/-- The Rademacher coordinate signs are independent. -/
theorem iIndepFun_eps :
    iIndepFun (fun p (omega : Omega) => eps omega p) mu := by
  simpa [Function.comp_def, eps_eq_boolSign] using
    (iIndepFun_coordinates.comp
      (fun _p => boolSign)
      (fun _p => measurable_of_finite boolSign))

/-- Weighted Rademacher coordinates are sub-Gaussian with variance proxy equal
to the squared weight. -/
theorem hasSubgaussianMGF_weighted_eps (a : ℕ → ℝ) (p : ℕ) :
    HasSubgaussianMGF (fun omega : Omega => -(a p) * eps omega p)
      (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal) mu := by
  have h := (hasSubgaussianMGF_eps p).const_mul (-(a p))
  have h1 := (mul_one (M := NNReal) ⟨(-(a p)) ^ 2, sq_nonneg (-(a p))⟩) ▸ h
  simpa using h1

@[simp] theorem abs_eps (omega : Omega) (p : ℕ) :
    |eps omega p| = 1 := by
  unfold eps
  by_cases h : omega p <;> simp [h]

/-- A finite weighted Rademacher linear form over coordinate signs. -/
noncomputable def epsLinearForm (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) : ℝ :=
  ∑ p ∈ s, a p * eps omega p

/-- Flip exactly the coordinates in a finite fresh sign set. -/
def freshSignFlip (s : Finset ℕ) (omega : Omega) : Omega :=
  fun p => if p ∈ s then !omega p else omega p

/-- The finite fresh-sign flip is measurable. -/
theorem measurable_freshSignFlip (s : Finset ℕ) :
    Measurable (freshSignFlip s) := by
  let flipCoord : (p : ℕ) → Bool → Bool := fun p b => if p ∈ s then !b else b
  change Measurable (fun omega : Omega => fun p => flipCoord p (omega p))
  exact Measurable.of_eval fun p =>
    (measurable_of_finite (flipCoord p)).comp (measurable_pi_apply p)

/-- The one-coordinate Boolean flip preserves the fair coin law. -/
theorem coin_map_not : coin.map (fun b : Bool => !b) = coin := by
  ext t ht
  by_cases hf : false ∈ t <;> by_cases htmem : true ∈ t <;>
    simp [Measure.map_apply (measurable_of_finite fun b : Bool => !b) ht, coin, hf, htmem]

/-- Flipping finitely many fresh signs preserves the infinite product coin
law. -/
theorem measurePreserving_freshSignFlip (s : Finset ℕ) :
    MeasurePreserving (freshSignFlip s) mu mu := by
  let flipCoord : (p : ℕ) → Bool → Bool := fun p b => if p ∈ s then !b else b
  refine ⟨measurable_freshSignFlip s, ?_⟩
  change Measure.map (fun omega : Omega => fun p => flipCoord p (omega p))
      (Measure.infinitePi fun _ : ℕ => coin) = Measure.infinitePi fun _ : ℕ => coin
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => coin)
    (fun p => measurable_of_finite (flipCoord p))]
  congr 1
  funext p
  dsimp [flipCoord]
  by_cases hp : p ∈ s
  · simp [hp, coin_map_not]
  · simp [hp]

@[simp] theorem eps_freshSignFlip_of_mem
    (s : Finset ℕ) (omega : Omega) {p : ℕ} (hp : p ∈ s) :
    eps (freshSignFlip s omega) p = -eps omega p := by
  unfold freshSignFlip eps
  simp [hp]
  cases omega p <;> simp

@[simp] theorem eps_freshSignFlip_of_notMem
    (s : Finset ℕ) (omega : Omega) {p : ℕ} (hp : p ∉ s) :
    eps (freshSignFlip s omega) p = eps omega p := by
  simp [freshSignFlip, eps, hp]

/-- Finite weighted Rademacher linear forms are measurable. -/
theorem measurable_epsLinearForm (s : Finset ℕ) (a : ℕ → ℝ) :
    Measurable fun omega : Omega => epsLinearForm s a omega := by
  unfold epsLinearForm
  exact Finset.measurable_sum _ fun p _ => (measurable_eps p).const_mul (a p)

/-- A positively weighted coordinate sign is sub-Gaussian with variance proxy
equal to the squared weight. -/
theorem hasSubgaussianMGF_pos_weighted_eps (a : ℕ → ℝ) (p : ℕ) :
    HasSubgaussianMGF (fun omega : Omega => a p * eps omega p)
      (⟨(a p) ^ 2, sq_nonneg (a p)⟩ : NNReal) mu := by
  have h := (hasSubgaussianMGF_eps p).const_mul (a p)
  exact (mul_one (M := NNReal) ⟨(a p) ^ 2, sq_nonneg (a p)⟩) ▸ h

/-- Hoeffding upper-tail bound for a finite weighted Rademacher linear form. -/
theorem measure_epsLinearForm_ge_le
    (s : Finset ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {omega | u ≤ epsLinearForm s a omega} ≤
      Real.exp (-u ^ 2 / (2 * (∑ p ∈ s, a p ^ 2))) := by
  have h :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (μ := mu)
      (X := fun p (omega : Omega) => a p * eps omega p)
      (c := fun p => NNReal.mk ((a p) ^ 2) (sq_nonneg (a p)))
      (s := s)
      (h_indep := by
        simpa [Function.comp_def] using
          (iIndepFun_eps.comp
            (fun p x => a p * x)
            (fun p => measurable_const_mul (a p))))
      (h_subG := by
        intro p _hp
        exact hasSubgaussianMGF_pos_weighted_eps a p)
      (ε := u) hu
  simpa [epsLinearForm] using h

/-- Hoeffding lower-tail bound for a finite weighted sum of independent
Rademacher coordinates, stated as an upper tail for the negated sum. -/
theorem measure_weighted_eps_neg_sum_ge_le
    (s : Finset ℕ) (a : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {omega | u ≤ ∑ p ∈ s, (-(a p) * eps omega p)} ≤
      Real.exp (-u ^ 2 / (2 * (∑ p ∈ s, a p ^ 2))) := by
  have h :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (μ := mu) (X := fun p (omega : Omega) => -(a p) * eps omega p)
      (c := fun p => NNReal.mk ((a p) ^ 2) (sq_nonneg (a p)))
      (s := s)
      (h_indep := by
        simpa [Function.comp_def] using
          (iIndepFun_eps.comp
            (fun p x => -(a p) * x)
            (fun p => measurable_const_mul (-(a p)))))
      (h_subG := by
        intro p _hp
        exact hasSubgaussianMGF_weighted_eps a p)
      (ε := u) hu
  simpa using h

end Problem1144
end Erdos

end
end

/-! ### Upstream module `Erdos/Problem524/BinaryDigits.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/BinaryDigits.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set Erdos.Problem1144
open scoped _root_.ENNReal BigOperators

namespace Erdos.Problem524

/-- Coordinate zero is the first digit. True encodes the lower half so that
the project's sign convention gives +1 on binary digit zero. -/
noncomputable def binaryCode (x : ℝ) : ℕ → Bool
  | 0 => decide (x < 1/2)
  | k+1 => binaryCode (if x < 1/2 then 2*x else 2*x-1) k
termination_by k => k

private theorem measurable_digit (k : ℕ) : Measurable (fun x => binaryCode x k) := by
  induction k with
  | zero =>
    simp only [binaryCode]
    rw [show (fun x : ℝ => decide (x < 1/2)) = (fun x : ℝ => if x < 1/2 then true else false) from
      funext fun x => by simp]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  | succ k ih =>
    simp only [binaryCode]
    exact ih.comp (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) (by fun_prop))

theorem measurable_binaryCode : Measurable binaryCode :=
  Measurable.of_eval measurable_digit

private def prefixEvent (n : ℕ) (u : ℕ → Set Bool) : Set ℝ :=
  {x | x ∈ Ico 0 1 ∧ ∀ k < n, binaryCode x k ∈ u k}

private theorem measurable_prefix (n : ℕ) (u : ℕ → Set Bool) :
    MeasurableSet (prefixEvent n u) := by
  apply measurableSet_Ico.inter
  change MeasurableSet {x | ∀ k < n, binaryCode x k ∈ u k}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_digit i MeasurableSet.of_discrete

private theorem prefix_volume (n : ℕ) (u : ℕ → Set Bool) :
    volume (prefixEvent n u) = ∏ i ∈ Finset.range n, coin (u i) := by
  classical
  induction n generalizing u with
  | zero =>
    rw [show prefixEvent 0 u = Ico 0 1 by ext; simp [prefixEvent], Real.volume_Ico]
    simp
  | succ n ih =>
    let A := prefixEvent n (fun i => u (i+1))
    let L : Set ℝ := (fun x => 2*x) ⁻¹' A
    let R : Set ℝ := (fun x => 2*x-1) ⁻¹' A
    have splitE : prefixEvent (n+1) u =
        (if true ∈ u 0 then L else ∅) ∪ (if false ∈ u 0 then R else ∅) := by
      ext x
      have left (hx : x < 1/2) : x ∉ R := by
        intro h
        have hh := h.1.1
        change 0 ≤ 2*x-1 at hh
        linarith
      have right (hx : ¬x < 1/2) : x ∉ L := by
        intro h
        have hh := h.1.2
        change 2*x < 1 at hh
        linarith
      change (x ∈ Ico 0 1 ∧ ∀ k < n+1, binaryCode x k ∈ u k) ↔ _
      rw [Nat.forall_lt_succ_left]
      simp only [mem_union, mem_ite_empty_right]
      by_cases hx : x < 1/2
      · simp only [left hx, and_false, or_false, L, A, mem_preimage, prefixEvent,
          mem_ofPred_eq, mem_Ico, binaryCode, hx, ite_true, decide_true]
        grind
      · simp only [right hx, and_false, false_or, R, A, mem_preimage, prefixEvent,
          mem_ofPred_eq, mem_Ico, binaryCode, hx, ite_false, decide_false]
        grind
    have dis : Disjoint L R := Set.disjoint_left.mpr fun x hl hr => by
      have h1 := hl.1.2
      have h2 := hr.1.1
      change 2*x < 1 at h1
      change 0 ≤ 2*x-1 at h2
      linarith
    have volL : volume L = (1/2 : ℝ≥0∞) * volume A := by
      rw [show L = (fun x : ℝ => 2*x) ⁻¹' A from rfl, Real.volume_preimage_mul_left (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    have volR : volume R = (1/2 : ℝ≥0∞) * volume A := by
      change volume ((fun x : ℝ => 2*x) ⁻¹' ((fun y : ℝ => y + -1) ⁻¹' A)) = _
      rw [Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hmR : MeasurableSet R := (by fun_prop : Measurable (fun x : ℝ => 2*x-1))
      (measurable_prefix n _)
    rw [splitE, Finset.prod_range_succ', ← ih (fun i => u (i+1))]
    change _ = volume A * coin (u 0)
    by_cases ht : true ∈ u 0 <;> by_cases hf : false ∈ u 0 <;>
      simp [ht, hf, measure_union dis hmR, volL, volR, coin, add_mul, mul_comm]

theorem measurePreserving_binaryCode :
    MeasurePreserving binaryCode (volume.restrict (Ioo 0 1)) mu := by
  classical
  refine ⟨measurable_binaryCode, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  let n := s.sup id + 1
  have hs : s ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (s.le_sup (f := id) hi))
  let u := fun i => if i ∈ s then t i else univ
  have he : (binaryCode ⁻¹' (s : Set ℕ).pi t) ∩ Ico 0 1 = prefixEvent n u := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_pi, Finset.mem_coe, prefixEvent, mem_ofPred_eq]
    constructor
    · rintro ⟨h,hx⟩
      exact ⟨hx, fun i _ => by by_cases hi : i ∈ s <;> simp [u, hi, h i]⟩
    · rintro ⟨hx,h⟩
      exact ⟨fun i hi => by simpa [u, hi] using h i (Finset.mem_range.mp (hs hi)), hx⟩
  rw [restrict_Ioo_eq_restrict_Ico, Measure.map_apply measurable_binaryCode
    (.pi s.countable_toSet fun i _ => ht i), Measure.restrict_apply
      (measurable_binaryCode (.pi s.countable_toSet fun i _ => ht i)), he, prefix_volume]
  exact (Finset.prod_subset_one_on_sdiff hs (fun i hi => by
    simp only [u, ite_eq_right (Finset.mem_sdiff.mp hi).2, measure_univ])
    (fun i hi => by simp [u, hi])).symm

/-- Odd exponents change sign. The coordinate mask may have infinite support. -/
def flipMask (mask : ℕ → Bool) (w : Omega) : Omega := fun i => if mask i then !w i else w i

theorem measurePreserving_flipMask (mask : ℕ → Bool) : MeasurePreserving (flipMask mask) mu mu := by
  let f := fun i (b : Bool) => if mask i then !b else b
  have hm (i : ℕ) : Measurable (f i) := measurable_of_finite _
  refine ⟨Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  change (Measure.infinitePi fun _ : ℕ => coin).map (fun w i => f i (w i)) = _
  rw [Measure.infinitePi_map_pi _ hm]
  unfold mu
  congr 1
  funext i
  cases hi : mask i <;> simp [f, hi, coin_map_not]

/-- Coordinate i carries exponent i+1. -/
theorem eps_alternatingFlip (w : Omega) (i : ℕ) :
    eps (flipMask (fun j => decide (Odd (j+1))) w) i = (-1 : ℝ)^(i+1) * eps w i := by
  rcases Nat.even_or_odd (i+1) with h|h
  · simp [flipMask, eps, h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
  · cases hi : w i <;> simp [flipMask, eps, h, h.neg_one_pow, hi]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/UpperEnvelope.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/UpperEnvelope.lean
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Set Erdos.Problem1144

namespace Erdos.Problem524

noncomputable def polyMax (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x => |poly a n x|) '' Icc (-1) 1)

noncomputable def lilScale (n : ℕ) : ℝ := Real.sqrt (((2 : ℕ) : ℝ) * n * Real.log (Real.log n))

private theorem scale_grows : Tendsto lilScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

private theorem endpoint_le (a : ℕ → ℝ) (n : ℕ) : |partialSum a n| ≤ polyMax a n := by
  rw [← poly_one_eq_partialSum]
  apply le_csSup (isCompact_Icc.bddAbove_image (f := fun x => |poly a n x|) ?_)
  · exact ⟨1, by norm_num, rfl⟩
  · unfold poly
    fun_prop

/-- The usual two-sided scalar random-walk LIL, in eventual/frequent form. -/
def WalkLIL (a : ℕ → ℝ) : Prop :=
  (∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, |partialSum a n| ≤ c * lilScale n) ∧
  (∀ c : ℝ, c < 1 → ∃ᶠ n in atTop, c * lilScale n ≤ |partialSum a n|)

private theorem running_bound (a : ℕ → ℝ) {c : ℝ} (hc : 1 < c)
    (h : ∀ᶠ n in atTop, |partialSum a n| ≤ c * lilScale n) :
    ∀ᶠ n in atTop, ∀ m ≤ n, |partialSum a m| ≤ c * lilScale n := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (h.and ((hlog.eventually_ge_atTop 1).and (eventually_ge_atTop 1)))
  let B := ∑ m ∈ Finset.range K, |partialSum a m|
  filter_upwards [(scale_grows.const_mul_atTop (by linarith : 0 < c)).eventually_ge_atTop B]
    with n hn
  intro m hmn
  by_cases hm : K ≤ m
  · obtain ⟨hbound,hl,hpos⟩ := hK m hm
    have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hle : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hlo := Real.log_le_log hmp hle
    apply hbound.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (by gcongr : 2*(m:ℝ) ≤ 2*n)
      (Real.log_le_log (by linarith) hlo) (Real.log_nonneg hl) (by positivity)
  · exact (Finset.single_le_sum (fun i (_ : i ∈ Finset.range K) => abs_nonneg (partialSum a i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hm))).trans hn

theorem upperEnvelope_of_walkLIL (a : ℕ → ℝ) (h : WalkLIL a)
    (ha : WalkLIL (fun k => (-1 : ℝ) ^ k * a k)) :
    limsup (fun n => polyMax a n / lilScale n) atTop = 1 := by
  have upper (c : ℝ) (hc : 1 < c) :
      ∀ᶠ n in atTop, polyMax a n / lilScale n ≤ c := by
    filter_upwards [running_bound a hc (h.1 c hc), running_bound _ hc (ha.1 c hc),
      scale_grows.eventually_gt_atTop 0] with n hn hna hp
    apply (div_le_iff₀ hp).mpr
    apply csSup_le
    · exact ⟨_, ⟨1, by norm_num, rfl⟩⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact abs_poly_le_of_two_partial_bounds a n hx.1 hx.2 hn hna
  apply le_antisymm
  · apply le_of_forall_gt
    intro c hc
    obtain ⟨d,hd,hdc⟩ := exists_between hc
    exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n =>
      div_nonneg ((abs_nonneg _).trans (endpoint_le a n)) (Real.sqrt_nonneg _))
      (upper d hd)).trans_lt hdc
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨d,hcd,hd⟩ := exists_between hc
    apply hcd.trans_le
    apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le (upper 2 (by norm_num)))
    exact ((h.2 d hd).and_eventually (scale_grows.eventually_gt_atTop 0)).mono fun n hh =>
      (le_div_iff₀ hh.2).mpr (hh.1.trans (endpoint_le a n))

/-- Exponent 1 uses coordinate 0, the first binary digit. -/
def coefficients (w : Omega) (k : ℕ) : ℝ := if k = 0 then 0 else eps w (k-1)

/-- The sole stochastic premise is the ordinary scalar walk LIL on fair coins. -/
theorem binary_upperEnvelope_of_walkLIL (h : ∀ᵐ w ∂mu, WalkLIL (coefficients w)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 := by
  let mask := fun j : ℕ => decide (Odd (j+1))
  apply measurePreserving_binaryCode.quasiMeasurePreserving.ae (p := fun w =>
    limsup (fun n => polyMax (coefficients w) n / lilScale n) atTop = 1)
  filter_upwards [h, (measurePreserving_flipMask mask).quasiMeasurePreserving.ae h] with w hw hf
  apply upperEnvelope_of_walkLIL _ hw
  convert hf using 1
  funext k
  cases k with
  | zero => simp [coefficients]
  | succ k => simp [coefficients, mask, eps_alternatingFlip]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem1144/Targets.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/Targets.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/PositiveProbabilityLimsup.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/PositiveProbabilityLimsup.lean
-/

namespace Erdos
namespace Problem1144

/-!
# Positive probability plus zero-one

The localized large-fluctuation argument does not need summably small failure
probabilities once its limsup success event is known to be a tail event.  A
uniform positive lower bound for the individual success probabilities already
gives the limsup event positive probability; a zero-one law then upgrades this
to probability one.
-/

end Problem1144
end Erdos

end

/-! ### Upstream module `Erdos/Problem1144/PositiveBlockCertificate.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/PositiveBlockCertificate.lean
-/

namespace Erdos
namespace Problem1144

/-! ## Conditional positive-probability closure -/

end Problem1144
end Erdos

end

/-! ### Upstream module `Erdos/Problem1144/HarperBlock.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperBlock.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/Multiplicativity.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/Multiplicativity.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/HarperDecomposition.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperDecomposition.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/HarperProcess.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperProcess.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateGaussianReplacement.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateGaussianReplacement.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
namespace Erdos.Problem1144

/-- The absolute third moment appearing in the one-coordinate replacement
is a finite universal constant. -/
theorem candidate_integrable_gaussian_abs_cube :
    Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) (3 : ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal (3 : NNReal)
  simpa only [Real.norm_eq_abs, id_eq] using h.integrable_norm_pow (by norm_num : 3 ≠ 0)

end Erdos.Problem1144

end
end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateGaussianIteration.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateGaussianIteration.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped BigOperators _root_.ENNReal

namespace Erdos.Problem1144

/-- The fair real sign law used for the fresh scalar coordinates. -/
noncomputable def candidateRademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

instance candidateRademacherLaw_isProbabilityMeasure : IsProbabilityMeasure candidateRademacherLaw where
  measure_univ := by simp [candidateRademacherLaw, ENNReal.inv_two_add_inv_two]

theorem candidate_integral_rademacher (f : ℝ → ℝ) :
    (∫ x, f x ∂candidateRademacherLaw) = (f 1 + f (-1)) / 2 := by
  have hi (x : ℝ) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (f := f) (by simp)).smul_measure (by norm_num)
  rw [candidateRademacherLaw, integral_add_measure (hi 1) (hi (-1)),
    integral_smul_measure, integral_smul_measure]
  simp
  ring

end Erdos.Problem1144

end
end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateGaussianSmoothing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateGaussianSmoothing.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
namespace Erdos.Problem1144

/-- The Leibniz rule sums to a power of the sum of coordinate bounds. This
is the dimension-independent estimate needed for product smoothing. -/
theorem candidate_iteratedDeriv_prod_bound {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (q : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ q (f i))
    (hb : ∀ i ∈ s, ∀ k ≤ q, ∀ t, |iteratedDeriv k (f i) t| ≤ r i ^ k)
    (k : ℕ) (hk : k ≤ q) (t : ℝ) :
    |iteratedDeriv k (fun x => ∏ i ∈ s, f i x) t| ≤ (∑ i ∈ s, r i) ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [iteratedDeriv_const]
  | @insert i s hi ih =>
      have hfi := hf i (Finset.mem_insert_self _ _)
      have hfs : ∀ j ∈ s, ContDiff ℝ q (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hbs : ∀ j ∈ s, ∀ l ≤ q, ∀ x, |iteratedDeriv l (f j) x| ≤ r j ^ l :=
        fun j hj => hb j (Finset.mem_insert_of_mem hj)
      have hfp : ContDiff ℝ q (fun x => ∏ j ∈ s, f j x) := contDiff_prod hfs
      have he : (fun x => ∏ j ∈ insert i s, f j x) =
          (fun x => f i x * ∏ j ∈ s, f j x) := by
        funext x
        exact Finset.prod_insert hi
      rw [he, iteratedDeriv_fun_mul
        (hfi.of_le (by exact_mod_cast hk)).contDiffAt
        (hfp.of_le (by exact_mod_cast hk)).contDiffAt,
        Finset.sum_insert hi, add_pow]
      calc
        _ ≤ ∑ j ∈ Finset.range (k + 1),
            |(k.choose j : ℝ) * iteratedDeriv j (f i) t *
              iteratedDeriv (k - j) (fun x => ∏ l ∈ s, f l x) t| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (k + 1), r i ^ j * (∑ l ∈ s, r l) ^ (k - j) *
            (k.choose j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          have hleft := hb i (Finset.mem_insert_self _ _) j (hjk.trans hk) t
          have hright := ih hfs hbs (k - j) ((Nat.sub_le _ _).trans hk)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc
            _ ≤ (k.choose j : ℝ) * r i ^ j * (∑ l ∈ s, r l) ^ (k - j) := by
              gcongr
              exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hr i) _)
            _ = _ := by ring

/-- A selected absolute-maximum test obtained by multiplying fixed
one-dimensional bumps. -/
noncomputable def candidateAbsoluteMaxSmooth {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) (J : Finset ι) (x : ι → ℝ) : ℝ :=
  1 - ∏ i ∈ J, b (x i)

theorem candidateAbsoluteMaxSmooth_mem_Icc {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) (J : Finset ι) (x : ι → ℝ) :
    candidateAbsoluteMaxSmooth b J x ∈ Icc 0 1 := by
  have h0 : 0 ≤ ∏ i ∈ J, b (x i) := Finset.prod_nonneg fun _ _ => b.nonneg
  have h1 : (∏ i ∈ J, b (x i)) ≤ 1 := Finset.prod_le_one₀
    (fun _ _ => b.nonneg) (fun _ _ => b.le_one)
  constructor <;> dsimp [candidateAbsoluteMaxSmooth] <;> linarith

theorem candidateAbsoluteMaxSmooth_eq_zero {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) (J : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ J, |x i| ≤ b.rIn) : candidateAbsoluteMaxSmooth b J x = 0 := by
  have hb : ∀ i ∈ J, b (x i) = 1 := by
    intro i hi
    apply b.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hx i hi
  simp [candidateAbsoluteMaxSmooth, Finset.prod_eq_one hb]

theorem candidateAbsoluteMaxSmooth_eq_one {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) (J : Finset ι) (x : ι → ℝ)
    (hx : ∃ i ∈ J, b.rOut ≤ |x i|) : candidateAbsoluteMaxSmooth b J x = 1 := by
  obtain ⟨i, hi, hx⟩ := hx
  have hb : b (x i) = 0 := b.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using hx)
  simp [candidateAbsoluteMaxSmooth, Finset.prod_eq_zero (f := fun i => b (x i)) hi hb]

end Erdos.Problem1144

end
end

/-! ### Upstream module `Erdos/Problem524/FiniteLindeberg.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-! Fourth-order version of the finite-coordinate replacement of Problem1144.
The test is the complement of the product of scalar box cutoffs. -/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set Erdos.Problem1144
namespace Erdos.Problem524

/-- Global fourth-derivative control gives the exact quartic error after
subtracting the cubic Taylor polynomial, for either sign of the input. -/
theorem quarticTaylorBound
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {C : ℝ}
    (hC : ∀ x, |iteratedDeriv 4 f x| ≤ C) (x : ℝ) :
    |f x - (f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2 +
        (iteratedDeriv 3 f 0 / 6) * x ^ 3)| ≤
      C * |x| ^ 4 / 24 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : (0 : ℝ) ≠ x := Ne.symm hx
  have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) x) :=
    uniqueDiffOn_Icc (by simpa only [min_lt_max] using hx')
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 3) hx' hf.contDiffOn
  have hpoly : taylorWithinEval f 3 (uIcc (0 : ℝ) x) 0 x =
      f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2 +
        (iteratedDeriv 3 f 0 / 6) * x ^ 3 := by
    rw [taylorWithinEval_succ f 2, taylorWithinEval_succ f 1, taylorWithinEval_succ f 0,
      taylor_within_zero_eval]
    norm_num only [Nat.reduceAdd]
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).contDiffAt (left_mem_uIcc),
      iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt (left_mem_uIcc),
      iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).contDiffAt (left_mem_uIcc)]
    simp only [iteratedDeriv_one, smul_eq_mul]
    norm_num
    ring
  rw [hpoly] at hz
  rw [hz, abs_div, abs_mul, abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC z) (pow_nonneg (abs_nonneg x) 4)) (by norm_num)

/-- The absolute fourth moment appearing in the one-coordinate replacement
is a finite universal constant. -/
theorem integrableGaussianFourth :
    Integrable (fun x : ℝ => |x| ^ 4) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) (4 : ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal (4 : NNReal)
  simpa only [Real.norm_eq_abs, id_eq] using h.integrable_norm_pow (by norm_num : 4 ≠ 0)

/-- One actual Lindeberg replacement: a fair sign and a standard normal
have matching constant, linear, quadratic and cubic Taylor contributions. Only
their quartic errors survive. -/
theorem scalarReplacement
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {C D : ℝ}
    (hC : ∀ x, |iteratedDeriv 4 f x| ≤ C) (hD : ∀ x, |f x| ≤ D) :
    |(f 1 + f (-1)) / 2 - ∫ x, f x ∂gaussianReal 0 1| ≤
      (C / 24) * (1 + ∫ x : ℝ, |x| ^ 4 ∂gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let P : ℝ → ℝ := fun x => f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2 +
        (iteratedDeriv 3 f 0 / 6) * x ^ 3
  have hfi : Integrable f γ := Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable
    D (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hD x)
  have hxi : Integrable (fun x : ℝ => x) γ := by
    have h : MemLp (id : ℝ → ℝ) 1 γ := memLp_id_gaussianReal (1 : NNReal)
    exact h.integrable (by norm_num)
  have hx2i : Integrable (fun x : ℝ => x ^ 2) γ := by
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp
      (memLp_id_gaussianReal (2 : NNReal))
  have hx3i : Integrable (fun x : ℝ => x ^ 3) γ := by
    apply (integrable_norm_iff (by fun_prop)).mp
    simpa [Real.norm_eq_abs, abs_pow, γ] using candidate_integrable_gaussian_abs_cube
  have hxthird : (∫ x : ℝ, x ^ 3 ∂γ) = 0 := by
    have hmap : γ.map (fun x : ℝ => -x) = γ := by simp [γ, gaussianReal_map_neg]
    have h := integral_map (μ := γ) (φ := fun x : ℝ => -x)
      measurable_neg.aemeasurable (f := fun x : ℝ => x ^ 3) (by fun_prop)
    rw [hmap] at h
    simp only [Odd.neg_pow (by decide : Odd 3), integral_neg] at h
    linarith
  have hPi : Integrable P γ :=
    (((integrable_const _).add (hxi.const_mul _)).add (hx2i.const_mul _)).add (hx3i.const_mul _)
  have hxmean : (∫ x : ℝ, x ∂γ) = 0 := integral_id_gaussianReal
  have hxsecond : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,
      integral_id_gaussianReal] at h
    simpa only [sub_zero, NNReal.coe_one] using h
  have hPmean : (∫ x, P x ∂γ) = f 0 + iteratedDeriv 2 f 0 / 2 := by
    dsimp only [P]
    rw [integral_add (f := fun x => f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2)
      (g := fun x => (iteratedDeriv 3 f 0 / 6) * x ^ 3)
      (((integrable_const _).add (hxi.const_mul _)).add (hx2i.const_mul _)) (hx3i.const_mul _),
      integral_const_mul (iteratedDeriv 3 f 0 / 6), hxthird,
      integral_add (f := fun x => f 0 + deriv f 0 * x)
        (g := fun x => (iteratedDeriv 2 f 0 / 2) * x ^ 2)
        ((integrable_const _).add (hxi.const_mul _)) (hx2i.const_mul _),
      integral_add (f := fun _ => f 0) (g := fun x => deriv f 0 * x)
        (integrable_const _) (hxi.const_mul _), integral_const,
      integral_const_mul, integral_const_mul, hxmean, hxsecond]
    simp
  have hR : |(f 1 + f (-1)) / 2 - (∫ x, P x ∂γ)| ≤ C / 24 := by
    have hp : (P 1 + P (-1)) / 2 = ∫ x, P x ∂γ := by rw [hPmean]; dsimp [P]; ring
    have h1 := quarticTaylorBound hf hC 1
    have hn := quarticTaylorBound hf hC (-1)
    change |f 1 - P 1| ≤ C * |(1 : ℝ)| ^ 4 / 24 at h1
    change |f (-1) - P (-1)| ≤ C * |(-1 : ℝ)| ^ 4 / 24 at hn
    norm_num at h1 hn
    rw [← hp]
    calc
      _ = |(f 1 - P 1) + (f (-1) - P (-1))| / 2 := by
        have he : (f 1 + f (-1)) / 2 - (P 1 + P (-1)) / 2 =
            ((f 1 - P 1) + (f (-1) - P (-1))) / 2 := by ring
        rw [he, abs_div]
        norm_num
      _ ≤ (|f 1 - P 1| + |f (-1) - P (-1)|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ ≤ C / 24 := by linarith
  have hG : |(∫ x, f x ∂γ) - ∫ x, P x ∂γ| ≤
      (C / 24) * ∫ x : ℝ, |x| ^ 4 ∂γ := by
    rw [← integral_sub hfi hPi]
    calc
      _ ≤ ∫ x, |f x - P x| ∂γ := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (C / 24) * |x| ^ 4 ∂γ := by
        apply integral_mono (hfi.sub hPi).abs
          (integrableGaussianFourth.const_mul _)
        intro x
        exact (quarticTaylorBound hf hC x).trans_eq (by ring)
      _ = _ := integral_const_mul _ _
  have h := abs_sub_le ((f 1 + f (-1)) / 2) (∫ x, P x ∂γ) (∫ x, f x ∂γ)
  rw [abs_sub_comm (∫ x, P x ∂γ)] at h
  dsimp only [γ] at hR hG h
  nlinarith

private def candidatePiSplit {n : ℕ} (i : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).trans
    MeasurableEquiv.prodComm

private theorem candidate_pi_integral_split {n : ℕ}
    (M : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ)
    (hF : Measurable F) {D : ℝ} (hD : ∀ x, |F x| ≤ D) :
    (∫ x, F x ∂Measure.pi M) =
      ∫ w, ∫ t, F (i.insertNth t w) ∂M i
        ∂Measure.pi (fun j : Fin n => M (i.succAbove j)) := by
  let e := candidatePiSplit i
  have hp : MeasurePreserving e (Measure.pi M)
      ((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) :=
    (measurePreserving_piFinSuccAbove M i).trans Measure.measurePreserving_swap
  have hm : Measurable (fun z => F (e.symm z)) := hF.comp e.symm.measurable
  have hi : Integrable (fun z => F (e.symm z))
      ((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) :=
    Integrable.of_bound hm.aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hD (e.symm z))
  calc
    _ = ∫ z, F (e.symm z) ∂((Measure.pi fun j : Fin n => M (i.succAbove j)).prod (M i)) := by
      simpa only [e.symm_apply_apply] using hp.integral_comp' (fun z => F (e.symm z))
    _ = _ := integral_prod _ hi

/-- One coordinate of an actual finite product is replaced using the proved
scalar Taylor estimate, and all other independent coordinates are integrated
out. The only test hypotheses are measurability, boundedness and C⁴ sections. -/
theorem coordinateReplacement {n : ℕ}
    (M : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    (i : Fin (n + 1)) (hMi : M i = candidateRademacherLaw)
    (F : (Fin (n + 1) → ℝ) → ℝ) (hF : Measurable F) {C D : ℝ}
    (hD : ∀ x, |F x| ≤ D)
    (hC4 : ∀ v, ContDiff ℝ 4 (fun t => F (Function.update v i t)))
    (hC : ∀ v t, |iteratedDeriv 4 (fun s => F (Function.update v i s)) t| ≤ C) :
    |(∫ x, F x ∂Measure.pi M) -
      ∫ x, F x ∂Measure.pi (Function.update M i (gaussianReal 0 1))| ≤
      (C / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
  classical
  let M' := Function.update M i (gaussianReal 0 1)
  let R : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n => M (i.succAbove j)
  let e := candidatePiSplit i
  have : ∀ j, IsProbabilityMeasure (M' j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [M', Function.update_self] using
        (inferInstance : IsProbabilityMeasure (gaussianReal 0 1))
    · simpa [M', hj] using (inferInstance : IsProbabilityMeasure (M j))
  have hrest : Measure.pi (fun j : Fin n => M' (i.succAbove j)) = R := by
    congr 1
    funext j
    simp [M', i.succAbove_ne j]
  have hsource := candidate_pi_integral_split M i F hF hD
  have htarget := candidate_pi_integral_split M' i F hF hD
  rw [hrest] at htarget
  simp only [M', Function.update_self] at htarget
  rw [hMi] at hsource
  have hi (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      Integrable (fun z : (Fin n → ℝ) × ℝ => F (e.symm z)) (R.prod ν) :=
    Integrable.of_bound (hF.comp e.symm.measurable).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hD (e.symm z))
  have hiR : Integrable (fun w => ∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) R :=
    (hi candidateRademacherLaw).integral_prod_left
  have hiG : Integrable (fun w => ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1) R :=
    (hi (gaussianReal 0 1)).integral_prod_left
  have hpoint (w : Fin n → ℝ) :
      |(∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) -
        ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1| ≤
      (C / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
    rw [candidate_integral_rademacher]
    have heq : (fun t => F (Function.update (i.insertNth 0 w) i t)) =
        (fun t => F (i.insertNth t w)) := by simp only [Fin.update_insertNth]
    apply scalarReplacement
      (f := fun t => F (i.insertNth t w)) (C := C) (D := D)
    · simpa only [heq] using hC4 (i.insertNth 0 w)
    · intro t
      simpa only [heq] using hC (i.insertNth 0 w) t
    · exact fun t => hD _
  rw [hsource, htarget]
  change |(∫ w, _ ∂R) - ∫ w, _ ∂R| ≤ _
  rw [← integral_sub hiR hiG]
  calc
    _ ≤ ∫ w, |(∫ t, F (i.insertNth t w) ∂candidateRademacherLaw) -
        ∫ t, F (i.insertNth t w) ∂gaussianReal 0 1| ∂R := abs_integral_le_integral_abs
    _ ≤ ∫ _w, (C / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) ∂R :=
      integral_mono (hiR.sub hiG).abs (integrable_const _) hpoint
    _ = _ := by simp

/-- Full finite-product Lindeberg replacement with the sum of the actual
coordinate fourth-derivative bounds. No Gaussian comparison or event estimate
is hidden in the hypotheses. -/
theorem finiteReplacement {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (C : Fin n → ℝ) {D : ℝ}
    (hD : ∀ x, |F x| ≤ D)
    (hC4 : ∀ i v, ContDiff ℝ 4 (fun t => F (Function.update v i t)))
    (hC : ∀ i v t, |iteratedDeriv 4 (fun s => F (Function.update v i s)) t| ≤ C i) :
    |(∫ x, F x ∂Measure.pi (fun _ : Fin n => candidateRademacherLaw)) -
      ∫ x, F x ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)| ≤
      ((∑ i, C i) / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
  classical
  cases n with
  | zero =>
      have hmeas : (fun _ : Fin 0 => candidateRademacherLaw) =
          (fun _ : Fin 0 => gaussianReal 0 1) := funext fun i => Fin.elim0 i
      rw [hmeas]
      simp
  | succ n =>
      let M : ℕ → Fin (n + 1) → Measure ℝ := fun k i =>
        if (i : ℕ) < k then gaussianReal 0 1 else candidateRademacherLaw
      have hM (k : ℕ) : ∀ i, IsProbabilityMeasure (M k i) := by
        intro i
        dsimp [M]
        split <;> infer_instance
      let E : ℕ → ℝ := fun k => ∫ x, F x ∂Measure.pi (M k)
      let c : ℕ → ℝ := fun k => if hk : k < n + 1 then C ⟨k, hk⟩ else 0
      have hzero : M 0 = fun _ => candidateRademacherLaw := by funext i; simp [M]
      have hlast : M (n + 1) = fun _ => gaussianReal 0 1 := by
        funext i
        simp [M, i.isLt]
      have hstep (k : ℕ) (hk : k < n + 1) :
          |E k - E (k + 1)| ≤ (c k / 24) *
            (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
        let i : Fin (n + 1) := ⟨k, hk⟩
        have hki : M k i = candidateRademacherLaw := by simp [M, i]
        have hupdate : M (k + 1) = Function.update (M k) i (gaussianReal 0 1) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [M, i]
          · have hjk : (j : ℕ) ≠ k := by
              intro h
              exact hj (Fin.ext h)
            simp [M, hj, show ((j : ℕ) < k + 1) ↔ (j : ℕ) < k by omega]
        have h := coordinateReplacement (M k) i hki F hF hD
          (hC4 i) (hC i)
        simpa only [E, hupdate, c, dite_eq_left hk, i] using h
      have hsum : (∑ k ∈ Finset.range (n + 1), c k) = ∑ i, C i := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [c]
        rw [dite_eq_left i.isLt]
      rw [← hzero, ← hlast]
      change |E 0 - E (n + 1)| ≤ _
      · rw [← Finset.sum_range_sub' E (n + 1)]
        calc
          _ ≤ ∑ k ∈ Finset.range (n + 1), |E k - E (k + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (n + 1), (c k / 24) *
              (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) := by
            apply Finset.sum_le_sum
            intro k hk
            exact hstep k (Finset.mem_range.mp hk)
          _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, hsum]

private theorem candidate_compactSupport_iteratedDeriv
    {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv

/-- A fixed smooth bump has one constant controlling its first four
derivatives. This constant depends only on the two radii. -/
theorem bumpDerivativeBound (b : ContDiffBump (0 : ℝ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k ≤ 4, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k := by
  have hex : ∀ k : Fin 5, ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv (k : ℕ) b t| ≤ C := by
    intro k
    have hc : Continuous (iteratedDeriv (k : ℕ) b) :=
      (b.contDiff : ContDiff ℝ (k : ℕ) b).continuous_iteratedDeriv' _
    simpa only [Real.norm_eq_abs] using
      (candidate_compactSupport_iteratedDeriv b.hasCompactSupport
        (k : ℕ)).exists_bound_of_continuous hc
  choose C hC using hex
  let B : ℝ := 1 + ∑ k : Fin 5, max 0 (C k)
  have hB : 1 ≤ B := by
    have hs : 0 ≤ ∑ k : Fin 5, max 0 (C k) := Finset.sum_nonneg fun _ _ => le_max_left _ _
    dsimp [B]
    linarith
  refine ⟨B, hB, ?_⟩
  intro k hk t
  by_cases hk0 : k = 0
  · subst k
    simpa only [iteratedDeriv_zero, pow_zero, abs_of_nonneg b.nonneg] using b.le_one (x := t)
  · let j : Fin 5 := ⟨k, by omega⟩
    have hj : C j ≤ B := by
      have hsum := Finset.single_le_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin 5))) =>
        le_max_left 0 (C l)) (Finset.mem_univ j)
      dsimp only [B]
      exact (le_max_right 0 (C j)).trans (hsum.trans (by linarith))
    exact (hC j t).trans (hj.trans (le_self_pow₀ hB hk0))

/-- The fourth derivative in any affine direction has a quartic `l¹` bound.
There is no factor exponential in the number of selected coordinates. -/
theorem smoothBoxSectionBound {ι : Type*}
    (b : ContDiffBump (0 : ℝ)) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ k ≤ 4, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k)
    (J : Finset ι) (z a : ι → ℝ) (t : ℝ) :
    |iteratedDeriv 4 (fun s => candidateAbsoluteMaxSmooth b J (fun i => z i + a i * s)) t| ≤
      B ^ 4 * (∑ i ∈ J, |a i|) ^ 4 := by
  have hf (i : ι) : ContDiff ℝ 4 (fun s => b (z i + a i * s)) :=
    b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hd (i : ι) (k : ℕ) (hk : k ≤ 4) (s : ℝ) :
      |iteratedDeriv k (fun t => b (z i + a i * t)) s| ≤ (B * |a i|) ^ k := by
    have hc : ContDiff ℝ k (fun t => b (z i + t)) :=
      b.contDiff.comp (contDiff_const.add contDiff_id)
    rw [iteratedDeriv_comp_const_mul hc (a i), iteratedDeriv_comp_const_add,
      abs_mul, abs_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hb k hk _) (pow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  have h := candidate_iteratedDeriv_prod_bound J
    (fun i s => b (z i + a i * s)) (fun i => B * |a i|)
    (fun i => mul_nonneg (by linarith) (abs_nonneg _)) 4
    (fun i _ => hf i) (fun i _ => hd i) 4 le_rfl t
  change |iteratedDeriv 4 (fun s => 1 - ∏ i ∈ J, b (z i + a i * s)) t| ≤ _
  rw [iteratedDeriv_const_sub (by norm_num), iteratedDeriv_neg, abs_neg]
  simpa only [← Finset.mul_sum, mul_pow] using h

private theorem candidate_linearForm_update {n : ℕ}
    (a v : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    (∑ p, a p * Function.update v j t p) =
      (∑ p ∈ Finset.univ.erase j, a p * v p) + a j * t := by
  classical
  have he : (fun p => a p * Function.update v j t p) =
      Function.update (fun p => a p * v p) j (a j * t) := by
    funext p
    by_cases hp : p = j
    · subst p
      simp
    · simp [hp]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ j)]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

theorem smoothBoxReplacement
    {n : ℕ} {ι : Type*} (b : ContDiffBump (0 : ℝ)) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ k ≤ 4, ∀ t : ℝ, |iteratedDeriv k b t| ≤ B ^ k)
    (J : Finset ι) (a : Fin n → ι → ℝ) :
    let F : (Fin n → ℝ) → ℝ := fun v =>
      candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
    |(∫ v, F v ∂Measure.pi (fun _ : Fin n => candidateRademacherLaw)) -
      ∫ v, F v ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)| ≤
      (B ^ 4 / 24) * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1) *
        ∑ p, (∑ i ∈ J, |a p i|) ^ 4 := by
  classical
  dsimp only
  let F : (Fin n → ℝ) → ℝ := fun v =>
    candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
  have hF : Measurable F := by
    unfold F candidateAbsoluteMaxSmooth
    apply measurable_const.sub
    apply Finset.measurable_prod
    intro i _
    exact (b.contDiff : ContDiff ℝ 4 b).continuous.measurable.comp
      (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p))
  have hD : ∀ v, |F v| ≤ 1 := by
    intro v
    have h := candidateAbsoluteMaxSmooth_mem_Icc b J (fun i => ∑ p, a p i * v p)
    exact (abs_le.mpr ⟨by linarith [h.1], h.2⟩)
  have hsection (j : Fin n) (v : Fin n → ℝ) :
      (fun t => F (Function.update v j t)) =
        (fun t => candidateAbsoluteMaxSmooth b J
          (fun i => (∑ p ∈ Finset.univ.erase j, a p i * v p) + a j i * t)) := by
    funext t
    unfold F
    congr 1
    funext i
    exact candidate_linearForm_update (fun p => a p i) v j t
  have hC4 (j : Fin n) (v : Fin n → ℝ) :
      ContDiff ℝ 4 (fun t => F (Function.update v j t)) := by
    rw [hsection]
    unfold candidateAbsoluteMaxSmooth
    apply contDiff_const.sub
    apply contDiff_prod
    intro i _
    exact b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hC (j : Fin n) (v : Fin n → ℝ) (t : ℝ) :
      |iteratedDeriv 4 (fun s => F (Function.update v j s)) t| ≤
        B ^ 4 * (∑ i ∈ J, |a j i|) ^ 4 := by
    rw [hsection]
    exact smoothBoxSectionBound b hB hb J _ _ t
  have h := finiteReplacement F hF
    (fun j => B ^ 4 * (∑ i ∈ J, |a j i|) ^ 4) hD hC4 hC
  rw [← Finset.mul_sum] at h
  exact h.trans_eq (by ring)

/-- Any ordered selection of distinct coordinates, including a reindexed fresh
block, has the source law of the replacement theorem. -/
theorem signBlockLaw {n : ℕ} (q : Fin n → ℕ) (hq : Function.Injective q) :
    MeasurePreserving (fun w i => eps w (q i)) mu
      (Measure.pi fun _ : Fin n => candidateRademacherLaw) := by
  have hm (i : Fin n) := measurable_eps (q i)
  refine ⟨Measurable.of_eval hm, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).mp
    (iIndepFun_eps.precomp hq)]
  congr 1
  funext i
  change mu.map (boolSign ∘ (fun w => w (q i))) = _
  have he : Measurable (fun w : Omega => w (q i)) := measurable_pi_apply _
  rw [← Measure.map_map (measurable_of_finite boolSign) he, map_eval_mu]
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  by_cases hp : (1 : ℝ) ∈ A <;> by_cases hn : (-1 : ℝ) ∈ A <;>
    simp [coin, boolSign, candidateRademacherLaw, Set.indicator, Set.preimage, hp, hn, add_comm]

/-- A closed box event pulled back along a finite array of linear forms. -/
def linearBox {n : ℕ} {ι : Type*} (J : Finset ι) (a : Fin n → ι → ℝ) (r : ℝ) :
    Set (Fin n → ℝ) := {v | ∀ i ∈ J, |∑ p, a p i * v p| ≤ r}

/-- With a fixed relative margin the constant is independent of the mesh, the
number of coefficients, and the array. Divide the array by the desired radius. -/
theorem linearBoxComparison {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {ι : Type} (J : Finset ι) (a : Fin n → ι → ℝ),
      let R := Measure.pi (fun _ : Fin n => candidateRademacherLaw)
      let G := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      let e := C * ∑ p, (∑ i ∈ J, |a p i|) ^ 4
      R.real (linearBox J a 1) ≤ G.real (linearBox J a (1+η)) + e ∧
      G.real (linearBox J a 1) ≤ R.real (linearBox J a (1+η)) + e := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 1+η, zero_lt_one, by linarith⟩
  obtain ⟨B,hB,hb⟩ := bumpDerivativeBound b
  let C := B ^ 4 / 24 * (1 + ∫ t : ℝ, |t| ^ 4 ∂gaussianReal 0 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n ι J a R G e
  let f := fun v : Fin n → ℝ => candidateAbsoluteMaxSmooth b J (fun i => ∑ p, a p i * v p)
  have hm (i : ι) : Measurable (fun v : Fin n → ℝ => ∑ p, a p i * v p) :=
    Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p)
  have hbox (r : ℝ) : MeasurableSet (linearBox J a r) := by
    simp only [linearBox, ofPred_forall]
    exact MeasurableSet.biInter J.countable_toSet fun i _ =>
      measurableSet_le (continuous_abs.measurable.comp (hm i)) measurable_const
  have hf : Measurable f := measurable_const.sub (Finset.measurable_prod _ fun i _ =>
    (b.contDiff : ContDiff ℝ 4 b).continuous.measurable.comp (hm i))
  have bounds (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P] :
      P.real (linearBox J a 1) ≤ 1 - ∫ v, f v ∂P ∧
        1 - ∫ v, f v ∂P ≤ P.real (linearBox J a (1+η)) := by
    have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun v => by
        have h := candidateAbsoluteMaxSmooth_mem_Icc b J (fun i => ∑ p, a p i * v p)
        exact (abs_of_nonneg h.1).le.trans h.2)
    have hd : (∫ v, 1 - f v ∂P) = 1 - ∫ v, f v ∂P := by
      rw [integral_sub (integrable_const _) hi]
      simp
    rw [← integral_indicator_one (hbox 1), ← integral_indicator_one (hbox (1+η)), ← hd]
    constructor
    · apply integral_mono ((integrable_const _).indicator (hbox 1)) ((integrable_const _).sub hi)
      intro v
      simp only [Pi.sub_apply]
      by_cases h : v ∈ linearBox J a 1
      · rw [indicator_of_mem h, show f v = 0 from
          candidateAbsoluteMaxSmooth_eq_zero b J _ h, sub_zero]
        exact le_rfl
      · rw [indicator_of_notMem h]
        exact sub_nonneg.mpr (candidateAbsoluteMaxSmooth_mem_Icc b J _).2
    · apply integral_mono ((integrable_const _).sub hi)
        ((integrable_const _).indicator (hbox (1+η)))
      intro v
      simp only [Pi.sub_apply]
      by_cases h : v ∈ linearBox J a (1+η)
      · rw [indicator_of_mem h]
        exact sub_le_self _ (candidateAbsoluteMaxSmooth_mem_Icc b J _).1
      · rw [indicator_of_notMem h]
        simp only [linearBox, mem_ofPred_eq, not_forall, not_le] at h
        obtain ⟨i, hi, hgt⟩ := h
        rw [show f v = 1 from candidateAbsoluteMaxSmooth_eq_one b J _ ⟨i, hi, hgt.le⟩]
        simp
  have swap := smoothBoxReplacement b hB hb J a
  change |(∫ v, f v ∂R) - ∫ v, f v ∂G| ≤ e at swap
  have hR := bounds R
  have hG := bounds G
  constructor <;> linarith [(abs_le.mp swap).1, (abs_le.mp swap).2, hR.1, hR.2, hG.1, hG.2]

/-- The numerical fourth-order budget for normalized mesh columns.
Scaling a fixed bump by the threshold amounts to scaling the columns by its inverse. -/
theorem meshQuarticBudget {n : ℕ} (hn : 0 < n) {ι : Type*}
    (J : Finset ι) (a : Fin n → ι → ℝ) {B : ℝ}
    (h : ∀ p i, i ∈ J → |a p i| ≤ B / Real.sqrt n) :
    (∑ p, (∑ i ∈ J, |a p i|) ^ 4) ≤ ((J.card : ℝ) * B) ^ 4 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _p : Fin n, ((J.card : ℝ) * (B / Real.sqrt n)) ^ 4 := by
      apply Finset.sum_le_sum
      intro p _
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) _ 4
      simpa using Finset.sum_le_sum (s := J) (h p)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, div_pow, show Real.sqrt (n:ℝ)^4 = (n:ℝ)^2 by
        rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hn'.le]]
      field_simp

/-- The right Riemann sum for the decreasing exponential has no endpoint loss. -/
private theorem exp_sum_bound (m : ℕ) (d : ℝ) :
    (∑ k ∈ Finset.range m, Real.exp (-d * (k+1))) * d ≤ 1 - Real.exp (-d * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d)
      (Real.exp_pos (-d * (m+1))).le
    rw [← Real.exp_add, show -d * ((m:ℝ)+1) + d = -d*m by ring] at h
    linarith

/-- A signed row of the endpoint profile. Coordinate 0 has polynomial degree 1. -/
noncomputable def profileWeight (sign : ℕ → ℝ) (n : ℕ) (T : ℝ) (k : ℕ) :=
  sign k * Real.exp (-(T / n) * (k+1)) / Real.sqrt n

/-- The squared row weights on any prefix obey the right-endpoint integral bound. -/
theorem profile_energy (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {T : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range m, profileWeight sign n T k ^ 2) * (2*T) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he (k : ℕ) : profileWeight sign n T k ^ 2 =
      Real.exp (-(2*T / n) * (k+1)) / n := by
    have hs : sign k ^ 2 = 1 := by rw [← sq_abs, hsg]; norm_num
    rw [profileWeight, div_pow, mul_pow, hs, one_mul, Real.sq_sqrt hn'.le,
      pow_two, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [← Finset.sum_div, div_mul_eq_mul_div, mul_div_assoc]
  exact (exp_sum_bound m (2*T/n)).trans (sub_le_self _ (Real.exp_pos _).le)

/-- The Abel step for truncation is pathwise and applies to either coefficient law. -/
theorem profile_le_of_prefix_bounds_of_length (c sign : ℕ → ℝ) (n M : ℕ) {T t u : ℝ} (ht : T ≤ t)
    (h : ∀ m ≤ M, |∑ k ∈ Finset.range m, profileWeight sign n T k * c k| ≤ u) :
    |∑ k ∈ Finset.range M, profileWeight sign n t k * c k| ≤ u := by
  let b := fun k : ℕ => profileWeight sign n T (k-1) * c (k-1)
  let x := Real.exp (-(t-T)/n)
  have hmax := abs_poly_le_of_partial_bound b M (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))
    (x := x) (B := u) (fun m hm => by simpa [partialSum, b] using h m hm)
  convert hmax using 2
  unfold poly
  apply Finset.sum_congr rfl
  intro k _
  simp only [b, Nat.add_sub_cancel, profileWeight, x, ← Real.exp_nat_mul]
  rw [show -(t/(n:ℝ))*((k:ℝ)+1) =
    -(T/n)*(k+1) + (↑(k+1 : ℕ):ℝ)*(-(t-T)/n) by push_cast; ring, Real.exp_add]
  ring

/-- The Abel step for truncation is pathwise and applies to either coefficient law. -/
theorem profile_le_of_prefix_bounds (c sign : ℕ → ℝ) (n : ℕ) {T t u : ℝ} (ht : T ≤ t)
    (h : ∀ m ≤ n, |∑ k ∈ Finset.range m, profileWeight sign n T k * c k| ≤ u) :
    |∑ k ∈ Finset.range n, profileWeight sign n t k * c k| ≤ u :=
  profile_le_of_prefix_bounds_of_length c sign n n ht h

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem520/Bonami.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/Bonami.lean
-/

end

/-! ### Upstream module `Erdos/Problem520/Model.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/Model.lean
-/

end

/-! ### Upstream module `Erdos/Problem520/FreshExpansion.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/FreshExpansion.lean
-/

end

/-! ### Upstream module `Erdos/Problem520/BonamiModel.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/BonamiModel.lean
-/

end

/-! ### Upstream module `Erdos/Problem520/ConditionalFiber.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/ConditionalFiber.lean
-/

end

/-! ### Upstream module `Erdos/Problem520/Doob.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/Doob.lean
-/

end

/-! ### Upstream module `Erdos/Problem520/FreshDoob.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/FreshDoob.lean
-/

namespace Erdos
namespace Problem520

/-!
# The finite fresh-prime Doob martingale

This file freezes every coordinate outside a prime block `(a,b]`, puts the
finite product coin law on the remaining coordinates, and takes the canonical
Doob martingale of the terminal smooth sum.  In particular, no regular
conditional-probability API on the original infinite product space is needed.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/MinkowskiIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/MinkowskiIntegral.lean
-/

namespace Erdos
namespace Problem520

/-!
# Integral Minkowski inequality

This file records the nonnegative integral form of Minkowski's inequality
used when the `z`-integral in the thin-prime-block argument is moved outside
an `L^p` norm in the probability variable.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/ScalingIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/ScalingIntegral.lean
-/

end

/-! ### Upstream module `Erdos/Problem520/SmoothMartingale.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/SmoothMartingale.lean
-/

namespace Erdos
namespace Problem520

/-! # The smooth-prime martingale

For fixed `z`, the process `p ↦ Ψ ω z p` reveals the Rademacher
coordinates in their natural order.  This file records the concrete
adaptedness, square-integrability, and martingale statements needed to feed the
finite-time Doob estimate.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/RealSmooth.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/RealSmooth.lean
-/

namespace Erdos
namespace Problem520

/-!
# Real cutoffs for smooth sums

The paper integrates the step function `z ↦ Ψ(z,y)` over the positive real
axis.  The arithmetic development uses natural cutoffs, so this file supplies
the exact bridge via the natural floor.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/ThinEuler.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/ThinEuler.lean
-/

end

/-! ### Upstream module `Erdos/Problem520/ThinMomentAssembly.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/ThinMomentAssembly.lean
-/

namespace Erdos
namespace Problem520

/-!
# Analytic assembly of the thin-block moment estimate

This file isolates the paper-independent inequality chain in equations
(17)--(24).  The probability-fiber identification is deliberately an explicit
hypothesis: once a conditional moment has been represented on the finite fresh
Rademacher cube, `hdoob`, `hbonami`, and `hminkowski` are respectively the
fiberwise forms of Doob, Bonami, and integral Minkowski.  The rest of the
argument is proved here, including the inverse-square scaling, the exact finite
Euler product, and absorption into `exp (C * r / ell)`.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/Equation16.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/Equation16.lean
-/

namespace Erdos
namespace Problem520

/-!
# The concrete conditional thin-block moment estimate

This file joins the finite fresh-coordinate conditional expectation, Doob,
Bonami, inverse-square scaling, and thin Euler-product estimates.  The main
point of the first part is that the finite cube used in `FreshDoob` is not an
auxiliary probability model: it is exactly the conditional fiber of the
original infinite product measure over the old prime sigma algebra.
-/

/-! ## Real cutoffs and the integrated block energy -/

/-! ## Automatic inverse-square integrability -/

/-! ## Pointwise analytic assembly -/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/Equation16Helpers.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/Equation16Helpers.lean
-/

namespace Erdos
namespace Problem520

/-!
# Routine analytic helpers for equation (16)

This file keeps the finite-coordinate measurability and elementary
integrability facts separate from the probability/analytic assembly in
`Equation16`.  In particular, the smooth block energy only sees the prime
coordinates at most its right endpoint, hence it is automatically integrable
on the infinite product probability space.
-/

/-! ## Elementary inverse-square kernel integrability -/

/-! ## Fully assembled concrete block estimate -/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/NormalizedEnergy.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/NormalizedEnergy.lean
-/

namespace Erdos
namespace Problem520

/-!
# Caich's normalized Euler-product energy, on the Parseval side

Caich defines his energy from the vertical `L²` norm of the finite Euler
product.  His Dirichlet-series Parseval identity identifies that norm, up to
the factor `2 * π`, with the inverse-square smooth-sum energy below.  We use
the Parseval-side expression as the Lean definition.  This has two benefits:

* the exact comparison needed in equation (16) is elementary algebra;
* finite-coordinate measurability and integrability are immediate from the
  already formalized smooth Rademacher model.

The theorem `caichNormalizedEnergy_eq_rpow` records the paper's exact
power normalization.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/ExactEnergyMartingale.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/ExactEnergyMartingale.lean
-/

namespace Erdos
namespace Problem520

/-!
# An exactly normalized Parseval energy martingale

The deterministic normalizer used here is the finite Euler product

`Z(y) = ∏_{p ≤ y} (1 + 1 / p)`.

Unlike normalization by `log y`, this makes the conditional evolution of the
inverse-square smooth energy exact.  No Mertens asymptotic is involved in the
martingale identity itself.
-/

/-! ## Exact finite Walsh Parseval -/

/-! ## Euler normalizers -/

/-! ## Exact fresh-fiber second moments -/

/-! ## Exactly normalized energy -/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/OrthogonalMaximal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/OrthogonalMaximal.lean
-/

namespace Erdos
namespace Problem520

/-!
# Orthogonality and finite maximal inequalities

This file develops the unconditional `L²` input available for interpolation
of the squarefree Rademacher partial sums.  It deliberately uses only exact
orthogonality, and therefore also records the quantitative limit of what this
method can supply on a sparse test mesh.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperEulerProduct.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperEulerProduct.lean
-/

namespace Erdos
namespace Problem520

/-!
# The finite Rademacher Euler-product density

This file starts the kernel-level version of the Harper input.  It defines
the real density

`|prod_{p <= y} (1 + eps_p p^(-1/2-it))|^2`

without introducing complex powers, and proves its exact first-moment
normalization from the product measure.  The missing Harper estimate is a
*fractional* moment saving over this first-moment identity; it does not follow
from Jensen or ordinary finite-cube hypercontractivity.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperLogTaylor.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperLogTaylor.lean
-/

namespace Erdos
namespace Problem520

/-!
# Taylor control for one Rademacher Euler factor

This is the deterministic local analytic layer in the kernel-level Harper
specialization.  We use the complex prime term

`epsilon_p * p^(-1/2-it)`

and Mathlib's proved logarithm remainder estimate.  Restricting to `p >= 4`
makes its norm at most `1/2`, so the quadratic logarithmic approximation has
an explicit cubic error.  No probabilistic or prime-distribution input is
used in this file.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperTiltedLaw.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperTiltedLaw.lean
-/

namespace Erdos
namespace Problem520

/-!
# The finite tilted Rademacher product law

At a fixed height `t`, Harper tilts the fair Rademacher law by the squared
Euler product.  Since the product contains only finitely many prime
coordinates, the tilted law is again an explicit product law: the coin at
`p` has mass proportional to the one-prime squared Euler factor.

This file constructs that finite product measure and proves its exact
change-of-measure identity.  No asymptotic or prime-number input is used.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperTiltedMoments.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperTiltedMoments.lean
-/

namespace Erdos
namespace Problem520

/-!
# One-prime moments under Harper's tilted law

The exact change of measure is already in `HarperTiltedLaw`.  This file
computes the mean and variance of the linearized logarithmic increment and
combines those identities with the cubic Taylor estimate from
`HarperLogTaylor`.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperTiltedBounds.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperTiltedBounds.lean
-/

namespace Erdos
namespace Problem520

/-!
# Uniform bounds for Harper's tilted prime increments

The exact identities in `HarperTiltedMoments` become useful in a
Berry--Esseen or barrier argument only after their sizes are controlled
uniformly.  This file records those elementary estimates with explicit
constants.  In particular, primes at least `16` retain at least three
quarters of their fair-sign variance under the tilted law.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperCharacteristic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperCharacteristic.lean
-/

namespace Erdos
namespace Problem520

/-!
# Characteristic function of one tilted prime coordinate

For the linearized logarithmic increment at a fixed prime, this file centers
the coordinate by its exact tilted mean and expands its characteristic
function through second order.  The error is controlled explicitly by the
cubic absolute-moment envelope from `HarperTiltedBounds`.
-/

/-! ## Finite-block product factorization -/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperPrimeBlocks.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperPrimeBlocks.lean
-/

namespace Erdos
namespace Problem520

/-!
# Finite prime blocks under Harper's tilted law

This file accumulates the exact one-prime calculations from
`HarperTiltedMoments` over an arbitrary finite set of prime coordinates.
The resulting block has the expected additive mean and variance, while the
true logarithmic block differs from its quadratic approximation by the sum
of the deterministic cubic Taylor remainders.
-/

/-! ## Reusable prime-coordinate blocks -/

/-! ## Linearized block, mean, and variance -/

/-! ## True logarithmic blocks and cubic accumulation -/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperBlockSchedule.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperBlockSchedule.lean
-/

namespace Erdos
namespace Problem520

/-!
# A natural-number prime-block schedule for the Harper walk

For the fixed `q = 2/3` specialization needed by #520, it is convenient to
use the exact integer scales

`Y_j = 2^(16 * 2^j)`.

Then `Y_{j+1} = Y_j^2`, so every interval `(Y_j,Y_{j+1}]` has constant
logarithmic length.  The initial factor `16` keeps every prime in the walk
well inside the range where the one-prime Taylor and variance estimates are
uniform.  This avoids floors and real exponentiation in the block geometry.
-/

/-! ## Consecutive ranges of scheduled blocks -/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperCubicTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperCubicTail.lean
-/

namespace Erdos
namespace Problem520

/-!
# Explicit tail control for the cubic prime errors

The logarithmic Taylor remainder at `p` is on the scale `p^(-3/2)`.
The lemmas here compare its finite tail with the elementary integral of
`x^(-3/2)`, giving a bound of order `A^(-1/2)` uniformly in the upper
endpoint.  This is deliberately proved over all integers, so no prime
number theorem is involved.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperBlockGaussian.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperBlockGaussian.lean
-/

namespace Erdos
namespace Problem520

/-!
# Gaussian characteristic approximation for a finite tilted prime block

The one-prime characteristic estimate in `HarperCharacteristic` is first
accumulated with a finite-product perturbation lemma.  A second perturbation
replaces each factor `1 - q_p` by `exp (-q_p)`.  The product of the latter
factors is exactly the Gaussian characteristic function with the block
variance from `HarperPrimeBlocks`.
-/

/-! ## Deterministic finite-product estimates -/

/-! ## Prime quadratic factors -/

/-! ## Block characteristic versus Gaussian -/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperEsseen.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperEsseen.lean
-/

namespace Erdos
namespace Problem520

/-!
# An Esseen smoothing layer

This file isolates the deterministic smoothing step in a one-dimensional
Esseen argument.  The Fourier inversion estimate for a chosen band-limited
kernel can be supplied separately: once the convolved distribution functions
are within `ε`, the theorem below transfers that estimate to the original
distribution functions.  The loss is explicit and contains the standard
absorption factor `1 - 2 * α`, where `α` is the mass of the smoothing kernel
outside its central window.
-/

/-! ## Kolmogorov distance for bounded real functions -/

/-! ## Smoothing by an additive noise law -/

/-! ## Probability-measure specialization -/

/-! ## The low-frequency Esseen integral -/

/-! ## Direct interface to the Harper prime block -/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperCDFProduct.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperCDFProduct.lean
-/

namespace Erdos
namespace Problem520

/-!
# From one-block CDF bounds to finite rectangle bounds

The Gaussian replacement is proved one scheduled prime block at a time.
This file records the elementary bookkeeping needed to use those estimates
simultaneously: a Kolmogorov bound controls every half-open interval, and
finite products of interval probabilities lose only the sum of the
one-block errors.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperBlockLaw.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperBlockLaw.lean
-/

namespace Erdos
namespace Problem520

/-!
# Probability laws of scheduled centered blocks

This module packages the centered prime-block sum as an honest pushforward
probability measure.  Its characteristic function is exactly the finite
product already estimated in `HarperBlockGaussian`; the comparison Gaussian
has exactly the block variance computed in `HarperPrimeBlocks`.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperBlockIndependence.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperBlockIndependence.lean
-/

section

open _root_.Finset _root_.MeasureTheory Measure _root_.ProbabilityTheory
namespace Erdos
namespace Problem520

/-!
# Independence of disjoint scheduled blocks

The tilted cube is a product over prime coordinates.  We first record the
general fact that an independent family remains independent after its
coordinates are grouped into dependent-indexed tuples.  Scheduled prime
blocks are disjoint, so their centered sums are then mutually independent,
not merely pairwise independent.
-/

/-- Curry an independent family into independent groups.  This is the
reverse direction to Mathlib's `iIndepFun_uncurry` and follows by transporting
the joint product law through `MeasurableEquiv.piCurry`. -/
theorem iIndepFun_piCurry_of_iIndepFun
    {Ω ι : Type*} {β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : ι → Type*}
    (Z : (p : (i : ι) × κ i) → Ω → β)
    (hZmeas : ∀ p, Measurable (Z p))
    (hZ : iIndepFun Z P) :
    iIndepFun (fun i omega j ↦ Z ⟨i, j⟩ omega) P := by
  let jointZ : Ω → ((p : (i : ι) × κ i) → β) :=
    fun omega p ↦ Z p omega
  let groupedZ : (i : ι) → Ω → (κ i → β) :=
    fun i omega j ↦ Z ⟨i, j⟩ omega
  let jointGroupedZ : Ω → ((i : ι) → κ i → β) :=
    fun omega i j ↦ Z ⟨i, j⟩ omega
  let B : (i : ι) → κ i → Type := fun _i _j ↦ β
  let e := MeasurableEquiv.piCurry B
  let marginal : (p : (i : ι) × κ i) → Measure β :=
    fun p ↦ P.map (Z p)
  have hjointMeas : Measurable jointZ := by
    exact measurable_pi_iff.mpr hZmeas
  have hgroupMeas : ∀ i, Measurable (groupedZ i) := by
    intro i
    exact measurable_pi_iff.mpr fun j ↦ hZmeas ⟨i, j⟩
  have hmarginal : ∀ p, IsProbabilityMeasure (marginal p) := fun p ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZmeas p).aemeasurable .univ]; simp⟩
  have : ∀ p : (i : ι) × κ i, IsProbabilityMeasure (marginal p) := hmarginal
  have hjointLaw : P.map jointZ = infinitePi marginal := by
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hZmeas).mp hZ
  have hgroupLaw (i : ι) :
      P.map (groupedZ i) =
        infinitePi (fun j : κ i ↦ marginal (Sigma.mk i j)) := by
    have hinj : Function.Injective (fun j : κ i ↦ Sigma.mk i j) := by
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp hab).2
    have hi : iIndepFun (fun j : κ i ↦ Z (Sigma.mk i j)) P :=
      iIndepFun.precomp hinj hZ
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun j ↦ hZmeas (Sigma.mk i j))).mp hi
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hgroupMeas]
  change P.map jointGroupedZ = infinitePi (fun i ↦ P.map (groupedZ i))
  calc
    P.map jointGroupedZ = (P.map jointZ).map
        e := by
      rw [Measure.map_map e.measurable hjointMeas]
      apply Measure.map_congr
      exact ae_of_all P fun omega ↦ by
        ext i j
        rfl
    _ = (infinitePi marginal).map
        e := by
      rw [hjointLaw]
    _ = infinitePi (fun i ↦
          infinitePi (fun j : κ i ↦ marginal (Sigma.mk i j))) := by
      exact infinitePi_map_piCurry
        (X := B) (fun i j ↦ marginal (Sigma.mk i j))
    _ = infinitePi (fun i ↦ P.map (groupedZ i)) := by
      congr 1
      funext i
      exact (hgroupLaw i).symm

/-- Sums over pairwise-disjoint finite sets of an independent real family
are mutually independent.  This packages the coordinate grouping needed by
the scheduled prime blocks. -/
theorem iIndepFun_finset_sum_of_pairwise_disjoint
    {Ω α ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (Z : α → Ω → ℝ) (hZmeas : ∀ a, Measurable (Z a))
    (hZ : iIndepFun Z P) (S : ι → Finset α)
    (hS : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    iIndepFun (fun i omega ↦ ∑ a ∈ S i, Z a omega) P := by
  let κ : ι → Type _ := fun i ↦ {a : α // a ∈ S i}
  let embed : (p : (i : ι) × κ i) → α := fun p ↦ p.2.1
  have hembed : Function.Injective embed := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    change a.1 = b.1 at hab
    by_cases hij : i = j
    · subst j
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hab))
    · exfalso
      apply (Finset.disjoint_left.mp (hS hij)) a.2
      rw [hab]
      exact b.2
  have hflat : iIndepFun (fun p ↦ Z (embed p)) P :=
    iIndepFun.precomp hembed hZ
  have hgroup : iIndepFun
      (fun i omega (a : κ i) ↦ Z a.1 omega) P := by
    exact iIndepFun_piCurry_of_iIndepFun
      (fun p ↦ Z (embed p)) (fun p ↦ hZmeas (embed p)) hflat
  have hsum := hgroup.comp
    (fun i (z : κ i → ℝ) ↦ ∑ a, z a)
    (fun i ↦ by fun_prop)
  apply hsum.congr
  intro i
  exact ae_of_all P fun omega ↦ by
    change (∑ a : κ i, Z a.1 omega) = ∑ a ∈ S i, Z a omega
    exact Finset.sum_coe_sort (S i) (fun a ↦ Z a omega)

end Problem520
end Erdos

end
end

/-! ### Upstream module `Erdos/Problem520/HarperGaussianBarrier.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperGaussianBarrier.lean
-/

namespace Erdos
namespace Problem520

/-!
# Elementary Gaussian barrier infrastructure

Harper's published proof invokes a sharp Gaussian ballot estimate after the
blockwise characteristic-function comparison.  For the upper bound needed by
#520, it is useful to isolate two considerably softer ingredients as well:

* a Gaussian endpoint interval has mass at most its length times the peak of
  the Gaussian density;
* a barrier event can be split according to whether its terminal distance
  from the barrier is small or large.

The latter split, combined with a positive superharmonic function for the
killed Gaussian walk, gives a polynomial survival saving without requiring
the sharp ballot constant.  This file starts that alternative route with the
fully explicit density and abstract splitting estimates.
-/

end Problem520
end Erdos

end

/-! ### Upstream module `Erdos/Problem520/HarperGaussianWalk.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem520/HarperGaussianWalk.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace Erdos
namespace Problem520

noncomputable section

/-!
# A killed standard-Gaussian walk

This file iterates the one-step superharmonic estimate from
`HarperGaussianBarrier`.  The recursion is the dynamic-programming value of
the affine terminal potential for a standard-Gaussian walk killed when its
distance from the barrier becomes negative.
-/

/-- The sum of `n` coordinates on the finite iid standard-Gaussian product
space is Gaussian with variance `n`. -/
theorem map_gaussianWalk_sum_eq (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map
        (fun omega ↦ ∑ i, omega i) =
      gaussianReal 0 (n : ℝ≥0) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_sum_pi_eq_prod]
  simp_rw [charFun_gaussianReal]
  rw [Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_fin, Pi.pow_apply]
  rw [charFun_gaussianReal]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-! ## Markov concatenation -/

/-! ## Constant-variance rescaling -/

/-! ## Deterministic moving upper barriers -/

end
end Problem520
end Erdos

end
end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateGaussianLowerTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateGaussianLowerTail.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set

namespace Erdos.Problem1144

/-- The standard normal density decreases on the nonnegative half-line. -/
theorem candidate_gaussianPDFReal_antitone_nonneg {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Integrating the standard normal density over `(x,x+1]` gives a concrete
positive lower bound for the upper tail at every nonnegative threshold. -/
theorem candidate_gaussianReal_tail_ge_pdf (x : ℝ) (hx : 0 ≤ x) :
    gaussianPDFReal 0 1 (x + 1) ≤ (gaussianReal 0 1).real (Ioi x) := by
  have hi : IntegrableOn (gaussianPDFReal 0 1) (Ioc x (x + 1)) :=
    (integrable_gaussianPDFReal 0 1).restrict
  calc
    gaussianPDFReal 0 1 (x + 1) =
        ∫ y in Ioc x (x + 1), gaussianPDFReal 0 1 (x + 1) := by
      rw [integral_const, measureReal_restrict_apply_univ,
        Real.volume_real_Ioc_of_le (by linarith)]
      simp
    _ ≤ ∫ y in Ioc x (x + 1), gaussianPDFReal 0 1 y := by
      apply integral_mono_ae (integrable_const _) hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact candidate_gaussianPDFReal_antitone_nonneg (hx.trans hy.1.le) hy.2
    _ = (gaussianReal 0 1).real (Ioc x (x + 1)) := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num),
        ENNReal.toReal_ofReal (integral_nonneg fun y ↦ gaussianPDFReal_nonneg 0 1 y)]
    _ ≤ (gaussianReal 0 1).real (Ioi x) := measureReal_mono fun _ hy ↦ hy.1

end Erdos.Problem1144

end
end

/-! ### Upstream module `Erdos/Problem524/WalkLIL.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Sharp scalar LIL for the fair-coin coefficients

For the eventual bound, reflect the suffix after the first crossing and apply
Hoeffding at the right endpoint of each geometric interval. For the frequent
bound, compare a single block with a normal variable using the fourth-order
box comparison. The Gaussian tail dominates a harmonic series while the
comparison errors are summable. Independence gives infinitely many crossings.
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter _root_.Set Erdos.Problem1144
open scoped _root_.ENNReal _root_.Topology
namespace Erdos.Problem524

private def walk (n : ℕ) (w : Omega) := ∑ j ∈ Finset.range n, eps w j

/-- The degree-`n` endpoint uses precisely the first `n` coin signs. -/
theorem partialSum_coefficients (w : Omega) (n : ℕ) :
    partialSum (coefficients w) n = ∑ j ∈ Finset.range n, eps w j := by
  simp [partialSum, coefficients]

private lemma meas_walk (n : ℕ) : Measurable (walk n) :=
  Finset.measurable_sum _ fun j _ => measurable_eps j

private def hit (t : ℝ) (m : ℕ) : Set Omega :=
  {w | t ≤ |walk m w| ∧ ∀ j < m, |walk j w| < t}

private lemma meas_hit (t : ℝ) (m : ℕ) : MeasurableSet (hit t m) := by
  apply MeasurableSet.inter (measurableSet_le measurable_const (meas_walk m).abs)
  change MeasurableSet {w | ∀ j < m, |walk j w| < t}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (meas_walk j).abs measurable_const

private lemma hit_disjoint (t : ℝ) : Pairwise (fun i j => Disjoint (hit t i) (hit t j)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro w hi hj
  rcases lt_or_gt_of_ne h with h | h
  · exact (hj.2 i h).not_ge hi.1
  · exact (hi.2 j h).not_ge hj.1

/-- Reflection after the first crossing bounds the running maximum by twice
the terminal two-sided tail. -/
private lemma maximal_tail (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    mu.real {w | ∃ j ≤ N, t ≤ |walk j w|} ≤
      4 * Real.exp (-t^2 / (2*N)) := by
  let T := {w | t ≤ |walk N w|}
  have hT : MeasurableSet T := measurableSet_le measurable_const (meas_walk N).abs
  let A := fun m => hit t m ∩ T
  have hA (m) : MeasurableSet (A m) := (meas_hit _ _).inter hT
  have href (m : ℕ) (hm : m ≤ N) : mu.real (hit t m) ≤ 2 * mu.real (A m) := by
    let s := Finset.Ico m N
    let F := freshSignFlip s
    have hold (j : ℕ) (hj : j ≤ m) (w : Omega) : walk j (F w) = walk j w := by
      unfold walk
      refine Finset.sum_congr rfl fun i hi => eps_freshSignFlip_of_notMem _ _ ?_
      simp only [s, Finset.mem_Ico, Finset.mem_range] at *
      omega
    have hr (w : Omega) : walk N (F w) + walk N w = 2 * walk m w := by
      have hs (v : Omega) := Finset.sum_range_add_sum_Ico (fun i => eps v i) hm
      change (∑ i ∈ Finset.range N, eps (F w) i) + _ = _
      unfold walk
      rw [← hs (F w), ← hs w, show (∑ i ∈ Finset.range m, eps (F w) i) = _ from hold m le_rfl w]
      have he : (∑ i ∈ s, eps (F w) i) = -(∑ i ∈ s, eps w i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi => eps_freshSignFlip_of_mem _ _ hi
      change _ + (∑ i ∈ s, eps (F w) i) + _ = _
      rw [he]
      dsimp [s, walk]
      ring
    have hsub : hit t m ⊆ A m ∪ F ⁻¹' A m := by
      intro w hw
      by_cases h : w ∈ T
      · exact Or.inl ⟨hw,h⟩
      right
      refine ⟨⟨by simpa only [hold m le_rfl] using hw.1, fun j hj => by
        simpa only [hold j hj.le] using hw.2 j hj⟩, ?_⟩
      change t ≤ |walk N (F w)|
      change ¬ t ≤ |walk N w| at h
      have hb := abs_add_le (walk N (F w)) (walk N w)
      rw [hr, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
      linarith [hw.1]
    have hf := (measurePreserving_freshSignFlip s).measure_preimage (hA m).nullMeasurableSet
    calc
      _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ = _ := by simp only [measureReal_def, F, hf, two_mul]
  let I := Finset.range (N+1)
  have cover : {w | ∃ j ≤ N, t ≤ |walk j w|} ⊆ ⋃ m ∈ I, hit t m := by
    rintro w ⟨j,hj,h⟩
    classical
    have hex : ∃ i, t ≤ |walk i w| := ⟨j,h⟩
    let m := Nat.find hex
    exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (by
      have := Nat.find_min' hex h; dsimp [m]; omega), Nat.find_spec hex,
      fun i hi => lt_of_not_ge (Nat.find_min hex hi)⟩
  have hsum : (∑ m ∈ I, mu.real (A m)) ≤ mu.real T := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ hij => (hit_disjoint t hij).mono
      inter_subset_left inter_subset_left) (fun i _ => hA i)]
    exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)
  have prob : mu.real T ≤ 2 * Real.exp (-t^2 / (2*N)) := by
    have hp := measure_epsLinearForm_ge_le (Finset.range N) (fun _ => 1) ht
    have hn := measure_weighted_eps_neg_sum_ge_le (Finset.range N) (fun _ => 1) ht
    simp [epsLinearForm, Finset.sum_neg_distrib] at hp hn
    have hs : T ⊆ {w | t ≤ walk N w} ∪ {w | t ≤ -walk N w} := fun w hw =>
      le_abs.mp (show t ≤ |walk N w| from hw)
    exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (by unfold walk; linarith))
  calc
    _ ≤ _ := measureReal_mono (μ := mu) cover (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ I, 2 * mu.real (A m) := Finset.sum_le_sum fun m hm =>
      href m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith

private lemma upper_fixed (c : ℝ) (hc : 1 < c) :
    ∀ᵐ w ∂mu, ∀ᶠ n in atTop, |walk n w| ≤ c * lilScale n := by
  have hc0 := zero_lt_one.trans hc
  have hl := Real.log_pos hc
  let N := fun k : ℕ => ⌊c^(k+1)⌋₊
  let L := fun k : ℕ => Real.log ((k:ℝ) * Real.log c)
  let t := fun k : ℕ => c * Real.sqrt (2*c^k*L k)
  let A := fun k => {w | ∃ j ≤ N k, t k ≤ |walk j w|}
  have hkL : ∀ᶠ k : ℕ in atTop, 1 ≤ (k:ℝ) * Real.log c :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hl).eventually_ge_atTop 1
  have hs : Summable (fun k => mu.real (A k)) := by
    apply Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ =>
      (4 * (Real.log c)^(-c)) * (k:ℝ)^(-c))
    · exact (Real.summable_nat_rpow.mpr (by linarith : -c < -1)).mul_left
        (4 * (Real.log c)^(-c))
    filter_upwards [hkL, eventually_gt_atTop 0] with k hL hk
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    have hL0 : 0 ≤ L k := Real.log_nonneg hL
    have hn : 0 < N k := Nat.floor_pos.mpr (one_le_pow₀ hc.le)
    have hnf : (N k : ℝ) ≤ c^(k+1) := Nat.floor_le (by positivity)
    have he : -(t k)^2 / (2*(N k:ℝ)) ≤ -c * L k := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*N k)]
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [pow_succ] at hnf
      nlinarith [mul_nonneg (mul_nonneg hc0.le hL0) (sub_nonneg.mpr hnf)]
    calc
      _ ≤ _ := maximal_tail (N k) (t k) (mul_nonneg hc0.le (Real.sqrt_nonneg _))
      _ ≤ 4 * Real.exp (-c * L k) := by gcongr
      _ = _ := by
        dsimp [L]
        rw [mul_comm (-c), ← Real.rpow_def_of_pos (by positivity),
          Real.mul_rpow (by positivity) hl.le]
        ring
  have hfin := hs.tsum_ofReal_ne_top
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hfin
  filter_upwards [ae_eventually_notMem hfin] with w hw
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hw.and hkL)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (c^(K+1))] with n hn
  obtain ⟨k,hkn,hnk⟩ := exists_nat_pow_near ((one_le_pow₀ hc.le).trans hn) hc
  have hKk : K ≤ k := by
    by_contra! h
    exact (hn.trans_lt hnk).not_ge (pow_le_pow_right₀ hc.le (by omega))
  have hj : n ≤ N k := Nat.le_floor hnk.le
  have ht : |walk n w| < t k := lt_of_not_ge fun h => (hK k hKk).1 ⟨n,hj,h⟩
  apply ht.le.trans
  apply mul_le_mul_of_nonneg_left _ hc0.le
  apply Real.sqrt_le_sqrt
  have hlog := Real.log_le_log (pow_pos hc0 k) hkn
  rw [Real.log_pow] at hlog
  exact mul_le_mul (by rw [Nat.cast_ofNat]; gcongr) (Real.log_le_log (by linarith [(hK k hKk).2]) hlog)
    (Real.log_nonneg (hK k hKk).2) (by positivity)

/-- Almost surely the walk eventually lies below every multiple greater than one. -/
theorem rademacher_walkLIL_upper :
    ∀ᵐ w ∂mu, ∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, |partialSum (coefficients w) n| ≤ c * lilScale n := by
  obtain ⟨v, -, hv, hvlim⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  filter_upwards [ae_all_iff.mpr (fun k => upper_fixed _ (hv k))] with w hw
  intro c hc
  obtain ⟨k,hk⟩ := (hvlim.eventually_lt_const hc).exists
  filter_upwards [hw k] with n hn
  exact (show |partialSum (coefficients w) n| ≤ v k * lilScale n by
    simpa only [partialSum_coefficients, walk] using hn).trans
      (mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg _))

private lemma normalizedGaussian (m : ℕ) (hm : 0 < m) :
    MeasurePreserving (fun v : Fin m → ℝ => (∑ i, v i) / Real.sqrt m)
      (Measure.pi fun _ => gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun v : Fin m → ℝ => (∑ i, v i) / Real.sqrt m) =
    (· / Real.sqrt m) ∘ (fun v => ∑ i, v i) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), Erdos.Problem520.map_gaussianWalk_sum_eq,
    gaussianReal_map_div_const, zero_div]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt, hm.ne']

/-- Compare one disjoint block with a standard normal. The comparison error
is summable along geometric block lengths, uniformly in thresholds above one. -/
private lemma block_comparison {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s m : ℕ), 0 < m → ∀ x : ℝ, 1 ≤ x →
      (gaussianReal 0 1).real (Ioi ((1+η)*x)) ≤
        mu.real {w | x * Real.sqrt m < |∑ i ∈ Finset.Ico s (s+m), eps w i|} + C/m := by
  obtain ⟨C,hC,h⟩ := linearBoxComparison hη
  refine ⟨C,hC,?_⟩
  intro s m hm x hx
  let R := Measure.pi fun _ : Fin m => candidateRademacherLaw
  let G := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let D := x * Real.sqrt m
  have hx0 : 0 < x := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hD : 0 < D := by dsimp [D]; positivity
  let B := fun r : ℝ => {v : Fin m → ℝ | |∑ i, v i| ≤ r*D}
  have hmB (r) : MeasurableSet (B r) := measurableSet_le (by fun_prop) measurable_const
  have box (r) : linearBox ({()} : Finset Unit) (fun _ : Fin m => fun _ => D⁻¹) r = B r := by
    ext v
    simp [linearBox, B, ← div_eq_inv_mul, ← Finset.sum_div, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have hc := (h ({()} : Finset Unit) (fun _ : Fin m => fun _ => D⁻¹)).1
  simp only [box, Finset.card_singleton, Nat.cast_one, one_mul, abs_of_pos (inv_pos.mpr hD),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  have hbudget : (m:ℝ) * (D⁻¹)^4 ≤ 1/m := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hD _) hm0]
    dsimp only [D]
    rw [mul_pow, show Real.sqrt m ^ 4 = (Real.sqrt m ^ 2)^2 by ring,
      Real.sq_sqrt hm0.le]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) hx) (sq_nonneg (m:ℝ))]
  have hg := (normalizedGaussian m hm).measureReal_preimage
    (measurableSet_Ioi (a := (1+η)*x)).nullMeasurableSet
  have hsub : (fun v : Fin m → ℝ => (∑ i, v i) / Real.sqrt m) ⁻¹' Ioi ((1+η)*x) ⊆
      (B (1+η))ᶜ := by
    intro v hv hh
    have hv' := (lt_div_iff₀ (Real.sqrt_pos.2 hm0)).mp hv
    exact (not_lt_of_ge (show |∑ i, v i| ≤ (1+η)*D from hh))
      (by dsimp [D]; linarith [le_abs_self (∑ i, v i)])
  have hgt : (gaussianReal 0 1).real (Ioi ((1+η)*x)) ≤ G.real (B (1+η))ᶜ := by
    rw [← hg]; exact measureReal_mono hsub
  let q := fun i : Fin m => s + i.val
  have hq : Function.Injective q := fun i j e => Fin.ext (Nat.add_left_cancel e)
  have hr := (signBlockLaw q hq).measureReal_preimage (hmB 1).compl.nullMeasurableSet
  have hs : (fun w i => eps w (q i)) ⁻¹' (B 1)ᶜ =
      {w | x * Real.sqrt m < |∑ i ∈ Finset.Ico s (s+m), eps w i|} := by
    ext w
    simp [B, D, Finset.sum_Ico_eq_sum_range, q,
      ← Fin.sum_univ_eq_sum_range (fun i => eps w (s+i)) m]
  rw [hs] at hr
  rw [hr]
  have h1 := measureReal_add_measureReal_compl (μ := R) (hmB 1)
  have h2 := measureReal_add_measureReal_compl (μ := G) (hmB (1+η))
  simp only [probReal_univ] at h1 h2
  change R.real (B 1) ≤ G.real (B (1+η)) + _ at hc
  linarith [mul_le_mul_of_nonneg_left hbudget hC,
    show C * (1/(m:ℝ)) = C/m by ring]

private noncomputable def logScale (R k : ℕ) := Real.sqrt (2 * Real.log (((k:ℝ)+1) * Real.log R))

private lemma block_crossings (R : ℕ) (hR : 1 < R) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∀ᵐ w ∂mu, ∃ᶠ k in atTop, a * logScale R k * Real.sqrt ((R-1)*R^k : ℕ) <
      |∑ i ∈ Finset.Ico (R^k) (R^(k+1)), eps w i| := by
  have hR' : (1:ℝ) < R := by exact_mod_cast hR
  have hR0 : (0:ℝ) < R := by linarith
  have hl := Real.log_pos hR'
  let m := fun k : ℕ => (R-1)*R^k
  have hm (k) : 0 < m k := Nat.mul_pos (by omega) (pow_pos (by omega) k)
  have hnext (k : ℕ) : R^k + m k = R^(k+1) := by
    dsimp [m]; rw [pow_succ, mul_comm (R-1), add_comm, ← Nat.mul_succ, show (R-1).succ = R by omega]
  let S := fun k : ℕ => Finset.Ico (R^k) (R^(k+1))
  let X := fun k (w : Omega) => ∑ i ∈ S k, eps w i
  let b := fun k => a * logScale R k * Real.sqrt (m k)
  let A := fun k => {w | b k < |X k w|}
  have hmeas (k) : MeasurableSet (A k) := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun i _ => measurable_eps i).abs
  have hind : iIndepFun X mu := by
    apply Erdos.Problem520.iIndepFun_finset_sum_of_pairwise_disjoint _ measurable_eps iIndepFun_eps
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro l hi hj
    simp only [S, Finset.mem_Ico] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hi.2.trans_le (pow_le_pow_right₀ hR.le h)).not_ge hj.1
    · exact (hj.2.trans_le (pow_le_pow_right₀ hR.le h)).not_ge hi.1
  have hindA : iIndepSet A mu := (iIndepSet_iff_meas_biInter hmeas).mpr fun I =>
    hind.measure_inter_preimage_eq_mul I (sets := fun i => {x : ℝ | b i < |x|})
      fun _ _ => measurableSet_lt measurable_const measurable_id.abs
  obtain ⟨d,had,hd⟩ := exists_between ha1
  let η := d/a - 1
  have hη : 0 < η := sub_pos.mpr ((one_lt_div ha).mpr had)
  have hda : (1+η)*a = d := by dsimp [η]; field_simp; ring
  obtain ⟨C,hC,hcmp⟩ := block_comparison hη
  have htlog : Tendsto (fun k : ℕ => ((k:ℝ)+1)*Real.log R) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hl
  have hzlim : Tendsto (logScale R) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp htlog).const_mul_atTop
        (by norm_num : (0:ℝ) < 2))
  let D := (Real.sqrt (2*Real.pi))⁻¹ / Real.log R
  have hD : 0 < D := by dsimp [D]; positivity
  have hbound : ∀ᶠ k : ℕ in atTop, D * (1/((k:ℝ)+1)) ≤ mu.real (A k) + C/m k := by
    filter_upwards [(hzlim.const_mul_atTop ha).eventually_ge_atTop 1,
      (hzlim.const_mul_atTop (sub_pos.mpr hd)).eventually_ge_atTop 1,
      htlog.eventually_ge_atTop 1] with k hx hw hlog
    have hcmp' := hcmp (R^k) (m k) (hm k) (a * logScale R k) hx
    rw [hnext, ← mul_assoc, hda] at hcmp'
    have hz : 0 ≤ logScale R k := Real.sqrt_nonneg _
    have hdz : 0 ≤ d * logScale R k := mul_nonneg (ha.trans had).le hz
    have hpdf := candidate_gaussianPDFReal_antitone_nonneg (by linarith : 0 ≤ d * logScale R k + 1)
      (by linarith : d * logScale R k + 1 ≤ logScale R k)
    apply le_trans _ (hpdf.trans ((candidate_gaussianReal_tail_ge_pdf _ hdz).trans hcmp'))
    dsimp only [gaussianPDFReal, logScale, D]
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.sq_sqrt
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.log_nonneg hlog))]
    rw [show -(2 * Real.log (((k:ℝ)+1)*Real.log R))/2 =
      -Real.log (((k:ℝ)+1)*Real.log R) by ring, Real.exp_neg, Real.exp_log (by positivity)]
    rw [mul_inv_rev]
    exact le_of_eq (by ring)
  have hsum : (∑' k, mu (A k)) = ∞ := by
    by_contra hf
    have hs := ENNReal.summable_toReal hf
    have he : Summable (fun k => C/(m k:ℝ)) := by
      have hgeom := summable_geometric_of_lt_one (inv_nonneg.mpr hR0.le) (inv_lt_one_of_one_lt₀ hR')
      convert hgeom.mul_left (C/(R-1:ℕ)) using 1
      ext k
      simp only [m, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]; ring
    have hh : Summable (fun k : ℕ => D * (1/((k:ℝ)+1))) := by
      apply (hs.add he).of_norm_bounded_eventually_nat
      filter_upwards [hbound] with k hk
      simpa only [Measure.real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ D * (1/((k:ℝ)+1)))] using hk
    have hh' := hh.mul_left D⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul] at hh'
    have : Summable (fun k : ℕ => 1/(k:ℝ)) := (summable_nat_add_iff 1).mp (by simpa using hh')
    exact Real.not_summable_one_div_natCast this
  have hfull := measure_limsup_eq_one hmeas hindA hsum
  have hall : ∀ᵐ w ∂mu, w ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hmeas)).mpr hfull
  exact hall.mono fun w hw => mem_limsup_iff_frequently_mem.mp hw

private lemma scale_power (R k : ℕ) :
    lilScale (R^k) = Real.sqrt (R^k : ℕ) * Real.sqrt (2*Real.log ((k:ℝ)*Real.log R)) := by
  simp only [lilScale, Nat.cast_pow, Real.log_pow]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

private lemma lower_fixed (c : ℝ) (hc : c < 1) :
    ∀ᵐ w ∂mu, ∃ᶠ n in atTop, c * lilScale n ≤ |walk n w| := by
  obtain ⟨a,hca,ha⟩ := exists_between (max_lt hc zero_lt_one)
  have hac := (le_max_left c 0).trans_lt hca
  have ha0 := (le_max_right c 0).trans_lt hca
  obtain ⟨h,hh⟩ := exists_nat_gt (max 1 ((2+c)/(a-c)))
  have hh1 : (1:ℝ) < h := (le_max_left ..).trans_lt hh
  have hh' := (div_lt_iff₀ (sub_pos.mpr hac)).mp ((le_max_right ..).trans_lt hh)
  let R := (h+1)^2
  have hhN : 1 < h := by exact_mod_cast hh1
  have hR : 1 < R := by dsimp [R]; nlinarith
  have hroot : Real.sqrt (R:ℝ) = (h:ℝ)+1 := by
    simp [R, Real.sqrt_sq (by positivity : 0 ≤ (h:ℝ)+1)]
  have holdroot : (h:ℝ) ≤ Real.sqrt ((R-1:ℕ):ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [Nat.cast_sub (by omega : 1 ≤ R)]
    simp only [R, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hp : Tendsto (fun k : ℕ => R^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hR
  have hp' : Tendsto (fun k : ℕ => R^(k+1)) atTop atTop := hp.comp (tendsto_add_atTop_nat 1)
  filter_upwards [upper_fixed 2 (by norm_num), block_crossings R hR ha0 ha] with w hup hcross
  apply hp'.frequently
  apply (hcross.and_eventually ((hp.eventually hup).and (eventually_gt_atTop 0))).mono
  rintro k ⟨hcross,hub,hk⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast hR)
  have hlog : Real.sqrt (2*Real.log ((k:ℝ)*Real.log R)) ≤ logScale R k := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    gcongr
    linarith
  let B := Real.sqrt (R^k : ℕ) * logScale R k
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hub' : |walk (R^k) w| ≤ 2*B := by
    rw [scale_power] at hub
    exact hub.trans (by dsimp [B]; gcongr)
  have hend : lilScale (R^(k+1)) = ((h:ℝ)+1)*B := by
    rw [scale_power, Nat.cast_add, Nat.cast_one]
    change Real.sqrt ((R^(k+1):ℕ):ℝ) * logScale R k = _
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), hroot]
    dsimp only [B]
    ring
  have hb : a*(h:ℝ)*B ≤ a * logScale R k * Real.sqrt (((R-1)*R^k:ℕ):ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    calc
      _ = (a*B)*(h:ℝ) := by ring
      _ ≤ (a*B)*Real.sqrt ((R-1:ℕ):ℝ) := mul_le_mul_of_nonneg_left holdroot (by positivity)
      _ = _ := by dsimp [B]; ring
  have hdiff : (∑ i ∈ Finset.Ico (R^k) (R^(k+1)), eps w i) =
      walk (R^(k+1)) w - walk (R^k) w := by
    have := Finset.sum_range_add_sum_Ico (fun i => eps w i)
      (pow_le_pow_right₀ hR.le (Nat.le_succ k))
    dsimp [walk]
    linarith
  rw [hdiff] at hcross
  rw [hend]
  have hcoef : c*((h:ℝ)+1) ≤ a*h-2 := by linarith
  linarith [mul_le_mul_of_nonneg_right hcoef hB, abs_sub (walk (R^(k+1)) w) (walk (R^k) w)]

/-- The two-sided scalar law of the iterated logarithm for the fair-coin walk. -/
theorem rademacher_walkLIL : ∀ᵐ w ∂mu, WalkLIL (coefficients w) := by
  obtain ⟨v, -, hv, hvlim⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  filter_upwards [rademacher_walkLIL_upper, ae_all_iff.mpr fun k => lower_fixed _ (hv k)]
    with w hu hl
  refine ⟨hu, fun c hc => ?_⟩
  obtain ⟨k,hk⟩ := ((tendsto_order.mp hvlim).1 c hc).exists
  apply (hl k).mono
  intro n hn
  rw [partialSum_coefficients]
  exact (mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg _)).trans hn

/-- The sharp upper envelope on the binary interval. -/
theorem erdos524_upperEnvelope :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 :=
  binary_upperEnvelope_of_walkLIL rademacher_walkLIL

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/SmallBallInterface.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/SmallBallInterface.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory
namespace Erdos.Problem524

/-- Finite-degree one-indexed Gaussian Laplace profile
`Y_n(t) = n^{-1/2} ∑_{k=1}^n g_k exp(-k t / n)`.
Matches `profileWeight (fun _ => 1) n t k` in `FiniteLindeberg.lean`. -/
noncomputable def finiteGaussPoly (n : ℕ) (g : Fin n → ℝ) (t : ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k : Fin n, g k * Real.exp (-(((k.1 : ℝ) + 1) * t / (n : ℝ)))

/-- Small-ball probability for the finite-degree Gaussian Laplace profile on `[0, ∞)`. -/
noncomputable def finiteGaussSmallBall (n : ℕ) (r : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
    {g | ∀ t : ℝ, 0 ≤ t → |finiteGaussPoly n g t| ≤ r}

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/LaplaceGram.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/LaplaceGram.lean
-/

namespace Erdos.Problem524

open _root_.Finset _root_.Matrix

/-- Residual factor after the first `m` sampling nodes. -/
noncomputable def laplaceResidual (a : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ range m, (x - a k) / (x + a k)

/-- The real feature added at the next projection step. -/
noncomputable def laplaceMode (a : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  laplaceResidual a m x * Real.sqrt (2 * a m) / (x + a m)

/-- Finite rank expansion with its exact residual kernel. -/
theorem laplace_kernel_expansion (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (m : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∑ k ∈ range m, laplaceMode a k x * laplaceMode a k y) +
      laplaceResidual a m x * laplaceResidual a m y / (x + y) = 1 / (x + y) := by
  induction m with
  | zero => simp [laplaceResidual]
  | succ m ih =>
    rw [sum_range_succ, add_assoc, ← ih]
    congr 1
    simp only [laplaceMode, laplaceResidual, prod_range_succ]
    have hs := Real.sq_sqrt (show 0 ≤ 2 * a m from mul_nonneg (by norm_num) (ha m).le)
    field_simp [ne_of_gt (add_pos hx (ha m)), ne_of_gt (add_pos hy (ha m)),
      ne_of_gt (add_pos hx hy)]
    linear_combination (∏ k ∈ range m, (x - a k) / (x + a k)) *
      (∏ k ∈ range m, (y - a k) / (y + a k)) * (x + y) * hs

private theorem laplaceResidual_at_node (a : ℕ → ℝ) {i m : ℕ} (hi : i < m) :
    laplaceResidual a m (a i) = 0 :=
  prod_eq_zero (mem_range.mpr hi) (by simp)

/-- On the sampling grid the modes give a triangular Gram factor, valid
also when two nodes coincide. -/
theorem laplace_grid_gram (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) :
    let C : Matrix (Fin n) (Fin n) ℝ := fun i j => laplaceMode a j (a i)
    C * C.transpose = (fun i j => 1 / (a i + a j) : Matrix (Fin n) (Fin n) ℝ) := by
  intro C
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simpa [C, ← Fin.sum_univ_eq_sum_range, laplaceResidual_at_node a i.isLt]
    using laplace_kernel_expansion a ha n (ha i) (ha j)

/-- Exact Cauchy determinant in product-of-pivots form. -/
theorem laplace_grid_det (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) :
    Matrix.det (fun i j => 1 / (a i + a j) : Matrix (Fin n) (Fin n) ℝ) =
      (∏ i : Fin n, laplaceMode a i (a i)) ^ 2 := by
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => laplaceMode a j (a i)
  have h : C.BlockTriangular OrderDual.toDual := by
    intro i j hij
    simp [C, laplaceMode, laplaceResidual_at_node a (show i.val < j.val from hij)]
  rw [← laplace_grid_gram a ha n]
  change (C * C.transpose).det = _
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular C h, sq]

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/ThetaOneAudit.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneAudit.lean
-/

namespace Erdos.Problem524

open _root_.MeasureTheory _root_.Set
open scoped _root_.Function

/-- Logarithmic energy of the scaled Cauchy covariance. Each earlier node
appears once at its later pivot, with coefficient two. -/
theorem cauchy_log_energy (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ)
    (hd : Set.InjOn a (Set.Iio n)) (u : ℝ) :
    Real.log (Matrix.det (Real.exp u • (fun i j => 1 / (a i + a j) :
      Matrix (Fin n) (Fin n) ℝ))) =
      ∑ i : Fin n, (u - Real.log (2 * a i) +
        2 * ∑ j ∈ Finset.range i, Real.log |(a i - a j) / (a i + a j)|) := by
  classical
  have hratio (i : Fin n) (j : ℕ) (hj : j ∈ Finset.range i) :
      (a i - a j) / (a i + a j) ≠ 0 := by
    have hji := Finset.mem_range.mp hj
    exact div_ne_zero (sub_ne_zero.mpr (fun h =>
      hji.ne' (hd i.isLt (hji.trans i.isLt) h))) (add_pos (ha _) (ha _)).ne'
  have hr (i : Fin n) : laplaceResidual a i (a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (hratio i)
  have hs (i : Fin n) : 0 < 2 * a i := mul_pos (by norm_num) (ha _)
  have hm (i : Fin n) : laplaceMode a i (a i) ≠ 0 :=
    div_ne_zero (mul_ne_zero (hr i) (Real.sqrt_pos.2 (hs i)).ne') (add_pos (ha _) (ha _)).ne'
  have hp (i : Fin n) : 2 * Real.log (laplaceMode a i (a i)) =
      -Real.log (2 * a i) +
        2 * ∑ j ∈ Finset.range i, Real.log |(a i - a j) / (a i + a j)| := by
    rw [laplaceMode, ← two_mul, Real.log_div (mul_ne_zero (hr i)
      (Real.sqrt_pos.2 (hs i)).ne') (hs i).ne', Real.log_mul (hr i)
      (Real.sqrt_pos.2 (hs i)).ne', Real.log_sqrt (hs i).le, laplaceResidual,
      Real.log_prod (hratio i)]
    simp only [Real.log_abs]
    ring
  let K : Matrix (Fin n) (Fin n) ℝ := fun i j => 1 / (a i + a j)
  change Real.log ((Real.exp u • K).det) = _
  rw [Matrix.det_smul, show K.det = _ from laplace_grid_det a ha n, Real.log_mul (by positivity)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hm i)),
    Real.log_pow, Real.log_exp, Real.log_pow, Real.log_prod (fun i _ => hm i)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Finset.mul_sum, hp,
    sub_eq_add_neg, add_assoc, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- Two independent samples hit the same good cell with probability at least
the square of the covered mass divided by the number of cells. Each cell
may already have been intersected with an event on the whole sample. -/
theorem same_cell_product_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (cell : ι → Set Ω)
    (hd : Pairwise (Disjoint on cell)) (hm : ∀ i, MeasurableSet (cell i)) :
    (μ.real (⋃ i, cell i)) ^ 2 ≤
      Fintype.card ι * (μ.prod μ).real (⋃ i, cell i ×ˢ cell i) := by
  classical
  have hd' : Pairwise (Disjoint on fun i => cell i ×ˢ cell i) :=
    fun i j hij => (hd hij).set_prod_left _ _
  rw [measureReal_iUnion_fintype hd hm,
    measureReal_iUnion_fintype hd' (fun i => (hm i).prod (hm i))]
  simpa [sq, measureReal_prod_prod] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => μ.real (cell i)))

/-- At the moving Laplace-time cutoff the argument of the cubic differs
from twice the log radius by an absolute constant. -/
theorem moving_cutoff_log_bounds {L : ℝ} (hL : 1 ≤ L) :
    2 * L ≤ (2 * L - Real.log L) + Real.log (2 * L - Real.log L) ∧
    (2 * L - Real.log L) + Real.log (2 * L - Real.log L) ≤ 2 * L + Real.log 2 := by
  have hpos : 0 < L := by linarith
  have hlo : L ≤ 2 * L - Real.log L := by linarith [Real.log_le_self hpos.le]
  have hhi : 2 * L - Real.log L ≤ 2 * L := by linarith [Real.log_nonneg hL]
  have hloglo := Real.log_le_log hpos hlo
  have hloghi := Real.log_le_log (hpos.trans_le hlo) hhi
  rw [Real.log_mul (by norm_num) hpos.ne'] at hloghi
  constructor <;> linarith

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/ThetaOneInterface.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneInterface.lean
-/

namespace Erdos.Problem524

/-- The Cauchy covariance matrix `K_{ij} = 1 / (e^{t_i} + e^{t_j})` on a finite
node configuration `t : Fin m → ℝ`. -/
noncomputable def cauchyMatrix {m : ℕ} (t : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => 1 / (Real.exp (t i) + Real.exp (t j))

/-- Uniform discrete Cauchy determinant upper bound over all finite configurations
`t : Fin m → ℝ` in `[0, ∞)`, including repeated points (where `det = 0`).
Shared between Wave 3 Sprint 1 (proving it) and Wave 3 Sprint 2 (consuming it
for every principal minor of `I + e^u K`). -/
def CauchyDetUpper : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 2 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (m : ℕ) (t : Fin m → ℝ), (∀ i, 0 ≤ t i) →
      Matrix.det (Real.exp u • cauchyMatrix t) ≤
        Real.exp ((u + Real.log u) ^ 3 / (6 * Real.pi ^ 2) + C * u ^ 2)

/-- Shared contract for the Wave 3 `Θ(1)` constant-factor upgrade of Erdős #524:
two-sided `O(L^2)`-precision small-ball bounds for the finite-degree Gaussian
Laplace profile `finiteGaussSmallBall n (Real.exp (-L))`. -/
structure FiniteGaussSmallBallThetaOne : Prop where
  upper : ∃ K L₀ C₀ : ℝ, 0 < K ∧ 2 ≤ L₀ ∧ 0 < C₀ ∧
    ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 6 * Real.exp (4 * L) ≤ (n : ℝ) →
      finiteGaussSmallBall n (Real.exp (-L)) ≤
        Real.exp (-(2 / (3 * Real.pi ^ 2)) * L ^ 3 + K * L ^ 2)
  lower : ∃ K L₀ C₀ : ℝ, 0 < K ∧ 2 ≤ L₀ ∧ 0 < C₀ ∧
    ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 6 * Real.exp (4 * L) ≤ (n : ℝ) →
      Real.exp (-(2 / (3 * Real.pi ^ 2)) * L ^ 3 - K * L ^ 2) ≤
        finiteGaussSmallBall n (Real.exp (-L))

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/LogTanhIntegral.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/LogTanhIntegral.lean
-/

section

open _root_.MeasureTheory _root_.Set _root_.Finset _root_.Real

namespace Erdos.Problem524

/-- Cauchy determinant interaction in logarithmic coordinates. Its value at the
origin uses Lean's convention for the real logarithm. -/
noncomputable def logTanhKernel (v : ℝ) : ℝ := -log |tanh (v / 2)|

theorem hasSum_oddBasel :
    HasSum (fun k : ℕ => 2 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 4) := by
  let f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2
  have he : HasSum (fun k => f (2 * k)) (π ^ 2 / 6 / 4) := by
    apply (hasSum_zeta_two.div_const 4).congr_fun
    intro k
    simp [f, mul_pow]
    ring
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hasSum_zeta_two.summable.comp_injective (i := fun k => 2 * k + 1) (by
      intro a b h
      dsimp at h
      omega)
  have h := tsum_even_add_odd he.summable ho
  rw [he.tsum_eq, show ∑' k, f k = _ from hasSum_zeta_two.tsum_eq] at h
  convert ho.hasSum.mul_left 2 using 1
  · ext k
    simp [f, div_eq_mul_inv]
  · linarith

private def oddRate (k : ℕ) : ℝ := 2 * (k : ℝ) + 1

private theorem oddRate_pos (k : ℕ) : 0 < oddRate k := by unfold oddRate; positivity

private noncomputable def term (k : ℕ) (v : ℝ) :=
  2 / oddRate k * exp (-oddRate k * v)

private theorem term_hasSum {v : ℝ} (hv : 0 < v) :
    HasSum (fun k => term k v) (logTanhKernel v) := by
  have hx : exp (-v) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht : tanh (v / 2) = (1 - exp (-v)) / (1 + exp (-v)) := by
    rw [tanh_eq]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    have h : exp (v / 2) * exp (-v) = exp (-(v / 2)) := by rw [← exp_add]; ring_nf
    nlinarith
  rw [logTanhKernel, ht, abs_of_pos (div_pos (sub_pos.mpr hx) (by positivity)),
    log_div (by linarith) (by positivity), neg_sub]
  apply (hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos (exp_pos _)] :
    |exp (-v)| < 1)).congr_fun
  intro k
  rw [← exp_nat_mul]
  simp only [term, oddRate, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, mul_neg, neg_mul, one_mul]

/-- Odd exponential expansion at strictly positive separation. -/
theorem hasSum_logTanhKernel {v : ℝ} (hv : 0 < v) :
    HasSum (fun k : ℕ => 2 / (2 * (k : ℝ) + 1) * exp (-(2 * (k : ℝ) + 1) * v))
      (logTanhKernel v) := term_hasSum hv

theorem integral_logTanhKernel_Ioi :
    ∫ v in Ioi (0 : ℝ), logTanhKernel v = π ^ 2 / 4 := by
  have hI k : IntegrableOn (term k) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (oddRate_pos k)) 0).const_mul _
  have he k : ∫ v in Ioi (0 : ℝ), term k v = 2 / (2 * (k : ℝ) + 1) ^ 2 := by
    unfold term
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (oddRate_pos k))]
    simp only [mul_zero, exp_zero, div_neg, neg_div, neg_neg, oddRate]
    field_simp
  have hn k (x : ℝ) : 0 ≤ term k x := by
    unfold term oddRate
    positivity
  have hnorm : Summable fun k => ∫ v in Ioi (0 : ℝ), ‖term k v‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _ _), he] using
      (show Summable fun k : ℕ => 2 / (2 * (k : ℝ) + 1) ^ 2 from hasSum_oddBasel.summable)
  calc
    _ = ∫ v in Ioi (0 : ℝ), ∑' k, term k v := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      exact (term_hasSum hv).tsum_eq.symm
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hI hnorm]
      simpa only [he] using hasSum_oddBasel.tsum_eq

theorem integral_logTanhKernel : ∫ v, logTanhKernel v = π ^ 2 / 2 := by
  have hneg v : logTanhKernel (-v) = logTanhKernel v := by
    simp [logTanhKernel, neg_div, tanh_neg]
  have h := integral_comp_neg_Ioi 0 logTanhKernel
  simp only [hneg, neg_zero, integral_logTanhKernel_Ioi] at h
  have hn : π ^ 2 / 4 ≠ 0 := by positivity
  have hi : Integrable logTanhKernel := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ)), integrableOn_union, compl_Ioi]
    exact ⟨by_contra fun h' => hn (integral_logTanhKernel_Ioi.symm.trans (integral_undef h')),
      by_contra fun h' => hn (h.trans (integral_undef h'))⟩
  have hu := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi, integral_logTanhKernel_Ioi, ← h] at hu
  linarith

theorem logTanhKernel_antitone : AntitoneOn logTanhKernel (Ioi 0) := by
  intro x hx y hy h
  apply hasSum_le _ (term_hasSum hy) (term_hasSum hx)
  intro k
  unfold term
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (oddRate_pos _).le)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (oddRate_pos _).le))

/-- Logarithmic coordinates turn the Cauchy residual factor into the interaction kernel. -/
lemma cauchyFactor_abs_exp {x y : ℝ} (h : y < x) :
    |(exp y - exp x) / (exp y + exp x)| = exp (-logTanhKernel (x - y)) := by
  have he : tanh ((x - y) / 2) = (exp x - exp y) / (exp x + exp y) := by
    rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity)]
    have h' : exp ((x - y) / 2) * exp y = exp (-((x - y) / 2)) * exp x := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    linarith
  rw [logTanhKernel, neg_neg, he, exp_log (abs_pos.mpr (div_ne_zero
    (sub_ne_zero.mpr (ne_of_gt (exp_lt_exp.mpr h))) (by positivity)))]
  rw [abs_div, abs_div, abs_sub_comm, add_comm]

/-- The mass lost at the singular endpoint in the midpoint integral comparison. -/
theorem sum_logTanhKernel_midpoint_le {d : ℝ} (hd : 0 < d) (m : ℕ) (v : ℕ → ℝ)
    (hv : ∀ j < m, (j + 1 : ℝ) * d ≤ v j) :
    d * ∑ j ∈ range m, logTanhKernel (v j) + d / 2 * log (2 / d) ≤ π ^ 2 / 4 := by
  let b (j : ℕ) := ((j : ℝ) + 1 / 2) * d
  have hi : Integrable logTanhKernel := by
    by_contra h
    have hz := (integral_undef h).symm.trans integral_logTanhKernel
    linarith [sq_pos_of_pos pi_pos]
  have hterm (k j : ℕ) : d * term k ((j + 1 : ℝ) * d) ≤
      ∫ x in b j..b (j + 1), term k x := by
    let c := ((j : ℝ) + 1) * d
    let T := term k c
    let f := fun x => T * (1 - oddRate k * (x - c))
    have hT : 0 ≤ T := by dsimp [T, term]; positivity [oddRate_pos k]
    have hle (x : ℝ) : f x ≤ term k x := by
      have he := add_one_le_exp (-oddRate k * (x - c))
      calc
        _ ≤ T * exp (-oddRate k * (x - c)) := by dsimp [f]; gcongr; linarith
        _ = _ := by dsimp [T, term]; rw [mul_assoc, ← exp_add]; ring_nf
    have hF (x : ℝ) : HasDerivAt (fun x => T * (x - oddRate k * (x - c) ^ 2 / 2)) (f x) x := by
      convert (((hasDerivAt_id x).sub (((((hasDerivAt_id x).sub_const c).pow 2).const_mul
        (oddRate k)).div_const 2)).const_mul T) using 1
      · simp
      · dsimp [f]
        ring
    have hI : ∫ x in b j..b (j + 1), f x = d * T := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
        ((show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _)]
      dsimp [b, c]; push_cast; ring
    rw [← hI]
    exact intervalIntegral.integral_mono_on (by dsimp [b]; push_cast; linarith)
      ((show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _)
      ((show Continuous (term k) by unfold term; fun_prop).intervalIntegrable _ _)
      (fun x _ => hle x)
  have step (j : ℕ) : d * logTanhKernel ((j + 1 : ℝ) * d) ≤
      ∫ x in b j..b (j + 1), logTanhKernel x := by
    have hab : b j ≤ b (j + 1) := by dsimp [b]; push_cast; linarith
    rw [intervalIntegral.integral_of_le hab]
    let μ := volume.restrict (Ioc (b j) (b (j + 1)))
    have hpos : 0 < b j := by dsimp [b]; positivity
    have hInt (k : ℕ) : Integrable (term k) μ :=
      (show Continuous (term k) by unfold term; fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hpartial (N : ℕ) : ∫ x, ∑ k ∈ range N, term k x ∂μ ≤ ∫ x, logTanhKernel x ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ fun k _ => hInt k) hi.integrableOn
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      have H := term_hasSum (hpos.trans hx.1)
      rw [← H.tsum_eq]
      exact H.summable.sum_le_tsum _ (fun k _ => by unfold term; positivity [oddRate_pos k])
    have hsum := term_hasSum (show 0 < (j + 1 : ℝ) * d by positivity)
    apply le_of_tendsto (hsum.mul_left d).tendsto_sum_nat
    apply Filter.Eventually.of_forall
    intro N
    apply le_trans (sum_le_sum fun k (_ : k ∈ range N) => hterm k j)
    have H := hpartial N
    rw [integral_finsetSum _ fun k _ => hInt k] at H
    simpa only [intervalIntegral.integral_of_le hab] using H
  have hfirst : d / 2 * log (2 / d) ≤ ∫ x in 0..b 0, logTanhKernel x := by
    have hb : b 0 = d / 2 := by simp [b]; ring
    rw [hb]
    have H := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by positivity : 0 ≤ d / 2)
      (f := fun _ => log (2 / d)) intervalIntegrable_const hi.intervalIntegrable
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at H
    apply H
    intro x hx
    have hx' := hx.1
    have he := exp_pos (-x)
    have hex := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx')
    have ht : tanh (x / 2) = (1 - exp (-x)) / (1 + exp (-x)) := by
      rw [tanh_eq]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      have h : exp (x / 2) * exp (-x) = exp (-(x / 2)) := by rw [← exp_add]; ring_nf
      nlinarith
    have hp : 0 < tanh (x / 2) := ht ▸ div_pos (sub_pos.mpr hex) (by positivity)
    have hlt : tanh (x / 2) ≤ d / 2 := by
      rw [ht]
      exact (div_le_self (sub_nonneg.mpr hex.le) (by linarith)).trans
        (by linarith [add_one_le_exp (-x), hx.2])
    rw [logTanhKernel, abs_of_pos hp, show 2 / d = (d / 2)⁻¹ by ring, log_inv]
    exact neg_le_neg (log_le_log hp hlt)
  have hs (j : ℕ) : d * ∑ i ∈ range j, logTanhKernel ((i + 1 : ℝ) * d) + d / 2 * log (2 / d) ≤
      ∫ x in 0..b j, logTanhKernel x := by
    induction j with
    | zero => simpa using hfirst
    | succ j ih =>
      rw [sum_range_succ, mul_add, ← intervalIntegral.integral_add_adjacent_intervals
        (b := b j) hi.intervalIntegrable hi.intervalIntegrable]
      linarith [step j]
  apply le_trans (b := d * ∑ j ∈ range m, logTanhKernel ((j + 1 : ℝ) * d) + _)
  · gcongr with j hj
    have hp : 0 < (j + 1 : ℝ) * d := by positivity
    exact logTanhKernel_antitone hp (hp.trans_le (hv _ (mem_range.mp hj))) (hv _ (mem_range.mp hj))
  apply (hs m).trans
  rw [← integral_logTanhKernel_Ioi, intervalIntegral.integral_of_le (by dsimp [b]; positivity)]
  apply integral_mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) _
    hi.integrableOn
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact (term_hasSum hx).nonneg (fun k => by unfold term; positivity [oddRate_pos k])

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/CauchyPotentialUpper.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/CauchyPotentialUpper.lean
-/

namespace Erdos.Problem524

open _root_.MeasureTheory _root_.Real _root_.Finset _root_.Set

private noncomputable def featureAt (k t : ℝ) :=
  (Ioi t).indicator (fun s => exp (k * (t - s)))

private noncomputable def ramp (w : ℝ) :=
  (Ioc 0 w).indicator (fun s => w - s)

/-- A one-sided exponential feature gives the two-sided exponential Gram kernel. -/
private lemma feature_product {k : ℝ} (hk : 0 < k) (t u : ℝ) :
    Integrable (fun s => featureAt k t s * featureAt k u s) ∧
    ∫ s, featureAt k t s * featureAt k u s = exp (-k * |t - u|) / (2 * k) := by
  let c := exp (k * (t + u))
  have heq : (fun s => featureAt k t s * featureAt k u s) =
      (Ioi (max t u)).indicator (fun s => c * exp ((-(2 * k)) * s)) := by
    funext s
    by_cases ht : t < s <;> by_cases hu : u < s <;>
      simp [featureAt, indicator, ht, hu, c, ← exp_add]
    ring_nf
  rw [heq]
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (by linarith) _).const_mul c)
  · rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (by linarith)]
    dsimp [c]
    rw [neg_div_neg_eq, ← mul_div_assoc, ← exp_add]
    congr 2
    rcases le_total t u with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma ramp_feature {k w t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    Integrable (fun s => ramp w s * featureAt k t s) ∧
    (w - 1 - t) / k ≤ ∫ s, ramp w s * featureAt k t s := by
  have hk' : 0 < k := by linarith
  let f := fun s => (w - s) * exp (k * (t - s))
  have heq : (fun s => ramp w s * featureAt k t s) = (Ioc t w).indicator f := by
    funext s
    by_cases ht' : t < s
    · simp [ramp, featureAt, f, indicator, ht', ht.trans_lt ht']
    · simp [ramp, featureAt, f, indicator, ht']
  have hc : Continuous f := by dsimp [f]; fun_prop
  rw [heq]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self), ?_⟩
  rw [integral_indicator measurableSet_Ioc]
  by_cases htw : t ≤ w
  · rw [← intervalIntegral.integral_of_le htw]
    let F := fun s => ((s - w) / k + 1 / k ^ 2) * exp (k * (t - s))
    have hF (s : ℝ) : HasDerivAt F (f s) s := by
      convert (((((hasDerivAt_id s).sub_const w).div_const k).add_const (1 / k ^ 2)).mul
        ((((hasDerivAt_id s).const_sub t).const_mul k).exp)) using 1
      · ext x; simp [F]
      · dsimp [f]
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (hc.intervalIntegrable _ _)]
    dsimp [F]
    simp only [sub_self, zero_div, zero_add, mul_zero, exp_zero, mul_one]
    field_simp
    nlinarith [exp_pos (k * (t - w))]
  · rw [Ioc_eq_empty_of_le (le_of_not_ge htw), setIntegral_empty]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk'.le

private lemma ramp_square {w : ℝ} (hw : 0 ≤ w) :
    Integrable (fun s => ramp w s ^ 2) ∧ ∫ s, ramp w s ^ 2 = w ^ 3 / 3 := by
  have heq : (fun s => ramp w s ^ 2) = (Ioc 0 w).indicator (fun s => (w - s) ^ 2) := by
    funext s
    by_cases h : s ∈ Ioc 0 w <;> simp [ramp, h]
  rw [heq]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    ((show Continuous (fun s : ℝ => (w - s) ^ 2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self), ?_⟩
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hw,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ 2), sub_self, sub_zero, integral_pow]
  norm_num

/-- Completing a square in the exponential features against a shifted ramp.
The unit shift pays for the exponential's first moment at every rate at least one. -/
private theorem exponential_energy {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    {k w b : ℝ} (hk : 1 ≤ k) (hw : 0 ≤ w) (hb : 0 ≤ b) :
    2 * b * (∑ i, (w - 1 - t i) / k) ≤
      (∑ i, ∑ j, exp (-k * |t i - t j|) / (2 * k)) + b ^ 2 * (w ^ 3 / 3) := by
  let F := featureAt k
  have hp i j := feature_product (by linarith : 0 < k) (t i) (t j)
  have hr i := ramp_feature (w := w) hk (ht i)
  let X := fun s => ∑ i, F (t i) s
  have heq : (fun s => X s ^ 2) = fun s => ∑ i, ∑ j, F (t i) s * F (t j) s := by
    funext s
    simp only [X, sq, sum_mul, mul_sum]
    exact sum_comm
  have hcross : (fun s => ramp w s * X s) = fun s => ∑ i, ramp w s * F (t i) s := by
    funext s; simp [X, mul_sum]
  have hXX : Integrable (fun s => X s ^ 2) := heq ▸
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hp i j).1
  have hRX : Integrable (fun s => ramp w s * X s) := hcross ▸
    integrable_finsetSum _ fun i _ => (hr i).1
  have h := integral_mono ((hRX.const_mul (2 * b))) (hXX.add ((ramp_square hw).1.const_mul (b ^ 2)))
    (fun s => (by dsimp; nlinarith only [sq_nonneg (X s - b * ramp w s)]))
  change (∫ s, 2 * b * (ramp w s * X s)) ≤ ∫ s, X s ^ 2 + b ^ 2 * ramp w s ^ 2 at h
  rw [integral_const_mul, integral_add hXX ((ramp_square hw).1.const_mul _),
    integral_const_mul, (ramp_square hw).2, heq, hcross,
    integral_finsetSum _ (fun i _ => (hr i).1),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hp i j).1)] at h
  simp_rw [integral_finsetSum _ (fun j _ => (hp _ j).1), fun i j => (hp i j).2] at h
  exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hr i).2) (by positivity)) h

private def rate (j : ℕ) : ℝ := 2 * j + 1
private noncomputable def mass (N : ℕ) := ∑ j ∈ range N, 4 / (rate j) ^ 2
private noncomputable def potential (N : ℕ) (x : ℝ) :=
  ∑ j ∈ range N, 2 / rate j * exp (-rate j * |x|)

private lemma rate_ge (j : ℕ) : 1 ≤ rate j := by dsimp [rate]; linarith [Nat.cast_nonneg (α := ℝ) j]
private lemma rate_pos (j : ℕ) : 0 < rate j := zero_lt_one.trans_le (rate_ge _)

private lemma potential_le {x : ℝ} (hx : x ≠ 0) (N : ℕ) :
    potential N x ≤ logTanhKernel |x| := by
  have H := hasSum_logTanhKernel (abs_pos.mpr hx)
  rw [← H.tsum_eq]
  exact H.summable.sum_le_tsum _ fun j _ => by
    exact mul_nonneg (div_nonneg (by norm_num) (rate_pos j).le) (exp_pos _).le

private lemma potential_diag (N : ℕ) : potential (N + 1) 0 ≤ 2 + log (2 * N + 1) := by
  induction N with
  | zero => simp [potential, rate]
  | succ N ih =>
    have h1 : 0 < (2 * (N : ℝ) + 1) := by positivity
    have h3 : 0 < (2 * (N : ℝ) + 3) := by positivity
    have H := one_sub_inv_le_log_of_pos (div_pos h3 h1)
    rw [log_div h3.ne' h1.ne', inv_div] at H
    have heq : 1 - (2 * N + 1) / (2 * N + 3) = 2 / (2 * (N : ℝ) + 3) := by field_simp; ring
    rw [heq] at H
    simp only [potential, abs_zero, mul_zero, exp_zero, mul_one] at ih ⊢
    rw [sum_range_succ]
    simp only [rate, Nat.cast_succ, mul_add, mul_one] at *
    ring_nf at H ih ⊢
    linarith

private lemma mass_lower {N : ℕ} (hN : 0 < N) :
    4 ≤ mass N ∧ π ^ 2 / 2 ≤ mass N + 1 / N := by
  constructor
  · calc
      _ = 4 / rate 0 ^ 2 := by norm_num [rate]
      _ ≤ _ := single_le_sum (f := fun j => 4 / rate j ^ 2) (fun j _ => by positivity)
        (mem_range.mpr hN)
  have hsum : HasSum (fun j : ℕ => 4 / rate j ^ 2) (π ^ 2 / 2) := by
    convert hasSum_oddBasel.mul_left 2 using 1
    · ext j; dsimp [rate]; ring
    · ring
  have htail (j : ℕ) (hj : 0 < j) : 4 / rate j ^ 2 ≤ 1 / (j : ℝ) - 1 / (j + 1) := by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    dsimp [rate]
    field_simp
    nlinarith
  have hb (l : ℕ) : mass (N + l) ≤ mass N + 1 / N - 1 / ((N : ℝ) + l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      change (∑ j ∈ range ((N + l) + 1), _) ≤ _
      rw [sum_range_succ]
      have H := htail (N + l) (by omega)
      push_cast at H ⊢
      change mass (N + l) + _ ≤ _
      convert (add_le_add ih H) using 1
      ring_nf
  apply le_of_tendsto hsum.tendsto_sum_nat
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (hb l).trans (sub_le_self _ (by positivity))

private lemma cutoff_diag_upper {u : ℝ} (hu : 2 ≤ u) :
    potential (⌊u⌋₊ + 1) 0 ≤ log u + 4 := by
  have hup : 0 < u := by linarith
  have hl : log (2 * (⌊u⌋₊ : ℝ) + 1) ≤ log (3 * u) :=
    log_le_log (by positivity) (by linarith [Nat.floor_le hup.le])
  rw [log_mul (by norm_num) hup.ne'] at hl
  linarith [potential_diag ⌊u⌋₊, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

private lemma potential_energy {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (N : ℕ) (hA : 0 < mass N) {w : ℝ} (hw : 0 ≤ w) :
    (∑ i, (w - 1 - t i)) ≤ (∑ i, ∑ j, potential N (t i - t j)) + w ^ 3 / (12 * mass N) := by
  let a := mass N
  have hstep (j : ℕ) : (4 / rate j ^ 2) * (∑ i, (w - 1 - t i)) ≤
      a * (∑ i, ∑ l, 2 / rate j * exp (-rate j * |t i - t l|)) +
      (4 / rate j ^ 2) * (w ^ 3 / (12 * a)) := by
    let k := rate j
    have hk : 0 < k := rate_pos _
    have ha : 0 < a := hA
    have h := exponential_energy t ht (k := k) (b := 1 / (2 * a * k)) (rate_ge j) hw (by positivity)
    rw [← sum_div] at h
    simp_rw [← sum_div] at h
    simp_rw [← mul_sum]
    change 4 / k ^ 2 * _ ≤ a * (2 / k * _) + 4 / k ^ 2 * _
    apply le_trans (b := (4 * a) * (2 * (1 / (2 * a * k)) * ((∑ i, (w - 1 - t i)) / k)))
    · field_simp
      linarith
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * a)).trans
    field_simp
    linarith
  have H := sum_le_sum (s := range N) fun j _ => hstep j
  rw [← sum_mul, sum_add_distrib, ← sum_mul, ← mul_sum] at H
  change a * _ ≤ a * _ + a * _ at H
  rw [← mul_add] at H
  have H' := le_of_mul_le_mul_left H hA
  unfold potential
  conv_rhs =>
    enter [1, 2, i]
    rw [sum_comm]
  rwa [sum_comm] at H'

private lemma log_factor_le {x y : ℝ} (hxy : x ≠ y) (N : ℕ) :
    log |(exp x - exp y) / (exp x + exp y)| ≤ -potential N (x - y) := by
  have he : |(exp x - exp y) / (exp x + exp y)| = exp (-logTanhKernel |x - y|) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [abs_of_neg (sub_neg.mpr h), neg_sub]
      exact cauchyFactor_abs_exp h
    · rw [abs_of_pos (sub_pos.mpr h), ← cauchyFactor_abs_exp h, abs_div, abs_div,
        abs_sub_comm (exp x), add_comm (exp x)]
  rw [he, log_exp]
  exact neg_le_neg (potential_le (sub_ne_zero.mpr hxy) N)

private lemma triangle_sum (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) (m : ℕ) :
    ∑ i ∈ range m, ∑ j ∈ range m, f i j =
      ∑ i ∈ range m, (f i i + 2 * ∑ j ∈ range i, f i j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (f := fun i => f i i + _)]
    simp_rw [sum_range_succ (f := fun j => f _ j)]
    rw [sum_add_distrib, ih]
    rw [show (∑ i ∈ range m, f i m) = ∑ i ∈ range m, f m i from sum_congr rfl fun i _ => hf i m]
    ring

private theorem det_le_ramp {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (N : ℕ) (ha : 0 < mass N) (u w : ℝ) (hw : 0 ≤ w)
    (hd : u + potential N 0 ≤ w - 1) :
    (exp u • cauchyMatrix t).det ≤ exp (w ^ 3 / (12 * mass N)) := by
  classical
  let D := (exp u • cauchyMatrix t).det
  by_cases hpos : 0 < D
  · let x (i : ℕ) := if hi : i < m then t ⟨i, hi⟩ else 0
    have hx (i : Fin m) : x i = t i := dite_eq_left i.isLt
    have hinj : Function.Injective t := by
      intro i j h
      by_contra hij
      have hz : D = 0 := Matrix.det_zero_of_row_eq hij (by
        funext l; simp [cauchyMatrix, h, Matrix.smul_apply])
      linarith
    have hin : InjOn x (Set.Iio m) := by
      intro i hi j hj he
      have e := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩)
        (by simpa [x, show i < m from hi, show j < m from hj] using he)
      exact congrArg Fin.val e
    let a := fun i => exp (x i)
    have he := cauchy_log_energy a (fun _ => exp_pos _) m (fun i hi j hj h =>
      hin hi hj (exp_injective h)) u
    have hD : D = Matrix.det (exp u • (fun i j => 1 / (a i + a j) : Matrix (Fin m) (Fin m) ℝ)) := by
      simp only [D, a, hx]
      rfl
    rw [← hD] at he
    apply (log_le_iff_le_exp hpos).mp
    rw [he]
    let f := fun i j => potential N (x i - x j)
    have h1 : ∀ i : Fin m, u - log (2 * a i) +
        2 * ∑ j ∈ range i, log |(a i - a j) / (a i + a j)| ≤
        (w - 1 - x i) - (f i i + 2 * ∑ j ∈ range i, f i j) := by
      intro i
      have hpair : ∑ j ∈ range i, log |(a i - a j) / (a i + a j)| ≤ ∑ j ∈ range i, -f i j := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact log_factor_le (fun H => hj'.ne (hin (hj'.trans i.isLt) i.isLt H.symm)) N
      rw [sum_neg_distrib] at hpair
      rw [log_mul (by norm_num) (exp_pos _).ne', show log (a i) = x i from log_exp _]
      have hii : f i i = potential N 0 := by simp [f]
      rw [hii]
      linarith [log_nonneg (by norm_num : 1 ≤ (2 : ℝ))]
    apply (sum_le_sum fun i _ => h1 i).trans
    rw [sum_sub_distrib, sub_le_iff_le_add]
    have H := potential_energy t ht N ha hw
    have Htri := triangle_sum f (fun i j => by simp only [f, potential, abs_sub_comm (x i)]) m
    simp only [← Fin.sum_univ_eq_sum_range (n := m)] at Htri
    rw [← Htri, add_comm]
    simp only [f, hx]
    exact H
  · exact (not_lt.mp hpos).trans (exp_pos _).le

/-- Uniform Cauchy determinant estimate at quadratic precision. -/
theorem cauchyDetUpper : CauchyDetUpper := by
  refine ⟨50, 2, by norm_num, le_rfl, ?_⟩
  intro u hu m t ht
  let N := ⌊u⌋₊ + 1
  let a := mass N
  let A := π ^ 2 / 2
  let z := u + log u
  let w := z + 5
  have hup : 0 < u := by linarith
  have hN : u ≤ (N : ℝ) := by
    dsimp [N]; push_cast; exact (Nat.lt_floor_add_one _).le
  obtain ⟨ha, htail⟩ := mass_lower (N := N) (by dsimp [N]; omega)
  change 4 ≤ a at ha
  change A ≤ a + 1 / N at htail
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [pi_gt_three, sq_nonneg (π - 3)]
  have hap : 0 < a := by linarith
  have hAp : 0 < A := by linarith
  have htail' : A - a ≤ 1 / u := by linarith [one_div_le_one_div_of_le hup hN]
  have hz : 0 ≤ z := by dsimp [z]; linarith [log_nonneg (by linarith : 1 ≤ u)]
  have hzu : z ≤ 2 * u := by dsimp [z]; linarith [log_le_self hup.le]
  have hw : 0 ≤ w := by dsimp [w]; linarith
  have hwu : w ≤ 5 * u := by dsimp [w]; linarith
  apply (det_le_ramp t ht N hap u w hw ?_).trans
  · apply exp_le_exp.mpr
    change w ^ 3 / (12 * a) ≤ z ^ 3 / (6 * π ^ 2) + 50 * u ^ 2
    have hinv : 1 / a ≤ 1 / A + 1 / u := by
      have hprod : 1 ≤ a * A := one_le_mul_of_one_le_of_one_le (by linarith) hA
      have hh := (le_div_iff₀ hup).mp htail'
      field_simp
      nlinarith only [hh, hprod]
    have hcost := mul_le_mul_of_nonneg_left hinv (pow_nonneg hw 3)
    have hwcube := pow_le_pow_left₀ hw hwu 3
    have hwdiv : w ^ 3 / u ≤ 125 * u ^ 2 := (div_le_iff₀ hup).mpr (by linarith only [hwcube])
    have hzsq := pow_le_pow_left₀ hz hzu 2
    have hdiff : w ^ 3 - z ^ 3 ≤ 400 * u ^ 2 := by
      dsimp [w]
      nlinarith only [hzsq, hzu, hu, mul_nonneg (by linarith : 0 ≤ u - 2) hup.le,
        sq_nonneg (u - 2)]
    have hdiff' : w ^ 3 / A - z ^ 3 / A ≤ 400 * u ^ 2 := by
      rw [← sub_div, div_le_iff₀ hAp]
      exact hdiff.trans (le_mul_of_one_le_right (by positivity) hA)
    rw [show 6 * π ^ 2 = 12 * A by dsimp [A]; ring]
    simp only [← div_eq_mul_inv, one_div, mul_add] at hcost
    ring_nf at hcost hdiff' hwdiv ⊢
    linarith only [hcost, hdiff', hwdiv, sq_nonneg u]
  · change u + potential (⌊u⌋₊ + 1) 0 ≤ (u + log u + 5) - 1
    linarith [cutoff_diag_upper hu]

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/SmallBallSqrtSum.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/SmallBallSqrtSum.lean
-/

namespace Erdos.Problem524

open _root_.Real _root_.Finset

/-- Right-endpoint square-root sum used for the quantile grid and the mode count. -/
theorem sum_sqrt_succ_lower (m : ℕ) :
    2 * sqrt m ^ 3 ≤ 3 * ∑ i ∈ range m, sqrt ((i : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    let b := sqrt ((m : ℝ) + 1)
    let a := sqrt m
    have hab : b ^ 2 - a ^ 2 = 1 := by
      dsimp only [b, a]
      rw [sq_sqrt (by positivity), sq_sqrt (Nat.cast_nonneg _)]
      ring
    have h := mul_nonneg (sq_nonneg (b - a))
      (show 0 ≤ b + 2 * a from add_nonneg (sqrt_nonneg _) (by dsimp [a]; positivity))
    change 2 * b ^ 3 ≤ 3 * ((∑ i ∈ range m, sqrt ((i : ℝ) + 1)) + b)
    change 2 * a ^ 3 ≤ _ at ih
    nlinarith [congrArg (fun x => b * x) hab]

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/CauchyPotentialWitness.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/CauchyPotentialWitness.lean
-/

namespace Erdos.Problem524.Quantile

open _root_.Finset _root_.Real

noncomputable def rootIndex (i : ℕ) := sqrt ((i : ℝ) + 1)

private lemma rootIndex_pos (i : ℕ) : 0 < rootIndex i := by unfold rootIndex; positivity

private lemma rootIndex_sq (i : ℕ) : rootIndex i ^ 2 = (i : ℝ) + 1 := sq_sqrt (by positivity)

-- The square root inverts the cumulative mass measured from the right endpoint.
noncomputable def gridLog (L a : ℝ) (i : ℕ) := 2 * L - 2 * a * rootIndex i

private lemma quantile_gap {a : ℝ} (ha : 0 < a) (L : ℝ) {i k : ℕ} (hk : k < i) :
    (k + 1 : ℝ) * (a / rootIndex i) ≤ gridLog L a (i - 1 - k) - gridLog L a i := by
  rw [mul_div_assoc', div_le_iff₀ (rootIndex_pos i)]
  have hn : i - 1 - k + (k + 1) = i := by omega
  have hr := congrArg (fun k : ℕ => (k : ℝ)) hn
  push_cast at hr
  unfold gridLog
  have h : (k + 1 : ℝ) ≤ 2 * (rootIndex i - rootIndex (i - 1 - k)) * rootIndex i := by
    nlinarith [sq_nonneg (rootIndex i - rootIndex (i - 1 - k)),
      rootIndex_sq i, rootIndex_sq (i - 1 - k)]
  nlinarith [mul_le_mul_of_nonneg_right h ha.le]

private lemma quantile_pivot_bound {a : ℝ} (ha : 0 < a) (L : ℝ) (i : ℕ) (b : ℝ)
    (hb : ∑ j ∈ range i, logTanhKernel (gridLog L a j - gridLog L a i) ≤ b) :
    exp (-gridLog L a i / 2 - b - 1) ≤
      |laplaceMode (fun j => exp (gridLog L a j)) i (exp (gridLog L a i))| := by
  let u := gridLog L a
  have hlt {j : ℕ} (hj : j < i) : u i < u j := by
    dsimp [u, gridLog]
    have : rootIndex j < rootIndex i :=
      sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hj)
    nlinarith [mul_pos ha (sub_pos.mpr this)]
  have hr : |laplaceResidual (fun j => exp (u j)) i (exp (u i))| =
      exp (-(∑ j ∈ range i, logTanhKernel (u j - u i))) := by
    rw [laplaceResidual, abs_prod, ← sum_neg_distrib, exp_sum]
    exact prod_congr rfl fun j hj => cauchyFactor_abs_exp (hlt (mem_range.mp hj))
  have hd : sqrt (2 * exp (u i)) / (exp (u i) + exp (u i)) =
      (sqrt 2)⁻¹ * exp (-(u i / 2)) := by
    have hh : exp (u i) = exp (u i / 2) ^ 2 := by rw [← exp_nat_mul]; norm_num; ring
    rw [hh, Real.sqrt_mul (by norm_num), sqrt_sq (exp_pos _).le, exp_neg]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  change _ ≤ |laplaceResidual _ i _ * sqrt (2 * exp (u i)) / (exp (u i) + exp (u i))|
  conv_rhs => rw [mul_div_assoc]
  rw [abs_mul, abs_of_pos (by positivity : 0 < sqrt _ / (_ + _)), hd, hr]
  have h2 : exp (-1) ≤ (sqrt 2)⁻¹ := by
    rw [exp_neg]; apply inv_anti₀ (by positivity)
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ exp (-(∑ j ∈ range i, logTanhKernel (u j - u i)) + (-1) + -(u i / 2)) := by
      apply exp_le_exp.mpr
      dsimp only [u]
      linarith
    _ ≤ _ := by rw [exp_add, exp_add, mul_assoc]; gcongr

private lemma reciprocal_root_sum (m : ℕ) :
    ∑ i ∈ range m, (rootIndex i)⁻¹ ≤ 2 * sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hsq := rootIndex_sq m
    have hprev := sq_sqrt (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
    have hstep : (rootIndex m)⁻¹ ≤ 2 * (rootIndex m - sqrt m) := by
      rw [← one_div, div_le_iff₀ (rootIndex_pos m)]
      nlinarith [sq_nonneg (rootIndex m - sqrt m)]
    change _ ≤ 2 * rootIndex m
    linarith

/-- Sharpening the interaction on each quantile by half of its missing endpoint
logarithm cancels the dilation of the sampling times by a factor of `2L`. -/
private lemma quantile_pivot {a L : ℝ} (ha : 0 < a) (ha2 : a ^ 2 = π ^ 2 / 2)
    (hL : 0 < L) (H : ℝ) (i : ℕ) :
    exp (-H + log (2 * L) / 2 + a * rootIndex i / 2 - 1 - a * L / 2 * (rootIndex i)⁻¹) ≤
      |laplaceMode (fun j => exp (gridLog H a j)) i (exp (gridLog H a i))| := by
  let r := rootIndex i
  have hr : 0 < r := rootIndex_pos _
  have hd := div_pos ha hr
  have h := sum_logTanhKernel_midpoint_le hd i _ (fun _ hk => quantile_gap ha H (i := i) hk)
  rw [sum_range_reflect (fun j => logTanhKernel (gridLog H a j - gridLog H a i))] at h
  have heq : π ^ 2 / 4 = (a / r) * (a * r / 2) := by field_simp; nlinarith
  rw [heq] at h
  have hb : ∑ j ∈ range i, logTanhKernel (gridLog H a j - gridLog H a i) ≤
      a * r / 2 - log (2 / (a / r)) / 2 := by
    apply le_of_mul_le_mul_left (a := a / r) _ hd
    linarith only [h]
  apply le_trans _ (quantile_pivot_bound ha H i _ hb)
  apply exp_le_exp.mpr
  have hlog := log_le_self (div_pos (mul_pos ha hL) hr).le
  have hsplit : log (2 * L) = log (2 / (a / r)) + log (a * L / r) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  dsimp only [gridLog]
  rw [hsplit]
  rw [div_eq_mul_inv (a * L) r] at hlog ⊢
  dsimp only [r] at *
  linarith

noncomputable def scale := sqrt (π ^ 2 / 2)

theorem scale_sq : scale ^ 2 = π ^ 2 / 2 := sq_sqrt (by positivity)

theorem one_le_scale : 1 ≤ scale := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  change 1 ^ 2 ≤ scale ^ 2
  nlinarith only [scale_sq, pi_gt_three, sq_nonneg (π - 3)]

noncomputable def count (L : ℝ) := ⌊(L / scale) ^ 2⌋₊

theorem count_le {L : ℝ} (hL : 0 ≤ L) : (count L : ℝ) ≤ L ^ 2 := by
  have ha := one_le_scale
  have hap : 0 < scale := by linarith
  exact (Nat.floor_le (sq_nonneg _)).trans (pow_le_pow_left₀ (div_nonneg hL hap.le)
    ((div_le_iff₀ hap).mpr (le_mul_of_one_le_right hL ha)) 2)

theorem gridLog_bounds {L : ℝ} (hL : 0 ≤ L) (H : ℝ) (i : Fin (count L)) :
    2 * H - 2 * L ≤ gridLog H scale i ∧ gridLog H scale i ≤ 2 * H := by
  have ha := one_le_scale
  have hap : 0 < scale := by linarith
  have hi : (i : ℝ) + 1 ≤ count L := by exact_mod_cast i.isLt
  change (i : ℝ) + 1 ≤ (⌊(L / scale) ^ 2⌋₊:ℝ) at hi
  have hs : rootIndex i ≤ L / scale := le_of_sq_le_sq
    (by linarith only [rootIndex_sq i, hi, Nat.floor_le (sq_nonneg (L / scale))])
    (div_nonneg hL hap.le)
  have h := (le_div_iff₀ hap).mp hs
  dsimp [gridLog]
  constructor <;> nlinarith [mul_pos hap (rootIndex_pos i)]

/-- The pivot product works for any log-time translation of the same quantiles. -/
theorem pivot_product {L : ℝ} (hL : max 2 scale ≤ L) (H : ℝ) :
    let m := count L
    let t := fun j => exp (gridLog H scale j)
    exp (m * (-H + log (2 * L) / 2) + L ^ 3 / scale ^ 2 / 3 - (4 + scale) * L ^ 2 + m / 2) ≤
      ∏ i : Fin m, |laplaceMode t i (t i)| := by
  let a := scale
  have ha1 : 1 ≤ a := one_le_scale
  have ha : 0 < a := by linarith
  have hL2 := (le_max_left ..).trans hL
  have hLa := (le_max_right ..).trans hL
  have hLpos : 0 < L := by linarith
  let B := L / a
  have hB : 1 ≤ B := (le_div_iff₀ ha).mpr (by linarith)
  have hBL : B ≤ L := (div_le_iff₀ ha).mpr (by nlinarith [mul_le_mul_of_nonneg_left ha1 hLpos.le])
  let m := ⌊B ^ 2⌋₊
  have hm : (m : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have hmL := hm.trans (pow_le_pow_left₀ (by linarith : 0 ≤ B) hBL 2)
  have hsq := sq_sqrt (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
  have hrL : sqrt m ≤ L := le_of_sq_le_sq (by linarith only [hsq, hmL]) hLpos.le
  have hrB : B - 1 ≤ sqrt m := by
    have hf : B ^ 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    by_contra! h
    nlinarith only [hf, hsq, mul_pos (by linarith : 0 < B - (sqrt m + 1))
      (by positivity : 0 < B + (sqrt m + 1)), sqrt_nonneg (m : ℝ)]
  let t := fun j : ℕ => exp (gridLog H a j)
  let w := fun i : ℕ => -H + log (2 * L) / 2 + a * rootIndex i / 2 - 1 - a * L / 2 * (rootIndex i)⁻¹
  have hw : exp (∑ i ∈ range m, w i) ≤ ∏ i : Fin m, |laplaceMode t i (t i)| := by
    rw [exp_sum, ← Fin.prod_univ_eq_prod_range]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun i _ => quantile_pivot ha scale_sq hLpos H i)
  apply le_trans _ hw
  apply exp_le_exp.mpr
  simp only [w, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_div, ← mul_sum]
  have hsum := mul_le_mul_of_nonneg_left (sum_sqrt_succ_lower m) ha.le
  have hinv := mul_le_mul_of_nonneg_left (reciprocal_root_sum m) (show 0 ≤ a * L / 2 by positivity)
  have hcube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ B - 1) hrB 3) ha.le
  have hfac : a * B = L := by dsimp [B]; field_simp
  have h3 : a * B ^ 3 = L ^ 3 / a ^ 2 := by dsimp [B]; field_simp
  have h2 : a * B ^ 2 ≤ L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hBL hLpos.le,
      congrArg (fun x => x * B) hfac]
  change (m : ℝ) * (-H + log (2 * L) / 2) + L ^ 3 / a ^ 2 / 3 - (4 + a) * L ^ 2 + m / 2 ≤ _
  dsimp only [rootIndex] at *
  nlinarith only [hsum, hinv, hcube, h3, h2, hmL, ha.le, hB,
    mul_nonneg ha.le (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hrL hLpos.le)),
    mul_nonneg ha.le (sub_nonneg.mpr hB),
    mul_nonneg ha.le (sub_nonneg.mpr (by nlinarith : 1 ≤ L ^ 2)),
    sq_nonneg L, hfac, hLpos.le]

end Erdos.Problem524.Quantile

end

/-! ### Upstream module `Erdos/Problem524/SmallBallGramComparison.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/SmallBallGramComparison.lean
-/

namespace Erdos.Problem524
open _root_.Matrix _root_.Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_shift_eq_prod {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (d : ℝ) :
    (d • (1 : Matrix ι ι ℝ) + A).det = ∏ i, (d + hA.eigenvalues i) := by
  let U := Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  have he : d • (1 : Matrix ι ι ℝ) + A =
      U (d • 1 + diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
    simp only [map_add, map_smul, map_one, U]
    rw [← hA.spectral_theorem]
  rw [he, Unitary.conjStarAlgAut_apply, det_mul_comm, ← mul_assoc]
  simp only [Unitary.coe_star_mul_self, one_mul]
  have hd : d • (1 : Matrix ι ι ℝ) = diagonal (fun _ => d) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, diagonal_add, det_diagonal]
  rfl

/-- If a positive Gram factor fits below a matrix in the Loewner order,
its squared determinant bounds the larger determinant. -/
theorem det_gram_le_of_psd_sub (B C : Matrix ι ι ℝ) (hC : IsUnit C.det)
    (h : (B - C * Cᴴ).PosSemidef) : (C * Cᴴ).det ≤ B.det := by
  let D := C⁻¹ * (B - C * Cᴴ) * (C⁻¹)ᴴ
  have hD : D.PosSemidef := h.mul_mul_conjTranspose_same _
  have hd : 1 ≤ (1 + D).det := by
    rw [← one_smul ℝ (1 : Matrix ι ι ℝ), det_shift_eq_prod hD.1]
    exact one_le_prod₀ fun i _ => by linarith [hD.eigenvalues_nonneg i]
  have he : C * (1 + D) * Cᴴ = B := by
    have hh : (C⁻¹)ᴴ * Cᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv _ hC, conjTranspose_one]
    simp only [D, mul_add, mul_one, add_mul, ← mul_assoc, mul_nonsing_inv _ hC, one_mul]
    rw [mul_assoc, hh, mul_one]
    abel
  rw [← he, det_mul, det_mul, det_mul]
  have hn : 0 ≤ C.det * Cᴴ.det := by simp [mul_self_nonneg]
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hd)]

/-- Entrywise perturbation by at most `e` costs at most `card ι * e` on the diagonal. -/
theorem diagonal_shift_sub_psd {E : Matrix ι ι ℝ} (hE : E.IsHermitian)
    {e d : ℝ} (he : 0 ≤ e) (h : ∀ i j, |E i j| ≤ e)
    (hd : Fintype.card ι * e ≤ d) : (d • (1 : Matrix ι ι ℝ) - E).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(isHermitian_one.smul (show IsSelfAdjoint d from rfl)).sub hE, fun x => ?_⟩
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  calc
    x ⬝ᵥ E *ᵥ x ≤ ∑ i, ∑ j, |x i| * e * |x j| := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      calc
        _ ≤ |x i * (E i j * x j)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul, abs_mul, ← mul_assoc]; gcongr; exact h i j
    _ = e * (∑ i, |x i|) ^ 2 := by simp only [← mul_sum, ← sum_mul, pow_two]; ring
    _ ≤ e * ((Fintype.card ι : ℝ) * ∑ i, (x i) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ he
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |x i|)
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm e]
      apply mul_le_mul_of_nonneg_right hd
        (show 0 ≤ ∑ i, (x i) ^ 2 by positivity) |>.trans_eq
      simp [dotProduct, pow_two]

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem1144/HarperFreshCoefficientScreen.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperFreshCoefficientScreen.lean
-/

namespace Erdos
namespace Problem1144

/-!
# An independent middle-prime screen for the Harper fresh walk

If `N < X * Y`, then every coefficient of the fresh-prime process cut at `X`
has quotient cutoff below `Y`.  This file turns that arithmetic observation
into pointwise invariance under flipping any finite set of prime coordinates
in the middle range `(Y, X]`.

The statements are deliberately pointwise.  Together with
`measurePreserving_freshSignFlip`, they are the exact finite-coordinate input
for conditioning or reflection arguments which expose the middle-prime screen
after the fresh coefficient cloud has been selected.
-/

/-! ## The exact `X^(1/3)` split on the power-of-two schedule -/

end Problem1144
end Erdos

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateReflection.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateReflection.lean
-/

namespace Erdos.Problem1144

/-!
# Reflection for the stationary-field candidate

The two reflection steps in equations (31) and (36) are finite-measure
statements. A common measure-preserving map fixes the old data and negates
every fresh coordinate. It therefore works after restricting the law to any
measurable invariant cylinder. No independence or analytic estimate is hidden
in the statements below.
-/

end Erdos.Problem1144

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateGaussianComparison.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateGaussianComparison.lean
-/

namespace Erdos.Problem1144

/-!
# A reflection substitute for Anderson's Gaussian comparison

The final cylinder argument only requires a fixed positive crossing
probability. Adding an independent symmetric vector preserves at least half
the probability of an absolute maximum crossing. Realizing a positive
semidefinite covariance difference as an independent Gaussian residual
therefore supplies every PSD comparison needed by the candidate, with a
factor of two instead of Anderson's sharper constant one.
-/

end Erdos.Problem1144

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateEnvelope.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateEnvelope.lean
-/

namespace Erdos.Problem1144

/-!
# Finite-cylinder concentration for the upper-envelope argument

The stationary candidate uses concentration under a fixed finite assignment,
rather than a stagewise lower conditional probability. This file proves that
probability reduction directly from finite-cylinder approximation.
-/

end Erdos.Problem1144

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateScreen.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateScreen.lean
-/

namespace Erdos.Problem1144

/-!
# The retained-grid upper-envelope screen

This is the finite-scale argument behind candidate equations (37)--(39).
The old negative-tail budget controls the probability of a sparse good set.
On its complement, reflection turns an absolute fresh crossing into a positive
crossing on a good old coordinate, contradicting an upper envelope.
-/

end Erdos.Problem1144

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateCylinderScreen.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateCylinderScreen.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateLogProcess.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateLogProcess.lean
-/

namespace Erdos.Problem1144

/-!
# The stationary candidate's literal log-time process

The real-time process uses the exact cutoff `floor (exp t)` and the paper's
normalization `exp (t / 2)`, with value zero at negative times. Its relation
to the natural-cutoff normalization involves a deterministic factor in
`[0,1]`; this preserves every nonnegative upper envelope.
-/

end Erdos.Problem1144

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateLogScreen.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateLogScreen.lean
-/

namespace Erdos.Problem1144

/-!
# The candidate's literal log-time cylinder screen

Both the old selector and the fresh crossing use `exp(t / 2)` normalization.
The deterministic floor correction is retained in every finite-grid field;
no comparison at a randomly selected endpoint is needed.
-/

end Erdos.Problem1144

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateCovariance.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateCovariance.lean
-/

end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateGaussianCoupling.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateGaussianCoupling.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set _root_.Matrix WithLp
namespace Erdos.Problem1144

/-!
# Finite-dimensional Gaussian coupling for square-integrable kernels

Two finite kernel families can share a joint Gaussian Gram law. Its coordinate
errors have exactly the squared kernel distances as their second moments.
This supplies the finite-grid coupling construction without a Brownian path.
-/

theorem candidate_gaussian_eval_memLp_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (i : ι) :
    MemLp (fun x => x i) 2 (multivariateGaussian (0 : EuclideanSpace ℝ ι) A) := by
  have h := (IsGaussian.memLp_two_id (μ := gaussianReal 0 (A i i).toNNReal)).comp_measurePreserving
    (measurePreserving_eval_multivariateGaussian (μ := 0) hA (i := i))
  simpa using h

end Erdos.Problem1144

end
end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateGaussianLinear.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateGaussianLinear.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Matrix WithLp
open scoped BigOperators RealInnerProductSpace

namespace Erdos.Problem1144

/-- The actual finite linear combination of independent Gaussian noises. -/
noncomputable def candidateGaussianLinear {ι P : Type*} [Fintype ι] [Fintype P]
    (c : Matrix ι P ℝ) : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ ι where
  toFun x := toLp 2 (fun i => ∑ p, c i p * x p)
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by ext i; simp [Finset.mul_sum, mul_left_comm]
  cont := Continuous.comp' (by fun_prop) (continuous_pi (by dsimp; fun_prop))

/-- Finite Gaussian linear combinations have their literal Gram covariance. -/
theorem candidate_gaussian_linear_covariance {ι P : Type*} [Fintype ι] [Fintype P]
    [DecidableEq P] (c : Matrix ι P ℝ) (i j : ι) :
    cov[fun x => ∑ p, c i p * x p, fun x => ∑ p, c j p * x p;
      multivariateGaussian (0 : EuclideanSpace ℝ P) 1] = ∑ p, c i p * c j p := by
  have hi (p : P) := (candidate_gaussian_eval_memLp_two (Matrix.PosSemidef.one :
    (1 : Matrix P P ℝ).PosSemidef) p).const_mul (c i p)
  have hj (p : P) := (candidate_gaussian_eval_memLp_two (Matrix.PosSemidef.one :
    (1 : Matrix P P ℝ).PosSemidef) p).const_mul (c j p)
  rw [covariance_fun_sum_fun_sum hi hj]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
  simp [Matrix.one_apply, mul_ite]

/-- A finite standard Gaussian vector mapped through the actual coefficients
has the Gram Gaussian law, including singular and rectangular cases. -/
theorem candidate_measurePreserving_gaussian_linear
    {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq ι] [DecidableEq P]
    (c : Matrix ι P ℝ) :
    MeasurePreserving (candidateGaussianLinear c)
      (multivariateGaussian (0 : EuclideanSpace ℝ P) 1)
      (multivariateGaussian 0 (c * cᴴ)) where
  measurable := by fun_prop
  map_eq := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian]
      · simp
      · exact IsGaussian.integrable_id
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have he (i : ι) : (fun x => ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, x⟫) ∘
          candidateGaussianLinear c = fun x => ∑ p, c i p * x p := by
        ext x
        change ⟪EuclideanSpace.basisFun ι ℝ i, candidateGaussianLinear c x⟫ = _
        exact EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι) (candidateGaussianLinear c x) i
      simp_rw [he, candidate_gaussian_linear_covariance,
        covarianceBilin_multivariateGaussian (posSemidef_self_mul_conjTranspose c)]
      simp [Matrix.mul_apply]
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · fun_prop
    · exact IsGaussian.memLp_two_id

/-- The Gram law is the pushforward of the literal product of independent
standard real normal variables, the law used by the replacement theorem. -/
theorem candidate_measurePreserving_pi_gaussian_linear
    {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq ι] [DecidableEq P]
    (c : Matrix ι P ℝ) :
    MeasurePreserving (fun x : P → ℝ => toLp 2 (fun i => ∑ p, c i p * x p))
      (Measure.pi (fun _ : P => gaussianReal 0 1))
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) (c * cᴴ)) := by
  have hto : MeasurePreserving (toLp 2 : (P → ℝ) → EuclideanSpace ℝ P)
      (Measure.pi (fun _ : P => gaussianReal 0 1))
      (multivariateGaussian 0 (1 : Matrix P P ℝ)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [map_pi_eq_stdGaussian, multivariateGaussian_zero_one]
  exact (candidate_measurePreserving_gaussian_linear c).comp hto

end Erdos.Problem1144

end
end

/-! ### Upstream module `Erdos/Problem524/FiniteSmallBall.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/FiniteSmallBall.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Matrix _root_.Set _root_.Finset
namespace Erdos.Problem524

variable {ι : Type*} [Fintype ι]

/-- Deterministic upper truncation on any nonnegatively weighted quadrature. -/
theorem grid_energy_le (w x : ι → ℝ) {d : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, |x i| ≤ d) :
    ∑ i, w i * x i ^ 2 ≤ (∑ i, w i) * d ^ 2 := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_left₀ (abs_nonneg (x i)) (hx i) 2) (hw i)

private theorem normal_laplace {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, Real.exp (-a * x ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 + 2 * a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  simp_rw [mul_assoc, ← Real.exp_add]
  have he (x : ℝ) : -(x ^ 2) / 2 + -a * x ^ 2 = -(a + 1/2) * x ^ 2 := by ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1
  field_simp
  ring

/-- Exponential Markov for the diagonal Gaussian energy. No eigenvalue has to
be strictly positive, and the event can be any subset of the energy ball. -/
theorem gaussian_energy_laplace (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (A : Set (ι → ℝ)) {s b : ℝ} (hs : 0 ≤ s)
    (hA : ∀ x ∈ A, ∑ i, v i * x i ^ 2 ≤ b) :
    Real.exp (-s * b) * (Measure.pi fun _ : ι => gaussianReal 0 1).real A ≤
      ∏ i, (Real.sqrt (1 + 2 * (s * v i)))⁻¹ := by
  let μ := Measure.pi fun _ : ι => gaussianReal 0 1
  let f := fun x : ι → ℝ => Real.exp (-s * ∑ i, v i * x i ^ 2)
  have hf (x) : f x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sum_nonneg fun i _ =>
      mul_nonneg (hv i) (sq_nonneg _)))
  have hi : Integrable f μ := Integrable.of_bound
    (Continuous.aestronglyMeasurable (by dsimp [f]; fun_prop)) 1
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), f] using hf x)
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x => (Real.exp_pos _).le : 0 ≤ᵐ[μ] f) hi (Real.exp (-s * b))
  calc
    _ ≤ Real.exp (-s * b) * μ.real {x | Real.exp (-s * b) ≤ f x} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hA x hx) (neg_nonpos.mpr hs))) (Real.exp_pos _).le
    _ ≤ ∫ x, f x ∂μ := h
    _ = _ := by
      simp only [f, μ, mul_sum, Real.exp_sum]
      rw [integral_fintype_prod_eq_prod (f := fun i x => Real.exp (-s * (v i * x ^ 2)))]
      apply prod_congr rfl
      intro i _
      simpa [neg_mul, mul_assoc] using normal_laplace (mul_nonneg hs (hv i))

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/IndependentModeLower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/IndependentModeLower.lean
-/

namespace Erdos.Problem524

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Matrix _root_.Set WithLp _root_.Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Synthesis in the covariance eigenbasis, including zero modes. -/
noncomputable def spectralSample {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : ι → ℝ) :
    EuclideanSpace ℝ ι :=
  hS.1.eigenvectorBasis.repr.symm (toLp 2 fun i => Real.sqrt (hS.1.eigenvalues i) * x i)

theorem spectralSample_energy {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : ι → ℝ) :
    ‖spectralSample hS x‖ ^ 2 = ∑ i, hS.1.eigenvalues i * x i ^ 2 := by
  simp [spectralSample, EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (hS.eigenvalues_nonneg _)]

/-- The PSD Gaussian law is the image of independent standard real normals
under spectral synthesis. -/
theorem spectralSample_preserving {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    MeasurePreserving (spectralSample hS) (Measure.pi fun _ => gaussianReal 0 1)
      (multivariateGaussian 0 S) := by
  let U : Matrix ι ι ℝ := hS.1.eigenvectorUnitary
  let d := fun i => Real.sqrt (hS.1.eigenvalues i)
  let C := U * diagonal d
  have hC : C * Cᴴ = S := by
    have hd : diagonal d * (diagonal d)ᴴ = diagonal (RCLike.ofReal ∘ hS.1.eigenvalues) := by
      simp [d, Real.mul_self_sqrt (hS.eigenvalues_nonneg _)]
    calc
      _ = U * (diagonal d * (diagonal d)ᴴ) * Uᴴ := by simp only [C, conjTranspose_mul, mul_assoc]
      _ = S := by rw [hd]; exact hS.1.spectral_theorem.symm
  have h := Erdos.Problem1144.candidate_measurePreserving_pi_gaussian_linear C
  rw [hC] at h
  convert h using 1
  funext x
  rw [spectralSample, ← OrthonormalBasis.sum_repr_symm]
  ext i
  simp only [ofLp_sum, ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro j _
  simp only [C, U, d, mul_diagonal, Matrix.IsHermitian.eigenvectorUnitary_apply]
  ring

/-- A pointwise test with an energy bound under a PSD law inherits the
eigenvalue Chernoff bound. For a grid box use `grid_energy_le` on its
quadrature-weighted coordinates. -/
theorem spectral_event_upper {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {A : Set (EuclideanSpace ℝ ι)} (hm : MeasurableSet A) {s b : ℝ} (hs : 0 ≤ s)
    (hA : ∀ y ∈ A, ‖y‖ ^ 2 ≤ b) :
    Real.exp (-s * b) * (multivariateGaussian 0 S).real A ≤
      ∏ i, (Real.sqrt (1 + 2 * (s * hS.1.eigenvalues i)))⁻¹ := by
  unfold Measure.real
  rw [← (spectralSample_preserving hS).measure_preimage hm.nullMeasurableSet]
  apply gaussian_energy_laplace _ hS.eigenvalues_nonneg _ hs
  intro x hx
  rw [← spectralSample_energy hS]
  exact hA _ hx

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/FiniteUpperSmallBall.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/FiniteUpperSmallBall.lean
-/

namespace Erdos.Problem524

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Real _root_.Matrix _root_.Finset WithLp

/-- Evaluation matrix for the one-indexed profile. -/
noncomputable def finiteGaussGrid {m : ℕ} (n : ℕ) (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ := fun i k =>
  (sqrt n)⁻¹ * exp (-(((k : ℝ) + 1) * t i / n))

/-- Covariance of the profile sampled at the specified times. -/
noncomputable def finiteGaussCov {m : ℕ} (n : ℕ) (t : Fin m → ℝ) :=
  finiteGaussGrid n t * (finiteGaussGrid n t)ᴴ

theorem finiteGaussCov_psd {m : ℕ} (n : ℕ) (t : Fin m → ℝ) :
    (finiteGaussCov n t).PosSemidef := posSemidef_self_mul_conjTranspose _

theorem finiteGaussCov_apply {m n : ℕ} (t : Fin m → ℝ) (i j : Fin m) :
    finiteGaussCov n t i j = (∑ k : Fin n,
      exp ((-(t i + t j) / n) * ((k : ℝ) + 1))) / n := by
  rw [finiteGaussCov, Matrix.mul_apply, Finset.sum_div]
  apply sum_congr rfl
  intro k _
  simp only [conjTranspose_apply, star_trivial, finiteGaussGrid]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), ← exp_add]
  ring_nf

/-- Error against the truncated continuum covariance, before adding the
positive semidefinite tail of the full Cauchy Gram. -/
theorem finiteGaussCov_truncated_error {m n : ℕ} (hn : 0 < n) (t : Fin m → ℝ) (i j : Fin m)
    (hz : 0 < t i + t j) :
    |finiteGaussCov n t i j - (1 - exp (-(t i + t j))) / (t i + t j)| ≤ 1 / (n : ℝ) := by
  let z := t i + t j
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := -z / n
  have hc : c < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) hn'
  let f := fun x : ℝ => exp (c * x)
  have ha : Antitone f := fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonpos_left h hc.le)
  have hu := AntitoneOn.sum_le_integral (a := n) (x₀ := 0) (ha.antitoneOn _)
  have hl := AntitoneOn.integral_le_sum (a := n) (x₀ := 0) (ha.antitoneOn _)
  simp only [zero_add] at hu hl
  have hi : ∫ x in 0..(n : ℝ), f x = ((1 - exp (-z)) / z) * n := by
    have hd (x : ℝ) : HasDerivAt (fun y => exp (c * y) / c) (f x) x := by
      have h1 : HasDerivAt (fun y => exp (c * y) / c) (exp (c * x) * (c * 1) / c) x :=
        ((hasDerivAt_id x).const_mul c).exp.div_const c
      simpa [f, hc.ne] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _)]
    simp [c, hn'.ne', div_eq_mul_inv]
    ring
  have ht := sum_range_succ' (fun k : ℕ => f k) n
  rw [sum_range_succ] at ht
  have hf : f (n : ℝ) = exp (-z) := by simp [f, c, hn'.ne']
  rw [Nat.cast_zero, hf, show f 0 = 1 by simp [f]] at ht
  rw [hi] at hu hl
  rw [finiteGaussCov_apply, Fin.sum_univ_eq_sum_range (fun k : ℕ => f ((k : ℝ) + 1))]
  change |(∑ k ∈ range n, f ((k : ℝ) + 1)) / n - (1 - exp (-z)) / z| ≤ 1 / n
  simp only [Nat.cast_succ] at ht hu
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hn']
    rw [add_mul, neg_mul, one_div_mul_cancel hn'.ne']
    linarith [exp_pos (-z)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne']
    linarith

/-- The right-endpoint discretization error is bounded by one mesh width.
The second term is the exact continuous tail past the last cell. -/
theorem finiteGaussCov_error {m n : ℕ} (hn : 0 < n) (t : Fin m → ℝ) (i j : Fin m)
    (hz : 0 < t i + t j) :
    |finiteGaussCov n t i j - 1 / (t i + t j)| ≤
      1 / (n : ℝ) + exp (-(t i + t j)) / (t i + t j) := by
  let z := t i + t j
  have h := finiteGaussCov_truncated_error hn t i j hz
  have he : 0 ≤ exp (-z) / z := div_nonneg (exp_pos _).le hz.le
  calc
    _ = |(finiteGaussCov n t i j - (1 - exp (-z)) / z) - exp (-z) / z| := by
      congr 1
      dsimp [z]
      ring
    _ ≤ _ := (abs_sub ..).trans (add_le_add h (abs_of_nonneg he).le)

/-- Grid-energy Chernoff inequality for the actual finite-degree small ball. -/
theorem finiteGaussSmallBall_grid_upper {m n : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    exp (-s * (m * r ^ 2)) * finiteGaussSmallBall n r ≤
      ∏ i, (sqrt (1 + 2 * (s * (finiteGaussCov_psd n t).1.eigenvalues i)))⁻¹ := by
  let A := {y : EuclideanSpace ℝ (Fin m) | ∀ i, |y i| ≤ r}
  have hm : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hle : finiteGaussSmallBall n r ≤ (multivariateGaussian 0 (finiteGaussCov n t)).real A := by
    unfold Measure.real finiteGaussCov
    rw [← (Problem1144.candidate_measurePreserving_pi_gaussian_linear
      (finiteGaussGrid n t)).measure_preimage hm.nullMeasurableSet]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro g hg i
    convert hg (t i) (ht i) using 2
    simp only [finiteGaussPoly, mul_sum, finiteGaussGrid]
    apply sum_congr rfl
    intro k _
    ring
  apply (mul_le_mul_of_nonneg_left hle (exp_pos _).le).trans
  apply spectral_event_upper (finiteGaussCov_psd n t) hm hs
  intro y hy
  simpa [EuclideanSpace.real_norm_sq_eq] using grid_energy_le (fun _ => 1) (fun i => y i)
    (fun _ => zero_le_one) hy

/-- A mesh error small compared with the radius squared can be absorbed by the
identity in the Gaussian transform. This comparison needs no inverse-Gram estimate. -/
theorem finiteGaussSmallBall_mul_pivots {m n : ℕ} (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    {r : ℝ} (hr : 0 < r) {e : ℝ} (he : 0 ≤ e) (hd : m * e ≤ r ^ 2)
    (herr : ∀ i j : Fin m, |finiteGaussCov n (fun k : Fin m => a k) i j -
      1 / (a i + a j)| ≤ e) :
    finiteGaussSmallBall n r * (∏ i : Fin m, |laplaceMode a i (a i)|) ≤
      exp (m / 2) * r ^ m := by
  let S := finiteGaussCov n (fun k : Fin m => a k)
  let C : Matrix (Fin m) (Fin m) ℝ := fun i j => laplaceMode a j (a i)
  let G : Matrix (Fin m) (Fin m) ℝ := fun i j => 1 / (a i + a j)
  have hG : C * Cᴴ = G := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa [C, G] using laplace_grid_gram a ha m
  have hS : S.PosSemidef := finiteGaussCov_psd _ _
  have hps := diagonal_shift_sub_psd
    (((hG ▸ (posSemidef_self_mul_conjTranspose C)).1).sub hS.1) he
    (d := r ^ 2) (fun i j => by rw [Matrix.sub_apply]; simpa [G, S, abs_sub_comm] using herr i j)
    (by simpa using hd)
  have hp : (r ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) + S - C * Cᴴ).PosSemidef := by
    rw [hG]
    convert hps using 1
    abel
  let P := ∏ i : Fin m, |laplaceMode a i (a i)|
  have hP : 0 ≤ P := prod_nonneg fun _ _ => abs_nonneg _
  have hP2 : P ^ 2 = G.det := by
    dsimp only [P]
    rw [laplace_grid_det a ha, ← abs_prod, sq_abs]
  by_cases hzero : P = 0
  · change _ * P ≤ _
    rw [hzero, mul_zero]; positivity
  have hC : IsUnit C.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [← hG, det_mul, hz, zero_mul] at hP2
    exact (pow_ne_zero 2 hzero) hP2
  have hh := det_gram_le_of_psd_sub _ _ hC hp
  rw [hG, ← hP2, det_shift_eq_prod hS.1] at hh
  let v := hS.1.eigenvalues
  let s := 1 / (2 * r ^ 2)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have h := finiteGaussSmallBall_grid_upper (n := n) (fun k : Fin m => a k)
    (fun k => (ha k).le) r hs
  change exp (-s * (m * r ^ 2)) * _ ≤ ∏ i, (sqrt (1 + 2 * (s * v i)))⁻¹ at h
  have hroot i : sqrt (1 + 2 * (s * v i)) = sqrt (r ^ 2 + v i) / r := by
    rw [show 1 + 2 * (s * v i) = (r ^ 2 + v i) / r ^ 2 by dsimp [s]; field_simp,
      Real.sqrt_div (by dsimp [v]; positivity [hS.eigenvalues_nonneg i]), Real.sqrt_sq hr.le]
  let D := ∏ i, sqrt (r ^ 2 + v i)
  have hD : 0 < D := prod_pos fun i _ => sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (hS.eigenvalues_nonneg i))
  have hPD : P ≤ D := by
    rw [← Real.sqrt_sq hP]
    apply (Real.sqrt_le_sqrt hh).trans_eq
    exact Real.sqrt_prod _ fun i _ => add_nonneg (sq_nonneg _) (hS.eigenvalues_nonneg i)
  have hsr : -s * (m * r ^ 2) = -(m / 2 : ℝ) := by dsimp [s]; field_simp
  simp only [hsr, hroot, inv_div, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    exp_neg] at h
  change (exp (m / 2))⁻¹ * finiteGaussSmallBall n r ≤ r ^ m / D at h
  have h' := (le_div_iff₀ hD).mp h
  rw [mul_assoc, ← div_eq_inv_mul, div_le_iff₀ (exp_pos _)] at h'
  exact (mul_le_mul_of_nonneg_left hPD ENNReal.toReal_nonneg).trans (h'.trans_eq (mul_comm _ _))

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/ThetaOneUpper.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneUpper.lean
-/

namespace Erdos.Problem524

open _root_.Finset _root_.Real Quantile

/-- A direct mesh comparison at original Laplace times at least `2L`. -/
theorem finiteGaussSmallBall_quantile_upper {L : ℝ} {n : ℕ} (hL : max 2 scale ≤ L)
    (hn' : exp (4 * L) ≤ (n : ℝ)) :
    finiteGaussSmallBall n (exp (-L)) ≤
      exp (-(2 / (3 * π ^ 2)) * L ^ 3 + (4 + scale) * L ^ 2) := by
  have hL2 := (le_max_left ..).trans hL
  have hLpos : 0 < L := by linarith
  let m := count L
  have hmL : (m : ℝ) ≤ L ^ 2 := count_le hLpos.le
  let H := L + log (2 * L) / 2
  let t := fun j : ℕ => exp (gridLog H scale j)
  have htimes (i : Fin m) : 2 * L ≤ t i := by
    rw [← exp_log (mul_pos (by norm_num : (0 : ℝ) < 2) hLpos)]
    apply exp_le_exp.mpr
    have h := (gridLog_bounds hLpos.le H i).1
    dsimp only [H] at *
    linarith
  have hnpos : 0 < n := by exact_mod_cast (exp_pos _).trans_le hn'
  let e := 2 * exp (-(4 * L))
  have hmesh : m * e ≤ exp (-L) ^ 2 := by
    have hx : 2 * (m : ℝ) ≤ exp (2 * L) := by
      have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * L by positivity)
      nlinarith
    calc
      _ ≤ exp (2 * L) * exp (-(4 * L)) := by dsimp [e]; rw [← mul_assoc, mul_comm (m : ℝ)]; gcongr
      _ = _ := by rw [← exp_add, ← exp_nat_mul]; congr 1; push_cast; ring
  have hh := finiteGaussSmallBall_mul_pivots (n := n) (m := m) t (fun _ => exp_pos _)
    (exp_pos (-L)) (show 0 ≤ e by dsimp [e]; positivity) hmesh (by
      intro i j
      let z := t i + t j
      have hz : 4 * L ≤ z := by dsimp [z]; linarith [htimes i, htimes j]
      have hz1 : 1 ≤ z := by linarith
      apply (finiteGaussCov_error hnpos _ i j (by change 0 < z; linarith only [hz1])).trans
      have hl : 1 / (n : ℝ) ≤ exp (-(4 * L)) := by
        rw [one_div, exp_neg]
        exact inv_anti₀ (exp_pos _) hn'
      have hr : exp (-z) / z ≤ exp (-(4 * L)) :=
        (div_le_self (exp_pos _).le hz1).trans (exp_le_exp.mpr (by linarith))
      change 1 / (n : ℝ) + exp (-z) / z ≤ 2 * exp (-(4 * L))
      linarith)
  have hw := pivot_product hL H
  have hh' := (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ finiteGaussSmallBall n (exp (-L)) from ENNReal.toReal_nonneg)).trans hh
  apply (le_div_iff₀ (exp_pos _)).mpr hh' |>.trans
  rw [← exp_nat_mul, ← exp_add, ← exp_sub]
  apply exp_le_exp.mpr
  change (m : ℝ) / 2 + m * -L -
    (m * (-H + log (2 * L) / 2) + L ^ 3 / scale ^ 2 / 3 - (4 + scale) * L ^ 2 + m / 2) ≤ _
  dsimp only [H]
  rw [scale_sq]
  ring_nf
  rfl

/-- Finite Gaussian upper bound with quadratic remainder on the moving quantile grid. -/
theorem finiteGaussSmallBallThetaOne_upper :
    ∃ K L₀ C₀ : ℝ, 0 < K ∧ 2 ≤ L₀ ∧ 0 < C₀ ∧
      ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 6 * exp (4 * L) ≤ (n : ℝ) →
        finiteGaussSmallBall n (exp (-L)) ≤
          exp (-(2 / (3 * π ^ 2)) * L ^ 3 + K * L ^ 2) := by
  have ha := one_le_scale
  refine ⟨4 + scale, max 2 scale, 1, by linarith, le_max_left .., zero_lt_one, ?_⟩
  intro n L hL hn
  have hL2 := (le_max_left ..).trans hL
  apply finiteGaussSmallBall_quantile_upper hL
  simp only [one_mul] at hn
  exact le_trans (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (by linarith : 1 ≤ L))) hn

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/CubeVolume.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/CubeVolume.lean
-/

section

open _root_.MeasureTheory _root_.Set _root_.Real _root_.Finset
open scoped _root_.ENNReal _root_.Function

namespace Erdos.Problem524

/-- Volume estimate at the enlarged radius. On the ball the product Gaussian
kernel with variance nine is at least exp(-k/2). -/
theorem volume_quadratic_ball (k : ℕ) :
    volume {x : Fin k → ℝ | ∑ i, x i ^ 2 ≤ 9 * (k : ℝ)} ≤
      ENNReal.ofReal ((3 * sqrt (2 * π * exp 1)) ^ k) := by
  let f := fun x : ℝ => exp (-(1 / 18 : ℝ) * x ^ 2)
  let F := fun x : Fin k → ℝ => ∏ i, f (x i)
  have hI : Integrable F := Integrable.fintype_prod (μ := fun _ => volume)
    (fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 18))
  let a := exp (-(k : ℝ) / 2)
  have ha : 0 < a := exp_pos _
  let U := {x : Fin k → ℝ | a ≤ F x}
  have sub : {x : Fin k → ℝ | ∑ i, x i ^ 2 ≤ 9 * (k : ℝ)} ⊆ U := by
    intro x hx
    change exp _ ≤ ∏ i, exp _
    rw [← exp_sum, ← mul_sum]
    exact exp_le_exp.mpr (by dsimp at hx; linarith)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := volume) (f := F) (ae_of_all _ fun x => prod_nonneg fun i _ => (exp_pos _).le) hI a
  change a * volume.real U ≤ ∫ x : Fin k → ℝ, ∏ i : Fin k, f (x i) at hmark
  rw [integral_fintype_prod_volume_eq_pow, Fintype.card_fin,
    show (∫ x, f x) = _ from integral_gaussian (1 / 18)] at hmark
  have hs : sqrt (π / (1 / 18)) = 3 * sqrt (2 * π) := by
    rw [show π / (1 / 18) = 3 ^ 2 * (2 * π) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have he : exp ((k : ℝ) / 2) = (sqrt (exp 1)) ^ k := by
    rw [← Real.exp_half, ← exp_nat_mul]
    congr 1
    ring
  have bound : volume.real U ≤ (3 * sqrt (2 * π * exp 1)) ^ k := by
    rw [hs] at hmark
    rw [sqrt_mul (by positivity), ← mul_assoc, mul_pow, ← he]
    have ha' : exp ((k : ℝ) / 2) * a = 1 := by
      rw [show a = exp (-(k : ℝ) / 2) from rfl, ← exp_add]
      simp only [exp_eq_one_iff]; ring
    nlinarith only [mul_le_mul_of_nonneg_left hmark (exp_pos ((k : ℝ) / 2)).le,
      congrArg (fun t => t * volume.real U) ha']
  apply (measure_mono sub).trans
  have hfin : volume U ≠ ∞ := (hI.measure_ge_lt_top ha).ne
  simpa [Measure.real, ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal bound

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/CollisionEllipsoid.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/CollisionEllipsoid.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Matrix _root_.Set WithLp _root_.Real _root_.Finset
namespace Erdos.Problem524

variable {k : ℕ} {K : Matrix (Fin k) (Fin k) ℝ}

noncomputable def axis (h : K.PosSemidef) (i : Fin k) :=
  sqrt (1 + h.1.eigenvalues i)

private lemma one_le_axis (h : K.PosSemidef) (i : Fin k) : 1 ≤ axis h i := by
  apply (le_sqrt (by norm_num) (by linarith [h.eigenvalues_nonneg i])).mpr
  linarith [h.eigenvalues_nonneg i]

/-- Inverse semiaxis scaling after the orthogonal change of basis.
The identity shift makes this defined also on zero covariance modes. -/
noncomputable def ellipsoidCoords (h : K.PosSemidef) (x : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k) := toLp 2 fun i =>
  (axis h i)⁻¹ * (h.1.eigenvectorBasis.repr (toLp 2 x)) i

@[fun_prop] theorem continuous_ellipsoidCoords (h : K.PosSemidef) :
    Continuous (ellipsoidCoords h) := by unfold ellipsoidCoords; fun_prop

theorem ellipsoidCoords_sub (h : K.PosSemidef) (x y : Fin k → ℝ) :
    ellipsoidCoords h (x - y) = ellipsoidCoords h x - ellipsoidCoords h y := by
  ext i
  simp [ellipsoidCoords, mul_sub]

theorem norm_ellipsoidCoords_le (h : K.PosSemidef) (x : Fin k → ℝ) :
    ‖ellipsoidCoords h x‖ ≤ ‖toLp 2 x‖ := by
  rw [← h.1.eigenvectorBasis.repr.norm_map (toLp 2 x)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply sum_le_sum
  intro i _
  change ((axis h i)⁻¹ * _) ^ 2 ≤ _
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact pow_le_one₀ (by dsimp [axis]; positivity) (inv_le_one_of_one_le₀ (one_le_axis h i))

/-- Lebesgue volume of the enlarged ellipsoid in observation coordinates. -/
theorem volume_ellipsoidCoords (h : K.PosSemidef) :
    volume {x | ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k} ≤
      ENNReal.ofReal ((3 * sqrt (2 * π * exp 1)) ^ k * sqrt (1 + K).det) := by
  let R := fun x : Fin k → ℝ => ofLp (h.1.eigenvectorBasis.repr (toLp 2 x))
  have hR : MeasurePreserving R volume volume := (PiLp.volume_preserving_ofLp _).comp
    (h.1.eigenvectorBasis.measurePreserving_repr.comp (PiLp.volume_preserving_toLp _))
  let D := (diagonal fun i => (axis h i)⁻¹).toLin'
  have hD (x : Fin k → ℝ) (i : Fin k) : D x i = (axis h i)⁻¹ * x i := by
    simp [D, Matrix.toLin'_apply, mulVec, dotProduct, diagonal_apply, ite_mul]
  let S := {x : Fin k → ℝ | ∑ i, x i ^ 2 ≤ 9 * (k : ℝ)}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have he : {x | ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k} = R ⁻¹' (D ⁻¹' S) := by
    ext x
    change ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k ↔ ∑ i, (D (R x) i) ^ 2 ≤ _
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3 * sqrt k),
      EuclideanSpace.real_norm_sq_eq, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    simp only [hD]
    norm_num [ellipsoidCoords, R, S]
  have hdet : LinearMap.det D = (∏ i, axis h i)⁻¹ := by
    rw [LinearMap.det_toLin', det_diagonal, prod_inv_distrib]
  have hp : 0 < ∏ i, axis h i := prod_pos fun i _ => zero_lt_one.trans_le (one_le_axis h i)
  have hroot : sqrt (1 + K).det = ∏ i, axis h i := by
    rw [← one_smul ℝ (1 : Matrix (Fin k) (Fin k) ℝ), det_shift_eq_prod h.1, sqrt_prod]
    · rfl
    · intro i _
      linarith [h.eigenvalues_nonneg i]
  rw [he, hR.measure_preimage ((D.continuous_of_finiteDimensional.measurable hS).nullMeasurableSet),
    Measure.addHaar_preimage_linearMap volume (hdet ▸ inv_ne_zero hp.ne') S, hdet,
    inv_inv, abs_of_pos hp, hroot, mul_comm _ (∏ i, axis h i), ENNReal.ofReal_mul hp.le]
  exact mul_le_mul_right (volume_quadratic_ball k) _

private lemma gaussian_energy_quarter (k : ℕ) :
    3 / 4 ≤ (Measure.pi fun _ : Fin k => gaussianReal 0 1).real
      {x | ∑ i, x i ^ 2 ≤ 4 * (k : ℝ)} := by
  cases k with
  | zero => norm_num [Set.ofPred_true]
  | succ k =>
    let μ := Measure.pi fun _ : Fin (k + 1) => gaussianReal 0 1
    let Q := fun x : Fin (k + 1) → ℝ => ∑ i, x i ^ 2
    have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      IsGaussian.memLp_two_id.integrable_sq
    have hμ (i : Fin (k + 1)) : Integrable (fun x : Fin (k + 1) → ℝ => x i ^ 2) μ :=
      integrable_comp_eval (μ := fun _ => gaussianReal 0 1) (f := fun x : ℝ => x ^ 2) hsq
    have h1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using (variance_eq_integral (μ := gaussianReal 0 1) (X := id)
        measurable_id.aemeasurable).symm
    have hE : ∫ x, Q x ∂μ = k + 1 := by
      rw [show (∫ x, Q x ∂μ) = _ from integral_finsetSum _ fun i _ => hμ i]
      simp [μ, integral_comp_eval (μ := fun _ : Fin (k + 1) => gaussianReal 0 1)
        (f := fun x : ℝ => x ^ 2) hsq.1, h1]
    let b := 4 * ((k : ℝ) + 1)
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := Q)
      (ae_of_all _ fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (integrable_finsetSum _ fun i _ => hμ i) b
    rw [hE] at hm
    have ht : μ.real {x | b ≤ Q x} ≤ 1 / 4 := by
      apply le_of_mul_le_mul_left (a := b) _ (by dsimp [b]; positivity)
      exact hm.trans_eq (by dsimp [b]; ring)
    have hc := measureReal_mono (μ := μ) (show {x | b ≤ Q x}ᶜ ⊆ {x | Q x ≤ b} from
      fun x hx => (lt_of_not_ge (show ¬ b ≤ Q x from hx)).le)
    rw [measureReal_compl (measurableSet_le measurable_const (by dsimp [Q]; fun_prop)),
      probReal_univ] at hc
    push_cast
    change 3 / 4 ≤ μ.real {x | Q x ≤ b}
    linarith

/-- A linear image of standard Gaussian coefficients lands in the typical
ellipsoid with probability at least three quarters, including singular Grams. -/
theorem gaussian_ellipsoid_mass {n : ℕ} (Z : Matrix (Fin k) (Fin n) ℝ) :
    3 / 4 ≤ (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      {g | ‖ellipsoidCoords (posSemidef_self_mul_conjTranspose Z) (Z *ᵥ g)‖ ≤ 2 * sqrt k} := by
  let h := posSemidef_self_mul_conjTranspose Z
  let E := {x : EuclideanSpace ℝ (Fin k) | ‖ellipsoidCoords h (ofLp x)‖ ≤ 2 * sqrt k}
  have hm : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have he := (Problem1144.candidate_measurePreserving_pi_gaussian_linear Z).measure_preimage
    hm.nullMeasurableSet
  have hs := (spectralSample_preserving h).measure_preimage hm.nullMeasurableSet
  apply (gaussian_energy_quarter k).trans
  unfold Measure.real
  apply le_trans _ (congrArg ENNReal.toReal (hs.trans he.symm)).le
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  change ‖ellipsoidCoords h (ofLp (spectralSample h x))‖ ≤ 2 * sqrt k
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
  apply (sum_le_sum fun i _ => ?_).trans (show ∑ i, x i ^ 2 ≤ 2 ^ 2 * (k : ℝ) by
    norm_num; exact hx)
  simp only [ellipsoidCoords, spectralSample, toLp_ofLp, LinearIsometryEquiv.apply_symm_apply]
  change ((axis h i)⁻¹ * (sqrt (h.1.eigenvalues i) * x i)) ^ 2 ≤ x i ^ 2
  rw [← mul_assoc, ← div_eq_inv_mul, mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  apply pow_le_one₀ (by dsimp [axis]; positivity)
  apply (div_le_one (zero_lt_one.trans_le (one_le_axis h i))).mpr
  exact sqrt_le_sqrt (by linarith)

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/CubeCollision.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/CubeCollision.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Matrix _root_.Set WithLp _root_.Real

open scoped _root_.Function _root_.ENNReal

namespace Erdos.Problem524

/-- Standard Gaussian noise in the original coefficient coordinates. -/
noncomputable abbrev gaussianCoeffs (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- Rotation of two independent coefficient vectors, on the product space
where the two good events and the collision are tested. -/
theorem measurePreserving_gaussianDifference (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => (p.1 i - p.2 i) / sqrt 2)
      ((gaussianCoeffs n).prod (gaussianCoeffs n)) (gaussianCoeffs n) := by
  let A : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := fun i =>
    Sum.elim (fun j => if j = i then (sqrt 2)⁻¹ else 0)
      (fun j => if j = i then -(sqrt 2)⁻¹ else 0)
  have hg : A * Aᴴ = 1 := by
    ext i j
    simp only [mul_apply, conjTranspose_apply, star_trivial]
    by_cases h : i = j
    · subst j
      simp [A, Fintype.sum_sum_type, ite_mul]
      field_simp
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [A, Fintype.sum_sum_type, ite_mul, h, Ne.symm h]
  have hp := Problem1144.candidate_measurePreserving_pi_gaussian_linear A
  rw [hg, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian] at hp
  have hb : MeasurePreserving (ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ))
      ((gaussianCoeffs n).map (toLp 2)) (gaussianCoeffs n) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hi := MeasurePreserving.symm _
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => gaussianReal 0 1))
  convert (hb.comp hp).comp hi using 1
  funext p i
  change _ = ∑ j, A i j * Sum.elim p.1 p.2 j
  simp [A, Fintype.sum_sum_type, ite_mul]
  ring

/-- Rotate pairs in the same good cell. Only an inclusion is required for
the target event, so this works even when it is given as an existential image. -/
theorem gaussian_same_cell_lower {n : ℕ} {ι : Type*} [Fintype ι]
    (cell : ι → Set (Fin n → ℝ)) (hd : Pairwise (Disjoint on cell))
    (hm : ∀ i, MeasurableSet (cell i)) (T : Set (Fin n → ℝ))
    (hT : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, (fun j => (x j - y j) / sqrt 2) ∈ T) :
    ((gaussianCoeffs n).real (⋃ i, cell i)) ^ 2 ≤
      Fintype.card ι * (gaussianCoeffs n).real T := by
  let μ := gaussianCoeffs n
  let rot := fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i => (p.1 i - p.2 i) / sqrt 2
  have hp := measurePreserving_gaussianDifference n
  have hsub : (⋃ i, cell i ×ˢ cell i) ⊆ rot ⁻¹' T := by
    intro p h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hT i _ hi.1 _ hi.2
  apply (same_cell_product_lower μ cell hd hm).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  change (μ.prod μ) _ ≤ μ T
  exact ((measure_mono hsub).trans (Measure.le_map_apply hp.measurable.aemeasurable T)).trans_eq
    (congrArg (fun ν : Measure (Fin n → ℝ) => ν T) hp.map_eq)

private def unitCube {k : ℕ} (m : Fin k → ℤ) : Set (Fin k → ℝ) :=
  univ.pi fun i => Ico (m i : ℝ) (m i + 1)

private lemma mem_unitCube {k : ℕ} {m : Fin k → ℤ} {x : Fin k → ℝ} :
    x ∈ unitCube m ↔ ∀ i, ⌊x i⌋ = m i := by
  simp [unitCube, Int.floor_eq_iff, Set.mem_Ico]

private lemma measurableSet_unitCube {k : ℕ} (m : Fin k → ℤ) : MeasurableSet (unitCube m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma disjoint_unitCube {k : ℕ} : Pairwise (Disjoint on @unitCube k) := by
  intro m m' h
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h (funext fun i => ((mem_unitCube.mp hx) i).symm.trans (mem_unitCube.mp hy i))

private lemma volume_unitCube {k : ℕ} (m : Fin k → ℤ) : volume (unitCube m) = 1 := by
  simp [unitCube, volume_pi_pi, Real.volume_Ico]

private lemma norm_sub_in_cube {k : ℕ} {m : Fin k → ℤ} {x y : Fin k → ℝ}
    (hx : x ∈ unitCube m) (hy : y ∈ unitCube m) : ‖toLp 2 (x - y)‖ ≤ sqrt k := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      have hh := Int.abs_sub_lt_one_of_floor_eq_floor
        ((mem_unitCube.mp hx i).trans (mem_unitCube.mp hy i).symm)
      change (x i - y i) ^ 2 ≤ 1
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hh.le
    _ = _ := by simp

/-- Collision lower bound for arbitrary good input events and even singular
observation Grams. The conclusion retains both good witnesses. -/
theorem gaussian_cube_collision {n k : ℕ} (Z : Matrix (Fin k) (Fin n) ℝ)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) (hmass : 3 / 4 ≤ (gaussianCoeffs n).real B) :
    1 / (4 * ((3 * sqrt (2 * π * exp 1)) ^ k * sqrt (1 + Z * Zᴴ).det)) ≤
      (gaussianCoeffs n).real {g | ‖Z *ᵥ g‖ ≤ 1 / sqrt 2 ∧
        ∃ x ∈ B, ∃ y ∈ B, g = fun i => (x i - y i) / sqrt 2} := by
  classical
  let μ := gaussianCoeffs n
  let h := posSemidef_self_mul_conjTranspose Z
  let E := {x | ‖ellipsoidCoords h x‖ ≤ 2 * sqrt k}
  let U := {x | ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k}
  let idx := {m : Fin k → ℤ // (unitCube m ∩ E).Nonempty}
  let D := (3 * sqrt (2 * π * exp 1)) ^ k * sqrt (1 + Z * Zᴴ).det
  have hcover : (⋃ m : idx, unitCube m.val) ⊆ U := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, he⟩ := m.property
    have hn := (norm_ellipsoidCoords_le h (x - y)).trans (norm_sub_in_cube hm hy)
    rw [ellipsoidCoords_sub] at hn
    have hh := norm_add_le (ellipsoidCoords h x - ellipsoidCoords h y) (ellipsoidCoords h y)
    rw [sub_add_cancel] at hh
    change ‖ellipsoidCoords h y‖ ≤ 2 * sqrt k at he
    change ‖ellipsoidCoords h x‖ ≤ 3 * sqrt k
    linarith
  have hd : Pairwise (Disjoint on fun m : idx => unitCube m.val) :=
    fun i j hij => disjoint_unitCube (fun he => hij (Subtype.ext he))
  have hcount : (∑' _ : idx, (1 : ℝ≥0∞)) ≤ ENNReal.ofReal D := by
    have hv := (measure_mono hcover).trans (volume_ellipsoidCoords h)
    rwa [measure_iUnion hd (fun m => measurableSet_unitCube m.val),
      show (fun m : idx => volume (unitCube m.val)) = (fun _ => 1) from
        funext fun _ => volume_unitCube _] at hv
  have : Finite idx := Finite.of_not_infinite fun hi => by
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hcount
    exact ENNReal.ofReal_ne_top (top_unique hcount)
  let := Fintype.ofFinite idx
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcard : (Fintype.card idx : ℝ) ≤ D := by
    simpa [tsum_fintype, ENNReal.toReal_ofReal hD] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcount
  let z := fun g => Z *ᵥ g
  have hz : Measurable z := Z.toLin'.continuous_of_finiteDimensional.measurable
  let cell := fun m : idx => B ∩ z ⁻¹' unitCube m.val
  have hcell : Pairwise (Disjoint on cell) := fun i j hij =>
    ((hd hij).preimage z).mono inter_subset_right inter_subset_right
  have hhalf : 1 / 2 ≤ μ.real (⋃ m, cell m) := by
    have hsub : B ∩ z ⁻¹' E ⊆ ⋃ m, cell m := by
      intro x hx
      let m := fun i => ⌊z x i⌋
      have hc : z x ∈ unitCube m := mem_unitCube.mpr fun _ => rfl
      exact mem_iUnion.mpr ⟨⟨m, z x, hc, hx.2⟩, hx.1, hc⟩
    apply le_trans _ (measureReal_mono hsub)
    have he : 3 / 4 ≤ μ.real (z ⁻¹' E) := gaussian_ellipsoid_mass Z
    have hu := measureReal_union_add_inter' (μ := μ) (t := z ⁻¹' E) hB
    have hle : μ.real (B ∪ z ⁻¹' E) ≤ 1 := measureReal_le_one
    change 3 / 4 ≤ μ.real B at hmass
    linarith
  let T := {g | ‖Z *ᵥ g‖ ≤ 1 / sqrt 2 ∧ ∃ x ∈ B, ∃ y ∈ B, g = fun i => (x i - y i) / sqrt 2}
  have hit := gaussian_same_cell_lower cell hcell
    (fun m => hB.inter (hz (measurableSet_unitCube m.val))) T (by
      intro m x hx y hy
      refine ⟨?_, x, hx.1, y, hy.1, rfl⟩
      rw [show (fun i => (x i - y i) / sqrt 2) = (sqrt 2)⁻¹ • (x - y) by
        ext i; simp [div_eq_inv_mul], mulVec_smul, mulVec_sub]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      have hh := Int.abs_sub_lt_one_of_floor_eq_floor
        ((mem_unitCube.mp hx.2 i).trans (mem_unitCube.mp hy.2 i).symm)
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (sqrt 2)⁻¹), one_div]
      exact mul_le_of_le_one_right (by positivity) hh.le)
  have hprod : (1 / 2 : ℝ) ^ 2 ≤ D * μ.real T :=
    ((pow_le_pow_left₀ (by norm_num) hhalf 2).trans hit).trans
      (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)
  have hpos : 0 < D := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (measureReal_nonneg (μ := μ) (s := T))]
  apply (div_le_iff₀ (show 0 < 4 * D by positivity)).mpr
  change 1 ≤ μ.real T * (4 * D)
  linarith only [hprod]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/PrincipalMinorDet.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/PrincipalMinorDet.lean
-/

namespace Erdos.Problem524

open _root_.Matrix _root_.Finset _root_.Real

/-- Expanding the determinant in the rows of the identity counts each principal
minor once, including the determinant on the empty index set. -/
theorem det_one_add_eq_sum_principal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) :
    (1 + M).det = ∑ s : Finset ι, (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  classical
  rw [add_comm]
  refine (detRowAlternating.map_add_univ M (1 : Matrix ι ι R)).trans ?_
  apply sum_congr rfl
  intro s _
  let P : Matrix ι ι R := s.piecewise M (1 : Matrix ι ι R)
  change P.det = _
  rw [twoBlockTriangular_det P (· ∈ s)]
  · have hA : P.toSquareBlockProp (· ∈ s) = M.submatrix Subtype.val Subtype.val := by
      ext i j
      simp only [toSquareBlockProp, toBlock, submatrix_apply]
      simp [P, Finset.piecewise, i.property]
    have hD : P.toSquareBlockProp (· ∉ s) = 1 := by
      ext i j
      simp only [toSquareBlockProp, toBlock, submatrix_apply]
      simp [P, Finset.piecewise, i.property, Matrix.one_apply, Subtype.ext_iff]
    rw [hA, hD, det_one, mul_one]
    exact congrArg (fun F : Fintype s => @Matrix.det s _ F R _
      (M.submatrix Subtype.val Subtype.val)) (Subsingleton.elim _ _)
  · intro i hi j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [P, Finset.piecewise, hi, hij]

/-- Uniform determinant bound for the regularized covariance at arbitrary
nonnegative mesh nodes. Reindexing the minor allows direct use of the shared
contract even for repeated nodes. -/
theorem CauchyDetUpper.regularized (hDet : CauchyDetUpper) :
    ∃ C u₀ : ℝ, 0 < C ∧ 2 ≤ u₀ ∧ ∀ u ≥ u₀, ∀ (m : ℕ) (t : Fin m → ℝ),
      (∀ i, 0 ≤ t i) → (1 + exp u • cauchyMatrix t).det ≤
        2 ^ m * exp ((u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2) := by
  obtain ⟨C, u₀, hC, h₀, H⟩ := hDet
  refine ⟨C, u₀, hC, h₀, ?_⟩
  intro u hu m t ht
  rw [det_one_add_eq_sum_principal]
  classical
  calc
    _ ≤ ∑ _s : Finset (Fin m), exp ((u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2) := by
      apply sum_le_sum
      intro s _
      let e := (Fintype.equivFin s).symm
      rw [← det_submatrix_equiv_self e]
      exact H u hu _ (fun i => t (e i)) (fun i => ht (e i))
    _ = _ := by simp

end Erdos.Problem524

end

/-! ### Upstream module `Erdos/Problem524/FiniteMeshCovariance.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/FiniteMeshCovariance.lean
-/

section

open _root_.Matrix _root_.Real _root_.Finset
open scoped MatrixOrder

namespace Erdos.Problem524

theorem cauchyMatrix_psd {m : ℕ} (t : Fin m → ℝ) : (cauchyMatrix t).PosSemidef := by
  let a := fun j : ℕ => if h : j < m then exp (t ⟨j, h⟩) else 1
  have ha (j) : 0 < a j := by dsimp [a]; split <;> positivity
  have h := laplace_grid_gram a ha m
  let A : Matrix (Fin m) (Fin m) ℝ := fun i j => laplaceMode a j (a i)
  have hA : A * Aᴴ = cauchyMatrix t := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold cauchyMatrix
    simpa [A, a] using h
  rw [← hA]
  exact posSemidef_self_mul_conjTranspose _

/-- Monotonicity under a PSD perturbation of a positive definite matrix. -/
theorem det_le_of_posDef_of_sub_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hab : (B - A).PosSemidef) : A.det ≤ B.det := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
  have hg : Cᴴ * (Cᴴ)ᴴ = A := by simpa [star_eq_conjTranspose] using hC.symm
  have hn := ha.det_pos.ne'
  rw [← hg, det_mul] at hn
  simpa only [hg] using det_gram_le_of_psd_sub B Cᴴ
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)) (hg ▸ hab)

/-- Finite-degree regularized determinant comparison. The continuum tail is a
diagonal conjugate of the full Cauchy matrix. Only the quadrature error is
charged to the identity shift. -/
theorem finite_longMesh_det_le {n m : ℕ} (hn : 0 < n) (t : Fin m → ℝ)
    {L v : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (hsmall : (m : ℝ) * (v * L / n) ≤ 1 / 2) :
    (1 + (v * L) • finiteGaussCov n (fun i => L * exp (t i))).det ≤
      (3 / 2 : ℝ) ^ m * (1 + v • cauchyMatrix t).det := by
  let s := fun i => L * exp (t i)
  let F := (v * L) • finiteGaussCov n s
  let W := cauchyMatrix t
  let D := diagonal (fun i => exp (-s i))
  let tail := D * W * Dᴴ
  let C := v • (W - tail)
  have hW : W.PosSemidef := cauchyMatrix_psd t
  have htail : tail.PosSemidef := hW.mul_mul_conjTranspose_same _
  have hF : F.PosSemidef := (finiteGaussCov_psd n s).smul (mul_nonneg hv hL.le)
  have hC : C.IsHermitian := (hW.1.sub htail.1).smul (show IsSelfAdjoint v from rfl)
  have hδ : ∀ i j, |(F - C) i j| ≤ v * L / n := by
    intro i j
    have hz : 0 < s i + s j := by dsimp [s]; positivity
    have ht : tail i j = exp (-(s i + s j)) / (exp (t i) + exp (t j)) := by
      simp [tail, D, W, cauchyMatrix, mul_diagonal, diagonal_mul, exp_add, neg_add_rev]
      ring
    have hc : C i j = (v * L) * ((1 - exp (-(s i + s j))) / (s i + s j)) := by
      simp only [C, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ht]
      dsimp [W, cauchyMatrix, s]
      rw [← mul_add]
      field_simp
    rw [Matrix.sub_apply, hc]
    change |v * L * _ - v * L * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hv hL.le)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
      (finiteGaussCov_truncated_error hn s i j hz) (mul_nonneg hv hL.le)
  have hp := diagonal_shift_sub_psd (hF.1.sub hC) (by positivity) hδ
    (d := 1 / 2) (by simpa using hsmall)
  have hrem := (htail.smul hv).add ((hW.smul hv).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hdiff : ((3 / 2 : ℝ) • (1 + v • W) - (1 + F)).PosSemidef := by
    convert hp.add hrem using 1
    dsimp only [C]
    module
  have hd := det_le_of_posDef_of_sub_psd (PosDef.one.add_posSemidef hF) hdiff
  simpa only [det_smul, Fintype.card_fin] using hd

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/MixedGramDet.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/MixedGramDet.lean
-/

section

open _root_.Matrix _root_.Finset

namespace Erdos.Problem524

/-- Fischer's inequality on the two diagonal blocks of a positive definite
matrix. In the mixed observation Gram this keeps all long/short correlations. -/
theorem det_le_diagonal_blocks {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {M : Matrix (I ⊕ J) (I ⊕ J) ℝ} (h : M.PosDef) :
    M.det ≤ M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have ha : A.PosDef := h.submatrix Sum.inl_injective
  have hd : D.PosDef := h.submatrix Sum.inr_injective
  have hba : Bᴴ = M.toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun h.1 (Sum.inr i)) (Sum.inl j)
  have he : fromBlocks A B Bᴴ D = M := by rw [hba]; exact fromBlocks_toBlocks M
  let _ := ha.isUnit.invertible
  have hp := (PosDef.fromBlocks₁₁ B D ha).mp (he ▸ h.posSemidef)
  have hb := ha.posSemidef.inv.conjTranspose_mul_mul_same B
  rw [← he, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  change A.det * _ ≤ A.det * D.det
  apply mul_le_mul_of_nonneg_left _ ha.det_pos.le
  by_cases hz : (D - Bᴴ * A⁻¹ * B).det = 0
  · rw [hz]; exact hd.det_pos.le
  · have hpos := hp.isHermitian.posDef_iff_eigenvalues_pos.mpr (fun i => by
        apply lt_of_le_of_ne (hp.eigenvalues_nonneg i)
        intro heq
        apply hz
        rw [hp.1.det_eq_prod_eigenvalues]
        exact prod_eq_zero (mem_univ i) (by simpa using heq.symm))
    exact det_le_of_posDef_of_sub_psd hpos (by simpa using hb)

/-- Hadamard's diagonal product bound, obtained by splitting off the last
coordinate at each step. -/
theorem posDef_det_le_prod_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.PosDef) :
    M.det ≤ ∏ i, M i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let P := M.submatrix e e
    have hp : P.PosDef := h.submatrix e.injective
    have hh := det_le_diagonal_blocks hp
    have ht := ih P.toBlocks₁₁ (hp.submatrix Sum.inl_injective)
    rw [det_fin_one] at hh
    rw [← det_submatrix_equiv_self e M, Fin.prod_univ_castSucc]
    apply hh.trans
    exact mul_le_mul_of_nonneg_right ht (h.posSemidef.diag_nonneg (i := Fin.last n))

/-- The short block pays only for its diagonal variances, with no independence
assumption between the two lists. -/
theorem det_mixed_observations {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    {M : Matrix (I ⊕ Fin d) (I ⊕ Fin d) ℝ} (h : M.PosDef) {a : ℝ}
    (ha : ∀ j : Fin d, M (.inr j) (.inr j) ≤ a) :
    M.det ≤ M.toBlocks₁₁.det * a ^ d := by
  apply (det_le_diagonal_blocks h).trans
  apply mul_le_mul_of_nonneg_left _ (h.submatrix Sum.inl_injective).det_pos.le
  apply (posDef_det_le_prod_diag _ (h.submatrix Sum.inr_injective)).trans
  simpa using prod_le_prod₀ (s := univ) (fun i _ => h.posSemidef.diag_nonneg (i := .inr i))
    (fun i _ => ha i)

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/JointObservation.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/JointObservation.lean
-/

section

open _root_.MeasureTheory _root_.Real _root_.Matrix _root_.Finset

namespace Erdos.Problem524

/-- A single collision for two observation lists. The short rows enter the
determinant only through their individual squared lengths. -/
theorem joint_observation_cost {n m d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin d) (Fin n) ℝ)
    {D U : ℝ} (hD : (1 + A * Aᴴ).det ≤ D) (hU : ∀ j, 1 + ∑ i, S j i ^ 2 ≤ U)
    (B T : Set (Fin n → ℝ)) (hB : MeasurableSet B) (hp : 3 / 4 ≤ (gaussianCoeffs n).real B)
    (hT : ∀ x ∈ B, ∀ y ∈ B, let g := fun i => (x i - y i) / sqrt 2
      (∀ j, |(A *ᵥ g) j| ≤ 1 / sqrt 2) → (∀ j, |(S *ᵥ g) j| ≤ 1 / sqrt 2) → g ∈ T) :
    1 ≤ 4 * (3 * sqrt (2 * π * exp 1)) ^ (m + d) * sqrt (D * U ^ d) *
      (gaussianCoeffs n).real T := by
  let e : Fin m ⊕ Fin d ≃ Fin (m + d) := finSumFinEquiv
  let Z : Matrix (Fin (m + d)) (Fin n) ℝ :=
    fun i => Sum.elim (fun r => A r) (fun r => S r) (e.symm i)
  let P := 1 + Z * Zᴴ
  let Q := P.submatrix e e
  have hpd : P.PosDef := PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose Z)
  have hblock : Q.toBlocks₁₁ = 1 + A * Aᴴ := by
    ext i j
    simp only [Q, P, toBlocks₁₁, submatrix_apply, of_apply, Matrix.add_apply, Matrix.one_apply,
      mul_apply, conjTranspose_apply, star_trivial]
    simp [Z]
  have hdiag (j : Fin d) : Q (.inr j) (.inr j) = 1 + ∑ i, S j i ^ 2 := by
    simp only [Q, P, submatrix_apply, Matrix.add_apply, Matrix.one_apply_eq,
      mul_apply, conjTranspose_apply, star_trivial]
    simp [Z, sq]
  have hdet := det_mixed_observations (hpd.submatrix e.injective)
    (fun j => (hdiag j).trans_le (hU j))
  have hpow : 0 ≤ U ^ d := by
    cases d with
    | zero => simp
    | succ d => exact pow_nonneg ((by positivity : 0 ≤ 1+∑ i, S 0 i ^ 2).trans (hU 0)) _
  have hcost : P.det ≤ D * U ^ d := by
    rw [hblock] at hdet
    exact ((det_submatrix_equiv_self e P).ge.trans hdet).trans
      (mul_le_mul_of_nonneg_right hD hpow)
  let C := 3 * sqrt (2 * π * exp 1)
  have hh := gaussian_cube_collision Z B hB hp
  have hr : 0 < 4 * (C ^ (m + d) * sqrt P.det) := by
    have := hpd.det_pos
    dsimp [C]
    positivity
  have low := (div_le_iff₀ hr).mp hh
  have incl := measureReal_mono (μ := gaussianCoeffs n) (s₂ := T) (s₁ :=
      {g | ‖Z *ᵥ g‖ ≤ 1 / sqrt 2 ∧ ∃ x ∈ B, ∃ y ∈ B, g = fun i => (x i - y i) / sqrt 2}) (by
    rintro g ⟨hg, x, hx, y, hy, rfl⟩
    have obs := (pi_norm_le_iff_of_nonneg (by positivity)).mp hg
    apply hT x hx y hy
    · intro j
      simpa [Z, mulVec] using obs (e (.inl j))
    · intro j
      simpa [Z, mulVec] using obs (e (.inr j))) (measure_ne_top _ _)
  apply low.trans
  rw [mul_comm, ← mul_assoc]
  gcongr

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/GaussianRowBudget.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/GaussianRowBudget.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Matrix _root_.Real _root_.Set _root_.Finset
open scoped _root_.ENNReal

namespace Erdos.Problem524

/-- The expected absolute value of a Gaussian row is at most its Euclidean
length. No nondegeneracy is needed. -/
theorem gaussian_row_abs_integral {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun g => |a ⬝ᵥ g|) (gaussianCoeffs n) ∧
    ∫ g, |a ⬝ᵥ g| ∂gaussianCoeffs n ≤ sqrt (∑ i, a i ^ 2) := by
  let A : Matrix (Fin 1) (Fin n) ℝ := fun _ => a
  let v := ∑ i, a i ^ 2
  have hv : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have hp : MeasurePreserving (fun g => a ⬝ᵥ g) (gaussianCoeffs n)
      (gaussianReal 0 v.toNNReal) := by
    have h := (measurePreserving_eval_multivariateGaussian
      (i := (0 : Fin 1)) (posSemidef_self_mul_conjTranspose A)).comp
      (Problem1144.candidate_measurePreserving_pi_gaussian_linear A)
    simp only [mul_apply, conjTranspose_apply, star_trivial] at h
    simpa [A, sq, v, Function.comp_def, dotProduct] using h
  let ν := gaussianReal 0 v.toNNReal
  have hi : MemLp (fun x : ℝ => |x|) 2 ν := IsGaussian.memLp_two_id.norm
  refine ⟨hp.integrable_comp_of_integrable (hi.integrable (by norm_num)), ?_⟩
  change ∫ g, (abs ∘ fun g => a ⬝ᵥ g) g ∂_ ≤ _
  rw [hp.hasLaw.integral_comp (by fun_prop)]
  have hs : ∫ x, x ^ 2 ∂ν = v := by
    simpa [ν, Real.coe_toNNReal _ hv] using
      (variance_eq_integral (μ := ν) (X := id) measurable_id.aemeasurable).symm
  have h := variance_nonneg (fun x : ℝ => |x|) ν
  rw [variance_eq_sub hi] at h
  simp only [Pi.pow_apply, sq_abs, hs, sub_nonneg] at h
  exact le_sqrt_of_sq_le h

/-- Tonelli and the first absolute moment bound for a countable family of
Gaussian linear forms on the same coefficient vector. -/
theorem gaussian_row_series_mean {n : ℕ} {ι : Type*} [Countable ι]
    (a : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∫⁻ g, ∑' i, ENNReal.ofReal (w i * |a i ⬝ᵥ g|) ∂gaussianCoeffs n) ≤
      ∑' i, ENNReal.ofReal (w i * sqrt (∑ k, a i k ^ 2)) := by
  rw [lintegral_tsum (fun _ => by apply Measurable.aemeasurable; dsimp [dotProduct]; fun_prop)]
  apply ENNReal.tsum_le_tsum
  intro i
  have hi := gaussian_row_abs_integral (a i)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.const_mul _) (ae_of_all _ fun g =>
    mul_nonneg (hw i) (abs_nonneg _)), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi.2 (hw i))

/-- Markov on the complement of a measurable good event. The envelope can
be an uncountable supremum since only its lower integral is needed. -/
theorem good_mass_of_mean {n : ℕ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (F : (Fin n → ℝ) → ℝ≥0∞) {H E : ℝ} (hH : 0 < H) (hE : 0 ≤ E)
    (hbad : ∀ g ∉ A, ENNReal.ofReal H ≤ F g)
    (hm : ∫⁻ g, F g ∂gaussianCoeffs n ≤ ENNReal.ofReal E) :
    1 - E / H ≤ (gaussianCoeffs n).real A := by
  let μ := gaussianCoeffs n
  have h : ENNReal.ofReal H * μ Aᶜ ≤ ENNReal.ofReal E := by
    calc
      _ = ∫⁻ g, (Aᶜ.indicator fun _ => ENNReal.ofReal H) g ∂μ := by
        rw [lintegral_indicator hA.compl, setLIntegral_const]
      _ ≤ ∫⁻ g, F g ∂μ := lintegral_mono (fun g => by
        by_cases hg : g ∈ A
        · simp [hg]
        · simpa [hg] using hbad g hg)
      _ ≤ _ := hm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hH.le, ENNReal.toReal_ofReal hE] at hreal
  change H * μ.real Aᶜ ≤ E at hreal
  rw [measureReal_compl hA, probReal_univ, mul_comm, ← le_div_iff₀ hH] at hreal
  change _ ≤ μ.real A
  linarith

theorem series_remainder_enorm {a : ℕ → ℝ} {v : ℝ} (hs : HasSum a v) (d : ℕ) :
    ‖v - ∑ m ∈ range d, a m‖ₑ ≤ ∑' m, ‖a (m + d)‖ₑ := by
  rw [← ((hasSum_nat_add_iff' d).mpr hs).tsum_eq]
  exact enorm_tsum_le_tsum_enorm

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem1144/HarperCandidateGaussianMaxima.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem1144/HarperCandidateGaussianMaxima.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped BigOperators _root_.NNReal

namespace Erdos.Problem1144

/-!
# Gaussian maximum error bounds

The candidate's high-frequency and stationary-extension errors have Gaussian
coordinates conditional on the multiplicative signs. Independence between
coordinates is not needed: Gaussian tails and a union bound control the whole
maximum, and a common random variance bound is handled by Markov and Fubini.
-/

private lemma aemeasurable_of_map_gaussianReal_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ : ℝ≥0} (hX : P.map X = gaussianReal 0 σ) (hσ0 : σ ≠ 0) :
    AEMeasurable X P := by
  by_contra hnot
  have hmap := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)
  rw [hX] at hmap
  have h1 : gaussianReal 0 σ {Classical.ofNonempty} = 1 := by
    rw [hmap, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have : NullSingletonClass (gaussianReal 0 σ) := nullSingletonClass_gaussianReal hσ0
  have h0 : gaussianReal 0 σ {Classical.ofNonempty} = 0 := measure_singleton _
  exact one_ne_zero (h1.symm.trans h0)

/-- A centered Gaussian marginal is subgaussian with every larger variance
parameter. No joint independence is involved. -/
theorem candidate_hasSubgaussianMGF_of_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ v : ℝ≥0}
    (hX : P.map X = gaussianReal 0 σ) (hσ : σ ≤ v)
    (hXm : AEMeasurable X P ∨ σ ≠ 0 := by first | left; fun_prop | right; simp) :
    HasSubgaussianMGF X v P where
  integrable_exp_mul t := by
    have hm : AEMeasurable X P := hXm.elim id (aemeasurable_of_map_gaussianReal_ne_zero hX)
    rw [← mgf_pos_iff, mgf_gaussianReal ⟨hm, hX⟩ t]
    exact Real.exp_pos _
  mgf_le t := by
    have hm : AEMeasurable X P := hXm.elim id (aemeasurable_of_map_gaussianReal_ne_zero hX)
    rw [mgf_gaussianReal ⟨hm, hX⟩ t, zero_mul, zero_add]
    apply Real.exp_le_exp.mpr
    gcongr

/-- Absolute Gaussian tail with a common variance parameter. -/
theorem candidate_gaussian_absolute_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {σ v : ℝ≥0} {r : ℝ}
    (hX : P.map X = gaussianReal 0 σ) (hσ : σ ≤ v) (hr : 0 ≤ r)
    (hXm : AEMeasurable X P ∨ σ ≠ 0 := by first | left; fun_prop | right; simp) :
    P.real {ω | r ≤ |X ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * v)) := by
  have h := candidate_hasSubgaussianMGF_of_gaussianReal hX hσ hXm
  have heq : {ω | r ≤ |X ω|} = {ω | r ≤ X ω} ∪ {ω | r ≤ -X ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union]
    exact le_abs
  rw [heq]
  calc
    _ ≤ P.real {ω | r ≤ X ω} + P.real {ω | r ≤ -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-r ^ 2 / (2 * v)) + Real.exp (-r ^ 2 / (2 * v)) :=
      add_le_add (h.measure_ge_le hr) (h.neg.measure_ge_le hr)
    _ = 2 * Real.exp (-r ^ 2 / (2 * v)) := by ring

/-- A finite correlated Gaussian family has the same union-bound maximum
estimate as independent Gaussian coordinates. -/
theorem candidate_gaussian_maximum_tail_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {σ : ι → ℝ≥0} {v : ℝ≥0} {r : ℝ}
    (hX : ∀ i, P.map (X i) = gaussianReal 0 (σ i))
    (hσ : ∀ i, σ i ≤ v) (hr : 0 ≤ r)
    (hXm : ∀ i, AEMeasurable (X i) P ∨ σ i ≠ 0 :=
      by intro i; first | left; fun_prop | right; simp) :
    P.real {ω | ∃ i, r ≤ |X i ω|} ≤
      2 * Fintype.card ι * Real.exp (-r ^ 2 / (2 * v)) := by
  classical
  rw [show {ω | ∃ i, r ≤ |X i ω|} = ⋃ i, {ω | r ≤ |X i ω|} by ext; simp]
  calc
    _ ≤ ∑ i, P.real {ω | r ≤ |X i ω|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * Real.exp (-r ^ 2 / (2 * v)) :=
      Finset.sum_le_sum fun i _ ↦ candidate_gaussian_absolute_tail_le (hX i) (hσ i) hr (hXm i)
    _ = 2 * Fintype.card ι * Real.exp (-r ^ 2 / (2 * v)) := by simp; ring

end Erdos.Problem1144

end
end

/-! ### Upstream module `Erdos/Problem524/GaussianProfileTail.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/GaussianProfileTail.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set Erdos.Problem1144
namespace Erdos.Problem524

/-- Two-sided tail for weighted distinct coordinates under a product law. -/
theorem product_linear_abs_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : HasSubgaussianMGF id 1 ν) {m n : ℕ} (q : Fin m → Fin n) (hq : Function.Injective q)
    (a : Fin m → ℝ) {V u : ℝ} (hV : ∑ i, (a i) ^ 2 ≤ V) (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n => ν).real
      {g | u ≤ |∑ i, a i * g (q i)|} ≤ 2 * Real.exp (-u^2/(2*V)) := by
  let G := Measure.pi fun _ : Fin n => ν
  let X := fun i (g : Fin n → ℝ) => a i * g (q i)
  let v := fun i => NNReal.mk ((a i) ^ 2) (sq_nonneg _)
  have hind : iIndepFun (fun (i : Fin n) (g : Fin n → ℝ) => g i) G :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi : iIndepFun X G := (hind.precomp hq).comp (fun i x => a i*x)
    (fun i => measurable_const_mul _)
  have h (i : Fin m) : HasSubgaussianMGF (X i) (v i) G := by
    have hp := measurePreserving_eval (fun _ : Fin n => ν) (q i)
    have hcoord := (HasSubgaussianMGF.id_map_iff hp.measurable.aemeasurable).1
      (hp.map_eq.symm ▸ hν)
    convert hcoord.const_mul (a i) using 1
    exact (mul_one (v i)).symm
  let S := fun g => ∑ i, X i g
  have hsum : HasSubgaussianMGF S (∑ i, v i) G :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (fun i _ => h i)
  have hV' : 0 ≤ V := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hV
  have H : HasSubgaussianMGF S (NNReal.mk V hV') G := {
    integrable_exp_mul := hsum.integrable_exp_mul
    mgf_le := fun t => (hsum.mgf_le t).trans (by
      apply Real.exp_le_exp.2
      gcongr
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      simpa [v] using hV) }
  have hsub : {g | u ≤ |S g|} = {g | u ≤ S g} ∪ {g | u ≤ -S g} := by
    ext g
    simp only [mem_ofPred_eq, mem_union]
    exact le_abs
  change G.real {g | u ≤ |S g|} ≤ _
  rw [hsub]
  apply (measureReal_union_le ..).trans
  rw [two_mul]
  exact add_le_add (H.measure_ge_le hu) (H.neg.measure_ge_le hu)

/-- Half-line truncation under any product of standard sub-Gaussian inputs. -/
theorem product_profile_tail_truncation (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : HasSubgaussianMGF id 1 ν) (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {T u : ℝ} (hT : 0 < T) (hu : 0 < u) :
    (Measure.pi fun _ : Fin n => ν).real
      {g | ∃ t ≥ T, u < |finiteGaussPoly n (fun i => sign i.val * g i) t|} ≤
      (n+1 : ℕ) * (2 * Real.exp (-u^2*T)) := by
  let G := Measure.pi fun _ : Fin n => ν
  let c := fun (g : Fin n → ℝ) k => if hk : k < n then g ⟨k,hk⟩ else 0
  let E := fun m => {g | u ≤ |∑ k ∈ Finset.range m, profileWeight sign n T k * c g k|}
  have he (m : ℕ) (hm : m ≤ n) : G.real (E m) ≤ 2 * Real.exp (-u^2*T) := by
    let q := Fin.castLE hm
    have heq (g : Fin n → ℝ) : (∑ k ∈ Finset.range m, profileWeight sign n T k * c g k) =
        ∑ i : Fin m, profileWeight sign n T i.val * g (q i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show c g i.val = g (q i) by simp only [c, i.isLt.trans_le hm, ↓reduceDIte]; rfl]
    have h := product_linear_abs_tail ν hν q (Fin.castLE_injective hm)
      (fun i => profileWeight sign n T i.val) (V := 1/(2*T)) (by
        rw [le_div_iff₀ (by positivity)]
        simpa only [← Fin.sum_univ_eq_sum_range] using profile_energy sign hsg hn (T := T) m) hu.le
    dsimp [E]
    simp_rw [heq]
    convert h using 3
    field_simp
  have sub : {g | ∃ t ≥ T, u < |finiteGaussPoly n (fun i => sign i.val * g i) t|} ⊆
      ⋃ m ∈ Finset.range (n+1), E m := by
    rintro g ⟨t,ht,hl⟩
    by_contra! hb
    simp only [mem_iUnion, not_exists] at hb
    have bound := profile_le_of_prefix_bounds (c g) sign n ht (u := u)
      (fun m hm => (lt_of_not_ge (hb m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))).le)
    apply hl.not_ge
    convert bound using 2
    rw [finiteGaussPoly, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [profileWeight, c, i.isLt]
    ring_nf
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le ..).trans ?_)
  exact (Finset.sum_le_sum (fun m hm => he m (Nat.le_of_lt_succ (Finset.mem_range.1 hm)))).trans_eq
    (by simp)

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/FiniteAnalyticMesh.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/FiniteAnalyticMesh.lean
-/

section

open _root_.MeasureTheory _root_.Set _root_.Finset _root_.Real WithLp Metric _root_.Matrix

open scoped _root_.NNReal

namespace Erdos.Problem524

/-- Entire complex feature of the rescaled finite-degree profile. -/
noncomputable def longFeature (n : ℕ) (L : ℝ) (z : ℂ) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 fun k => ((sqrt L / sqrt n : ℝ) : ℂ) *
    Complex.exp (-((((k : ℝ) + 1) * L / n : ℝ) : ℂ) * Complex.exp z)

theorem longFeature_entire (n : ℕ) (L : ℝ) : Differentiable ℂ (longFeature n L) := by
  apply (differentiable_piLp _).mpr
  intro i
  dsimp [longFeature]
  fun_prop

private lemma cos_one_pos : 0 < cos 1 :=
  cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_gt_three])

/-- The uniform constant in the Cauchy coefficient bound. -/
noncomputable def longFeatureConstant := sqrt (exp 1 / (2 * cos 1))

theorem norm_longFeature_circle {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) (c : ℝ)
    {z : ℂ} (hz : z ∈ sphere (c : ℂ) 1) :
    ‖longFeature n L z‖ ≤ longFeatureConstant * exp (-c / 2) := by
  have hnorm := mem_sphere_iff_norm.mp hz
  have hre := Complex.abs_re_le_norm (z - (c : ℂ))
  have him := Complex.abs_im_le_norm (z - (c : ℂ))
  simp only [hnorm, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at hre him
  have hcos : cos 1 ≤ cos z.im := by
    rw [← cos_abs z.im]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_gt_three]) him
  let w := (Complex.exp z).re
  have hw : exp (c - 1) * cos 1 ≤ w := by
    rw [show w = _ from Complex.exp_re z]
    exact mul_le_mul (exp_le_exp.mpr (by linarith [(abs_le.mp hre).1]))
      hcos cos_one_pos.le (exp_pos _).le
  have hwpos : 0 < w := (mul_pos (exp_pos _) cos_one_pos).trans_le hw
  have hrow (k : Fin n) : ‖longFeature n L z k‖ =
      sqrt L * profileWeight (fun _ => 1) n (L * w) k := by
    simp only [longFeature, ofLp_toLp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ sqrt L / sqrt n), Complex.norm_exp, neg_mul,
      Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      profileWeight, one_mul]
    dsimp [w]
    ring_nf
  have hs := profile_energy (fun _ => 1) (fun _ => by norm_num) hn (T := L * w) n
  rw [← Fin.sum_univ_eq_sum_range] at hs
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [hrow, mul_pow, sq_sqrt hL.le]
  rw [← mul_sum, sq_sqrt (by positivity [cos_one_pos]),
    ← exp_nat_mul]
  push_cast
  have hb : L * (∑ i : Fin n, profileWeight (fun _ => 1) n (L * w) i ^ 2) ≤ 1 / (2 * w) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hs]
  apply hb.trans
  rw [show (2 : ℝ) * (-c / 2) = -c by ring, div_mul_eq_mul_div, ← exp_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity [cos_one_pos])).mpr
  have hg := mul_le_mul_of_nonneg_left hw (exp_pos (1 - c)).le
  rw [← mul_assoc, ← exp_add, show 1 - c + (c - 1) = 0 by ring, exp_zero, one_mul] at hg
  convert (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2)) using 1 <;>
    ring_nf

/-- Real Taylor coefficient rows. Taking real parts commutes with the finite
observation sum. -/
noncomputable def longTaylorRow (n : ℕ) (L c : ℝ) (m : ℕ) : Fin n → ℝ := fun k =>
  (((cauchyPowerSeries (longFeature n L) c 1).coeff m) k).re

theorem longTaylorRow_energy {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) (c : ℝ) (m : ℕ) :
    sqrt (∑ k, longTaylorRow n L c m k ^ 2) ≤ longFeatureConstant * exp (-c / 2) := by
  let F := longFeature n L
  let p := cauchyPowerSeries F c 1
  let C := longFeatureConstant * exp (-c / 2)
  have hnorm : sqrt (∑ k, longTaylorRow n L c m k ^ 2) ≤ ‖p.coeff m‖ := by
    apply sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    apply sum_le_sum
    intro k _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  apply hnorm.trans
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hh := norm_cauchyPowerSeries_le F c 1 m
  simp only [abs_one, inv_one, one_pow, mul_one] at hh
  apply hh.trans
  have hI := intervalIntegral.integral_mono_on (μ := volume) (by positivity : 0 ≤ 2 * π)
    (((longFeature_entire n L).continuous.comp (continuous_circleMap c 1)).norm.intervalIntegrable
      _ _)
    (g := fun _ => C) intervalIntegrable_const
    (fun x _ => norm_longFeature_circle hn hL c (circleMap_mem_sphere _ (by norm_num) x))
  rw [intervalIntegral.integral_const] at hI
  apply (mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ (2 * π)⁻¹)).trans_eq
  simp only [sub_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : 2 * π ≠ 0), one_mul]
  rfl

/-- The real row series synthesizes the original finite Gaussian profile
at every real displacement from the expansion centre. -/
theorem longTaylorRow_hasSum (n : ℕ) (L c u : ℝ) (g : Fin n → ℝ) :
    HasSum (fun m => u ^ m * (longTaylorRow n L c m ⬝ᵥ g))
      (sqrt L * finiteGaussPoly n g (L * exp (c + u))) := by
  let F := longFeature n L
  let p := cauchyPowerSeries F c 1
  have h := ((longFeature_entire n L).hasFPowerSeriesOnBall (c : ℂ)
    (by norm_num : (0 : ℝ≥0) < 1)).hasSum (y := (u : ℂ)) (by simp)
  have hk (k : Fin n) : HasSum (fun m => u ^ m * longTaylorRow n L c m k)
      ((F ((c : ℂ) + u) k).re) := by
    have he := Complex.hasSum_re (h.mapL (EuclideanSpace.proj k))
    simp only [NNReal.coe_one, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      prod_const, card_univ, Fintype.card_fin, ← Complex.ofReal_pow, Complex.coe_smul,
      PiLp.proj_apply, PiLp.smul_apply] at he
    convert he using 1
    funext m
    change _ = ((↑(u ^ m) : ℂ) * _).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  have H := hasSum_sum (s := univ) fun (k : Fin n) _ => (hk k).mul_right (g k)
  convert H using 1
  · funext m
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  · simp only [F, longFeature, ofLp_toLp, ← Complex.ofReal_add, ← Complex.ofReal_exp,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re, finiteGaussPoly, mul_sum]
    apply sum_congr rfl
    intro k _
    ring_nf

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ShortAnalyticChart.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ShortAnalyticChart.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Matrix _root_.Set _root_.Real _root_.Finset _root_.Filter
namespace Erdos.Problem524

noncomputable def shortRow {n : ℕ} (j : ℕ) (k : Fin n) : ℝ :=
  (sqrt n)⁻¹ * (((k : ℝ) + 1) / n) ^ j

/-- Each unscaled Taylor observable has variance at most one. -/
theorem shortRow_energy {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∑ k : Fin n, shortRow j k ^ 2 ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _k : Fin n, (sqrt n)⁻¹ ^ 2 := by
      apply sum_le_sum
      intro k _
      have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have ht := (div_le_one hn').mpr hk
      rw [shortRow, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity)
        (pow_le_one₀ (by positivity) ht))
    _ = 1 := by simp [inv_pow, sq_sqrt hn'.le, hn'.ne']

private theorem exp_hasSum (x : ℝ) : HasSum (fun i : ℕ => x ^ i / i.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem finiteGaussPoly_hasSum {n : ℕ} (g : Fin n → ℝ) (s : ℝ) :
    HasSum (fun j : ℕ => (-s) ^ j / j.factorial * (shortRow j ⬝ᵥ g)) (finiteGaussPoly n g s) := by
  let x := fun k : Fin n => ((k : ℝ) + 1) / n
  have h := (hasSum_sum (s := univ) fun (k : Fin n) _ =>
    (exp_hasSum (-s * x k)).mul_left (g k)).mul_left (sqrt n)⁻¹
  convert h using 1
  · funext j
    simp only [dotProduct, shortRow, mul_sum, mul_pow, x]
    apply sum_congr rfl
    intro k _
    ring
  · simp only [finiteGaussPoly, x]
    congr 1
    apply sum_congr rfl
    intro k _
    ring_nf

/-- Short polynomial using the actual finite-degree Gaussian linear forms.
The parameter d counts retained coefficients, including order zero. -/
noncomputable def shortPolynomial {n : ℕ} (d : ℕ) (g : Fin n → ℝ) (s : ℝ) :=
  ∑ j ∈ range d, (-s) ^ j / j.factorial * (shortRow j ⬝ᵥ g)

def shortChartGood {n : ℕ} (L : ℝ) (d : ℕ) (h : ℝ) : Set (Fin n → ℝ) :=
  {g | ∀ s ∈ Icc 0 L, |finiteGaussPoly n g s - shortPolynomial d g s| ≤ h}

theorem measurableSet_shortChartGood {n : ℕ} (L h : ℝ) (d : ℕ) :
    MeasurableSet (shortChartGood (n := n) L d h) := by
  apply IsClosed.measurableSet
  simp only [shortChartGood, setOf_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le (by unfold finiteGaussPoly shortPolynomial dotProduct; fun_prop)
    continuous_const

/-- The expected uniform short-chart residual is bounded by the actual tail of
the exponential series at L. -/
theorem short_remainder_mean {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) (d : ℕ) :
    (∫⁻ g, ⨆ s : Icc 0 L, ‖finiteGaussPoly n g s - shortPolynomial d g s‖ₑ ∂gaussianCoeffs n) ≤
      ∑' m : ℕ, ENNReal.ofReal (L ^ (m + d) / (m + d).factorial) := by
  let w := fun m : ℕ => L ^ (m + d) / (m + d).factorial
  have hw m : 0 ≤ w m := by dsimp [w]; positivity
  apply le_trans (b := ∫⁻ g, ∑' m : ℕ, ENNReal.ofReal
    (w m * |shortRow (m + d) ⬝ᵥ g|) ∂gaussianCoeffs n)
  · apply lintegral_mono
    intro g
    apply iSup_le
    intro s
    apply (series_remainder_enorm (finiteGaussPoly_hasSum g s) d).trans
    apply ENNReal.tsum_le_tsum
    intro m
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg s.property.1,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ s.property.1 s.property.2 _) (by positivity)) (abs_nonneg _))
  apply (gaussian_row_series_mean (fun m => shortRow (m + d)) w hw).trans
  apply ENNReal.tsum_le_tsum
  intro m
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hw _)
    ((sqrt_le_one).mpr (shortRow_energy hn _)))

theorem short_remainder_mass {n : ℕ} (hn : 0 < n) {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) (d : ℕ) :
    1 - exp (2 * L) / H ≤ (gaussianCoeffs n).real
      (shortChartGood L d ((1 / 2 : ℝ) ^ d * H)) := by
  let q := (1 / 2 : ℝ) ^ d
  have hq : 0 < q := by dsimp [q]; positivity
  have he := exp_hasSum (2 * L)
  let t := fun m : ℕ => (2 * L) ^ (m + d) / (m + d).factorial
  have hs := (hasSum_nat_add_iff' d).mpr he
  have hv : (∑' m : ℕ, ENNReal.ofReal (L ^ (m + d) / (m + d).factorial)) ≤
      ENNReal.ofReal (q * exp (2 * L)) := by
    calc
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (q * t m) := by
        apply ENNReal.tsum_le_tsum
        intro m
        apply ENNReal.ofReal_le_ofReal
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left d m)
        have hc : 1 ≤ (1 / (2 : ℝ) ^ d) * 2 ^ (m + d) := by
          rwa [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        convert mul_le_mul_of_nonneg_right hc
          (by positivity : 0 ≤ L ^ (m + d) / (m + d).factorial) using 1
        · rw [one_mul]
        · dsimp [q, t]; rw [mul_pow, _root_.one_div_pow]; ring
      _ = ENNReal.ofReal (q * (exp (2 * L) - ∑ i ∈ range d, (2 * L) ^ i / i.factorial)) := by
        have ht : HasSum t _ := hs
        rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun m => q * t m)
          (fun m => by dsimp [t]; positivity) (ht.summable.mul_left q), tsum_mul_left, ht.tsum_eq]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_self _
        (sum_nonneg fun i _ => by positivity)) hq.le)
  have hm := good_mass_of_mean (measurableSet_shortChartGood (n := n) L (q * H) d)
    (fun g => ⨆ s : Icc 0 L, ‖finiteGaussPoly n g s - shortPolynomial d g s‖ₑ)
    (mul_pos hq hH) (mul_nonneg hq.le (exp_pos _).le) (by
      intro g hg
      obtain ⟨s, hs', hh⟩ : ∃ s ∈ Icc 0 L,
          q * H < |finiteGaussPoly n g s - shortPolynomial d g s| := by
        simpa [shortChartGood, and_assoc] using hg
      apply le_trans _ (le_iSup _ (⟨s, hs'⟩ : Icc 0 L))
      exact (Real.enorm_eq_ofReal_abs _).symm ▸ ENNReal.ofReal_le_ofReal hh.le)
    ((short_remainder_mean hn hL.le d).trans hv)
  rwa [mul_div_mul_left _ _ hq.ne'] at hm

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/CosineMesh.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/CosineMesh.lean
-/

section

open _root_.Complex _root_.Finset _root_.Set Metric
namespace Erdos.Problem524

private noncomputable def polySum (d : ℕ) (a : ℕ → ℝ) (x : ℂ) : ℂ :=
  ∑ j ∈ range d, (a j : ℂ) * x ^ j

private theorem cosine_growth (d : ℕ) (a : ℕ → ℝ) {M : ℝ}
    (hM : ∀ x : ℝ, |x| ≤ 1 → ‖polySum d a x‖ ≤ M) (z : ℂ) :
    ‖polySum d a (Complex.cos z)‖ ≤ Real.exp (d * |z.im|) * M := by
  let Q := fun w : ℂ => ∑ j ∈ range d, (a j : ℂ) * w ^ (d - j) * ((w ^ 2 + 1) / 2) ^ j
  have hQ {w : ℂ} (hw : w ≠ 0) :
      Q w = w ^ d * polySum d a ((w + w⁻¹) / 2) := by
    simp only [Q, polySum, mul_sum]
    apply sum_congr rfl
    intro j hj
    have he : (w ^ 2 + 1) / 2 = w * ((w + w⁻¹) / 2) := by field_simp
    rw [he, mul_pow]
    have hpow : w ^ (d - j) * w ^ j = w ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hj).le]
    linear_combination (a j : ℂ) * ((w + w⁻¹) / 2) ^ j * hpow
  have hbound {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Q w‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1)
      (isBounded_ball) ((show Differentiable ℂ Q by dsimp [Q]; fun_prop).diffContOnCl)
    · intro y hy
      have hyn : ‖y‖ = 1 := by simpa [frontier_ball (0 : ℂ) one_ne_zero] using hy
      have hy0 : y ≠ 0 := by intro h; simp [h] at hyn
      rw [hQ hy0, norm_mul, norm_pow, hyn, one_pow, one_mul, Complex.inv_eq_conj hyn,
        Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
      exact hM y.re ((Complex.abs_re_le_norm y).trans hyn.le)
    · simpa [closure_ball (0 : ℂ) one_ne_zero] using hw
  have half (v : ℂ) (hv : 0 ≤ v.im) :
      ‖polySum d a (Complex.cos v)‖ ≤ Real.exp (d * v.im) * M := by
    let w := Complex.exp (v * I)
    have hn : ‖w‖ = Real.exp (-v.im) := by simp [w, Complex.norm_exp]
    have h := hbound (w := w) (hn.trans_le (Real.exp_le_one_iff.mpr (by linarith)))
    have he : (w + w⁻¹) / 2 = Complex.cos v := by simp [w, Complex.cos, neg_mul, Complex.exp_neg]
    rw [hQ (Complex.exp_ne_zero _), he, norm_mul, norm_pow, hn, ← Real.exp_nat_mul] at h
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (d * v.im)).le
    rwa [← mul_assoc, ← Real.exp_add, show d * v.im + d * (-v.im) = 0 by ring, Real.exp_zero,
      one_mul] at hh
  by_cases hz : 0 ≤ z.im
  · simpa [abs_of_nonneg hz] using half z hz
  · simpa [abs_of_neg (lt_of_not_ge hz)] using half (-z) (by simpa using (le_of_not_ge hz))

/-- Cosine sampling of a polynomial with d coefficients. M intervals suffice
when the mesh spacing times the Bernstein derivative bound is at most 1/2. -/
theorem cosine_mesh_norming {d M : ℕ} (hd : 0 < d) (hM : 2 * Real.pi * Real.exp 1 * d ≤ M)
    (a : ℕ → ℝ) {b : ℝ}
    (hs : ∀ i : Fin (M + 1), |∑ j ∈ range d, a j * (Real.cos (Real.pi * i / M)) ^ j| ≤ b)
    (x : ℝ) (hx : |x| ≤ 1) : |∑ j ∈ range d, a j * x ^ j| ≤ 2 * b := by
  let f := fun z : ℂ => polySum d a (Complex.cos z)
  let p := fun x : ℝ => ∑ j ∈ range d, a j * x ^ j
  have hp (y : ℝ) : polySum d a y = (p y : ℂ) := by simp [polySum, p]
  have hf (θ : ℝ) : f θ = (p (Real.cos θ) : ℂ) := by rw [← hp, Complex.ofReal_cos]
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    (f := fun x => |p x|) (by dsimp [p]; fun_prop)
  have hymax (z : ℝ) (hz : |z| ≤ 1) : ‖polySum d a z‖ ≤ |p y| := by
    rw [hp, Complex.norm_real, Real.norm_eq_abs]
    exact hmax (abs_le.mp hz)
  have hfd : Differentiable ℂ f := by dsimp [f, polySum]; fun_prop
  have hD (θ : ℝ) : ‖deriv f (θ : ℂ)‖ ≤ Real.exp 1 * d * |p y| := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := (d : ℝ)⁻¹)
      (inv_pos.mpr hd') hfd.diffContOnCl (C := Real.exp 1 * |p y|) ?_).trans_eq (by
        rw [div_inv_eq_mul]; ring)
    intro z hz
    apply (cosine_growth d a hymax z).trans
    gcongr
    have hi := Complex.abs_im_le_norm (z - (θ : ℂ))
    rw [mem_sphere_iff_norm.mp hz] at hi
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
    simpa [hd'.ne'] using mul_le_mul_of_nonneg_left hi hd'.le
  let θ := Real.arccos y
  have ht : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hm : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  let i := ⌊θ * M / Real.pi⌋₊
  have hi := Nat.floor_le (show 0 ≤ θ * M / Real.pi by positivity [ht.1])
  have hnext := Nat.lt_floor_add_one (θ * M / Real.pi)
  have hiM : i ≤ M := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply hi.trans
    rw [div_le_iff₀ Real.pi_pos, mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_right ht.2 hm.le
  let t := Real.pi * i / M
  have hδ : ‖θ - t‖ ≤ Real.pi / M := by
    dsimp [t]
    change (i : ℝ) ≤ θ * M / Real.pi at hi
    change θ * M / Real.pi < i + 1 at hnext
    rw [le_div_iff₀ Real.pi_pos] at hi
    rw [div_lt_iff₀ Real.pi_pos] at hnext
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm).mpr (by linarith))),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hm]
    linarith
  have hder (x : ℝ) := (hfd x).hasDerivAt.comp_ofReal
  have hdiff := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (fun x _ => (hder x).differentiableAt)
    (fun x _ => (hder x).deriv ▸ hD x) (Set.mem_univ t) (Set.mem_univ θ)
  have hs' : ‖f t‖ ≤ b := by
    rw [hf, Complex.norm_real, Real.norm_eq_abs]
    exact hs ⟨i, by omega⟩
  have hstep : Real.exp 1 * d * (Real.pi / M) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hm]
    linarith only [hM]
  have hn := (norm_sub_norm_le (f θ) (f t)).trans (hdiff.trans
    (mul_le_mul_of_nonneg_left hδ (by positivity)))
  rw [hf θ, Complex.norm_real, Real.norm_eq_abs, show Real.cos θ = y from
    Real.cos_arccos hy.1 hy.2] at hn
  exact (hmax (abs_le.mp hx)).trans (by
    nlinarith [mul_le_mul_of_nonneg_right hstep (abs_nonneg (p y))])

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/LongAnalyticChart.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/LongAnalyticChart.lean
-/

section

open _root_.MeasureTheory _root_.Matrix _root_.Finset _root_.Real _root_.Set
namespace Erdos.Problem524

noncomputable def longProfile {n : ℕ} (L : ℝ) (g : Fin n → ℝ) (t : ℝ) :=
  sqrt L * finiteGaussPoly n g (L * exp t)

noncomputable def longPolynomial {n : ℕ} (L c : ℝ) (d : ℕ) (g : Fin n → ℝ) (u : ℝ) :=
  ∑ m ∈ range d, u ^ m * (longTaylorRow n L c m ⬝ᵥ g)

/-- Joint cost of the coefficient series over all intervals starting at b.
The geometric sums in time and Taylor order converge separately. -/
noncomputable def longSeriesConstant :=
  longFeatureConstant * ((1 - exp (-1 / 2))⁻¹ * (1 - (1 / 2 : ℝ))⁻¹)

theorem longSeriesConstant_pos : 0 < longSeriesConstant := by
  have hc : 0 < cos 1 := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_gt_three])
  have ht : 0 < 1 - exp (-1 / 2) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  dsimp [longSeriesConstant, longFeatureConstant]
  positivity

/-- Uniform truncated-chart residual. Taking d = 0 gives the entire infinite
tail starting at b. -/
def longChartGood {n : ℕ} (L b : ℝ) (d : ℕ) (h : ℝ) : Set (Fin n → ℝ) :=
  {g | ∀ j : ℕ, ∀ u : ℝ, |u| ≤ 1 / 2 →
    let c := b + j + 1 / 2
    |longProfile L g (c + u) - longPolynomial L c d g u| ≤ h}

theorem measurableSet_longChartGood {n : ℕ} (L b h : ℝ) (d : ℕ) :
    MeasurableSet (longChartGood (n := n) L b d h) := by
  apply IsClosed.measurableSet
  simp only [longChartGood, setOf_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le (by unfold longProfile longPolynomial finiteGaussPoly dotProduct; fun_prop)
    continuous_const

/-- The expected supremum of the remainder over every slab starting at b.
At order zero this bounds the expected supremum over the entire long tail. -/
theorem long_remainder_mean {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) (b : ℝ) (d : ℕ) :
    (∫⁻ g, ⨆ j : ℕ, ⨆ u : {u : ℝ // |u| ≤ 1 / 2},
      ‖longProfile L g (b + j + 1 / 2 + u) -
        longPolynomial L (b + j + 1 / 2) d g u‖ₑ ∂gaussianCoeffs n) ≤
      ENNReal.ofReal (longSeriesConstant * exp (-b / 2) * (1 / 2 : ℝ) ^ d) := by
  let c := fun j : ℕ => b + j + 1 / 2
  let a := fun p : ℕ × ℕ => longTaylorRow n L (c p.1) (p.2 + d)
  let w := fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.2 + d)
  let q := exp (-1 / 2)
  let C := longFeatureConstant * exp (-b / 2) * (1 / 2 : ℝ) ^ d
  let v := fun p : ℕ × ℕ => C * (q ^ p.1 * (1 / 2 : ℝ) ^ p.2)
  have hw p : 0 ≤ w p := by dsimp [w]; positivity
  have hq := hasSum_geometric_of_lt_one (exp_pos (-1 / 2)).le (exp_lt_one_iff.mpr (by norm_num))
  have hr := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsum : HasSum v (longSeriesConstant * exp (-b / 2) * (1 / 2 : ℝ) ^ d) := by
    convert (hq.mul hr (hq.summable.mul_of_nonneg hr.summable
      (fun j => by positivity) (fun m => by positivity))).mul_left C using 1
    dsimp [longSeriesConstant, C]
    ring
  have hbound (p) : w p * sqrt (∑ k, a p k ^ 2) ≤ v p := by
    apply (mul_le_mul_of_nonneg_left (longTaylorRow_energy hn hL (c p.1) (p.2 + d)) (hw p)).trans
    have hh : exp (-(c p.1) / 2) ≤ exp (-b / 2) * q ^ p.1 := by
      rw [show q ^ p.1 = exp (p.1 * (-1 / 2 : ℝ)) by rw [exp_nat_mul], ← exp_add]
      apply exp_le_exp.mpr
      dsimp [c]
      linarith
    calc
      _ ≤ w p * (longFeatureConstant * (exp (-b / 2) * q ^ p.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)) (hw _)
      _ = _ := by dsimp [w, C, v]; rw [pow_add]; ring
  apply le_trans (b := ∫⁻ g, ∑' p : ℕ × ℕ, ENNReal.ofReal (w p * |a p ⬝ᵥ g|)
    ∂gaussianCoeffs n)
  · apply lintegral_mono
    intro g
    apply iSup_le
    intro j
    apply iSup_le
    intro u
    apply (series_remainder_enorm (longTaylorRow_hasSum n L (c j) u g) d).trans
    change _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (w p * |a p ⬝ᵥ g|)
    rw [ENNReal.tsum_prod']
    apply le_trans _ (ENNReal.le_tsum j)
    apply ENNReal.tsum_le_tsum
    intro m
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) u.property _) (abs_nonneg _))
  apply (gaussian_row_series_mean a w hw).trans
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun p => (mul_nonneg (hw _) (sqrt_nonneg _)).trans (hbound p)) hsum.summable]
  exact ENNReal.tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal (hbound p)

theorem longChartGood_mass {n : ℕ} (hn : 0 < n) {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (b : ℝ) (d : ℕ) :
    1 - longSeriesConstant * exp (-b / 2) / H ≤ (gaussianCoeffs n).real
      (longChartGood L b d ((1 / 2 : ℝ) ^ d * H)) := by
  let q := (1 / 2 : ℝ) ^ d
  have hq : 0 < q := by dsimp [q]; positivity
  have hm := good_mass_of_mean (measurableSet_longChartGood (n := n) L b (q * H) d)
    (fun g => ⨆ j : ℕ, ⨆ u : {u : ℝ // |u| ≤ 1 / 2},
      ‖longProfile L g (b + j + 1 / 2 + u) - longPolynomial L (b + j + 1 / 2) d g u‖ₑ)
    (mul_pos hq hH) (by positivity [longSeriesConstant_pos]) (by
      intro g hg
      obtain ⟨j, u, hu, hh⟩ : ∃ (j : ℕ) (u : ℝ), |u| ≤ 1 / 2 ∧ q * H <
          |longProfile L g (b + j + 1 / 2 + u) - longPolynomial L (b + j + 1 / 2) d g u| := by
        simpa [longChartGood] using hg
      apply le_trans _ (le_iSup _ j)
      apply le_trans _ (le_iSup _ (⟨u, hu⟩ : {u : ℝ // |u| ≤ 1 / 2}))
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hh.le) (long_remainder_mean hn hL b d)
  change 1 - longSeriesConstant * exp (-b / 2) * q / (q * H) ≤ _ at hm
  rwa [mul_comm _ q, mul_div_mul_left _ _ hq.ne'] at hm

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ChartCollision.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ChartCollision.lean
-/

section

open _root_.Real _root_.Matrix _root_.Finset _root_.Set _root_.MeasureTheory

namespace Erdos.Problem524

noncomputable def meshTime {b M : ℕ} (i : Fin (b * (M + 1))) : ℝ :=
  let p := (@finProdFinEquiv b (M + 1)).symm i
  (p.1 : ℝ) + 1 / 2 + cos (π * (p.2 : ℝ) / M) / 2

lemma meshTime_nonneg {b M : ℕ} (i : Fin (b * (M + 1))) : 0 ≤ meshTime i := by
  unfold meshTime
  dsimp only
  linarith [neg_one_le_cos (π * (((@finProdFinEquiv b (M + 1)).symm i).2 : ℝ) / M),
    Nat.cast_nonneg (α := ℝ) (((@finProdFinEquiv b (M + 1)).symm i).1 : ℕ)]

private noncomputable def diff {n : ℕ} (x y : Fin n → ℝ) := fun i => (x i - y i) / sqrt 2

private lemma abs_diff_le {a b H : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) :
    |(a - b) / sqrt 2| ≤ 2 * H := by
  rw [abs_div, abs_of_pos (by positivity : 0 < sqrt 2)]
  apply (div_le_self (abs_nonneg _) (one_le_sqrt.mpr (by norm_num))).trans
  linarith [abs_sub a b]

private lemma finiteGaussPoly_diff {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) :
    finiteGaussPoly n (diff x y) s = (finiteGaussPoly n x s - finiteGaussPoly n y s) / sqrt 2 := by
  simp only [finiteGaussPoly, diff, div_mul_eq_mul_div, sub_mul, ← sum_div,
    sum_sub_distrib, ← mul_div_assoc, mul_sub]

private lemma dot_diff {n : ℕ} (a x y : Fin n → ℝ) :
    a ⬝ᵥ diff x y = (a ⬝ᵥ x - a ⬝ᵥ y) / sqrt 2 := by
  simp only [dotProduct, diff, ← mul_div_assoc, mul_sub, sum_sub_distrib, ← sum_div]

private lemma longGood_diff {n d : ℕ} {L b H : ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ longChartGood L b d H) (hy : y ∈ longChartGood L b d H) :
    diff x y ∈ longChartGood L b d (2 * H) := by
  intro j u hu
  have hh := abs_diff_le (hx j u hu) (hy j u hu)
  simp only [longProfile, longPolynomial, finiteGaussPoly_diff, dot_diff, ← mul_div_assoc,
    mul_sub, ← sum_div, sum_sub_distrib]
  convert hh using 2
  dsimp [longProfile, longPolynomial]
  ring

private lemma shortGood_diff {n d : ℕ} {L H : ℝ} {x y : Fin n → ℝ}
    (hx : x ∈ shortChartGood L d H) (hy : y ∈ shortChartGood L d H) :
    diff x y ∈ shortChartGood L d (2 * H) := by
  intro s hs
  have hh := abs_diff_le (hx s hs) (hy s hs)
  simp only [shortPolynomial, finiteGaussPoly_diff, dot_diff, ← mul_div_assoc, mul_sub,
    ← sum_div, sum_sub_distrib]
  convert hh using 2
  dsimp [shortPolynomial]
  ring

private lemma shortPolynomial_le {n d : ℕ} {L a s : ℝ} {g : Fin n → ℝ} (hs : s ∈ Icc 0 L)
    (ha : 0 ≤ a) (hg : ∀ j < d, |shortRow j ⬝ᵥ g| ≤ a) :
    |shortPolynomial d g s| ≤ exp L * a := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ range d, L ^ j / (j.factorial : ℝ) * a := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hs.1, abs_of_nonneg (by positivity)]
      have hL := hs.1.trans hs.2
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 j) (by positivity))
        (hg j (mem_range.mp hj)) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ ha
      rw [Real.exp_eq_exp_ℝ]
      have h := NormedSpace.expSeries_div_hasSum_exp L
      exact (h.summable.sum_le_tsum _ fun _ _ => by positivity [hs.1.trans hs.2]).trans_eq h.tsum_eq

private lemma long_slab_bound {n b M d : ℕ} (hd : 0 < d) (hM : 2 * π * exp 1 * d ≤ M)
    {L r H : ℝ} (g : Fin n → ℝ) (hg : g ∈ longChartGood L 0 d H)
    (hmesh : ∀ i : Fin (b * (M + 1)), |longProfile L g (meshTime i)| ≤ r / 4)
    {t : ℝ} (ht : 0 ≤ t) (htb : t < b) : |longProfile L g t| ≤ 2 * (r / 4 + H) + H := by
  let j := ⌊t⌋₊
  have hj : j < b := (Nat.floor_lt ht).mpr htb
  let c := (j : ℝ) + 1 / 2
  let u := t - c
  have hu : |u| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp [u, c, j]
    constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]
  have rem (v : ℝ) (hv : |v| ≤ 1 / 2) :
      |longProfile L g (c + v) - longPolynomial L c d g v| ≤ H := by simpa [c] using hg j v hv
  let a := fun m => (1 / 2 : ℝ) ^ m * (longTaylorRow n L c m ⬝ᵥ g)
  have he (v : ℝ) : ∑ m ∈ range d, a m * v ^ m = longPolynomial L c d g (v / 2) := by
    apply sum_congr rfl
    intro m _
    dsimp [a]
    simp only [div_pow, one_pow]
    ring
  have hm (i : Fin (M + 1)) : |∑ m ∈ range d, a m * (cos (π * i / M)) ^ m| ≤ r / 4 + H := by
    let v := cos (π * i / M) / 2
    have hv : |v| ≤ 1 / 2 := by
      dsimp [v]
      rw [abs_div]
      norm_num
      linarith [abs_cos_le_one (π * i / M)]
    have hi := hmesh (finProdFinEquiv (⟨j, hj⟩, i))
    simp only [meshTime, Equiv.symm_apply_apply] at hi
    change |longProfile L g (c + v)| ≤ r / 4 at hi
    rw [he]
    linarith [abs_sub_abs_le_abs_sub (longPolynomial L c d g v) (longProfile L g (c + v)),
      (abs_sub_comm (longProfile L g (c + v)) _ ▸ rem v hv)]
  have hnorm := cosine_mesh_norming hd hM a hm (2 * u) (by rw [abs_mul]; norm_num; linarith)
  rw [he, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hnorm
  have hr := rem u hu
  rw [show c + u = t by dsimp [u]; ring] at hr
  linarith [abs_sub_abs_le_abs_sub (longProfile L g t) (longPolynomial L c d g u)]

private lemma long_tail_bound {n : ℕ} {L b H t : ℝ} (g : Fin n → ℝ)
    (hg : g ∈ longChartGood L b 0 H) (ht : b ≤ t) : |longProfile L g t| ≤ H := by
  let j := ⌊t - b⌋₊
  let u := t - (b + j + 1 / 2)
  have hu : |u| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp [u, j]
    constructor <;> linarith [Nat.floor_le (sub_nonneg.mpr ht), Nat.lt_floor_add_one (t - b)]
  simpa [u, longPolynomial] using hg j u hu

private lemma mass_inter {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (gaussianCoeffs n).real A + (gaussianCoeffs n).real B - 1 ≤
      (gaussianCoeffs n).real (A ∩ B) := by
  have h := measureReal_union_add_inter' (μ := gaussianCoeffs n) (t := B) hA
  linarith [measureReal_le_one (μ := gaussianCoeffs n) (s := A ∪ B)]

/-- Joint finite-chart small-ball estimate, with the numerical choices of mesh
and budgets left explicit. Here d and d₀ are the numbers of retained terms. -/
theorem finite_chart_collision_cost {n b M d d₀ : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hM : 2 * π * exp 1 * d ≤ M) {L δ a D : ℝ} (hL : 0 < L) (hδ : 0 < δ) (ha : 0 < a)
    (hcoeff : exp L * a ≤ δ / 2)
    (hshort : (1 / 2 : ℝ) ^ d₀ * (16 * exp (2 * L)) ≤ δ / 4)
    (hlong : (1 / 2 : ℝ) ^ d * (16 * longSeriesConstant) ≤ sqrt L * δ / 16)
    (htail : 16 * (longSeriesConstant * exp (-(b : ℝ) / 2)) ≤ sqrt L * δ / 4)
    (hdet : (1 + (16 / (sqrt L * δ) ^ 2 * L) • finiteGaussCov n
      (fun i : Fin (b * (M + 1)) => L * exp (meshTime i))).det ≤ D) :
    1 ≤ 4 * (3 * sqrt (2 * π * exp 1)) ^ (b * (M + 1) + d₀) * sqrt (D * (1 + a⁻¹ ^ 2) ^ d₀) *
      finiteGaussSmallBall n δ := by
  let r := sqrt L * δ
  have hr : 0 < r := mul_pos (sqrt_pos.mpr hL) hδ
  let ts := fun i : Fin (b * (M + 1)) => L * exp (meshTime i)
  let A := (4 / r * sqrt L) • finiteGaussGrid n ts
  let S : Matrix (Fin d₀) (Fin n) ℝ := fun j => a⁻¹ • shortRow j
  have hA : (1 + A * Aᴴ).det ≤ D := by
    simpa only [A, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, show 4 / r * sqrt L * (4 / r * sqrt L) = 16 / r ^ 2 * L by
        rw [← sq, mul_pow, sq_sqrt hL.le, div_pow]; norm_num, finiteGaussCov] using hdet
  have hS (j : Fin d₀) : 1 + ∑ i, S j i ^ 2 ≤ 1 + a⁻¹ ^ 2 := by
    dsimp only [S, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_pow, ← mul_sum]
    exact add_le_add_right (mul_le_of_le_one_right (sq_nonneg _) (shortRow_energy hn j)) _
  let Hs := (1 / 2 : ℝ) ^ d₀ * (16 * exp (2 * L))
  let Hl := (1 / 2 : ℝ) ^ d * (16 * longSeriesConstant)
  let Ht := 16 * (longSeriesConstant * exp (-(b : ℝ) / 2))
  let Bs := shortChartGood (n := n) L d₀ Hs
  let Bl := longChartGood (n := n) L 0 d Hl
  let Bt := longChartGood (n := n) L b 0 Ht
  have hms : MeasurableSet Bs := measurableSet_shortChartGood ..
  have hml : MeasurableSet Bl := measurableSet_longChartGood ..
  have hmt : MeasurableSet Bt := measurableSet_longChartGood ..
  have hs : 15 / 16 ≤ (gaussianCoeffs n).real Bs := by
    apply le_trans _ (short_remainder_mass hn hL (H := 16 * exp (2 * L)) (by positivity) d₀)
    field_simp; norm_num
  have hl : 15 / 16 ≤ (gaussianCoeffs n).real Bl := by
    have h := longChartGood_mass hn hL (H := 16 * longSeriesConstant)
      (by positivity [longSeriesConstant_pos]) 0 d
    apply le_trans _ h
    simp
    field_simp [longSeriesConstant_pos.ne']
    norm_num
  have ht : 15 / 16 ≤ (gaussianCoeffs n).real Bt := by
    have h := longChartGood_mass hn hL (H := Ht)
      (by dsimp [Ht]; positivity [longSeriesConstant_pos]) (b : ℝ) 0
    simp only [pow_zero, one_mul] at h
    apply le_trans _ h
    dsimp [Ht]
    field_simp [longSeriesConstant_pos.ne']
    norm_num
  apply joint_observation_cost A S hA hS (Bs ∩ Bl ∩ Bt) _ ((hms.inter hml).inter hmt)
  · linarith [mass_inter (B := Bl) hms, mass_inter (B := Bt) (hms.inter hml)]
  intro x hx y hy
  let g := diff x y
  intro _ hAm hSm s hs₀
  change |finiteGaussPoly n g s| ≤ δ
  have h1 : 1 / sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_sqrt.mpr (by norm_num))
  by_cases hsl : s ≤ L
  · have hsg := shortGood_diff hx.1.1 hy.1.1 s ⟨hs₀, hsl⟩
    have hsg' : ∀ j < d₀, |shortRow j ⬝ᵥ g| ≤ a := by
      intro j hj
      have h := (hSm ⟨j, hj⟩).trans h1
      change |(a⁻¹ • shortRow j) ⬝ᵥ g| ≤ 1 at h
      simpa [smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos ha, inv_mul_eq_div, abs_div,
        div_le_iff₀ ha] using h
    have hh := shortPolynomial_le (g := g) ⟨hs₀, hsl⟩ ha.le hsg'
    change |finiteGaussPoly n g s - shortPolynomial d₀ g s| ≤ 2 * Hs at hsg
    linarith [abs_sub_abs_le_abs_sub (finiteGaussPoly n g s) (shortPolynomial d₀ g s)]
  · let t := log (s / L)
    have hpos : 0 < s / L := div_pos (hL.trans (lt_of_not_ge hsl)) hL
    have ht₀ : 0 ≤ t := log_nonneg ((one_le_div hL).mpr (lt_of_not_ge hsl).le)
    have hprof : |longProfile L g t| ≤ r := by
      by_cases hb : t < b
      · have hmesh (i : Fin (b * (M + 1))) : |longProfile L g (meshTime i)| ≤ r / 4 := by
          have h := (hAm i).trans h1
          have he : (A *ᵥ g) i = 4 / r * longProfile L g (meshTime i) := by
            simp only [A, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
              longProfile, finiteGaussPoly, finiteGaussGrid, mul_sum, ts]
            apply sum_congr rfl
            intro k _
            ring
          change |(A *ᵥ g) i| ≤ 1 at h
          rw [he, abs_mul, abs_of_pos (by positivity : 0 < 4 / r), div_mul_eq_mul_div,
            div_le_iff₀ hr] at h
          linarith
        have hh := long_slab_bound hd hM g (longGood_diff hx.1.2 hy.1.2) hmesh ht₀ hb
        change _ ≤ 2 * (r / 4 + 2 * Hl) + 2 * Hl at hh
        change Hl ≤ r / 16 at hlong
        linarith
      · have hh := long_tail_bound g (longGood_diff hx.2 hy.2) (le_of_not_gt hb)
        change _ ≤ 2 * Ht at hh
        change Ht ≤ r / 4 at htail
        linarith
    have he : L * exp t = s := by rw [exp_log hpos]; field_simp
    rw [longProfile, he, abs_mul, abs_of_nonneg (sqrt_nonneg _)] at hprof
    exact le_of_mul_le_mul_left hprof (sqrt_pos.mpr hL)

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ThetaOneParameters.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneParameters.lean
-/

section

open _root_.Real _root_.Filter
namespace Erdos.Problem524

private lemma eventually_const_le_mul (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, a ≤ c * L := by
  filter_upwards [eventually_ge_atTop (a / c)] with L h
  rwa [mul_comm, ← div_le_iff₀ hc]

/-- The two chart truncations, the regularized Cauchy scale, and the mesh
cardinalities at the moving cutoff. -/
theorem thetaOne_chart_parameters (u₀ : ℝ) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ L : ℝ in atTop,
      ∃ b M d d₀ : ℕ, ∃ u : ℝ,
        0 < d ∧ 2 * π * exp 1 * d ≤ M ∧
        ((b * (M + 1) : ℕ) : ℝ) ≤ U * L ^ 2 ∧ (d₀ : ℝ) ≤ V * L ∧
        (1 / 2 : ℝ) ^ d₀ * (16 * exp (2 * L)) ≤ exp (-L) / 4 ∧
        (1 / 2 : ℝ) ^ d * (16 * longSeriesConstant) ≤ sqrt L * exp (-L) / 16 ∧
        16 * (longSeriesConstant * exp (-(b : ℝ) / 2)) ≤ sqrt L * exp (-L) / 4 ∧
        exp u = 16 / (sqrt L * exp (-L)) ^ 2 ∧ u₀ ≤ u ∧ 0 ≤ u ∧ u ≤ 3 * L ∧
        u + log u ≤ 2 * L + log 48 := by
  let C := longSeriesConstant
  have hC : 0 < C := longSeriesConstant_pos
  let h := max 0 (2 * log (64 * C))
  have hh : 0 ≤ h := le_max_left ..
  let A := 2 / log 2 + 2
  let P := 2 * π * exp 1
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hβ : 0 < exp 2 * log 2 - 3 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 5 / 2)
        (by linarith [exp_one_gt_d9] : 5 / 2 ≤ exp 1)) hlog.le, log_two_gt_d9]
  refine ⟨(3 + h) * (P * A + 2), exp 2 + 2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop u₀, eventually_ge_atTop (log 16),
    eventually_ge_atTop (2 * log 16),
    eventually_const_le_mul (log (256 * C)) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_const_le_mul (log 64) hβ] with L hL h₀ h16 hpad hmargin hshort
  have hLp : 0 < L := by linarith
  let l := L - log L / 2
  have hlo : L / 2 ≤ l := by dsimp [l]; linarith [log_le_self hLp.le]
  have hhi : l ≤ L := by dsimp [l]; linarith [log_nonneg hL]
  have hl : 0 < l := (half_pos hLp).trans_le hlo
  have hr : sqrt L * exp (-L) = exp (-l) := by
    rw [show sqrt L = exp (log L / 2) by rw [exp_half, exp_log hLp], ← exp_add]
    congr 1
    dsimp [l]
    ring
  let b := ⌈2 * l + h⌉₊
  let d := ⌈2 * l / log 2⌉₊ + 1
  let M := ⌈P * d⌉₊
  let d₀ := ⌈exp 2 * L⌉₊ + 1
  let u := 2 * l + log 16
  have hd : 2 * l / log 2 ≤ (d : ℝ) := by
    dsimp [d]; push_cast; linarith [Nat.le_ceil (2 * l / log 2)]
  have hd' : (d : ℝ) ≤ A * L := by
    dsimp [d, A]; push_cast
    have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * l / log 2)
    have hx := div_le_div_of_nonneg_right (show 2 * l ≤ 2 * L by linarith) hlog.le
    simp only [div_eq_mul_inv] at he hx ⊢
    linarith only [he, hx, hL]
  have hb := Nat.le_ceil (2 * l + h)
  have hb' : (b : ℝ) ≤ (3 + h) * L := by
    have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * l + h)
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_left hL hh]
  have hm' : (M : ℝ) + 1 ≤ (P * A + 2) * L := by
    dsimp [M]
    have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ P * d)
    linarith only [he, mul_le_mul_of_nonneg_left hd' hP.le, hL]
  have hd₀ : exp 2 * L ≤ (d₀ : ℝ) := by
    dsimp [d₀]; push_cast; linarith [Nat.le_ceil (exp 2 * L)]
  have hu : u ≤ 3 * L := by dsimp [u]; linarith
  have hup : 0 < u := by dsimp [u]; positivity [log_pos (by norm_num : (1 : ℝ)<16)]
  refine ⟨b, M, d, d₀, u, Nat.succ_pos _, Nat.le_ceil _,?_,?_,?_,?_,?_,?_,?_, hup.le, hu,?_⟩
  · push_cast
    calc
      _ ≤ ((3 + h) * L) * ((P * A + 2) * L) := by gcongr
      _ = _ := by ring
  · dsimp [d₀]; push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ exp 2 * L)]
  · have he : (1 / 2 : ℝ) ^ d₀ = exp (-(d₀ : ℝ) * log 2) := by
      rw [neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num)]
      simp
    rw [he, le_div_iff₀ (by norm_num)]
    have hh' := mul_le_mul_of_nonneg_right hd₀ hlog.le
    have h := exp_le_exp.mpr (show log 64 + (-(d₀ : ℝ) * log 2) + 2 * L ≤ -L by
      linarith only [hh',hshort])
    rw [exp_add, exp_add, exp_log (by norm_num)] at h
    linarith only [h]
  · rw [hr, le_div_iff₀ (by norm_num)]
    have he : (1 / 2 : ℝ) ^ d = exp (-(d : ℝ) * log 2) := by
      rw [neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num), ← inv_pow]; norm_num
    rw [he]
    have hx := (div_le_iff₀ hlog).mp hd
    have h := exp_le_exp.mpr (show log (256 * C) - (d : ℝ) * log 2 ≤ -l by
      linarith only [hmargin, hx, hlo])
    rw [sub_eq_add_neg, exp_add, exp_log (by positivity)] at h
    dsimp only [C] at h
    rw [neg_mul]
    linarith only [h]
  · rw [hr, le_div_iff₀ (by norm_num)]
    have hh' := le_max_right 0 (2 * log (64 * C))
    have he := exp_le_exp.mpr (show log (64 * C) + (-(b : ℝ) / 2) ≤ -l by
      change 2 * l + h ≤ (b : ℝ) at hb
      change 2 * log (64 * C) ≤ h at hh'
      linarith)
    rw [exp_add, exp_log (by positivity)] at he
    dsimp only [C] at he
    linarith only [he]
  · rw [hr, show exp u = exp (2 * l) * 16 by rw [exp_add, exp_log (by norm_num)]]
    rw [← exp_nat_mul, div_eq_mul_inv, ← exp_neg]
    push_cast
    ring_nf
  · dsimp [u]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
  · have hcut := (moving_cutoff_log_bounds hL).2
    rw [show 2 * L - log L = 2 * l by dsimp [l]; ring] at hcut
    have hx := log_le_log hup (show u ≤ (3 / 2) * (2 * l) by dsimp [u]; linarith)
    rw [log_mul (by norm_num) (by positivity)] at hx
    rw [show (48 : ℝ) = 16 * ((3 / 2) * 2) by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
    dsimp only [u]
    linarith only [hx, hcut]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ThetaOneLower.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneLower.lean
-/

section

open _root_.Matrix _root_.Real _root_.Filter

namespace Erdos.Problem524

private noncomputable def cubeFactor := 3 * sqrt (2 * π * exp 1)

private noncomputable def quadraticCost (C U V : ℝ) :=
  let h := log 48
  4 + (U + V) * cubeFactor + (3 * U + 9 * C + 9 * V) / 2 +
    (12 * h + 6 * h ^ 2 + h ^ 3) / (12 * π ^ 2)

private lemma cost_bound {L u C U V : ℝ} {m d : ℕ} (hL : 1 ≤ L) (hC : 0 < C)
    (hV : 0 < V) (hm : (m : ℝ) ≤ U * L ^ 2) (hd : (d : ℝ) ≤ V * L)
    (hu₀ : 2 ≤ u) (hu : u ≤ 3 * L) (hlog : u + log u ≤ 2 * L + log 48) :
    4 * cubeFactor ^ (m + d) *
      sqrt (exp (3 * m + ((u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2)) *
        (1 + (exp (-2 * L) / 2)⁻¹ ^ 2) ^ d) ≤
      exp ((2 / (3 * π ^ 2)) * L ^ 3 + quadraticCost C U V * L ^ 2) := by
  let h := log 48
  have hh : 0 ≤ h := log_nonneg (by norm_num)
  have hL' : 0 ≤ L := by linarith
  have hL₂ : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL' (sub_nonneg.mpr hL)]
  have hF : 0 ≤ cubeFactor := by unfold cubeFactor; positivity
  have hpc : cubeFactor ^ (m + d) ≤ exp (((m : ℝ) + d) * cubeFactor) := by
    rw [← Nat.cast_add, exp_nat_mul]
    exact pow_le_pow_left₀ hF (by linarith [add_one_le_exp cubeFactor]) _
  have hshort : 1 + (exp (-2 * L) / 2)⁻¹ ^ 2 ≤ exp (5 + 4 * L) := by
    rw [inv_div, div_pow, ← exp_nat_mul, div_eq_mul_inv, ← exp_neg]
    push_cast
    ring_nf
    rw [exp_add]
    nlinarith [one_le_exp (show 0 ≤ L * 4 by positivity), add_one_le_exp 5,
      mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ exp 5 by linarith [add_one_le_exp 5])
        (exp_pos (L * 4)).le]
  have hs : (1 + (exp (-2 * L) / 2)⁻¹ ^ 2) ^ d ≤ exp (d * (5 + 4 * L)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hshort _
  let E := 3 * m + ((u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2)
  have hr : sqrt (exp E * (1 + (exp (-2 * L) / 2)⁻¹ ^ 2) ^ d) ≤
      exp ((E + d * (5 + 4 * L)) / 2) := by
    rw [exp_half, exp_add E _]
    gcongr
  have hcost : 4 * cubeFactor ^ (m + d) * sqrt (exp E * (1 + (exp (-2 * L) / 2)⁻¹ ^ 2) ^ d) ≤
      exp (4 + ((m : ℝ) + d) * cubeFactor + (E + d * (5 + 4 * L)) / 2) := by
    rw [exp_add (4 + _) _, exp_add 4 _]
    gcongr
    linarith [add_one_le_exp 4]
  apply hcost.trans (exp_le_exp.mpr ?_)
  have hcubic : (u + log u) ^ 3 ≤ 8 * L ^ 3 + (12 * h + 6 * h ^ 2 + h ^ 3) * L ^ 2 := by
    apply (pow_le_pow_left₀ (add_nonneg (by linarith) (log_nonneg (by linarith))) hlog 3).trans
    change (2 * L + h) ^ 3 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hL₂ (by positivity : 0 ≤ 6 * h ^ 2),
      mul_le_mul_of_nonneg_left (hL.trans hL₂) (by positivity : 0 ≤ h ^ 3)]
  have hc := div_le_div_of_nonneg_right hcubic (by positivity : 0 ≤ 6 * π ^ 2)
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ u) hu 2) hC.le
  have hd' := mul_le_mul_of_nonneg_left hL₂ hV.le
  have hdim := mul_le_mul_of_nonneg_right (add_le_add hm (hd.trans hd')) hF
  have hsd := mul_le_mul hd (show 5 + 4 * L ≤ 9 * L by linarith) (by positivity) (by positivity)
  dsimp only [E, quadraticCost]
  change _ ≤ _ + (4 + (U + V) * cubeFactor + (3 * U + 9 * C + 9 * V) / 2 +
    (12 * h + 6 * h ^ 2 + h ^ 3) / (12 * π ^ 2)) * L ^ 2
  simp only [div_eq_mul_inv, _root_.mul_inv_rev] at hc ⊢
  norm_num at hc ⊢
  linarith only [hc, hsq, hdim, hsd, hm, hL.trans hL₂]

/-- Finite-degree lower bound at quadratic precision from the uniform Cauchy
minor estimate. Both charts are tested on the same rotated coefficient vector. -/
theorem finiteGaussSmallBallThetaOne_lower_of_cauchyUpper (hDet : CauchyDetUpper) :
    ∃ K L₀ C₀ : ℝ, 0 < K ∧ 2 ≤ L₀ ∧ 0 < C₀ ∧
      ∀ n : ℕ, ∀ L : ℝ, L₀ ≤ L → C₀ * L ^ 6 * exp (4 * L) ≤ (n : ℝ) →
        exp (-(2 / (3 * π ^ 2)) * L ^ 3 - K * L ^ 2) ≤ finiteGaussSmallBall n (exp (-L)) := by
  obtain ⟨C, u₀, hC, hu₀, H⟩ := hDet.regularized
  obtain ⟨U, V, hU, hV, hp⟩ := thetaOne_chart_parameters u₀
  obtain ⟨Lmin, hp⟩ := eventually_atTop.mp hp
  let K := quadraticCost C U V
  have hK : 0 < K := by
    dsimp [K, quadraticCost, cubeFactor]
    positivity [log_pos (by norm_num : (1 : ℝ) < 48)]
  refine ⟨K, max 2 Lmin, 32 * U, hK, le_max_left .., by positivity, ?_⟩
  intro n L hL hn
  have hL₁ : 1 ≤ L := by linarith [(le_max_left 2 Lmin).trans hL]
  have hLp : 0 < L := by linarith
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  obtain ⟨b, M, d, d₀, u, hd, hM, hm, h₀, hs, hl, ht, hue, hu, hup, hu₃, hlog⟩ :=
    hp L ((le_max_right ..).trans hL)
  let m := b * (M + 1)
  let t : Fin m → ℝ := meshTime
  let δ := exp (-L)
  let r := sqrt L * δ
  let a := exp (-2 * L) / 2
  let E := (u + log u) ^ 3 / (6 * π ^ 2) + C * u ^ 2
  have hr : 0 < r := by dsimp [r, δ]; positivity
  have hscale : 16 / r ^ 2 * L = 16 * exp (2 * L) := by
    dsimp [r, δ]
    rw [mul_pow, sq_sqrt hLp.le, ← exp_nat_mul]
    push_cast
    rw [show 2 * (-L) = -(2 * L) by ring, exp_neg]
    field_simp
  have hsmall : (m : ℝ) * ((16 / r ^ 2) * L / n) ≤ 1 / 2 := by
    rw [hscale, ← mul_div_assoc, div_le_iff₀ hn']
    have hL₆ : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL₁ (by norm_num)
    have he := exp_le_exp.mpr (show 2 * L ≤ 4 * L by linarith)
    have h' := mul_le_mul (hm.trans (mul_le_mul_of_nonneg_left hL₆ hU.le)) he
      (exp_pos _).le (by positivity)
    change _ ≤ (n : ℝ) at hn
    change (m : ℝ) * (16 * exp (2 * L)) ≤ _
    change (m : ℝ) * exp (2 * L) ≤ _ at h'
    linarith only [hn, h']
  have hdet : (1 + (16 / r ^ 2 * L) • finiteGaussCov n (fun i => L * exp (t i))).det ≤
      exp (3 * m + E) := by
    apply (finite_longMesh_det_le (by exact_mod_cast hn') t hLp (by positivity) hsmall).trans
    have hc := H u hu m t (fun i => meshTime_nonneg i)
    change exp u = 16 / r ^ 2 at hue
    rw [← hue]
    calc
      _ ≤ (3 / 2 : ℝ) ^ m * (2 ^ m * exp E) := by gcongr
      _ = (3 : ℝ) ^ m * exp E := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ exp (3 * m + E) := by
        rw [exp_add (3 * m) E, mul_comm (3 : ℝ), exp_nat_mul]
        gcongr
        linarith [add_one_le_exp 3]
  have ha : exp L * a ≤ δ / 2 := by
    dsimp [a, δ]
    rw [← mul_div_assoc, ← exp_add, show L + -2 * L = -L by ring]
  have hit := finite_chart_collision_cost (by exact_mod_cast hn') hd hM hLp (exp_pos (-L))
    (a := a) (by dsimp [a]; positivity) ha hs hl ht hdet
  have hc := cost_bound hL₁ hC hV hm h₀ (hu₀.trans hu) hu₃ hlog
  have hprob : 0 ≤ finiteGaussSmallBall n δ := ENNReal.toReal_nonneg
  have hh := hit.trans (mul_le_mul_of_nonneg_right hc hprob)
  rw [show -(2 / (3 * π ^ 2)) * L ^ 3 - K * L ^ 2 =
    -((2 / (3 * π ^ 2)) * L ^ 3 + K * L ^ 2) by ring, exp_neg]
  exact (inv_le_iff_one_le_mul₀' (exp_pos _)).mpr hh

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/TwoEndpointTransfer.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/TwoEndpointTransfer.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set Erdos.Problem1144

namespace Erdos.Problem524

theorem abs_poly_le_polyMax (a : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    |poly a n x| ≤ polyMax a n := by
  apply le_csSup (isCompact_Icc.bddAbove_image (f := fun x => |poly a n x|) ?_)
  · exact ⟨x, hx, rfl⟩
  · unfold poly
    fun_prop

theorem polyMax_le_iff (a : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    polyMax a n ≤ r ↔ ∀ x ∈ Icc (-1) 1, |poly a n x| ≤ r := by
  constructor
  · exact fun h x hx => (abs_poly_le_polyMax a n hx).trans h
  · intro h
    unfold polyMax
    apply csSup_le
    · exact ⟨_, 1, by norm_num, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Relative to the new origin, the first fresh coefficient has degree one. -/
theorem poly_add_block (a : ℕ → ℝ) (m h : ℕ) (x : ℝ) :
    poly a (m+h) x = poly a m x + x^m * poly (fun k => a (m+k)) h x := by
  simp only [poly, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_assoc, pow_add]
  ring

theorem polyMax_add_block_le (a : ℕ → ℝ) (m h : ℕ) :
    polyMax a (m+h) ≤ polyMax a m + polyMax (fun k => a (m+k)) h := by
  apply (polyMax_le_iff ..).2
  intro x hx
  rw [poly_add_block]
  apply (abs_add_le ..).trans
  apply add_le_add (abs_poly_le_polyMax _ _ hx)
  rw [abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (abs_le.mpr hx))).trans (abs_poly_le_polyMax _ _ hx)

/-- Evaluate either exponential endpoint directly in the finite Gaussian interface.
This is an identity for arbitrary real coefficients. -/
theorem poly_endpoint_div_sqrt (a : ℕ → ℝ) (n : ℕ) (σ t : ℝ) :
    poly a n (σ * Real.exp (-t/n)) / Real.sqrt n =
      finiteGaussPoly n (fun i => a (i.val+1) * σ^(i.val+1)) t := by
  rw [finiteGaussPoly, poly, ← Fin.sum_univ_eq_sum_range, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

noncomputable def endpointSup (a : ℕ → ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  ⨆ t : Ici (0 : ℝ), |poly a n (σ * Real.exp (-t.val/n))| / Real.sqrt n

private theorem endpoint_mem {σ : ℝ} (hσ : |σ| ≤ 1) (n : ℕ) (t : Ici (0 : ℝ)) :
    σ * Real.exp (-t.val/n) ∈ Icc (-1) 1 := by
  apply abs_le.mp
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_one₀ hσ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property)
      (Nat.cast_nonneg _)))

theorem polyMax_div_sqrt_eq_max_endpoints (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    polyMax a n / Real.sqrt n = max (endpointSup a n 1) (endpointSup a n (-1)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn'
  have bound (σ : ℝ) (hσ : |σ| ≤ 1) (t : Ici (0:ℝ)) :
      |poly a n (σ * Real.exp (-t.val/n))| / Real.sqrt n ≤ polyMax a n / Real.sqrt n :=
    div_le_div_of_nonneg_right (abs_poly_le_polyMax _ _ (endpoint_mem hσ n t)) hs.le
  have atTime (σ : ℝ) (hσ : |σ| ≤ 1) (t : Ici (0:ℝ)) :
      |poly a n (σ * Real.exp (-t.val/n))| / Real.sqrt n ≤ endpointSup a n σ :=
    le_ciSup ⟨_, forall_mem_range.2 (bound σ hσ)⟩ t
  apply le_antisymm
  · apply (div_le_iff₀ hs).2
    apply (polyMax_le_iff ..).2
    intro x hx
    apply (div_le_iff₀ hs).1
    by_cases hz : x = 0
    · subst x
      simp only [poly, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
        abs_zero, zero_div]
      exact (div_nonneg (abs_nonneg _) hs.le).trans
        ((atTime 1 (by norm_num) ⟨0, by simp⟩).trans (le_max_left ..))
    have hp := abs_pos.mpr hz
    let t : Ici (0:ℝ) := ⟨-Real.log |x| * n, mul_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hp.le (abs_le.mpr hx))) hn'.le⟩
    have he : Real.exp (-t.val/n) = |x| := by
      dsimp [t]
      rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hn'.ne', Real.exp_log hp]
    rcases lt_or_gt_of_ne hz with h | h
    · have hb := atTime (-1) (by norm_num) t
      rw [he, abs_of_neg h, neg_one_mul, neg_neg] at hb
      exact hb.trans (le_max_right ..)
    · have hb := atTime 1 (by norm_num) t
      rw [he, abs_of_pos h, one_mul] at hb
      exact hb.trans (le_max_left ..)
  · exact max_le (ciSup_le (bound 1 (by norm_num))) (ciSup_le (bound (-1) (by norm_num)))

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/EndpointMesh.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/EndpointMesh.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set Erdos.Problem1144

namespace Erdos.Problem524

/-- Deterministic Lipschitz control on the entire time half-line. Abel summation
reduces the derivative bound to finitely many weighted prefix sums at time zero. -/
theorem profile_oscillation_of_prefix_bounds (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {D s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : ∀ m ≤ n, |partialSum (fun k => a k * (k : ℝ) / n) m| ≤ D * Real.sqrt n) :
    |finiteGaussPoly n (fun i => a (i.val+1)) t -
      finiteGaussPoly n (fun i => a (i.val+1)) s| ≤ D * |t-s| := by
  have hp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  let b := fun k : ℕ => a k * (k : ℝ) / n
  let f := finiteGaussPoly n (fun i => a (i.val+1))
  let g := fun u => -finiteGaussPoly n (fun i => b (i.val+1)) u
  have deriv (u : ℝ) : HasDerivAt f (g u) u := by
    dsimp only [f, g, finiteGaussPoly, b]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro i _
    let v := ((i.val:ℝ)+1) / n
    have he := (((hasDerivAt_id u).const_mul (-v)).exp).const_mul (a (i.val+1))
    convert he using 1
    · ext x
      dsimp [v]
      congr 2
      ring
    · dsimp [v]
      push_cast
      ring_nf
  have bound (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : ‖g x‖ ≤ D := by
    dsimp [g]
    rw [abs_neg]
    rw [show (fun i : Fin n => b (i.val+1)) =
      (fun i => b (i.val+1) * (1:ℝ)^(i.val+1)) by simp]
    rw [← poly_endpoint_div_sqrt, one_mul, abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).2 (abs_poly_le_of_partial_bound b n (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hx)
        (Nat.cast_nonneg _))) hD)
  exact (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (deriv x).hasDerivWithinAt) bound hs ht

/-- The Lipschitz constant of either endpoint has a sub-Gaussian tail, uniformly
over the entire time half-line. -/
theorem profile_oscillation_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : HasSubgaussianMGF id 1 ν) (sign : ℕ → ℝ) (hsg : ∀ k, |sign k| = 1)
    {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D) :
    (Measure.pi fun _ : Fin n => ν).real {g | ∃ s ≥ 0, ∃ t ≥ 0,
      D * |t-s| < |finiteGaussPoly n (fun i => sign i.val * g i) t -
        finiteGaussPoly n (fun i => sign i.val * g i) s|} ≤
      (n+1 : ℕ) * (2 * Real.exp (-D^2/2)) := by
  let P := Measure.pi fun _ : Fin n => ν
  let a := fun (g : Fin n → ℝ) k => if hk : k-1 < n then sign (k-1) * g ⟨k-1,hk⟩ else 0
  let E := fun m => {g | D * Real.sqrt n ≤ |partialSum (fun k => a g k * k / n) m|}
  have he (m : ℕ) (hm : m ≤ n) : P.real (E m) ≤ 2 * Real.exp (-D^2/2) := by
    let b := fun i : Fin m => sign i.val * ((i.val:ℝ)+1) / n
    have hN : (0:ℝ) < n := Nat.cast_pos.2 hn
    have hvar : ∑ i : Fin m, (b i)^2 ≤ (n:ℝ) := by
      calc
        _ ≤ ∑ _i : Fin m, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast (i.isLt.trans_le hm)
          have hab : |b i| ≤ 1 := by
            rw [abs_div, abs_mul, hsg, one_mul, abs_of_pos hN, abs_of_nonneg (by positivity)]
            exact (div_le_one hN).2 hi
          exact (sq_le_one_iff_abs_le_one _).2 hab
        _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).2 hm
    have hx := product_linear_abs_tail ν hν (Fin.castLE hm) (Fin.castLE_injective hm)
      b hvar (mul_nonneg hD (Real.sqrt_nonneg (n:ℝ)))
    have hsum (g : Fin n → ℝ) : partialSum (fun k => a g k * k / n) m =
        ∑ i, b i * g (Fin.castLE hm i) := by
      rw [partialSum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp only [a, b, Nat.add_sub_cancel, i.isLt.trans_le hm, ↓reduceDIte, Nat.cast_add,
        Nat.cast_one]
      change sign i.val * g (Fin.castLE hm i) * ((i.val:ℝ)+1) / n = _
      ring
    dsimp [E]
    simp_rw [hsum]
    apply hx.trans_eq
    rw [mul_pow, Real.sq_sqrt hN.le]
    congr 2
    field_simp
  apply (measureReal_mono (s₂ := ⋃ m ∈ Finset.range (n+1), E m) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le ..).trans ?_)
  · rintro g ⟨s,hs,t,ht,hlarge⟩
    by_contra! hb
    simp only [mem_iUnion, not_exists] at hb
    apply hlarge.not_ge
    have h := profile_oscillation_of_prefix_bounds (a g) hn hs ht (D := D) (fun m hm =>
      (lt_of_not_ge (hb m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))).le)
    simpa only [a, Nat.add_sub_cancel, Fin.isLt, ↓reduceDIte] using h
  · apply (Finset.sum_le_sum (fun m hm =>
        he m (Nat.le_of_lt_succ (Finset.mem_range.1 hm)))).trans_eq
    simp

/-- The hard-box Lindeberg estimate on a mesh of normalized, signed endpoint
weights. The row count includes both endpoints. -/
theorem endpoint_mesh_box_comparison {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (_ : 0 < n) {ι : Type} (J : Finset ι)
      (σ t : ι → ℝ) (_ : ∀ i ∈ J, |σ i| = 1) (_ : ∀ i ∈ J, 0 ≤ t i) {r : ℝ} (_ : 0 < r),
      let A := fun (k : Fin n) i =>
        profileWeight (fun j => (σ i)^(j+1)) n (t i) k.val / r
      let R := Measure.pi (fun _ : Fin n => candidateRademacherLaw)
      let G := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      let e := C * ((J.card:ℝ)/r)^4 / n
      R.real (linearBox J A 1) ≤ G.real (linearBox J A (1+η)) + e ∧
      G.real (linearBox J A 1) ≤ R.real (linearBox J A (1+η)) + e := by
  obtain ⟨C,hC,h⟩ := linearBoxComparison hη
  refine ⟨C,hC,?_⟩
  intro n hn ι J σ t hσ ht r hr A R G e
  have hA (p : Fin n) (i : ι) (hi : i ∈ J) : |A p i| ≤ r⁻¹ / Real.sqrt n := by
    dsimp [A, profileWeight]
    rw [abs_div, abs_div, abs_mul, abs_pow, hσ i hi, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos hr, abs_of_nonneg (Real.sqrt_nonneg _)]
    have he : Real.exp (-(t i / n) * (p.val+1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (div_nonneg (ht i hi) (Nat.cast_nonneg _))) (by positivity))
    rw [div_right_comm]
    gcongr
    simpa using div_le_div_of_nonneg_right he hr.le
  have budget := mul_le_mul_of_nonneg_left (meshQuarticBudget hn J A hA) hC
  rw [← div_eq_mul_inv, ← mul_div_assoc] at budget
  exact ⟨(h J A).1.trans (add_le_add_right budget _), (h J A).2.trans (add_le_add_right budget _)⟩

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ContinuumComparison.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ContinuumComparison.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set Erdos.Problem1144

namespace Erdos.Problem524

/-- Both endpoint profiles use the same input vector. -/
def jointEndpointBox (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {g | ∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0, |finiteGaussPoly n (fun i => σ^(i.val+1)*g i) t| ≤ r}

private def meshBox {M : ℕ} (t : Fin M → ℝ) (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {g | ∀ σ : ℝ, |σ| = 1 → ∀ j, |finiteGaussPoly n (fun i => σ^(i.val+1)*g i) (t j)| ≤ r}

private theorem mesh_recovery (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : HasSubgaussianMGF id 1 ν) {n M : ℕ} (hn : 0 < n) (times : Fin M → ℝ)
    {T d D b : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (hb : 0 < b) (hd : 0 ≤ d)
    (ht : ∀ j, 0 ≤ times j) (cover : ∀ t ∈ Icc 0 T, ∃ j, |t - times j| ≤ d) :
    let P := Measure.pi fun _ : Fin n => ν
    P.real (meshBox times n b) ≤ P.real (jointEndpointBox n (b+D*d)) +
      2*(n+1)*(2*Real.exp (-D^2/2) + 2*Real.exp (-b^2*T)) := by
  let P := Measure.pi fun _ : Fin n => ν
  let Y := fun (g : Fin n → ℝ) (σ : ℝ) => finiteGaussPoly n (fun i => σ^(i.val+1)*g i)
  let A := fun σ => {g | ∃ s ≥ 0, ∃ t ≥ 0, D * |t-s| < |Y g σ t - Y g σ s|}
  let Z := fun σ => {g | ∃ t ≥ T, b < |Y g σ t|}
  let E := fun σ => A σ ∪ Z σ
  have hbnd (σ : ℝ) (hσ : |σ| = 1) : P.real (E σ) ≤
      (n+1)*(2*Real.exp (-D^2/2) + 2*Real.exp (-b^2*T)) := by
    have hsg (k : ℕ) : |σ^(k+1)| = 1 := by rw [abs_pow, hσ, one_pow]
    have H := profile_oscillation_tail ν hν _ hsg hn hD
    have K := product_profile_tail_truncation ν hν _ hsg hn hT hb
    apply (measureReal_union_le ..).trans
    push_cast at H K
    exact (add_le_add H K).trans_eq (mul_add ..).symm
  have sub : meshBox times n b ⊆ jointEndpointBox n (b+D*d) ∪ (E 1 ∪ E (-1)) := by
    intro g hg
    apply or_iff_not_imp_right.2
    intro hgood σ hσ t ht0
    have he : g ∉ E σ := by
      rcases abs_choice σ with h | h
      · rw [hσ] at h
        rw [← h]
        exact fun z => hgood (Or.inl z)
      · rw [hσ] at h
        rw [show σ = -1 by linarith]
        exact fun z => hgood (Or.inr z)
    change |Y g σ t| ≤ _
    by_cases h : t ≤ T
    · obtain ⟨j,hj⟩ := cover t ⟨ht0,h⟩
      have hdiff : |Y g σ t - Y g σ (times j)| ≤ D*|t - times j| :=
        le_of_not_gt fun hh => he (Or.inl ⟨times j,ht j,t,ht0,hh⟩)
      have hmesh : |Y g σ (times j)| ≤ b := hg σ hσ j
      linarith [(abs_sub_abs_le_abs_sub _ _).trans hdiff, mul_le_mul_of_nonneg_left hj hD]
    · have hh : |Y g σ t| ≤ b := le_of_not_gt fun hh => he (Or.inr ⟨t,(le_of_not_ge h),hh⟩)
      linarith [mul_nonneg hD hd]
  have h := (measureReal_mono (μ := P) sub).trans (measureReal_union_le ..)
  linarith [measureReal_union_le (μ := P) (E 1) (E (-1)), hbnd 1 (by norm_num),
    hbnd (-1) (by norm_num)]

private theorem sign_subGaussian : HasSubgaussianMGF id 1 candidateRademacherLaw := by
  let q := fun i : Fin 1 => i.val
  have H := (measurePreserving_eval (fun _ : Fin 1 => candidateRademacherLaw) 0).comp
    (signBlockLaw q Fin.val_injective)
  rw [← H.map_eq]
  exact (HasSubgaussianMGF.id_map_iff H.measurable.aemeasurable).2 (hasSubgaussianMGF_eps 0)

private def side (v : Bool) : ℝ := if v then 1 else -1

private theorem abs_side (v : Bool) : |side v| = 1 := by cases v <;> norm_num [side]

private theorem meshBox_eq {M n : ℕ} (times : Fin M → ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    linearBox Finset.univ (fun (k : Fin n) (j : Fin M × Bool) =>
      profileWeight (fun i => (side j.2)^(i+1)) n (times j.1) k.val / r) z =
      meshBox times n (z*r) := by
  have row (g : Fin n → ℝ) (σ t : ℝ) :
      (∑ k : Fin n, profileWeight (fun i => σ^(i+1)) n t k.val / r * g k) =
        finiteGaussPoly n (fun i => σ^(i.val+1)*g i) t / r := by
    rw [finiteGaussPoly, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [profileWeight]
    ring_nf
  ext g
  simp only [linearBox, mem_setOf_eq, Finset.mem_univ, forall_const, row, abs_div,
    abs_of_pos hr, div_le_iff₀ hr]
  constructor
  · intro h σ hσ j
    rcases abs_choice σ with h' | h'
    · rw [hσ] at h'
      simpa only [side, if_true, ← h'] using h (j,true)
    · rw [hσ] at h'
      have e : σ = -1 := by linarith
      simpa only [side, Bool.false_eq_true, if_false, e] using h (j,false)
  · exact fun h j => h _ (abs_side _) _

/-- Lindeberg comparison of the continuum events in both directions.
The mesh is regular with spacing d and contains floor(T/d)+1 time points. -/
theorem continuum_endpoint_comparison {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ {T d D r : ℝ},
      0 < T → 0 < d → 0 ≤ D → 0 < r →
      let M := ⌊T/d⌋₊ + 1
      let b := (1+η)*r
      let e := C * ((2*M:ℝ)/r)^4 / n +
        2*(n+1)*(2*Real.exp (-D^2/2) + 2*Real.exp (-b^2*T))
      let R := Measure.pi fun _ : Fin n => candidateRademacherLaw
      let G := Measure.pi fun _ : Fin n => gaussianReal 0 1
      R.real (jointEndpointBox n r) ≤ G.real (jointEndpointBox n (b+D*d)) + e ∧
      G.real (jointEndpointBox n r) ≤ R.real (jointEndpointBox n (b+D*d)) + e := by
  obtain ⟨C,hC,h⟩ := endpoint_mesh_box_comparison hη
  refine ⟨C,hC,?_⟩
  intro n hn T d D r hT hd hD hr M b e R G
  let times := fun i : Fin M => (i.val:ℝ)*d
  have hp (j : Fin M) : 0 ≤ times j := mul_nonneg (Nat.cast_nonneg _) hd.le
  have cover (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ j, |t - times j| ≤ d := by
    let j : Fin M := ⟨⌊t/d⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right ht.2 hd.le))⟩
    refine ⟨j,?_⟩
    have h₁ := (le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg ht.1 hd.le))
    have h₂ := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (t/d))
    change |t - (⌊t/d⌋₊:ℝ)*d| ≤ d
    rw [abs_of_nonneg (sub_nonneg.2 h₁)]
    linarith
  have hs := h hn (Finset.univ : Finset (Fin M × Bool)) (fun p => side p.2)
    (fun p => times p.1) (fun p _ => abs_side p.2) (fun p _ => hp p.1) hr
  dsimp only at hs
  simp only [meshBox_eq times hr, one_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hs
  have sub : jointEndpointBox n r ⊆ meshBox times n r := fun g hg σ hσ j => hg σ hσ _ (hp j)
  have hb : 0 < b := mul_pos (by linarith) hr
  have hR := mesh_recovery _ sign_subGaussian hn times hT hD hb hd.le hp cover
  have hG := mesh_recovery (gaussianReal 0 1)
    (candidate_hasSubgaussianMGF_of_gaussianReal Measure.map_id le_rfl) hn times hT hD hb hd.le
    hp cover
  dsimp [R,G,e,b] at *
  rw [mul_comm (M:ℝ) 2] at hs
  constructor <;> linarith [measureReal_mono (μ := R) sub, measureReal_mono (μ := G) sub,
    hs.1, hs.2]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/GaussianEndpointPairing.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/GaussianEndpointPairing.lean
-/

section

open scoped _root_.NNReal
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set WithLp _root_.Matrix Erdos.Problem1144

namespace Erdos.Problem524

private noncomputable def rotationRow {m : ℕ} :
    Matrix (Fin m ⊕ Fin m) (Fin m × Fin 2) ℝ :=
  Sum.elim (fun j p => if p.1 = j then (Real.sqrt 2)⁻¹ else 0)
    (fun j p => if p.1 = j then (if p.2 = 0 then -1 else 1) / Real.sqrt 2 else 0)

private theorem rotationRow_gram (m : ℕ) :
    (rotationRow (m := m)) * (rotationRow (m := m))ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hs₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  cases i with
  | inl i | inr i =>
    cases j with
    | inl j | inr j =>
      by_cases h : i = j
      · subst j
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, rotationRow, ite_mul, mul_ite]
        field_simp; nlinarith
      · simp [Fintype.sum_prod_type, Fin.sum_univ_two, rotationRow, ite_mul, mul_ite, h,
          Ne.symm h]

/-- Simultaneously rotate all adjacent pairs. The two resulting coefficient
vectors have the product of the two standard Gaussian product laws. -/
theorem measurePreserving_gaussianPairs (m : ℕ) :
    MeasurePreserving (fun g : Fin (m * 2) → ℝ =>
      ((fun j : Fin m => (g (finProdFinEquiv (j, (0 : Fin 2))) +
        g (finProdFinEquiv (j, (1 : Fin 2)))) / Real.sqrt 2),
       (fun j : Fin m => (g (finProdFinEquiv (j, (1 : Fin 2))) -
        g (finProdFinEquiv (j, (0 : Fin 2)))) / Real.sqrt 2)))
      (Measure.pi fun _ => gaussianReal 0 1)
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  let I := Fin m ⊕ Fin m
  have hrot := candidate_measurePreserving_pi_gaussian_linear (rotationRow (m := m))
  rw [rotationRow_gram, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian] at hrot
  have hback : MeasurePreserving (ofLp : EuclideanSpace ℝ I → (I → ℝ))
      ((Measure.pi fun _ => gaussianReal 0 1).map (toLp 2))
      (Measure.pi fun _ => gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hreindex := measurePreserving_piCongrLeft (fun _ : Fin m × Fin 2 => gaussianReal 0 1)
    finProdFinEquiv.symm
  have idx (g : Fin (m * 2) → ℝ) (p : Fin m × Fin 2) :
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv.symm g p =
        g (finProdFinEquiv p) := by
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) finProdFinEquiv.symm
      g (finProdFinEquiv p)
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : I => gaussianReal 0 1)).comp
    (hback.comp (hrot.comp hreindex))
  convert h using 1
  funext g
  apply Prod.ext <;> funext j
  · change _ = ∑ p, rotationRow (.inl j) p *
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv.symm g p
    simp_rw [idx]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, rotationRow, ite_mul, Finset.sum_add_distrib]
    ring
  · change _ = ∑ p, rotationRow (.inr j) p *
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv.symm g p
    simp_rw [idx]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, rotationRow, ite_mul]
    ring

/-- The mismatch between odd-degree weights and the next even-degree weights
telescopes. The error bound is uniform all the way down to x = 0. -/
theorem adjacent_weight_error (a : ℕ → ℝ) (m : ℕ) {x B : ℝ}
    (hx : x ∈ Icc 0 1) (hB : 0 ≤ B) (ha : ∀ j < m, |a j| ≤ B) :
    |∑ j ∈ Finset.range m, a j * (x^(2*j+1) - x^(2*j+2))| ≤ B := by
  have dec (k : ℕ) : x^(k+1) ≤ x^k :=
    by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hx.1 _) hx.2
  have bound (k : ℕ) (hk : k ≤ m) :
      |∑ j ∈ Finset.range k, a j * (x^(2*j+1) - x^(2*j+2))| ≤ B*(1-x^(2*k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (dec (2*k+1)))]
      have ht := mul_le_mul_of_nonneg_right (ha k (by omega))
        (sub_nonneg.mpr (dec (2*k+1)))
      have hgap := mul_le_mul_of_nonneg_left (dec (2*k)) hB
      rw [show 2*(k+1) = 2*k+2 by omega]
      linarith [ih (by omega)]
  exact (bound m le_rfl).trans (mul_le_of_le_one_right hB
    (sub_le_self _ (pow_nonneg hx.1 _)))

/-- A simultaneous small-ball test on the rotated profiles has exactly the square
of the single-endpoint probability appearing in the analytic interface. -/
theorem gaussianPairs_smallBall (m : ℕ) (r : ℝ) :
    (Measure.pi fun _ : Fin (m*2) => gaussianReal 0 1).real {g |
      (∀ t ≥ 0, |finiteGaussPoly m (fun j =>
        (g (finProdFinEquiv (j,(0:Fin 2))) + g (finProdFinEquiv (j,(1:Fin 2)))) /
          Real.sqrt 2) t| ≤ r) ∧
      (∀ t ≥ 0, |finiteGaussPoly m (fun j =>
        (g (finProdFinEquiv (j,(1:Fin 2))) - g (finProdFinEquiv (j,(0:Fin 2)))) /
          Real.sqrt 2) t| ≤ r)} = finiteGaussSmallBall m r ^ 2 := by
  let A : Set (Fin m → ℝ) := {g | ∀ t ≥ 0, |finiteGaussPoly m g t| ≤ r}
  have hm : MeasurableSet A := by
    apply IsClosed.measurableSet
    simp only [A, ofPred_forall]
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro _
    unfold finiteGaussPoly
    exact isClosed_le (by fun_prop) continuous_const
  have hp := (measurePreserving_gaussianPairs m).measure_preimage (hm.prod hm).nullMeasurableSet
  rw [Measure.prod_prod] at hp
  have hpre : ((fun g : Fin (m * 2) → ℝ =>
      ((fun j : Fin m => (g (finProdFinEquiv (j, (0 : Fin 2))) +
        g (finProdFinEquiv (j, (1 : Fin 2)))) / Real.sqrt 2),
       (fun j : Fin m => (g (finProdFinEquiv (j, (1 : Fin 2))) -
        g (finProdFinEquiv (j, (0 : Fin 2)))) / Real.sqrt 2))) ⁻¹' (A ×ˢ A)) =
      {g | (∀ t ≥ 0, |finiteGaussPoly m (fun j =>
        (g (finProdFinEquiv (j, (0 : Fin 2))) + g (finProdFinEquiv (j, (1 : Fin 2)))) /
          Real.sqrt 2) t| ≤ r) ∧
      (∀ t ≥ 0, |finiteGaussPoly m (fun j =>
        (g (finProdFinEquiv (j, (1 : Fin 2))) - g (finProdFinEquiv (j, (0 : Fin 2)))) /
          Real.sqrt 2) t| ≤ r)} := by
    ext g; simp [A]
  rw [hpre] at hp
  simpa only [A, Measure.real, finiteGaussSmallBall, ENNReal.toReal_mul, pow_two] using
    congrArg ENNReal.toReal hp

/-- Uniform, even-degree coupling bound before dividing both sums by √(2m).
The odd coefficient carries sign σ, and the even coefficient always has sign +. -/
theorem paired_polynomial_error (m : ℕ) (g : Fin (m * 2) → ℝ) {σ x B : ℝ}
    (hσ : |σ| = 1) (hx : x ∈ Icc 0 1) (hB : 0 ≤ B)
    (hg : ∀ j : Fin m, |g (finProdFinEquiv (j,(0:Fin 2)))| ≤ B) :
    |(∑ j : Fin m, (σ*g (finProdFinEquiv (j,(0:Fin 2))) * x^(2*j.val+1) +
          g (finProdFinEquiv (j,(1:Fin 2))) * x^(2*j.val+2))) -
      ∑ j : Fin m, (σ*g (finProdFinEquiv (j,(0:Fin 2))) +
          g (finProdFinEquiv (j,(1:Fin 2)))) * (x^2)^(j.val+1)| ≤ B := by
  let a := fun j => if h : j < m then σ*g (finProdFinEquiv (⟨j,h⟩,(0:Fin 2))) else 0
  have bound := adjacent_weight_error a m hx hB (fun j hj => by
    simpa [a, hj, abs_mul, hσ] using hg ⟨j,hj⟩)
  rw [← Fin.sum_univ_eq_sum_range] at bound
  rw [← Finset.sum_sub_distrib]
  convert bound using 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [a, j.isLt, ↓reduceDIte, Fin.eta, ← pow_mul, Nat.mul_add, Nat.mul_one]
  ring

private theorem finiteGaussPoly_eq_powers (n : ℕ) (v : Fin n → ℝ) (t : ℝ) :
    finiteGaussPoly n v t = (∑ i, v i * Real.exp (-t/n)^(i.val+1)) / Real.sqrt n := by
  rw [finiteGaussPoly, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

private def pairCoord {m : ℕ} (g : Fin (m * 2) → ℝ) (j : Fin m) (i : Fin 2) : ℝ :=
  g (finProdFinEquiv (j,i))

private noncomputable def rotated {m : ℕ} (σ : ℝ) (g : Fin (m * 2) → ℝ) : Fin m → ℝ :=
  fun j => (σ * pairCoord g j 0 + pairCoord g j 1) / Real.sqrt 2

/-- Pathwise error for the actual two finite-degree Gaussian endpoint profiles.
The same bound holds simultaneously at every nonnegative time. -/
theorem gaussian_endpoint_pair_error {m : ℕ} (g : Fin (m * 2) → ℝ) {σ t B : ℝ}
    (hσ : |σ| = 1) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hg : ∀ j : Fin m, |g (finProdFinEquiv (j,(0:Fin 2)))| ≤ B) :
    |finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t -
      finiteGaussPoly m (fun j => (σ * g (finProdFinEquiv (j,(0:Fin 2))) +
        g (finProdFinEquiv (j,(1:Fin 2)))) / Real.sqrt 2) t| ≤ B / Real.sqrt (m*2) := by
  let x := Real.exp (-t/(m*2:ℝ))
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (by positivity))⟩
  have hx2 : Real.exp (-t/m) = x^2 := by
    dsimp [x]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : σ^2 = 1 := by rw [← sq_abs, hσ]; norm_num
  have odd (j : ℕ) : σ^(2*j+1) = σ := by simp [pow_succ, pow_mul, hs]
  have even (j : ℕ) : σ^(2*j+2) = 1 := by rw [pow_add, pow_mul, hs]; simp
  have lhs : finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t =
      (∑ j : Fin m, (σ*pairCoord g j 0 * x^(2*j.val+1) +
        pairCoord g j 1 * x^(2*j.val+2))) / Real.sqrt (m*2) := by
    rw [finiteGaussPoly_eq_powers, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_two]
    simp only [finProdFinEquiv_apply_val, Fin.val_zero, zero_add, Fin.val_one,
      show 1+2*j.val+1 = 2*j.val+2 by omega, odd, even, one_mul, pairCoord, x]
  have rhs : finiteGaussPoly m (rotated σ g) t =
      (∑ j : Fin m, (σ*pairCoord g j 0 + pairCoord g j 1)*(x^2)^(j.val+1)) /
        Real.sqrt (m*2) := by
    rw [finiteGaussPoly_eq_powers, hx2, Real.sqrt_mul (Nat.cast_nonneg m)]
    simp_rw [rotated, div_mul_eq_mul_div, ← Finset.sum_div]
    ring
  change |finiteGaussPoly (m*2) _ t - finiteGaussPoly m (rotated σ g) t| ≤ _
  rw [lhs, rhs, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (paired_polynomial_error m g hσ hx hB hg) (Real.sqrt_nonneg _)

/-- Small-ball probabilities for the shared Gaussian endpoints can be compared
on the whole half-line to the square from the interface. -/
theorem gaussian_two_endpoint_comparison (m : ℕ) (r : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    let P := (Measure.pi fun _ : Fin (m*2) => gaussianReal 0 1).real
      {g | ∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0,
        |finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t| ≤ r}
    let d := B / Real.sqrt (m*2)
    let e := 2*m*Real.exp (-B^2/2)
    finiteGaussSmallBall m (r-d)^2 - e ≤ P ∧ P ≤ finiteGaussSmallBall m (r+d)^2 + e := by
  let G := Measure.pi fun _ : Fin (m*2) => gaussianReal 0 1
  let bad := {g : Fin (m * 2) → ℝ | ∃ j : Fin m, B ≤ |pairCoord g j 0|}
  have he : G.real bad ≤ 2*m*Real.exp (-B^2/2) := by
    simpa [G,bad,pairCoord] using candidate_gaussian_maximum_tail_le
      (X := fun (j : Fin m) (g : Fin (m * 2) → ℝ) => g (finProdFinEquiv (j,(0:Fin 2))))
      (fun j => (measurePreserving_eval (fun _ : Fin (m*2) => gaussianReal 0 1) _).map_eq)
      (fun _ => (le_rfl : (1:ℝ≥0) ≤ 1)) hB
  let full := fun b => {g : Fin (m * 2) → ℝ | ∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0,
    |finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t| ≤ b}
  let pair := fun b => {g : Fin (m * 2) → ℝ | ∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0,
    |finiteGaussPoly m (rotated σ g) t| ≤ b}
  have hp (b : ℝ) : G.real (pair b) = finiteGaussSmallBall m b ^ 2 := by
    rw [← gaussianPairs_smallBall]
    congr 1
    ext g
    have pos : rotated 1 g = fun j => (pairCoord g j 0 + pairCoord g j 1) / Real.sqrt 2 := by
      funext j
      simp [rotated]
    have neg : rotated (-1) g = fun j => (pairCoord g j 1 - pairCoord g j 0) / Real.sqrt 2 := by
      funext j
      simp [rotated, sub_eq_neg_add]
    change (∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0, |finiteGaussPoly m (rotated σ g) t| ≤ b) ↔ _
    constructor
    · intro hw
      exact ⟨pos ▸ hw 1 (by norm_num), neg ▸ hw (-1) (by norm_num)⟩
    · rintro ⟨hl,hr⟩ σ hσ
      rcases abs_choice σ with h | h
      · rw [hσ] at h
        rw [← h, pos]
        exact hl
      · rw [hσ] at h
        rw [show σ = -1 by linarith, neg]
        exact hr
  let d := B / Real.sqrt (m*2)
  have compare (g : Fin (m * 2) → ℝ) (hg : g ∉ bad) (σ : ℝ) (hs : |σ| = 1)
      (t : ℝ) (ht : 0 ≤ t) :
      |finiteGaussPoly (m*2) (fun i => σ^(i.val+1) * g i) t -
        finiteGaussPoly m (rotated σ g) t| ≤ d := gaussian_endpoint_pair_error g hs ht hB
        (fun j => (lt_of_not_ge fun h => hg ⟨j,h⟩).le)
  have hin : pair (r-d) ⊆ full r ∪ bad := by
    intro g hg
    apply or_iff_not_imp_right.2
    intro hb σ hs t ht
    have hh := (abs_sub_abs_le_abs_sub _ _).trans (compare g hb σ hs t ht)
    linarith [hg σ hs t ht]
  have hout : full r ⊆ pair (r+d) ∪ bad := by
    intro g hg
    apply or_iff_not_imp_right.2
    intro hb σ hs t ht
    have h := compare g hb σ hs t ht
    rw [abs_sub_comm] at h
    have hh := (abs_sub_abs_le_abs_sub _ _).trans h
    linarith [hg σ hs t ht]
  have H := (measureReal_mono (μ := G) hin).trans (measureReal_union_le ..)
  have K := (measureReal_mono (μ := G) hout).trans (measureReal_union_le ..)
  rw [hp] at H K
  change _ - _ ≤ G.real (full r) ∧ G.real (full r) ≤ _
  constructor <;> linarith

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/LowerEnvelopeScale.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/LowerEnvelopeScale.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter
namespace Erdos.Problem524

noncomputable def envelopeScale (n : ℕ) : ℝ := (Real.log (Real.log n)) ^ ((1:ℝ)/3)
noncomputable def envelopeCritical : ℝ := (3 * Real.pi^2 / 4) ^ ((1:ℝ)/3)
noncomputable def envelopeThreshold (a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt n * Real.exp (-a * envelopeScale n)
noncomputable def envelopeExponent (a : ℝ) : ℝ := 4*a^3/(3*Real.pi^2)

theorem envelopeCritical_pos : 0 < envelopeCritical := by unfold envelopeCritical; positivity

theorem envelopeExponent_critical : envelopeExponent envelopeCritical = 1 := by
  unfold envelopeExponent envelopeCritical
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp

private theorem log_grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog_grows : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_grows

theorem envelopeScale_grows : Tendsto envelopeScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/3)).comp loglog_grows

theorem envelopeScale_cube {n : ℕ} (hn : 0 ≤ Real.log (Real.log n)) :
    envelopeScale n ^ 3 = Real.log (Real.log n) := by
  unfold envelopeScale
  rw [← Real.rpow_mul_natCast hn]
  norm_num

/-- The degree condition in the upper half of the interface still holds after
halving and rounding the degree, for every fixed multiplicative radius slack. -/
theorem halfDegree_budget (k : ℕ) (a d C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, let L := a * envelopeScale n - d
      C * L^k * Real.exp (4*L) ≤ (↑(n/2) : ℝ) := by
  let K := ((k:ℝ)+4)*(a+1)
  have ratio := (tendsto_exp_div_rpow_atTop K).comp log_grows
  filter_upwards [ratio.eventually_ge_atTop (3*C), log_grows.eventually_gt_atTop 0,
    loglog_grows.eventually_ge_atTop 1, envelopeScale_grows.eventually_ge_atTop (-d),
    (envelopeScale_grows.const_mul_atTop ha).eventually_ge_atTop d,
    eventually_ge_atTop 3] with n hratio hl hll hd hL hn
  dsimp only [Function.comp_apply] at hratio
  rw [Real.exp_log (by exact_mod_cast (by omega : 0 < n))] at hratio
  let L := a * envelopeScale n - d
  have hLp : 0 ≤ L := sub_nonneg.mpr hL
  have hsmall : envelopeScale n ≤ Real.log (Real.log n) := by
    simpa only [envelopeScale, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hll (by norm_num : (1:ℝ)/3 ≤ 1)
  have hLin : L ≤ (a+1)*Real.log (Real.log n) := by
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_left hsmall ha.le]
  have hpow := pow_le_pow_left₀ hLp (Real.add_one_le_exp L |> fun h => by linarith :
    L ≤ Real.exp L) k
  have hdeg : (n:ℝ) ≤ 3*(↑(n/2):ℝ) := by exact_mod_cast (by omega : n ≤ 3*(n/2))
  change C*L^k*Real.exp (4*L) ≤ _
  calc
    _ ≤ C * ((Real.exp L)^k * Real.exp (4*L)) := by
      rw [← mul_assoc]
      gcongr
    _ = C * Real.exp (((k:ℝ)+4)*L) := by rw [← Real.exp_nat_mul, ← Real.exp_add, add_mul]
    _ ≤ C * (Real.log n)^K := by
      rw [Real.rpow_def_of_pos hl]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
      dsimp [K]
      rw [mul_comm (Real.log (Real.log n)), mul_assoc]
      exact mul_le_mul_of_nonneg_left hLin (by positivity)
    _ ≤ _ := by nlinarith [(le_div_iff₀ (Real.rpow_pos_of_pos hl K)).1 hratio]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/LowerEnvelopeComparison.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/LowerEnvelopeComparison.lean
-/

end

/-! ### Upstream module `Erdos/Problem524/SingleDegreeTransfer.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/SingleDegreeTransfer.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter _root_.Set Erdos.Problem1144

namespace Erdos.Problem524

/-- Pull the full two-endpoint sign event back to the original coin sequence. -/
theorem measure_jointEndpointBox_sign {n : ℕ} (hn : 0 < n) (r : ℝ) :
    (Measure.pi fun _ : Fin n => candidateRademacherLaw).real (jointEndpointBox n r) =
      mu.real {w | polyMax (coefficients w) n ≤ r * Real.sqrt n} := by
  have hm : MeasurableSet (jointEndpointBox n r) := by
    apply IsClosed.measurableSet
    simp only [jointEndpointBox, setOf_forall]
    iterate 4 apply isClosed_iInter; intro _
    exact isClosed_le (by unfold finiteGaussPoly; fun_prop) continuous_const
  have law := signBlockLaw (n := n) Fin.val Fin.val_injective
  have hp := congrArg ENNReal.toReal (law.measure_preimage hm.nullMeasurableSet)
  rw [← show mu.real ((fun w (i : Fin n) => eps w i.val) ⁻¹' jointEndpointBox n r) =
      (Measure.pi fun _ : Fin n => candidateRademacherLaw).real (jointEndpointBox n r) from hp]
  congr 1
  ext w
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have eqn (σ t : ℝ) :
      finiteGaussPoly n (fun i => σ^(i.val+1)*eps w i.val) t =
        poly (coefficients w) n (σ * Real.exp (-t/n)) / Real.sqrt n := by
    rw [poly_endpoint_div_sqrt]
    simp [coefficients, mul_comm]
  change (∀ σ : ℝ, |σ| = 1 → ∀ t ≥ 0, _ ≤ r) ↔ _
  simp_rw [eqn, abs_div, abs_of_pos hs]
  constructor
  · intro h
    apply (div_le_iff₀ hs).1
    rw [polyMax_div_sqrt_eq_max_endpoints _ hn]
    exact max_le (ciSup_le fun t => h 1 (by norm_num) t t.2)
      (ciSup_le fun t => h (-1) (by norm_num) t t.2)
  · intro h σ hσ t ht
    apply (div_le_iff₀ hs).2
    apply (abs_poly_le_polyMax _ _ _).trans h
    apply abs_le.mp
    rw [abs_mul, hσ, one_mul, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (Nat.cast_nonneg _))

private theorem change_one_degree (w : Omega) (k : ℕ) :
    |polyMax (coefficients w) (k+1) - polyMax (coefficients w) k| ≤ 1 := by
  have point (x : ℝ) (hx : x ∈ Icc (-1) 1) :
      |coefficients w (k+1) * x^(k+1)| ≤ 1 := by
    simp only [coefficients, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, abs_mul, abs_eps,
      one_mul, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
  have hi : polyMax (coefficients w) (k+1) ≤ polyMax (coefficients w) k + 1 := by
    apply (polyMax_le_iff ..).2
    intro x hx
    rw [poly_succ]
    exact (abs_add_le ..).trans (add_le_add (abs_poly_le_polyMax _ _ hx) (point x hx))
  have lo : polyMax (coefficients w) k ≤ polyMax (coefficients w) (k+1) + 1 := by
    apply (polyMax_le_iff ..).2
    intro x hx
    have H := abs_sub_le (poly (coefficients w) (k+1) x) 0 (coefficients w (k+1) * x^(k+1))
    simp only [sub_zero, zero_sub, abs_neg] at H
    rw [poly_succ, add_sub_cancel_right] at H
    apply H.trans
    rw [← poly_succ]
    exact add_le_add (abs_poly_le_polyMax _ _ hx) (point x hx)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The normalized radius is eventually between 1/log n and 1 for every fixed
positive coefficient and radius multiplier. -/
private theorem radius_bounds {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, let r := c*Real.exp (-a*envelopeScale n)
      1 ≤ r * Real.log n ∧ r ≤ 1 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hll := Real.tendsto_log_atTop.comp hl
  filter_upwards [envelopeScale_grows.eventually_ge_atTop (a+1),
    envelopeScale_grows.eventually_ge_atTop (-Real.log c),
    (envelopeScale_grows.const_mul_atTop ha).eventually_ge_atTop (Real.log c),
    hl.eventually_gt_atTop 0, hll.eventually_gt_atTop 0] with n hs hd hu ht hll'
  dsimp only [Function.comp_apply] at ht hll'
  have hp : 1 ≤ envelopeScale n := by linarith
  have hcube : envelopeScale n ^ 3 = Real.log (Real.log n) := by
    unfold envelopeScale
    rw [← Real.rpow_mul_natCast hll'.le]
    norm_num
  have hlarge : a*envelopeScale n - Real.log c ≤ Real.log (Real.log n) := by
    rw [← hcube]
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (sq_nonneg (envelopeScale n)),
      mul_nonneg (sub_nonneg.2 hs) (le_trans zero_le_one hp)]
  dsimp only
  nth_rw 1 [← Real.exp_log hc]
  rw [← Real.exp_add, ← Real.exp_log ht, ← Real.exp_add, Real.one_le_exp_iff]
  constructor
  · linarith
  · rw [← Real.exp_log hc, ← Real.exp_add, Real.exp_le_one_iff]
    linarith

private theorem gaussian_ball_mono (m : ℕ) {x y : ℝ} (h : x ≤ y) :
    finiteGaussSmallBall m x ^ 2 ≤ finiteGaussSmallBall m y ^ 2 := by
  unfold finiteGaussSmallBall
  apply pow_le_pow_left₀ measureReal_nonneg _ 2
  exact measureReal_mono (fun _ hg t ht => (hg t ht).trans h) (measure_ne_top _ _)

/-- Numerical error for a regular mesh at time cutoff 4t⁴ with spacing
1/(16t²). At t = log n its test count is at most 2(64t⁶+1). -/
private theorem comparison_error_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ N : ℝ, Real.exp t ≤ 2*N → N ≤ Real.exp t →
      ∀ s b : ℝ, 1 ≤ 2*s*t → s ≤ b →
      let T := 4*t^4
      let d := 1/(16*t^2)
      let M := ⌊T/d⌋₊ + 1
      C * ((2*M:ℝ)/s)^4 / N + 2*(N+1)*(2*Real.exp (-t^2/2) + 2*Real.exp (-b^2*T)) +
        N*Real.exp (-t^2/2) ≤ Real.exp (-(1/2:ℝ)*t) := by
  have growth := (tendsto_exp_mul_div_rpow_atTop 28 (1/2) (by norm_num)).eventually_ge_atTop
    (4*C*260^4)
  filter_upwards [growth, eventually_ge_atTop (128:ℝ)] with t hg ht
  intro N hN hN' s b hst hsb T d M
  have ht1 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  have hp : 0 < N := by linarith [Real.exp_pos t]
  have hs : 0 < s := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h htp.le]
  change 4*C*260^4 ≤ Real.exp (1/2*t) / t^(28:ℝ) at hg
  rw [show (28:ℝ) = (28:ℕ) by norm_num, Real.rpow_natCast, le_div_iff₀ (pow_pos htp _)] at hg
  have hM : (M:ℝ) ≤ 65*t^6 := by
    have hratio : T/d = 64*t^6 := by dsimp [T,d]; rw [div_div_eq_mul_div]; ring
    dsimp [M]
    rw [hratio, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ 64*t^6), one_le_pow₀ ht1 (n := 6)]
  have harr : (2*M:ℝ)/s ≤ 260*t^7 := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_left hst (show 0 ≤ 130*t^6 by positivity)]
  have hpoly : C * ((2*M:ℝ)/s)^4 / N ≤ Real.exp (-(1/2:ℝ)*t)/2 := by
    apply (div_le_iff₀ hp).2
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harr 4) hC
    have he : Real.exp (-(1/2:ℝ)*t) * Real.exp t = Real.exp (1/2*t) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [mul_le_mul_of_nonneg_left hN (Real.exp_pos (-(1/2:ℝ)*t)).le]
  have htail : Real.exp (-b^2*T) ≤ Real.exp (-t^2/2) := by
    apply Real.exp_le_exp.2
    dsimp [T]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsb 2) (pow_nonneg htp.le 4),
      mul_le_mul_of_nonneg_right
      (one_le_pow₀ hst (n := 2)) (sq_nonneg t), sq_nonneg (s*t^2)]
  have htail' : Real.exp (-t^2/2) ≤ Real.exp (-2*t) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg htp.le (show 0 ≤ t-4 by linarith)]
  have he : Real.exp t * Real.exp (-2*t) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hy : 18 * Real.exp (-t) ≤ Real.exp (-(1/2:ℝ)*t)/2 := by
    have eqn : Real.exp (-(1/2:ℝ)*t) = Real.exp (-t)*Real.exp (t/2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [eqn]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/2)) (Real.exp_pos (-t)).le,
      mul_nonneg (Real.exp_pos (-t)).le (show 0 ≤ t/2-36 by linarith)]
  have big : 2*(N+1) ≤ 4*Real.exp t := by linarith [Real.add_one_le_exp t]
  have small : 2*Real.exp (-t^2/2) + 2*Real.exp (-b^2*T) ≤ 4*Real.exp (-2*t) := by linarith
  nlinarith [mul_le_mul big small (by positivity) (by positivity),
    mul_le_mul hN' htail' (by positivity) (by positivity), Real.exp_pos (-t)]

private theorem rounding_bounds {n N t r η : ℝ} (hp : 0 < N) (hn₁ : N ≤ n) (hn₂ : n ≤ N + 1)
    (hhalf : n ≤ 2 * N) (ht1 : 1 ≤ t) (hr : 0 < r) (hr₁ : r ≤ 1) (hη : 0 < η)
    (growth : 512 * t ^ 4 ≤ n) (hsl : 1 ≤ η * r * t) :
    t/Real.sqrt N ≤ η*r ∧ 1 ≤ η*r*Real.sqrt N ∧ Real.sqrt n ≤ (1+η)*Real.sqrt N := by
  have hs := Real.sqrt_pos.2 hp
  have htp : 0 < t := by linarith
  have hroot : 16*t^2 ≤ Real.sqrt N := by
    apply (sq_le_sq₀ (by positivity) hs.le).1
    nlinarith [Real.sq_sqrt hp.le]
  have small : t / Real.sqrt N ≤ η*r := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_left hroot (mul_nonneg hη.le hr.le),
      mul_le_mul_of_nonneg_right hsl htp.le]
  have herr : 1 ≤ η*r * Real.sqrt N :=
    (show 1 ≤ t by linarith).trans ((div_le_iff₀ hs).1 small)
  have hrn : Real.sqrt n ≤ (1+η)*Real.sqrt N := by
    have hbase : Real.sqrt n ≤ Real.sqrt N + 1 := by
      nlinarith [Real.sq_sqrt (hp.trans_le hn₁).le, Real.sq_sqrt hp.le, Real.sqrt_nonneg (n:ℝ)]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη.le hr₁) hs.le
    linarith only [hbase,hmul,herr]
  exact ⟨small,herr,hrn⟩

/-- Two independent half-degree Gaussian profiles control every single degree,
including odd degrees. The additive error is at most n⁻¹ᐟ² eventually. -/
theorem twoEndpointComparison_relative {a c ρ : ℝ} (ha : 0 < a) (hc : 0 < c) (hρ : 0 < ρ)
    (hρ' : ρ < 1) : ∀ᶠ n : ℕ in atTop,
      let r := c * Real.exp (-a * envelopeScale n)
      let P := mu.real {w | polyMax (coefficients w) n ≤ c * envelopeThreshold a n}
      let e := Real.exp (-(1/2:ℝ)*Real.log n)
      finiteGaussSmallBall (n/2) ((1-ρ)*r)^2 - e ≤ P ∧
        P ≤ finiteGaussSmallBall (n/2) ((1+ρ)*r)^2 + e := by
  let η := ρ/8
  have hη : 0 < η := by dsimp [η]; positivity
  have hρη : ρ = 8*η := by dsimp [η]; ring
  have hη' : η < 1/8 := by dsimp [η]; linarith
  obtain ⟨C,hC,mesh⟩ := continuum_endpoint_comparison hη
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (Real.tendsto_exp_div_pow_atTop 4).comp hl
  filter_upwards [radius_bounds ha hc, hl.eventually (comparison_error_budget C hC),
    hg.eventually_ge_atTop 512, hl.eventually_ge_atTop 128, eventually_ge_atTop 128,
    radius_bounds ha (mul_pos hη hc)]
    with n hrad budget growth ht hn hslack
  let m := n/2
  let N := m*2
  let t := Real.log n
  let r := c * Real.exp (-a*envelopeScale n)
  have hnp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hexp : Real.exp t = n := Real.exp_log hnp
  have ht' : 128 ≤ t := ht
  have ht1 : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  have hr : 0 < r := mul_pos hc (Real.exp_pos _)
  have hrt : 1 ≤ r*t := hrad.1
  have hNn : N ≤ n := by dsimp [N,m]; omega
  have hnN : n ≤ N+1 := by dsimp [N,m]; omega
  have hN : 0 < N := by omega
  have hn₁ : (N:ℝ) ≤ n := Nat.cast_le.2 hNn
  have hn₂ : (n:ℝ) ≤ N+1 := by exact_mod_cast hnN
  have hp : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hs := Real.sqrt_pos.2 hp
  have hsn : Real.sqrt (N:ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt hn₁
  have hhalf : (n:ℝ) ≤ 2*N := by exact_mod_cast (by omega : n ≤ 2*N)
  change 512 ≤ Real.exp t / t^4 at growth
  rw [hexp, le_div_iff₀ (pow_pos htp _)] at growth
  have hsl : 1 ≤ η*r*t := by simpa only [r,t,mul_assoc] using hslack.1
  obtain ⟨small,herr,hrn⟩ := rounding_bounds hp hn₁ hn₂ hhalf ht1 hr hrad.2 hη growth hsl
  have hdiff (w : Omega) : |polyMax (coefficients w) n - polyMax (coefficients w) N| ≤ 1 := by
    rcases (show n = N ∨ n = N+1 by omega) with h | h
    · simp [h]
    · rw [h]
      exact change_one_degree w N
  let T := 4*t^4
  let d := 1/(16*t^2)
  let M := ⌊T/d⌋₊ + 1
  let b := fun s : ℝ => (1+η)*s
  let E := fun s : ℝ => C*((2*M:ℝ)/s)^4 / N +
    2*(N+1)*(2*Real.exp (-t^2/2) + 2*Real.exp (-(b s)^2*T))
  let R := Measure.pi fun _ : Fin N => candidateRademacherLaw
  let G := Measure.pi fun _ : Fin N => gaussianReal 0 1
  let P := mu.real {w | polyMax (coefficients w) n ≤ c*envelopeThreshold a n}
  have mesh' (s : ℝ) (hp : 0 < s) :
      R.real (jointEndpointBox N s) ≤ G.real (jointEndpointBox N (b s+t*d)) + E s ∧
      G.real (jointEndpointBox N s) ≤ R.real (jointEndpointBox N (b s+t*d)) + E s :=
    mesh hN (T := T) (d := d) (by dsimp [T]; positivity) (by dsimp [d]; positivity) htp.le hp
  have error (s : ℝ) (h : r/2 ≤ s) :
      E s + (N:ℝ)*Real.exp (-t^2/2) ≤ Real.exp (-(1/2:ℝ)*t) :=
    budget N (by rwa [Real.exp_log hnp]) (by rwa [Real.exp_log hnp]) s (b s)
      (by nlinarith [mul_le_mul_of_nonneg_right h htp.le])
      (by dsimp [b]; nlinarith [mul_pos hη (by linarith : 0 < s)])
  have dsmall : t*d ≤ η*r := by
    dsimp [d]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hsl htp.le]
  have target : c * envelopeThreshold a n = r*Real.sqrt n := by
    dsimp [r,envelopeThreshold]; ring
  have H (s : ℝ) := gaussian_two_endpoint_comparison m s htp.le
  have hnrm : Real.sqrt (m*2:ℝ) = Real.sqrt (N:ℝ) := by simp [N]
  have hcount : 2*(m:ℝ) = (N:ℝ) := by simp [N, mul_comm]
  change finiteGaussSmallBall m ((1-ρ)*r)^2 - Real.exp (-(1/2:ℝ)*t) ≤ P ∧
    P ≤ finiteGaussSmallBall m ((1+ρ)*r)^2 + Real.exp (-(1/2:ℝ)*t)
  constructor
  · let s := (1-4*η)*r
    have hs' : 0 < s := mul_pos (by linarith only [hη,hη']) hr
    have hh := (H s).1
    change _ - _ ≤ G.real (jointEndpointBox N s) at hh
    rw [hnrm, hcount] at hh
    have pref : R.real (jointEndpointBox N (b s + t*d)) ≤ P := by
      rw [measure_jointEndpointBox_sign hN]
      apply measureReal_mono _ (measure_ne_top _ _)
      intro w hw
      change polyMax _ _ ≤ _ at hw ⊢
      have lower := (abs_le.1 (hdiff w)).2
      have hsize : b s + t*d ≤ (1-η)*r := by
        dsimp only [b,s]
        linarith only [dsmall,mul_nonneg (sq_nonneg η) hr.le, mul_pos hη hr]
      change polyMax _ _ ≤ c*envelopeThreshold a n
      rw [target]
      have hmul := mul_le_mul_of_nonneg_right hsize hs.le
      have hrr := mul_le_mul_of_nonneg_left hsn hr.le
      linarith only [lower,herr,hmul,hrr,hw]
    have mono := gaussian_ball_mono m (show (1-ρ)*r ≤ s-t/Real.sqrt N by
      rw [hρη]; dsimp only [s]; linarith only [small,mul_pos hη hr])
    have hslo : r/2 ≤ s := by
      dsimp only [s]; linarith only [mul_le_mul_of_nonneg_right hη'.le hr.le]
    linarith only [mono, (mesh' s hs').2, error s hslo, hh, pref]
  · let s := (1+2*η)*r
    have hs' : 0 < s := mul_pos (by linarith only [hη,hη']) hr
    have pref : P ≤ R.real (jointEndpointBox N s) := by
      rw [measure_jointEndpointBox_sign hN]
      apply measureReal_mono _ (measure_ne_top _ _)
      intro w hw
      change polyMax _ _ ≤ c*envelopeThreshold a n at hw
      rw [target] at hw
      change polyMax _ _ ≤ s*Real.sqrt N
      have lower := (abs_le.1 (hdiff w)).1
      have hrr := mul_le_mul_of_nonneg_left hrn hr.le
      dsimp only [s]
      linarith only [lower,herr,hrr,hw]
    have hh := (H (b s+t*d)).2
    change G.real (jointEndpointBox N _) ≤ _ at hh
    rw [hnrm, hcount] at hh
    have mono := gaussian_ball_mono m (show b s+t*d+t/Real.sqrt N ≤ (1+ρ)*r by
      have hx := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hη.le (by linarith : η ≤ 1)) hr.le
      rw [hρη]; dsimp only [b,s]; linarith only [hx,small,dsmall,mul_pos hη hr])
    have hslo : r/2 ≤ s := by dsimp only [s]; linarith only [hr, mul_pos hη hr]
    linarith only [mono, (mesh' s hs').1, error s hslo, hh, pref]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ThetaOneTransfer.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneTransfer.lean
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Set Erdos.Problem1144

namespace Erdos.Problem524

/-- The elementary critical scale for the constant-factor lower envelope. -/
noncomputable def elementaryLowerScale (n : ℕ) : ℝ := envelopeThreshold envelopeCritical n

private lemma quadratic_eventually {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ a*x^2+b*x+c := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((|b|+|c|)/a)]
    with x hx h
  have h' := (div_le_iff₀ ha).mp h
  nlinarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_right (neg_abs_le b) (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_left hx (abs_nonneg c), neg_abs_le c]

set_option maxHeartbeats 0 in
-- Both Gaussian expansions and the comparison error are normalized in this proof.
/-- Fixed multipliers on opposite sides of the critical radius buy a quadratic
gain of either sign, even after the relative comparison and its additive error. -/
theorem thetaOne_two_multipliers (h : FiniteGaussSmallBallThetaOne) :
    ∃ lo hi γ : ℝ, 0 < lo ∧ lo < hi ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      let x := envelopeCritical * envelopeScale n
      mu.real {w | polyMax (coefficients w) n ≤ lo * elementaryLowerScale n} ≤
        (Real.log n)⁻¹ * Real.exp (-γ*x^2) ∧
      (Real.log n)⁻¹ * Real.exp (γ*x^2) ≤
        mu.real {w | polyMax (coefficients w) n ≤ hi * elementaryLowerScale n} := by
  obtain ⟨K,U,C,hK,_,hC,hu⟩ := h.upper
  obtain ⟨J,V,D,hJ,_,hD,hv⟩ := h.lower
  let a := 2/(3*Real.pi^2)
  have ha : 0 < a := by dsimp [a]; positivity
  let B := (K+J+3)/(3*a) + 3
  have hB : 0 < B := by dsimp [B]; positivity
  have eqB : 3*a*B = K+J+3+9*a := by dsimp [B]; field_simp; ring
  let lo := Real.exp (-B)/(1+1/2:ℝ)
  let hi := Real.exp B/(1-1/2:ℝ)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : 0 < hi := by dsimp [hi]; positivity
  refine ⟨lo,hi,1,hlo,?_,zero_lt_one,?_⟩
  · dsimp [lo,hi]
    norm_num
    linarith only [Real.exp_pos (-B), Real.exp_lt_exp.mpr (by linarith : -B < B)]
  let x := fun n => envelopeCritical * envelopeScale n
  have hx : Tendsto x atTop atTop := envelopeScale_grows.const_mul_atTop envelopeCritical_pos
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have q₁ := hx.eventually (quadratic_eventually (show 0 < 6*a*B-2*K-2 by linarith)
    (6*a*B^2-4*K*B) (2*a*B^3-2*K*B^2))
  have q₂ := hx.eventually (quadratic_eventually (show 0 < 6*a*B-2*J-2 by linarith)
    (-6*a*B^2+4*J*B) (2*a*B^3-2*J*B^2))
  have error := ((Real.tendsto_exp_div_pow_atTop 1).comp (Real.tendsto_log_atTop.comp hlog)
    ).eventually_ge_atTop (2+2/a)
  filter_upwards [q₁,q₂,error,hx.eventually_ge_atTop (max (U-B) (V+B)),
    hx.eventually_ge_atTop 1, hlog.eventually_gt_atTop 1,
    halfDegree_budget 6 envelopeCritical (-B) C envelopeCritical_pos hC,
    halfDegree_budget 6 envelopeCritical B D envelopeCritical_pos hD,
    twoEndpointComparison_relative envelopeCritical_pos hlo (ρ := 1/2) (by norm_num) (by norm_num),
    twoEndpointComparison_relative envelopeCritical_pos hhi (ρ := 1/2) (by norm_num) (by norm_num)]
    with n hq₁ hq₂ he hn hx₁ hl hb₁ hb₂ hc₁ hc₂
  let y := Real.log (Real.log n)
  have hy : 0 < y := Real.log_pos hl
  have hl' : 0 < Real.log n := by linarith
  have cube : 2*a*(x n)^3 = y := by
    dsimp [x,y]
    rw [mul_pow, ← mul_assoc, envelopeScale_cube hy.le]
    have hh := envelopeExponent_critical
    unfold envelopeExponent at hh
    rw [show 2*a*envelopeCritical^3 = 4*envelopeCritical^3/(3*Real.pi^2) by dsimp [a]; ring,
      hh, one_mul]
  change 2+2/a ≤ Real.exp y / y^1 at he
  rw [pow_one, Real.exp_log hl', le_div_iff₀ hy] at he
  have hsq : (x n)^2 ≤ (x n)^3 := by nlinarith [mul_le_mul_of_nonneg_left hx₁ (sq_nonneg (x n))]
  have err : Real.exp (-(1/2:ℝ)*Real.log n) ≤ Real.exp (-y-2*(x n)^2) := by
    apply Real.exp_le_exp.mpr
    have hh : (2/a)*y = 4*(x n)^3 := by rw [← cube]; field_simp; ring
    rw [add_mul, hh] at he
    linarith
  have r₁ : (1+1/2:ℝ)*(lo*Real.exp (-envelopeCritical*envelopeScale n)) =
      Real.exp (-(x n+B)) := by
    rw [show -(x n+B) = -B + (-envelopeCritical*envelopeScale n) by dsimp [x]; ring, Real.exp_add]
    dsimp [lo]; ring
  have r₂ : (1-1/2:ℝ)*(hi*Real.exp (-envelopeCritical*envelopeScale n)) =
      Real.exp (-(x n-B)) := by
    rw [show -(x n-B) = B + (-envelopeCritical*envelopeScale n) by dsimp [x]; ring, Real.exp_add]
    dsimp [hi]; ring
  have u := hu (n/2) (x n+B) (by linarith [le_max_left (U-B) (V+B)]) (by simpa [x] using hb₁)
  have v := hv (n/2) (x n-B) (by linarith [le_max_right (U-B) (V+B)]) hb₂
  have eu := pow_le_pow_left₀ (show 0 ≤ finiteGaussSmallBall _ _ from measureReal_nonneg) u 2
  have ev := pow_le_pow_left₀ (Real.exp_pos _).le v 2
  rw [← Real.exp_nat_mul] at eu ev
  change _ ≤ Real.exp ((2:ℕ)*(-a*(x n+B)^3+K*(x n+B)^2)) at eu
  change Real.exp ((2:ℕ)*(-a*(x n-B)^3-J*(x n-B)^2)) ≤ _ at ev
  push_cast at eu ev
  have upper := eu.trans (Real.exp_le_exp.mpr (show _ ≤ -y-2*(x n)^2 by
    linarith only [cube,hq₁]))
  have lower := (Real.exp_le_exp.mpr (show -y+2*(x n)^2 ≤ _ by
    linarith only [cube,hq₂])).trans ev
  have two : 2 ≤ Real.exp ((x n)^2) := by
    nlinarith only [hx₁, sq_nonneg (x n-1), Real.add_one_le_exp ((x n)^2)]
  have E (z : ℝ) : 2*Real.exp z ≤ Real.exp (z+(x n)^2) := by
    rw [Real.exp_add, mul_comm]; exact mul_le_mul_of_nonneg_left two (Real.exp_pos _).le
  have inv : (Real.log n)⁻¹ = Real.exp (-y) := by rw [Real.exp_neg, Real.exp_log hl']
  have t₁ := hc₁.2
  have t₂ := hc₂.1
  rw [r₁] at t₁
  rw [r₂] at t₂
  change _ ≤ (Real.log n)⁻¹ * Real.exp (-1*(x n)^2) ∧
    (Real.log n)⁻¹ * Real.exp (1*(x n)^2) ≤ _
  rw [inv, ← Real.exp_add, ← Real.exp_add]
  constructor
  · have hh := E (-y-2*(x n)^2)
    rw [show -y-2*(x n)^2+(x n)^2 = -y + -1*(x n)^2 by ring] at hh
    exact t₁.trans (by linarith only [upper,err,hh])
  · have hh := E (-y+(x n)^2)
    have hsmall := err.trans (Real.exp_le_exp.mpr (show -y-2*(x n)^2 ≤ -y+(x n)^2 by
      linarith only [sq_nonneg (x n)]))
    rw [show -y+(x n)^2+(x n)^2 = -y+2*(x n)^2 by ring] at hh
    simpa only [one_mul] using (show Real.exp (-y+(x n)^2) ≤ _ by
      apply le_trans _ t₂; linarith only [lower,hh,hsmall])

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ReflectionMaximal.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ReflectionMaximal.lean
-/

section

open _root_.MeasureTheory _root_.Set
open scoped _root_.Function

namespace Erdos.Problem524

/-- First-crossing reflection bound for partial sums. Each reflection preserves
the law and fixes the past through its crossing time. -/
theorem maximal_of_reflections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : ℕ → Ω → ℝ) (hS : ∀ j, Measurable (S j)) (n : ℕ) (u : ℝ)
    (hflip : ∀ k ≤ n, ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧
      (∀ w, ∀ {j}, j ≤ k → S j (f w) = S j w) ∧ (∀ w, S n (f w) + S n w = 2 * S k w)) :
    μ.real {w | ∃ k ≤ n, u ≤ |S k w|} ≤ 2 * μ.real {w | u ≤ |S n w|} := by
  classical
  let H := fun k => {w | u ≤ |S k w|}
  let E := fun k => H k ∩ (⋃ j ∈ Finset.range k, H j)ᶜ
  let F := fun k => E k ∩ H n
  have hm k : MeasurableSet (H k) := measurableSet_le measurable_const
    (hS k).abs
  have hf k : MeasurableSet (F k) := ((hm k).inter
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j).compl).inter (hm n)
  have hfirst {k : ℕ} {w : Ω} : w ∈ E k ↔ w ∈ H k ∧ ∀ j < k, w ∉ H j := by
    simp [E]
  have disj : Pairwise (Disjoint on F) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro w hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hfirst.1 hj.1).2 i h (hfirst.1 hi.1).1
    · exact (hfirst.1 hi.1).2 j h (hfirst.1 hj.1).1
  have refl (k : ℕ) (hk : k ≤ n) : μ.real (E k) ≤ 2 * μ.real (F k) := by
    obtain ⟨f, mp, keep, flip⟩ := hflip k hk
    have sub : E k ⊆ F k ∪ f ⁻¹' F k := by
      intro w hw
      by_cases hw' : w ∈ H n
      · exact Or.inl ⟨hw, hw'⟩
      right
      constructor
      · apply hfirst.2
        obtain ⟨hc, he⟩ := hfirst.1 hw
        refine ⟨?_, fun j hj => ?_⟩
        · change u ≤ |S k (f w)|
          rwa [keep w le_rfl]
        · change ¬ u ≤ |S j (f w)|
          rw [keep w hj.le]
          exact he j hj
      · change u ≤ |S n (f w)|
        have ht := abs_add_le (S n (f w)) (S n w)
        rw [flip, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
        have hc : u ≤ |S k w| := (hfirst.1 hw).1
        change ¬ u ≤ |S n w| at hw'
        linarith
    have mp := mp.measure_preimage
      (hf k).nullMeasurableSet
    have he : μ.real (f ⁻¹' F k) = μ.real (F k) := congrArg ENNReal.toReal mp
    exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (by rw [he, two_mul]))
  let J := Finset.range (n + 1)
  have cover : {w | ∃ k ≤ n, w ∈ H k} ⊆ ⋃ k ∈ J, E k := by
    rintro w ⟨k, hk, hw⟩
    have ex : ∃ j, w ∈ H j := ⟨k, hw⟩
    exact mem_iUnion₂.2 ⟨Nat.find ex, Finset.mem_range.2 (by
      have := Nat.find_min' ex hw
      omega), hfirst.2 ⟨Nat.find_spec ex, fun _ => Nat.find_min ex⟩⟩
  calc
    _ ≤ μ.real (⋃ k ∈ J, E k) := measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ J, μ.real (E k) := measureReal_biUnion_finset_le ..
    _ ≤ ∑ k ∈ J, 2 * μ.real (F k) := Finset.sum_le_sum fun k hk =>
      refl k (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
    _ = 2 * μ.real (⋃ k ∈ J, F k) := by
      rw [← Finset.mul_sum, measureReal_biUnion_finset (fun _ _ _ _ h => disj h)
        (fun k _ => hf k) (fun _ _ => measure_ne_top _ _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right))
      (by norm_num)

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/MaximalIncrements.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/MaximalIncrements.lean
-/

section

open _root_.MeasureTheory _root_.Filter _root_.ProbabilityTheory _root_.Set Erdos.Problem1144
namespace Erdos.Problem524

/-- Lévy's reflection inequality for deterministic, possibly unequal sign weights.
The first crossing index is unchanged by flipping all later signs. -/
theorem weighted_walk_maximal (a : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    mu.real {w | ∃ k ≤ n, u ≤ |epsLinearForm (Finset.range k) a w|} ≤
      2 * mu.real {w | u ≤ |epsLinearForm (Finset.range n) a w|} := by
  classical
  let S := fun k => epsLinearForm (Finset.range k) a
  apply maximal_of_reflections mu S (fun _ => measurable_epsLinearForm ..)
  intro k hk
  let f := flipMask (fun j => decide (k ≤ j))
  have keep (w : Omega) {j : ℕ} (hj : j ≤ k) : S j (f w) = S j w := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : ¬ k ≤ i := not_le.mpr ((Finset.mem_range.1 hi).trans_le hj)
    simp [f, eps, flipMask, h]
  have flip (w : Omega) : S n (f w) + S n w = 2*S k w := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold S epsLinearForm
    rw [Finset.sum_range_add, Finset.sum_range_add]
    have hp := keep w (j := k) le_rfl
    change (∑ i ∈ Finset.range k, a i * eps (f w) i) = _ at hp
    rw [hp]
    have ht : ∀ j, eps (f w) (k+j) = -eps w (k+j) := by
      intro j
      cases h : w (k+j) <;> simp [f, flipMask, eps, h]
    simp_rw [ht, mul_neg, Finset.sum_neg_distrib]
    dsimp [S, epsLinearForm]
    ring
  exact ⟨f, measurePreserving_flipMask _, keep, flip⟩

/-- A dimension-free maximal Hoeffding bound, with no union factor for prefix length. -/
theorem weighted_walk_maximal_tail (a : ℕ → ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {w | ∃ k ≤ n, u ≤ |epsLinearForm (Finset.range k) a w|} ≤
      4 * Real.exp (-u^2 / (2 * ∑ i ∈ Finset.range n, a i ^ 2)) := by
  let s := Finset.range n
  have eqn : {w | u ≤ |epsLinearForm s a w|} =
      {w | u ≤ epsLinearForm s a w} ∪ {w | u ≤ ∑ i ∈ s, -(a i)*eps w i} := by
    ext w
    simp only [neg_mul, Finset.sum_neg_distrib, mem_ofPred_eq, mem_union, epsLinearForm]
    exact le_abs
  have h := weighted_walk_maximal a n u
  change _ ≤ 2*mu.real {w | u ≤ |epsLinearForm s a w|} at h
  rw [eqn] at h
  apply h.trans
  linarith [measureReal_union_le (μ := mu) {w | u ≤ epsLinearForm s a w}
    {w | u ≤ ∑ i ∈ s, -(a i)*eps w i}, measure_epsLinearForm_ge_le s a hu,
    measure_weighted_eps_neg_sum_ge_le s a hu]

/-- Exponential maximal control on a whole window of degrees with an arbitrary
starting index. Both endpoints and every spatial test point are covered. -/
theorem poly_increment_window_tail (m n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {w | ∃ h ≤ n, ∃ x ∈ Icc (-1:ℝ) 1,
      u < |poly (coefficients w) (m+h) x - poly (coefficients w) m x|} ≤
      8 * Real.exp (-u^2/(2*n)) := by
  let shift := fun (w : Omega) (i : ℕ) => w (m+i)
  have hm (i : ℕ) : Measurable (fun w : Omega => shift w i) := measurable_pi_apply _
  have law : MeasurePreserving shift mu mu := by
    refine ⟨Measurable.of_eval hm, ?_⟩
    have hi := iIndepFun_coordinates.precomp (g := fun i => m+i) (fun _ _ => Nat.add_left_cancel)
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hi]
    change Measure.infinitePi (fun i => mu.map (fun w => w (m+i))) = _
    simp_rw [map_eval_mu]
    rfl
  let H := fun a : ℕ → ℝ => {w | ∃ k ≤ n, u ≤ |epsLinearForm (Finset.range k) a w|}
  let a := fun j : ℕ => (-1:ℝ)^(j+1)
  have hmeas (b : ℕ → ℝ) : MeasurableSet (H b) := by
    simp only [H, ofPred_exists]
    exact .iUnion fun k => (MeasurableSet.const _).inter
      (measurableSet_le measurable_const (measurable_epsLinearForm ..).abs)
  let U := H (fun _ => 1) ∪ H a
  have sub : {w | ∃ h ≤ n, ∃ x ∈ Icc (-1:ℝ) 1,
      u < |poly (coefficients w) (m+h) x - poly (coefficients w) m x|} ⊆ shift ⁻¹' U := by
    rintro w ⟨h,hn,x,hx,hlarge⟩
    by_contra! he
    have he' : shift w ∉ H (fun _ => 1) ∪ H a := he
    have bounds (k : ℕ) (hk : k ≤ h) :
        |partialSum (fun j => coefficients w (m+j)) k| ≤ u ∧
        |alternatingPartialSum (fun j => coefficients w (m+j)) k| ≤ u := by
      have h₁ : |epsLinearForm (Finset.range k) (fun _ => 1) (shift w)| < u :=
        lt_of_not_ge fun hh => he' (Or.inl ⟨k,hk.trans hn,hh⟩)
      have h₂ : |epsLinearForm (Finset.range k) a (shift w)| < u :=
        lt_of_not_ge fun hh => he' (Or.inr ⟨k,hk.trans hn,hh⟩)
      simpa [partialSum, alternatingPartialSum, coefficients, ← Nat.add_assoc,
        epsLinearForm, shift, eps, a] using And.intro h₁.le h₂.le
    rw [poly_add_block, add_sub_cancel_left, abs_mul, abs_pow] at hlarge
    apply hlarge.not_ge
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))).trans
      (abs_poly_le_of_two_partial_bounds _ h hx.1 hx.2 (fun k hk => (bounds k hk).1)
        (fun k hk => (bounds k hk).2))
  have hp : mu.real (shift ⁻¹' U) = mu.real U := congrArg ENNReal.toReal
    (law.measure_preimage ((hmeas _).union (hmeas a)).nullMeasurableSet)
  have hsign : ∀ j, a j ^ 2 = 1 := fun j => by
    dsimp [a]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have h₁ := weighted_walk_maximal_tail (fun _ => 1) n hu
  have h₂ := weighted_walk_maximal_tail a n hu
  simp only [hsign, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h₁ h₂
  calc
    _ ≤ mu.real (shift ⁻¹' U) := measureReal_mono sub
    _ = mu.real U := hp
    _ ≤ mu.real (H (fun _ => 1)) + mu.real (H a) := measureReal_union_le ..
    _ ≤ _ := by dsimp [H]; linarith

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/DenseBlocks.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/DenseBlocks.lean
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Set Erdos.Problem1144
open scoped _root_.ENNReal

namespace Erdos.Problem524

theorem envelopeScale_mono_of_log {m n : ℕ} (hm : 1 ≤ Real.log m) (hmn : m ≤ n) :
    envelopeScale m ≤ envelopeScale n := by
  have hp : 0 < (m:ℝ) := by
    by_contra! h
    have : m = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    norm_num [this] at hm
  apply Real.rpow_le_rpow (Real.log_nonneg hm) _ (by norm_num)
  exact Real.log_le_log (by linarith) (Real.log_le_log hp (Nat.cast_le.2 hmn))

/-- A separated logarithmic radius dominates every negative power of log n. -/
theorem log_power_le_radius (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^(-δ) ≤ Real.exp (-a*envelopeScale n) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_gt_atTop 1, envelopeScale_grows.eventually_ge_atTop 1,
    envelopeScale_grows.eventually_ge_atTop (a/δ)] with n hn h₁ h₂
  have hcube : envelopeScale n ^ 3 = Real.log (Real.log n) := by
    unfold envelopeScale
    rw [← Real.rpow_mul_natCast (Real.log_nonneg hn.le)]
    norm_num
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp, ← hcube]
  have hs : 0 ≤ envelopeScale n := by linarith
  have A := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).1 h₂) hs
  nlinarith [mul_nonneg (mul_nonneg hδ.le (sq_nonneg (envelopeScale n))) (sub_nonneg.2 h₁)]

theorem dense_window_union {N H J : ℕ} (hH : 0 < H) (hcover : N ≤ J * H)
    {b v : ℕ → ℝ} {u p : ℝ} (hu : 0 ≤ u)
    (hm : ∀ i < J, ∀ n, N + i * H ≤ n → n < 2 * N →
      b n + u ≤ v (N + i * H))
    (hpoint : ∀ i < J, mu.real {w | polyMax (coefficients w) (N + i * H) ≤
      v (N + i * H)} ≤ p) :
    mu.real {w | ∃ n : ℕ, N ≤ n ∧ n < 2 * N ∧ polyMax (coefficients w) n < b n} ≤
      J*(p+8*Real.exp (-u^2/(2*H))) := by
  let Z := fun m => {w | polyMax (coefficients w) m ≤ v m}
  let E := fun m => {w | ∃ h ≤ H, ∃ x ∈ Icc (-1:ℝ) 1,
    u < |poly (coefficients w) (m+h) x - poly (coefficients w) m x|}
  let B := fun i => Z (N + i * H) ∪ E (N + i * H)
  apply (measureReal_mono (s₂ := ⋃ i ∈ Finset.range J, B i) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le ..).trans ?_)
  · rintro w ⟨n,hn,hn',hw⟩
    let i := (n-N)/H
    let m := N + i * H
    let h := (n-N)%H
    have hi : i < J := (Nat.div_lt_iff_lt_mul hH).2 (by omega)
    have he : m+h = n := by
      dsimp [m,i,h]
      have := Nat.mod_add_div (n-N) H
      rw [Nat.mul_comm H] at this
      omega
    refine mem_iUnion₂.2 ⟨i,Finset.mem_range.2 hi,?_⟩
    apply or_iff_not_imp_right.2
    intro hgood
    apply (polyMax_le_iff ..).2
    intro x hx
    have inc : |poly (coefficients w) m x - poly (coefficients w) n x| ≤ u := by
      rw [abs_sub_comm, ← he]
      exact le_of_not_gt fun hh => hgood ⟨h,(Nat.mod_lt _ hH).le,x,hx,hh⟩
    exact ((sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans inc)).trans
      (by linarith [abs_poly_le_polyMax (coefficients w) n hx,
        hm i hi n (show m ≤ n by omega) hn']))
  · calc
      _ ≤ ∑ _i ∈ Finset.range J, (p+8*Real.exp (-u^2/(2*H))) :=
        Finset.sum_le_sum fun i hi => (measureReal_union_le ..).trans
          (add_le_add (hpoint i (Finset.mem_range.1 hi)) (poly_increment_window_tail _ H hu))
      _ = _ := by simp; ring

/-- Finite real measure sums can be checked by ordinary summability of their real values. -/
theorem tsum_measure_ne_top_of_summable_real (E : ℕ → Set Omega)
    (hs : Summable fun j => mu.real (E j)) : (∑' j, mu (E j)) ≠ ∞ := by
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hs.tsum_ofReal_ne_top

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/SparseBlocks.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/SparseBlocks.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter _root_.Set Erdos.Problem1144
namespace Erdos.Problem524

theorem prefix_tail (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mu.real {w | u < polyMax (coefficients w) n} ≤ 8 * Real.exp (-u^2/(2*n)) := by
  apply (measureReal_mono _ (measure_ne_top _ _)).trans (poly_increment_window_tail 0 n hu)
  intro w hw
  have h := mt ((polyMax_le_iff _ _ _).2) (not_le_of_gt hw)
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨n,le_rfl,x,hx,by simpa [poly_zero] using hx'⟩

/-- Doubling a large degree changes the cube-root log-log scale by at most one. -/
theorem scale_le_add_one {m n : ℕ} (hm : 1 ≤ Real.log m) (hmn : m ≤ n)
    (hn : n ≤ 2 * m) : envelopeScale n ≤ envelopeScale m + 1 := by
  have hp : 0 < (m:ℝ) := by
    by_contra! h
    have : m = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    norm_num [this] at hm
  have hl : 1 ≤ Real.log n := hm.trans (Real.log_le_log hp (Nat.cast_le.2 hmn))
  have cube (k : ℕ) (hk : 1 ≤ Real.log k) : envelopeScale k ^ 3 = Real.log (Real.log k) := by
    unfold envelopeScale
    rw [← Real.rpow_mul_natCast (Real.log_nonneg hk)]
    norm_num
  have H := Real.log_le_log ((by linarith) : 0 < Real.log n)
    (show Real.log n ≤ 2*Real.log m by
      have H := Real.log_le_log (hp.trans_le (Nat.cast_le.2 hmn)) (Nat.cast_le.2 hn)
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hp.ne'] at H
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  rw [Real.log_mul (by norm_num) (by linarith)] at H
  have hpos : 0 ≤ envelopeScale m := Real.rpow_nonneg (Real.log_nonneg hm) _
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  nlinarith [cube n hl, cube m hm, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    sq_nonneg (envelopeScale m)]

theorem threshold_half_le {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 1 ≤ Real.log m)
    (hmn : m ≤ n) (hn : n ≤ 2 * m) :
    (Real.exp (-a)/2) * envelopeThreshold a m ≤ envelopeThreshold a n / 2 := by
  have he := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (scale_le_add_one hm hmn hn)
    (neg_nonpos.2 ha.le))
  rw [mul_add, mul_one, Real.exp_add] at he
  unfold envelopeThreshold
  nlinarith [mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.2 hmn)) he (by positivity)
    (Real.sqrt_nonneg _)]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ThetaOneDense.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneDense.lean
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Set Erdos.Problem1144
open scoped _root_.ENNReal

namespace Erdos.Problem524

private theorem logSeries : Summable (fun k : ℕ => 1/((k:ℝ)*(Real.log k)^2)) := by
  have L := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply summable_condensed_iff_of_eventually_nonneg
    (Eventually.of_forall (fun k => by positivity)) _ |>.mp
  · apply ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left ((Real.log 2)^2)⁻¹).congr
    intro k
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_pow]
    field_simp
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have h : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have h' : (k:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by push_cast; linarith
    have hp := Real.log_pos h
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul h'
      (pow_le_pow_left₀ hp.le (Real.log_le_log (by linarith) h') 2) (by positivity) (by positivity))

private theorem mesh_rounding {N : ℕ} {q : ℝ} (hq : 1 ≤ q) (hn : q ≤ N) :
    let H := ⌈(N:ℝ)/q⌉₊
    let J := ⌈q⌉₊
    0 < H ∧ N ≤ J*H ∧ (J:ℝ) ≤ 2*q ∧ (H:ℝ)*q ≤ 2*N := by
  have hq' : 0 < q := by linarith
  let H := ⌈(N:ℝ)/q⌉₊
  let J := ⌈q⌉₊
  have h₁ : (N:ℝ) ≤ H*q := (div_le_iff₀ hq').1 (Nat.le_ceil _)
  have h₂ := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg N) hq'.le)
  change (H:ℝ) < (N:ℝ)/q+1 at h₂
  refine ⟨Nat.cast_pos.1 ((div_pos (hq'.trans_le hn) hq').trans_le (Nat.le_ceil _)), ?_, ?_, ?_⟩
  · have hh : (N:ℝ) ≤ (J:ℝ)*H := h₁.trans (by
      simpa only [mul_comm] using
        (mul_le_mul_of_nonneg_left (Nat.le_ceil q) (Nat.cast_nonneg H (α := ℝ))))
    exact_mod_cast hh
  · linarith [Nat.ceil_lt_add_one hq'.le]
  · nlinarith only [hn, (le_div_iff₀ hq').1 (show (H:ℝ)-1 ≤ N/q by linarith)]

private theorem dense_real_budget {a c g : ℝ} (ha : 0 < a) (hc : 0 < c) (hg : 0 < g) :
    ∀ᶠ s : ℝ in atTop,
      let D := 2*a+1
      D*s ≤ s^3 ∧ g*s^2 ≤ s^3 ∧
      12*s^3 ≤ c^2*Real.exp s ∧
      4*s^6 * Real.exp (D*s-g*s^2) ≤ 1 := by
  let D := 2*a+1
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop D, eventually_ge_atTop g,
    eventually_ge_atTop ((D+1)/g), (Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop (12/c^2),
    (Real.tendsto_exp_div_pow_atTop 6).eventually_ge_atTop 4] with s hs hD hsg hgs h₃ h₆
  have hp : 0 < s := by linarith
  have hsq : s^2 ≤ s^3 := by nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg s)]
  refine ⟨(mul_le_mul_of_nonneg_right hD hp.le).trans (by nlinarith only [hsq]), ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hsg (sq_nonneg s)]
  · change 12/c^2 ≤ Real.exp s/s^3 at h₃
    exact (div_le_iff₀ (sq_pos_of_pos hc)).1 (by
      rw [mul_div_right_comm]
      simpa [mul_comm] using (le_div_iff₀ (pow_pos hp 3)).1 h₃) |>.trans_eq (mul_comm ..)
  · have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).1 hgs) hp.le
    have he : Real.exp (D*s-g*s^2) ≤ (Real.exp s)⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith only [h])
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*s^6)).trans
    rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (le_div_iff₀ (pow_pos hp 6)).1 h₆

set_option maxHeartbeats 0 in
-- The mesh geometry, increment estimate and series comparison share the rounded mesh.
/-- Critical dyadic block failures have finite total measure. -/
theorem thetaOne_dense {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (law : ∀ᶠ n : ℕ in atTop,
      mu.real {w | polyMax (coefficients w) n ≤ c * elementaryLowerScale n} ≤
        (Real.log n)⁻¹ * Real.exp (-γ * (envelopeCritical * envelopeScale n) ^ 2)) :
    (∑' k : ℕ, mu {w | ∃ n : ℕ, 2^k ≤ n ∧ n < 2^(k+1) ∧
      polyMax (coefficients w) n < (c / 3) * elementaryLowerScale n}) ≠ ∞ := by
  let a := envelopeCritical
  let g := γ*a^2
  -- The extra a² in the increment exponent makes u / elementaryLowerScale N tend to zero.
  let E := a+a^2
  let D := 2*E+1
  let d := c/3*Real.exp (-a)
  let L := Real.log 2
  have ha : 0 < a := envelopeCritical_pos
  have hE : 0 < E := by dsimp [E]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hL : 0 < L := Real.log_pos (by norm_num)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (law.and (hlog.eventually_ge_atTop 1))
  apply tsum_measure_ne_top_of_summable_real
  apply (logSeries.mul_left (18/L)).of_norm_bounded_eventually_nat
  filter_upwards [ht.eventually_ge_atTop K, (envelopeScale_grows.comp ht).eventually
    (dense_real_budget hE hd hg), (envelopeScale_grows.comp ht).eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (-2*Real.log L), eventually_ge_atTop 2] with k hk hbud hs hll hk₂
  let N := 2^k
  let s := envelopeScale N
  let q := Real.exp (D*s)
  let H := ⌈(N:ℝ)/q⌉₊
  let J := ⌈q⌉₊
  let u := d*Real.sqrt N*Real.exp (-E*s)
  have hN : 0 < N := pow_pos (by decide) _
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hk' : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlk := Real.log_pos hk'
  change K ≤ N at hk
  change 1 ≤ s at hs
  change D*s ≤ s^3 ∧ g*s^2 ≤ s^3 ∧ 12*s^3 ≤ d^2*Real.exp s ∧ _ at hbud
  have hlN : Real.log N = (k:ℝ)*L := by simp [N,L,Real.log_pow]
  change -2*Real.log L ≤ Real.log k at hll
  have hl : 1 ≤ Real.log N := (hK N hk).2
  have cub : s^3 = Real.log (Real.log N) := envelopeScale_cube (Real.log_nonneg hl)
  have hex : Real.exp (s^3) = Real.log N := by rw [cub, Real.exp_log (by linarith)]
  have hq : 1 ≤ q := Real.one_le_exp (mul_nonneg (by dsimp [D]; positivity) (by linarith))
  have hqN : q ≤ N := (Real.exp_le_exp.mpr hbud.1).trans (hex.le.trans
    (by linarith [Real.log_le_sub_one_of_pos hN']))
  obtain ⟨hH,hcover,hJ,hsize⟩ := mesh_rounding hq hqN
  let p := Real.exp (-s^3-g*s^2)
  have hp : p = (Real.log N)⁻¹ * Real.exp (-g*s^2) := by
    dsimp only [p]
    rw [← hex, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have point (i : ℕ) : mu.real {w | polyMax (coefficients w) (N+i*H) ≤
      c*elementaryLowerScale (N+i*H)} ≤ p := by
    let m := N+i*H
    have hm : N ≤ m := Nat.le_add_right ..
    apply ((hK m (hk.trans hm)).1).trans
    rw [hp]
    apply mul_le_mul (inv_anti₀ (by linarith) (Real.log_le_log hN' (Nat.cast_le.2 hm))) _
      (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.2
    have Hs := pow_le_pow_left₀ (by linarith : 0 ≤ s) (envelopeScale_mono_of_log hl hm) 2
    dsimp only [g,a]
    nlinarith only [mul_le_mul_of_nonneg_left Hs hg.le]
  have uniform (i n : ℕ) (hmn : N+i*H ≤ n) (hn : n < 2*N) :
      c/3*elementaryLowerScale n+u ≤ c*elementaryLowerScale (N+i*H) := by
    let m := N+i*H
    have hm : N ≤ m := Nat.le_add_right ..
    have hlm := (hK m (hk.trans hm)).2
    have hsm := scale_le_add_one hl hm (hmn.trans hn.le)
    have hsn := envelopeScale_mono_of_log hlm hmn
    have hrad := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hsn (neg_nonpos.mpr ha.le))
    have hrad' := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hsm (neg_nonpos.mpr ha.le))
    rw [mul_add, mul_one, Real.exp_add] at hrad'
    have h₁ := Real.sqrt_le_sqrt (Nat.cast_le.2 hm : (N:ℝ) ≤ m)
    have h₂ : Real.sqrt (n:ℝ) ≤ 2*Real.sqrt (m:ℝ) := by
      have hle : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show n ≤ 2*m by omega)
      nlinarith only [hle, Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt (Nat.cast_nonneg m),
        Real.sqrt_nonneg (m:ℝ), Real.sqrt_nonneg (n:ℝ)]
    have e₁ := mul_le_mul h₁ hrad' (by positivity) (Real.sqrt_nonneg _)
    have e₂ := mul_le_mul h₂ hrad (by positivity) (by positivity)
    have hsmall : Real.exp (-E*s) ≤ Real.exp (-a*s) := Real.exp_le_exp.2 (by
      dsimp only [E]; nlinarith only [mul_nonneg (sq_nonneg a) (by linarith only [hs] : 0 ≤ s)])
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall
      (by positivity : 0 ≤ d*Real.sqrt N)))
    change c/3*(Real.sqrt n*_) + d*Real.sqrt N*Real.exp (-a*s) ≤ c*(Real.sqrt m*_)
    dsimp only [d]
    linarith only [mul_le_mul_of_nonneg_left e₁ hc.le, mul_le_mul_of_nonneg_left e₂ hc.le]
  -- Even after counting the mesh, the increment contribution is O(k⁻²).
  have tail : Real.exp (-u^2/(2*H)) ≤ Real.exp (-3*s^3) := by
    have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
    have heq : q*(Real.exp (-E*s))^2 = Real.exp s := by
      dsimp only [q,D]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h₁ := mul_le_mul_of_nonneg_right hsize (show 0 ≤ d^2*(Real.exp (-E*s))^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hbud.2.2.1 hH'.le
    rw [← heq] at h₂
    apply Real.exp_le_exp.2
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*H)).2
    dsimp only [u]; rw [mul_pow,mul_pow,Real.sq_sqrt hN'.le]
    linarith only [h₁,h₂]
  have inc : Real.exp (-u^2/(2*H)) ≤ p := by
    apply tail.trans (Real.exp_le_exp.2 _)
    linarith only [hbud.2.1, pow_nonneg (by linarith only [hs] : 0 ≤ s) 3]
  have prob := dense_window_union hH hcover (b := fun n => c/3*elementaryLowerScale n)
    (v := fun m => c*elementaryLowerScale m) (u := u) (by dsimp [u]; positivity)
    (fun i _ => uniform i) (fun i _ => point i)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  simp only [pow_succ,mul_comm (2^k) 2]
  apply prob.trans
  have total := mul_le_mul hJ (show p+8*Real.exp (-u^2/(2*H)) ≤ 9*p by linarith only [inc])
    (by dsimp [p]; positivity) (by positivity)
  apply total.trans
  have hlogk : Real.log k ≤ 2*s^3 := by
    rw [cub,hlN,Real.log_mul (by linarith) hL.ne']; linarith only [hll]
  have hl2 : (Real.log k)^2 ≤ 4*s^6 := by
    nlinarith only [pow_le_pow_left₀ hlk.le hlogk 2]
  have hgain := (mul_le_mul_of_nonneg_right hl2 (Real.exp_pos (D*s-g*s^2)).le).trans hbud.2.2.2
  rw [hp,hlN]
  dsimp only [q]
  rw [show 2*Real.exp (D*s)*(9*((k*L)⁻¹*Real.exp (-g*s^2))) =
    18*Real.exp (D*s-g*s^2)/((k:ℝ)*L) by rw [sub_eq_add_neg,Real.exp_add,neg_mul]; ring]
  generalize Real.exp (D*s-g*s^2) = z at hgain ⊢
  field_simp [show (0:ℝ)<k by linarith, hL,hlk]
  nlinarith only [hgain]

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/LowerEnvelopeBorelCantelli.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/LowerEnvelopeBorelCantelli.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter _root_.Set Erdos.Problem1144
open scoped _root_.ENNReal

namespace Erdos.Problem524

/-- The finite coefficient event used for a fresh polynomial, before multiplication
by its shift monomial. Closedness handles the continuum of test points. -/
def polynomialBox (n : ℕ) (b : ℝ) : Set (Fin n → ℝ) :=
  {v | ∀ x ∈ Icc (-1:ℝ) 1, |∑ i, v i * x^(i.val+1)| ≤ b}

theorem isClosed_polynomialBox (n : ℕ) (b : ℝ) : IsClosed (polynomialBox n b) := by
  simp only [polynomialBox, setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

private def blockCoords (m h : ℕ) (w : Omega) (i : Fin h) := eps w (m+i.val)

private theorem blockLaw (m h : ℕ) : MeasurePreserving (blockCoords m h) mu
    (Measure.pi fun _ : Fin h => candidateRademacherLaw) :=
  signBlockLaw _ fun _ _ hij => Fin.ext (Nat.add_left_cancel hij)

private theorem block_event (m h : ℕ) (b : ℝ) (w : Omega) :
    blockCoords m h w ∈ polynomialBox h b ↔
      polyMax (fun k => coefficients w (m+k)) h ≤ b := by
  rw [polyMax_le_iff]
  unfold polynomialBox blockCoords poly
  simp only [mem_setOf_eq, coefficients, ← Nat.add_assoc,
    Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  simp_rw [← Fin.sum_univ_eq_sum_range]

/-- Remainder blocks and initial segments have exactly the same finite law. -/
theorem measure_block_polyMax (m h : ℕ) (b : ℝ) :
    mu {w | polyMax (fun k => coefficients w (m+k)) h ≤ b} =
      mu {w | polyMax (coefficients w) h ≤ b} := by
  have law (s : ℕ) := (blockLaw s h).measure_preimage
    (isClosed_polynomialBox h b).measurableSet.nullMeasurableSet
  simpa only [preimage, block_event, Nat.zero_add] using (law m).trans (law 0).symm

/-- An increasing sequence of cut points partitions sign coordinates into disjoint
half-open intervals. Divergence can be tested using ordinary unshifted polynomials. -/
theorem ae_frequently_small_fresh_block (N : ℕ → ℕ) (hN : StrictMono N) (b : ℕ → ℝ)
    (hdiv : (∑' j, mu {w | polyMax (coefficients w) (N (j+1) - N j) ≤ b j}) = ∞) :
    ∀ᵐ w ∂mu, ∃ᶠ j in atTop,
      polyMax (fun k => coefficients w (N j + k)) (N (j+1) - N j) ≤ b j := by
  let h := fun j => N (j+1) - N j
  let q : ((j : ℕ) × Fin (h j)) → ℕ := fun p => N p.1 + p.2.val
  have hlt (j : ℕ) (i : Fin (h j)) : q ⟨j,i⟩ < N (j+1) := by
    have hi := i.isLt
    dsimp [h] at hi
    dsimp [q]
    omega
  have hinj : Function.Injective q := by
    rintro ⟨j,i⟩ ⟨k,l⟩ he
    have sep (a c : ℕ) (u : Fin (h a)) (v : Fin (h c)) (hac : a < c) :
        q ⟨a,u⟩ < q ⟨c,v⟩ :=
      (hlt a u).trans_le ((hN.monotone hac).trans (Nat.le_add_right ..))
    rcases lt_trichotomy j k with hj | rfl | hk
    · exact ((sep j k i l hj).ne he).elim
    · exact congrArg (Sigma.mk j) (Fin.ext (Nat.add_left_cancel he))
    · exact ((sep k j l i hk).ne he.symm).elim
  have hind : iIndepFun (fun j => blockCoords (N j) (h j)) mu :=
    Erdos.Problem520.iIndepFun_piCurry_of_iIndepFun
      (fun p w => eps w (q p)) (fun p => measurable_eps _) (iIndepFun_eps.precomp hinj)
  let E := fun j => blockCoords (N j) (h j) ⁻¹' polynomialBox (h j) (b j)
  have hm j : MeasurableSet (E j) :=
    (blockLaw ..).measurable (isClosed_polynomialBox ..).measurableSet
  have hi : iIndepSet E mu := (iIndepSet_iff_meas_biInter hm).2 fun s =>
    hind.meas_biInter fun j _ => ⟨_, (isClosed_polynomialBox ..).measurableSet, rfl⟩
  have he j : mu (E j) = mu {w | polyMax (coefficients w) (h j) ≤ b j} := by
    simpa only [E, preimage, block_event] using measure_block_polyMax (N j) (h j) (b j)
  have htop : (∑' j, mu (E j)) = ∞ := by simpa only [he] using hdiv
  have hits := (mem_ae_iff_prob_eq_one (.measurableSet_limsup hm)).2
    (measure_limsup_eq_one hm hi htop)
  filter_upwards [hits] with w hw
  exact (mem_limsup_iff_frequently_mem.mp hw).mono fun j hj => (block_event ..).1 hj

/-- First Borel–Cantelli for exclusion on full dyadic degree intervals. -/
theorem ae_eventually_polyMax_ge_of_dyadic_sum (b : ℕ → ℝ)
    (hs : (∑' k : ℕ, mu {w | ∃ n : ℕ, 2^k ≤ n ∧ n < 2^(k+1) ∧
      polyMax (coefficients w) n < b n}) ≠ ∞) :
    ∀ᵐ w ∂mu, ∀ᶠ n in atTop, b n ≤ polyMax (coefficients w) n := by
  filter_upwards [ae_eventually_notMem hs] with w hw
  obtain ⟨K,hK⟩ := eventually_atTop.1 hw
  refine eventually_atTop.2 ⟨2^K, fun n hn => le_of_not_gt fun h => ?_⟩
  have hp : 0 < n := (pow_pos (by decide : 0 < 2) K).trans_le hn
  exact hK (Nat.log 2 n) (Nat.le_log_of_pow_le (by decide) hn)
    ⟨n, Nat.pow_log_le_self 2 hp.ne', Nat.lt_pow_succ_log_self (by decide) n, h⟩

/-- Sparse hits survive the old prefix if prefix overruns have summable probability. -/
theorem ae_frequently_polyMax_le_of_block_sums (N : ℕ → ℕ) (hN : StrictMono N)
    (b p : ℕ → ℝ)
    (hdiv : (∑' j, mu {w | polyMax (coefficients w) (N (j+1) - N j) ≤ b j}) = ∞)
    (hs : (∑' j, mu {w | p j < polyMax (coefficients w) (N j)}) ≠ ∞) :
    ∀ᵐ w ∂mu, ∃ᶠ j in atTop, polyMax (coefficients w) (N (j+1)) ≤ p j + b j := by
  filter_upwards [ae_frequently_small_fresh_block N hN b hdiv, ae_eventually_notMem hs]
    with w hf hp
  apply (hf.and_eventually hp).mono
  intro j hj
  have bound := polyMax_add_block_le (coefficients w) (N j) (N (j+1) - N j)
  rw [Nat.add_sub_of_le (hN.monotone (Nat.le_succ j))] at bound
  exact bound.trans (add_le_add (le_of_not_gt hj.2) hj.1)

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ThetaOneSparse.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneSparse.lean
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Set Erdos.Problem1144
open scoped _root_.ENNReal

namespace Erdos.Problem524

/-- The eighth-power gap pays for a prefix of j standard deviations, while
logarithmic degree growth stays within a constant times j log j. -/
private def sparseDegree (j : ℕ) := (j+2)^(8*(j+1))

private lemma sparseDegree_gap (j : ℕ) :
    sparseDegree j*(j+2)^8 ≤ sparseDegree (j+1) := by
  unfold sparseDegree
  rw [← pow_add, show 8*(j+1)+8 = 8*(j+1+1) by omega]
  exact Nat.pow_le_pow_left (by omega) _

private lemma sparseDegree_double (j : ℕ) : 2*sparseDegree j ≤ sparseDegree (j+1) := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (show 2 ≤ (j+2)^8 by
    exact le_trans (by omega : 2 ≤ j+2) (Nat.le_pow (by decide)))).trans (sparseDegree_gap j)

private lemma sparseDegree_pos (j : ℕ) : 0 < sparseDegree j := pow_pos (by omega) _

private lemma sparseDegree_log (j : ℕ) :
    Real.log (sparseDegree j) = (8*((j:ℝ)+1))*Real.log (j+2) := by
  simp [sparseDegree, Real.log_pow]

private lemma sqrt_gap {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * z ^ 8 ≤ y) :
    Real.sqrt x * z ^ 4 ≤ Real.sqrt y := by
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg x) (Even.pow_nonneg (by decide) z))
    (Real.sqrt_nonneg y)).mp
  rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy, ← pow_mul]
  exact h

set_option maxHeartbeats 0 in
-- The two block sums and their real polynomial estimates are elaborated together.
/-- At the sparse degrees the fresh block has harmonic hit probability, and
a prefix allowance of j standard deviations has summable overrun probability. -/
theorem thetaOne_sparse {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (law : ∀ᶠ n : ℕ in atTop,
      (Real.log n)⁻¹ * Real.exp (γ * (envelopeCritical * envelopeScale n) ^ 2) ≤
        mu.real {w | polyMax (coefficients w) n ≤ c * elementaryLowerScale n}) :
    ∀ᵐ w ∂mu, ∃ᶠ n in atTop, polyMax (coefficients w) n ≤
      (1 + c * Real.exp envelopeCritical) * elementaryLowerScale n := by
  let N := sparseDegree
  let D := fun j => N (j+1)-N j
  have hN : StrictMono N := strictMono_nat_of_lt_succ fun j => by
    have := sparseDegree_double j
    have := sparseDegree_pos j
    change sparseDegree j < sparseDegree (j+1); omega
  have hm (j : ℕ) : N j ≤ D j := by dsimp [D,N]; have := sparseDegree_double j; omega
  have hmn (j : ℕ) : D j ≤ N (j+1) := Nat.sub_le ..
  have hdouble (j : ℕ) : N (j+1) ≤ 2*D j := by dsimp [D]; have := hm j; dsimp [D] at this; omega
  have hDt := tendsto_atTop_mono hm hN.tendsto_atTop
  have hNt := hN.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let b := fun j => c*elementaryLowerScale (D j)
  let p := fun j : ℕ => (j:ℝ)*Real.sqrt (N j)
  have growth : ∀ᶠ j : ℕ in atTop,
      (j:ℝ) ≤ Real.log (D j) ∧ Real.log (D j) ≤ 48*j*Real.log j := by
    filter_upwards [hl.eventually_ge_atTop 1, eventually_ge_atTop 3] with j hl₀ hj
    have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
    change 1 ≤ Real.log j at hl₀
    have h₁ := Real.log_le_log (Nat.cast_pos.2 (sparseDegree_pos j)) (Nat.cast_le.2 (hm j))
    have h₂ := Real.log_le_log (Nat.cast_pos.2 ((sparseDegree_pos j).trans_le (hm j)))
      (Nat.cast_le.2 (hmn j))
    change Real.log (sparseDegree j) ≤ _ at h₁
    change _ ≤ Real.log (sparseDegree (j+1)) at h₂
    rw [sparseDegree_log] at h₁ h₂
    push_cast at h₂
    have hl₁ := Real.log_le_log (by linarith : (0:ℝ)<j) (by linarith : (j:ℝ) ≤ j+2)
    have hl₂ := Real.log_le_log (by linarith : 0 < (j:ℝ)+1+2)
      (show (j:ℝ)+1+2 ≤ (j:ℝ)^2 by nlinarith only [hj',sq_nonneg ((j:ℝ)-3)])
    rw [Real.log_pow] at hl₂
    norm_num at hl₂
    constructor
    · apply le_trans _ h₁
      nlinarith only [mul_le_mul_of_nonneg_left (hl₀.trans hl₁)
        (show 0 ≤ 8*((j:ℝ)+1) by positivity),hj']
    · apply h₂.trans
      nlinarith only [mul_le_mul (show 8*((j:ℝ)+1+1) ≤ 24*j by linarith)
        hl₂ (Real.log_nonneg (by linarith)) (by positivity)]
  have hdiv : (∑' j, mu {w | polyMax (coefficients w) (D j) ≤ b j}) = ∞ := by
    by_contra hfin
    have hsum := ENNReal.summable_toReal hfin
    apply Real.not_summable_natCast_inv
    apply hsum.of_norm_bounded_eventually_nat
    let g := γ*envelopeCritical^2
    have hg : 0 < g := mul_pos hγ (sq_pos_of_pos envelopeCritical_pos)
    have hs := envelopeScale_grows.comp hDt
    filter_upwards [growth,hDt.eventually law,hs.eventually_ge_atTop (1/g),
      hs.eventually_gt_atTop 0,
      hs.eventually ((Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop 48),
      eventually_ge_atTop 2] with j hgl hh hgs hpos hex hj
    let s := envelopeScale (D j)
    change 1/g ≤ s at hgs
    change 0 < s at hpos
    have hj' : (1:ℝ) < j := by exact_mod_cast (by omega : 1 < j)
    have hlog := Real.log_le_log (by linarith : (0:ℝ)<j) hgl.1
    rw [← envelopeScale_cube (Real.log_nonneg (hj'.le.trans hgl.1))] at hlog
    have h₁ := (le_div_iff₀ (pow_pos hpos 3)).1 hex
    change 48*s^3 ≤ Real.exp s at h₁
    change Real.log j ≤ s^3 at hlog
    have h₂ : s ≤ γ*(envelopeCritical*s)^2 := by
      have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).1 hgs) hpos.le
      dsimp only [g] at H
      linarith only [H]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply le_trans _ hh
    rw [← div_eq_inv_mul, inv_eq_one_div,
      div_le_div_iff₀ (zero_lt_one.trans hj') ((zero_lt_one.trans hj').trans_le hgl.1)]
    have he : 48*Real.log j ≤ Real.exp (γ*(envelopeCritical*s)^2) :=
      (by linarith only [hlog,h₁] : 48*Real.log j ≤ Real.exp s).trans (Real.exp_le_exp.mpr h₂)
    change _ ≤ Real.exp (γ*(envelopeCritical*s)^2)*_
    linarith only [hgl.2,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg j (α := ℝ))]
  have hsum : (∑' j, mu {w | p j < polyMax (coefficients w) (N j)}) ≠ ∞ := by
    apply tsum_measure_ne_top_of_summable_real
    apply (Real.summable_exp_neg_nat.mul_left 8).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 2] with j hj
    have hpos : (0:ℝ) < N j := Nat.cast_pos.2 (sparseDegree_pos j)
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    apply (prefix_tail (N j) (u := p j) (by dsimp [p]; positivity)).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (by norm_num)
    dsimp only [p]; rw [mul_pow,Real.sq_sqrt hpos.le,div_le_iff₀ (by positivity)]
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.2 hj') (Nat.cast_nonneg j)) hpos.le]
  have prefixBound : ∀ᶠ j : ℕ in atTop, p j ≤ elementaryLowerScale (N (j+1)) := by
    filter_upwards [hNt.eventually (log_power_le_radius envelopeCritical (δ := 1) zero_lt_one),
      (hl.comp hNt).eventually_gt_atTop 0,eventually_ge_atTop 8] with j hr hy hj
    let y : ℝ := N (j+1)
    let x : ℝ := N j
    change 0 < Real.log y at hy
    rw [Real.rpow_neg_one] at hr
    have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
    have hgap : x*((j:ℝ)+2)^8 ≤ y := by
      dsimp only [x,y,N]; exact_mod_cast sparseDegree_gap j
    have hx : 0 < x := Nat.cast_pos.mpr (sparseDegree_pos j)
    have hroot := sqrt_gap hx.le (Nat.cast_nonneg (N (j+1))) hgap
    have hlog : Real.log y ≤ 8*((j:ℝ)+2)^2 := by
      change Real.log (sparseDegree (j+1)) ≤ _
      rw [sparseDegree_log]; push_cast
      have H := Real.log_le_sub_one_of_pos (by positivity : 0 < (j:ℝ)+1+2)
      nlinarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ 8*((j:ℝ)+1+1) by positivity)]
    have hpow : (j:ℝ)*Real.log y ≤ ((j:ℝ)+2)^4 := by
      have H : 8*(j:ℝ) ≤ ((j:ℝ)+2)^2 := by nlinarith only [hj',sq_nonneg ((j:ℝ)-2)]
      nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j),
        mul_le_mul_of_nonneg_right H (sq_nonneg ((j:ℝ)+2))]
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg y))
    change p j ≤ Real.sqrt y*(Real.log y)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ hy]
    change j*Real.sqrt x*Real.log y ≤ Real.sqrt y
    linarith only [mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg x),hroot]
  filter_upwards [ae_frequently_polyMax_le_of_block_sums N hN b p hdiv hsum] with w hw
  apply hNt.frequently
  apply (hw.and_eventually (prefixBound.and ((hl.comp hDt).eventually_ge_atTop 1))).mono
  rintro j ⟨hit,old,large⟩
  have H := threshold_half_le envelopeCritical_pos large (hmn j) (hdouble j)
  have hcancel : Real.exp envelopeCritical*Real.exp (-envelopeCritical) = 1 := by
    rw [← Real.exp_add]; simp
  change polyMax (coefficients w) (N (j+1)) ≤ _
  apply hit.trans
  change p j + c*elementaryLowerScale (D j) ≤ _
  change (Real.exp (-envelopeCritical)/2)*elementaryLowerScale (D j) ≤
    elementaryLowerScale (N (j+1))/2 at H
  have H' := mul_le_mul_of_nonneg_left H (mul_pos hc (Real.exp_pos envelopeCritical)).le
  calc
    _ ≤ elementaryLowerScale (N (j+1)) + c*Real.exp envelopeCritical *
          elementaryLowerScale (N (j+1)) := by
      apply add_le_add old
      calc
        _ = 2*(c*Real.exp envelopeCritical*((Real.exp (-envelopeCritical)/2)*
              elementaryLowerScale (D j))) := by
                linear_combination -c*elementaryLowerScale (D j)*hcancel
        _ ≤ _ := by linarith only [H']
    _ = _ := by simp only [Function.comp_apply]; ring

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/ThetaOneAssembly.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ThetaOneAssembly.lean
-/

end

/-! ### Upstream module `Erdos/Problem524/ExactConstant.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/ExactConstant.lean
-/

section

open _root_.MeasureTheory _root_.ProbabilityTheory _root_.Filter _root_.Set Erdos.Problem1144
open scoped _root_.ENNReal

namespace Erdos.Problem524

/-- Drop the first `m` binary coordinates from the one-indexed coefficient sequence. -/
private def tailCoefficients (m : ℕ) (w : Omega) (k : ℕ) : ℝ :=
  if m < k then coefficients w k else 0

private lemma poly_sub_tail_abs_le (m : ℕ) (w : Omega) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    |poly (coefficients w) n x - poly (tailCoefficients m w) n x| ≤ (m : ℝ) := by
  have hx1 : |x| ≤ 1 := abs_le.mpr hx
  unfold poly
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ k ∈ Finset.range n,
      (coefficients w (k + 1) * x ^ (k + 1) - tailCoefficients m w (k + 1) * x ^ (k + 1))| ≤
      ∑ k ∈ Finset.range n, if k < m then (1 : ℝ) else 0 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k _
    by_cases hkm : k < m
    · rw [if_pos hkm]
      have hnot : ¬ m < k + 1 := by omega
      simp only [tailCoefficients, if_neg hnot, zero_mul, sub_zero, abs_mul, abs_pow,
        coefficients, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have heps : |eps w k| = 1 := by
        unfold eps
        cases w k <;> norm_num
      rw [heps, one_mul]
      exact pow_le_one₀ (abs_nonneg x) hx1
    · rw [if_neg hkm]
      have hlt : m < k + 1 := by omega
      simp [tailCoefficients, hlt]
  apply h1.trans
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card (show (Finset.range n).filter (fun k => k < m) ⊆
    Finset.range m from fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)).trans_eq
    (Finset.card_range m)

private lemma polyMax_abs_sub_tail_le (m : ℕ) (w : Omega) (n : ℕ) :
    |polyMax (coefficients w) n - polyMax (tailCoefficients m w) n| ≤ (m : ℝ) := by
  have hne : ((fun x => |poly (coefficients w) n x|) '' Icc (-1) 1).Nonempty :=
    ⟨_, 0, by norm_num, rfl⟩
  have hne' : ((fun x => |poly (tailCoefficients m w) n x|) '' Icc (-1) 1).Nonempty :=
    ⟨_, 0, by norm_num, rfl⟩
  have hbdd (a : ℕ → ℝ) : BddAbove ((fun x => |poly a n x|) '' Icc (-1) 1) :=
    isCompact_Icc.bddAbove_image (by unfold poly; fun_prop)
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    have hle : |poly (tailCoefficients m w) n x| ≤ polyMax (tailCoefficients m w) n :=
      le_csSup (hbdd _) ⟨x, hx, rfl⟩
    have hdiff := (abs_sub_abs_le_abs_sub (poly (coefficients w) n x)
      (poly (tailCoefficients m w) n x)).trans (poly_sub_tail_abs_le m w n hx)
    linarith
  · apply sub_le_iff_le_add.mpr
    apply csSup_le hne'
    rintro _ ⟨x, hx, rfl⟩
    have hle : |poly (coefficients w) n x| ≤ polyMax (coefficients w) n :=
      le_csSup (hbdd _) ⟨x, hx, rfl⟩
    have hdiff := (abs_sub_abs_le_abs_sub (poly (tailCoefficients m w) n x)
      (poly (coefficients w) n x)).trans
      (abs_sub_comm (poly (tailCoefficients m w) n x) (poly (coefficients w) n x) ▸
        poly_sub_tail_abs_le m w n hx)
    linarith

private lemma elementaryLowerScale_tendsto_atTop :
    Tendsto elementaryLowerScale atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hbase : Tendsto (fun n : ℕ => Real.exp (Real.log (n : ℝ) / 2) /
      (Real.log (n : ℝ)) ^ envelopeCritical) atTop atTop := by
    have h := (tendsto_exp_div_rpow_atTop envelopeCritical).comp
      (hlog.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h' := h.const_mul_atTop (show 0 < (1 / 2 : ℝ) ^ envelopeCritical by positivity)
    refine h'.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    rw [show Real.log (n : ℝ) / 2 = (1 / 2 : ℝ) * Real.log (n : ℝ) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hn.le]
    have hc : (1 / 2 : ℝ) ^ envelopeCritical ≠ 0 := by positivity
    field_simp [hc]
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0,
    hloglog.eventually_ge_atTop 1] with n hn hln hlln
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnp]
    ring_nf
  have hrpow : envelopeScale n ≤ Real.log (Real.log (n : ℝ)) := by
    unfold envelopeScale
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hlln (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hexp : ((Real.log (n : ℝ)) ^ envelopeCritical)⁻¹ ≤
      Real.exp (-envelopeCritical * envelopeScale n) := by
    rw [Real.rpow_def_of_pos hln, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hpos := envelopeCritical_pos
    nlinarith [hrpow]
  unfold elementaryLowerScale envelopeThreshold
  rw [div_eq_mul_inv, hsqrt]
  exact mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)

/-- Coordinate `σ`-algebra of the `k`-th binary digit. -/
private abbrev coordSigma (k : ℕ) : MeasurableSpace Omega :=
  MeasurableSpace.comap (fun w : Omega => w k) (inferInstance : MeasurableSpace Bool)

private lemma coordSigma_le (k : ℕ) : coordSigma k ≤ (inferInstance : MeasurableSpace Omega) :=
  (measurable_pi_apply k).comap_le

private lemma measurable_tailPolyMax (m n : ℕ) :
    @Measurable Omega ℝ (⨆ i ≥ m, coordSigma i) _ (fun w => polyMax (tailCoefficients m w) n) := by
  let proj : Omega → (Fin n → Bool) := fun w i => w (m + i.val)
  let eval : (Fin n → Bool) → ℝ := fun v =>
    polyMax (fun k => if m < k then
      (if h : k - 1 - m < n then boolSign (v ⟨k - 1 - m, h⟩) else 0) else 0) n
  have hcomp : (fun w => polyMax (tailCoefficients m w) n) = eval ∘ proj := by
    funext w
    dsimp only [Function.comp_apply, eval, proj]
    unfold polyMax
    congr 1
    ext y
    simp only [Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;> congr 1 <;>
      unfold poly <;> apply Finset.sum_congr rfl <;> intro k hk <;>
      have hkn : k < n := Finset.mem_range.mp hk
    · by_cases hmk : m < k + 1
      · have hlt : k - m < n := by omega
        have heq : m + (k - m) = k := by omega
        simp [tailCoefficients, hmk, hlt, heq, coefficients, eps_eq_boolSign]
      · simp [tailCoefficients, hmk]
    · by_cases hmk : m < k + 1
      · have hlt : k - m < n := by omega
        have heq : m + (k - m) = k := by omega
        simp [tailCoefficients, hmk, hlt, heq, coefficients, eps_eq_boolSign]
      · simp [tailCoefficients, hmk]
  rw [hcomp]
  let _ : MeasurableSpace Omega := ⨆ i ≥ m, coordSigma i
  have hproj : Measurable proj := by
    refine Measurable.of_eval fun i => ?_
    have hle : coordSigma (m + i.val) ≤ ⨆ j ≥ m, coordSigma j :=
      le_iSup₂_of_le (m + i.val) (Nat.le_add_right m i.val) le_rfl
    exact (comap_measurable (fun w : Omega => w (m + i.val))).mono hle le_rfl
  exact (measurable_of_finite eval).comp hproj

/-- Tail event `{ω | liminf M_n(ω) / elementaryLowerScale n ≤ r}` written with rational slack. -/
private def liminfLeEvent (r : ℝ) : Set Omega :=
  {w | ∀ q : ℚ, 0 < q → ∀ N : ℕ, ∃ n ≥ N,
    polyMax (coefficients w) n / elementaryLowerScale n ≤ r + (q : ℝ)}

private lemma liminfLeEvent_eq_tail (r : ℝ) (m : ℕ) :
    liminfLeEvent r =
      {w | ∀ q : ℚ, 0 < q → ∀ N : ℕ, ∃ n ≥ N,
        polyMax (tailCoefficients m w) n / elementaryLowerScale n ≤ r + (q : ℝ)} := by
  ext w
  have hzero : Tendsto (fun n => (m : ℝ) / elementaryLowerScale n) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (elementaryLowerScale_tendsto_atTop.inv_tendsto_atTop).const_mul (m : ℝ)
  constructor
  · intro hw q hq N
    have hq2 : (0 : ℚ) < q / 2 := half_pos hq
    have hq2r : (0 : ℝ) < (q : ℝ) / 2 := by exact_mod_cast hq2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((hzero.eventually (Iio_mem_nhds hq2r)).and
        (elementaryLowerScale_tendsto_atTop.eventually_gt_atTop 0))
    obtain ⟨n, hn, hle⟩ := hw (q / 2) hq2 (max N N₁)
    have hn1 : N₁ ≤ n := (le_max_right N N₁).trans hn
    obtain ⟨hsmall, hpos⟩ := hN₁ n hn1
    refine ⟨n, (le_max_left N N₁).trans hn, ?_⟩
    have hdiff := polyMax_abs_sub_tail_le m w n
    have hsub : polyMax (tailCoefficients m w) n ≤ polyMax (coefficients w) n + (m : ℝ) := by
      linarith [(abs_le.mp hdiff).1]
    have hdiv : polyMax (tailCoefficients m w) n / elementaryLowerScale n ≤
        polyMax (coefficients w) n / elementaryLowerScale n + (m : ℝ) / elementaryLowerScale n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsub hpos.le
    have hqcast : ((q / 2 : ℚ) : ℝ) = (q : ℝ) / 2 := by push_cast; ring
    rw [hqcast] at hle
    linarith [show (m : ℝ) / elementaryLowerScale n < (q : ℝ) / 2 from hsmall]
  · intro hw q hq N
    have hq2 : (0 : ℚ) < q / 2 := half_pos hq
    have hq2r : (0 : ℝ) < (q : ℝ) / 2 := by exact_mod_cast hq2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((hzero.eventually (Iio_mem_nhds hq2r)).and
        (elementaryLowerScale_tendsto_atTop.eventually_gt_atTop 0))
    obtain ⟨n, hn, hle⟩ := hw (q / 2) hq2 (max N N₁)
    have hn1 : N₁ ≤ n := (le_max_right N N₁).trans hn
    obtain ⟨hsmall, hpos⟩ := hN₁ n hn1
    refine ⟨n, (le_max_left N N₁).trans hn, ?_⟩
    have hdiff := polyMax_abs_sub_tail_le m w n
    have hsub : polyMax (coefficients w) n ≤ polyMax (tailCoefficients m w) n + (m : ℝ) := by
      linarith [(abs_le.mp hdiff).2]
    have hdiv : polyMax (coefficients w) n / elementaryLowerScale n ≤
        polyMax (tailCoefficients m w) n / elementaryLowerScale n +
          (m : ℝ) / elementaryLowerScale n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsub hpos.le
    have hqcast : ((q / 2 : ℚ) : ℝ) = (q : ℝ) / 2 := by push_cast; ring
    rw [hqcast] at hle
    linarith [show (m : ℝ) / elementaryLowerScale n < (q : ℝ) / 2 from hsmall]

private lemma measurableSet_liminfLeEvent_tail (r : ℝ) :
    MeasurableSet[limsup coordSigma atTop] (liminfLeEvent r) := by
  rw [limsup_eq_iInf_iSup_of_nat]
  rw [MeasurableSpace.measurableSet_iInf]
  intro m
  rw [liminfLeEvent_eq_tail r m]
  letI : MeasurableSpace Omega := ⨆ i ≥ m, coordSigma i
  simp only [setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => ?_
  have hmeas : Measurable (fun w => polyMax (tailCoefficients m w) n / elementaryLowerScale n) :=
    (measurable_tailPolyMax m n).div_const (elementaryLowerScale n)
  exact (MeasurableSet.const (n ≥ N)).inter (measurableSet_le hmeas measurable_const)

private lemma mu_liminfLeEvent_zero_or_one (r : ℝ) :
    mu (liminfLeEvent r) = 0 ∨ mu (liminfLeEvent r) = 1 :=
  measure_zero_or_one_of_measurableSet_limsup_atTop (m0 := MeasurableSpace.pi)
    coordSigma_le iIndepFun_coordinates (measurableSet_liminfLeEvent_tail r)

private lemma liminfLeEvent_mono {r s : ℝ} (hrs : r ≤ s) :
    liminfLeEvent r ⊆ liminfLeEvent s := fun _ hw q hq N => by
  obtain ⟨n, hn, hle⟩ := hw q hq N
  exact ⟨n, hn, hle.trans (by linarith)⟩

private lemma mem_liminfLeEvent_iff_liminf_le {w : Omega} {c C : ℝ}
    (hlo : ∀ᶠ n in atTop, c ≤ polyMax (coefficients w) n / elementaryLowerScale n)
    (hhi : ∃ᶠ n in atTop, polyMax (coefficients w) n / elementaryLowerScale n ≤ C)
    (r : ℝ) :
    w ∈ liminfLeEvent r ↔
      liminf (fun n => polyMax (coefficients w) n / elementaryLowerScale n) atTop ≤ r := by
  let f := fun n => polyMax (coefficients w) n / elementaryLowerScale n
  have hbl : IsBoundedUnder (· ≥ ·) atTop f := isBoundedUnder_of_eventually_ge hlo
  have hcb : IsCoboundedUnder (· ≥ ·) atTop f := .of_frequently_le hhi
  constructor
  · intro hw
    apply le_of_forall_gt
    intro a ha
    obtain ⟨q, hq0, hqa⟩ := exists_rat_btwn (sub_pos.mpr ha)
    have hfreq : ∃ᶠ n in atTop, f n ≤ r + (q : ℝ) :=
      frequently_atTop.mpr (hw q (by exact_mod_cast hq0))
    exact (liminf_le_of_frequently_le hfreq hbl).trans_lt (by linarith)
  · intro hle q hq N
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hlt : liminf f atTop < r + (q : ℝ) := lt_of_le_of_lt hle (by linarith)
    have hfreq : ∃ᶠ n in atTop, f n < r + (q : ℝ) :=
      frequently_lt_of_liminf_lt hcb hlt
    obtain ⟨n, hn, hfn⟩ := frequently_atTop.mp hfreq N
    exact ⟨n, hn, hfn.le⟩

/-- On the Rademacher space `Omega`, the normalized `liminf` equals a single deterministic
positive constant `K_*` almost surely, by Kolmogorov's 0–1 law. -/
theorem thetaOne_exact_liminf_mu (h : FiniteGaussSmallBallThetaOne) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ w ∂mu,
      liminf (fun n => polyMax (coefficients w) n / elementaryLowerScale n) atTop = K := by
  obtain ⟨lo, hi, γ, hlo, hlt, hγ, law⟩ := thetaOne_two_multipliers h
  have hhi := hlo.trans hlt
  have hd := ae_eventually_polyMax_ge_of_dyadic_sum _
    (thetaOne_dense hlo hγ (law.mono fun _ hn => hn.1))
  have hs := thetaOne_sparse hhi hγ (law.mono fun _ hn => hn.2)
  let c : ℝ := lo / 3
  let C : ℝ := 1 + hi * Real.exp envelopeCritical
  have hc : 0 < c := by dsimp [c]; positivity
  have hcC : c ≤ C := by
    have H := Real.one_le_exp envelopeCritical_pos.le
    dsimp [c, C]
    linarith only [mul_le_mul_of_nonneg_left H hhi.le, hlo, hlt]
  have hp : ∀ᶠ n : ℕ in atTop, 0 < elementaryLowerScale n :=
    elementaryLowerScale_tendsto_atTop.eventually_gt_atTop 0
  have hbdd_ae : ∀ᵐ w ∂mu,
      (∀ᶠ n in atTop, c ≤ polyMax (coefficients w) n / elementaryLowerScale n) ∧
      (∃ᶠ n in atTop, polyMax (coefficients w) n / elementaryLowerScale n ≤ C) := by
    filter_upwards [hd, hs] with w hwd hws
    exact ⟨(hwd.and hp).mono fun n hn => (le_div_iff₀ hn.2).2 hn.1,
      (hws.and_eventually hp).mono fun n hn => (div_le_iff₀ hn.2).2 hn.1⟩
  let S : Set ℝ := {r : ℝ | mu (liminfLeEvent r) = 1}
  have hCS : C ∈ S := by
    change mu (liminfLeEvent C) = 1
    have hsub : ∀ᵐ w ∂mu, w ∈ liminfLeEvent C := by
      filter_upwards [hbdd_ae] with w hw
      rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 C]
      exact liminf_le_of_frequently_le hw.2 (isBoundedUnder_of_eventually_ge hw.1)
    have hcompl : mu (liminfLeEvent C)ᶜ = 0 := by
      simpa [ae_iff, Set.compl_def] using hsub
    have hm : MeasurableSet (liminfLeEvent C) :=
      (limsup_le_iSup.trans (iSup_le coordSigma_le)) _ (measurableSet_liminfLeEvent_tail C)
    have hadd := measure_add_measure_compl (μ := mu) hm
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hS_bdd : BddBelow S := by
    refine ⟨c, fun r hr => ?_⟩
    by_contra hlt'
    push Not at hlt'
    have hdisj : ∀ᵐ w ∂mu, w ∉ liminfLeEvent r := by
      filter_upwards [hbdd_ae] with w hw
      rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 r]
      have hge := le_liminf_of_le (.of_frequently_le hw.2) hw.1
      linarith
    have hzero : mu (liminfLeEvent r) = 0 := by
      simpa [ae_iff] using hdisj
    have h1 : mu (liminfLeEvent r) = 1 := hr
    rw [hzero] at h1
    exact zero_ne_one h1
  let K : ℝ := sInf S
  have hcK : c ≤ K := le_csInf ⟨C, hCS⟩ fun r hr => by
    by_contra hlt'
    push Not at hlt'
    have hdisj : ∀ᵐ w ∂mu, w ∉ liminfLeEvent r := by
      filter_upwards [hbdd_ae] with w hw
      rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 r]
      have hge := le_liminf_of_le (.of_frequently_le hw.2) hw.1
      linarith
    have hzero : mu (liminfLeEvent r) = 0 := by simpa [ae_iff] using hdisj
    have h1 : mu (liminfLeEvent r) = 1 := hr
    rw [hzero] at h1
    exact zero_ne_one h1
  have hKpos : 0 < K := lt_of_lt_of_le hc hcK
  have hbelow (q : ℚ) : ∀ᵐ w ∂mu, (q : ℝ) < K → w ∉ liminfLeEvent q := by
    by_cases hq : (q : ℝ) < K
    · have hnot1 : mu (liminfLeEvent q) ≠ 1 := fun h1 =>
        not_le_of_gt hq (csInf_le hS_bdd h1)
      have h0 : mu (liminfLeEvent q) = 0 :=
        (mu_liminfLeEvent_zero_or_one q).resolve_right hnot1
      have hae : ∀ᵐ w ∂mu, w ∉ liminfLeEvent q := by
        simpa [ae_iff] using h0
      exact hae.mono fun _ hw _ => hw
    · exact ae_of_all _ fun _ h' => (hq h').elim
  have habove (q : ℚ) : ∀ᵐ w ∂mu, K < (q : ℝ) → w ∈ liminfLeEvent q := by
    by_cases hq : K < (q : ℝ)
    · obtain ⟨r, hrS, hrq⟩ := (csInf_lt_iff hS_bdd ⟨C, hCS⟩).mp hq
      have h1 : mu (liminfLeEvent q) = 1 := by
        apply le_antisymm (prob_le_one)
        exact hrS ▸ measure_mono (liminfLeEvent_mono hrq.le)
      have hm : MeasurableSet (liminfLeEvent q) :=
        (limsup_le_iSup.trans (iSup_le coordSigma_le)) _ (measurableSet_liminfLeEvent_tail q)
      have hcompl : mu (liminfLeEvent q)ᶜ = 0 := by
        have hadd := measure_add_measure_compl (μ := mu) hm
        rw [h1, measure_univ] at hadd
        have htop : (1 : ℝ≥0∞) ≠ ⊤ := by simp
        exact ENNReal.add_left_inj htop |>.mp (by simpa using hadd)
      have hae : ∀ᵐ w ∂mu, w ∈ liminfLeEvent q := by
        simpa [ae_iff, Set.compl_def] using hcompl
      exact hae.mono fun _ hw _ => hw
    · exact ae_of_all _ fun _ h' => (hq h').elim
  refine ⟨K, hKpos, ?_⟩
  filter_upwards [hbdd_ae, ae_all_iff.2 hbelow, ae_all_iff.2 habove] with w hw hbel habv
  apply le_antisymm
  · apply le_of_forall_gt
    intro a ha
    obtain ⟨q, hKq, hqa⟩ := exists_rat_btwn ha
    have hmem := habv q hKq
    rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 q] at hmem
    exact hmem.trans_lt hqa
  · apply le_of_forall_lt
    intro a ha
    obtain ⟨q, haq, hqK⟩ := exists_rat_btwn ha
    have hnmem := hbel q hqK
    rw [mem_liminfLeEvent_iff_liminf_le hw.1 hw.2 q] at hnmem
    exact haq.trans (lt_of_not_ge hnmem)

/-- Exact deterministic constant-factor lower envelope for Lebesgue-a.e. `t ∈ (0, 1)`. -/
theorem erdos524_theta1_exact_liminf_of_smallBall (h : FiniteGaussSmallBallThetaOne) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K := by
  obtain ⟨K, hK, H⟩ := thetaOne_exact_liminf_mu h
  exact ⟨K, hK, measurePreserving_binaryCode.quasiMeasurePreserving.ae H⟩

/-- Combined exact-constant theorem for Erdős Problem #524: on a single full Lebesgue-measure
subset of `(0, 1)`, the Salem–Zygmund upper envelope equals `1` and the normalized lower
envelope equals a single deterministic positive constant `K`. -/
theorem erdos524_exactConstant_of_smallBall (h : FiniteGaussSmallBallThetaOne) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K := by
  obtain ⟨K, hK, H⟩ := erdos524_theta1_exact_liminf_of_smallBall h
  exact ⟨K, hK, erdos524_upperEnvelope.and H⟩

end Erdos.Problem524

end
end

/-! ### Upstream module `Erdos/Problem524/Final.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdos/Problem524/Final.lean
-/

section

open _root_.MeasureTheory _root_.Filter _root_.Set Erdos.Problem1144

namespace Erdos.Problem524

/-- Unconditional two-sided `O(L^2)`-precision finite-degree Gaussian small-ball
estimate, assembled from the uniform Cauchy determinant upper bound, the moving
quantile-grid upper bound, and the independent-copy cube-collision lower bound. -/
theorem finiteGaussSmallBallThetaOne : FiniteGaussSmallBallThetaOne :=
  ⟨finiteGaussSmallBallThetaOne_upper,
   finiteGaussSmallBallThetaOne_lower_of_cauchyUpper cauchyDetUpper⟩

/-- Combined unconditional exact-constant theorem for Erdős Problem #524: there exists
a single deterministic constant `0 < K < ∞` such that on one full Lebesgue-measure subset
of `(0, 1)`, the Salem–Zygmund upper envelope equals `1` and the normalized lower envelope
equals `K`. -/
theorem erdos524_exactConstant :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K :=
  erdos524_exactConstant_of_smallBall finiteGaussSmallBallThetaOne

end Erdos.Problem524

end
end

/-! ### Upstream module `Solution.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/-!
# Erdős Problem 524 — Palomar Solution Surface

Re-exports the proved theorems matching `Challenge.lean` with identical names and types,
using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

end


open MeasureTheory Filter Set Erdos.Problem524 in
/-- Erdős Problem 524, for almost every `t` in `(0, 1)`. `binaryCode t` is the binary expansion of `t`,
`coefficients (binaryCode t) k` is `(-1) ^ ε_k(t)` for `k ≥ 1`, and `polyMax _ n` is `M_n(t)`.
`lilScale n` is `√(2 n log log n)`, and `elementaryLowerScale n` is
`√n exp (-(3π²/4)^(1/3) (log log n)^(1/3))`. -/
theorem erdos_524 :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / elementaryLowerScale n)
        atTop = K :=
  Erdos.Problem524.erdos524_exactConstant

#print axioms erdos_524
-- 'Erdos524.erdos_524' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos524
