import Mathlib

namespace Erdos1046

/-
# Erdős Problem 1046

Let $f\in \mathbb{C}[x]$ be a monic polynomial and
\[E=\{ z: \lvert f(z)\rvert <1\}.\]
If $E$ is connected then is $E$ contained in a disc of radius $2$?

The answer is **yes**, by Pommerenke: `erdos_1046` shows that $E$ lies in an open disc of radius
$2$. (The proof takes the disc centred at the mean of the roots of $f$; the statement asserts only
that some such disc exists.)

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos1046.lean`), with Codex and GPT-5.6
Sol as formal authors; the 2 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.
-/
/-! ### Upstream module `ErdosProblems/Erdos1046/Erdos1046Jensen.lean` -/

section
/-
Copyright (c) 2026 The LeanProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LeanProofs contributors
-/

open _root_.Complex _root_.Filter Metric _root_.Real _root_.Set _root_.Topology
open scoped ComplexConjugate _root_.Topology

noncomputable section

namespace JensenWeight

noncomputable def unitLift (t : ℝ) : ℂ := t + I * Real.sqrt (1 - t ^ 2)

@[simp] lemma unitLift_re (t : ℝ) : (unitLift t).re = t := by
  simp [unitLift]

lemma norm_unitLift {t : ℝ} (ht : |t| ≤ 1) : ‖unitLift t‖ = 1 := by
  have hs := Complex.normSq_ofReal_add_I_mul_sqrt_one_sub ht
  rw [Complex.normSq_eq_norm_sq] at hs
  change ‖unitLift t‖ ^ 2 = 1 at hs
  nlinarith [norm_nonneg (unitLift t)]

lemma conj_mem_unitSphere {z : ℂ} (hz : z ∈ sphere 0 1) : conj z ∈ sphere 0 1 := by
  simpa [mem_sphere_iff_norm] using hz

lemma re_sq_add_im_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  norm_num at h
  nlinarith

lemma mul_sub_conj_eq_two_mul_re_sub {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1) :
    (z - ρ) * (z - conj ρ) = 2 * z * (z.re - ρ.re) := by
  have hz' := re_sq_add_im_sq_of_norm_eq_one hz
  have hρ' := re_sq_add_im_sq_of_norm_eq_one hρ
  apply Complex.ext <;> simp [mul_re, mul_im] <;> nlinarith

lemma norm_mul_sub_conj {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1) :
    ‖z - ρ‖ * ‖z - conj ρ‖ = 2 * |z.re - ρ.re| := by
  rw [← Complex.norm_mul, mul_sub_conj_eq_two_mul_re_sub hz hρ, norm_mul, norm_mul]
  have hc : ((z.re : ℂ) - ρ.re) = ((z.re - ρ.re : ℝ) : ℂ) := by norm_num
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  norm_num [hz]

lemma eq_or_eq_conj_of_re_eq_of_norm_eq_one {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1)
    (hre : z.re = ρ.re) : z = ρ ∨ z = conj ρ := by
  have hz' := re_sq_add_im_sq_of_norm_eq_one hz
  have hρ' := re_sq_add_im_sq_of_norm_eq_one hρ
  have hs : z.im ^ 2 = ρ.im ^ 2 := by
    rw [hre] at hz'
    nlinarith [hz', hρ']
  have him : z.im = ρ.im ∨ z.im = -ρ.im := sq_eq_sq_iff_eq_or_eq_neg.mp hs
  rcases him with him | him
  · left
    apply Complex.ext <;> simp_all
  · right
    apply Complex.ext <;> simp_all

def exceptional {n : ℕ} (ρ : Fin n → ℂ) : Set ℂ :=
  Set.range ρ ∪ Set.range (fun i ↦ conj (ρ i))

lemma exceptional_finite {n : ℕ} (ρ : Fin n → ℂ) : (exceptional ρ).Finite := by
  exact (Set.finite_range ρ).union (Set.finite_range fun i ↦ conj (ρ i))

lemma re_ne_of_notMem_exceptional {n : ℕ} {ρ : Fin n → ℂ} {z : ℂ}
    (hz : ‖z‖ = 1) (hρ : ∀ i, ‖ρ i‖ = 1) (hex : z ∉ exceptional ρ) (i : Fin n) :
    z.re ≠ (ρ i).re := by
  intro hre
  rcases eq_or_eq_conj_of_re_eq_of_norm_eq_one hz (hρ i) hre with h | h
  · exact hex (Or.inl ⟨i, h.symm⟩)
  · exact hex (Or.inr ⟨i, h.symm⟩)

noncomputable def logBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) (z : ℂ) : ℝ :=
  n * Real.log (h / 2) +
    ∑ i, (Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖)

noncomputable def kernel (r : ℝ) (z : ℂ) : ℝ :=
  (herglotzRieszKernel 0 (r : ℂ) z).re

def kernelLower (r : ℝ) : ℝ := (1 - r) / (1 + r)

noncomputable def weight (r : ℝ) (z : ℂ) : ℝ := kernel r z - kernelLower r

lemma circleIntegrable_logBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) :
    CircleIntegrable (logBoundary h ρ) 0 1 := by
  let F : ℂ → ℝ := (fun _ ↦ n * Real.log (h / 2)) +
    ∑ i, (fun z ↦ Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖)
  have hs : CircleIntegrable
      (∑ i, (fun z ↦ Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖)) 0 1 := by
    apply CircleIntegrable.sum Finset.univ
    intro i hi
    exact (circleIntegrable_log_norm_sub_const 1).add
      (circleIntegrable_log_norm_sub_const 1)
  have hF : CircleIntegrable F 0 1 :=
    (circleIntegrable_const (n * Real.log (h / 2)) 0 1).add hs
  exact (circleIntegrable_congr (c := 0) (R := 1) (f₁ := logBoundary h ρ) (f₂ := F)
    (by intro z hz; simp [F, logBoundary])).2 hF

lemma circleAverage_logBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ)
    (hρ : ∀ i, ‖ρ i‖ = 1) :
    circleAverage (logBoundary h ρ) 0 1 = n * Real.log (h / 2) := by
  let B : Fin n → ℂ → ℝ := fun i z ↦
    Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖
  have hB (i : Fin n) : CircleIntegrable (B i) 0 1 :=
    (circleIntegrable_log_norm_sub_const 1).add
      (circleIntegrable_log_norm_sub_const 1)
  have hsum : CircleIntegrable (fun z ↦ ∑ i, B i z) 0 1 := by
    have hs : CircleIntegrable (∑ i, B i) 0 1 :=
      CircleIntegrable.sum Finset.univ (fun i _ ↦ hB i)
    exact (circleIntegrable_congr (c := 0) (R := 1)
      (f₁ := fun z ↦ ∑ i, B i z) (f₂ := ∑ i, B i)
      (by intro z hz; simp)).2 hs
  rw [show logBoundary h ρ = fun z ↦ n * Real.log (h / 2) + ∑ i, B i z by
    funext z; simp [logBoundary, B]]
  rw [circleAverage_fun_add (circleIntegrable_const _ _ _) hsum,
    circleAverage_const, circleAverage_fun_sum (fun i _ ↦ hB i)]
  have hzero (i : Fin n) : circleAverage (B i) 0 1 = 0 := by
    rw [show B i = fun z ↦ Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖ by
      rfl]
    rw [circleAverage_fun_add (circleIntegrable_log_norm_sub_const 1)
      (circleIntegrable_log_norm_sub_const 1)]
    rw [circleAverage_log_norm_sub_const₁ (hρ i),
      circleAverage_log_norm_sub_const₁ (by simpa using hρ i)]
    simp
  simp_rw [hzero]
  simp

def quadratic (r t : ℝ) : ℝ := 1 - 2 * t * r + r ^ 2

lemma sub_mul_sub_conj_of_norm_eq_one {r : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    ((r : ℂ) - z) * ((r : ℂ) - conj z) = (quadratic r z.re : ℝ) := by
  apply Complex.ext
  · simp only [mul_re, sub_re, ofReal_re, conj_re, sub_im, ofReal_im, conj_im,
      zero_sub, neg_mul, mul_neg, quadratic]
    have hz' := re_sq_add_im_sq_of_norm_eq_one hz
    ring_nf
    nlinarith
  · simp [mul_im]
    ring

lemma quadratic_pos {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : |t| ≤ 1) :
    0 < quadratic r t := by
  rw [abs_le] at ht
  dsimp [quadratic]
  nlinarith [sq_nonneg (1 - r), mul_nonneg hr0 (sub_nonneg.mpr ht.2)]

lemma log_norm_sub_add_log_norm_sub_conj {r : ℝ} {z : ℂ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hz : ‖z‖ = 1) :
    Real.log ‖(r : ℂ) - z‖ + Real.log ‖(r : ℂ) - conj z‖ =
      Real.log (quadratic r z.re) := by
  have hzr : (r : ℂ) ≠ z := by
    intro heq
    have := congrArg norm heq
    simp [hz, abs_of_nonneg hr0] at this
    linarith
  have hzcr : (r : ℂ) ≠ conj z := by
    intro heq
    have := congrArg norm heq
    simp [hz, abs_of_nonneg hr0] at this
    linarith
  rw [← Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzr))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzcr)),
    ← Complex.norm_mul, sub_mul_sub_conj_of_norm_eq_one hz, Complex.norm_real,
    Real.norm_eq_abs,
    abs_of_pos (quadratic_pos hr0 hr1 (by simpa [hz] using Complex.abs_re_le_norm z))]

lemma circleAverage_kernel_mul_log {r : ℝ} {z : ℂ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hz : ‖z‖ = 1) :
    circleAverage (fun w ↦ kernel r w * Real.log ‖w - z‖) 0 1 =
      Real.log ‖(r : ℂ) - z‖ := by
  apply circleAverage_re_herglotzRieszKernel_mul_log
  · simpa [mem_sphere_iff_norm] using hz
  · simp [abs_of_nonneg hr0, hr1]

lemma circleAverage_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleAverage (kernel r) 0 1 = 1 := by
  have hw : (r : ℂ) ∈ ball 0 1 := by
    simp [abs_of_nonneg hr0, hr1]
  have hf : InnerProductSpace.HarmonicContOnCl (fun _ : ℂ ↦ (1 : ℝ)) (ball 0 1) :=
    InnerProductSpace.harmonicContOnCl_const
  change circleAverage (fun z ↦ kernel r z) 0 1 = 1
  have heq : (fun z ↦ kernel r z) =
      ((Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) • (fun _ : ℂ ↦ (1 : ℝ))) := by
    funext z
    simp [kernel]
  rw [heq]
  exact hf.circleAverage_re_herglotzRieszKernel_smul hw

lemma continuousOn_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (kernel r) (sphere 0 |(1 : ℝ)|) := by
  have hw : (r : ℂ) ∈ ball 0 1 := by
    simp [abs_of_nonneg hr0, hr1]
  exact Complex.continuous_re.comp_continuousOn
    (continuousOn_herglotzRieszKernel_sphere hw)

lemma circleAverage_kernel_mul_logBoundary {n : ℕ} {r h : ℝ} (ρ : Fin n → ℂ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ : ∀ i, ‖ρ i‖ = 1) :
    circleAverage (fun z ↦ kernel r z * logBoundary h ρ z) 0 1 =
      n * Real.log (h / 2) + ∑ i, Real.log (quadratic r (ρ i).re) := by
  let A : ℝ := n * Real.log (h / 2)
  let B : Fin n → ℂ → ℝ := fun i z ↦
    Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖
  have hB (i : Fin n) : CircleIntegrable (B i) 0 1 :=
    (circleIntegrable_log_norm_sub_const 1).add
      (circleIntegrable_log_norm_sub_const 1)
  have hk := continuousOn_kernel hr0 hr1
  have hkB (i : Fin n) : CircleIntegrable (fun z ↦ kernel r z * B i z) 0 1 :=
    (hB i).continuousOn_mul hk
  rw [show (fun z ↦ kernel r z * logBoundary h ρ z) =
      (fun z ↦ kernel r z * A) + ∑ i, (fun z ↦ kernel r z * B i z) by
    ext z
    simp [A, B, logBoundary, mul_add, Finset.mul_sum]]
  have hKA : CircleIntegrable (fun z ↦ kernel r z * A) 0 1 :=
    (hk.circleIntegrable').mul_continuousOn continuousOn_const
  have hKS : CircleIntegrable (∑ i, (fun z ↦ kernel r z * B i z)) 0 1 :=
    CircleIntegrable.sum Finset.univ (fun i _ ↦ hkB i)
  rw [circleAverage_add (f₁ := fun z ↦ kernel r z * A)
      (f₂ := ∑ i, (fun z ↦ kernel r z * B i z)) hKA hKS,
    circleAverage_sum (fun i _ ↦ hkB i)]
  have hconst : circleAverage (fun z ↦ kernel r z * A) 0 1 = A := by
    rw [circleAverage_congr_sphere (f₂ := fun z ↦ A • kernel r z) (by intro z hz; simp [mul_comm]),
      circleAverage_fun_smul, circleAverage_kernel hr0 hr1, smul_eq_mul, mul_one]
  rw [hconst]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (fun z ↦ kernel r z * B i z) =
      (fun z ↦ kernel r z * Real.log ‖z - ρ i‖) +
        (fun z ↦ kernel r z * Real.log ‖z - conj (ρ i)‖) by
    ext z; simp [B, mul_add]]
  rw [circleAverage_add
      (f₁ := fun z ↦ kernel r z * Real.log ‖z - ρ i‖)
      (f₂ := fun z ↦ kernel r z * Real.log ‖z - conj (ρ i)‖)
      ((circleIntegrable_log_norm_sub_const 1).continuousOn_mul hk)
      ((circleIntegrable_log_norm_sub_const 1).continuousOn_mul hk),
    circleAverage_kernel_mul_log hr0 hr1 (hρ i),
    circleAverage_kernel_mul_log hr0 hr1 (by simpa using hρ i),
    log_norm_sub_add_log_norm_sub_conj hr0 hr1 (hρ i)]

lemma continuousOn_weight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (weight r) (sphere 0 |(1 : ℝ)|) := by
  exact (continuousOn_kernel hr0 hr1).sub continuousOn_const

lemma circleAverage_weight_mul_logBoundary {n : ℕ} {r h : ℝ} (ρ : Fin n → ℂ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ : ∀ i, ‖ρ i‖ = 1) :
    circleAverage (fun z ↦ weight r z * logBoundary h ρ z) 0 1 =
      (1 - kernelLower r) * (n * Real.log (h / 2)) +
        ∑ i, Real.log (quadratic r (ρ i).re) := by
  have hL := circleIntegrable_logBoundary h ρ
  have hk := continuousOn_kernel hr0 hr1
  rw [show (fun z ↦ weight r z * logBoundary h ρ z) =
      (fun z ↦ kernel r z * logBoundary h ρ z) -
        (fun z ↦ kernelLower r * logBoundary h ρ z) by
    ext z; simp [weight]; ring]
  have hkL : CircleIntegrable (fun z ↦ kernel r z * logBoundary h ρ z) 0 1 :=
    hL.continuousOn_mul hk
  have hcL : CircleIntegrable (fun z ↦ kernelLower r * logBoundary h ρ z) 0 1 :=
    hL.const_smul
  have hcavg : circleAverage (fun z ↦ kernelLower r * logBoundary h ρ z) 0 1 =
      kernelLower r * circleAverage (logBoundary h ρ) 0 1 := by
    change circleAverage (fun z ↦ kernelLower r • logBoundary h ρ z) 0 1 = _
    rw [circleAverage_fun_smul]
    rfl
  rw [circleAverage_sub (f₁ := fun z ↦ kernel r z * logBoundary h ρ z)
      (f₂ := fun z ↦ kernelLower r * logBoundary h ρ z) hkL hcL,
    circleAverage_kernel_mul_logBoundary ρ hr0 hr1 hρ,
    hcavg, circleAverage_logBoundary h ρ hρ]
  ring

lemma weight_nonneg_on_unitSphere {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ sphere 0 1) : 0 ≤ weight r z := by
  have hw : (r : ℂ) ∈ ball 0 1 := by
    simp [abs_of_nonneg hr0, hr1]
  have := le_re_herglotzRieszKernel (w := (r : ℂ)) hz hw
  simpa [weight, kernel, kernelLower, herglotzRieszKernel_def, abs_of_nonneg hr0] using this

noncomputable def modifiedLogBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) (z : ℂ) : ℝ :=
  by
    classical
    exact if z ∈ exceptional ρ then 0 else logBoundary h ρ z

lemma modifiedLogBoundary_eventuallyEq {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) :
    modifiedLogBoundary h ρ =ᶠ[codiscreteWithin (sphere 0 |(1 : ℝ)|)] logBoundary h ρ := by
  classical
  filter_upwards [compl_finite_mem_codiscreteWithin (exceptional_finite ρ)] with z hz
  have hzn : z ∉ exceptional ρ := by simpa using hz
  simp [modifiedLogBoundary, hzn]

lemma circleIntegrable_modifiedLogBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) :
    CircleIntegrable (modifiedLogBoundary h ρ) 0 1 :=
  (circleIntegrable_logBoundary h ρ).congr_codiscreteWithin
    (modifiedLogBoundary_eventuallyEq h ρ).symm

lemma weighted_boundary_inequality {n : ℕ} {r h : ℝ} (ρ : Fin n → ℂ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ : ∀ i, ‖ρ i‖ = 1)
    (hlog : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ exceptional ρ → logBoundary h ρ z ≤ 0) :
    (1 - kernelLower r) * (n * Real.log (h / 2)) +
        ∑ i, Real.log (quadratic r (ρ i).re) ≤ 0 := by
  have hmod := circleIntegrable_modifiedLogBoundary h ρ
  have hwcont := continuousOn_weight hr0 hr1
  have havg : circleAverage (fun z ↦ weight r z * modifiedLogBoundary h ρ z) 0 1 ≤ 0 := by
    apply circleAverage_mono_on_of_le_circle (hmod.continuousOn_mul hwcont)
    intro z hz
    by_cases he : z ∈ exceptional ρ
    · simp [modifiedLogBoundary, he]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (weight_nonneg_on_unitSphere (r := r) hr0 hr1 (by simpa using hz))
        (by simpa [modifiedLogBoundary, he] using hlog z (by simpa using hz) he)
  rw [circleAverage_congr_codiscreteWithin (hR := one_ne_zero)
      (f₂ := fun z ↦ weight r z * logBoundary h ρ z) (by
        filter_upwards [modifiedLogBoundary_eventuallyEq h ρ] with z hz
        simp [hz]),
    circleAverage_weight_mul_logBoundary ρ hr0 hr1 hρ] at havg
  exact havg

lemma log_abs_re_sub_eq {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1)
    (hne : z.re ≠ ρ.re) :
    Real.log |z.re - ρ.re| =
      Real.log ‖z - ρ‖ + Real.log ‖z - conj ρ‖ - Real.log 2 := by
  have ha : 0 < |z.re - ρ.re| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h₁ : z - ρ ≠ 0 := by
    intro he
    apply hne
    simpa using congrArg Complex.re (sub_eq_zero.mp he)
  have h₂ : z - conj ρ ≠ 0 := by
    intro he
    apply hne
    have := congrArg Complex.re (sub_eq_zero.mp he)
    simpa using this
  have heq : |z.re - ρ.re| = (‖z - ρ‖ * ‖z - conj ρ‖) / 2 := by
    rw [norm_mul_sub_conj hz hρ]
    ring
  rw [heq, Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr h₁)
      (norm_ne_zero_iff.mpr h₂)) two_ne_zero,
    Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂)]

lemma logBoundary_nonpos_of_prod_le {n : ℕ} {h : ℝ} (ρ : Fin n → ℂ)
    (hh : 0 < h) (hρ : ∀ i, ‖ρ i‖ = 1)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1,
      h ^ n * ∏ i, |z.re - (ρ i).re| ≤ 1) :
    ∀ z ∈ sphere (0 : ℂ) 1, z ∉ exceptional ρ → logBoundary h ρ z ≤ 0 := by
  intro z hz hex
  have hzn : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
  have hne (i : Fin n) : z.re ≠ (ρ i).re :=
    re_ne_of_notMem_exceptional hzn hρ hex i
  have hprodpos : 0 < ∏ i, |z.re - (ρ i).re| := by
    apply Finset.prod_pos
    intro i hi
    exact abs_pos.mpr (sub_ne_zero.mpr (hne i))
  have hlogprod : Real.log (h ^ n * ∏ i, |z.re - (ρ i).re|) ≤ 0 := by
    simpa using Real.log_le_log (mul_pos (pow_pos hh n) hprodpos) (hbound z hz)
  rw [Real.log_mul (pow_ne_zero n hh.ne') (ne_of_gt hprodpos), Real.log_pow,
    Real.log_prod (fun i _ ↦ (abs_ne_zero.mpr (sub_ne_zero.mpr (hne i))))] at hlogprod
  calc
    logBoundary h ρ z = n * Real.log h + ∑ i, Real.log |z.re - (ρ i).re| := by
      simp only [logBoundary]
      rw [Real.log_div hh.ne' two_ne_zero]
      simp_rw [log_abs_re_sub_eq hzn (hρ _) (hne _)]
      simp [Finset.sum_sub_distrib]
      ring
    _ ≤ 0 := hlogprod

lemma tendsto_weighted_log_quadratic (t : ℝ) :
    Tendsto (fun r : ℝ ↦ -(1 + r) / (2 * r) * Real.log (quadratic r t))
      (nhdsWithin 0 (Ioi 0)) (nhds t) := by
  have hq : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r * t + r ^ 2) (-2 * t) 0 := by
    have hone : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    have hid : HasDerivAt (fun r : ℝ ↦ r) 1 0 := hasDerivAt_id' 0
    convert! (hone.sub ((hid.const_mul 2).mul_const t)).add (hid.pow 2) using 1
    all_goals ring
  have hlog : HasDerivAt
      (fun r : ℝ ↦ Real.log (1 - 2 * r * t + r ^ 2)) (-2 * t) 0 := by
    have hne : (1 - 2 * (0 : ℝ) * t + 0 ^ 2) ≠ 0 := by norm_num
    convert! (Real.hasDerivAt_log hne).comp 0 hq using 1
    all_goals norm_num
  have hslope : Tendsto
      (fun r : ℝ ↦ r⁻¹ * Real.log (1 - 2 * r * t + r ^ 2))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (-2 * t)) := by
    simpa [smul_eq_mul] using hlog.tendsto_slope_zero
  have hhalf := hslope.const_mul (1 / 2 : ℝ)
  have heq :
      (fun r : ℝ ↦ (1 / 2 : ℝ) * (r⁻¹ * Real.log (1 - 2 * r * t + r ^ 2)))
        =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
      (fun r : ℝ ↦ Real.log (1 - 2 * r * t + r ^ 2) / (2 * r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hr
    field_simp
  have hbase : Tendsto
      (fun r : ℝ ↦ Real.log (1 - 2 * r * t + r ^ 2) / (2 * r))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (-t)) := by
    convert hhalf.congr' heq using 1
    all_goals ring_nf
  have hbaseR := hbase.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hfac0 : Tendsto (fun r : ℝ ↦ -(1 + r)) (nhds 0) (nhds (-1)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ -(1 + r)) 0 := by fun_prop
    have ht : Tendsto (fun r : ℝ ↦ -(1 + r)) (nhds 0)
        (nhds (-(1 + (0 : ℝ)))) := hc
    simpa using ht
  have hfac : Tendsto (fun r : ℝ ↦ -(1 + r)) (nhdsWithin 0 (Ioi 0)) (nhds (-1)) :=
    hfac0.mono_left
      (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
  have hout := hfac.mul hbaseR
  have hevent :
      (fun r : ℝ ↦ -(1 + r) *
          (Real.log (1 - 2 * r * t + r ^ 2) / (2 * r))) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun r : ℝ ↦ -(1 + r) / (2 * r) * Real.log (quadratic r t)) := by
    filter_upwards with r
    rw [quadratic]
    ring_nf
  have htarget := hout.congr' hevent
  convert htarget using 1
  all_goals ring_nf

theorem weighted_jensen {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) (ρ : Fin n → ℂ)
    (hρ : ∀ i, ‖ρ i‖ = 1)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1,
      h ^ n * ∏ i, |z.re - (ρ i).re| ≤ 1) :
    Real.log (h / 2) ≤ (∑ i, (ρ i).re) / n := by
  let G : ℝ → ℝ := fun r ↦
    (∑ i, (-(1 + r) / (2 * r) * Real.log (quadratic r (ρ i).re))) / n
  have hG : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds ((∑ i, (ρ i).re) / n)) := by
    apply Tendsto.div_const
    exact tendsto_finsetSum Finset.univ (fun i _ ↦ tendsto_weighted_log_quadratic (ρ i).re)
  apply ge_of_tendsto hG
  have hIio : Iio (1 : ℝ) ∈ nhdsWithin 0 (Ioi 0) :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)) inter_subset_right
  filter_upwards [self_mem_nhdsWithin, hIio] with r hr0 hr1
  have hr0' : 0 < r := hr0
  have hineq := weighted_boundary_inequality ρ hr0'.le hr1 hρ
    (logBoundary_nonpos_of_prod_le ρ hh hρ hbound)
  have hk : 1 - kernelLower r = 2 * r / (1 + r) := by
    dsimp [kernelLower]
    field_simp
    ring
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (1 - kernelLower r) * (n : ℝ) := by
    rw [hk]
    positivity
  have hfirst : Real.log (h / 2) ≤
      -(∑ i, Real.log (quadratic r (ρ i).re)) /
        ((1 - kernelLower r) * (n : ℝ)) := by
    rw [le_div_iff₀ hden]
    nlinarith
  calc
    Real.log (h / 2) ≤
        -(∑ i, Real.log (quadratic r (ρ i).re)) /
          ((1 - kernelLower r) * (n : ℝ)) := hfirst
    _ = G r := by
      dsimp [G]
      rw [hk]
      field_simp
      calc
        -((∑ i, Real.log (quadratic r (ρ i).re)) * (1 + r)) =
            ∑ i, -(Real.log (quadratic r (ρ i).re) * (1 + r)) := by
          rw [Finset.sum_mul, Finset.sum_neg_distrib]
        _ = 2 * r * ∑ i, -((1 + r) * Real.log (quadratic r (ρ i).re) / (2 * r)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          field_simp

/--
Weighted Jensen estimate used in Pommerenke's radius-two argument.  The family `t` is a finite
multiset represented by `Fin n → ℝ`.
-/
theorem weighted_jensen_real {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1,
      h ^ n * ∏ i, |z.re - t i| ≤ 1) :
    Real.log (h / 2) ≤ (∑ i, t i) / n := by
  let ρ : Fin n → ℂ := fun i ↦ unitLift (t i)
  have hρ : ∀ i, ‖ρ i‖ = 1 := fun i ↦ norm_unitLift (ht i)
  simpa [ρ] using weighted_jensen hn hh ρ hρ (by simpa [ρ] using hbound)

/-- A monic product with real roots in an interval and bounded by one has its right endpoint
at distance at most two from the average of its roots. -/
theorem right_endpoint_sub_average_le_two {n : ℕ} (hn : 0 < n) {A B : ℝ} (hAB : A < B)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc A B)
    (hbound : ∀ y ∈ Icc A B, ∏ i, |y - x i| ≤ 1) :
    B - (∑ i, x i) / n ≤ 2 := by
  let h : ℝ := (B - A) / 2
  let m : ℝ := (A + B) / 2
  let t : Fin n → ℝ := fun i ↦ (x i - m) / h
  have hh : 0 < h := by dsimp [h]; linarith
  have ht : ∀ i, |t i| ≤ 1 := by
    intro i
    rw [abs_le]
    have hi := hx i
    dsimp [t, m, h]
    constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith [hi.1, hi.2]
    · rw [div_le_iff₀ (by linarith)]
      linarith [hi.1, hi.2]
  have hfac (z : ℂ) (i : Fin n) :
      h * |z.re - t i| = |m + h * z.re - x i| := by
    calc
      h * |z.re - t i| = |h| * |z.re - t i| := by rw [abs_of_pos hh]
      _ = |h * (z.re - t i)| := (abs_mul _ _).symm
      _ = |m + h * z.re - x i| := by
        congr 1
        dsimp [t]
        field_simp [hh.ne']
        ring
  have hcircle : ∀ z ∈ sphere (0 : ℂ) 1,
      h ^ n * ∏ i, |z.re - t i| ≤ 1 := by
    intro z hz
    have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
    have hz_re : |z.re| ≤ 1 := by simpa [hz_norm] using Complex.abs_re_le_norm z
    have hy : m + h * z.re ∈ Icc A B := by
      rw [abs_le] at hz_re
      dsimp [m, h]
      constructor <;> nlinarith
    calc
      h ^ n * ∏ i, |z.re - t i| = ∏ i, (h * |z.re - t i|) := by
        rw [Finset.prod_mul_distrib]
        simp
      _ = ∏ i, |m + h * z.re - x i| := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hfac z i
      _ ≤ 1 := hbound _ hy
  have hJ := weighted_jensen_real hn hh t ht hcircle
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have havg : (∑ i, t i) / (n : ℝ) = ((∑ i, x i) / (n : ℝ) - m) / h := by
    dsimp [t]
    rw [← Finset.sum_div]
    field_simp
    simp [Finset.sum_sub_distrib]
    ring
  rw [havg] at hJ
  have hdist : B - (∑ i, x i) / (n : ℝ) ≤ h * (1 - Real.log (h / 2)) := by
    have hBm : B = m + h := by dsimp [m, h]; ring
    rw [hBm]
    rw [le_div_iff₀ hh] at hJ
    nlinarith
  have hs : 0 < h / 2 := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hs
  calc
    B - (∑ i, x i) / (n : ℝ) ≤ h * (1 - Real.log (h / 2)) := hdist
    _ ≤ h * (1 - (1 - (h / 2)⁻¹)) := by gcongr
    _ = 2 := by field_simp; ring

end JensenWeight

end
end

/-! ### Upstream module `ErdosProblems/Erdos1046.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 1046.
https://www.erdosproblems.com/forum/thread/1046

Informal authors:
- Christian Pommerenke

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos1046.md
-/
/-
Copyright (c) 2026 The LeanProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The LeanProofs contributors
-/

/-!
# Erdős Problem 1046

Pommerenke's theorem that the connected open lemniscate of a monic complex
polynomial is contained in a disk of radius `2`.
-/

open _root_.Filter _root_.MeasureTheory Metric _root_.Polynomial _root_.Real _root_.Set _root_.Topology
open scoped BigOperators ComplexConjugate

section

/-- The open unit lemniscate of a complex polynomial. -/
def lemniscate (f : ℂ[X]) : Set ℂ := {z | ‖f.eval z‖ < 1}

/-- The corresponding closed unit lemniscate. -/
def closedLemniscate (f : ℂ[X]) : Set ℂ := {z | ‖f.eval z‖ ≤ 1}

/-- The centroid of the roots, counted with multiplicity. -/
noncomputable def rootCentroid (f : ℂ[X]) : ℂ :=
  f.roots.sum / (f.natDegree : ℂ)

lemma isOpen_lemniscate (f : ℂ[X]) : IsOpen (lemniscate f) := by
  exact isOpen_lt (continuous_norm.comp f.continuous) continuous_const

lemma open_subset_ball_of_subset_closedBall {s : Set ℂ} {c : ℂ}
    (hs : IsOpen s) (hsub : s ⊆ Metric.closedBall c 2) :
    s ⊆ Metric.ball c 2 := by
  rw [← interior_closedBall c (by norm_num : (2 : ℝ) ≠ 0)]
  exact interior_maximal hsub hs

lemma natDegree_pos_of_isConnected_lemniscate (f : ℂ[X]) (hf : f.Monic)
    (hE : IsConnected (lemniscate f)) : 0 < f.natDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro hdeg
  have hone : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg
  have hempty : lemniscate f = ∅ := by
    ext z
    simp [lemniscate, hone]
  rw [hempty] at hE
  exact Set.not_nonempty_empty hE.nonempty

lemma card_roots_eq_natDegree (f : ℂ[X]) : f.roots.card = f.natDegree := by
  exact (IsAlgClosed.splits f).natDegree_eq_card_roots.symm

lemma eval_eq_prod_roots_of_monic (f : ℂ[X]) (hf : f.Monic) (z : ℂ) :
    f.eval z = (f.roots.map fun a => z - a).prod := by
  exact (IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf z

lemma rootCentroid_eq_neg_nextCoeff_div_natDegree (f : ℂ[X]) (hf : f.Monic) :
    rootCentroid f = -f.nextCoeff / (f.natDegree : ℂ) := by
  rw [rootCentroid, (IsAlgClosed.splits f).nextCoeff_eq_neg_sum_roots_of_monic hf]
  simp

lemma sum_projected_roots (f : ℂ[X]) (u : ℂ) :
    (f.roots.map fun z => (z * star u).re).sum = (f.roots.sum * star u).re := by
  let p : ℂ →+ ℝ :=
    { toFun := fun z => (z * star u).re
      map_zero' := by simp
      map_add' := by intro x y; simp [add_mul] }
  exact (map_multiset_sum p f.roots).symm

lemma projected_roots_average_eq (f : ℂ[X]) (u : ℂ) :
    (f.roots.map fun z => (z * star u).re).sum / (f.natDegree : ℝ) =
      (rootCentroid f * star u).re := by
  rw [sum_projected_roots, rootCentroid, div_mul_eq_mul_div]
  rw [show (f.natDegree : ℂ) = ((f.natDegree : ℝ) : ℂ) by norm_cast]
  rw [Complex.div_ofReal_re]

lemma projected_roots_average_eq_card (f : ℂ[X]) (u : ℂ) :
    (f.roots.map fun z => (z * star u).re).sum / (f.roots.card : ℝ) =
      (rootCentroid f * star u).re := by
  rw [card_roots_eq_natDegree]
  exact projected_roots_average_eq f u

/-- Orthogonal projection onto the real axis in the unit direction `u`. -/
def projection (u z : ℂ) : ℝ := (conj u * z).re

lemma continuous_projection (u : ℂ) : Continuous (projection u) := by
  exact Complex.continuous_re.comp (continuous_const.mul continuous_id)

lemma root_mem_lemniscate {f : ℂ[X]} (hf : f.Monic) {r : ℂ} (hr : r ∈ f.roots) :
    r ∈ lemniscate f := by
  have hr0 : f.eval r = 0 := (Polynomial.mem_roots hf.ne_zero).mp hr
  simp [lemniscate, hr0]

lemma isConnected_projection_image {f : ℂ[X]} (hE : IsConnected (lemniscate f)) (u : ℂ) :
    IsConnected (projection u '' lemniscate f) := by
  exact hE.image _ (continuous_projection u).continuousOn

lemma projection_sub_le_norm (u w r : ℂ) (hu : ‖u‖ = 1) :
    |projection u w - projection u r| ≤ ‖w - r‖ := by
  calc
    |projection u w - projection u r| = |(conj u * (w - r)).re| := by
      simp only [projection, mul_sub, Complex.sub_re]
    _ ≤ ‖conj u * (w - r)‖ := Complex.abs_re_le_norm _
    _ = ‖w - r‖ := by simp [hu]

lemma projected_roots_product_le {f : ℂ[X]} (hf : f.Monic) (u w : ℂ) (hu : ‖u‖ = 1) :
    ‖∏ r ∈ f.roots.toFinset,
        (projection u w - projection u r) ^ (f.roots.count r)‖ ≤ ‖f.eval w‖ := by
  have hfactor :
      f.eval w = ∏ r ∈ f.roots.toFinset, (w - r) ^ (f.roots.count r) := by
    have hp : f = ∏ r ∈ f.roots.toFinset,
        (Polynomial.X - Polynomial.C r) ^ (f.roots.count r) := by
      convert (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
      simp [Finset.prod_multiset_map_count]
    simpa [Polynomial.eval_prod] using congr_arg (Polynomial.eval w) hp
  rw [hfactor]
  simp only [norm_prod, norm_pow, Real.norm_eq_abs]
  exact Finset.prod_le_prod (fun _ _ => pow_nonneg (abs_nonneg _) _) fun r hr =>
    pow_le_pow_left₀ (abs_nonneg _) (projection_sub_le_norm u w r hu) _

lemma projected_roots_product_lt_one_of_mem_image {f : ℂ[X]} (hf : f.Monic)
    (u : ℂ) (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ projection u '' lemniscate f) :
    ‖∏ r ∈ f.roots.toFinset,
        (t - projection u r) ^ (f.roots.count r)‖ < 1 := by
  obtain ⟨w, hw, rfl⟩ := ht
  exact (projected_roots_product_le hf u w hu).trans_lt hw

lemma exists_projection_bracket {f : ℂ[X]} (hf : f.Monic)
    (hE : IsConnected (lemniscate f)) {z : ℂ} (hz : z ∈ lemniscate f)
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ A B : ℝ,
      A < B ∧
      A ∈ projection u '' lemniscate f ∧
      B ∈ projection u '' lemniscate f ∧
      Set.Icc A B ⊆ projection u '' lemniscate f ∧
      A < projection u z ∧ projection u z < B ∧
      ∀ r ∈ f.roots, A < projection u r ∧ projection u r < B := by
  let T : Finset ℝ := insert (projection u z) (f.roots.toFinset.image (projection u))
  have hT : T.Nonempty := ⟨projection u z, Finset.mem_insert_self _ _⟩
  have hT_image : ∀ t ∈ T, t ∈ projection u '' lemniscate f := by
    intro t ht
    rw [Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · exact ⟨z, hz, rfl⟩
    · rw [Finset.mem_image] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      exact ⟨r, root_mem_lemniscate hf (Multiset.mem_toFinset.mp hr), rfl⟩
  let a : ℝ := T.min' hT
  let b : ℝ := T.max' hT
  have haT : a ∈ T := Finset.min'_mem T hT
  have hbT : b ∈ T := Finset.max'_mem T hT
  obtain ⟨wa, hwaE, hwa_proj⟩ := hT_image a haT
  obtain ⟨wb, hwbE, hwb_proj⟩ := hT_image b hbT
  have hopen : IsOpen (lemniscate f) := isOpen_lemniscate f
  obtain ⟨εa, hεa, hballa⟩ := Metric.isOpen_iff.mp hopen wa hwaE
  obtain ⟨εb, hεb, hballb⟩ := Metric.isOpen_iff.mp hopen wb hwbE
  let A : ℝ := a - εa / 2
  let B : ℝ := b + εb / 2
  let wa' : ℂ := wa - u * (εa / 2 : ℝ)
  let wb' : ℂ := wb + u * (εb / 2 : ℝ)
  have hwa'E : wa' ∈ lemniscate f := by
    apply hballa
    calc
      dist wa' wa = εa / 2 := by simp [wa', hu, abs_of_pos hεa]
      _ < εa := half_lt_self hεa
  have hwb'E : wb' ∈ lemniscate f := by
    apply hballb
    calc
      dist wb' wb = εb / 2 := by simp [wb', hu, abs_of_pos hεb]
      _ < εb := half_lt_self hεb
  have hproj_wa' : projection u wa' = A := by
    dsimp [A]
    rw [← hwa_proj]
    simp [wa', projection, mul_sub, ← mul_assoc, Complex.conj_mul', hu]
  have hproj_wb' : projection u wb' = B := by
    dsimp [B]
    rw [← hwb_proj]
    simp [wb', projection, mul_add, ← mul_assoc, Complex.conj_mul', hu]
  have hA_image : A ∈ projection u '' lemniscate f := ⟨wa', hwa'E, hproj_wa'⟩
  have hB_image : B ∈ projection u '' lemniscate f := ⟨wb', hwb'E, hproj_wb'⟩
  have hA_lt_all : ∀ t ∈ T, A < t := by
    intro t ht
    have hat : a ≤ t := Finset.min'_le T t ht
    dsimp [A]
    exact (sub_lt_self a (half_pos hεa)).trans_le hat
  have hall_lt_B : ∀ t ∈ T, t < B := by
    intro t ht
    have htb : t ≤ b := Finset.le_max' T t ht
    dsimp [B]
    exact htb.trans_lt (lt_add_of_pos_right b (half_pos hεb))
  have hzT : projection u z ∈ T := Finset.mem_insert_self _ _
  have hAz : A < projection u z := hA_lt_all _ hzT
  have hzB : projection u z < B := hall_lt_B _ hzT
  refine ⟨A, B, hAz.trans hzB, hA_image, hB_image,
    (isConnected_projection_image hE u).Icc_subset hA_image hB_image,
    hAz, hzB, ?_⟩
  intro r hr
  have hrT : projection u r ∈ T := by
    rw [Finset.mem_insert]
    right
    exact Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩
  exact ⟨hA_lt_all _ hrT, hall_lt_B _ hrT⟩

lemma fin_prod_multiset_occurrences {α β : Type*} [DecidableEq α] [CommMonoid β]
    (m : Multiset α) (g : α → β) :
    (∏ i : Fin (Fintype.card m), g (((Fintype.equivFin m).symm i : m) : α)) =
      (m.map g).prod := by
  calc
    _ = ∏ j : m, g (j : α) :=
      Fintype.prod_equiv (Fintype.equivFin m).symm _ _ (fun _ => rfl)
    _ = _ := by
      change ((Finset.univ : Finset m).val.map (fun j : m => g (j : α))).prod = _
      exact congrArg Multiset.prod (Multiset.map_univ m g)

lemma fin_sum_multiset_occurrences {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (m : Multiset α) (g : α → β) :
    (∑ i : Fin (Fintype.card m), g (((Fintype.equivFin m).symm i : m) : α)) =
      (m.map g).sum := by
  calc
    _ = ∑ j : m, g (j : α) :=
      Fintype.sum_equiv (Fintype.equivFin m).symm _ _ (fun _ => rfl)
    _ = _ := by
      change ((Finset.univ : Finset m).val.map (fun j : m => g (j : α))).sum = _
      exact congrArg Multiset.sum (Multiset.map_univ m g)

/-- The one-dimensional estimate after projecting the connected lemniscate in a unit
direction.  Roots are enumerated with multiplicity by the type associated to `f.roots`. -/
lemma projection_sub_centroid_le_two (f : ℂ[X]) (hf : f.Monic)
    (hE : IsConnected (lemniscate f)) {z : ℂ} (hz : z ∈ lemniscate f)
    (u : ℂ) (hu : ‖u‖ = 1) :
    projection u z - projection u (rootCentroid f) ≤ 2 := by
  obtain ⟨A, B, hAB, hA, hB, hIcc, hAz, hzB, hroots⟩ :=
    exists_projection_bracket hf hE hz u hu
  let e : Fin (Fintype.card f.roots) ≃ f.roots := (Fintype.equivFin f.roots).symm
  let x : Fin (Fintype.card f.roots) → ℝ := fun i ↦ projection u (e i : ℂ)
  have hn : 0 < Fintype.card f.roots := by
    simpa using (show 0 < f.roots.card by
      rw [card_roots_eq_natDegree]
      exact natDegree_pos_of_isConnected_lemniscate f hf hE)
  have hx : ∀ i, x i ∈ Icc A B := by
    intro i
    have hi := hroots (e i : ℂ) (Multiset.coe_mem (x := e i))
    exact ⟨hi.1.le, hi.2.le⟩
  have hbound : ∀ y ∈ Icc A B, ∏ i, |y - x i| ≤ 1 := by
    intro y hy
    have hlt := projected_roots_product_lt_one_of_mem_image hf u hu (hIcc hy)
    apply le_of_lt
    calc
      (∏ i, |y - x i|) =
          (f.roots.map fun r ↦ |y - projection u r|).prod := by
            simpa [x, e] using
              fin_prod_multiset_occurrences f.roots (fun r ↦ |y - projection u r|)
      _ = ∏ r ∈ f.roots.toFinset,
          |y - projection u r| ^ f.roots.count r :=
            Finset.prod_multiset_map_count f.roots _
      _ = ‖∏ r ∈ f.roots.toFinset,
          (y - projection u r) ^ f.roots.count r‖ := by
            simp only [norm_prod, norm_pow, Real.norm_eq_abs]
      _ < 1 := hlt
  have hend := JensenWeight.right_endpoint_sub_average_le_two hn hAB x hx hbound
  have hsum : (∑ i, x i) =
      (f.roots.map fun r ↦ projection u r).sum := by
    simpa [x, e] using
      fin_sum_multiset_occurrences f.roots (fun r ↦ projection u r)
  have hmean : (∑ i, x i) / (Fintype.card f.roots : ℝ) =
      projection u (rootCentroid f) := by
    rw [hsum]
    simpa [projection, mul_comm] using projected_roots_average_eq_card f u
  rw [hmean] at hend
  linarith

/-- Pommerenke's stronger conclusion with the center fixed to be the centroid of the roots. -/
theorem pommerenke_centroid_closed_bound (f : ℂ[X]) (hf : f.Monic)
    (hE : IsConnected (lemniscate f)) :
    lemniscate f ⊆ Metric.closedBall (rootCentroid f) 2 := by
  intro z hz
  by_cases hzc : z = rootCentroid f
  · simp [hzc]
  · let d : ℂ := z - rootCentroid f
    have hd : d ≠ 0 := by simpa [d, sub_ne_zero] using hzc
    have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let u : ℂ := d / (‖d‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      simp [u, hdnorm.ne']
    have hproj : projection u z - projection u (rootCentroid f) = ‖d‖ := by
      rw [show projection u z - projection u (rootCentroid f) =
          (conj u * d).re by simp [projection, d, mul_sub]]
      dsimp [u]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
        sub_neg_eq_add]
      have hre : (d / (‖d‖ : ℂ)).re = d.re / ‖d‖ := by
        exact Complex.div_ofReal_re d ‖d‖
      have him : (d / (‖d‖ : ℂ)).im = d.im / ‖d‖ := by
        exact Complex.div_ofReal_im d ‖d‖
      rw [hre, him]
      have hs : d.re * d.re + d.im * d.im = ‖d‖ ^ 2 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      field_simp [hdnorm.ne']
      nlinarith
    have hle := projection_sub_centroid_le_two f hf hE hz u hu
    rw [hproj] at hle
    simpa [mem_closedBall, dist_eq_norm, d] using hle

/-- The open lemniscate lies in the open radius-two disk centered at the root centroid. -/
theorem pommerenke_centroid_bound (f : ℂ[X]) (hf : f.Monic)
    (hE : IsConnected (lemniscate f)) :
    lemniscate f ⊆ Metric.ball (rootCentroid f) 2 :=
  open_subset_ball_of_subset_closedBall (isOpen_lemniscate f)
    (pommerenke_centroid_closed_bound f hf hE)

/-- Erdős Problem 1046: every connected monic polynomial lemniscate is contained in a disk
of radius two. -/
theorem erdos_1046 (f : ℂ[X]) (hf : f.Monic)
    (hE : IsConnected (lemniscate f)) :
    ∃ c : ℂ, lemniscate f ⊆ Metric.ball c 2 :=
  ⟨rootCentroid f, pommerenke_centroid_bound f hf hE⟩

end

end

#print axioms erdos_1046
-- 'Erdos1046.erdos_1046' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1046
