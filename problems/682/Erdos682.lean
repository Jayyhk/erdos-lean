import Mathlib
set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false

namespace Erdos682

/-
# Erdős Problem 682

Is it true that for almost all $n$ there exists some $m\in (p_n,p_{n+1})$ such that
\[p(m) \geq p_{n+1}-p_n,\]
where $p(m)$ denotes the least prime factor of $m$?

The answer is **yes**, by Gafni and Tao: `erdos_682` shows that the set of such $n$ has natural
density $1$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos682.lean`), with Codex and GPT-5.6
Sol as formal authors; the 51 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_682` does not depend on have been removed.
-/
/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

open _root_.Filter _root_.Real

open _root_.Real in
/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem _root_.Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Sobolev.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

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

noncomputable abbrev nth_prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

open _root_.Filter _root_.Topology

section
variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

open _root_.Asymptotics in
theorem _root_.Asymptotics.IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean` -/

/-! ### Upstream module `PrimeNumberTheoremAnd/SmoothExistence.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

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

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

-- #print axioms WeakPNT

end

/-! ### Upstream module `PrimeNumberTheoremAnd/Consequences.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

set_option lang.lemmaCmd true

open _root_.ArithmeticFunction hiding log
open _root_.Nat hiding log
open _root_.Finset
open BigOperators _root_.Filter _root_.Real _root_.Asymptotics _root_.MeasureTheory _root_.intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega _root_.Chebyshev

lemma th43_b (x : ℝ) (hx : 2 ≤ x) :
    Nat.primeCounting ⌊x⌋₊ =
      θ x / log x + ∫ t in Set.Icc 2 x, θ t / (t * (Real.log t) ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  exact Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

open _root_.Asymptotics in
/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem _root_.Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact Asymptotics.IsEquivalent.sub_isLittleO huv hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · change Tendsto (fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, Λ n) / (⌊x⌋₊ : ℝ))
          atTop (nhds 1)
        simpa [Function.comp_def, Finset.Iic_eq_Icc] using
          Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_ofPred_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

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

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · convert isLittleO_sqrt_mul_log.const_mul_left 2 using 1
    · rfl
    · rfl
    · ext x
      ring
    · ext x
      rfl

theorem chebyshev_asymptotic' :
    ∃ (f : ℝ → ℝ),
      (∀ ε > (0 : ℝ), (f =o[atTop] fun t ↦ ε * t)) ∧
      (∀ (x : ℝ), 2 ≤ x → IntegrableOn f (Set.Icc 2 x)) ∧
      ∀ (x : ℝ), θ x = x + f x := by
  have H := chebyshev_asymptotic
  rw [IsEquivalent, isLittleO_iff] at H
  let f := (fun x ↦ θ x - x)
  have integrable (x : ℝ) (hx : 2 ≤ x) : IntegrableOn f (Set.Icc 2 x) := by
    rw [IntegrableOn]
    refine Integrable.sub ?_ (ContinuousOn.integrableOn_Icc (continuousOn_id' _))
    refine Chebyshev.integrableOn_theta_div_id_mul_log_sq x |>.mul_continuousOn (g' := fun t => t * log t ^ 2)
      (ContinuousOn.mul (continuousOn_id' _) (ContinuousOn.pow (continuousOn_log |>.mono <| by
        rintro t ⟨ht1, _⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith) 2)) isCompact_Icc |>.congr_fun_ae ?_
    simp only [measurableSet_Icc, ae_restrict_eq, EventuallyEq, eventually_inf_principal]
    refine .of_forall fun t ⟨ht1, _⟩ => ?_
    rw [div_mul_cancel₀]
    simpa only [ne_eq, _root_.mul_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      log_eq_zero, _root_.or_self_left, not_or] using ⟨by linarith, by linarith, by linarith⟩
  refine ⟨f, fun ε hε ↦ ?_, integrable, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    specialize @H (c * ε) (mul_pos hc hε)
    simp only [Pi.sub_apply, norm_eq_abs, mul_assoc, eventually_atTop, norm_mul,
      abs_of_pos hε, f] at H ⊢
    exact H
  refine fun r => by simp [f]

theorem chebyshev_asymptotic'' :
    ∃ (f : ℝ → ℝ),
      (∀ ε > (0 : ℝ), (f =o[atTop] fun _ ↦ ε)) ∧
      (∀ (x : ℝ), 2 ≤ x → IntegrableOn f (Set.Icc 2 x)) ∧
      ∀ x > (0 : ℝ), θ x = x + x * (f x) := by
  obtain ⟨f, hf1, inte, hf2⟩ := chebyshev_asymptotic'
  refine ⟨fun t => f t / t, fun ε hε ↦ ?_, ?_, ?_⟩
  · simp only [isLittleO_iff, norm_eq_abs, norm_mul, eventually_atTop,
      norm_div] at hf1 ⊢
    intro r hr
    replace hf1 := hf1 ε hε
    obtain ⟨N, hN⟩ := hf1 hr
    use |N| + 1
    intro x hx
    have hx' : |N| + 1 ≤ |x| := by rwa [abs_of_nonneg (a := x) (le_trans (by positivity) hx)]
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hx'), mul_assoc]
    exact hN x (le_trans (le_trans (le_abs_self N) (by linarith)) hx)

  · intro x hx
    refine inte x hx |>.mul_continuousOn (g' := fun t : ℝ => t⁻¹)
      (continuousOn_inv₀ |>.mono <| by
        rintro t ⟨ht1, _⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith) isCompact_Icc |>.congr_fun_ae <| .of_forall <| by simp [div_eq_mul_inv]
  intro x hx
  rw [hf2, mul_div_cancel₀]
  linarith

-- one could also consider adding a version with p < x instead of p \leq x

lemma continuousOn_log0 :
    ContinuousOn (fun x ↦ -1 / (x * log x ^ 2)) {0, 1, -1}ᶜ := by
  refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := simp_all)

lemma continuousOn_log1 : ContinuousOn (fun x ↦ (log x ^ 2)⁻¹ * x⁻¹) {0, 1, -1}ᶜ := by
  refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := simp_all)

lemma integral_log_inv (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    ∫ t in a..b, (log t)⁻¹ =
    ((log b)⁻¹ * b) - ((log a)⁻¹ * a) +
      ∫ t in a..b, ((log t)^2)⁻¹ := by
  rw [le_iff_lt_or_eq] at hb
  rcases hb with hb | rfl; swap
  · simp only [intervalIntegral.integral_same, sub_self, add_zero]
  · have := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => (log x)⁻¹)
      (u' := fun x => -1 / (x * (log x)^2))
      (v := fun x => x)
      (v' := fun _ => 1) (a := a) (b := b)
      (fun x hx => by
        rw [Set.uIcc_eq_union, Set.Icc_eq_empty (lt_iff_not_ge |>.1 hb), Set.union_empty] at hx
        obtain ⟨hx1, _⟩ := hx
        rw [show (-1 / (x * log x ^ 2)) = (-1 / log x ^ 2) * (x⁻¹) by
          rw [mul_comm x]; field_simp]
        apply HasDerivAt.comp
          (h := fun t => log t) (h₂ := (fun t : ℝ => t)⁻¹) (x := x)
        · exact HasDerivAt.inv (c := fun t : ℝ => t) (c' := 1) (x := log x)
            (hasDerivAt_id' (log x))
            (by simp only [ne_eq, log_eq_zero, not_or]; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        · apply hasDerivAt_log; linarith)
      (fun x _ => hasDerivAt_id' x)
      (by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hb)]
        apply ContinuousOn.integrableOn_Icc
        refine continuousOn_log0.mono fun x hx ↦ ?_
        simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or] at hx ⊢
        refine ⟨?_, ?_, ?_⟩ <;> linarith)
      (by
        constructor <;>
        apply MeasureTheory.integrable_const)
    simp only [mul_one] at this
    rw [this]
    simp_rw [neg_div, neg_mul]
    rw [sub_eq_add_neg]
    congr 1
    rw [intervalIntegral.integral_of_le (le_of_lt hb),
      intervalIntegral.integral_of_le (le_of_lt hb),
      ← MeasureTheory.integral_neg]
    simp_rw [neg_neg]
    refine integral_congr_ae ?_
    · rw [ae_restrict_eq, eventuallyEq_inf_principal_iff]
      · refine .of_forall fun x hx => ?_
        simp only [Set.mem_Ioc, one_div, mul_inv_rev, mul_assoc] at hx ⊢
        rw [inv_mul_cancel₀, mul_one]
        linarith
      exact measurableSet_Ioc

lemma integral_log_inv' (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    ∫ t in Set.Icc a b, (log t)⁻¹ =
    ((log b)⁻¹ * b) - ((log a)⁻¹ * a) +
      ∫ t in Set.Icc a b, ((log t)^2)⁻¹ := by
  have := integral_log_inv a b ha hb
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, if_pos hb, Set.uIoc_of_le hb,
    smul_eq_mul, one_mul] at this
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  rw [this]

lemma integral_log_inv'' (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    (log a)⁻¹ * a + ∫ t in Set.Icc a b, (log t)⁻¹ =
    ((log b)⁻¹ * b) + ∫ t in Set.Icc a b, ((log t)^2)⁻¹ := by
  rw [integral_log_inv' a b ha hb]
  group

lemma integral_log_inv_pos (x : ℝ) (hx : 2 < x) :
    0 < ∫ t in Set.Icc 2 x, (log t)⁻¹ := by
  classical
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
  · simp only [Function.support_inv, measurableSet_Icc, Measure.restrict_apply']
    rw [show Function.support log ∩ Set.Icc 2 x = Set.Icc 2 x by
      rw [Set.inter_eq_right]
      intro t ht
      simp only [Set.mem_Icc, Function.mem_support, ne_eq, log_eq_zero, not_or] at ht ⊢
      exact ⟨by linarith, by linarith, by linarith⟩]
    simpa
  · simp only [measurableSet_Icc, ae_restrict_eq, EventuallyLE, eventually_inf_principal]
    refine .of_forall fun t (ht : _ ∧ _) => ?_
    simpa only [Pi.zero_apply, inv_nonneg] using log_nonneg (by linarith)
  · apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.inv₀
    · exact (continuousOn_log).mono <| by aesop

    · rintro t ⟨ht, -⟩
      simp only [ne_eq, log_eq_zero, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩

lemma integral_log_inv_ne_zero (x : ℝ) (hx : 2 < x) :
    ∫ t in Set.Icc 2 x, (log t)⁻¹ ≠ 0 := by
  have := integral_log_inv_pos x hx
  linarith

lemma pi_asymp_aux (x : ℝ) (hx : 2 ≤ x) : Nat.primeCounting ⌊x⌋₊ =
    (log x)⁻¹ * θ x + ∫ t in Set.Icc 2 x, θ t * (t * log t ^ 2)⁻¹ := by
  rw [th43_b _ hx]
  simp_rw [div_eq_mul_inv, Chebyshev.theta_eq_sum_Icc]
  ring_nf!

theorem pi_asymp'' :
    (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ∫ t in Set.Icc 2 x, 1 / log t) - (1 : ℝ)) =o[atTop]
      fun _ => (1 : ℝ) := by
  obtain ⟨f, hf, f_int, hf'⟩ := chebyshev_asymptotic''
  have eq1 : ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (log x)⁻¹ * (x + x * f x) +
      (∫ t in Set.Icc 2 x,
        (t + t * f t) * (t * log t ^ 2)⁻¹) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [pi_asymp_aux x hx, hf' x (by linarith)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [hf' t (by grind)]

  replace eq1 :
    ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (log x)⁻¹ * (x + x * f x) +
      ((∫ t in Set.Icc 2 x, (log t ^ 2)⁻¹) +
        (∫ t in Set.Icc 2 x, (f t) * (log t ^ 2)⁻¹)) := by
    filter_upwards [eq1, eventually_ge_atTop 2] with x eq1 hx
    rw [eq1]
    congr
    simp_rw [mul_inv_rev, add_mul]
    rw [MeasureTheory.integral_add]
    · congr 1
      all_goals
        apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        field [show t ≠ 0 by grind]
    · apply IntegrableOn.mul_continuousOn
        (hg := ContinuousOn.integrableOn_Icc <| continuousOn_id' _)
        (hK := isCompact_Icc)
      apply continuousOn_log1.mono ?_
      intro y h
      simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at h ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [show (fun t ↦ t * f t * ((log t ^ 2)⁻¹ * t⁻¹)) =
        fun t ↦ f t * (t * (log t ^ 2)⁻¹ * t⁻¹) by ext; ring]
      apply IntegrableOn.mul_continuousOn (hK := isCompact_Icc)
      · apply f_int x (by linarith)
      · simp_rw [mul_assoc]
        refine ContinuousOn.mul (continuousOn_id' (Set.Icc 2 x)) ?_
        apply continuousOn_log1.mono ?_
        intro y h
        simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at h ⊢
        exact ⟨by linarith, by linarith, by linarith⟩

  simp_rw [mul_add] at eq1
  simp_rw [show ∀ (x : ℝ),
    (log x)⁻¹ * x + (log x)⁻¹ * (x * f x) +
    ((∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹) +
      ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) =
    ((log x)⁻¹ * x + (∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹)) +
    ((log x)⁻¹ * (x * f x) +
      ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)
    by intros; ring] at eq1

  replace eq1 :
    ∃ (C : ℝ), ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
      ((log x)⁻¹ * (x * f x) +
        ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) +
      C := by
    use ((log 2)⁻¹ * 2)
    filter_upwards [eq1, eventually_ge_atTop 2] with x eq1 hx
    rw [eq1, ← integral_log_inv'' _ _ (by rfl) hx]
    ring
  replace eq1 :
    ∃ (C : ℝ), ∀ᶠ (x : ℝ) in atTop,
      (⌊x⌋₊.primeCounting / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - 1 =
      ((log x)⁻¹ * (x * f x) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        (∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)) +
      C / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
    obtain ⟨C, hC⟩ := eq1
    use C
    filter_upwards [hC, eventually_gt_atTop 2] with x hC hx
    rw [hC]
    field [integral_log_inv_ne_zero]
  simp_rw [isLittleO_iff] at hf
  choose C hC using eq1
  simp_rw [← one_div] at hC
  apply isLittleO_congr hC (by rfl) |>.mpr
  have ineq1 (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) : ∀ᶠ(x : ℝ) in atTop,
    (log x)⁻¹ * x * |f x| ≤ c * ε * ((log x)⁻¹ * x) := by
    filter_upwards [eventually_ge_atTop 2, hf ε hε hc] with x hx hM
    simp only [norm_eq_abs] at hM
    rw [abs_of_pos hε] at hM
    rw [mul_comm (c * ε)]
    gcongr
    bound
  have int_flog {a b : ℝ} (ha: 2 ≤ a) (hb : 2 ≤ b) :
      IntegrableOn (fun t ↦ |f t| * (log t ^ 2)⁻¹) (Set.Icc a b) volume := by
    apply IntegrableOn.mul_continuousOn
    · apply Integrable.abs <| f_int b hb |>.mono (Set.Icc_subset_Icc_left ha) (by rfl)
    · refine ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_log |>.mono ?_) 2) ?_
      · simp
        grind
      · intro t ht
        simp only [Set.mem_Icc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          pow_eq_zero_iff, log_eq_zero, not_or] at ht ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
    · exact isCompact_Icc
  have int_inv_log_sq {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
      IntegrableOn (fun t ↦ (log t ^ 2)⁻¹) (Set.Icc a b) volume := by
    refine ContinuousOn.integrableOn_Icc <|
      ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_log |>.mono ?_) 2) ?_
    · grind
    · intro t ht
      simp only [Set.mem_Icc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        pow_eq_zero_iff, log_eq_zero, not_or] at ht ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
  simp_rw [eventually_atTop] at hf
  choose M hM using hf
  have ineq2 (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c)  :
    ∃ (D : ℝ),
      ∀ᶠ (x : ℝ) in atTop,
      |∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹| ≤
      c * ε * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - (log x)⁻¹ * x) + D := by
    use (((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), |f t| * (log t ^ 2)⁻¹) -
              c * ε * ∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹) +
            c * ε * ((log 2)⁻¹ * 2))
    filter_upwards [eventually_gt_atTop (max 2 (M ε hε hc))] with x hx
    calc _
      _ ≤ ∫ (t : ℝ) in Set.Icc 2 x, |f t * (log t ^ 2)⁻¹| :=
        norm_integral_le_integral_norm fun a ↦ f a * (log a ^ 2)⁻¹
      _ = ∫ (t : ℝ) in Set.Icc 2 x, |f t| * (log t ^ 2)⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        rw [abs_mul, abs_of_nonneg (a := (log t ^ 2)⁻¹)]
        norm_num
        apply pow_nonneg
        exact log_nonneg <| by grind
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          (∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x,
          |f t| * (log t ^ 2)⁻¹) := by
        rw [← setIntegral_union₀, Set.Icc_union_Icc_eq_Icc (le_max_left ..) hx.le]
        · rw [AEDisjoint, Set.Icc_inter_Icc_eq_singleton (le_max_left ..) hx.le, volume_singleton]
        · simp only [measurableSet_Icc, MeasurableSet.nullMeasurableSet]
        · apply int_flog (by rfl) (le_max_left ..)
        · apply int_flog (le_max_left ..) (le_trans (le_max_left ..) hx.le)
      _ ≤ (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          (∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x,
          (c * ε) * (log t ^ 2)⁻¹) := by
          gcongr 1
          apply setIntegral_mono_on
          · apply int_flog (le_max_left ..) (le_trans (le_max_left ..) hx.le)
          · rw [IntegrableOn, integrable_const_mul_iff]
            · apply int_inv_log_sq (le_max_left ..) (le_trans (le_max_left ..) hx.le)
            · simp only [isUnit_iff_ne_zero, ne_eq, _root_.mul_eq_zero, not_or]
              exact ⟨by linarith, by linarith⟩
          · exact measurableSet_Icc
          · intro t ht
            simp only [Set.mem_Icc, sup_le_iff] at ht
            apply mul_le_mul_of_nonneg_right
            · refine hM ε hε hc t ht.1.2 |>.trans ?_
              simp only [norm_eq_abs, abs_of_pos hε, le_refl]
            · norm_num
              refine pow_nonneg (log_nonneg <| by linarith) 2
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) * ∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x, (log t ^ 2)⁻¹) := by
          congr 1
          exact integral_const_mul (c * ε) _
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) *
            ((∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x, (log t ^ 2)⁻¹) +
            ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) -
            ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)))) := by
        ring
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) *
            ((∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹) -
              ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)))) := by
          congr 3
          rw [add_comm, ← setIntegral_union₀, Set.Icc_union_Icc_eq_Icc (le_max_left ..) hx.le]
          · rw [AEDisjoint, Set.Icc_inter_Icc_eq_singleton (le_max_left ..) hx.le,
              volume_singleton]
          · simp only [measurableSet_Icc, MeasurableSet.nullMeasurableSet]
          · apply int_inv_log_sq (by rfl) (le_max_left ..)
          · apply int_inv_log_sq (le_max_left ..) (le_trans (le_max_left ..) hx.le)
      _ = ((c * ε) * (∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹)) +
        ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
        |f t| * (log t ^ 2)⁻¹) -
        (c * ε) * (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) := by
        ring
      _ = ((c * ε) * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
            ((log 2)⁻¹ * 2) - ((log x)⁻¹ * x))) +
        ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
        |f t| * (log t ^ 2)⁻¹) -
        (c * ε) * (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) := by
        congr 2
        rw [integral_log_inv' _ _ (by rfl)]
        · ring
        · simp only [max_lt_iff] at hx
          linarith
      _ = _ := by ring
  choose D hD using ineq2

  have ineq4 (const : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, |const / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)| ≤ 1/2 * ε := by
    obtain rfl|hconst := eq_or_ne const 0
    · filter_upwards with x
      simp[hε.le]
    have ineq (x : ℝ) (hx : 2 < x) :=
      calc (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)
        _ ≥ (∫ (_ : ℝ) in Set.Icc 2 x, (log x)⁻¹) := by
          apply setIntegral_mono_on (integrable_const _)
          · refine ContinuousOn.integrableOn_Icc <|
              ContinuousOn.inv₀ (continuousOn_log |>.mono ?_) ?_
            · simp only [Set.subset_compl_singleton_iff, Set.mem_Icc, not_and, not_le,
              isEmpty_Prop, ofNat_pos, IsEmpty.forall_iff]
            · intro t ht
              simp only [Set.mem_Icc, ne_eq, log_eq_zero, not_or] at ht ⊢
              exact ⟨by linarith, by linarith, by linarith⟩
          · exact measurableSet_Icc
          · intro t ⟨ht1, ht2⟩
            gcongr
            bound
        _ = (x - 2) * (log x)⁻¹ := by
          rw [MeasureTheory.integral_const]
          simp only [MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, volume_Icc,
            smul_eq_mul, mul_eq_mul_right_iff, ENNReal.toReal_ofReal_eq_iff, sub_nonneg,
            inv_eq_zero, log_eq_zero, Measure.real]
          refine Or.inl (le_of_lt hx)

    simp_rw [abs_div]
    have ineq (x : ℝ) (hx : 2 < x) :
        |const| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| ≤
        |const| / ((x - 2) * (log x)⁻¹) := by
      apply div_le_div₀ (abs_nonneg _) (by rfl)
      · apply mul_pos
        · linarith
        · norm_num
          rw [Real.log_pos_iff]
          · linarith
          · linarith
      · rw [abs_of_pos (integral_log_inv_pos _ hx)]
        exact ineq x hx
    have ineq (x : ℝ) (hx : 2 < x) :
        |const| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| ≤
        |const| * (log x / ((x - 2))) := by
      refine ineq x hx |>.trans <| le_of_eq ?_
      field_simp
    have lim := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 (by norm_num)
    simp only [pow_one, one_mul, ← sub_eq_add_neg] at lim
    rw [tendsto_atTop_nhds] at lim
    specialize lim (Metric.ball 0 ((1/2) * ε / |const| : ℝ)) (by
      simp only [Metric.mem_ball, _root_.dist_self]
      apply _root_.div_pos
      · linarith
      · simpa only [abs_pos, ne_eq]) Metric.isOpen_ball
    obtain ⟨M, hM⟩ := lim
    rw [eventually_atTop]
    refine ⟨max 3 M, ?_⟩
    intro x hx
    simp only [Metric.mem_ball, _root_.dist_zero_right, max_le_iff, norm_eq_abs] at hM hx
    refine ineq x (by linarith) |>.trans ?_
    specialize hM x hx.2
    rw [abs_of_nonneg (by
      apply div_nonneg
      · refine log_nonneg (by linarith)
      · linarith)] at hM
    have ineq' : |const| * (log x / (x - 2)) < |const| * ((1/2) * ε / |const|) := by
      rw [mul_lt_mul_iff_right₀]
      · exact hM
      · simpa only [abs_pos, ne_eq]
    rw [mul_div_cancel₀] at ineq'
    · refine le_of_lt ineq'
    · simpa only [ne_eq, abs_eq_zero]
  rw [isLittleO_iff]
  intro ε hε
  specialize ineq4 (|D ε hε (1/2) (by linarith)| + |C|) ε hε
  simp only [one_div, norm_eq_abs, norm_one, mul_one]
  filter_upwards [eventually_gt_atTop 2, ineq4, ineq1 ε hε (1 / 2) (by norm_num),
      hD ε hε (1 / 2) (by norm_num)] with x hx hB ineq1 hD
  have := integral_log_inv_pos x (by linarith) |>.le
  calc _
    _ ≤ |((log x)⁻¹ * (x * f x) / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)| +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) /
          ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |C / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| := by
      apply abs_add_three
    _ = |(log x)⁻¹ * (x * f x)| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |C| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| := by
      rw [abs_div, abs_div, abs_div]
    _ = |(log x)⁻¹ * (x * f x)| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        repeat rw [abs_of_pos <| integral_log_inv_pos _ (by linarith)]
    _ = ((log x)⁻¹ * x * |f x|) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        congr
        rw [abs_mul, abs_mul, abs_of_nonneg (by bound), abs_of_nonneg (by linarith), mul_assoc]
    _ ≤ ((1/2) * ε * ((log x)⁻¹ * x)) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        ((1/2) * ε * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - (log x)⁻¹ * x) +
          D ε hε (1/2) (by linarith)) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        gcongr
    _ = ((1/2) * ε * (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)) /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        (D ε hε (1/2) (by linarith) + |C|) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      ring
    _ = (1/2) * ε + (D ε hε (1/2) (by linarith) + |C|) /
        (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      congr 1
      rw [mul_div_assoc, div_self, mul_one]
      apply integral_log_inv_ne_zero
      linarith
    _ ≤ (1/2) * ε + (|D ε hε (1/2) (by linarith)| + |C|) /
        (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      gcongr
      apply le_abs_self
    _ ≤ (1/2) * ε + (1/2) * ε := by
      rw [abs_div, abs_of_nonneg, abs_of_pos (a := ∫ _ in _, _)] at hB
      · gcongr
      · apply integral_log_inv_pos; linarith
      · positivity
    _ = ε := by
      field

theorem pi_asymp :
    ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ (x : ℝ) in atTop,
        Nat.primeCounting ⌊x⌋₊ = (1 + c x) * ∫ t in (2 : ℝ)..x, 1 / (log t) := by
  refine ⟨_, pi_asymp'', ?_⟩
  filter_upwards [eventually_ge_atTop 3] with x hx
  rw [intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  field [(integral_log_inv_pos x (by linarith)).ne']

lemma inv_div_log_asy : ∃ c, ∀ᶠ (x : ℝ) in atTop,
    ∫ (t : ℝ) in Set.Icc 2 x, 1 / log t ^ 2 ≤ c * (x / log x ^ 2) := by
  have := Chebyshev.integral_one_div_log_sq_isBigO
  rw [isBigO_iff] at this
  obtain ⟨c, hc⟩ := this
  use c
  filter_upwards [hc, eventually_ge_atTop 2] with x hc hx
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  apply le_trans (by apply le_norm_self)
  nth_rewrite 2 [norm_of_nonneg (by positivity)] at hc
  exact hc

lemma integral_log_inv_pialt (x : ℝ) (hx : 4 ≤ x) : ∫ (t : ℝ) in Set.Icc 2 x, 1 / log t =
    x / log x - 2 / log 2 + ∫ (t : ℝ) in Set.Icc 2 x, 1 / (log t) ^ 2 := by
  have := integral_log_inv 2 x (by norm_num) (by linarith)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hx]),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hx]),
    ← mul_one_div, one_div, ← mul_one_div, one_div]
  simp only [one_div, this, mul_comm]

lemma integral_div_log_asymptotic : ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1:ℝ)) ∧
    ∀ᶠ (x : ℝ) in atTop, ∫ t in Set.Icc 2 x, 1 / (log t) = (1 + c x) * x / (log x) := by
  obtain ⟨c, hc⟩ := inv_div_log_asy
  use fun x => ((∫ (t : ℝ) in Set.Icc 2 x, 1 / log t ^ 2) - 2 / log 2) * log x / x
  constructor
  · simp_rw [mul_div_assoc, mul_comm]
    apply isLittleO_mul_iff_isLittleO_div _|>.mpr
    · simp_rw [one_div_div]
      apply IsLittleO.sub
      · apply IsBigO.trans_isLittleO (g := (fun x ↦ x / log x ^ 2))
        · rw [isBigO_iff]
          use c
          filter_upwards [eventually_ge_atTop 2, hc] with x hx hc
          simp only [norm_eq_abs]
          rwa [abs_of_nonneg, abs_of_nonneg]
          · bound
          · apply setIntegral_nonneg measurableSet_Icc fun t ht ↦ (by bound)
        apply isLittleO_of_tendsto
        · simp
        apply tendsto_log_atTop.inv_tendsto_atTop.congr'
        filter_upwards [eventually_ne_atTop 0] with x hx
        simp only [Pi.inv_apply]
        field
      apply isLittleO_mul_iff_isLittleO_div _|>.mp
      · conv => arg 2; ext; rw [mul_comm]
        apply IsLittleO.const_mul_left isLittleO_log_id_atTop
      · filter_upwards [eventually_ge_atTop 2] with x hx
        simp; grind
    filter_upwards [eventually_ge_atTop 2] with x hx
    simp
    grind
  · filter_upwards [eventually_ge_atTop 4] with x hx
    rw [integral_log_inv_pialt x hx]
    field [show log x ≠ 0 by simp; grind]

theorem pi_alt : ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ x : ℝ, Nat.primeCounting ⌊x⌋₊ = (1 + c x) * x / log x := by
  obtain ⟨f, hf, h⟩ := pi_asymp
  obtain ⟨f', hf', h'⟩ := integral_div_log_asymptotic
  use (fun x => (log x / x) * ⌊x⌋₊.primeCounting - 1)
  constructor
  · apply IsLittleO.congr' (f₁ := (fun x ↦ f x + f x * f' x + f' x)) _ _ (by rfl)
    · apply IsLittleO.add _ hf'
      apply IsLittleO.add hf
      simpa [Pi.mul_apply, one_mul] using hf.mul hf'
    · filter_upwards [eventually_ge_atTop 2, h, h'] with x hx h h'
      rw [h, intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc, h']
      have : log x ≠ 0 := by simp; grind
      field
  · intro x
    obtain rfl|hx := eq_or_ne x 0
    · simp
    obtain rfl|hx := eq_or_ne x 1
    · simp
    obtain rfl|hx := eq_or_ne x (-1 : ℝ)
    · simp
      norm_num
    have : log x ≠ 0 := by simp_all
    field

theorem pi_alt' :
    (fun (x : ℝ) ↦ (primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x ↦ x / log x) := by
  obtain ⟨f, ⟨hf1, hf2⟩⟩ := pi_alt
  simp_rw [hf2, IsEquivalent]
  have : ((fun x ↦ (1 + f x) * x / log x) - fun x ↦ x / log x) =
      (fun x ↦ f x * x / log x) := by
    ext
    simp
    ring
  rw [this]
  simpa [Pi.mul_apply, one_mul, div_eq_mul_inv, mul_assoc] using
    hf1.mul_isBigO (f₂ := (fun x ↦ x / log x)) (g₂ := (fun x ↦ x /log x))
      (isBigO_refl ..)

lemma pi_nth_prime (n : ℕ) :
    primeCounting (nth_prime n) = n + 1 := by
  rw [primeCounting, primeCounting', count_nth_succ_of_infinite infinite_setOfPred_prime]

lemma tendsto_nth_prime_atTop : Tendsto nth_prime atTop atTop :=
  nth_strictMono infinite_setOfPred_prime |>.tendsto_atTop

lemma pi_nth_prime_asymp :
    (fun n ↦ (nth_prime n) / (log (nth_prime n))) ~[atTop] (fun (n : ℕ) ↦ (n : ℝ)) := by
  trans (fun (n : ℕ) ↦ ( n + 1 : ℝ))
  · have : Tendsto (fun n ↦ ((nth_prime n) : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_iff.mpr tendsto_nth_prime_atTop
    refine (((pi_alt'.comp_tendsto this).symm).congr_left ?_).congr_right ?_
    · filter_upwards with n
      rfl
    · filter_upwards with n
      simp [Function.comp_apply, pi_nth_prime, Nat.cast_add]
  · apply IsEquivalent.add_isLittleO (by rfl)
    exact isLittleO_const_id_atTop (1 : ℝ) |>.natCast_atTop

lemma log_nth_prime_asymp : (fun n ↦ log (nth_prime n)) ~[atTop] (fun n ↦ log n) := by
  have := pi_nth_prime_asymp.log tendsto_natCast_atTop_atTop
  · apply IsEquivalent.trans _ this
    apply IsEquivalent.congr_right (v := (fun n ↦ log (nth_prime n) - log (log (nth_prime n))))
    swap
    · filter_upwards with n
      rw [log_div]
      · exact_mod_cast prime_nth_prime n |>.ne_zero
      · apply log_ne_zero.mpr ⟨?_, ?_, ?_⟩
        <;> norm_cast<;> linarith [prime_nth_prime n |>.two_le]
    symm
    apply IsEquivalent.sub_isLittleO (by rfl)
    apply IsLittleO.comp_tendsto isLittleO_log_id_atTop
    have : Tendsto (fun n ↦ ((nth_prime n) : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_iff.mpr tendsto_nth_prime_atTop
    apply tendsto_log_atTop.comp this

lemma nth_prime_asymp : (fun n ↦ ((nth_prime n) : ℝ)) ~[atTop] (fun n ↦ n * log n) := by
  have := pi_nth_prime_asymp.mul log_nth_prime_asymp
  convert this using 1
  · ext n
    simp only [Pi.mul_apply]
    have : log (nth_prime n) ≠ 0 :=by
      apply log_ne_zero.mpr ⟨?_, ?_, ?_⟩
        <;> norm_cast<;> linarith [prime_nth_prime n |>.two_le]
    field
  · ext n
    simp only [Pi.mul_apply]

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

open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega
open scoped ArithmeticFunction.omega

open _root_.Finset _root_.Real _root_.Nat _root_.ArithmeticFunction

section
variable {s : BoundingSieve}

open _root_.BoundingSieve in
/-- It is enough to verify the lower-Möbius inequality on divisors of the
sieve's squarefree prime product. -/
def _root_.BoundingSieve.IsLowerMoebiusOnProdPrimes (muMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ s.prodPrimes →
    ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0

open _root_.BoundingSieve in
/-- Localized upper Möbius weights.  As for lower weights, the abstract
sieve only ever evaluates the divisor sum on divisors of its squarefree
prime product. -/
def _root_.BoundingSieve.IsUpperMoebiusOnProdPrimes (muPlus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ s.prodPrimes →
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, muPlus d

open _root_.BoundingSieve in
/-- Every lower Möbius weight gives a lower bound for the sifted sum. -/
theorem _root_.BoundingSieve.sum_le_siftedSum_of_lowerMoebius (muMinus : ℕ → ℝ)
    (h : s.IsLowerMoebiusOnProdPrimes muMinus) :
    (∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d) ≤ s.siftedSum := by
  have hrearrange :
      (∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d) =
        ∑ n ∈ s.support,
          s.weights n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, muMinus d := by
    calc
      (∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d) =
          ∑ n ∈ s.support, ∑ d ∈ divisors s.prodPrimes,
            if d ∣ n then s.weights n * muMinus d else 0 := by
        rw [sum_comm]
        simp_rw [multSum, ← sum_filter, mul_sum, mul_comm]
      _ = ∑ n ∈ s.support,
          s.weights n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, muMinus d := by
        apply sum_congr rfl
        intro n _
        rw [mul_sum, ← sum_filter]
        congr 1
        rw [← divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero
          (Nat.gcd_dvd_left _ _)]
        ext d
        simp +contextual [dvd_gcd_iff]
  rw [hrearrange, siftedSum_eq_sum_support_mul_ite]
  apply sum_le_sum
  intro n hn
  gcongr
  exact h (Nat.gcd s.prodPrimes n) (Nat.gcd_dvd_left _ _)

open _root_.BoundingSieve in
/-- Main-term/error-term form of the abstract lower-bound sieve. -/
theorem _root_.BoundingSieve.totalMass_mainSum_sub_errSum_le_siftedSum
    (muMinus : ℕ → ℝ) (h : s.IsLowerMoebiusOnProdPrimes muMinus) :
    s.totalMass * s.mainSum muMinus - s.errSum muMinus ≤ s.siftedSum := by
  have hidentity :
      (∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d) =
        s.totalMass * s.mainSum muMinus +
          ∑ d ∈ divisors s.prodPrimes, muMinus d * s.rem d := by
    rw [mainSum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    rw [multSum_eq_main_err]
    ring
  have herror :
      -s.errSum muMinus ≤
        ∑ d ∈ divisors s.prodPrimes, muMinus d * s.rem d := by
    rw [errSum, ← Finset.sum_neg_distrib]
    apply sum_le_sum
    intro d hd
    rw [← abs_mul]
    exact neg_abs_le (muMinus d * s.rem d)
  have hlower := sum_le_siftedSum_of_lowerMoebius (s := s) muMinus h
  rw [hidentity] at hlower
  linarith

open _root_.BoundingSieve in
/-- Every localized upper Möbius weight gives an upper bound for the sifted
sum. -/
theorem _root_.BoundingSieve.siftedSum_le_sum_of_upperMoebiusOnProdPrimes
    (muPlus : ℕ → ℝ) (h : s.IsUpperMoebiusOnProdPrimes muPlus) :
    s.siftedSum ≤
      ∑ d ∈ divisors s.prodPrimes, muPlus d * s.multSum d := by
  calc
    s.siftedSum ≤
        ∑ n ∈ s.support,
          s.weights n *
            ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, muPlus d := by
      rw [s.siftedSum_eq_sum_support_mul_ite]
      apply Finset.sum_le_sum
      intro n hn
      gcongr
      exact h (Nat.gcd s.prodPrimes n) (Nat.gcd_dvd_left _ _)
    _ = ∑ n ∈ s.support, ∑ d ∈ divisors s.prodPrimes,
          if d ∣ n then s.weights n * muPlus d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [mul_sum, ← Finset.sum_filter]
      congr 1
      rw [← divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero
        (Nat.gcd_dvd_left _ _)]
      ext d
      simp +contextual [dvd_gcd_iff]
    _ = ∑ d ∈ divisors s.prodPrimes, muPlus d * s.multSum d := by
      rw [Finset.sum_comm]
      simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, mul_sum,
        mul_comm]

open _root_.BoundingSieve in
/-- Main-term/error-term form of the localized abstract upper-bound sieve. -/
theorem _root_.BoundingSieve.siftedSum_le_totalMass_mainSum_add_errSum
    (muPlus : ℕ → ℝ) (h : s.IsUpperMoebiusOnProdPrimes muPlus) :
    s.siftedSum ≤ s.totalMass * s.mainSum muPlus + s.errSum muPlus := by
  calc
    s.siftedSum ≤
        ∑ d ∈ divisors s.prodPrimes, muPlus d * s.multSum d :=
      s.siftedSum_le_sum_of_upperMoebiusOnProdPrimes muPlus h
    _ = s.totalMass * s.mainSum muPlus +
          ∑ d ∈ divisors s.prodPrimes, muPlus d * s.rem d := by
      rw [BoundingSieve.mainSum, mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      rw [s.multSum_eq_main_err]
      ring
    _ ≤ s.totalMass * s.mainSum muPlus + s.errSum muPlus := by
      rw [BoundingSieve.errSum]
      gcongr _ + ∑ d ∈ _, ?_ with d
      rw [← abs_mul]
      exact le_abs_self (muPlus d * s.rem d)

end

namespace Erdos387

/-- The number of distinct prime factors is the cardinality of the natural
prime-factor finset. -/
theorem cardDistinctFactors_eq_primeFactors_card (n : ℕ) :
    ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply]
  exact (List.card_toFinset n.primeFactorsList).symm

/-- Divisors of a squarefree number are exactly products of subsets of its
prime factors. -/
theorem divisors_eq_image_prod_primeFactorSubsets {q : ℕ} (hq : Squarefree q) :
    q.divisors = q.primeFactors.powerset.image
      (fun T : Finset ℕ => ∏ p ∈ T, p) := by
  classical
  ext d
  constructor
  · intro hd
    have hd' := Nat.mem_divisors.mp hd
    rw [Finset.mem_image]
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr
      (Nat.primeFactors_mono hd'.1 hq.ne_zero), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree
      (hq.squarefree_of_dvd hd'.1)
  · intro hd
    rw [Finset.mem_image] at hd
    obtain ⟨T, hT, rfl⟩ := hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hq.ne_zero⟩
    calc
      ∏ p ∈ T, p ∣ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _
          (Finset.mem_powerset.mp hT)
      _ = q := Nat.prod_primeFactors_of_squarefree hq

/-- Products of two subsets of a fixed prime-factor set agree only when the
subsets agree. -/
theorem prod_primeFactorSubsets_injOn (q : ℕ) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      (q.primeFactors.powerset : Set (Finset ℕ)) := by
  classical
  intro A hA B hB hab
  have hprimeA : ∀ p ∈ A, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_powerset.mp hA hp)
  have hprimeB : ∀ p ∈ B, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_powerset.mp hB hp)
  have hpfA := Nat.primeFactors_prod hprimeA
  have hpfB := Nat.primeFactors_prod hprimeB
  exact hpfA.symm.trans ((congrArg Nat.primeFactors hab).trans hpfB)

/-- A product of a subset of prime factors is squarefree, and its distinct
prime-factor count is the size of the subset. -/
theorem prod_primeFactorSubset_squarefree_card {q : ℕ}
    {T : Finset ℕ} (hT : T ∈ q.primeFactors.powerset) :
    Squarefree (∏ p ∈ T, p) ∧ ω (∏ p ∈ T, p) = T.card := by
  have hprime : ∀ p ∈ T, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_powerset.mp hT hp)
  have hpf := Nat.primeFactors_prod hprime
  constructor
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr hne
      change IsRelPrime p r
      rw [← Nat.coprime_iff_isRelPrime]
      exact (coprime_primes (hprime p hp) (hprime r hr)).mpr hne
    · intro p hp
      exact (hprime p hp).squarefree
  · rw [cardDistinctFactors_eq_primeFactors_card, hpf]

/-- The alternating binomial sum obtained by truncating inclusion--exclusion
after level `L`. -/
def brunTruncation (L m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (L + 1), (-1 : ℤ) ^ j * m.choose j

/-- Grouping the subset expansion by cardinality gives the same truncated
alternating binomial sum, even when `L` exceeds `m`. -/
theorem sum_range_choose_ite_eq_brunTruncation (L m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℤ) * if j ≤ L then (-1 : ℤ) ^ j else 0) =
      brunTruncation L m := by
  classical
  by_cases hLm : L ≤ m
  · simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hfilter :
        (Finset.range (m + 1)).filter (fun j => j ≤ L) =
          Finset.range (L + 1) := by
      ext j
      simp
      omega
    rw [hfilter, brunTruncation]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · have hmL : m < L := Nat.lt_of_not_ge hLm
    have hleft :
        (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℤ) * if j ≤ L then (-1 : ℤ) ^ j else 0) =
          ∑ j ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ j * m.choose j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos]
      · ring
      · have hjm : j ≤ m := by simpa using (Finset.mem_range.mp hj)
        exact hjm.trans hmL.le
    rw [hleft, brunTruncation]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmL.le))
    intro j hjL hjm
    have hmj : m < j := by
      have : m + 1 ≤ j := by
        simpa only [Finset.mem_range, Nat.not_lt] using hjm
      omega
    rw [Nat.choose_eq_zero_of_lt hmj]
    simp

/-- The truncated Möbius divisor sum of a squarefree number is exactly its
odd/even Brun binomial truncation. -/
theorem truncated_moebius_divisorSum_eq_brunTruncation
    {q L : ℕ} (hq : Squarefree q) :
    (∑ d ∈ q.divisors,
        if ω d ≤ L then (μ d : ℤ) else 0) =
      brunTruncation L q.primeFactors.card := by
  classical
  rw [divisors_eq_image_prod_primeFactorSubsets hq,
    Finset.sum_image (prod_primeFactorSubsets_injOn q)]
  have hterms :
      (∑ T ∈ q.primeFactors.powerset,
          if ω (∏ p ∈ T, p) ≤ L then (μ (∏ p ∈ T, p) : ℤ) else 0) =
        ∑ T ∈ q.primeFactors.powerset,
          if T.card ≤ L then (-1 : ℤ) ^ T.card else 0 := by
    apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨hSq, hcard⟩ := prod_primeFactorSubset_squarefree_card hT
    have hOmega : Ω (∏ p ∈ T, p) = T.card := by
      calc
        Ω (∏ p ∈ T, p) = ω (∏ p ∈ T, p) :=
          ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
            hSq.ne_zero).mpr hSq).symm
        _ = T.card := hcard
    rw [hcard, ArithmeticFunction.moebius_apply_of_squarefree hSq, hOmega]
  rw [hterms]
  have hgroup := Finset.sum_powerset_apply_card
    (x := q.primeFactors)
    (f := fun j => if j ≤ L then (-1 : ℤ) ^ j else 0)
  rw [hgroup]
  simp only [nsmul_eq_mul']
  simpa [mul_comm] using
    sum_range_choose_ite_eq_brunTruncation L q.primeFactors.card

/-- For a nonempty family of bad events, the odd Brun truncation is
nonpositive.  This is the numerical Bonferroni inequality. -/
theorem brunTruncation_nonpos_of_odd {L m : ℕ}
    (hL : Odd L) (hm : 0 < m) : brunTruncation L m ≤ 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [brunTruncation, Int.alternating_sum_range_choose_eq_choose,
    hL.neg_one_pow]
  simp

/-- The even Bonferroni truncation is nonnegative. -/
theorem brunTruncation_nonneg_of_even {L m : ℕ}
    (hL : Even L) : 0 ≤ brunTruncation L m := by
  by_cases hm : m = 0
  · subst m
    rw [brunTruncation, Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
      simp
    · simp
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [brunTruncation, Int.alternating_sum_range_choose_eq_choose,
    hL.neg_one_pow]
  simp

/-- The standard Brun lower weight: retain the Möbius function only through
`L` distinct prime factors. -/
def brunLowerWeight (L d : ℕ) : ℝ :=
  if ω d ≤ L then (μ d : ℝ) else 0

/-- The standard even Brun upper weight. -/
def brunUpperWeight (L d : ℕ) : ℝ :=
  if ω d ≤ L then (μ d : ℝ) else 0

/-- Odd Brun weights satisfy the lower-Möbius inequality on every divisor of
the squarefree prime product in an abstract sieve. -/
theorem brunLowerWeight_isLowerOnProdPrimes
    (s : BoundingSieve) {L : ℕ} (hL : Odd L) :
    s.IsLowerMoebiusOnProdPrimes (brunLowerWeight L) := by
  intro n hnP
  have hnSq : Squarefree n := s.squarefree_of_dvd_prodPrimes hnP
  by_cases hn1 : n = 1
  · subst n
    simp [brunLowerWeight]
  rw [if_neg hn1]
  have hsumInt := truncated_moebius_divisorSum_eq_brunTruncation
    (L := L) hnSq
  have hsumReal :
      (∑ d ∈ n.divisors, brunLowerWeight L d) =
        (brunTruncation L n.primeFactors.card : ℝ) := by
    unfold brunLowerWeight
    exact_mod_cast hsumInt
  rw [hsumReal]
  have hnLarge : 1 < n := by
    have hn0 := hnSq.ne_zero
    omega
  have hcardPos : 0 < n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hnLarge)
  exact_mod_cast brunTruncation_nonpos_of_odd hL hcardPos

/-- Even Brun weights satisfy the localized upper-Möbius inequality. -/
theorem brunUpperWeight_isUpperOnProdPrimes
    (s : BoundingSieve) {L : ℕ} (hL : Even L) :
    s.IsUpperMoebiusOnProdPrimes (brunUpperWeight L) := by
  intro n hnP
  have hnSq : Squarefree n := s.squarefree_of_dvd_prodPrimes hnP
  by_cases hn1 : n = 1
  · subst n
    simp [brunUpperWeight]
  rw [if_neg hn1]
  have hsumInt := truncated_moebius_divisorSum_eq_brunTruncation
    (L := L) hnSq
  have hsumReal :
      (∑ d ∈ n.divisors, brunUpperWeight L d) =
        (brunTruncation L n.primeFactors.card : ℝ) := by
    unfold brunUpperWeight
    exact_mod_cast hsumInt
  rw [hsumReal]
  have hnLarge : 1 < n := by
    have hn0 := hnSq.ne_zero
    omega
  have hcardPos : 0 < n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hnLarge)
  exact_mod_cast brunTruncation_nonneg_of_even
    (m := n.primeFactors.card) hL

end Erdos387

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

namespace Erdos387

open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

/-- The monomial attached to a subset of local sieve primes. -/
def subsetMonomial {ι : Type*} (x : ι → ℝ) (T : Finset ι) : ℝ :=
  ∏ p ∈ T, x p

/-- The finite Euler product associated to local densities `x p`. -/
def finiteEulerProduct {ι : Type*} (P : Finset ι) (x : ι → ℝ) : ℝ :=
  ∏ p ∈ P, (1 - x p)

/-- Inclusion--exclusion truncated after subsets of cardinality `L`. -/
def brunSubsetSum {ι : Type*} (P : Finset ι) (x : ι → ℝ) (L : ℕ) : ℝ :=
  ∑ T ∈ P.powerset,
    if T.card ≤ L then (-1 : ℝ) ^ T.card * subsetMonomial x T else 0

/-- The unsigned omitted tail of the subset expansion. -/
def brunSubsetTail {ι : Type*} (P : Finset ι) (x : ι → ℝ) (L : ℕ) : ℝ :=
  ∑ T ∈ P.powerset,
    if L < T.card then subsetMonomial x T else 0

/-- Exact subset expansion of a finite Euler product. -/
theorem finiteEulerProduct_eq_sum_powerset {ι : Type*}
    (P : Finset ι) (x : ι → ℝ) :
    finiteEulerProduct P x =
      ∑ T ∈ P.powerset,
        (-1 : ℝ) ^ T.card * subsetMonomial x T := by
  classical
  unfold finiteEulerProduct subsetMonomial
  simpa using (Finset.prod_sub (fun _ : ι => (1 : ℝ)) x P)

/-- A subset monomial is nonnegative when all local densities are. -/
theorem subsetMonomial_nonneg {ι : Type*} {x : ι → ℝ} {T : Finset ι}
    (hx : ∀ p ∈ T, 0 ≤ x p) : 0 ≤ subsetMonomial x T := by
  unfold subsetMonomial
  exact Finset.prod_nonneg hx

/-- The error of either parity of Brun truncation is bounded by the unsigned
tail. -/
theorem abs_brunSubsetSum_sub_finiteEulerProduct_le
    {ι : Type*} (P : Finset ι) (x : ι → ℝ) (L : ℕ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    |brunSubsetSum P x L - finiteEulerProduct P x| ≤
      brunSubsetTail P x L := by
  classical
  rw [finiteEulerProduct_eq_sum_powerset]
  unfold brunSubsetSum brunSubsetTail
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ T ∈ P.powerset,
        ((if T.card ≤ L then
            (-1 : ℝ) ^ T.card * subsetMonomial x T else 0) -
          (-1 : ℝ) ^ T.card * subsetMonomial x T)|
        ≤ ∑ T ∈ P.powerset,
            |(if T.card ≤ L then
                (-1 : ℝ) ^ T.card * subsetMonomial x T else 0) -
              (-1 : ℝ) ^ T.card * subsetMonomial x T| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ T ∈ P.powerset,
          if L < T.card then subsetMonomial x T else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      have hmono : 0 ≤ subsetMonomial x T :=
        subsetMonomial_nonneg (fun p hp =>
          hx p (Finset.mem_powerset.mp hT hp))
      by_cases hcard : T.card ≤ L
      · rw [if_pos hcard, if_neg (Nat.not_lt.mpr hcard)]
        simp
      · have hlt : L < T.card := Nat.lt_of_not_ge hcard
        rw [if_neg hcard, if_pos hlt]
        rw [zero_sub, abs_neg, abs_mul, abs_neg_one_pow, one_mul,
          abs_of_nonneg hmono]

/-- Expanding `∏ (1 + 2 x_p)` gives the powers-of-two moment of the subset
monomials. -/
theorem prod_one_add_two_mul_eq_sum_powerset
    {ι : Type*} (P : Finset ι) (x : ι → ℝ) :
    (∏ p ∈ P, (1 + 2 * x p)) =
      ∑ T ∈ P.powerset, (2 : ℝ) ^ T.card * subsetMonomial x T := by
  classical
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T hT
  unfold subsetMonomial
  rw [Finset.prod_mul_distrib]
  simp

/-- Exponential-moment-free tail estimate.  Multiplication by
`2^(L+1)` is enough for all omitted subsets because each has at least `L+1`
members. -/
theorem pow_two_mul_brunSubsetTail_le
    {ι : Type*} (P : Finset ι) (x : ι → ℝ) (L : ℕ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (2 : ℝ) ^ (L + 1) * brunSubsetTail P x L ≤
      ∏ p ∈ P, (1 + 2 * x p) := by
  classical
  rw [prod_one_add_two_mul_eq_sum_powerset]
  unfold brunSubsetTail
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T hT
  have hmono : 0 ≤ subsetMonomial x T :=
    subsetMonomial_nonneg (fun p hp =>
      hx p (Finset.mem_powerset.mp hT hp))
  by_cases hcard : L < T.card
  · rw [if_pos hcard]
    have hpow : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ T.card :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right hpow hmono
  · rw [if_neg hcard]
    simp only [mul_zero]
    positivity

/-- Harmonic-product factor with a harmless value at the zero index. -/
noncomputable def harmonicProductFactor (a p : ℕ) : ℝ :=
  if p = 0 then 1 else 1 + (a : ℝ) / p

theorem harmonicProductFactor_one_le (a p : ℕ) :
    1 ≤ harmonicProductFactor a p := by
  unfold harmonicProductFactor
  split_ifs
  · rfl
  · exact le_add_of_nonneg_right (by positivity)

/-- Elementary polynomial bound for the full harmonic product.  This is a
finite Bernoulli-inequality substitute for the much sharper Mertens estimate:
`∏_{1 ≤ p ≤ z} (1 + a/p) ≤ (z+1)^a`. -/
theorem prod_range_harmonicProductFactor_le_pow (a z : ℕ) :
    (∏ p ∈ Finset.range (z + 1), harmonicProductFactor a p) ≤
      ((z + 1 : ℕ) : ℝ) ^ a := by
  induction z with
  | zero => simp [harmonicProductFactor]
  | succ z ih =>
      rw [show z + 1 + 1 = (z + 1) + 1 by omega,
        Finset.prod_range_succ]
      have hden : (0 : ℝ) < z + 1 := by positivity
      have hbern :
          1 + (a : ℝ) / (z + 1) ≤
            (1 + 1 / (z + 1 : ℝ)) ^ a := by
        simpa [div_eq_mul_inv] using
          (one_add_mul_le_pow
            (a := (1 / (z + 1 : ℝ)))
              (by have := one_div_pos.mpr hden; linarith : (-2 : ℝ) ≤ 1 / (z + 1)) a)
      have hfac :
          (z + 1 : ℝ) * (1 + 1 / (z + 1 : ℝ)) = z + 2 := by
        field_simp
        ring
      calc
        (∏ p ∈ Finset.range (z + 1), harmonicProductFactor a p) *
              harmonicProductFactor a (z + 1) ≤
            (z + 1 : ℝ) ^ a * (1 + (a : ℝ) / (z + 1)) := by
          rw [harmonicProductFactor, if_neg (by omega : z + 1 ≠ 0)]
          simp only [Nat.cast_add, Nat.cast_one]
          have hfactor : 0 ≤ 1 + (a : ℝ) / (z + 1) := by
            exact add_nonneg (by norm_num) (div_nonneg (by positivity) hden.le)
          exact mul_le_mul_of_nonneg_right (by simpa using ih) hfactor
        _ ≤ (z + 1 : ℝ) ^ a *
              (1 + 1 / (z + 1 : ℝ)) ^ a := by gcongr
        _ = ((z + 1 : ℝ) * (1 + 1 / (z + 1 : ℝ))) ^ a := by
          rw [mul_pow]
        _ = (z + 2 : ℝ) ^ a := by rw [hfac]
        _ = (((z + 1 + 1 : ℕ) : ℝ)) ^ a := by push_cast; ring

/-- Any finite subproduct with indices in `[1,z]` satisfies the same
polynomial harmonic-product bound. -/
theorem prod_one_add_nat_div_le_pow
    (P : Finset ℕ) (a z : ℕ)
    (hpos : ∀ p ∈ P, 0 < p) (hle : ∀ p ∈ P, p ≤ z) :
    (∏ p ∈ P, (1 + (a : ℝ) / p)) ≤ ((z + 1 : ℕ) : ℝ) ^ a := by
  have hsub : P ⊆ Finset.range (z + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have hpz := hle p hp
    omega
  calc
    (∏ p ∈ P, (1 + (a : ℝ) / p)) =
        ∏ p ∈ P, harmonicProductFactor a p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [harmonicProductFactor, (hpos p hp).ne']
    _ ≤ ∏ p ∈ Finset.range (z + 1), harmonicProductFactor a p := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub
      · intro p hp
        exact (by positivity : (0 : ℝ) ≤ 1).trans
          (harmonicProductFactor_one_le a p)
      · intro p hp _
        exact harmonicProductFactor_one_le a p
    _ ≤ ((z + 1 : ℕ) : ℝ) ^ a :=
      prod_range_harmonicProductFactor_le_pow a z

/-- The abstract sieve main sum for a Brun weight is literally the truncated
subset expansion of its local Euler product. -/
theorem boundingSieve_mainSum_brunLowerWeight_eq_brunSubsetSum
    (s : BoundingSieve) (L : ℕ) :
    s.mainSum (brunLowerWeight L) =
      brunSubsetSum s.prodPrimes.primeFactors (fun p => s.nu p) L := by
  rw [BoundingSieve.mainSum,
    divisors_eq_image_prod_primeFactorSubsets s.prodPrimes_squarefree,
    Finset.sum_image (prod_primeFactorSubsets_injOn s.prodPrimes)]
  unfold brunSubsetSum brunLowerWeight subsetMonomial
  apply Finset.sum_congr rfl
  intro T hT
  obtain ⟨hSq, hcard⟩ := prod_primeFactorSubset_squarefree_card hT
  have hprime : ∀ p ∈ T, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_powerset.mp hT hp)
  have hpf : (∏ p ∈ T, p).primeFactors = T :=
    Nat.primeFactors_prod hprime
  have hdvd : (∏ p ∈ T, p) ∣ s.prodPrimes := by
    calc
      ∏ p ∈ T, p ∣ ∏ p ∈ s.prodPrimes.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _
          (Finset.mem_powerset.mp hT)
      _ = s.prodPrimes :=
        Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree
  have hnu := s.prod_primeFactors_nu hdvd
  have hOmega : Ω (∏ p ∈ T, p) = T.card := by
    calc
      Ω (∏ p ∈ T, p) = ω (∏ p ∈ T, p) :=
        ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
          hSq.ne_zero).mpr hSq).symm
      _ = T.card := hcard
  rw [hcard, ArithmeticFunction.moebius_apply_of_squarefree hSq,
    hOmega, ← hnu, hpf]
  by_cases hTL : T.card ≤ L <;> simp [hTL]

/-- The same identity for the even Brun upper weight. -/
theorem boundingSieve_mainSum_brunUpperWeight_eq_brunSubsetSum
    (s : BoundingSieve) (L : ℕ) :
    s.mainSum (brunUpperWeight L) =
      brunSubsetSum s.prodPrimes.primeFactors (fun p => s.nu p) L := by
  have h := boundingSieve_mainSum_brunLowerWeight_eq_brunSubsetSum s L
  have hw : brunUpperWeight L = brunLowerWeight L := by
    funext d
    rfl
  rw [hw]
  exact h

/-- Consequently the main sum of a Brun weight differs from the local Euler
product by at most the positive subset tail. -/
theorem boundingSieve_abs_mainSum_brunLowerWeight_sub_euler_le
    (s : BoundingSieve) (L : ℕ) :
    |s.mainSum (brunLowerWeight L) -
        finiteEulerProduct s.prodPrimes.primeFactors (fun p => s.nu p)| ≤
      brunSubsetTail s.prodPrimes.primeFactors (fun p => s.nu p) L := by
  rw [boundingSieve_mainSum_brunLowerWeight_eq_brunSubsetSum]
  apply abs_brunSubsetSum_sub_finiteEulerProduct_le
  intro p hp
  exact (s.nu_pos_of_prime p
    (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)).le

/-- Upper and lower Brun weights have the same quantitative main-term
approximation. -/
theorem boundingSieve_abs_mainSum_brunUpperWeight_sub_euler_le
    (s : BoundingSieve) (L : ℕ) :
    |s.mainSum (brunUpperWeight L) -
        finiteEulerProduct s.prodPrimes.primeFactors (fun p => s.nu p)| ≤
      brunSubsetTail s.prodPrimes.primeFactors (fun p => s.nu p) L := by
  rw [boundingSieve_mainSum_brunUpperWeight_eq_brunSubsetSum]
  apply abs_brunSubsetSum_sub_finiteEulerProduct_le
  intro p hp
  exact (s.nu_pos_of_prime p
    (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)).le

end Erdos387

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

namespace Erdos387

/-- Every divisor retained by a level-`L` Brun truncation is at most `z^L`.
This is the elementary support bound behind the qualitative error estimate. -/
theorem divisor_le_pow_of_dvd_sievePrimeProduct {k z d L : ℕ}
    (hz : 1 ≤ z) (hd : d ∣ sievePrimeProduct k z)
    (homega : d.primeFactors.card ≤ L) : d ≤ z ^ L := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (sievePrimeProduct_squarefree k z)
  calc
    d = ∏ p ∈ d.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ ≤ ∏ _p ∈ d.primeFactors, z := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpPrime := (Nat.mem_primeFactors.mp hp).1
      have hpProd : p ∣ sievePrimeProduct k z :=
        (Nat.dvd_of_mem_primeFactors hp).trans hd
      exact (mem_sievePrimes.mp
        (prime_mem_sievePrimes_of_dvd_product hpPrime hpProd)).2.2.le
    _ = z ^ d.primeFactors.card := by simp
    _ ≤ z ^ L := by gcongr

theorem abs_brunLowerWeight_le_one (L d : ℕ) :
    |brunLowerWeight L d| ≤ 1 := by
  unfold brunLowerWeight
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

theorem abs_brunUpperWeight_le_one (L d : ℕ) :
    |brunUpperWeight L d| ≤ 1 := by
  unfold brunUpperWeight
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

/-- The number of sieve divisors retained through level `L` is at most the
number of natural numbers below `z^L + 1`. -/
theorem card_brunSupport_le {k z L : ℕ} (hz : 1 ≤ z) :
    ((sievePrimeProduct k z).divisors.filter fun d =>
      d.primeFactors.card ≤ L).card ≤ z ^ L + 1 := by
  have hsub :
      ((sievePrimeProduct k z).divisors.filter fun d =>
          d.primeFactors.card ≤ L) ⊆ Finset.range (z ^ L + 1) := by
    intro d hdmem
    rw [Finset.mem_filter] at hdmem
    rw [Finset.mem_range]
    have hddiv := (Nat.mem_divisors.mp hdmem.1).1
    have hle := divisor_le_pow_of_dvd_sievePrimeProduct hz hddiv hdmem.2
    omega
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

end Erdos387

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

namespace Erdos851

namespace ShiftSieve

/-- The product whose prime divisors encode the forbidden shifted classes. -/
def shiftedProduct (shifts : Finset ℕ) (a : ℕ) : ℕ :=
  ∏ s ∈ shifts, (a - s)

/-- Points in `(X,2X]` for which every shifted residual avoids all primes in `(z,Y)`. -/
def siftedShiftCandidates (shifts : Finset ℕ) (X z Y : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun a ↦
    Nat.Coprime (Erdos387.sievePrimeProduct z Y) (shiftedProduct shifts a)

end ShiftSieve

end Erdos851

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

theorem localNu_pair_le_two (s t p : ℕ) : localNu {s, t} p ≤ 2 := by
  exact (localNu_le_card ({s, t} : Finset ℕ) p).trans Finset.card_le_two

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

end Erdos851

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

namespace Erdos851.BetaChainRatio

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

end Erdos851.BetaChainRatio

end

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

namespace Erdos851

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

end Erdos851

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

namespace Erdos851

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

end Erdos851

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

namespace Erdos851.BetaSieveFundamental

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

end Erdos851.BetaSieveFundamental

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

namespace Erdos851.FiniteCombinatorialSieve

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

end Erdos851.FiniteCombinatorialSieve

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
    Finset.Icc a b = insert a (_root_.Finset.Icc (a + 1) b) := by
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

namespace Erdos851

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

/-- The exact local correction after extracting two one-shift factors. -/
noncomputable def pairDirectCorrection (h p : ℕ) : ℝ :=
  if p ∣ h then (p : ℝ) / ((p : ℝ) - 1)
  else 1 - (((p : ℝ) - 1) ^ 2)⁻¹

theorem mem_sievePrimes {z y p : ℕ} :
    p ∈ sievePrimes z y ↔ z < p ∧ p ≤ y ∧ p.Prime := by
  simp [sievePrimes, and_assoc]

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

namespace Erdos851.BetaSieveFundamental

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

end Erdos851.BetaSieveFundamental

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

namespace Erdos851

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

end Erdos851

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

namespace Erdos851.BetaSieveFundamental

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

end Erdos851.BetaSieveFundamental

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

namespace Erdos851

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

end Erdos851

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

namespace Erdos851.RosserBoundaryEstimate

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

end Erdos851.RosserBoundaryEstimate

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

end Erdos851.BetaSieveFundamental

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

namespace Erdos851.FiniteSieveApplication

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

end Erdos851.FiniteSieveApplication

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

namespace Erdos851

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

end Erdos851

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

namespace Erdos851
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

end Erdos851

end

/-! ### Upstream module `ErdosProblems/Erdos469.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 469.
https://www.erdosproblems.com/forum/thread/469

Informal authors:
- GPT-5.6 Sol Ultra (OpenAI Codex)
- Anthropic Claude Fable 5
- Zachary J. Lewis

Formal authors:
- GPT-5.6 Sol Ultra (OpenAI Codex)
- Zachary J. Lewis

URLs:
- https://www.erdosproblems.com/forum/thread/469/proof-claims#proof-claim-2
- https://github.com/Woett/Lean-files/blob/main/ErdosProblem469.lean
-/

/-
Erdos Problem #469 (https://www.erdosproblems.com/469) asks whether the
reciprocal sum of primitive pseudoperfect numbers converges. Zachary J. Lewis
posted a preprint with a proof of convergence, which can be found here:

https://github.com/ZachL111/erdos469-preprint/blob/main/paper/output/pdf/erdos469_v1_2_1_preprint.pdf

This GitHub repo also contains a formalization of the proof in Lean, which I
thought would be nice to have in one single file. The result can be found below
and was obtained by Aristotle from Harmonic (aristotle-harmonic@harmonic.fun).
-/

namespace Erdos469

/-- The sum of the positive divisors of `n`. -/
def sigma (n : ℕ) : ℕ := (ArithmeticFunction.sigma 1) n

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

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

attribute [local instance] Classical.propDecidable

end

noncomputable section

/-- The usual linear Mertens factor. -/
def mertensLinearFactor (p : Nat) : Real :=
  1 - (p : Real) ^ (-1 : Int)

/-- The classical logarithmic prime summand occurring in Mertens' theorem. -/
def classicalPrimeLogTerm (p : Nat) : Real :=
  Real.log (p : Real) / (p : Real)

end

noncomputable section

open _root_.ArithmeticFunction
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

/-- The logarithmic correction to the first-order approximation of a linear
Euler factor. -/
def linearMertensLogCorrection (p : Nat) : Real :=
  -Real.log (mertensLinearFactor p) - (p : Real)⁻¹

/-- The elementary quadratic bound for `-log (1-u)-u`. -/
theorem neg_log_one_sub_sub_bounds {u : Real} (_hu0 : 0 <= u)
    (hu : u <= 1 / 2) :
    0 <= -Real.log (1 - u) - u ∧
      -Real.log (1 - u) - u <= 2 * u ^ 2 := by
  have hden : 0 < 1 - u := by linarith
  have hlower := Real.log_le_sub_one_of_pos hden
  have hupper := Real.one_sub_inv_le_log_of_pos hden
  constructor
  · linarith
  · have hfirst : -Real.log (1 - u) - u <= (1 - u)⁻¹ - 1 - u := by
      linarith
    calc
      -Real.log (1 - u) - u <= (1 - u)⁻¹ - 1 - u := hfirst
      _ = u ^ 2 / (1 - u) := by
        field_simp
        ring_nf
      _ <= 2 * u ^ 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith [sq_nonneg u]

/-- Every prime logarithmic correction is nonnegative and quadratically
bounded. -/
theorem linearMertensLogCorrection_bounds {p : Nat} (hp : p.Prime) :
    0 <= linearMertensLogCorrection p ∧
      linearMertensLogCorrection p <= 2 / (p : Real) ^ 2 := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  have hu0 : 0 <= (p : Real)⁻¹ := (inv_pos.mpr hpR).le
  have hu : (p : Real)⁻¹ <= 1 / 2 := by
    simpa [one_div] using
      (inv_le_inv₀ hpR (by norm_num : (0 : Real) < 2)).2
        (by exact_mod_cast hp.two_le)
  have h := neg_log_one_sub_sub_bounds hu0 hu
  simpa [linearMertensLogCorrection, mertensLinearFactor, zpow_neg,
    zpow_ofNat, div_eq_mul_inv] using h

/-- The logarithmic correction over every finite prime set is uniformly
bounded by the square series. -/
theorem sum_linearMertensLogCorrection_le (n : Nat) :
    (primesThrough n).sum linearMertensLogCorrection <=
      2 * naturalSquareSeries := by
  calc
    (primesThrough n).sum linearMertensLogCorrection <=
        (primesThrough n).sum (fun p => 2 / (p : Real) ^ 2) := by
      apply Finset.sum_le_sum
      intro p hp
      exact (linearMertensLogCorrection_bounds
        (mem_primesThrough.mp hp).1).2
    _ <= ∑' p : Nat, 2 / (p : Real) ^ 2 := by
      have h := (summable_naturalSquareSeries.mul_left 2).sum_le_tsum
        (primesThrough n) (fun p _ => by positivity)
      simpa [div_eq_mul_inv] using h
    _ = 2 * naturalSquareSeries := by
      rw [naturalSquareSeries]
      simp only [div_eq_mul_inv, one_mul]
      rw [tsum_mul_left]

/-- The linear Mertens product is strictly positive. -/
theorem linearMertensProduct_pos (n : Nat) :
    0 < (primesThrough n).prod mertensLinearFactor := by
  apply Finset.prod_pos
  intro p hp
  have hpR : (1 : Real) < p := by
    exact_mod_cast (mem_primesThrough.mp hp).1.one_lt
  simp only [mertensLinearFactor, zpow_neg, zpow_ofNat, sub_pos]
  simpa using inv_lt_one_of_one_lt₀ hpR

/-- The negative logarithm of the product is the reciprocal-prime sum plus
the correction sum. -/
theorem neg_log_linearMertensProduct (n : Nat) :
    -Real.log ((primesThrough n).prod mertensLinearFactor) =
      primeReciprocalSum n +
        (primesThrough n).sum linearMertensLogCorrection := by
  rw [Real.log_prod]
  · rw [primeReciprocalSum, <- Finset.sum_add_distrib,
      <- Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp only [linearMertensLogCorrection]
    ring_nf
  · intro p hp
    exact ne_of_gt (by
      have hpR : (1 : Real) < p := by
        exact_mod_cast (mem_primesThrough.mp hp).1.one_lt
      simp only [mertensLinearFactor, zpow_neg, zpow_ofNat, sub_pos]
      simpa using inv_lt_one_of_one_lt₀ hpR)

/-- Closed constants for the natural-frontier linear product estimate. -/
def naturalLinearMertensLower : Real :=
  Real.exp (-(reciprocalPrimeMertensConstant + 2 * naturalSquareSeries))

def naturalLinearMertensUpper : Real :=
  Real.exp reciprocalPrimeMertensConstant

theorem naturalLinearMertensLower_pos : 0 < naturalLinearMertensLower :=
  Real.exp_pos _

theorem naturalLinearMertensUpper_pos : 0 < naturalLinearMertensUpper :=
  Real.exp_pos _

/-- The unconditional natural-frontier linear Mertens product bounds. -/
theorem natural_linearMertensProduct_bounds {n : Nat} (hn : 2 <= n) :
    naturalLinearMertensLower / Real.log (n : Real) <=
        (primesThrough n).prod mertensLinearFactor ∧
      (primesThrough n).prod mertensLinearFactor <=
        naturalLinearMertensUpper / Real.log (n : Real) := by
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have herr := abs_primeReciprocalSum_sub_logLog_le hn
  have hcorr_nonneg : 0 <=
      (primesThrough n).sum linearMertensLogCorrection :=
    Finset.sum_nonneg fun p hp =>
      (linearMertensLogCorrection_bounds (mem_primesThrough.mp hp).1).1
  have hcorr_upper := sum_linearMertensLogCorrection_le n
  have hmass := neg_log_linearMertensProduct n
  rw [abs_le] at herr
  have hlogLower :
      -(Real.log (Real.log (n : Real)) + reciprocalPrimeMertensConstant +
          2 * naturalSquareSeries) <=
        Real.log ((primesThrough n).prod mertensLinearFactor) := by
    rw [<- neg_le_neg_iff, neg_neg, hmass]
    linarith
  have hlogUpper :
      Real.log ((primesThrough n).prod mertensLinearFactor) <=
        -Real.log (Real.log (n : Real)) + reciprocalPrimeMertensConstant := by
    rw [<- neg_le_neg_iff, hmass]
    linarith
  constructor
  · have hexp := Real.exp_le_exp.mpr hlogLower
    rw [Real.exp_log (linearMertensProduct_pos n)] at hexp
    convert hexp using 1
    simp only [naturalLinearMertensLower]
    rw [show -(Real.log (Real.log (n : Real)) +
        reciprocalPrimeMertensConstant + 2 * naturalSquareSeries) =
      -(reciprocalPrimeMertensConstant + 2 * naturalSquareSeries) -
        Real.log (Real.log (n : Real)) by ring_nf]
    rw [Real.exp_sub, Real.exp_log hlogn]
  · have hexp := Real.exp_le_exp.mpr hlogUpper
    rw [Real.exp_log (linearMertensProduct_pos n)] at hexp
    convert hexp using 1
    simp only [naturalLinearMertensUpper]
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hlogn]
    ring_nf

end

/-!
## Natural density of pseudoperfect numbers

The convergence theorem above implies that the pseudoperfect numbers have a
natural density. The following argument also proves that this density lies
strictly between zero and one.
-/

end Erdos469

end

/-! ### Upstream module `ErdosProblems/Erdos682.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 682.
https://www.erdosproblems.com/forum/thread/682

Informal authors:
- Ayla Gafni
- Terence Tao

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos682.md
-/

/-!
# Erdős Problem 682: rough numbers between consecutive primes

For the detailed mathematical proof and formalization plan, see `tex/682.tex`.

The prime sequence in this file is zero-indexed.  Thus `nthPrime 0 = 2`, and
`GoodGap n` is the literal assertion that the open interval between the `n`th
and `(n+1)`st primes contains an integer whose least prime factor is at least
the length of that prime gap.
-/

open _root_.Filter _root_.Set
open scoped _root_.Topology

section

attribute [local instance] Classical.propDecidable

/-! ## Exact statement -/

/-- The `n`th prime, indexed from zero. -/
noncomputable abbrev nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

/-- The length of the `n`th prime gap. -/
noncomputable abbrev gapLength (n : ℕ) : ℕ :=
  nthPrime (n + 1) - nthPrime n

/-- The `n`th prime gap contains a rough number in Erdős's sense. -/
def GoodGap (n : ℕ) : Prop :=
  ∃ m : ℕ,
    nthPrime n < m ∧ m < nthPrime (n + 1) ∧ gapLength n ≤ Nat.minFac m

/-- The `n`th prime gap is exceptional. -/
def ExceptionalGap (n : ℕ) : Prop :=
  ¬GoodGap n

/-- The set of good prime-gap indices. -/
def goodGapIndices : Set ℕ :=
  {n | GoodGap n}

/-- The set of exceptional prime-gap indices. -/
def exceptionalGapIndices : Set ℕ :=
  {n | ExceptionalGap n}

/-- Number of members of `S` among the first `N` natural numbers. -/
noncomputable def prefixCount (S : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (· ∈ S)).card

/-- Number of exceptional prime-gap indices below `N`. -/
noncomputable abbrev exceptionalPrefixCount (N : ℕ) : ℕ :=
  prefixCount exceptionalGapIndices N

/-- Exceptional gaps whose lower prime lies in `[X, 2X]`.

The cutoff `n < 2 * X` loses nothing: the `n`th prime is at least `n + 2`.
-/
noncomputable def exceptionalDyadicGaps (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * X)).filter fun n ↦
    X ≤ nthPrime n ∧ nthPrime n ≤ 2 * X ∧ ExceptionalGap n

/-- Number of exceptional gaps whose lower prime lies in `[X,2X]`. -/
noncomputable abbrev exceptionalDyadicCount (X : ℕ) : ℕ :=
  (exceptionalDyadicGaps X).card

/-! ## Prime-enumeration and logical normal forms -/

lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma nthPrime_prime (n : ℕ) : Nat.Prime (nthPrime n) :=
  Nat.prime_nth_prime n

lemma nthPrime_lt_succ (n : ℕ) : nthPrime n < nthPrime (n + 1) :=
  nthPrime_strictMono (Nat.lt_succ_self n)

/-! ## Rough-number interface -/

/-- An integer is `z`-rough when it has no prime divisor strictly below
`z`.  This is the form consumed by a combinatorial sieve. -/
def IsRough (z m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < z → ¬p ∣ m

/-- Away from the exceptional value `m = 1`, the repository's sieve-theoretic
notion of `z`-roughness is exactly the least-prime-factor inequality occurring
in Erdős's question. -/
lemma isZRough_iff_le_minFac {z m : ℕ} (hm : m ≠ 1) :
    IsRough z m ↔ z ≤ Nat.minFac m := by
  constructor
  · intro h
    by_contra hz
    exact h (Nat.minFac m) (Nat.minFac_prime hm)
      (Nat.lt_of_not_ge hz) (Nat.minFac_dvd m)
  · intro h p hp hpz hpm
    exact (not_lt_of_ge
      (h.trans (Nat.minFac_le_of_dvd hp.two_le hpm))) hpz

/-- Sieve-ready normal form of the good-gap predicate. -/
lemma goodGap_iff_exists_rough (n : ℕ) :
    GoodGap n ↔
      ∃ m : ℕ, nthPrime n < m ∧ m < nthPrime (n + 1) ∧
        IsRough (gapLength n) m := by
  constructor
  · rintro ⟨m, hmleft, hmright, hmrough⟩
    refine ⟨m, hmleft, hmright, ?_⟩
    apply (isZRough_iff_le_minFac ?_).2 hmrough
    have hmTwo : 2 < m :=
      (nthPrime_prime n).two_le.trans_lt hmleft
    omega
  · rintro ⟨m, hmleft, hmright, hmrough⟩
    refine ⟨m, hmleft, hmright, ?_⟩
    apply (isZRough_iff_le_minFac ?_).1 hmrough
    have hmTwo : 2 < m :=
      (nthPrime_prime n).two_le.trans_lt hmleft
    omega

/-- Increasing the roughness cutoff strengthens the roughness condition. -/
lemma IsRough.mono_cutoff {z₁ z₂ m : ℕ} (hz : z₁ ≤ z₂)
    (h : IsRough z₂ m) : IsRough z₁ m := by
  intro p hp hpz
  exact h p hp (hpz.trans_le hz)

/-! ## Exact finite sieves for rough shifted integers

For the qualitative theorem it is enough to take the roughness cutoff to be
a fixed multiple of `log X`.  Full finite inclusion--exclusion then has only
`2 ^ π(z)` terms, an `X ^ o(1)` endpoint error.  The following constructor
is the full-prime analogue of `Erdos851.ShiftSieve.boundingSieve`; its extra
admissibility hypothesis handles the prime `2` explicitly. -/

namespace FullShiftSieve

open Erdos851.ShiftSieve

/-- Dyadic points for which every prime below `z` misses the product of the
selected shifted residuals. -/
def candidates (shifts : Finset ℕ) (X z : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun a ↦
    Nat.Coprime (Erdos387.sievePrimeProduct 1 z) (shiftedProduct shifts a)

theorem coprime_sieveProduct_iff_rough {z n : ℕ} :
    Nat.Coprime (Erdos387.sievePrimeProduct 1 z) n ↔ IsRough z n := by
  constructor
  · intro hcop p hp hpz hpn
    have hpMem : p ∈ Erdos387.sievePrimes 1 z :=
      Erdos387.mem_sievePrimes.mpr ⟨hp, hp.one_lt, hpz⟩
    have hpProd : p ∣ Erdos387.sievePrimeProduct 1 z := by
      exact Finset.dvd_prod_of_mem id hpMem
    have hpGcd : p ∣ Nat.gcd (Erdos387.sievePrimeProduct 1 z) n :=
      Nat.dvd_gcd hpProd hpn
    have hpOne : p ∣ 1 := by simpa [hcop.gcd_eq_one] using hpGcd
    exact hp.ne_one (Nat.dvd_one.mp hpOne)
  · intro hrough
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpDvd⟩ := Nat.exists_prime_and_dvd hgcd
    have hpProd : p ∣ Erdos387.sievePrimeProduct 1 z :=
      hpDvd.trans (Nat.gcd_dvd_left _ _)
    have hpMem := Erdos387.mem_sievePrimes.mp
      (Erdos387.prime_mem_sievePrimes_of_dvd_product hp hpProd)
    exact hrough p hp hpMem.2.2
      (hpDvd.trans (Nat.gcd_dvd_right _ _))

theorem mem_candidates_iff {shifts : Finset ℕ} {X z a : ℕ} :
    a ∈ candidates shifts X z ↔
      a ∈ Finset.Ioc X (2 * X) ∧
        ∀ s ∈ shifts, IsRough z (a - s) := by
  rw [candidates, Finset.mem_filter]
  refine and_congr_right fun _ha ↦ ?_
  rw [shiftedProduct, Nat.coprime_prod_right_iff]
  constructor
  · intro h s hs
    exact coprime_sieveProduct_iff_rough.mp (h s hs)
  · intro h s hs
    exact coprime_sieveProduct_iff_rough.mpr (h s hs)

/-- The full small-prime bounding sieve. -/
noncomputable def boundingSieve (shifts : Finset ℕ)
    (hshifts : shifts.Nonempty) (X z : ℕ)
    (hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p) :
    BoundingSieve := by
  classical
  let I := Finset.Ioc X (2 * X)
  exact
    { support := I.image (shiftedProduct shifts)
      prodPrimes := Erdos387.sievePrimeProduct 1 z
      prodPrimes_squarefree := Erdos387.sievePrimeProduct_squarefree 1 z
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
        have hpMem :=
          Erdos387.prime_mem_sievePrimes_of_dvd_product hp hpDiv
        have hpz : p < z := (Erdos387.mem_sievePrimes.mp hpMem).2.2
        exact (div_lt_one (by exact_mod_cast hp.pos)).mpr
          (by exact_mod_cast hadmissible p hp hpz) }

@[simp] theorem boundingSieve_totalMass
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p} :
    (boundingSieve shifts hshifts X z hadmissible).totalMass = X := rfl

/-- The abstract multiple sum is the literal divisibility count. -/
theorem boundingSieve_multSum
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z d : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p} :
    (boundingSieve shifts hshifts X z hadmissible).multSum d =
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

/-- The abstract sifted sum is the literal full-prime candidate count. -/
theorem boundingSieve_siftedSum
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p} :
    (boundingSieve shifts hshifts X z hadmissible).siftedSum =
      ((candidates shifts X z).card : ℝ) := by
  classical
  let I := Finset.Ioc X (2 * X)
  let f := shiftedProduct shifts
  rw [BoundingSieve.siftedSum]
  change (∑ q ∈ I.image f,
      if Nat.Coprime (Erdos387.sievePrimeProduct 1 z) q then
        ((I.filter fun a ↦ f a = q).card : ℝ) else 0) = _
  simp_rw [← Finset.sum_filter]
  have hcount :
      (∑ q ∈ (I.image f).filter fun q ↦
          Nat.Coprime (Erdos387.sievePrimeProduct 1 z) q,
          (I.filter fun a ↦ f a = q).card) =
        (I.filter fun a ↦
          Nat.Coprime (Erdos387.sievePrimeProduct 1 z) (f a)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_image]
    aesop
  rw [← Nat.cast_sum, hcount]
  norm_cast

/-- Exact interval endpoint discrepancy for the full small-prime sieve. -/
theorem boundingSieve_abs_rem_le_nuClasses
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z d : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p}
    (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hd : d ∣ Erdos387.sievePrimeProduct 1 z) :
    |(boundingSieve shifts hshifts X z hadmissible).rem d| ≤
      nuClasses shifts d := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd
      (Erdos387.sievePrimeProduct_squarefree 1 z)
  rw [BoundingSieve.rem, boundingSieve_multSum,
    boundingSieve_totalMass]
  change
    |↑(divisibleShiftCandidates shifts X d).card -
        shiftNu shifts d * (X : ℝ)| ≤ (nuClasses shifts d : ℝ)
  rw [shiftNu_squarefree hsq]
  simpa [mul_div_assoc, mul_comm, mul_left_comm] using
    abs_card_divisibleShiftCandidates_sub_density
      (shifts := shifts) (X := X) (z := 1) (Y := z) hshiftX hd

theorem singleton_admissible (s z : ℕ) :
    ∀ p : ℕ, p.Prime → p < z → localNu {s} p < p := by
  intro p hp _hpz
  rw [localNu_singleton]
  exact hp.one_lt

/-- Two shifts in the same parity class form an admissible pair even when
the prime `2` is included in the sieve. -/
theorem pair_admissible_of_sameParity {s t z : ℕ}
    (hparity : s % 2 = t % 2) :
    ∀ p : ℕ, p.Prime → p < z → localNu {s, t} p < p := by
  intro p hp _hpz
  by_cases hp2 : p = 2
  · subst p
    rw [localNu_pair_eq_one_iff.mpr hparity]
    norm_num
  · exact (localNu_pair_le_two s t p).trans_lt
      (lt_of_le_of_ne hp.two_le (Ne.symm hp2))

/-- The endpoint loss for a level-`L` Brun truncation.  Only divisors with
at most `L` prime factors occur, so there are at most `z^L+1` possible
divisors and each carries at most `2^L` simultaneous residue classes. -/
noncomputable def brunEndpointError (z L : ℕ) : ℝ :=
  ((z ^ L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ L

theorem errSum_brunWeight_le
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z L : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p}
    (hz : 1 ≤ z) (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hlocal : ∀ p : ℕ, localNu shifts p ≤ 2)
    (mu : ℕ → ℝ) (hmu : ∀ d : ℕ, |mu d| ≤ 1)
    (hsupport : ∀ d : ℕ, ¬ d.primeFactors.card ≤ L → mu d = 0) :
    (boundingSieve shifts hshifts X z hadmissible).errSum mu ≤
      brunEndpointError z L := by
  let P := Erdos387.sievePrimeProduct 1 z
  let s := boundingSieve shifts hshifts X z hadmissible
  rw [BoundingSieve.errSum]
  calc
    (∑ d ∈ P.divisors, |mu d| * |s.rem d|) ≤
        ∑ d ∈ P.divisors,
          if d.primeFactors.card ≤ L then ((2 : ℝ) ^ L) else 0 := by
      apply Finset.sum_le_sum
      intro d hdmem
      by_cases hdL : d.primeFactors.card ≤ L
      · rw [if_pos hdL]
        have hd : d ∣ P := (Nat.mem_divisors.mp hdmem).1
        have hrem := boundingSieve_abs_rem_le_nuClasses
          (shifts := shifts) (hshifts := hshifts) (X := X) (z := z)
          (hadmissible := hadmissible) hshiftX hd
        have hnu : nuClasses shifts d ≤ 2 ^ L := by
          have hsq : Squarefree d :=
            Squarefree.squarefree_of_dvd hd
              (Erdos387.sievePrimeProduct_squarefree 1 z)
          calc
            nuClasses shifts d ≤ 2 ^ d.primeFactors.card := by
              unfold nuClasses
              simpa using Finset.prod_le_prod (fun p hp ↦ Nat.zero_le _)
                (fun p hp ↦ hlocal p)
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hdL
        calc
          |mu d| * |s.rem d| ≤ 1 * (nuClasses shifts d : ℝ) :=
            mul_le_mul (hmu d) hrem (abs_nonneg _) (by norm_num)
          _ ≤ (2 : ℝ) ^ L := by
            simpa only [one_mul] using (show
              (nuClasses shifts d : ℝ) ≤ (2 : ℝ) ^ L by
                exact_mod_cast hnu)
      · rw [if_neg hdL, hsupport d hdL]
        simp
    _ = (((P.divisors.filter fun d ↦ d.primeFactors.card ≤ L).card : ℕ) : ℝ) *
          (2 : ℝ) ^ L := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ ((z ^ L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ L := by
      gcongr
      exact_mod_cast Erdos387.card_brunSupport_le (k := 1) hz
    _ = brunEndpointError z L := rfl

theorem errSum_brunLowerWeight_le
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z L : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p}
    (hz : 1 ≤ z) (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hlocal : ∀ p : ℕ, localNu shifts p ≤ 2) :
    (boundingSieve shifts hshifts X z hadmissible).errSum
        (Erdos387.brunLowerWeight L) ≤ brunEndpointError z L := by
  apply errSum_brunWeight_le hz hshiftX hlocal
  · exact Erdos387.abs_brunLowerWeight_le_one L
  · intro d hd
    unfold Erdos387.brunLowerWeight
    rw [if_neg]
    simpa [Erdos387.cardDistinctFactors_eq_primeFactors_card] using hd

theorem errSum_brunUpperWeight_le
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z L : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p}
    (hz : 1 ≤ z) (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hlocal : ∀ p : ℕ, localNu shifts p ≤ 2) :
    (boundingSieve shifts hshifts X z hadmissible).errSum
        (Erdos387.brunUpperWeight L) ≤ brunEndpointError z L := by
  apply errSum_brunWeight_le hz hshiftX hlocal
  · exact Erdos387.abs_brunUpperWeight_le_one L
  · intro d hd
    unfold Erdos387.brunUpperWeight
    rw [if_neg]
    simpa [Erdos387.cardDistinctFactors_eq_primeFactors_card] using hd

/-- Truncated-Brun lower cardinality bound, with the main-term tail left
explicit for later parameter selection. -/
theorem lower_cardinality_bound_brun
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z L : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p}
    (hz : 1 ≤ z) (hL : Odd L)
    (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hlocal : ∀ p : ℕ, localNu shifts p ≤ 2) :
    let V := Erdos387.finiteEulerProduct
      (Erdos387.sievePrimeProduct 1 z).primeFactors
      (fun p ↦ shiftNu shifts p)
    let T := Erdos387.brunSubsetTail
      (Erdos387.sievePrimeProduct 1 z).primeFactors
      (fun p ↦ shiftNu shifts p) L
    (X : ℝ) * (V - T) - brunEndpointError z L ≤
      ((candidates shifts X z).card : ℝ) := by
  dsimp only
  let s := boundingSieve shifts hshifts X z hadmissible
  let V := Erdos387.finiteEulerProduct
    (Erdos387.sievePrimeProduct 1 z).primeFactors
    (fun p ↦ shiftNu shifts p)
  let T := Erdos387.brunSubsetTail
    (Erdos387.sievePrimeProduct 1 z).primeFactors
    (fun p ↦ shiftNu shifts p) L
  change (X : ℝ) * (V - T) - brunEndpointError z L ≤
    ((candidates shifts X z).card : ℝ)
  have hmainAbs :=
    Erdos387.boundingSieve_abs_mainSum_brunLowerWeight_sub_euler_le s L
  have hmain : V - T ≤ s.mainSum (Erdos387.brunLowerWeight L) := by
    change |s.mainSum (Erdos387.brunLowerWeight L) - V| ≤ T at hmainAbs
    linarith [abs_le.mp hmainAbs]
  have herr := errSum_brunLowerWeight_le
    (shifts := shifts) (hshifts := hshifts) (X := X) (z := z)
    (L := L) (hadmissible := hadmissible) hz hshiftX hlocal
  have hlower := s.totalMass_mainSum_sub_errSum_le_siftedSum
    (Erdos387.brunLowerWeight L)
    (Erdos387.brunLowerWeight_isLowerOnProdPrimes s hL)
  rw [show s.totalMass = X by rfl,
    show s.siftedSum = ((candidates shifts X z).card : ℝ) by
      exact boundingSieve_siftedSum] at hlower
  have hmul := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg X)
  exact (sub_le_sub hmul herr).trans hlower

/-- Truncated-Brun upper cardinality bound. -/
theorem upper_cardinality_bound_brun
    {shifts : Finset ℕ} {hshifts : shifts.Nonempty} {X z L : ℕ}
    {hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p}
    (hz : 1 ≤ z) (hL : Even L)
    (hshiftX : ∀ s ∈ shifts, s ≤ X)
    (hlocal : ∀ p : ℕ, localNu shifts p ≤ 2) :
    let V := Erdos387.finiteEulerProduct
      (Erdos387.sievePrimeProduct 1 z).primeFactors
      (fun p ↦ shiftNu shifts p)
    let T := Erdos387.brunSubsetTail
      (Erdos387.sievePrimeProduct 1 z).primeFactors
      (fun p ↦ shiftNu shifts p) L
    ((candidates shifts X z).card : ℝ) ≤
      (X : ℝ) * (V + T) + brunEndpointError z L := by
  dsimp only
  let s := boundingSieve shifts hshifts X z hadmissible
  let V := Erdos387.finiteEulerProduct
    (Erdos387.sievePrimeProduct 1 z).primeFactors
    (fun p ↦ shiftNu shifts p)
  let T := Erdos387.brunSubsetTail
    (Erdos387.sievePrimeProduct 1 z).primeFactors
    (fun p ↦ shiftNu shifts p) L
  change ((candidates shifts X z).card : ℝ) ≤
    (X : ℝ) * (V + T) + brunEndpointError z L
  have hmainAbs :=
    Erdos387.boundingSieve_abs_mainSum_brunUpperWeight_sub_euler_le s L
  have hmain : s.mainSum (Erdos387.brunUpperWeight L) ≤ V + T := by
    change |s.mainSum (Erdos387.brunUpperWeight L) - V| ≤ T at hmainAbs
    linarith [abs_le.mp hmainAbs]
  have herr := errSum_brunUpperWeight_le
    (shifts := shifts) (hshifts := hshifts) (X := X) (z := z)
    (L := L) (hadmissible := hadmissible) hz hshiftX hlocal
  have hupper := s.siftedSum_le_totalMass_mainSum_add_errSum
    (Erdos387.brunUpperWeight L)
    (Erdos387.brunUpperWeight_isUpperOnProdPrimes s hL)
  rw [show s.totalMass = X by rfl,
    show s.siftedSum = ((candidates shifts X z).card : ℝ) by
      exact boundingSieve_siftedSum] at hupper
  have hmul := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg X)
  exact hupper.trans (add_le_add hmul herr)

theorem sieveProduct_primeFactors (z : ℕ) :
    (Erdos387.sievePrimeProduct 1 z).primeFactors =
      Erdos387.sievePrimes 1 z := by
  unfold Erdos387.sievePrimeProduct
  exact Nat.primeFactors_prod fun p hp ↦
    (Erdos387.mem_sievePrimes.mp hp).1

theorem sievePrimes_one_eq_primesThrough {z : ℕ} (hz : 2 ≤ z) :
    Erdos387.sievePrimes 1 z = Erdos469.primesThrough (z - 1) := by
  ext p
  rw [Erdos387.mem_sievePrimes, Erdos469.mem_primesThrough]
  constructor
  · rintro ⟨hp, _hpOne, hpz⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hpz⟩
    exact ⟨hp, hp.one_lt, by omega⟩

/-- The one-shift local mass for rough integers. -/
noncomputable def roughEulerMass (z : ℕ) : ℝ :=
  Erdos387.finiteEulerProduct
    (Erdos387.sievePrimeProduct 1 z).primeFactors
    (fun p ↦ shiftNu ({0} : Finset ℕ) p)

theorem roughEulerMass_eq_mertensProduct {z : ℕ} (hz : 2 ≤ z) :
    roughEulerMass z =
      (Erdos469.primesThrough (z - 1)).prod Erdos469.mertensLinearFactor := by
  rw [roughEulerMass, Erdos387.finiteEulerProduct,
    sieveProduct_primeFactors, sievePrimes_one_eq_primesThrough hz]
  apply Finset.prod_congr rfl
  intro p hp
  have hpPrime := (Erdos469.mem_primesThrough.mp hp).1
  rw [shiftNu_prime hpPrime, localNu_singleton]
  simp [Erdos469.mertensLinearFactor, zpow_neg, div_eq_mul_inv]

theorem roughEulerMass_bounds {z : ℕ} (hz : 3 ≤ z) :
    Erdos469.naturalLinearMertensLower / Real.log (z - 1 : ℕ) ≤
        roughEulerMass z ∧
      roughEulerMass z ≤
        Erdos469.naturalLinearMertensUpper / Real.log (z - 1 : ℕ) := by
  rw [roughEulerMass_eq_mertensProduct (by omega)]
  exact Erdos469.natural_linearMertensProduct_bounds (by omega)

/-- The primes below `z` split into `2` and the odd primes in `(2,z)`. -/
theorem sieveProduct_primeFactors_eq_insert_two_odd {z : ℕ} (hz : 3 ≤ z) :
    (Erdos387.sievePrimeProduct 1 z).primeFactors =
      insert 2 (Erdos851.sievePrimes 2 (z - 1)) := by
  rw [sieveProduct_primeFactors]
  ext p
  simp only [Erdos387.mem_sievePrimes, Erdos851.mem_sievePrimes,
    Finset.mem_insert]
  constructor
  · rintro ⟨hp, hp1, hpz⟩
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · exact Or.inr ⟨by omega, by omega, hp⟩
  · rintro (rfl | ⟨hp2, hpz, hp⟩)
    · exact ⟨Nat.prime_two, by norm_num, by omega⟩
    · exact ⟨hp, hp.one_lt, by omega⟩

theorem two_not_mem_oddSievePrimes (y : ℕ) :
    2 ∉ Erdos851.sievePrimes 2 y := by
  simp [Erdos851.mem_sievePrimes]

/-- Removing the prime `2` doubles the one-shift Euler mass. -/
theorem odd_oneShiftEuler_eq_two_mul_roughEulerMass {z : ℕ} (hz : 3 ≤ z) :
    Erdos851.localEulerProduct Erdos851.oneShiftDensity 2 (z - 1) =
      2 * roughEulerMass z := by
  rw [roughEulerMass, Erdos387.finiteEulerProduct,
    sieveProduct_primeFactors_eq_insert_two_odd hz,
    Finset.prod_insert (two_not_mem_oddSievePrimes (z - 1))]
  have htwo : shiftNu ({0} : Finset ℕ) 2 = (2 : ℝ)⁻¹ := by
    rw [shiftNu_prime Nat.prime_two, localNu_singleton]
    norm_num
  rw [htwo]
  simp only [Erdos851.localEulerProduct]
  have hodd :
      (∏ p ∈ Erdos851.sievePrimes 2 (z - 1),
          (1 - shiftNu ({0} : Finset ℕ) p)) =
        ∏ p ∈ Erdos851.sievePrimes 2 (z - 1),
          (1 - Erdos851.oneShiftDensity p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [Erdos851.shiftNu_singleton_prime 0
      (Erdos851.mem_sievePrimes.mp hp).2.2]
  rw [hodd]
  ring

/-- The full two-shift Euler mass used by the exact moment sieve. -/
noncomputable def pairEulerMass (s t z : ℕ) : ℝ :=
  Erdos387.finiteEulerProduct
    (Erdos387.sievePrimeProduct 1 z).primeFactors
    (fun p ↦ shiftNu ({s, t} : Finset ℕ) p)

/-- For same-parity shifts, the prime `2` contributes `1/2`; the remaining
pair product is the square of the odd one-shift mass times its exact direct
correction. -/
theorem pairEulerMass_eq_two_mul_sq_mul_correction
    {s t z : ℕ} (hz : 3 ≤ z) (hparity : s % 2 = t % 2) :
    pairEulerMass s t z =
      2 * roughEulerMass z ^ 2 *
        ∏ p ∈ Erdos851.sievePrimes 2 (z - 1),
          Erdos851.pairDirectCorrection (Nat.dist s t) p := by
  rw [pairEulerMass, Erdos387.finiteEulerProduct,
    sieveProduct_primeFactors_eq_insert_two_odd hz,
    Finset.prod_insert (two_not_mem_oddSievePrimes (z - 1))]
  have htwo : shiftNu ({s, t} : Finset ℕ) 2 = (2 : ℝ)⁻¹ := by
    rw [shiftNu_prime Nat.prime_two,
      localNu_pair_eq_one_iff.mpr hparity]
    norm_num
  rw [htwo]
  have hodd :
      (∏ p ∈ Erdos851.sievePrimes 2 (z - 1),
          (1 - shiftNu ({s, t} : Finset ℕ) p)) =
        Erdos851.localEulerProduct
          (Erdos851.pairShiftDensity (Nat.dist s t)) 2 (z - 1) := by
    simp only [Erdos851.localEulerProduct]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Erdos851.shiftNu_pair_prime s t
      (Erdos851.mem_sievePrimes.mp hp).2.2]
  rw [hodd, Erdos851.pairShift_localEulerProduct_eq (Nat.dist s t)
    (by norm_num : 2 ≤ 2),
    odd_oneShiftEuler_eq_two_mul_roughEulerMass hz]
  ring

theorem singletonEulerMass (s z : ℕ) :
    Erdos387.finiteEulerProduct
        (Erdos387.sievePrimeProduct 1 z).primeFactors
        (fun p ↦ shiftNu ({s} : Finset ℕ) p) = roughEulerMass z := by
  unfold roughEulerMass Erdos387.finiteEulerProduct
  apply Finset.prod_congr rfl
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  change 1 - shiftNu ({s} : Finset ℕ) p =
    1 - shiftNu ({0} : Finset ℕ) p
  rw [Erdos851.shiftNu_singleton_prime s hpPrime,
    Erdos851.shiftNu_singleton_prime 0 hpPrime]

/-- A uniform local comparison for all admissible one- and two-shift
systems.  The deliberately coarse constant `18` handles the worst local
case `ν(3)=2`. -/
lemma one_add_two_shiftNu_le_harmonic_mul
    {shifts : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hadm : localNu shifts p < p) (hlocal : localNu shifts p ≤ 2) :
    1 + 2 * shiftNu shifts p ≤
      (1 + (18 : ℝ) / p) * (1 - shiftNu shifts p) := by
  rw [shiftNu_prime hp]
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcases : localNu shifts p = 0 ∨
      localNu shifts p = 1 ∨ localNu shifts p = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · rw [hzero]
    simp only [CharP.cast_eq_zero, zero_div, mul_zero, add_zero, sub_zero, mul_one,
      le_add_iff_nonneg_right, ge_iff_le]
    positivity
  · rw [hone]
    have hpTwoR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    field_simp
    ring_nf
    nlinarith
  · rw [htwo]
    have hp3 : 3 ≤ p := by omega
    have hpThreeR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    field_simp
    ring_nf
    nlinarith

/-- The complete powers-of-two moment of the local densities is at most a
fixed polynomial times the Euler product.  This elementary estimate is what
makes a logarithmic Brun depth sufficient. -/
theorem shiftMomentProduct_le_poly_mul_euler
    {shifts : Finset ℕ} {z : ℕ}
    (hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p)
    (hlocal : ∀ p : ℕ, localNu shifts p ≤ 2) :
    (∏ p ∈ (Erdos387.sievePrimeProduct 1 z).primeFactors,
        (1 + 2 * shiftNu shifts p)) ≤
      (((z + 1 : ℕ) : ℝ) ^ 18) *
        Erdos387.finiteEulerProduct
          (Erdos387.sievePrimeProduct 1 z).primeFactors
          (fun p ↦ shiftNu shifts p) := by
  let P := (Erdos387.sievePrimeProduct 1 z).primeFactors
  have hP (p : ℕ) (hpP : p ∈ P) :
      p.Prime ∧ 0 < p ∧ p ≤ z := by
    have hp := Nat.prime_of_mem_primeFactors hpP
    have hpDvd := Nat.dvd_of_mem_primeFactors hpP
    have hpMem := Erdos387.mem_sievePrimes.mp
      (Erdos387.prime_mem_sievePrimes_of_dvd_product hp hpDvd)
    exact ⟨hp, hp.pos, hpMem.2.2.le⟩
  have hfactorNonneg (p : ℕ) (hpP : p ∈ P) :
      0 ≤ 1 - shiftNu shifts p := by
    have hp := (hP p hpP).1
    rw [shiftNu_prime hp]
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp.pos)).mpr
      (by exact_mod_cast (hadmissible p hp
        (Erdos387.mem_sievePrimes.mp
          (Erdos387.prime_mem_sievePrimes_of_dvd_product hp
            (Nat.dvd_of_mem_primeFactors hpP))).2.2).le))
  calc
    (∏ p ∈ P, (1 + 2 * shiftNu shifts p)) ≤
        ∏ p ∈ P,
          ((1 + (18 : ℝ) / p) * (1 - shiftNu shifts p)) := by
      apply Finset.prod_le_prod
      · intro p hpP
        have hp := (hP p hpP).1
        rw [shiftNu_prime hp]
        positivity
      · intro p hpP
        have hp := (hP p hpP).1
        exact one_add_two_shiftNu_le_harmonic_mul hp
          (hadmissible p hp
            (Erdos387.mem_sievePrimes.mp
              (Erdos387.prime_mem_sievePrimes_of_dvd_product hp
                (Nat.dvd_of_mem_primeFactors hpP))).2.2)
          (hlocal p)
    _ = (∏ p ∈ P, (1 + (18 : ℝ) / p)) *
          Erdos387.finiteEulerProduct P (fun p ↦ shiftNu shifts p) := by
      rw [Finset.prod_mul_distrib]
      rfl
    _ ≤ (((z + 1 : ℕ) : ℝ) ^ 18) *
          Erdos387.finiteEulerProduct P (fun p ↦ shiftNu shifts p) := by
      exact mul_le_mul_of_nonneg_right
        (Erdos387.prod_one_add_nat_div_le_pow P 18 z
          (fun p hp ↦ (hP p hp).2.1) (fun p hp ↦ (hP p hp).2.2))
        (by
          unfold Erdos387.finiteEulerProduct
          exact Finset.prod_nonneg hfactorNonneg)

/-- A numerical power-of-two comparison turns the polynomial moment bound
into an arbitrary relative Brun-tail bound. -/
theorem brunSubsetTail_le_eta_mul_euler
    {shifts : Finset ℕ} {z L : ℕ} {eta : ℝ}
    (_heta : 0 ≤ eta)
    (hadmissible : ∀ p : ℕ, p.Prime → p < z → localNu shifts p < p)
    (hlocal : ∀ p : ℕ, localNu shifts p ≤ 2)
    (hpow : (((z + 1 : ℕ) : ℝ) ^ 18) ≤
      eta * (2 : ℝ) ^ (L + 1)) :
    Erdos387.brunSubsetTail
        (Erdos387.sievePrimeProduct 1 z).primeFactors
        (fun p ↦ shiftNu shifts p) L ≤
      eta * Erdos387.finiteEulerProduct
        (Erdos387.sievePrimeProduct 1 z).primeFactors
        (fun p ↦ shiftNu shifts p) := by
  let P := (Erdos387.sievePrimeProduct 1 z).primeFactors
  let V := Erdos387.finiteEulerProduct P (fun p ↦ shiftNu shifts p)
  let T := Erdos387.brunSubsetTail P (fun p ↦ shiftNu shifts p) L
  have hV : 0 ≤ V := by
    unfold V Erdos387.finiteEulerProduct
    apply Finset.prod_nonneg
    intro p hpP
    have hp := Nat.prime_of_mem_primeFactors hpP
    change 0 ≤ 1 - shiftNu shifts p
    rw [shiftNu_prime hp]
    have hpMem := Erdos387.mem_sievePrimes.mp
      (Erdos387.prime_mem_sievePrimes_of_dvd_product hp
        (Nat.dvd_of_mem_primeFactors hpP))
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp.pos)).mpr
      (by exact_mod_cast (hadmissible p hp hpMem.2.2).le))
  have htail := Erdos387.pow_two_mul_brunSubsetTail_le
    P (fun p ↦ shiftNu shifts p) L (by
      intro p hpP
      rw [shiftNu_prime (Nat.prime_of_mem_primeFactors hpP)]
      positivity)
  have hmoment := shiftMomentProduct_le_poly_mul_euler
    hadmissible hlocal
  have hpowpos : 0 < (2 : ℝ) ^ (L + 1) := by positivity
  change T ≤ eta * V
  apply (mul_le_mul_iff_of_pos_left hpowpos).mp
  calc
    (2 : ℝ) ^ (L + 1) * T ≤
        ∏ p ∈ P, (1 + 2 * shiftNu shifts p) := htail
    _ ≤ (((z + 1 : ℕ) : ℝ) ^ 18) * V := by
      simpa [P, V] using hmoment
    _ ≤ (eta * (2 : ℝ) ^ (L + 1)) * V :=
      mul_le_mul_of_nonneg_right hpow hV
    _ = (2 : ℝ) ^ (L + 1) * (eta * V) := by ring

end FullShiftSieve

/-! ## The exact ordinary-difference correction average -/

/-- Sum of the positive triangular weights supported on multiples of `q`.
This is the floor estimate behind the mean-one pair correction. -/
lemma triangular_multiples_le (K q : ℕ) (hq : 0 < q) :
    2 * (∑ d ∈ (Finset.Ico 1 K).filter (q ∣ ·), (K - d : ℝ)) ≤
      (K : ℝ) ^ 2 / q := by
  let n := (K - 1) / q
  have hset : (Finset.Ico 1 K).filter (q ∣ ·) =
      (Finset.Ioc 0 n).image (fun b ↦ q * b) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hd1, hdK⟩, hdvd⟩
      obtain ⟨b, rfl⟩ := hdvd
      refine ⟨b, ?_, rfl⟩
      constructor
      · by_contra hb
        simp only [Nat.not_lt, Nat.le_zero] at hb
        subst b
        simp at hd1
      · apply (Nat.le_div_iff_mul_le hq).2
        rw [Nat.mul_comm]
        omega
    · rintro ⟨b, ⟨hb0, hbn⟩, rfl⟩
      have hmul : q * b ≤ K - 1 := by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).1 hbn
      constructor
      · constructor
        · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne' hb0.ne')
        · have hmul' : b * q ≤ K - 1 := by simpa [Nat.mul_comm] using hmul
          have hprodpos : 0 < b * q := Nat.mul_pos hb0 hq
          have hKpos : 0 < K := hprodpos.trans_le (hmul'.trans (Nat.sub_le K 1))
          simpa [Nat.mul_comm] using
            hmul'.trans_lt (Nat.sub_lt hKpos (by norm_num))
      · exact dvd_mul_right q b
  have hinj : Set.InjOn (fun b : ℕ ↦ q * b) (↑(Finset.Ioc 0 n) : Set ℕ) := by
    intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hq hab
  rw [hset, Finset.sum_image hinj]
  have hsumCast :
      (∑ b ∈ Finset.Ioc 0 n, (b : ℝ)) =
        (n : ℝ) * (n + 1 : ℕ) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
        have hIoc : Finset.Ioc 0 (n + 1) =
            insert (n + 1) (Finset.Ioc 0 n) := by
          ext b
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        rw [hIoc, Finset.sum_insert (by simp), ih]
        push_cast
        ring
  have hsum :
      (∑ b ∈ Finset.Ioc 0 n, ((K : ℝ) - (q * b : ℕ))) =
        (n : ℝ) * K - (q : ℝ) * ((n : ℝ) * (n + 1 : ℕ) / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const]
    simp_rw [Nat.cast_mul]
    rw [← Finset.mul_sum, hsumCast]
    have hcard : (Finset.Ioc 0 n).card = n := by simp
    rw [hcard]
    simp only [nsmul_eq_mul]
  simpa only [Nat.cast_mul] using (show
    2 * (∑ b ∈ Finset.Ioc 0 n, ((K : ℝ) - (q * b : ℕ))) ≤
        (K : ℝ) ^ 2 / q by
    rw [hsum]
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    rw [le_div_iff₀ hqR]
    have hnq : (n : ℝ) * q ≤ K := by
      exact_mod_cast (show n * q ≤ K by
        dsimp [n]
        exact (Nat.div_mul_le_self (K - 1) q).trans (Nat.sub_le K 1))
    have hn : (0 : ℝ) ≤ n := by positivity
    have hq0 : (0 : ℝ) ≤ q := hqR.le
    have hsquare : 0 ≤ ((K : ℝ) - (n : ℝ) * q) ^ 2 := sq_nonneg _
    norm_num [Nat.cast_add] at ⊢
    nlinarith [mul_nonneg (sq_nonneg (q : ℝ)) hn])

noncomputable def pairCorrectionBase (p : ℕ) : ℝ :=
  1 - (((p : ℝ) - 1) ^ 2)⁻¹

noncomputable def pairCorrectionBump (p : ℕ) : ℝ :=
  (p : ℝ) / ((p : ℝ) - 1) ^ 2

lemma pairDirectCorrection_eq_bump_add_base {h p : ℕ} (hp2 : 2 < p) :
    Erdos851.pairDirectCorrection h p =
      (if p ∣ h then pairCorrectionBump p else 0) + pairCorrectionBase p := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpm1 : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  simp only [Erdos851.pairDirectCorrection, pairCorrectionBump,
    pairCorrectionBase]
  split_ifs
  · field_simp [hp0, hpm1]
    ring
  · ring

lemma pairCorrectionBase_nonneg {p : ℕ} (hp2 : 2 < p) :
    0 ≤ pairCorrectionBase p := by
  have h := Erdos851.pairDirectCorrection_nonneg (h := 1) hp2
  have hpnot : ¬p ∣ 1 := by
    intro hp
    exact (by omega : p ≠ 1) (Nat.dvd_one.mp hp)
  simpa [Erdos851.pairDirectCorrection, hpnot, pairCorrectionBase] using h

lemma pairCorrectionBump_nonneg (p : ℕ) : 0 ≤ pairCorrectionBump p := by
  unfold pairCorrectionBump
  positivity

lemma pairCorrection_expectedLocal {p : ℕ} (hp2 : 2 < p) :
    pairCorrectionBump p / p + pairCorrectionBase p = 1 := by
  have hpR : (0 : ℝ) < p := by positivity
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    positivity
  unfold pairCorrectionBump pairCorrectionBase
  field_simp [hpR.ne', hpm1]
  ring

lemma prod_bumpIndicator_eq
    {T : Finset ℕ} (hprime : ∀ p ∈ T, p.Prime) (d : ℕ) :
    (∏ p ∈ T, if p ∣ d then pairCorrectionBump p else 0) =
      if (∏ p ∈ T, p) ∣ d then
        ∏ p ∈ T, pairCorrectionBump p else 0 := by
  by_cases hprod : (∏ p ∈ T, p) ∣ d
  · rw [if_pos hprod]
    apply Finset.prod_congr rfl
    intro p hp
    have hpd : p ∣ d := (Finset.dvd_prod_of_mem id hp).trans hprod
    simp [hpd]
  · rw [if_neg hprod]
    have hnall : ¬∀ p ∈ T, p ∣ d := by
      intro hall
      exact hprod (Finset.prod_primes_dvd d
        (fun p hp ↦ (hprime p hp).prime) hall)
    push Not at hnall
    obtain ⟨p, hpT, hpd⟩ := hnall
    apply Finset.prod_eq_zero hpT
    rw [if_neg hpd]

lemma pairCorrection_coeff_sum_eq_one
    (P : Finset ℕ) (_hprime : ∀ p ∈ P, p.Prime) (hp2 : ∀ p ∈ P, 2 < p) :
    (∑ T ∈ P.powerset,
        ((∏ p ∈ T, pairCorrectionBump p) /
          ((∏ p ∈ T, p : ℕ) : ℝ)) *
        ∏ p ∈ P \ T, pairCorrectionBase p) = 1 := by
  have hquot (T : Finset ℕ) (hT : T ⊆ P) :
      (∏ p ∈ T, pairCorrectionBump p) /
          ((∏ p ∈ T, p : ℕ) : ℝ) =
        ∏ p ∈ T, (pairCorrectionBump p / p) := by
    rw [Nat.cast_prod, Finset.prod_div_distrib]
  calc
    (∑ T ∈ P.powerset,
        ((∏ p ∈ T, pairCorrectionBump p) /
          ((∏ p ∈ T, p : ℕ) : ℝ)) *
        ∏ p ∈ P \ T, pairCorrectionBase p) =
        ∑ T ∈ P.powerset,
          (∏ p ∈ T, pairCorrectionBump p / p) *
            ∏ p ∈ P \ T, pairCorrectionBase p := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [hquot T (Finset.mem_powerset.mp hT)]
    _ = ∏ p ∈ P,
          (pairCorrectionBump p / p + pairCorrectionBase p) :=
      (Finset.prod_add _ _ P).symm
    _ = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      exact pairCorrection_expectedLocal (hp2 p hp)

lemma pairCorrectionProduct_eq_subsetSum
    (P : Finset ℕ) (hp2 : ∀ p ∈ P, 2 < p) (d : ℕ) :
    (∏ p ∈ P, Erdos851.pairDirectCorrection d p) =
      ∑ T ∈ P.powerset,
        (∏ p ∈ T, if p ∣ d then pairCorrectionBump p else 0) *
          ∏ p ∈ P \ T, pairCorrectionBase p := by
  calc
    (∏ p ∈ P, Erdos851.pairDirectCorrection d p) =
        ∏ p ∈ P,
          ((if p ∣ d then pairCorrectionBump p else 0) +
            pairCorrectionBase p) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact pairDirectCorrection_eq_bump_add_base (hp2 p hp)
    _ = _ := Finset.prod_add _ _ P

lemma weighted_bumpIndicator_le
    (T : Finset ℕ) (hprime : ∀ p ∈ T, p.Prime) (K : ℕ) :
    2 * (∑ d ∈ Finset.Ico 1 K, (K - d : ℝ) *
        ∏ p ∈ T, if p ∣ d then pairCorrectionBump p else 0) ≤
      (K : ℝ) ^ 2 *
        ((∏ p ∈ T, pairCorrectionBump p) /
          ((∏ p ∈ T, p : ℕ) : ℝ)) := by
  let q := ∏ p ∈ T, p
  let B := ∏ p ∈ T, pairCorrectionBump p
  have hq : 0 < q := by
    dsimp [q]
    exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Finset.prod_nonneg fun p hp ↦ pairCorrectionBump_nonneg p
  have hrewrite :
      2 * (∑ d ∈ Finset.Ico 1 K, (K - d : ℝ) *
          ∏ p ∈ T, if p ∣ d then pairCorrectionBump p else 0) =
        B * (2 * ∑ d ∈ (Finset.Ico 1 K).filter (q ∣ ·), (K - d : ℝ)) := by
    simp_rw [prod_bumpIndicator_eq hprime]
    dsimp only [q, B]
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [hrewrite]
  calc
    B * (2 * ∑ d ∈ (Finset.Ico 1 K).filter (q ∣ ·), (K - d : ℝ)) ≤
        B * ((K : ℝ) ^ 2 / q) :=
      mul_le_mul_of_nonneg_left (triangular_multiples_le K q hq) hB
    _ = (K : ℝ) ^ 2 * (B / q) := by ring
    _ = _ := rfl

/-- The exact pair correction has mean at most one against the ordered
triangular difference weights. -/
theorem pairCorrection_triangular_sum_le
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hp2 : ∀ p ∈ P, 2 < p) (K : ℕ) :
    2 * (∑ d ∈ Finset.Ico 1 K, (K - d : ℝ) *
        ∏ p ∈ P, Erdos851.pairDirectCorrection d p) ≤ (K : ℝ) ^ 2 := by
  have hrewrite :
      2 * (∑ d ∈ Finset.Ico 1 K, (K - d : ℝ) *
          ∏ p ∈ P, Erdos851.pairDirectCorrection d p) =
        ∑ T ∈ P.powerset,
          (∏ p ∈ P \ T, pairCorrectionBase p) *
            (2 * (∑ d ∈ Finset.Ico 1 K, (K - d : ℝ) *
              ∏ p ∈ T,
                if p ∣ d then pairCorrectionBump p else 0)) := by
    simp_rw [pairCorrectionProduct_eq_subsetSum P hp2]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T hT
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [hrewrite]
  calc
    (∑ T ∈ P.powerset,
        (∏ p ∈ P \ T, pairCorrectionBase p) *
          (2 * (∑ d ∈ Finset.Ico 1 K, (K - d : ℝ) *
            ∏ p ∈ T,
              if p ∣ d then pairCorrectionBump p else 0))) ≤
        ∑ T ∈ P.powerset,
          (∏ p ∈ P \ T, pairCorrectionBase p) *
            ((K : ℝ) ^ 2 *
              ((∏ p ∈ T, pairCorrectionBump p) /
                ((∏ p ∈ T, p : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro T hT
      apply mul_le_mul_of_nonneg_left
      · apply weighted_bumpIndicator_le T
        intro p hp
        exact hprime p (Finset.mem_powerset.mp hT hp)
      · apply Finset.prod_nonneg
        intro p hp
        exact pairCorrectionBase_nonneg
          (hp2 p (Finset.sdiff_subset hp))
    _ = (K : ℝ) ^ 2 *
        (∑ T ∈ P.powerset,
          ((∏ p ∈ T, pairCorrectionBump p) /
            ((∏ p ∈ T, p : ℕ) : ℝ)) *
              ∏ p ∈ P \ T, pairCorrectionBase p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      ring
    _ = (K : ℝ) ^ 2 := by
      rw [pairCorrection_coeff_sum_eq_one P hprime hp2, mul_one]

/-- An unweighted initial segment of the ordinary-difference correction
has uniformly bounded mean. -/
theorem pairCorrection_Icc_four_mul_le_eight_mul
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hp2 : ∀ p ∈ P, 2 < p) {H : ℕ} (hH : 0 < H) :
    (∑ d ∈ Finset.Icc 1 (4 * H),
        ∏ p ∈ P, Erdos851.pairDirectCorrection d p) ≤ (8 * H : ℕ) := by
  let C : ℕ → ℝ := fun d ↦
    ∏ p ∈ P, Erdos851.pairDirectCorrection d p
  have hC (d : ℕ) : 0 ≤ C d := by
    dsimp [C]
    exact Finset.prod_nonneg fun p hp ↦
      Erdos851.pairDirectCorrection_nonneg (hp2 p hp)
  have hsub : Finset.Icc 1 (4 * H) ⊆ Finset.Ico 1 (8 * H) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.mem_Ico]
    omega
  have hone :
      (∑ d ∈ Finset.Icc 1 (4 * H), (4 * (H : ℝ)) * C d) ≤
        ∑ d ∈ Finset.Icc 1 (4 * H), (8 * H - d : ℝ) * C d := by
    apply Finset.sum_le_sum
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have hw : (4 * H : ℝ) ≤ 8 * H - d := by
      have hdR : (d : ℝ) ≤ 4 * H := by exact_mod_cast hd'.2
      linarith
    exact mul_le_mul_of_nonneg_right hw (hC d)
  have htwo :
      (∑ d ∈ Finset.Icc 1 (4 * H), (8 * H - d : ℝ) * C d) ≤
        ∑ d ∈ Finset.Ico 1 (8 * H), (8 * H - d : ℝ) * C d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d hdBig hdSmall
    exact mul_nonneg (by
      have hd := Finset.mem_Ico.mp hdBig
      exact sub_nonneg.mpr (by exact_mod_cast hd.2.le)) (hC d)
  have htri := pairCorrection_triangular_sum_le P hprime hp2 (8 * H)
  have hmul :
      (8 * H : ℝ) * (∑ d ∈ Finset.Icc 1 (4 * H), C d) ≤
        (8 * H : ℝ) ^ 2 := by
    calc
      (8 * H : ℝ) * (∑ d ∈ Finset.Icc 1 (4 * H), C d) =
          2 * (∑ d ∈ Finset.Icc 1 (4 * H), (4 * (H : ℝ)) * C d) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        ring
      _ ≤ 2 * (∑ d ∈ Finset.Icc 1 (4 * H),
          (8 * H - d : ℝ) * C d) := mul_le_mul_of_nonneg_left hone (by norm_num)
      _ ≤ 2 * (∑ d ∈ Finset.Ico 1 (8 * H),
          (8 * H - d : ℝ) * C d) := mul_le_mul_of_nonneg_left htwo (by norm_num)
      _ ≤ (8 * H : ℝ) ^ 2 := by
        simpa only [C, Nat.cast_mul, Nat.cast_ofNat] using htri
  have hpos : (0 : ℝ) < 8 * H := by positivity
  have hcancel : (∑ d ∈ Finset.Icc 1 (4 * H), C d) ≤ (8 * H : ℝ) := by
    apply (mul_le_mul_iff_of_pos_left hpos).mp
    simpa only [pow_two] using hmul
  simpa only [C, Nat.cast_mul, Nat.cast_ofNat] using hcancel

/-- Odd-prime correction factors do not see the factor `2` in a
difference. -/
lemma pairDirectCorrection_two_mul {d p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) :
    Erdos851.pairDirectCorrection (2 * d) p =
      Erdos851.pairDirectCorrection d p := by
  have hdvd : p ∣ 2 * d ↔ p ∣ d := by
    constructor
    · intro h
      rcases hp.dvd_mul.mp h with htwo | hd
      · have : p ≤ 2 := Nat.le_of_dvd (by norm_num) htwo
        omega
      · exact hd
    · intro hd
      exact dvd_mul_of_dvd_right hd 2
  simp only [Erdos851.pairDirectCorrection, hdvd]

lemma sum_range_reverse (f : ℕ → ℝ) (H : ℕ) :
    (∑ j ∈ Finset.range H, f (H - j)) =
      ∑ d ∈ Finset.Ioc 0 H, f d := by
  apply Finset.sum_bij'
      (fun j _ ↦ H - j) (fun d _ ↦ H - d)
  · intro j hj
    rw [Finset.mem_Ioc]
    have hjH := Finset.mem_range.mp hj
    omega
  · intro d hd
    rw [Finset.mem_range]
    have hd' := Finset.mem_Ioc.mp hd
    omega
  · intro j hj
    have hjH := Finset.mem_range.mp hj
    omega
  · intro d hd
    have hd' := Finset.mem_Ioc.mp hd
    omega
  · intro j hj
    rfl

lemma triangularSum_succ (f : ℕ → ℝ) (H : ℕ) :
    (∑ d ∈ Finset.Ico 1 (H + 1), ((H + 1 - d : ℕ) : ℝ) * f d) =
      (∑ d ∈ Finset.Ico 1 H, ((H - d : ℕ) : ℝ) * f d) +
        ∑ d ∈ Finset.Ioc 0 H, f d := by
  by_cases hH : H = 0
  · subst H
    simp
  have hHpos : 0 < H := Nat.pos_of_ne_zero hH
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ H)]
  have hinside :
      (∑ d ∈ Finset.Ico 1 H, ((H + 1 - d : ℕ) : ℝ) * f d) =
        (∑ d ∈ Finset.Ico 1 H, ((H - d : ℕ) : ℝ) * f d) +
          ∑ d ∈ Finset.Ico 1 H, f d := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := Finset.mem_Ico.mp hd
    rw [show H + 1 - d = (H - d) + 1 by omega]
    push_cast
    ring
  rw [hinside]
  have hIoc : Finset.Ioc 0 H = insert H (Finset.Ico 1 H) := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hIoc, Finset.sum_insert (by simp)]
  simp
  ring

/-- Ordered unequal pairs from `[0,H)` are grouped by their positive
distance. -/
theorem ordered_dist_sum_eq_triangular (f : ℕ → ℝ) (H : ℕ) :
    (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        if i = j then 0 else f (Nat.dist i j)) =
      2 * ∑ d ∈ Finset.Ico 1 H, ((H - d : ℕ) : ℝ) * f d := by
  induction H with
  | zero => simp
  | succ H ih =>
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      have hcross₁ :
          (∑ i ∈ Finset.range H,
              (if i = H then 0 else f (Nat.dist i H))) =
            ∑ d ∈ Finset.Ioc 0 H, f d := by
        calc
          (∑ i ∈ Finset.range H,
              (if i = H then 0 else f (Nat.dist i H))) =
              ∑ i ∈ Finset.range H, f (H - i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hiH := Finset.mem_range.mp hi
            rw [if_neg (by omega), Nat.dist_eq_sub_of_le (by omega)]
          _ = _ := sum_range_reverse f H
      have hcross₂ :
          (∑ j ∈ Finset.range H,
              (if H = j then 0 else f (Nat.dist H j))) =
            ∑ d ∈ Finset.Ioc 0 H, f d := by
        calc
          (∑ j ∈ Finset.range H,
              (if H = j then 0 else f (Nat.dist H j))) =
              ∑ j ∈ Finset.range H, f (H - j) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjH := Finset.mem_range.mp hj
            rw [if_neg (by omega), Nat.dist_eq_sub_of_le_right (by omega)]
          _ = _ := sum_range_reverse f H
      rw [Finset.sum_add_distrib]
      rw [hcross₁, hcross₂, ih, triangularSum_succ]
      simp only [if_true]
      ring

lemma sum_pair_diagonal_const {α : Type*} [DecidableEq α]
    (S : Finset α) (B : ℝ) :
    (∑ s ∈ S, ∑ t ∈ S, if s = t then B else 0) =
      (S.card : ℝ) * B := by
  calc
    (∑ s ∈ S, ∑ t ∈ S, if s = t then B else 0) =
        ∑ _s ∈ S, B := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [hs]
    _ = (S.card : ℝ) * B := by simp

lemma sum_pair_mul {α : Type*}
    (S : Finset α) (A : ℝ) (f : α → α → ℝ) :
    (∑ s ∈ S, ∑ t ∈ S, A * f s t) =
      A * ∑ s ∈ S, ∑ t ∈ S, f s t := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]

lemma sum_pair_if_diag {α : Type*} [DecidableEq α]
    (S : Finset α) (B A : ℝ) (f : α → α → ℝ) :
    (∑ s ∈ S, ∑ t ∈ S,
        if s = t then B else A * f s t) =
      (S.card : ℝ) * B + A *
        ∑ s ∈ S, ∑ t ∈ S, if s = t then 0 else f s t := by
  calc
    (∑ s ∈ S, ∑ t ∈ S,
        if s = t then B else A * f s t) =
        (∑ s ∈ S, ∑ t ∈ S,
          if s = t then B else 0) +
        ∑ s ∈ S, ∑ t ∈ S,
          A * (if s = t then 0 else f s t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hst : s = t <;> simp [hst]
    _ = (S.card : ℝ) * B + A *
        ∑ s ∈ S, ∑ t ∈ S, if s = t then 0 else f s t := by
      rw [sum_pair_diagonal_const, sum_pair_mul]

lemma sum_pair_affine {α : Type*}
    (S : Finset α) (A E : ℝ) (f : α → α → ℝ) :
    (∑ s ∈ S, ∑ t ∈ S, (A * f s t + E)) =
      A * (∑ s ∈ S, ∑ t ∈ S, f s t) +
        (S.card : ℝ) ^ 2 * E := by
  calc
    (∑ s ∈ S, ∑ t ∈ S, (A * f s t + E)) =
        (∑ s ∈ S, ∑ t ∈ S, A * f s t) +
          ∑ s ∈ S, ∑ _t ∈ S, E := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.sum_add_distrib]
    _ = A * (∑ s ∈ S, ∑ t ∈ S, f s t) +
        (S.card : ℝ) ^ 2 * E := by
      rw [sum_pair_mul]
      simp
      ring

/-- A block of equally spaced shifts.  The common parity is what makes the
full two-shift sieve admissible at the prime `2`. -/
def evenShifts (H : ℕ) : Finset ℕ :=
  (Finset.range H).image fun j ↦ 2 * j

/-- Reindex a sum over the even shift block by its half. -/
lemma sum_evenShifts_eq_range (f : ℕ → ℝ) (H : ℕ) :
    (∑ s ∈ evenShifts H, f s) = ∑ j ∈ Finset.range H, f (2 * j) := by
  rw [evenShifts, Finset.sum_image]
  intro i _hi j _hj hij
  change 2 * i = 2 * j at hij
  omega

@[simp] theorem evenShifts_card (H : ℕ) : (evenShifts H).card = H := by
  rw [evenShifts, Finset.card_image_of_injective (Finset.range H)]
  · exact Finset.card_range H
  · intro i j hij
    change 2 * i = 2 * j at hij
    omega

lemma evenShifts_le {H X s : ℕ} (hHX : 2 * H ≤ X)
    (hs : s ∈ evenShifts H) : s ≤ X := by
  rw [evenShifts, Finset.mem_image] at hs
  obtain ⟨j, hj, rfl⟩ := hs
  have hjH : j < H := Finset.mem_range.mp hj
  omega

lemma evenShifts_sameParity {H s t : ℕ}
    (hs : s ∈ evenShifts H) (ht : t ∈ evenShifts H) :
    s % 2 = t % 2 := by
  rw [evenShifts, Finset.mem_image] at hs ht
  obtain ⟨j, _hj, rfl⟩ := hs
  obtain ⟨k, _hk, rfl⟩ := ht
  simp

/-- The total off-diagonal direct-correction mass of the even shift block
is at most the square of its length. -/
theorem evenShifts_pairCorrection_offdiag_le (H z : ℕ) :
    (∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
        if s = t then 0 else
          ∏ p ∈ Erdos851.sievePrimes 2 (z - 1),
            Erdos851.pairDirectCorrection (Nat.dist s t) p) ≤
      (H : ℝ) ^ 2 := by
  let P := Erdos851.sievePrimes 2 (z - 1)
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (Erdos851.mem_sievePrimes.mp hp).2.2
  have hp2 : ∀ p ∈ P, 2 < p := by
    intro p hp
    exact (Erdos851.mem_sievePrimes.mp hp).1
  rw [sum_evenShifts_eq_range]
  calc
    (∑ j ∈ Finset.range H, ∑ t ∈ evenShifts H,
        if 2 * j = t then 0 else
          ∏ p ∈ P,
            Erdos851.pairDirectCorrection (Nat.dist (2 * j) t) p) =
        ∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H,
          if 2 * j = 2 * k then 0 else
            ∏ p ∈ P,
              Erdos851.pairDirectCorrection
                (Nat.dist (2 * j) (2 * k)) p := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [sum_evenShifts_eq_range]
    _ = ∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H,
          if j = k then 0 else
            ∏ p ∈ P,
              Erdos851.pairDirectCorrection (Nat.dist j k) p := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hjk : j = k
      · subst k
        simp
      · rw [if_neg (by omega), if_neg hjk, Nat.dist_mul_left]
        apply Finset.prod_congr rfl
        intro p hp
        exact pairDirectCorrection_two_mul (hprime p hp) (hp2 p hp)
    _ = 2 * ∑ d ∈ Finset.Ico 1 H, ((H - d : ℕ) : ℝ) *
          ∏ p ∈ P, Erdos851.pairDirectCorrection d p := by
      exact ordered_dist_sum_eq_triangular
        (fun d ↦ ∏ p ∈ P, Erdos851.pairDirectCorrection d p) H
    _ = 2 * ∑ d ∈ Finset.Ico 1 H, (H - d : ℝ) *
          ∏ p ∈ P, Erdos851.pairDirectCorrection d p := by
      apply congrArg (fun x : ℝ ↦ 2 * x)
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.cast_sub (Finset.mem_Ico.mp hd).2.le]
    _ ≤ (H : ℝ) ^ 2 := pairCorrection_triangular_sum_le P hprime hp2 H

/-- Number of even shifts `0,2,...,2(H-1)` whose residual is `z`-rough.
The parity restriction incorporates the prime `2` without losing any rough
integers once `z>2`. -/
noncomputable def roughMultiplicity (z H a : ℕ) : ℕ := by
  classical
  exact ((evenShifts H).filter fun s ↦ IsRough z (a - s)).card

/-- First-moment expansion into singleton full-sieve counts. -/
theorem sum_roughMultiplicity_eq_singletonCounts (z H X : ℕ) :
    ∑ a ∈ Finset.Ioc X (2 * X), roughMultiplicity z H a =
      ∑ s ∈ evenShifts H, (FullShiftSieve.candidates {s} X z).card := by
  classical
  calc
    ∑ a ∈ Finset.Ioc X (2 * X), roughMultiplicity z H a =
        ∑ a ∈ Finset.Ioc X (2 * X),
          ∑ s ∈ evenShifts H, if IsRough z (a - s) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [roughMultiplicity, Finset.card_eq_sum_ones,
        Finset.sum_filter]
    _ = ∑ s ∈ evenShifts H,
          ∑ a ∈ Finset.Ioc X (2 * X),
            if IsRough z (a - s) then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ s ∈ evenShifts H,
          (FullShiftSieve.candidates {s} X z).card := by
      apply Finset.sum_congr rfl
      intro s hs
      have hcandidates : FullShiftSieve.candidates {s} X z =
          (Finset.Ioc X (2 * X)).filter fun a ↦ IsRough z (a - s) := by
        ext a
        rw [FullShiftSieve.mem_candidates_iff]
        simp
      rw [hcandidates, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Pointwise square expansion of the rough multiplicity. -/
theorem roughMultiplicity_sq_eq_pairSum (z H a : ℕ) :
    roughMultiplicity z H a ^ 2 =
      ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
        if IsRough z (a - s) ∧ IsRough z (a - t) then 1 else 0 := by
  classical
  let F := (evenShifts H).filter fun s ↦ IsRough z (a - s)
  have hproduct : F ×ˢ F =
      ((evenShifts H) ×ˢ (evenShifts H)).filter fun st ↦
        IsRough z (a - st.1) ∧ IsRough z (a - st.2) := by
    ext st
    simp [F]
    tauto
  calc
    roughMultiplicity z H a ^ 2 = F.card ^ 2 := by
      simp only [roughMultiplicity, F]
    _ = (F ×ˢ F).card := by simp [pow_two]
    _ = (((evenShifts H) ×ˢ (evenShifts H)).filter fun st ↦
        IsRough z (a - st.1) ∧ IsRough z (a - st.2)).card := by
      rw [hproduct]
    _ = ∑ st ∈ (evenShifts H) ×ˢ (evenShifts H),
        if IsRough z (a - st.1) ∧ IsRough z (a - st.2)
          then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
        if IsRough z (a - s) ∧ IsRough z (a - t) then 1 else 0 := by
      simp only [Finset.sum_product]

/-- Second-moment expansion into pair full-sieve counts. -/
theorem sum_roughMultiplicity_sq_eq_pairCounts (z H X : ℕ) :
    ∑ a ∈ Finset.Ioc X (2 * X), roughMultiplicity z H a ^ 2 =
      ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
        (FullShiftSieve.candidates {s, t} X z).card := by
  classical
  calc
    ∑ a ∈ Finset.Ioc X (2 * X), roughMultiplicity z H a ^ 2 =
        ∑ a ∈ Finset.Ioc X (2 * X),
          ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
            if IsRough z (a - s) ∧ IsRough z (a - t) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      exact roughMultiplicity_sq_eq_pairSum z H a
    _ = ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
          ∑ a ∈ Finset.Ioc X (2 * X),
            if IsRough z (a - s) ∧ IsRough z (a - t) then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_comm]
    _ = ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
          (FullShiftSieve.candidates {s, t} X z).card := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      have hcandidates : FullShiftSieve.candidates {s, t} X z =
          (Finset.Ioc X (2 * X)).filter fun a ↦
            IsRough z (a - s) ∧ IsRough z (a - t) := by
        ext a
        rw [FullShiftSieve.mem_candidates_iff]
        simp [and_comm, and_assoc]
      rw [hcandidates, Finset.card_eq_sum_ones, Finset.sum_filter]

/-! ### Truncated-Brun versions of the rough-number moments -/

theorem roughMultiplicity_firstMoment_lower_brun
    {X H z L : ℕ} {eta : ℝ}
    (heta : 0 ≤ eta) (hL : Odd L) (hz : 1 ≤ z)
    (_hH : 0 < H) (hHX : 2 * H ≤ X)
    (hpow : (((z + 1 : ℕ) : ℝ) ^ 18) ≤
      eta * (2 : ℝ) ^ (L + 1)) :
    (H : ℝ) * ((X : ℝ) *
          ((1 - eta) * FullShiftSieve.roughEulerMass z) -
        FullShiftSieve.brunEndpointError z L) ≤
      ∑ a ∈ Finset.Ioc X (2 * X), (roughMultiplicity z H a : ℝ) := by
  have hsbound (s : ℕ) (hs : s ∈ evenShifts H) :
      (X : ℝ) * ((1 - eta) * FullShiftSieve.roughEulerMass z) -
          FullShiftSieve.brunEndpointError z L ≤
        ((FullShiftSieve.candidates {s} X z).card : ℝ) := by
    let T := Erdos387.brunSubsetTail
      (Erdos387.sievePrimeProduct 1 z).primeFactors
      (fun p ↦ Erdos851.ShiftSieve.shiftNu ({s} : Finset ℕ) p) L
    have htail : T ≤ eta * FullShiftSieve.roughEulerMass z := by
      have h := FullShiftSieve.brunSubsetTail_le_eta_mul_euler
        (shifts := ({s} : Finset ℕ)) heta
        (FullShiftSieve.singleton_admissible s z)
        (fun p ↦ by rw [Erdos851.ShiftSieve.localNu_singleton]; omega)
        hpow
      rw [FullShiftSieve.singletonEulerMass] at h
      exact h
    have hcard := FullShiftSieve.lower_cardinality_bound_brun
      (shifts := ({s} : Finset ℕ)) (hshifts := by simp)
      (X := X) (z := z) (L := L)
      (hadmissible := FullShiftSieve.singleton_admissible s z)
      hz hL (fun q hq ↦ by
        simp only [Finset.mem_singleton] at hq
        subst q
        exact evenShifts_le hHX hs)
      (fun p ↦ by rw [Erdos851.ShiftSieve.localNu_singleton]; omega)
    rw [FullShiftSieve.singletonEulerMass] at hcard
    dsimp only [T] at htail
    have hXnonneg : (0 : ℝ) ≤ X := by positivity
    calc
      (X : ℝ) * ((1 - eta) * FullShiftSieve.roughEulerMass z) -
            FullShiftSieve.brunEndpointError z L =
          (X : ℝ) * (FullShiftSieve.roughEulerMass z -
            eta * FullShiftSieve.roughEulerMass z) -
              FullShiftSieve.brunEndpointError z L := by ring
      _ ≤ (X : ℝ) * (FullShiftSieve.roughEulerMass z - T) -
            FullShiftSieve.brunEndpointError z L := by
        gcongr
      _ ≤ ((FullShiftSieve.candidates {s} X z).card : ℝ) := hcard
  calc
    (H : ℝ) * ((X : ℝ) *
          ((1 - eta) * FullShiftSieve.roughEulerMass z) -
        FullShiftSieve.brunEndpointError z L) =
        ∑ _s ∈ evenShifts H,
          ((X : ℝ) * ((1 - eta) * FullShiftSieve.roughEulerMass z) -
            FullShiftSieve.brunEndpointError z L) := by
      rw [Finset.sum_const, evenShifts_card]
      simp only [nsmul_eq_mul]
    _ ≤ ∑ s ∈ evenShifts H,
        ((FullShiftSieve.candidates {s} X z).card : ℝ) :=
      Finset.sum_le_sum fun s hs ↦ hsbound s hs
    _ = ∑ a ∈ Finset.Ioc X (2 * X),
        (roughMultiplicity z H a : ℝ) := by
      exact_mod_cast (sum_roughMultiplicity_eq_singletonCounts z H X).symm

lemma pairCandidates_upper_brun
    {X H z L s t : ℕ} {eta : ℝ}
    (heta : 0 ≤ eta) (hL : Even L) (hz : 3 ≤ z)
    (hHX : 2 * H ≤ X) (hs : s ∈ evenShifts H)
    (ht : t ∈ evenShifts H)
    (hpow : (((z + 1 : ℕ) : ℝ) ^ 18) ≤
      eta * (2 : ℝ) ^ (L + 1)) :
    ((FullShiftSieve.candidates {s, t} X z).card : ℝ) ≤
      (X : ℝ) * (1 + eta) *
        (if s = t then FullShiftSieve.roughEulerMass z else
          2 * FullShiftSieve.roughEulerMass z ^ 2 *
            ∏ p ∈ Erdos851.sievePrimes 2 (z - 1),
              Erdos851.pairDirectCorrection (Nat.dist s t) p) +
        FullShiftSieve.brunEndpointError z L := by
  by_cases hst : s = t
  · subst t
    have hshiftX : ∀ q ∈ ({s} : Finset ℕ), q ≤ X := by
      intro q hq
      simp only [Finset.mem_singleton] at hq
      subst q
      exact evenShifts_le hHX hs
    let T := Erdos387.brunSubsetTail
      (Erdos387.sievePrimeProduct 1 z).primeFactors
      (fun p ↦ Erdos851.ShiftSieve.shiftNu ({s} : Finset ℕ) p) L
    have htail : T ≤ eta * FullShiftSieve.roughEulerMass z := by
      have h := FullShiftSieve.brunSubsetTail_le_eta_mul_euler
        (shifts := ({s} : Finset ℕ)) heta
        (FullShiftSieve.singleton_admissible s z)
        (fun p ↦ by rw [Erdos851.ShiftSieve.localNu_singleton]; omega)
        hpow
      rw [FullShiftSieve.singletonEulerMass] at h
      exact h
    have hcard := FullShiftSieve.upper_cardinality_bound_brun
      (shifts := ({s} : Finset ℕ)) (hshifts := by simp)
      (X := X) (z := z) (L := L)
      (hadmissible := FullShiftSieve.singleton_admissible s z)
      (by omega) hL hshiftX
      (fun p ↦ by rw [Erdos851.ShiftSieve.localNu_singleton]; omega)
    rw [FullShiftSieve.singletonEulerMass] at hcard
    dsimp only [T] at htail
    have hXnonneg : (0 : ℝ) ≤ X := by positivity
    have hresult :
        ((FullShiftSieve.candidates {s} X z).card : ℝ) ≤
          (X : ℝ) * (1 + eta) * FullShiftSieve.roughEulerMass z +
            FullShiftSieve.brunEndpointError z L := by
      calc
      ((FullShiftSieve.candidates {s} X z).card : ℝ) ≤
          (X : ℝ) * (FullShiftSieve.roughEulerMass z + T) +
            FullShiftSieve.brunEndpointError z L := hcard
      _ ≤ (X : ℝ) * (1 + eta) * FullShiftSieve.roughEulerMass z +
            FullShiftSieve.brunEndpointError z L := by
        have := mul_le_mul_of_nonneg_left htail hXnonneg
        nlinarith
    simpa using hresult
  · have hshiftX : ∀ q ∈ ({s, t} : Finset ℕ), q ≤ X := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact evenShifts_le hHX hs
      · exact evenShifts_le hHX ht
    have hparity := evenShifts_sameParity hs ht
    let V := FullShiftSieve.pairEulerMass s t z
    let T := Erdos387.brunSubsetTail
      (Erdos387.sievePrimeProduct 1 z).primeFactors
      (fun p ↦ Erdos851.ShiftSieve.shiftNu ({s, t} : Finset ℕ) p) L
    have htail : T ≤ eta * V := by
      exact FullShiftSieve.brunSubsetTail_le_eta_mul_euler heta
        (FullShiftSieve.pair_admissible_of_sameParity hparity)
        (fun p ↦ Erdos851.ShiftSieve.localNu_pair_le_two s t p) hpow
    have hcard := FullShiftSieve.upper_cardinality_bound_brun
      (shifts := ({s, t} : Finset ℕ)) (hshifts := by simp)
      (X := X) (z := z) (L := L)
      (hadmissible := FullShiftSieve.pair_admissible_of_sameParity hparity)
      (by omega) hL hshiftX
      (fun p ↦ Erdos851.ShiftSieve.localNu_pair_le_two s t p)
    change ((FullShiftSieve.candidates {s, t} X z).card : ℝ) ≤
      (X : ℝ) * (V + T) + FullShiftSieve.brunEndpointError z L at hcard
    have hXnonneg : (0 : ℝ) ≤ X := by positivity
    dsimp only [V] at hcard htail
    rw [FullShiftSieve.pairEulerMass_eq_two_mul_sq_mul_correction
      hz hparity] at hcard htail
    simp only [if_neg hst]
    have := mul_le_mul_of_nonneg_left htail hXnonneg
    nlinarith

theorem roughMultiplicity_secondMoment_upper_brun
    {X H z L : ℕ} {eta : ℝ}
    (heta : 0 ≤ eta) (hL : Even L) (hz : 3 ≤ z)
    (hHX : 2 * H ≤ X)
    (hpow : (((z + 1 : ℕ) : ℝ) ^ 18) ≤
      eta * (2 : ℝ) ^ (L + 1)) :
    (∑ a ∈ Finset.Ioc X (2 * X),
        ((roughMultiplicity z H a ^ 2 : ℕ) : ℝ)) ≤
      (X : ℝ) * (1 + eta) *
          ((H : ℝ) * FullShiftSieve.roughEulerMass z +
            2 * FullShiftSieve.roughEulerMass z ^ 2 * (H : ℝ) ^ 2) +
        (H : ℝ) ^ 2 * FullShiftSieve.brunEndpointError z L := by
  let C : ℕ → ℕ → ℝ := fun s t ↦
    ∏ p ∈ Erdos851.sievePrimes 2 (z - 1),
      Erdos851.pairDirectCorrection (Nat.dist s t) p
  let O : ℝ := ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
    if s = t then 0 else C s t
  have hO : O ≤ (H : ℝ) ^ 2 := by
    dsimp only [O, C]
    exact evenShifts_pairCorrection_offdiag_le H z
  have hmain :
      (∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
          if s = t then FullShiftSieve.roughEulerMass z else
            (2 * FullShiftSieve.roughEulerMass z ^ 2) * C s t) =
        (H : ℝ) * FullShiftSieve.roughEulerMass z +
          2 * FullShiftSieve.roughEulerMass z ^ 2 * O := by
    rw [sum_pair_if_diag, evenShifts_card]
  calc
    (∑ a ∈ Finset.Ioc X (2 * X),
        ((roughMultiplicity z H a ^ 2 : ℕ) : ℝ)) =
        ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
          ((FullShiftSieve.candidates {s, t} X z).card : ℝ) := by
      exact_mod_cast sum_roughMultiplicity_sq_eq_pairCounts z H X
    _ ≤ ∑ s ∈ evenShifts H, ∑ t ∈ evenShifts H,
        ((X : ℝ) * (1 + eta) *
          (if s = t then FullShiftSieve.roughEulerMass z else
            (2 * FullShiftSieve.roughEulerMass z ^ 2) * C s t) +
          FullShiftSieve.brunEndpointError z L) := by
      apply Finset.sum_le_sum
      intro s hs
      apply Finset.sum_le_sum
      intro t ht
      simpa only [C, mul_assoc] using
        pairCandidates_upper_brun heta hL hz hHX hs ht hpow
    _ = (X : ℝ) * (1 + eta) *
          ((H : ℝ) * FullShiftSieve.roughEulerMass z +
            2 * FullShiftSieve.roughEulerMass z ^ 2 * O) +
        (H : ℝ) ^ 2 * FullShiftSieve.brunEndpointError z L := by
      rw [sum_pair_affine, hmain, evenShifts_card]
    _ ≤ (X : ℝ) * (1 + eta) *
          ((H : ℝ) * FullShiftSieve.roughEulerMass z +
            2 * FullShiftSieve.roughEulerMass z ^ 2 * (H : ℝ) ^ 2) +
        (H : ℝ) ^ 2 * FullShiftSieve.brunEndpointError z L := by
      have hX : (0 : ℝ) ≤ X := by positivity
      have hetaOne : 0 ≤ 1 + eta := by linarith
      have hV : 0 ≤ 2 * FullShiftSieve.roughEulerMass z ^ 2 := by positivity
      gcongr

lemma lower_sq_le_card_pos_mul_upper
    {ι : Type*} (S : Finset ι) (R : ι → ℕ) {L U : ℝ}
    (hL : 0 ≤ L)
    (hfirst : L ≤ ∑ i ∈ S, (R i : ℝ))
    (hsecond : (∑ i ∈ S, (R i : ℝ) ^ 2) ≤ U) :
    L ^ 2 ≤ ((S.filter fun i ↦ 0 < R i).card : ℝ) * U := by
  classical
  have hfilter :
      S.filter (fun i ↦ (R i : ℝ) ≠ 0) =
        S.filter fun i ↦ 0 < R i := by
    ext i
    simp [Nat.pos_iff_ne_zero]
  let T := S.filter fun i ↦ (R i : ℝ) ≠ 0
  have hsum : (∑ i ∈ T, (R i : ℝ)) = ∑ i ∈ S, (R i : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hiS hiT
    simp only [Finset.mem_filter, hiS, true_and, not_not] at hiT
    exact_mod_cast hiT
  have hsumSq : (∑ i ∈ T, (R i : ℝ) ^ 2) =
      ∑ i ∈ S, (R i : ℝ) ^ 2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hiS hiT
    simp only [Finset.mem_filter, hiS, true_and, not_not] at hiT
    simp [hiT]
  have hcs : (∑ i ∈ S, (R i : ℝ)) ^ 2 ≤
      ((S.filter fun i ↦ (R i : ℝ) ≠ 0).card : ℝ) *
        ∑ i ∈ S, (R i : ℝ) ^ 2 := by
    calc
      (∑ i ∈ S, (R i : ℝ)) ^ 2 =
          (∑ i ∈ T, (R i : ℝ)) ^ 2 := by rw [hsum]
      _ ≤ (T.card : ℝ) * ∑ i ∈ T, (R i : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ = ((S.filter fun i ↦ (R i : ℝ) ≠ 0).card : ℝ) *
          ∑ i ∈ S, (R i : ℝ) ^ 2 := by rw [hsumSq]
  rw [hfilter] at hcs
  calc
    L ^ 2 ≤ (∑ i ∈ S, (R i : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hL hfirst 2
    _ ≤ ((S.filter fun i ↦ 0 < R i).card : ℝ) *
          ∑ i ∈ S, (R i : ℝ) ^ 2 := hcs
    _ ≤ ((S.filter fun i ↦ 0 < R i).card : ℝ) * U :=
      mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)

lemma one_sub_six_mul_le_positiveSupport
    {ι : Type*} (S : Finset ι) (R : ι → ℕ)
    {η avg X : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 6)
    (havg : 0 < avg) (hlarge : 1 ≤ η * avg)
    (hX : 0 < X)
    (hfirst : (1 - η) * avg * X ≤ ∑ i ∈ S, (R i : ℝ))
    (hsecond : (∑ i ∈ S, (R i : ℝ) ^ 2) ≤
      (1 + 2 * η) * avg ^ 2 * X + avg * X) :
    (1 - 6 * η) * X ≤ ((S.filter fun i ↦ 0 < R i).card : ℝ) := by
  classical
  let L : ℝ := (1 - η) * avg * X
  let U : ℝ := (1 + 2 * η) * avg ^ 2 * X + avg * X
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
  have havgAbsorb : avg ≤ η * avg ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hlarge havg.le]
  have hUbound : U ≤ (1 + 3 * η) * avg ^ 2 * X := by
    dsimp [U]
    nlinarith [mul_le_mul_of_nonneg_right havgAbsorb hX.le]
  have hcoef : (1 - 6 * η) * (1 + 3 * η) ≤ (1 - η) ^ 2 := by
    nlinarith [sq_nonneg η]
  have hnumeric : (1 - 6 * η) * X * U ≤ L ^ 2 := by
    have htarget : 0 ≤ 1 - 6 * η := by linarith
    calc
      (1 - 6 * η) * X * U ≤
          (1 - 6 * η) * X * ((1 + 3 * η) * avg ^ 2 * X) :=
        mul_le_mul_of_nonneg_left hUbound (mul_nonneg htarget hX.le)
      _ = ((1 - 6 * η) * (1 + 3 * η)) * avg ^ 2 * X ^ 2 := by ring
      _ ≤ (1 - η) ^ 2 * avg ^ 2 * X ^ 2 := by
        have havgSq :
            ((1 - 6 * η) * (1 + 3 * η)) * avg ^ 2 ≤
              (1 - η) ^ 2 * avg ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg avg)
        exact mul_le_mul_of_nonneg_right havgSq (sq_nonneg X)
      _ = L ^ 2 := by dsimp [L]; ring
  have hmul : (1 - 6 * η) * X * U ≤
      ((S.filter fun i ↦ 0 < R i).card : ℝ) * U :=
    hnumeric.trans hpaley
  exact (mul_le_mul_iff_of_pos_right hU).mp hmul

/-- Dyadic points hit by at least one rough residual from the even shift
block. -/
noncomputable def roughPositivePoints (X H z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X)).filter fun a ↦
    0 < roughMultiplicity z H a

/-- The same Paley--Zygmund conclusion using logarithmically truncated Brun
weights.  The tail parameter is `η/4`; the two explicit endpoint losses are
kept separate because the lower and upper truncation levels have opposite
parity. -/
theorem roughPositivePoints_lower_brun
    {X H z Lminus Lplus : ℕ} {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 6)
    (hX : 0 < X) (hH : 0 < H) (hz : 3 ≤ z) (hHX : 2 * H ≤ X)
    (hLminus : Odd Lminus) (hLplus : Even Lplus)
    (hpowMinus : (((z + 1 : ℕ) : ℝ) ^ 18) ≤
      (η / 4) * (2 : ℝ) ^ (Lminus + 1))
    (hpowPlus : (((z + 1 : ℕ) : ℝ) ^ 18) ≤
      (η / 4) * (2 : ℝ) ^ (Lplus + 1))
    (hlarge : 1 ≤ η *
      (2 * (H : ℝ) * FullShiftSieve.roughEulerMass z))
    (herrFirst : FullShiftSieve.brunEndpointError z Lminus ≤
      (η / 2) * (X : ℝ) * FullShiftSieve.roughEulerMass z)
    (herrSecond : FullShiftSieve.brunEndpointError z Lplus ≤
      η * (X : ℝ) * FullShiftSieve.roughEulerMass z ^ 2) :
    (1 - 6 * η) * ((X : ℝ) / 2) ≤
      ((roughPositivePoints X H z).card : ℝ) := by
  let V := FullShiftSieve.roughEulerMass z
  let avg : ℝ := 2 * (H : ℝ) * V
  let halfX : ℝ := (X : ℝ) / 2
  have hlog : 0 < Real.log (z - 1 : ℕ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < z - 1)
  have hV : 0 < V := by
    dsimp [V]
    exact (div_pos Erdos469.naturalLinearMertensLower_pos hlog).trans_le
      (FullShiftSieve.roughEulerMass_bounds hz).1
  have havg : 0 < avg := by dsimp [avg]; positivity
  have hhalfX : 0 < halfX := by dsimp [halfX]; positivity
  have htau : (0 : ℝ) ≤ η / 4 := by positivity
  have hfirstBase := roughMultiplicity_firstMoment_lower_brun
    htau hLminus (by omega : 1 ≤ z) hH hHX hpowMinus
  have hfirst :
      (1 - η) * avg * halfX ≤
        ∑ a ∈ Finset.Ioc X (2 * X), (roughMultiplicity z H a : ℝ) := by
    apply le_trans ?_ hfirstBase
    dsimp [avg, halfX, V] at ⊢ herrFirst
    have hHr : (0 : ℝ) ≤ H := by positivity
    nlinarith
  have hsecondBase := roughMultiplicity_secondMoment_upper_brun
    htau hLplus hz hHX hpowPlus
  have hsecond :
      (∑ a ∈ Finset.Ioc X (2 * X),
          (roughMultiplicity z H a : ℝ) ^ 2) ≤
        (1 + 2 * η) * avg ^ 2 * halfX + avg * halfX := by
    have hcast :
        (∑ a ∈ Finset.Ioc X (2 * X),
          (roughMultiplicity z H a : ℝ) ^ 2) =
        ∑ a ∈ Finset.Ioc X (2 * X),
          ((roughMultiplicity z H a ^ 2 : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      norm_num [Nat.cast_pow]
    rw [hcast]
    let mu : ℝ := (H : ℝ) * FullShiftSieve.roughEulerMass z
    have hXr : (0 : ℝ) ≤ X := by positivity
    have hHr : (0 : ℝ) ≤ H := by positivity
    have hηle : (0 : ℝ) ≤ η := hη.le
    have hV0 : (0 : ℝ) ≤ FullShiftSieve.roughEulerMass z := hV.le
    have hmu0 : 0 ≤ mu := by dsimp [mu]; positivity
    have hlargeMu : 1 ≤ (2 * η) * mu := by
      dsimp [mu]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hlarge
    have htwoη : 2 * η ≤ 1 := by linarith
    have hmuOne : 1 ≤ mu := by
      have hmul : (2 * η) * mu ≤ 1 * mu :=
        mul_le_mul_of_nonneg_right htwoη hmu0
      nlinarith [hlargeMu]
    have hmule : mu ≤ mu ^ 2 := by nlinarith [sq_nonneg (mu - 1)]
    have hηmule : η * mu ≤ η * mu ^ 2 :=
      mul_le_mul_of_nonneg_left hmule hηle
    have herrMul : (H : ℝ) ^ 2 *
        FullShiftSieve.brunEndpointError z Lplus ≤
      η * (X : ℝ) * mu ^ 2 := by
      have := mul_le_mul_of_nonneg_left herrSecond (sq_nonneg (H : ℝ))
      dsimp [mu]
      nlinarith [sq_nonneg (FullShiftSieve.roughEulerMass z)]
    calc
      (∑ a ∈ Finset.Ioc X (2 * X),
          ((roughMultiplicity z H a ^ 2 : ℕ) : ℝ)) ≤
          (X : ℝ) * (1 + η / 4) *
            ((H : ℝ) * FullShiftSieve.roughEulerMass z +
              2 * FullShiftSieve.roughEulerMass z ^ 2 * (H : ℝ) ^ 2) +
            (H : ℝ) ^ 2 *
              FullShiftSieve.brunEndpointError z Lplus := hsecondBase
      _ ≤ (X : ℝ) * (1 + η / 4) * (mu + 2 * mu ^ 2) +
            η * (X : ℝ) * mu ^ 2 := by
        have hid :
            (H : ℝ) * FullShiftSieve.roughEulerMass z +
                2 * FullShiftSieve.roughEulerMass z ^ 2 * (H : ℝ) ^ 2 =
              mu + 2 * mu ^ 2 := by dsimp [mu]; ring
        rw [hid]
        exact add_le_add_right herrMul _
      _ ≤ (1 + 2 * η) * avg ^ 2 * halfX + avg * halfX := by
        dsimp [avg, halfX, V, mu] at ⊢ hηmule
        nlinarith
  have hsupport := one_sub_six_mul_le_positiveSupport
    (Finset.Ioc X (2 * X)) (fun a ↦ roughMultiplicity z H a)
    hη hηsmall havg (by simpa [avg, V] using hlarge) hhalfX hfirst hsecond
  simpa only [roughPositivePoints] using hsupport

/-- Odd points in the ambient dyadic interval. -/
noncomputable def oddDyadicPoints (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X)).filter Odd

/-- Odd dyadic points missed by every rough residual in the even shift
block. -/
noncomputable def roughOddZeroPoints (X H z : ℕ) : Finset ℕ := by
  classical
  exact (oddDyadicPoints X).filter fun a ↦ roughMultiplicity z H a = 0

lemma roughPositivePoints_subset_oddDyadicPoints
    {X H z : ℕ} (hz : 2 < z) (hHX : 2 * H ≤ X) :
    roughPositivePoints X H z ⊆ oddDyadicPoints X := by
  classical
  intro a ha
  rw [roughPositivePoints, Finset.mem_filter] at ha
  rw [oddDyadicPoints, Finset.mem_filter]
  refine ⟨ha.1, Nat.not_even_iff_odd.mp ?_⟩
  have hnonempty :
      ((evenShifts H).filter fun s ↦ IsRough z (a - s)).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [roughMultiplicity] using ha.2
  obtain ⟨s, hs⟩ := hnonempty
  obtain ⟨hsEven, hsRough⟩ := Finset.mem_filter.mp hs
  have haX : X < a := (Finset.mem_Ioc.mp ha.1).1
  have hsa : s ≤ a := (evenShifts_le hHX hsEven).trans haX.le
  intro haEven
  apply hsRough 2 Nat.prime_two hz
  have htwoA : 2 ∣ a := even_iff_two_dvd.mp haEven
  have htwoS : 2 ∣ s := by
    rw [evenShifts, Finset.mem_image] at hsEven
    obtain ⟨j, _hj, rfl⟩ := hsEven
    exact dvd_mul_right 2 j
  exact Nat.dvd_sub htwoA htwoS

/-- There are at most `ceil(X/2)` odd integers in `(X,2X]`. -/
lemma oddDyadicPoints_card_le (X : ℕ) :
    (oddDyadicPoints X).card ≤ X - X / 2 := by
  classical
  let f : ℕ → ℕ := fun a ↦ a / 2
  have hinj : Set.InjOn f (↑(oddDyadicPoints X) : Set ℕ) := by
    intro a ha b hb hab
    have haData := (Finset.mem_filter.mp ha).2
    have hbData := (Finset.mem_filter.mp hb).2
    obtain ⟨u, hu⟩ := haData
    obtain ⟨v, hv⟩ := hbData
    have haDiv := Nat.mod_add_div a 2
    have hbDiv := Nat.mod_add_div b 2
    have haMod := Nat.mod_lt a (by norm_num : 0 < 2)
    have hbMod := Nat.mod_lt b (by norm_num : 0 < 2)
    dsimp [f] at hab
    omega
  have himage : (oddDyadicPoints X).image f ⊆ Finset.Ico (X / 2) X := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    have haData := Finset.mem_filter.mp ha
    have haIoc := Finset.mem_Ioc.mp haData.1
    obtain ⟨u, hu⟩ := haData.2
    rw [Finset.mem_Ico]
    constructor
    · exact Nat.div_le_div_right haIoc.1.le
    · rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      omega
  calc
    (oddDyadicPoints X).card = ((oddDyadicPoints X).image f).card := by
      symm
      exact Finset.card_image_of_injOn hinj
    _ ≤ (Finset.Ico (X / 2) X).card := Finset.card_le_card himage
    _ = X - X / 2 := by simp

lemma roughOddZeroPoints_eq_sdiff (X H z : ℕ) :
    roughOddZeroPoints X H z =
      oddDyadicPoints X \ roughPositivePoints X H z := by
  classical
  ext a
  simp only [roughOddZeroPoints, oddDyadicPoints, roughPositivePoints,
    Finset.mem_filter, Finset.mem_sdiff, Nat.pos_iff_ne_zero]
  tauto

/-- Odd-zero estimate furnished by the truncated-Brun moment theorem. -/
theorem roughOddZeroPoints_upper_brun
    {X H z Lminus Lplus : ℕ} {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 6)
    (hX : 0 < X) (hH : 0 < H) (hz : 3 ≤ z) (hHX : 2 * H ≤ X)
    (hLminus : Odd Lminus) (hLplus : Even Lplus)
    (hpowMinus : (((z + 1 : ℕ) : ℝ) ^ 18) ≤
      (η / 4) * (2 : ℝ) ^ (Lminus + 1))
    (hpowPlus : (((z + 1 : ℕ) : ℝ) ^ 18) ≤
      (η / 4) * (2 : ℝ) ^ (Lplus + 1))
    (hlarge : 1 ≤ η *
      (2 * (H : ℝ) * FullShiftSieve.roughEulerMass z))
    (herrFirst : FullShiftSieve.brunEndpointError z Lminus ≤
      (η / 2) * (X : ℝ) * FullShiftSieve.roughEulerMass z)
    (herrSecond : FullShiftSieve.brunEndpointError z Lplus ≤
      η * (X : ℝ) * FullShiftSieve.roughEulerMass z ^ 2) :
    ((roughOddZeroPoints X H z).card : ℝ) ≤ 3 * η * X + 1 := by
  have hsubset := roughPositivePoints_subset_oddDyadicPoints
    (X := X) (H := H) (z := z) (by omega) hHX
  have hpartition :
      (roughOddZeroPoints X H z).card +
        (roughPositivePoints X H z).card = (oddDyadicPoints X).card := by
    rw [roughOddZeroPoints_eq_sdiff]
    exact Finset.card_sdiff_add_card_eq_card hsubset
  have hoddNat := oddDyadicPoints_card_le X
  have hhalfNat : X - X / 2 ≤ X / 2 + 1 := by
    have hmod := Nat.mod_add_div X 2
    have hmodlt := Nat.mod_lt X (by norm_num : 0 < 2)
    omega
  have hodd : ((oddDyadicPoints X).card : ℝ) ≤ (X : ℝ) / 2 + 1 := by
    have : (oddDyadicPoints X).card ≤ X / 2 + 1 := hoddNat.trans hhalfNat
    have hcast : ((oddDyadicPoints X).card : ℝ) ≤
        ((X / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    have hdiv : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := Nat.cast_div_le
    exact hcast.trans (by nlinarith [hdiv])
  have hpositive := roughPositivePoints_lower_brun hη hηsmall hX hH hz hHX
    hLminus hLplus hpowMinus hpowPlus hlarge herrFirst herrSecond
  have hpartitionR :
      ((roughOddZeroPoints X H z).card : ℝ) +
        (roughPositivePoints X H z).card = (oddDyadicPoints X).card := by
    exact_mod_cast hpartition
  nlinarith

/-- If an exceptional gap is shorter than `z`, it contains no `z`-rough
integer. -/
lemma exceptionalGap_no_rough {n z m : ℕ}
    (hn : ExceptionalGap n) (hgap : gapLength n < z)
    (hmleft : nthPrime n < m) (hmright : m < nthPrime (n + 1)) :
    ¬IsRough z m := by
  intro hm
  apply hn
  rw [goodGap_iff_exists_rough]
  exact ⟨m, hmleft, hmright,
    hm.mono_cutoff hgap.le⟩

/-- The parity-sensitive medium range used by the even-shift second moment.
The factor `4` leaves room for `H` distinct odd sample points and all `H`
even residual shifts inside each gap. -/
noncomputable def parityMediumExceptionalGaps (X H z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * X)).filter fun n ↦
    X ≤ nthPrime n ∧ nthPrime (n + 1) ≤ 2 * X ∧
      4 * H < gapLength n ∧ gapLength n < z ∧ ExceptionalGap n

lemma nthPrime_add_gapLength (n : ℕ) :
    nthPrime n + gapLength n = nthPrime (n + 1) := by
  exact Nat.add_sub_of_le (nthPrime_lt_succ n).le

lemma parityMediumGap_point_injective (X H z : ℕ) :
    Set.InjOn
      (fun nj : ℕ × ℕ ↦ nthPrime nj.1 + 2 * H + 2 * nj.2)
      (↑(parityMediumExceptionalGaps X H z ×ˢ Finset.range H) :
        Set (ℕ × ℕ)) := by
  classical
  intro nj hnj kl hkl heq
  rcases nj with ⟨n, j⟩
  rcases kl with ⟨k, l⟩
  change (n, j) ∈ parityMediumExceptionalGaps X H z ×ˢ
    Finset.range H at hnj
  change (k, l) ∈ parityMediumExceptionalGaps X H z ×ˢ
    Finset.range H at hkl
  change nthPrime n + 2 * H + 2 * j =
    nthPrime k + 2 * H + 2 * l at heq
  have hn : n ∈ parityMediumExceptionalGaps X H z ∧
      j ∈ Finset.range H := by
    simpa only [Finset.mem_product] using hnj
  have hk : k ∈ parityMediumExceptionalGaps X H z ∧
      l ∈ Finset.range H := by
    simpa only [Finset.mem_product] using hkl
  have hj : j < H := Finset.mem_range.mp hn.2
  have hl : l < H := Finset.mem_range.mp hk.2
  have hnData := (Finset.mem_filter.mp hn.1).2
  have hkData := (Finset.mem_filter.mp hk.1).2
  rcases hnData with ⟨_hnX, _hnUpper, hnGap, _hnZ, _hnExceptional⟩
  rcases hkData with ⟨_hkX, _hkUpper, hkGap, _hkZ, _hkExceptional⟩
  have hnInside : nthPrime n + 2 * H + 2 * j < nthPrime (n + 1) := by
    have hoff : 2 * H + 2 * j < gapLength n := by omega
    calc
      nthPrime n + 2 * H + 2 * j =
          nthPrime n + (2 * H + 2 * j) := by omega
      _ < nthPrime n + gapLength n := Nat.add_lt_add_left hoff _
      _ = nthPrime (n + 1) := nthPrime_add_gapLength n
  have hkInside : nthPrime k + 2 * H + 2 * l < nthPrime (k + 1) := by
    have hoff : 2 * H + 2 * l < gapLength k := by omega
    calc
      nthPrime k + 2 * H + 2 * l =
          nthPrime k + (2 * H + 2 * l) := by omega
      _ < nthPrime k + gapLength k := Nat.add_lt_add_left hoff _
      _ = nthPrime (k + 1) := nthPrime_add_gapLength k
  have hnk : n = k := by
    rcases lt_trichotomy n k with hlt | he | hgt
    · have hmono : nthPrime (n + 1) ≤ nthPrime k :=
        nthPrime_strictMono.monotone (Nat.succ_le_iff.mpr hlt)
      have hcontra : nthPrime n + 2 * H + 2 * j <
          nthPrime k + 2 * H + 2 * l :=
        hnInside.trans_le (hmono.trans (by omega))
      exact ((ne_of_lt hcontra) heq).elim
    · exact he
    · have hmono : nthPrime (k + 1) ≤ nthPrime n :=
        nthPrime_strictMono.monotone (Nat.succ_le_iff.mpr hgt)
      have hcontra : nthPrime k + 2 * H + 2 * l <
          nthPrime n + 2 * H + 2 * j :=
        hkInside.trans_le (hmono.trans (by omega))
      exact ((ne_of_gt hcontra) heq).elim
  subst k
  simp only [Prod.mk.injEq, true_and]
  omega

lemma parityMediumGap_point_image_subset_oddZeros
    {X H z : ℕ} (hX3 : 3 ≤ X) :
    (parityMediumExceptionalGaps X H z ×ˢ Finset.range H).image
        (fun nj : ℕ × ℕ ↦ nthPrime nj.1 + 2 * H + 2 * nj.2) ⊆
      roughOddZeroPoints X H z := by
  classical
  intro a ha
  obtain ⟨nj, hnj, rfl⟩ := Finset.mem_image.mp ha
  rcases nj with ⟨n, j⟩
  change (n, j) ∈ parityMediumExceptionalGaps X H z ×ˢ
    Finset.range H at hnj
  change nthPrime n + 2 * H + 2 * j ∈ roughOddZeroPoints X H z
  have hn : n ∈ parityMediumExceptionalGaps X H z ∧
      j ∈ Finset.range H := by
    simpa only [Finset.mem_product] using hnj
  have hj : j < H := Finset.mem_range.mp hn.2
  have hnData := (Finset.mem_filter.mp hn.1).2
  rcases hnData with ⟨hnX, hnUpper, hnGap, hnZ, hnExceptional⟩
  rw [roughOddZeroPoints, Finset.mem_filter]
  constructor
  · rw [oddDyadicPoints, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · constructor
      · omega
      · have hoff : 2 * H + 2 * j < gapLength n := by omega
        exact (calc
          nthPrime n + 2 * H + 2 * j < nthPrime n + gapLength n := by
            omega
          _ = nthPrime (n + 1) := nthPrime_add_gapLength n
          _ ≤ 2 * X := hnUpper).le
    · have hpOdd : Odd (nthPrime n) :=
        (nthPrime_prime n).odd_iff.mpr (hX3.trans hnX)
      have hoffEven : Even (2 * H + 2 * j) := by
        rw [show 2 * H + 2 * j = 2 * (H + j) by omega]
        exact even_two_mul _
      have := hpOdd.add_even hoffEven
      simpa only [Nat.add_assoc] using this
  · rw [roughMultiplicity, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro s hsEven
    rw [evenShifts, Finset.mem_image] at hsEven
    obtain ⟨k, hk, rfl⟩ := hsEven
    have hkH : k < H := Finset.mem_range.mp hk
    apply exceptionalGap_no_rough hnExceptional hnZ
    · omega
    · have hoff : 2 * H + 2 * j < gapLength n := by omega
      have hpoint : nthPrime n + 2 * H + 2 * j < nthPrime (n + 1) := by
        calc
          nthPrime n + 2 * H + 2 * j < nthPrime n + gapLength n := by
            omega
          _ = nthPrime (n + 1) := nthPrime_add_gapLength n
      exact (Nat.sub_le _ _).trans_lt hpoint

/-- Each parity-medium exceptional gap supplies `H` distinct odd zero
points. -/
theorem parityMediumExceptionalGaps_mul_le_roughOddZeroPoints
    {X H z : ℕ} (hX3 : 3 ≤ X) :
    (parityMediumExceptionalGaps X H z).card * H ≤
      (roughOddZeroPoints X H z).card := by
  classical
  calc
    (parityMediumExceptionalGaps X H z).card * H =
        (parityMediumExceptionalGaps X H z ×ˢ Finset.range H).card := by simp
    _ = ((parityMediumExceptionalGaps X H z ×ˢ Finset.range H).image
          (fun nj : ℕ × ℕ ↦ nthPrime nj.1 + 2 * H + 2 * nj.2)).card := by
      symm
      exact Finset.card_image_of_injOn
        (parityMediumGap_point_injective X H z)
    _ ≤ (roughOddZeroPoints X H z).card :=
      Finset.card_le_card
        (parityMediumGap_point_image_subset_oddZeros hX3)

/-- Positive even distances no larger than `4H`. -/
def evenShortDistances (H : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (4 * H)).filter Even

lemma evenShortDistances_card_le (H : ℕ) :
    (evenShortDistances H).card ≤ 4 * H := by
  unfold evenShortDistances
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Short exceptional gaps in the parity-sensitive decomposition. -/
noncomputable def paritySmallExceptionalGaps (X H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * X)).filter fun n ↦
    X ≤ nthPrime n ∧ nthPrime (n + 1) ≤ 2 * X ∧
      gapLength n ≤ 4 * H ∧ ExceptionalGap n

lemma paritySmallGap_upperPrime_injective (X H : ℕ) :
    Set.InjOn (fun n ↦ nthPrime (n + 1))
      (↑(paritySmallExceptionalGaps X H) : Set ℕ) := by
  intro n hn k hk heq
  exact Nat.succ.inj (nthPrime_strictMono.injective heq)

/-- Odd-prime beta-sieve candidates for all relevant short distances.  The
prime `2` need not be sieved here because the points injected from prime
pairs are already odd. -/
noncomputable def betaShortGapCandidateUnion (X H y : ℕ) : Finset ℕ := by
  classical
  exact (evenShortDistances H).biUnion fun d ↦
    Erdos851.ShiftSieve.siftedShiftCandidates {0, d} X 2 (y + 1)

lemma prime_coprime_sieveProduct_two
    {p y : ℕ} (hp : p.Prime) (hyp : y + 1 ≤ p) :
    Nat.Coprime (Erdos387.sievePrimeProduct 2 (y + 1)) p := by
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  intro hpdvd
  have hpMem := Erdos387.mem_sievePrimes.mp
    (Erdos387.prime_mem_sievePrimes_of_dvd_product hp hpdvd)
  omega

lemma paritySmallGap_upperPrime_image_subset_betaCandidates
    {X H y : ℕ} (hX3 : 3 ≤ X) (hyX : y + 1 ≤ X) :
    (paritySmallExceptionalGaps X H).image (fun n ↦ nthPrime (n + 1)) ⊆
      betaShortGapCandidateUnion X H y := by
  classical
  intro q hq
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
  have hnData := (Finset.mem_filter.mp hn).2
  rcases hnData with ⟨hnX, hnUpper, hnGap, _hnExceptional⟩
  have hpOdd : Odd (nthPrime n) :=
    (nthPrime_prime n).odd_iff.mpr (hX3.trans hnX)
  have hqOdd : Odd (nthPrime (n + 1)) :=
    (nthPrime_prime (n + 1)).odd_iff.mpr
      (hX3.trans (hnX.trans (nthPrime_lt_succ n).le))
  have hgapEven : Even (gapLength n) := Nat.Odd.sub_odd hqOdd hpOdd
  rw [betaShortGapCandidateUnion, Finset.mem_biUnion]
  refine ⟨gapLength n, ?_, ?_⟩
  · rw [evenShortDistances, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.sub_pos_of_lt (nthPrime_lt_succ n), hnGap⟩, hgapEven⟩
  · rw [Erdos851.ShiftSieve.siftedShiftCandidates, Finset.mem_filter]
    refine ⟨Finset.mem_Ioc.mpr
      ⟨hnX.trans_lt (nthPrime_lt_succ n), hnUpper⟩, ?_⟩
    have hresidual : nthPrime (n + 1) - gapLength n = nthPrime n := by
      rw [gapLength]
      exact Nat.sub_sub_self (nthPrime_lt_succ n).le
    have hcopNext := prime_coprime_sieveProduct_two
      (nthPrime_prime (n + 1))
      (hyX.trans (hnX.trans (nthPrime_lt_succ n).le))
    have hcopPrev := prime_coprime_sieveProduct_two
      (nthPrime_prime n) (hyX.trans hnX)
    have hgapNe : gapLength n ≠ 0 :=
      (Nat.sub_pos_of_lt (nthPrime_lt_succ n)).ne'
    have hzero : 0 ∉ ({gapLength n} : Finset ℕ) := by
      simpa using hgapNe.symm
    rw [Erdos851.ShiftSieve.shiftedProduct,
      Finset.prod_insert hzero, Finset.prod_singleton, Nat.sub_zero,
      hresidual]
    exact Nat.Coprime.mul_right hcopNext hcopPrev

theorem paritySmallExceptionalGaps_card_le_betaCandidateSum
    {X H y : ℕ} (hX3 : 3 ≤ X) (hyX : y + 1 ≤ X) :
    (paritySmallExceptionalGaps X H).card ≤
      ∑ d ∈ evenShortDistances H,
        (Erdos851.ShiftSieve.siftedShiftCandidates {0, d}
          X 2 (y + 1)).card := by
  calc
    (paritySmallExceptionalGaps X H).card =
        ((paritySmallExceptionalGaps X H).image
          (fun n ↦ nthPrime (n + 1))).card := by
      symm
      exact Finset.card_image_of_injOn
        (paritySmallGap_upperPrime_injective X H)
    _ ≤ (betaShortGapCandidateUnion X H y).card :=
      Finset.card_le_card
        (paritySmallGap_upperPrime_image_subset_betaCandidates hX3 hyX)
    _ ≤ ∑ d ∈ evenShortDistances H,
        (Erdos851.ShiftSieve.siftedShiftCandidates {0, d}
          X 2 (y + 1)).card := Finset.card_biUnion_le

/-- The concrete dimension-two beta sieve, averaged over the possible short
even distances.  The first term is the Selberg/Brun prime-pair main term;
the second is the square-level endpoint loss. -/
theorem exists_paritySmallExceptionalGaps_upper_beta :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ {X H y S : ℕ}, 3 ≤ X → 0 < H → 2 ≤ y →
        y + 1 ≤ X → 4 * H ≤ X → 101 ≤ S →
        Real.log A ≤ 4 * ((S - 100 : ℕ) : ℝ) / 99 →
        (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100) ≤ 1 →
        ((paritySmallExceptionalGaps X H).card : ℝ) ≤
          64 * (X : ℝ) * H * FullShiftSieve.roughEulerMass (y + 1) ^ 2 +
            4 * (H : ℝ) * (((y ^ S : ℕ) : ℝ) ^ 2) := by
  obtain ⟨A, hA, hpair⟩ := Erdos851.exists_pairShift_concrete_cardinality_bounds
  refine ⟨A, hA, ?_⟩
  intro X H y S hX3 hH hy hyX hHX hS hlog heta
  let betaEta : ℝ := (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100)
  let V : ℝ := FullShiftSieve.roughEulerMass (y + 1)
  let E : ℝ := (((y ^ S : ℕ) : ℝ) ^ 2)
  let P := Erdos851.sievePrimes 2 y
  let C : ℕ → ℝ := fun d ↦
    ∏ p ∈ P, Erdos851.pairDirectCorrection d p
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (Erdos851.mem_sievePrimes.mp hp).2.2
  have hp2 : ∀ p ∈ P, 2 < p := by
    intro p hp
    exact (Erdos851.mem_sievePrimes.mp hp).1
  have hCnonneg (d : ℕ) : 0 ≤ C d := by
    dsimp [C]
    exact Finset.prod_nonneg fun p hp ↦
      Erdos851.pairDirectCorrection_nonneg (hp2 p hp)
  have hCsum : (∑ d ∈ evenShortDistances H, C d) ≤ (8 * H : ℕ) := by
    calc
      (∑ d ∈ evenShortDistances H, C d) ≤
          ∑ d ∈ Finset.Icc 1 (4 * H), C d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro d hdBig hdSmall
          exact hCnonneg d
      _ ≤ (8 * H : ℕ) :=
        pairCorrection_Icc_four_mul_le_eight_mul P hprime hp2 hH
  have hcardNat := paritySmallExceptionalGaps_card_le_betaCandidateSum
    (X := X) (H := H) (y := y) hX3 hyX
  have hcard : ((paritySmallExceptionalGaps X H).card : ℝ) ≤
      ∑ d ∈ evenShortDistances H,
        ((Erdos851.ShiftSieve.siftedShiftCandidates {0, d}
          X 2 (y + 1)).card : ℝ) := by
    exact_mod_cast hcardNat
  have hterm (d : ℕ) (hd : d ∈ evenShortDistances H) :
      ((Erdos851.ShiftSieve.siftedShiftCandidates {0, d}
          X 2 (y + 1)).card : ℝ) ≤
        8 * (X : ℝ) * V ^ 2 * C d + E := by
    have hdData := Finset.mem_filter.mp hd
    have hdle : d ≤ X := (Finset.mem_Icc.mp hdData.1).2.trans hHX
    have hb := (hpair 0 d X 2 y S (by omega) hdle (by norm_num) hy
      (by omega) hS hlog).2
    have hone :
        Erdos851.localEulerProduct Erdos851.oneShiftDensity 2 y =
          2 * FullShiftSieve.roughEulerMass (y + 1) := by
      simpa using FullShiftSieve.odd_oneShiftEuler_eq_two_mul_roughEulerMass
        (z := y + 1) (by omega)
    rw [Erdos851.pairShift_localEulerProduct_eq (Nat.dist 0 d)
      (by norm_num : 2 ≤ 2), Nat.dist_zero_left, hone] at hb
    have hbeta0 : 0 ≤ betaEta := by dsimp [betaEta]; positivity
    have hbeta2 : 1 + betaEta ≤ 2 := by
      dsimp [betaEta]
      linarith
    have hmainNonneg : 0 ≤ 4 * V ^ 2 * C d := by
      exact mul_nonneg (by positivity) (hCnonneg d)
    have hcoef : (1 + betaEta) * (4 * V ^ 2 * C d) ≤
        8 * V ^ 2 * C d := by
      calc
        (1 + betaEta) * (4 * V ^ 2 * C d) ≤
            2 * (4 * V ^ 2 * C d) :=
          mul_le_mul_of_nonneg_right hbeta2 hmainNonneg
        _ = 8 * V ^ 2 * C d := by ring
    have hXnonneg : (0 : ℝ) ≤ X := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hcoef hXnonneg
    calc
      ((Erdos851.ShiftSieve.siftedShiftCandidates {0, d}
          X 2 (y + 1)).card : ℝ) ≤
          (X : ℝ) * ((1 + betaEta) * ((2 * V) ^ 2 * C d)) + E := by
        simpa [betaEta, V, E, C, P] using hb
      _ =
          (X : ℝ) * ((1 + betaEta) * (4 * V ^ 2 * C d)) + E := by
        ring
      _ ≤ (X : ℝ) * (8 * V ^ 2 * C d) + E :=
        add_le_add hscaled le_rfl
      _ = 8 * (X : ℝ) * V ^ 2 * C d + E := by ring
  calc
    ((paritySmallExceptionalGaps X H).card : ℝ) ≤
        ∑ d ∈ evenShortDistances H,
          ((Erdos851.ShiftSieve.siftedShiftCandidates {0, d}
            X 2 (y + 1)).card : ℝ) := hcard
    _ ≤ ∑ d ∈ evenShortDistances H,
          (8 * (X : ℝ) * V ^ 2 * C d + E) := by
      exact Finset.sum_le_sum fun d hd ↦ hterm d hd
    _ = 8 * (X : ℝ) * V ^ 2 *
          (∑ d ∈ evenShortDistances H, C d) +
        (evenShortDistances H).card * E := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * (X : ℝ) * V ^ 2 * (8 * H : ℕ) +
          4 * (H : ℝ) * E := by
      have hmain0 : 0 ≤ 8 * (X : ℝ) * V ^ 2 := by positivity
      have hE0 : 0 ≤ E := by dsimp [E]; positivity
      gcongr
      exact_mod_cast evenShortDistances_card_le H
    _ = 64 * (X : ℝ) * H *
          FullShiftSieve.roughEulerMass (y + 1) ^ 2 +
        4 * (H : ℝ) * (((y ^ S : ℕ) : ℝ) ^ 2) := by
      dsimp [V, E]
      push_cast
      ring

/-- Offsets which remain inside distinct consecutive-prime gaps cannot
collide.  This is the finite, index-free form of the telescoping-gap
argument. -/
lemma gapStart_injective (F : Finset ℕ) (H : ℕ)
    (hgap : ∀ n ∈ F, H ≤ gapLength n) :
    Set.InjOn (fun nj : ℕ × ℕ ↦ nthPrime nj.1 + nj.2)
      (↑(F ×ˢ Finset.range H) : Set (ℕ × ℕ)) := by
  classical
  intro nj hnmem kl hkmem heq
  rcases nj with ⟨n, j⟩
  rcases kl with ⟨k, l⟩
  change (n, j) ∈ F ×ˢ Finset.range H at hnmem
  change (k, l) ∈ F ×ˢ Finset.range H at hkmem
  have hn : n ∈ F ∧ j ∈ Finset.range H := by
    exact Finset.mem_product.mp hnmem
  have hk : k ∈ F ∧ l ∈ Finset.range H := by
    exact Finset.mem_product.mp hkmem
  have hnj : j < H := Finset.mem_range.mp hn.2
  have hkl : l < H := Finset.mem_range.mp hk.2
  have hnInside : nthPrime n + j < nthPrime (n + 1) := by
    have hjgap : j < gapLength n := hnj.trans_le (hgap n hn.1)
    calc
      nthPrime n + j < nthPrime n + gapLength n :=
        Nat.add_lt_add_left hjgap _
      _ = nthPrime (n + 1) := nthPrime_add_gapLength n
  have hkInside : nthPrime k + l < nthPrime (k + 1) := by
    have hlgap : l < gapLength k := hkl.trans_le (hgap k hk.1)
    calc
      nthPrime k + l < nthPrime k + gapLength k :=
        Nat.add_lt_add_left hlgap _
      _ = nthPrime (k + 1) := nthPrime_add_gapLength k
  have hnk : n = k := by
    rcases lt_trichotomy n k with hlt | he | hgt
    · have hmono : nthPrime (n + 1) ≤ nthPrime k :=
        nthPrime_strictMono.monotone (Nat.succ_le_iff.mpr hlt)
      have : nthPrime n + j < nthPrime k + l :=
        hnInside.trans_le (hmono.trans (Nat.le_add_right _ _))
      exact ((ne_of_lt this) heq).elim
    · exact he
    · have hmono : nthPrime (k + 1) ≤ nthPrime n :=
        nthPrime_strictMono.monotone (Nat.succ_le_iff.mpr hgt)
      have : nthPrime k + l < nthPrime n + j :=
        hkInside.trans_le (hmono.trans (Nat.le_add_right _ _))
      exact ((ne_of_gt this) heq).elim
  subst k
  simp only [Prod.mk.injEq, true_and]
  exact Nat.add_left_cancel heq

/-- Exceptional gaps on the dyadic prime scale whose length is at least
`z`. -/
noncomputable def largeExceptionalGaps (X z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * X)).filter fun n ↦
    X ≤ nthPrime n ∧ nthPrime (n + 1) ≤ 2 * X ∧
      z ≤ gapLength n ∧ ExceptionalGap n

/-- Every selected offset in a large gap lies in the ambient dyadic
integer interval. -/
lemma largeGap_start_image_subset_Ico (X z : ℕ) :
    (largeExceptionalGaps X z ×ˢ Finset.range z).image
        (fun nj : ℕ × ℕ ↦ nthPrime nj.1 + nj.2) ⊆
      Finset.Ico X (2 * X) := by
  classical
  intro x hx
  obtain ⟨nj, hnj, hxval⟩ := Finset.mem_image.mp hx
  rcases nj with ⟨n, j⟩
  subst x
  have hn := Finset.mem_product.mp hnj
  have hnData := (Finset.mem_filter.mp hn.1).2
  rcases hnData with ⟨hnX, hnUpper, hnGap, _⟩
  rw [Finset.mem_Ico]
  constructor
  · exact hnX.trans (Nat.le_add_right _ _)
  · have hj : j < z := Finset.mem_range.mp hn.2
    have hjgap : j < gapLength n := hj.trans_le hnGap
    calc
      nthPrime n + j < nthPrime n + gapLength n :=
        Nat.add_lt_add_left hjgap _
      _ = nthPrime (n + 1) := nthPrime_add_gapLength n
      _ ≤ 2 * X := hnUpper

/-- Telescoping/disjointness bound for long exceptional gaps. -/
theorem largeExceptionalGaps_mul_le (X z : ℕ) :
    (largeExceptionalGaps X z).card * z ≤ X := by
  classical
  calc
    (largeExceptionalGaps X z).card * z =
        (largeExceptionalGaps X z ×ˢ Finset.range z).card := by simp
    _ = ((largeExceptionalGaps X z ×ˢ Finset.range z).image
          (fun nj : ℕ × ℕ ↦ nthPrime nj.1 + nj.2)).card := by
      symm
      apply Finset.card_image_of_injOn
      apply gapStart_injective
      intro n hn
      exact ((Finset.mem_filter.mp hn).2.2.2.1)
    _ ≤ (Finset.Ico X (2 * X)).card :=
      Finset.card_le_card (largeGap_start_image_subset_Ico X z)
    _ = X := by simp; omega

/-- Exceptional dyadic gaps whose upper prime is still in the same dyadic
interval. -/
noncomputable def interiorExceptionalGaps (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * X)).filter fun n ↦
    X ≤ nthPrime n ∧ nthPrime (n + 1) ≤ 2 * X ∧ ExceptionalGap n

/-- Parity-sensitive short/medium/long decomposition used with the even
rough-number shifts. -/
lemma interiorExceptionalGaps_subset_parity_ranges
    {X H z : ℕ} (_hHz : 4 * H < z) :
    interiorExceptionalGaps X ⊆
      paritySmallExceptionalGaps X H ∪
        (parityMediumExceptionalGaps X H z ∪ largeExceptionalGaps X z) := by
  classical
  intro n hn
  have hnData := (Finset.mem_filter.mp hn).2
  rcases hnData with ⟨hnX, hnUpper, hnExceptional⟩
  by_cases hsmall : gapLength n ≤ 4 * H
  · rw [Finset.mem_union]
    left
    rw [paritySmallExceptionalGaps, Finset.mem_filter]
    exact ⟨(Finset.mem_filter.mp hn).1,
      hnX, hnUpper, hsmall, hnExceptional⟩
  · have hmediumLower : 4 * H < gapLength n := Nat.lt_of_not_ge hsmall
    by_cases hmediumUpper : gapLength n < z
    · rw [Finset.mem_union]
      right
      rw [Finset.mem_union]
      left
      rw [parityMediumExceptionalGaps, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hn).1,
        hnX, hnUpper, hmediumLower, hmediumUpper, hnExceptional⟩
    · rw [Finset.mem_union]
      right
      rw [Finset.mem_union]
      right
      rw [largeExceptionalGaps, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hn).1,
        hnX, hnUpper, Nat.le_of_not_gt hmediumUpper, hnExceptional⟩

theorem interiorExceptionalGaps_card_le_parity
    {X H z : ℕ} (hHz : 4 * H < z) :
    (interiorExceptionalGaps X).card ≤
      (paritySmallExceptionalGaps X H).card +
        (parityMediumExceptionalGaps X H z).card +
          (largeExceptionalGaps X z).card := by
  calc
    (interiorExceptionalGaps X).card ≤
        (paritySmallExceptionalGaps X H ∪
          (parityMediumExceptionalGaps X H z ∪
            largeExceptionalGaps X z)).card :=
      Finset.card_le_card (interiorExceptionalGaps_subset_parity_ranges hHz)
    _ ≤ (paritySmallExceptionalGaps X H).card +
          (parityMediumExceptionalGaps X H z ∪
            largeExceptionalGaps X z).card := Finset.card_union_le _ _
    _ ≤ (paritySmallExceptionalGaps X H).card +
          ((parityMediumExceptionalGaps X H z).card +
            (largeExceptionalGaps X z).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ = _ := by omega

/-- At most one gap with lower prime at most `2X` can cross the upper dyadic
endpoint. -/
noncomputable def crossingExceptionalGaps (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * X)).filter fun n ↦
    X ≤ nthPrime n ∧ nthPrime n ≤ 2 * X ∧
      2 * X < nthPrime (n + 1) ∧ ExceptionalGap n

lemma crossingExceptionalGaps_card_le_one (X : ℕ) :
    (crossingExceptionalGaps X).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro n hn k hk
  have hnData := (Finset.mem_filter.mp hn).2
  have hkData := (Finset.mem_filter.mp hk).2
  rcases hnData with ⟨_, hnUpper, hnNext, _⟩
  rcases hkData with ⟨_, hkUpper, hkNext, _⟩
  rcases lt_trichotomy n k with hnk | hnk | hkn
  · have hmono : nthPrime (n + 1) ≤ nthPrime k :=
      nthPrime_strictMono.monotone (Nat.succ_le_iff.mpr hnk)
    exact (not_lt_of_ge (hmono.trans hkUpper) hnNext).elim
  · exact hnk
  · have hmono : nthPrime (k + 1) ≤ nthPrime n :=
      nthPrime_strictMono.monotone (Nat.succ_le_iff.mpr hkn)
    exact (not_lt_of_ge (hmono.trans hnUpper) hkNext).elim

lemma exceptionalDyadicGaps_eq_interior_union_crossing (X : ℕ) :
    exceptionalDyadicGaps X =
      interiorExceptionalGaps X ∪ crossingExceptionalGaps X := by
  classical
  ext n
  simp only [exceptionalDyadicGaps, interiorExceptionalGaps,
    crossingExceptionalGaps, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hnRange, hnX, hnUpper, hnExceptional⟩
    by_cases hnext : nthPrime (n + 1) ≤ 2 * X
    · exact Or.inl ⟨hnRange, hnX, hnext, hnExceptional⟩
    · exact Or.inr ⟨hnRange, hnX, hnUpper,
        Nat.lt_of_not_ge hnext, hnExceptional⟩
  · rintro (⟨hnRange, hnX, hnNext, hnExceptional⟩ |
      ⟨hnRange, hnX, hnUpper, _hnNext, hnExceptional⟩)
    · exact ⟨hnRange, hnX,
        (nthPrime_lt_succ n).le.trans hnNext, hnExceptional⟩
    · exact ⟨hnRange, hnX, hnUpper, hnExceptional⟩

/-- The boundary gap contributes only the harmless additive constant in the
dyadic classification. -/
theorem exceptionalDyadicCount_le_interior_add_one (X : ℕ) :
    exceptionalDyadicCount X ≤ (interiorExceptionalGaps X).card + 1 := by
  rw [exceptionalDyadicCount,
    exceptionalDyadicGaps_eq_interior_union_crossing]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (crossingExceptionalGaps_card_le_one X) _)

/-- Assembly of the parity-sensitive short/medium/long decomposition from
three real-valued component estimates.  This lemma isolates all divisions by
the positive spacing parameters `H` and `z`. -/
theorem exceptionalDyadicCount_upper_of_component_bounds
    {X H z : ℕ} {Bsmall Bzero : ℝ}
    (hX : 3 ≤ X) (hH : 0 < H) (hz : 0 < z) (hHz : 4 * H < z)
    (hsmall : ((paritySmallExceptionalGaps X H).card : ℝ) ≤ Bsmall)
    (hzero : ((roughOddZeroPoints X H z).card : ℝ) ≤ Bzero) :
    (exceptionalDyadicCount X : ℝ) ≤
      Bsmall + Bzero / H + (X : ℝ) / z + 1 := by
  have hinterNat := exceptionalDyadicCount_le_interior_add_one X
  have hpartsNat := interiorExceptionalGaps_card_le_parity
    (X := X) (H := H) (z := z) hHz
  have htotalNat : exceptionalDyadicCount X ≤
      (paritySmallExceptionalGaps X H).card +
        (parityMediumExceptionalGaps X H z).card +
          (largeExceptionalGaps X z).card + 1 := by
    omega
  have htotal : (exceptionalDyadicCount X : ℝ) ≤
      (paritySmallExceptionalGaps X H).card +
        (parityMediumExceptionalGaps X H z).card +
          (largeExceptionalGaps X z).card + 1 := by
    exact_mod_cast htotalNat
  have hmedMulNat := parityMediumExceptionalGaps_mul_le_roughOddZeroPoints
    (X := X) (H := H) (z := z) hX
  have hmedMul :
      ((parityMediumExceptionalGaps X H z).card : ℝ) * H ≤
        (roughOddZeroPoints X H z).card := by
    exact_mod_cast hmedMulNat
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hmed : ((parityMediumExceptionalGaps X H z).card : ℝ) ≤
      Bzero / H := by
    rw [le_div_iff₀ hHr]
    exact hmedMul.trans hzero
  have hlongMulNat := largeExceptionalGaps_mul_le X z
  have hlongMul : ((largeExceptionalGaps X z).card : ℝ) * z ≤ X := by
    exact_mod_cast hlongMulNat
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have hlong : ((largeExceptionalGaps X z).card : ℝ) ≤ (X : ℝ) / z := by
    rw [le_div_iff₀ hzr]
    exact hlongMul
  linarith

/-- Fully explicit finite Gafni--Tao estimate.  The first two terms are the
beta-sieve short-gap bound; the third is the truncated-Brun odd-zero bound;
the fourth is the telescoping long-gap bound. -/
theorem exists_exceptionalDyadicCount_upper_beta_brun :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ {X H y S z Lminus Lplus : ℕ} {η : ℝ},
        3 ≤ X → 0 < H → 2 ≤ y → y + 1 ≤ X → 4 * H ≤ X →
        101 ≤ S → Real.log A ≤ 4 * ((S - 100 : ℕ) : ℝ) / 99 →
        (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100) ≤ 1 →
        3 ≤ z → 4 * H < z → 0 < η → η ≤ 1 / 6 →
        Odd Lminus → Even Lplus →
        (((z + 1 : ℕ) : ℝ) ^ 18) ≤
          (η / 4) * (2 : ℝ) ^ (Lminus + 1) →
        (((z + 1 : ℕ) : ℝ) ^ 18) ≤
          (η / 4) * (2 : ℝ) ^ (Lplus + 1) →
        1 ≤ η * (2 * (H : ℝ) * FullShiftSieve.roughEulerMass z) →
        FullShiftSieve.brunEndpointError z Lminus ≤
          (η / 2) * (X : ℝ) * FullShiftSieve.roughEulerMass z →
        FullShiftSieve.brunEndpointError z Lplus ≤
          η * (X : ℝ) * FullShiftSieve.roughEulerMass z ^ 2 →
        (exceptionalDyadicCount X : ℝ) ≤
          64 * (X : ℝ) * H * FullShiftSieve.roughEulerMass (y + 1) ^ 2 +
            4 * (H : ℝ) * (((y ^ S : ℕ) : ℝ) ^ 2) +
            (3 * η * X + 1) / H + (X : ℝ) / z + 1 := by
  obtain ⟨A, hA, hsmall⟩ := exists_paritySmallExceptionalGaps_upper_beta
  refine ⟨A, hA, ?_⟩
  intro X H y S z Lminus Lplus η hX hH hy hyX hHX hS hlog hbeta
    hz hHz hη hηsmall hLm hLp hpowm hpowl hlarge herrm herrp
  have hsmall' := hsmall hX hH hy hyX hHX hS hlog hbeta
  have hzero := roughOddZeroPoints_upper_brun hη hηsmall (by omega) hH hz
    (by omega) hLm hLp hpowm hpowl hlarge herrm herrp
  have hassembled := exceptionalDyadicCount_upper_of_component_bounds
    hX hH (by omega : 0 < z) hHz hsmall' hzero
  exact hassembled

/-! ## A cofinal choice of sieve parameters -/

/-- Binary logarithmic scale attached to the lower prime size. -/
def gapLogIndex (X : ℕ) : ℕ := Nat.log 2 X

/-- Square-root and fourth-root scales used for the short interval length. -/
def gapRootIndex (X : ℕ) : ℕ := Nat.sqrt (gapLogIndex X)

def gapFourthIndex (X : ℕ) : ℕ := Nat.sqrt (gapRootIndex X)

/-- Length of the even shift block.  It is of order `(log X)^(3/4)`. -/
def gapIntervalLength (X : ℕ) : ℕ :=
  gapRootIndex X * gapFourthIndex X

/-- The medium/long cutoff, of order `(log X)^2`. -/
def gapRoughCutoff (X : ℕ) : ℕ := gapLogIndex X ^ 2 + 3

/-- The small-gap beta-sieve cutoff. -/
def gapBetaCutoff (S X : ℕ) : ℕ :=
  2 ^ (gapLogIndex X / (16 * S))

/-- Relative moment tolerance. -/
noncomputable def gapSieveTolerance (X : ℕ) : ℝ :=
  1 / gapRootIndex X

/-- Opposite-parity Brun truncation depths. -/
def gapBrunMinus (X : ℕ) : ℕ :=
  100 * (Nat.log 2 (gapLogIndex X) + 1) + 1

def gapBrunPlus (X : ℕ) : ℕ :=
  100 * (Nat.log 2 (gapLogIndex X) + 1) + 2

lemma tendsto_natLog_two_atTop : Tendsto (Nat.log 2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro J
  refine ⟨2 ^ J, ?_⟩
  intro X hX
  exact Nat.le_log_of_pow_le (by norm_num) hX

lemma tendsto_gapLogIndex_atTop : Tendsto gapLogIndex atTop atTop :=
  tendsto_natLog_two_atTop

lemma tendsto_gapLogLogIndex_atTop :
    Tendsto (fun X ↦ Nat.log 2 (gapLogIndex X)) atTop atTop :=
  tendsto_natLog_two_atTop.comp tendsto_gapLogIndex_atTop

lemma tendsto_gapRootIndex_atTop : Tendsto gapRootIndex atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro r
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (tendsto_gapLogIndex_atTop.eventually
      (eventually_ge_atTop (r ^ 2)))
  exact ⟨X₀, fun X hX ↦ Nat.le_sqrt'.2 (hX₀ X hX)⟩

lemma tendsto_gapFourthIndex_atTop : Tendsto gapFourthIndex atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro w
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (tendsto_gapRootIndex_atTop.eventually
      (eventually_ge_atTop (w ^ 2)))
  exact ⟨X₀, fun X hX ↦ Nat.le_sqrt'.2 (hX₀ X hX)⟩

/-- Every fixed polynomial is eventually dominated by the binary
exponential, in a form convenient for exact natural-number inequalities. -/
lemma eventually_nat_mul_pow_le_two_pow (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * n ^ k ≤ 2 ^ n := by
  have hlittle : (fun n : ℕ ↦ (C : ℝ) * (n : ℝ) ^ k) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) :=
    (isLittleO_pow_const_const_pow_of_one_lt
      (R := ℝ) k (by norm_num : (1 : ℝ) < 2)).const_mul_left C
  have hbound := hlittle.bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hbound] with n hn
  have hleft : 0 ≤ (C : ℝ) * (n : ℝ) ^ k := by positivity
  have hright : 0 ≤ (2 : ℝ) ^ n := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hleft,
    abs_of_nonneg hright, one_mul] at hn
  exact_mod_cast hn

lemma eventually_nat_mul_pow_le_two_pow_half (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * n ^ k ≤ 2 ^ (n / 2) := by
  have hbase := eventually_nat_mul_pow_le_two_pow (C * 3 ^ k) k
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨2 * M, fun n hn ↦ by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      omega⟩
  filter_upwards [hhalf.eventually hbase, eventually_ge_atTop 2] with n hn htwo
  let m := n / 2
  have hnm : n ≤ 3 * m := by dsimp [m]; omega
  have hpow : n ^ k ≤ (3 * m) ^ k := Nat.pow_le_pow_left hnm k
  calc
    C * n ^ k ≤ C * (3 * m) ^ k := Nat.mul_le_mul_left C hpow
    _ = (C * 3 ^ k) * m ^ k := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 2 ^ m := hn
    _ = 2 ^ (n / 2) := rfl

lemma gapRoughEulerMass_lower {X : ℕ} (hJ : 2 ≤ gapLogIndex X) :
    Erdos469.naturalLinearMertensLower /
        (3 * (Nat.log 2 (gapLogIndex X) + 1 : ℕ) : ℝ) ≤
      FullShiftSieve.roughEulerMass (gapRoughCutoff X) := by
  let J := gapLogIndex X
  let q := Nat.log 2 J
  have hJ0 : J ≠ 0 := by dsimp [J]; omega
  have hJpow : J < 2 ^ (q + 1) := by
    dsimp [q]
    exact Nat.lt_pow_succ_log_self (by norm_num) J
  have hnat : J ^ 2 + 2 ≤ 2 ^ (2 * (q + 1) + 1) := by
    have hsquare : J ^ 2 < (2 ^ (q + 1)) ^ 2 :=
      Nat.pow_lt_pow_left hJpow (by norm_num)
    have hsquare' : J ^ 2 < 2 ^ (2 * (q + 1)) := by
      simpa only [← Nat.pow_mul, mul_comm] using hsquare
    have hpowtwo : 2 ≤ 2 ^ (2 * (q + 1)) := by
      have : 1 ≤ 2 * (q + 1) := by omega
      simpa using (pow_le_pow_right₀ (a := (2 : ℕ)) (by norm_num) this)
    rw [Nat.pow_add]
    norm_num only [Nat.pow_one, Nat.mul_two]
    omega
  have hlogpos : 0 < Real.log (J ^ 2 + 2 : ℕ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < J ^ 2 + 2)
  have hlogupper : Real.log (J ^ 2 + 2 : ℕ) ≤
      (3 * (q + 1 : ℕ) : ℝ) := by
    have hpowposR : (0 : ℝ) < 2 ^ (2 * (q + 1) + 1) := by positivity
    calc
      Real.log (J ^ 2 + 2 : ℕ) ≤
          Real.log ((2 : ℝ) ^ (2 * (q + 1) + 1)) := by
        apply Real.strictMonoOn_log.monotoneOn
          (by
            change (0 : ℝ) < (J ^ 2 + 2 : ℕ)
            exact_mod_cast (show 0 < J ^ 2 + 2 by omega)) hpowposR
        exact_mod_cast hnat
      _ = ((2 * (q + 1) + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
      _ ≤ (3 * (q + 1 : ℕ) : ℝ) := by
        have hlogtwo : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at this ⊢
          exact this
        have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith
        push_cast
        nlinarith
  have hdenpos : (0 : ℝ) < 3 * (q + 1 : ℕ) := by positivity
  have hdiv : Erdos469.naturalLinearMertensLower /
      (3 * (q + 1 : ℕ) : ℝ) ≤
        Erdos469.naturalLinearMertensLower / Real.log (J ^ 2 + 2 : ℕ) := by
    exact div_le_div_of_nonneg_left Erdos469.naturalLinearMertensLower_pos.le
      hlogpos hlogupper
  exact hdiv.trans (by
    simpa [gapRoughCutoff, J] using
      (FullShiftSieve.roughEulerMass_bounds
        (z := gapRoughCutoff X) (by simp [gapRoughCutoff])).1)

lemma gapBetaEulerMass_upper {S X : ℕ} (hS : 0 < S)
    (hJ : 32 * S ≤ gapLogIndex X) :
    FullShiftSieve.roughEulerMass (gapBetaCutoff S X + 1) ≤
      (32 * (S : ℝ) * Erdos469.naturalLinearMertensUpper) /
        ((gapLogIndex X : ℝ) * Real.log 2) := by
  let J := gapLogIndex X
  let d := 16 * S
  let k := J / d
  let y := 2 ^ k
  have hd : 0 < d := by dsimp [d]; omega
  have hk : 0 < k := by
    dsimp [k]
    exact Nat.div_pos (by dsimp [d]; omega) hd
  have hquot : J < (k + 1) * d := by
    apply (Nat.div_lt_iff_lt_mul hd).mp
    dsimp [k]
    omega
  have hJk : J ≤ 32 * S * k := by
    dsimp [d] at hquot
    nlinarith
  have hy : 2 ≤ y := by
    dsimp [y]
    exact (show 2 ^ 1 ≤ 2 ^ k by
      exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk)
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogy : Real.log (y : ℝ) = (k : ℝ) * Real.log 2 := by
    dsimp [y]
    push_cast
    rw [Real.log_pow]
  have hlogypos : 0 < Real.log (y : ℝ) := by rw [hlogy]; positivity
  have hmertens := (FullShiftSieve.roughEulerMass_bounds
    (z := y + 1) (by omega)).2
  have hbase : FullShiftSieve.roughEulerMass (y + 1) ≤
      Erdos469.naturalLinearMertensUpper /
        ((k : ℝ) * Real.log 2) := by
    simpa [hlogy] using hmertens
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hSnonneg : (0 : ℝ) ≤ S := by positivity
  have hUpos := Erdos469.naturalLinearMertensUpper_pos
  have hJkR : (J : ℝ) ≤ 32 * (S : ℝ) * k := by exact_mod_cast hJk
  have hcompare :
      Erdos469.naturalLinearMertensUpper / ((k : ℝ) * Real.log 2) ≤
        (32 * (S : ℝ) * Erdos469.naturalLinearMertensUpper) /
          ((J : ℝ) * Real.log 2) := by
    rw [div_le_div_iff₀ (mul_pos hkpos hlogtwo) (mul_pos hJpos hlogtwo)]
    calc
      Erdos469.naturalLinearMertensUpper * ((J : ℝ) * Real.log 2) =
          (J : ℝ) *
            (Erdos469.naturalLinearMertensUpper * Real.log 2) := by ring
      _ ≤ (32 * (S : ℝ) * k) *
            (Erdos469.naturalLinearMertensUpper * Real.log 2) :=
        mul_le_mul_of_nonneg_right hJkR (mul_nonneg hUpos.le hlogtwo.le)
      _ = 32 * (S : ℝ) * Erdos469.naturalLinearMertensUpper *
          ((k : ℝ) * Real.log 2) := by ring
  simpa [gapBetaCutoff, J, k, y] using hbase.trans hcompare

lemma gapBrun_power_bounds {X : ℕ} (hJ : 2 ≤ gapLogIndex X) :
    (((gapRoughCutoff X + 1 : ℕ) : ℝ) ^ 18) ≤
        (gapSieveTolerance X / 4) * (2 : ℝ) ^ (gapBrunMinus X + 1) ∧
      (((gapRoughCutoff X + 1 : ℕ) : ℝ) ^ 18) ≤
        (gapSieveTolerance X / 4) * (2 : ℝ) ^ (gapBrunPlus X + 1) := by
  let J := gapLogIndex X
  let r := Nat.sqrt J
  let q := Nat.log 2 J
  let z := J ^ 2 + 3
  let Lm := 100 * (q + 1) + 1
  let Lp := 100 * (q + 1) + 2
  have hJpow : J < 2 ^ (q + 1) := by
    dsimp [q]
    exact Nat.lt_pow_succ_log_self (by norm_num) J
  have hrpos : 0 < r := by dsimp [r]; rw [Nat.sqrt_pos]; omega
  have hrle : r ≤ 2 ^ (q + 1) :=
    (Nat.sqrt_le_self J).trans hJpow.le
  have hzle : z + 1 ≤ 2 ^ (2 * (q + 1) + 1) := by
    dsimp [z]
    have hsquare : J ^ 2 < (2 ^ (q + 1)) ^ 2 :=
      Nat.pow_lt_pow_left hJpow (by norm_num)
    have hsquare' : J ^ 2 < 2 ^ (2 * (q + 1)) := by
      simpa only [← Nat.pow_mul, mul_comm] using hsquare
    have hpowfour : 4 ≤ 2 ^ (2 * (q + 1)) := by
      have hexp : 2 ≤ 2 * (q + 1) := by omega
      simpa using (pow_le_pow_right₀ (a := (2 : ℕ)) (by norm_num) hexp)
    rw [Nat.pow_add]
    norm_num only [Nat.pow_one, Nat.mul_two]
    omega
  have hnatMinus : 4 * r * (z + 1) ^ 18 ≤ 2 ^ (Lm + 1) := by
    calc
      4 * r * (z + 1) ^ 18 ≤
          4 * 2 ^ (q + 1) * (2 ^ (2 * (q + 1) + 1)) ^ 18 := by
        gcongr
      _ = 2 ^ (37 * q + 57) := by
        rw [← Nat.pow_mul]
        calc
          4 * 2 ^ (q + 1) * 2 ^ ((2 * (q + 1) + 1) * 18) =
              2 ^ 2 * 2 ^ (q + 1) *
                2 ^ ((2 * (q + 1) + 1) * 18) := by norm_num
          _ = 2 ^ (2 + (q + 1) + (2 * (q + 1) + 1) * 18) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
          _ = 2 ^ (37 * q + 57) := by congr 1; omega
      _ ≤ 2 ^ (Lm + 1) := by
        apply pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2)
        dsimp [Lm]
        omega
  have hnatPlus : 4 * r * (z + 1) ^ 18 ≤ 2 ^ (Lp + 1) := by
    exact hnatMinus.trans (by
      apply pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2)
      dsimp [Lm, Lp]
      omega)
  have hrposR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hconvert {L : ℕ} (h : 4 * r * (z + 1) ^ 18 ≤ 2 ^ L) :
      (((z + 1 : ℕ) : ℝ) ^ 18) ≤
        ((1 / (r : ℝ)) / 4) * (2 : ℝ) ^ L := by
    have hR : (4 : ℝ) * r * ((z + 1 : ℕ) : ℝ) ^ 18 ≤
        (2 : ℝ) ^ L := by exact_mod_cast h
    calc
      (((z + 1 : ℕ) : ℝ) ^ 18) ≤ (2 : ℝ) ^ L / (4 * r) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * r)]
        calc
          (((z + 1 : ℕ) : ℝ) ^ 18) * (4 * r) =
              4 * r * ((z + 1 : ℕ) : ℝ) ^ 18 := by ring
          _ ≤ (2 : ℝ) ^ L := hR
      _ = ((1 / (r : ℝ)) / 4) * (2 : ℝ) ^ L := by
        field_simp
  constructor
  · simpa [gapRoughCutoff, gapSieveTolerance, gapRootIndex,
      gapBrunMinus, J, r, q, z, Lm] using hconvert hnatMinus
  · simpa [gapRoughCutoff, gapSieveTolerance, gapRootIndex,
      gapBrunPlus, J, r, q, z, Lp] using hconvert hnatPlus

lemma gapBrunEndpointError_le_halfPower {X L : ℕ}
    (_hJ : 2 ≤ gapLogIndex X)
    (hL : L ≤ gapBrunPlus X)
    (hscale : 1002 * (Nat.log 2 (gapLogIndex X) + 1) ^ 2 ≤
      gapLogIndex X) :
    FullShiftSieve.brunEndpointError (gapRoughCutoff X) L ≤
      (2 : ℝ) ^ (gapLogIndex X / 2) := by
  let J := gapLogIndex X
  let q := Nat.log 2 J
  let z := J ^ 2 + 3
  let Lp := 100 * (q + 1) + 2
  have hJpow : J < 2 ^ (q + 1) := by
    dsimp [q]
    exact Nat.lt_pow_succ_log_self (by norm_num) J
  have hzle : z ≤ 2 ^ (2 * q + 3) := by
    dsimp [z]
    have hsquare : J ^ 2 < (2 ^ (q + 1)) ^ 2 :=
      Nat.pow_lt_pow_left hJpow (by norm_num)
    have hsquare' : J ^ 2 < 2 ^ (2 * (q + 1)) := by
      simpa only [← Nat.pow_mul, mul_comm] using hsquare
    have hpowthree : 3 ≤ 2 ^ (2 * (q + 1)) := by
      have hexp : 2 ≤ 2 * (q + 1) := by omega
      have : 4 ≤ 2 ^ (2 * (q + 1)) := by
        simpa using (pow_le_pow_right₀ (a := (2 : ℕ)) (by norm_num) hexp)
      omega
    rw [show 2 * q + 3 = 2 * (q + 1) + 1 by omega, Nat.pow_add]
    norm_num only [Nat.pow_one, Nat.mul_two]
    omega
  have hL' : L ≤ Lp := by simpa [gapBrunPlus, J, q, Lp] using hL
  have hLp : Lp ≤ 102 * (q + 1) := by dsimp [Lp]; omega
  have hpowz : z ^ L ≤ 2 ^ ((2 * q + 3) * L) := by
    calc
      z ^ L ≤ (2 ^ (2 * q + 3)) ^ L := Nat.pow_le_pow_left hzle L
      _ = 2 ^ ((2 * q + 3) * L) := by rw [Nat.pow_mul]
  have hpowzpos : 1 ≤ z ^ L := one_le_pow₀ (by dsimp [z]; omega)
  have hnat : (z ^ L + 1) * 2 ^ L ≤ 2 ^ (J / 2) := by
    calc
      (z ^ L + 1) * 2 ^ L ≤ (2 * z ^ L) * 2 ^ L := by
        apply Nat.mul_le_mul_right
        omega
      _ ≤ (2 * 2 ^ ((2 * q + 3) * L)) * 2 ^ L := by gcongr
      _ = 2 ^ (1 + (2 * q + 3) * L + L) := by
        calc
          (2 * 2 ^ ((2 * q + 3) * L)) * 2 ^ L =
              (2 ^ 1 * 2 ^ ((2 * q + 3) * L)) * 2 ^ L := by norm_num
          _ = 2 ^ (1 + (2 * q + 3) * L + L) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (J / 2) := by
        apply pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2)
        have hqscale : 501 * (q + 1) ^ 2 ≤ J / 2 := by
          apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
          nlinarith
        calc
          1 + (2 * q + 3) * L + L ≤ 501 * (q + 1) ^ 2 := by
            have := hL'.trans hLp
            nlinarith [sq_nonneg (q : ℤ)]
          _ ≤ J / 2 := hqscale
  simpa [FullShiftSieve.brunEndpointError, gapRoughCutoff, J, z] using
    (show (((z ^ L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ L) ≤
      (2 : ℝ) ^ (J / 2) by exact_mod_cast hnat)

lemma eventually_gap_endpoint_scale :
    ∀ᶠ X : ℕ in atTop,
      1002 * (Nat.log 2 (gapLogIndex X) + 1) ^ 2 ≤ gapLogIndex X := by
  have hpoly := eventually_nat_mul_pow_le_two_pow 4008 2
  filter_upwards [tendsto_gapLogLogIndex_atTop.eventually hpoly,
    tendsto_gapLogLogIndex_atTop.eventually (eventually_ge_atTop 1),
    tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop 2)] with X hp hq hJ
  let J := gapLogIndex X
  let q := Nat.log 2 J
  have hpow : 2 ^ q ≤ J := by
    dsimp [q]
    exact Nat.pow_log_le_self 2 (by omega)
  have hquad : 1002 * (q + 1) ^ 2 ≤ 4008 * q ^ 2 := by nlinarith
  exact hquad.trans (hp.trans hpow)

lemma eventually_gap_brun_endpoint_hypotheses :
    ∀ᶠ X : ℕ in atTop,
      FullShiftSieve.brunEndpointError (gapRoughCutoff X) (gapBrunMinus X) ≤
          (gapSieveTolerance X / 2) * (X : ℝ) *
            FullShiftSieve.roughEulerMass (gapRoughCutoff X) ∧
        FullShiftSieve.brunEndpointError (gapRoughCutoff X) (gapBrunPlus X) ≤
          gapSieveTolerance X * (X : ℝ) *
            FullShiftSieve.roughEulerMass (gapRoughCutoff X) ^ 2 := by
  let M := Erdos469.naturalLinearMertensLower
  have hM : 0 < M := Erdos469.naturalLinearMertensLower_pos
  obtain ⟨K : ℕ, hK⟩ := exists_nat_ge (max (6 / M) (9 / M ^ 2))
  have hpoly := eventually_nat_mul_pow_le_two_pow_half K 3
  filter_upwards [tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop 2),
    eventually_gap_endpoint_scale,
    tendsto_gapLogIndex_atTop.eventually hpoly] with X hJ hscale hpolyX
  let J := gapLogIndex X
  let r := Nat.sqrt J
  let q := Nat.log 2 J
  let P : ℝ := (2 : ℝ) ^ (J / 2)
  let V := FullShiftSieve.roughEulerMass (gapRoughCutoff X)
  have hX0 : X ≠ 0 := by
    intro h
    subst X
    simp [gapLogIndex] at hJ
  have hpowXNat : 2 ^ J ≤ X := by
    dsimp [J]
    exact Nat.pow_log_le_self 2 hX0
  have hpowX : (2 : ℝ) ^ J ≤ X := by exact_mod_cast hpowXNat
  have hrpos : 0 < r := by dsimp [r]; rw [Nat.sqrt_pos]; omega
  have hrle : r ≤ J := Nat.sqrt_le_self J
  have hqle : q + 1 ≤ J := by
    dsimp [q]
    have := Nat.log_lt_self 2 (by omega : J ≠ 0)
    omega
  have hV := gapRoughEulerMass_lower (X := X) hJ
  change M / (3 * (q + 1 : ℕ) : ℝ) ≤ V at hV
  have hPm := gapBrunEndpointError_le_halfPower (X := X)
    (L := gapBrunMinus X) hJ (by simp [gapBrunMinus, gapBrunPlus]) hscale
  have hPp := gapBrunEndpointError_le_halfPower (X := X)
    (L := gapBrunPlus X) hJ le_rfl hscale
  have hPnonneg : 0 ≤ P := by positivity
  have hPsq : P ^ 2 ≤ (2 : ℝ) ^ J := by
    dsimp [P]
    rw [pow_two, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  have hKsix : (6 : ℝ) ≤ M * K := by
    have : 6 / M ≤ (K : ℝ) := (le_max_left _ _).trans hK
    simpa [mul_comm] using (div_le_iff₀ hM).mp this
  have hKnine : (9 : ℝ) ≤ M ^ 2 * K := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have : 9 / M ^ 2 ≤ (K : ℝ) := (le_max_right _ _).trans hK
    simpa [mul_comm] using (div_le_iff₀ hM2).mp this
  have hpolyR : (K : ℝ) * (J : ℝ) ^ 3 ≤ P := by
    simpa only [J, P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (show ((K * gapLogIndex X ^ 3 : ℕ) : ℝ) ≤
        ((2 ^ (gapLogIndex X / 2) : ℕ) : ℝ) by exact_mod_cast hpolyX)
  have hrR : (r : ℝ) ≤ J := by exact_mod_cast hrle
  have hqR : ((q + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hqle
  push_cast at hqR hV
  have hden1 : (6 : ℝ) * r * (q + 1) ≤ M * P := by
    have hmulrq : (r : ℝ) * (q + 1) ≤ (J : ℝ) * J :=
      mul_le_mul hrR hqR (by positivity) (by positivity)
    calc
      (6 : ℝ) * r * (q + 1) ≤ 6 * (J : ℝ) ^ 2 := by
        nlinarith
      _ ≤ (M * K) * (J : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hKsix (sq_nonneg _)
      _ ≤ M * ((K : ℝ) * (J : ℝ) ^ 3) := by
        have hJone : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
        have hsqcube : (J : ℝ) ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg (J : ℝ)]
        calc
          (M * K) * (J : ℝ) ^ 2 = M * (K * (J : ℝ) ^ 2) := by ring
          _ ≤ M * (K * (J : ℝ) ^ 3) := by gcongr
      _ ≤ M * P := mul_le_mul_of_nonneg_left hpolyR hM.le
  have hden2 : (9 : ℝ) * r * (q + 1) ^ 2 ≤ M ^ 2 * P := by
    have hqSq : ((q : ℝ) + 1) ^ 2 ≤ (J : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hqR 2
    have hmulrq : (r : ℝ) * ((q : ℝ) + 1) ^ 2 ≤
        (J : ℝ) * J ^ 2 :=
      mul_le_mul hrR hqSq (by positivity) (by positivity)
    calc
      (9 : ℝ) * r * (q + 1) ^ 2 ≤ 9 * (J : ℝ) ^ 3 := by
        calc
          (9 : ℝ) * r * (q + 1) ^ 2 =
              9 * ((r : ℝ) * (q + 1) ^ 2) := by ring
          _ ≤ 9 * ((J : ℝ) * J ^ 2) :=
            mul_le_mul_of_nonneg_left hmulrq (by norm_num)
          _ = 9 * (J : ℝ) ^ 3 := by ring
      _ ≤ (M ^ 2 * K) * (J : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hKnine (by positivity)
      _ = M ^ 2 * ((K : ℝ) * (J : ℝ) ^ 3) := by ring
      _ ≤ M ^ 2 * P := mul_le_mul_of_nonneg_left hpolyR (sq_nonneg M)
  have hfirstP : P ≤ (1 / (r : ℝ) / 2) * (X : ℝ) * V := by
    have hdenpos : (0 : ℝ) < 6 * r * (q + 1) := by positivity
    have hmul : P * (6 * (r : ℝ) * (q + 1)) ≤ M * X := by
      calc
        P * (6 * (r : ℝ) * (q + 1)) ≤ P * (M * P) :=
          mul_le_mul_of_nonneg_left hden1 hPnonneg
        _ = M * P ^ 2 := by ring
        _ ≤ M * (2 : ℝ) ^ J := mul_le_mul_of_nonneg_left hPsq hM.le
        _ ≤ M * X := mul_le_mul_of_nonneg_left hpowX hM.le
    have hbase : P ≤ M * (X : ℝ) / (6 * r * (q + 1)) :=
      (le_div_iff₀ hdenpos).2 hmul
    calc
      P ≤ M * (X : ℝ) / (6 * r * (q + 1)) := hbase
      _ = (1 / (r : ℝ) / 2) * (X : ℝ) *
          (M / (3 * (q + 1))) := by field_simp; ring
      _ ≤ (1 / (r : ℝ) / 2) * (X : ℝ) * V := by
        exact mul_le_mul_of_nonneg_left hV (by positivity)
  have hsecondP : P ≤ (1 / (r : ℝ)) * (X : ℝ) * V ^ 2 := by
    have hdenpos : (0 : ℝ) < 9 * r * (q + 1) ^ 2 := by positivity
    have hmul : P * (9 * (r : ℝ) * (q + 1) ^ 2) ≤ M ^ 2 * X := by
      calc
        P * (9 * (r : ℝ) * (q + 1) ^ 2) ≤ P * (M ^ 2 * P) :=
          mul_le_mul_of_nonneg_left hden2 hPnonneg
        _ = M ^ 2 * P ^ 2 := by ring
        _ ≤ M ^ 2 * (2 : ℝ) ^ J :=
          mul_le_mul_of_nonneg_left hPsq (sq_nonneg M)
        _ ≤ M ^ 2 * X := mul_le_mul_of_nonneg_left hpowX (sq_nonneg M)
    have hbase : P ≤ M ^ 2 * (X : ℝ) / (9 * r * (q + 1) ^ 2) :=
      (le_div_iff₀ hdenpos).2 hmul
    calc
      P ≤ M ^ 2 * (X : ℝ) / (9 * r * (q + 1) ^ 2) := hbase
      _ = (1 / (r : ℝ)) * (X : ℝ) *
          (M / (3 * (q + 1))) ^ 2 := by field_simp; ring
      _ ≤ (1 / (r : ℝ)) * (X : ℝ) * V ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hV 2
  simpa [gapSieveTolerance, gapRootIndex, J, r, V] using
    And.intro (hPm.trans hfirstP) (hPp.trans hsecondP)

/-- The absolute beta-sieve constant can be absorbed by one fixed truncation
depth.  This choice is independent of the dyadic scale `X`. -/
lemma exists_admissible_beta_depth {A : ℝ} (hA : 1 ≤ A) :
    ∃ S : ℕ, 101 ≤ S ∧
      Real.log A ≤ 4 * ((S - 100 : ℕ) : ℝ) / 99 ∧
      (4 * A / 3) * (1 / 4 : ℝ) ^ (S - 100) ≤ 1 := by
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  obtain ⟨n₁ : ℕ, hn₁⟩ := exists_pow_lt_of_lt_one
    (show 0 < (3 : ℝ) / (4 * A) by positivity)
    (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨n₂ : ℕ, hn₂⟩ := exists_nat_ge (99 * Real.log A / 4)
  let n := max (max n₁ n₂) 1
  refine ⟨n + 100, by
    have : 1 ≤ n := by dsimp [n]; exact le_max_right _ _
    omega, ?_, ?_⟩
  · have hn₂nNat : n₂ ≤ n := (le_max_right n₁ n₂).trans (le_max_left _ _)
    have hn₂n : (n₂ : ℝ) ≤ n := by exact_mod_cast hn₂nNat
    have hfour : (0 : ℝ) < 4 := by norm_num
    have hnlog : 99 * Real.log A / 4 ≤ (n : ℝ) := hn₂.trans hn₂n
    simp only [Nat.add_sub_cancel] at *
    linarith
  · have hn₁n : n₁ ≤ n := (le_max_left n₁ n₂).trans (le_max_left _ _)
    have hpow : (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ n₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₁n
    have hsmall : (1 / 4 : ℝ) ^ n ≤ 3 / (4 * A) := hpow.trans hn₁.le
    simp only [Nat.add_sub_cancel]
    calc
      (4 * A / 3) * (1 / 4 : ℝ) ^ n ≤
          (4 * A / 3) * (3 / (4 * A)) := by gcongr
      _ = 1 := by field_simp

/-- A fixed multiple of the iterated binary logarithm is eventually below
the fourth-root scale. -/
lemma eventually_gap_logLog_le_fourth (C : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      C * (Nat.log 2 (gapLogIndex X) + 1) ≤ gapFourthIndex X := by
  have hpoly := eventually_nat_mul_pow_le_two_pow (16 * C ^ 4) 4
  filter_upwards [tendsto_gapLogLogIndex_atTop.eventually hpoly,
    tendsto_gapLogLogIndex_atTop.eventually (eventually_ge_atTop 1),
    tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop 1)] with X hp hq hJ
  let J := gapLogIndex X
  let q := Nat.log 2 J
  let a := C * (q + 1)
  have hqpow : 2 ^ q ≤ J := by
    dsimp [q]
    exact Nat.pow_log_le_self 2 (by omega)
  have ha4 : a ^ 4 ≤ J := by
    calc
      a ^ 4 = C ^ 4 * (q + 1) ^ 4 := by
        dsimp [a]
        rw [Nat.mul_pow]
      _ ≤ 16 * C ^ 4 * q ^ 4 := by
        have hq' : 1 ≤ q := by simpa [q, J] using hq
        have hqadd : q + 1 ≤ 2 * q := by omega
        have hpowadd : (q + 1) ^ 4 ≤ (2 * q) ^ 4 :=
          Nat.pow_le_pow_left hqadd 4
        calc
          C ^ 4 * (q + 1) ^ 4 ≤ C ^ 4 * (2 * q) ^ 4 :=
            Nat.mul_le_mul_left _ hpowadd
          _ = 16 * C ^ 4 * q ^ 4 := by
            rw [Nat.mul_pow]
            norm_num
            ring
      _ ≤ 2 ^ q := by simpa [J, q] using hp
      _ ≤ J := hqpow
  have ha2 : a ^ 2 ≤ Nat.sqrt J := by
    apply Nat.le_sqrt'.2
    simpa [← pow_mul] using ha4
  have ha : a ≤ Nat.sqrt (Nat.sqrt J) := Nat.le_sqrt'.2 ha2
  simpa [gapFourthIndex, gapRootIndex, J, q, a] using ha

/-- The elementary side conditions for the cofinal sieve parameters. -/
lemma eventually_gap_basic_parameter_hypotheses (S : ℕ) (hS : 0 < S) :
    ∀ᶠ X : ℕ in atTop,
      3 ≤ X ∧
      0 < gapIntervalLength X ∧
      2 ≤ gapBetaCutoff S X ∧
      gapBetaCutoff S X + 1 ≤ X ∧
      4 * gapIntervalLength X ≤ X ∧
      3 ≤ gapRoughCutoff X ∧
      4 * gapIntervalLength X < gapRoughCutoff X ∧
      0 < gapSieveTolerance X ∧
      gapSieveTolerance X ≤ 1 / 6 := by
  have hexp := eventually_nat_mul_pow_le_two_pow 4 1
  filter_upwards [eventually_ge_atTop 3,
    tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop (32 * S)),
    tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop 6),
    tendsto_gapRootIndex_atTop.eventually (eventually_ge_atTop 6),
    tendsto_gapLogIndex_atTop.eventually hexp] with X hX hJS hJ hr hfour
  let J := gapLogIndex X
  let r := Nat.sqrt J
  let w := Nat.sqrt r
  let H := r * w
  let y := 2 ^ (J / (16 * S))
  have hJpos : 0 < J := by dsimp [J]; omega
  have hrpos : 0 < r := by dsimp [r]; rw [Nat.sqrt_pos]; exact hJpos
  have hwpos : 0 < w := by dsimp [w]; rw [Nat.sqrt_pos]; exact hrpos
  have hr2 : r ^ 2 ≤ J := by dsimp [r]; exact Nat.sqrt_le' J
  have hwle : w ≤ r := by dsimp [w]; exact Nat.sqrt_le_self r
  have hHle : H ≤ J := by
    dsimp [H]
    calc
      r * w ≤ r * r := Nat.mul_le_mul_left r hwle
      _ = r ^ 2 := by ring
      _ ≤ J := hr2
  have hX0 : X ≠ 0 := by omega
  have hpowX : 2 ^ J ≤ X := by
    dsimp [J]
    exact Nat.pow_log_le_self 2 hX0
  have hk : 1 ≤ J / (16 * S) := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 16 * S)]
    omega
  have hy : 2 ≤ y := by
    dsimp [y]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk
  have hyX : y + 1 ≤ X := by
    have hyle : y ≤ 2 ^ J := by
      dsimp [y]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2)
        (Nat.div_le_self _ _)
    have hylt : y < 2 ^ J := by
      have hklt : J / (16 * S) < J := by
        apply Nat.div_lt_self hJpos
        omega
      exact Nat.pow_lt_pow_right (by norm_num : 1 < (2 : ℕ)) hklt
    omega
  have hfourJ : 4 * J ≤ 2 ^ J := by simpa [J] using hfour
  have hHX : 4 * H ≤ X :=
    (Nat.mul_le_mul_left 4 hHle).trans (hfourJ.trans hpowX)
  have hHz : 4 * H < J ^ 2 + 3 := by
    calc
      4 * H ≤ 4 * J := Nat.mul_le_mul_left 4 hHle
      _ < J ^ 2 + 3 := by nlinarith
  have heta : (0 : ℝ) < 1 / r := by positivity
  have hetasmall : (1 : ℝ) / r ≤ 1 / 6 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  simpa [gapLogIndex, gapRootIndex, gapFourthIndex, gapIntervalLength,
    gapBetaCutoff, gapRoughCutoff, gapSieveTolerance, J, r, w, H, y] using
    And.intro hX (And.intro (Nat.mul_pos hrpos hwpos)
      (And.intro hy (And.intro hyX (And.intro hHX
        (And.intro (by omega : 3 ≤ J ^ 2 + 3)
          (And.intro hHz (And.intro heta hetasmall)))))))

/-- The lower Mertens bound and the fourth-root choice make the Paley--Zygmund
large-mean hypothesis automatic. -/
lemma eventually_gap_large_mean_hypothesis :
    ∀ᶠ X : ℕ in atTop,
      1 ≤ gapSieveTolerance X *
        (2 * (gapIntervalLength X : ℝ) *
          FullShiftSieve.roughEulerMass (gapRoughCutoff X)) := by
  let M := Erdos469.naturalLinearMertensLower
  have hM : 0 < M := Erdos469.naturalLinearMertensLower_pos
  obtain ⟨C : ℕ, hC⟩ := exists_nat_ge (3 / (2 * M))
  filter_upwards [tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop 2),
    eventually_gap_logLog_le_fourth C] with X hJ hCw
  let J := gapLogIndex X
  let r := Nat.sqrt J
  let w := Nat.sqrt r
  let q := Nat.log 2 J
  let V := FullShiftSieve.roughEulerMass (gapRoughCutoff X)
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast (show 0 < r by dsimp [r]; rw [Nat.sqrt_pos]; omega)
  have hqpos : (0 : ℝ) < q + 1 := by positivity
  have hV := gapRoughEulerMass_lower (X := X) hJ
  change M / (3 * (q + 1 : ℕ) : ℝ) ≤ V at hV
  push_cast at hV
  have hCreal : 3 / (2 * M) ≤ (C : ℝ) := hC
  have hCwR : (C : ℝ) * ((q : ℝ) + 1) ≤ w := by exact_mod_cast hCw
  have hthree : (3 : ℝ) * (q + 1) ≤ 2 * M * w := by
    calc
      (3 : ℝ) * (q + 1) = (3 / (2 * M)) * (q + 1) * (2 * M) := by
        field_simp
      _ ≤ C * (q + 1) * (2 * M) := by gcongr
      _ ≤ w * (2 * M) := by gcongr
      _ = 2 * M * w := by ring
  have hWV : 1 ≤ 2 * (w : ℝ) * V := by
    have hden : (0 : ℝ) < 3 * (q + 1) := by positivity
    calc
      1 ≤ 2 * w * (M / (3 * (q + 1))) := by
        rw [show 2 * (w : ℝ) * (M / (3 * (q + 1))) =
          (2 * M * w) / (3 * (q + 1)) by ring]
        exact (le_div_iff₀ hden).2 (by simpa only [one_mul] using hthree)
      _ ≤ 2 * w * V := mul_le_mul_of_nonneg_left hV (by positivity)
  have hcancel : (1 / (r : ℝ)) * (2 * ((r * w : ℕ) : ℝ) * V) =
      2 * (w : ℝ) * V := by
    push_cast
    field_simp
  change 1 ≤ (1 / (r : ℝ)) * (2 * ((r * w : ℕ) : ℝ) * V)
  rw [hcancel]
  exact hWV

/-- The finite parity/beta/Brun estimate with one fixed beta depth and all
other parameters specialized to the cofinal choices above. -/
theorem exists_eventually_exceptionalDyadicCount_upper_concrete :
    ∃ S : ℕ, 0 < S ∧ ∀ᶠ X : ℕ in atTop,
      (exceptionalDyadicCount X : ℝ) ≤
        64 * (X : ℝ) * gapIntervalLength X *
            FullShiftSieve.roughEulerMass (gapBetaCutoff S X + 1) ^ 2 +
          4 * (gapIntervalLength X : ℝ) *
            ((((gapBetaCutoff S X) ^ S : ℕ) : ℝ) ^ 2) +
          (3 * gapSieveTolerance X * X + 1) / gapIntervalLength X +
          (X : ℝ) / gapRoughCutoff X + 1 := by
  obtain ⟨A, hA, hfinite⟩ := exists_exceptionalDyadicCount_upper_beta_brun
  obtain ⟨S, hS, hlog, hbeta⟩ := exists_admissible_beta_depth hA
  refine ⟨S, by omega, ?_⟩
  filter_upwards [eventually_gap_basic_parameter_hypotheses S (by omega),
    tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop 2),
    eventually_gap_brun_endpoint_hypotheses,
    eventually_gap_large_mean_hypothesis] with X hbasic hJ hendpoint hlarge
  rcases hbasic with ⟨hX, hH, hy, hyX, hHX, hz, hHz, heta, hetasmall⟩
  rcases gapBrun_power_bounds (X := X) hJ with ⟨hpowm, hpowp⟩
  rcases hendpoint with ⟨herrm, herrp⟩
  have hLm : Odd (gapBrunMinus X) := by
    refine ⟨50 * (Nat.log 2 (gapLogIndex X) + 1), ?_⟩
    simp [gapBrunMinus]
    ring
  have hLp : Even (gapBrunPlus X) := by
    refine ⟨50 * (Nat.log 2 (gapLogIndex X) + 1) + 1, ?_⟩
    simp [gapBrunPlus]
    ring
  exact hfinite hX hH hy hyX hHX hS hlog hbeta hz hHz heta hetasmall
    hLm hLp hpowm hpowp hlarge herrm herrp

/-- The beta-sieve endpoint term is exponentially smaller than the main
scale after the cofinal substitution. -/
lemma eventually_gap_beta_endpoint_natural (S : ℕ) (_hS : 0 < S) :
    ∀ᶠ X : ℕ in atTop,
      4 * gapIntervalLength X * (gapBetaCutoff S X ^ S) ^ 2 *
          gapLogIndex X * gapFourthIndex X ≤ X := by
  have hpoly := eventually_nat_mul_pow_le_two_pow_half 4 2
  filter_upwards [tendsto_gapLogIndex_atTop.eventually hpoly,
    tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with X hpolyX hJ hX
  let J := gapLogIndex X
  let r := Nat.sqrt J
  let w := Nat.sqrt r
  let H := r * w
  let k := J / (16 * S)
  let y := 2 ^ k
  have hr2 : r ^ 2 ≤ J := by dsimp [r]; exact Nat.sqrt_le' J
  have hw2 : w ^ 2 ≤ r := by dsimp [w]; exact Nat.sqrt_le' r
  have hHJw : H * J * w ≤ J ^ 2 := by
    calc
      H * J * w = J * (r * w ^ 2) := by dsimp [H]; ring
      _ ≤ J * (r * r) := by gcongr
      _ ≤ J * J := by
        rw [show r * r = r ^ 2 by ring]
        gcongr
      _ = J ^ 2 := by ring
  have hkdiv : k * (16 * S) ≤ J := by
    dsimp [k]
    exact Nat.div_mul_le_self J (16 * S)
  have hexp : 2 * S * k ≤ J / 8 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 8)]
    calc
      2 * S * k * 8 = k * (16 * S) := by ring
      _ ≤ J := hkdiv
  have hypow : (y ^ S) ^ 2 = 2 ^ (2 * S * k) := by
    dsimp [y]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hyexp : (y ^ S) ^ 2 ≤ 2 ^ (J / 8) := by
    rw [hypow]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hexp
  have hpowX : 2 ^ J ≤ X := by
    dsimp [J]
    exact Nat.pow_log_le_self 2 (by omega)
  calc
    4 * H * (y ^ S) ^ 2 * J * w = 4 * (H * J * w) * (y ^ S) ^ 2 := by ring
    _ ≤ 4 * J ^ 2 * 2 ^ (J / 8) := by gcongr
    _ ≤ 2 ^ (J / 2) * 2 ^ (J / 8) := by
      exact Nat.mul_le_mul_right _ (by simpa [J] using hpolyX)
    _ = 2 ^ (J / 2 + J / 8) := by rw [← pow_add]
    _ ≤ 2 ^ J := by
      apply pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2)
      omega
    _ ≤ X := hpowX

/-- Quantitative dyadic conclusion of the formalized sieve argument.  The
extra fourth-root saving is more than is needed for density one. -/
theorem exceptionalDyadicCount_isBigO_gapScale :
    (fun X : ℕ ↦ (exceptionalDyadicCount X : ℝ)) =O[atTop]
      (fun X : ℕ ↦ (X : ℝ) /
        ((gapLogIndex X : ℝ) * gapFourthIndex X)) := by
  obtain ⟨S, hS, hraw⟩ :=
    exists_eventually_exceptionalDyadicCount_upper_concrete
  let U := Erdos469.naturalLinearMertensUpper
  let B : ℝ := 32 * S * U / Real.log 2
  let C : ℝ := 64 * B ^ 2 + 16
  have hBpos : 0 < B := by
    dsimp [B, U]
    have hSreal : (0 : ℝ) < S := by exact_mod_cast hS
    exact div_pos (mul_pos (mul_pos (by norm_num) hSreal)
      Erdos469.naturalLinearMertensUpper_pos) (Real.log_pos (by norm_num))
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hpolySq := eventually_nat_mul_pow_le_two_pow 1 2
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hraw,
    tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop (32 * S)),
    tendsto_gapLogIndex_atTop.eventually (eventually_ge_atTop 4),
    tendsto_gapRootIndex_atTop.eventually (eventually_ge_atTop 1),
    tendsto_gapFourthIndex_atTop.eventually (eventually_ge_atTop 1),
    tendsto_gapLogIndex_atTop.eventually hpolySq,
    eventually_gap_beta_endpoint_natural S hS] with X hrawX hJS hJ hr hw hJSq hendNat
  let J := gapLogIndex X
  let r := Nat.sqrt J
  let w := Nat.sqrt r
  let H := r * w
  let y := gapBetaCutoff S X
  let z := gapRoughCutoff X
  let G : ℝ := (X : ℝ) / ((J : ℝ) * w)
  have hJpos : 0 < J := by dsimp [J]; omega
  have hrpos : 0 < r := by dsimp [r]; rw [Nat.sqrt_pos]; exact hJpos
  have hwpos : 0 < w := by dsimp [w]; rw [Nat.sqrt_pos]; exact hrpos
  have hXpos : 0 < X := by
    by_contra hnot
    have : X = 0 := Nat.eq_zero_of_not_pos hnot
    subst X
    simp [gapLogIndex] at hJ
  have hr2 : r ^ 2 ≤ J := by dsimp [r]; exact Nat.sqrt_le' J
  have hw2 : w ^ 2 ≤ r := by dsimp [w]; exact Nat.sqrt_le' r
  have hwle : w ≤ r := by dsimp [w]; exact Nat.sqrt_le_self r
  have hHJw : H * J * w ≤ J ^ 2 := by
    calc
      H * J * w = J * (r * w ^ 2) := by dsimp [H]; ring
      _ ≤ J * (r * r) := by gcongr
      _ ≤ J * J := by
        rw [show r * r = r ^ 2 by ring]
        gcongr
      _ = J ^ 2 := by ring
  have hJupper : J ≤ 4 * r ^ 2 := by
    have hlt : J < (r + 1) ^ 2 := by
      dsimp [r]
      exact Nat.lt_succ_sqrt' J
    have hrone : 1 ≤ r := by omega
    have hradd : r + 1 ≤ 2 * r := by omega
    calc
      J ≤ (r + 1) ^ 2 := hlt.le
      _ ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left hradd 2
      _ = 4 * r ^ 2 := by ring
  have hpowX : 2 ^ J ≤ X := by
    dsimp [J]
    exact Nat.pow_log_le_self 2 hXpos.ne'
  have hJwX : J * w ≤ X := by
    calc
      J * w ≤ J * J := by gcongr; exact (Nat.sqrt_le_self r).trans (Nat.sqrt_le_self J)
      _ = J ^ 2 := by ring
      _ ≤ 2 ^ J := by simpa [J] using hJSq
      _ ≤ X := hpowX
  have hDpos : (0 : ℝ) < (J : ℝ) * w := by positivity
  have hHpos : (0 : ℝ) < H := by positivity
  have hGnonneg : 0 ≤ G := by dsimp [G]; positivity
  have hV := gapBetaEulerMass_upper (S := S) (X := X) hS hJS
  have hV' : FullShiftSieve.roughEulerMass (y + 1) ≤ B / J := by
    calc
      FullShiftSieve.roughEulerMass (y + 1) ≤
          (32 * (S : ℝ) * Erdos469.naturalLinearMertensUpper) /
            ((J : ℝ) * Real.log 2) := by simpa [y, J] using hV
      _ = B / J := by
        dsimp [B, U]
        field_simp
  have hratio : (H : ℝ) / (J : ℝ) ^ 2 ≤ 1 / ((J : ℝ) * w) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (J : ℝ) ^ 2) hDpos]
    have hcast : ((H * J * w : ℕ) : ℝ) ≤ (J ^ 2 : ℕ) := by exact_mod_cast hHJw
    push_cast at hcast
    nlinarith
  have hshort : 64 * (X : ℝ) * H *
      FullShiftSieve.roughEulerMass (y + 1) ^ 2 ≤ 64 * B ^ 2 * G := by
    have hk : 1 ≤ J / (16 * S) := by
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < 16 * S)]
      omega
    have hy2 : 2 ≤ y := by
      dsimp [y, gapBetaCutoff]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk
    have hlower := (FullShiftSieve.roughEulerMass_bounds
      (z := y + 1) (by omega)).1
    have hVnonneg : 0 ≤ FullShiftSieve.roughEulerMass (y + 1) := by
      have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast hy2)
      exact (div_pos Erdos469.naturalLinearMertensLower_pos hlogy).le.trans
        (by simpa using hlower)
    calc
      64 * (X : ℝ) * H * FullShiftSieve.roughEulerMass (y + 1) ^ 2 ≤
          64 * (X : ℝ) * H * (B / J) ^ 2 := by gcongr
      _ = 64 * B ^ 2 * (X : ℝ) * ((H : ℝ) / (J : ℝ) ^ 2) := by
        field_simp
      _ ≤ 64 * B ^ 2 * (X : ℝ) * (1 / ((J : ℝ) * w)) := by gcongr
      _ = 64 * B ^ 2 * G := by dsimp [G]; ring
  have hendCast : (4 * H * (y ^ S) ^ 2 * J * w : ℕ) ≤ X := by
    simpa [gapIntervalLength, gapRootIndex, gapFourthIndex, gapLogIndex,
      gapBetaCutoff, J, r, w, H, y] using hendNat
  have hendR : (4 : ℝ) * H * ((y ^ S : ℕ) : ℝ) ^ 2 ≤ G := by
    rw [show G = (X : ℝ) / ((J : ℝ) * w) by rfl,
      le_div_iff₀ hDpos]
    have hendCastR : ((4 * H * (y ^ S) ^ 2 * J * w : ℕ) : ℝ) ≤ X := by
      exact_mod_cast hendCast
    push_cast at hendCastR ⊢
    simpa only [mul_assoc] using hendCastR
  have hdenMedium : (0 : ℝ) < (r : ℝ) ^ 2 * w := by positivity
  have hfracMedium : (1 : ℝ) / ((r : ℝ) ^ 2 * w) ≤
      4 / ((J : ℝ) * w) := by
    rw [div_le_div_iff₀ hdenMedium hDpos]
    have hupperR : (J : ℝ) ≤ 4 * (r : ℝ) ^ 2 := by exact_mod_cast hJupper
    have hupperRw := mul_le_mul_of_nonneg_right hupperR
      (show (0 : ℝ) ≤ w by positivity)
    nlinarith
  have hmediumMain :
      (3 * gapSieveTolerance X * (X : ℝ)) / H ≤ 12 * G := by
    calc
      (3 * gapSieveTolerance X * (X : ℝ)) / H =
          (3 * (X : ℝ)) * (1 / ((r : ℝ) ^ 2 * w)) := by
        simp [gapSieveTolerance, gapRootIndex, J, r, w, H]
        field_simp
      _ ≤ (3 * (X : ℝ)) * (4 / ((J : ℝ) * w)) := by gcongr
      _ = 12 * G := by dsimp [G]; ring
  have hJleX : J ≤ X := by
    calc
      J = J * 1 := by omega
      _ ≤ J * w := Nat.mul_le_mul_left J hw
      _ ≤ X := hJwX
  have hJwXH : J * w ≤ X * H := by
    calc
      J * w ≤ X * w := Nat.mul_le_mul_right w hJleX
      _ ≤ X * H := by
        apply Nat.mul_le_mul_left X
        dsimp [H]
        calc
          w = 1 * w := by omega
          _ ≤ r * w := Nat.mul_le_mul_right w (by omega)
  have honeMedium : (1 : ℝ) / H ≤ G := by
    rw [show G = (X : ℝ) / ((J : ℝ) * w) by rfl,
      div_le_div_iff₀ hHpos hDpos]
    have hcast : ((J * w : ℕ) : ℝ) ≤ X * H := by exact_mod_cast hJwXH
    push_cast at hcast
    simpa only [one_mul] using hcast
  have hmedium :
      (3 * gapSieveTolerance X * X + 1) / H ≤ 13 * G := by
    rw [add_div]
    nlinarith
  have hzD : J * w ≤ z := by
    calc
      J * w ≤ J * J := by gcongr; exact (Nat.sqrt_le_self r).trans (Nat.sqrt_le_self J)
      _ = J ^ 2 := by ring
      _ ≤ z := by simp [z, gapRoughCutoff, J]
  have hzpos : (0 : ℝ) < z := by
    exact_mod_cast (show 0 < z by dsimp [z, gapRoughCutoff]; omega)
  have hlong : (X : ℝ) / z ≤ G := by
    rw [show G = (X : ℝ) / ((J : ℝ) * w) by rfl]
    exact div_le_div_of_nonneg_left (by positivity) hDpos (by exact_mod_cast hzD)
  have hone : (1 : ℝ) ≤ G := by
    rw [show G = (X : ℝ) / ((J : ℝ) * w) by rfl,
      le_div_iff₀ hDpos]
    have hcast : ((J * w : ℕ) : ℝ) ≤ X := by exact_mod_cast hJwX
    push_cast at hcast
    simpa only [one_mul] using hcast
  have htotal : (exceptionalDyadicCount X : ℝ) ≤ C * G := by
    have hraw' : (exceptionalDyadicCount X : ℝ) ≤
        64 * (X : ℝ) * H * FullShiftSieve.roughEulerMass (y + 1) ^ 2 +
          4 * (H : ℝ) * (((y ^ S : ℕ) : ℝ) ^ 2) +
          (3 * gapSieveTolerance X * X + 1) / H + (X : ℝ) / z + 1 := by
      simpa [gapIntervalLength, gapRootIndex, gapFourthIndex, gapLogIndex,
        gapBetaCutoff, gapRoughCutoff, J, r, w, H, y, z] using hrawX
    calc
      (exceptionalDyadicCount X : ℝ) ≤ _ := hraw'
      _ ≤ 64 * B ^ 2 * G + G + 13 * G + G + G := by gcongr
      _ = C * G := by dsimp [C]; ring
  have hcountnonneg : (0 : ℝ) ≤ exceptionalDyadicCount X := Nat.cast_nonneg _
  simpa [J, r, w, G, gapFourthIndex, gapRootIndex, Real.norm_eq_abs,
    abs_of_pos hCpos, abs_of_nonneg hcountnonneg,
    abs_of_nonneg hGnonneg] using htotal

/-- The real scale in the quantitative dyadic estimate. -/
noncomputable def gapScale (X : ℕ) : ℝ :=
  (X : ℝ) / ((gapLogIndex X : ℝ) * gapFourthIndex X)

lemma exceptionalDyadicCount_isBigO_gapScale' :
    (fun X : ℕ ↦ (exceptionalDyadicCount X : ℝ)) =O[atTop] gapScale := by
  change (fun X : ℕ ↦ (exceptionalDyadicCount X : ℝ)) =O[atTop]
    (fun X : ℕ ↦ (X : ℝ) /
      ((gapLogIndex X : ℝ) * gapFourthIndex X))
  exact exceptionalDyadicCount_isBigO_gapScale

/-- Along every fixed positive multiple of the `n`th prime, the dyadic
sieve scale is `o(n)`.  This is the precise PNT bridge used below. -/
lemma gapScale_mul_nthPrime_isLittleO (c : ℕ) (hc : 0 < c) :
    (fun N : ℕ ↦ gapScale (c * nthPrime N)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ)) := by
  obtain ⟨a, ha, hpna⟩ := nth_prime_asymp.isBigO.exists_pos
  have hcp : Tendsto (fun N : ℕ ↦ c * nthPrime N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp tendsto_nth_prime_atTop) M
    refine ⟨N₀, fun N hN ↦ ?_⟩
    exact (hN₀ N hN).trans (by
      calc
        nthPrime N = 1 * nthPrime N := by omega
        _ ≤ c * nthPrime N := Nat.mul_le_mul_right _ (by omega))
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨W : ℕ, hW⟩ := exists_nat_ge
    ((2 * c * a * Real.log 2) / ε)
  filter_upwards [hpna.bound,
    (tendsto_gapFourthIndex_atTop.comp hcp).eventually (eventually_ge_atTop W),
    eventually_ge_atTop 2] with N hpn hw hN
  let p := nthPrime N
  let x := c * p
  let J := gapLogIndex x
  let w := gapFourthIndex x
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hpNat : N ≤ p :=
    (Nat.le_add_right N 2).trans (Nat.add_two_le_nth_prime N)
  have hpxNat : p ≤ x := by
    dsimp [x]
    calc
      p = 1 * p := by omega
      _ ≤ c * p := Nat.mul_le_mul_right _ (by omega)
  have hNxNat : N ≤ x := hpNat.trans hpxNat
  have hxpos : 0 < x := Nat.mul_pos hc (nthPrime_prime N).pos
  have hJpos : 0 < J := by
    dsimp [J, gapLogIndex]
    exact Nat.log_pos (by norm_num) (by omega)
  have hwpos : 0 < w := by
    dsimp [w, gapFourthIndex, gapRootIndex]
    rw [Nat.sqrt_pos, Nat.sqrt_pos]
    exact hJpos
  have hxpow : x < 2 ^ (J + 1) := by
    dsimp [J, gapLogIndex]
    exact Nat.lt_pow_succ_log_self (by norm_num) x
  have hlogNx : Real.log (N : ℝ) ≤ Real.log (x : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn hNpos
      (show (0 : ℝ) < x by exact_mod_cast hxpos) (by exact_mod_cast hNxNat)
  have hlogx : Real.log (x : ℝ) < ((J : ℝ) + 1) * Real.log 2 := by
    calc
      Real.log (x : ℝ) < Real.log ((2 : ℝ) ^ (J + 1)) := by
        exact Real.strictMonoOn_log
          (show (x : ℝ) ∈ Set.Ioi 0 by
            simp only [Set.mem_Ioi]
            exact_mod_cast hxpos)
          (show (2 : ℝ) ^ (J + 1) ∈ Set.Ioi 0 by
            simp only [Set.mem_Ioi]
            positivity)
          (by exact_mod_cast hxpow)
      _ = (((J + 1 : ℕ) : ℝ)) * Real.log 2 := by rw [Real.log_pow]
      _ = ((J : ℝ) + 1) * Real.log 2 := by push_cast; ring
  have hJone : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hlogbound : Real.log (N : ℝ) ≤ 2 * (J : ℝ) * Real.log 2 := by
    calc
      Real.log (N : ℝ) ≤ Real.log (x : ℝ) := hlogNx
      _ ≤ ((J : ℝ) + 1) * Real.log 2 := hlogx.le
      _ ≤ 2 * (J : ℝ) * Real.log 2 := by
        have hlogtwo := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        nlinarith
  have hpnonneg : (0 : ℝ) ≤ p := by positivity
  have hpnonneg' : (0 : ℝ) ≤ nthPrime N := by positivity
  have hNlognonneg : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hpnonneg',
    abs_of_nonneg hNlognonneg] at hpn
  have hpn' : (p : ℝ) ≤ a * ((N : ℝ) * Real.log (N : ℝ)) := by
    simpa [p] using hpn
  have hxupper : (x : ℝ) ≤ c * a * ((N : ℝ) * Real.log (N : ℝ)) := by
    dsimp [x]
    push_cast
    calc
      (c : ℝ) * p ≤ (c : ℝ) *
          (a * ((N : ℝ) * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hpn' (by positivity)
      _ = (c : ℝ) * a * ((N : ℝ) * Real.log (N : ℝ)) := by ring
  have hcoef : (2 * (c : ℝ) * a * Real.log 2) / ε ≤ w := by
    exact hW.trans (by exact_mod_cast hw)
  have hwRpos : (0 : ℝ) < w := by exact_mod_cast hwpos
  have hJwpos : (0 : ℝ) < (J : ℝ) * w := by positivity
  have hscale : gapScale x ≤ ε * (N : ℝ) := by
    calc
      gapScale x = (x : ℝ) / ((J : ℝ) * w) := by
        simp [gapScale, J, w]
      _ ≤ (c * a * ((N : ℝ) * Real.log (N : ℝ))) /
          ((J : ℝ) * w) := div_le_div_of_nonneg_right hxupper hJwpos.le
      _ ≤ (2 * c * a * Real.log 2 * (N : ℝ)) / w := by
        rw [div_le_div_iff₀ hJwpos hwRpos]
        calc
          ((c : ℝ) * a * ((N : ℝ) * Real.log (N : ℝ))) * w =
              ((c : ℝ) * a * N) * Real.log N * w := by ring
          _ ≤ ((c : ℝ) * a * N) * (2 * (J : ℝ) * Real.log 2) * w := by
            gcongr
          _ = (2 * (c : ℝ) * a * Real.log 2 * N) * ((J : ℝ) * w) := by ring
      _ ≤ ε * (N : ℝ) := by
        rw [div_le_iff₀ hwRpos]
        have hεw : 2 * (c : ℝ) * a * Real.log 2 ≤ ε * w := by
          have := (div_le_iff₀ hε).mp hcoef
          nlinarith
        nlinarith [show (0 : ℝ) ≤ N by positivity]
  have hscaleNonneg : 0 ≤ gapScale x := by dsimp only [gapScale]; positivity
  have hNnonneg : (0 : ℝ) ≤ N := by positivity
  change ‖gapScale x‖ ≤ ε * ‖(N : ℝ)‖
  simpa [Real.norm_eq_abs, abs_of_nonneg hscaleNonneg,
    abs_of_nonneg hNnonneg] using hscale

lemma exceptionalDyadicCount_mul_nthPrime_isLittleO (c : ℕ) (hc : 0 < c) :
    (fun N : ℕ ↦ (exceptionalDyadicCount (c * nthPrime N) : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ)) := by
  have hO := exceptionalDyadicCount_isBigO_gapScale'.comp_tendsto
    (show Tendsto (fun N : ℕ ↦ c * nthPrime N) atTop atTop by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp tendsto_nth_prime_atTop) M
      exact ⟨N₀, fun N hN ↦ (hN₀ N hN).trans (by
        calc
          nthPrime N = 1 * nthPrime N := by omega
          _ ≤ c * nthPrime N := Nat.mul_le_mul_right _ (by omega))⟩)
  exact hO.trans_isLittleO (gapScale_mul_nthPrime_isLittleO c hc)

/-- A fixed dilation controls the primes at indices `N` and `2N`.  Only this
coarse consequence of PNT is needed to pass from prime-size shells to index
shells. -/
lemma exists_nthPrime_two_mul_le_dilation :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      nthPrime (2 * N) ≤ 2 ^ K * nthPrime N := by
  obtain ⟨a, ha, hupper⟩ := nth_prime_asymp.isBigO.exists_pos
  obtain ⟨b, hb, hlower⟩ := nth_prime_asymp.symm.isBigO.exists_pos
  obtain ⟨R : ℕ, hR⟩ := exists_nat_ge (4 * a * b)
  let K := Nat.log 2 (R + 1) + 1
  have hdouble : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨M, fun N hN ↦ by omega⟩
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  filter_upwards [hdouble.eventually hupper.bound, hlower.bound,
    eventually_ge_atTop 2] with N hup hlo hN
  let p := nthPrime N
  let p₂ := nthPrime (2 * N)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; ring,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)]
    have hlogtwoN : Real.log 2 ≤ Real.log (N : ℝ) := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < N by exact_mod_cast (show 0 < N by omega))
        (by exact_mod_cast hN)
    linarith
  have hlog2N' : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlog2N
  have hp₂nonneg : (0 : ℝ) ≤ nthPrime (2 * N) := by positivity
  have hpnonneg : (0 : ℝ) ≤ nthPrime N := by positivity
  have htwoNlognonneg : (0 : ℝ) ≤
      ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) := by positivity
  have hNlognonneg : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hp₂nonneg,
    abs_of_nonneg htwoNlognonneg] at hup
  simp only [Real.norm_eq_abs, abs_of_nonneg hpnonneg,
    abs_of_nonneg hNlognonneg] at hlo
  have hup' : (p₂ : ℝ) ≤ a * (((2 * N : ℕ) : ℝ) *
      Real.log ((2 * N : ℕ) : ℝ)) := by simpa [p₂] using hup
  have hlo' : (N : ℝ) * Real.log (N : ℝ) ≤ b * p := by
    simpa [p] using hlo
  have hp₂R : (p₂ : ℝ) ≤ 4 * a * b * p := by
    calc
      (p₂ : ℝ) ≤ a * (((2 * N : ℕ) : ℝ) *
          Real.log ((2 * N : ℕ) : ℝ)) := hup'
      _ ≤ a * ((2 * (N : ℝ)) * (2 * Real.log (N : ℝ))) := by
        rw [show (((2 * N : ℕ) : ℝ)) = 2 * (N : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog2N' (by positivity)) ha.le
      _ = (4 * a) * ((N : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ (4 * a) * (b * p) := mul_le_mul_of_nonneg_left hlo' (by positivity)
      _ = 4 * a * b * p := by ring
  have hRp : (4 * a * b) * (p : ℝ) ≤ R * p :=
    mul_le_mul_of_nonneg_right hR (by positivity)
  have hRpow : R ≤ 2 ^ K := by
    have hlt : R + 1 < 2 ^ (Nat.log 2 (R + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (R + 1)
    dsimp [K]
    omega
  have htotalR : (p₂ : ℝ) ≤ (2 ^ K : ℕ) * p := by
    calc
      (p₂ : ℝ) ≤ 4 * a * b * p := hp₂R
      _ ≤ R * p := hRp
      _ ≤ (2 ^ K : ℕ) * p := by exact_mod_cast Nat.mul_le_mul_right p hRpow
  exact_mod_cast htotalR

/-- Exceptional indices in the dyadic index interval `[N,2N)`. -/
noncomputable def exceptionalIndexDyadicGaps (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico N (2 * N)).filter ExceptionalGap

noncomputable abbrev exceptionalIndexDyadicCount (N : ℕ) : ℕ :=
  (exceptionalIndexDyadicGaps N).card

lemma exists_binary_shell {p q K : ℕ} (_hp : 0 < p) (hK : 0 < K)
    (hlower : p ≤ q) (hupper : q ≤ 2 ^ K * p) :
    ∃ j < K, 2 ^ j * p ≤ q ∧ q ≤ 2 ^ (j + 1) * p := by
  induction K with
  | zero => omega
  | succ K ih =>
      by_cases hK0 : K = 0
      · subst K
        refine ⟨0, by omega, ?_, ?_⟩
        · simpa using hlower
        · simpa using hupper
      · by_cases hq : q ≤ 2 ^ K * p
        · obtain ⟨j, hjK, hjlo, hjhi⟩ := ih (by omega) hq
          exact ⟨j, by omega, hjlo, hjhi⟩
        · refine ⟨K, by omega, Nat.le_of_not_ge hq, ?_⟩
          simpa [pow_succ, mul_assoc] using hupper

lemma exceptionalIndexDyadicGaps_subset_prime_shells {N K : ℕ}
    (hK : 0 < K) (hprime : nthPrime (2 * N) ≤ 2 ^ K * nthPrime N) :
    exceptionalIndexDyadicGaps N ⊆
      (Finset.range K).biUnion
        (fun j ↦ exceptionalDyadicGaps (2 ^ j * nthPrime N)) := by
  classical
  intro n hn
  have hnData := (Finset.mem_filter.mp hn).2
  have hnIco := (Finset.mem_filter.mp hn).1
  rw [Finset.mem_Ico] at hnIco
  have hpLower : nthPrime N ≤ nthPrime n :=
    nthPrime_strictMono.monotone hnIco.1
  have hpUpper : nthPrime n ≤ 2 ^ K * nthPrime N :=
    (nthPrime_strictMono.monotone hnIco.2.le).trans hprime
  obtain ⟨j, hjK, hjlo, hjhi⟩ := exists_binary_shell
    (nthPrime_prime N).pos hK hpLower hpUpper
  rw [Finset.mem_biUnion]
  refine ⟨j, Finset.mem_range.mpr hjK, ?_⟩
  rw [exceptionalDyadicGaps, Finset.mem_filter]
  have hnRange : n < 2 * (2 ^ j * nthPrime N) := by
    have hnprime : n + 2 ≤ nthPrime n := Nat.add_two_le_nth_prime n
    calc
      n < nthPrime n := lt_of_lt_of_le (by omega) hnprime
      _ ≤ 2 ^ (j + 1) * nthPrime N := hjhi
      _ = 2 * (2 ^ j * nthPrime N) := by rw [pow_succ]; ring
  exact ⟨Finset.mem_range.mpr hnRange, hjlo,
    (by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hjhi), hnData⟩

lemma exceptionalIndexDyadicCount_le_prime_shell_sum {N K : ℕ}
    (hK : 0 < K) (hprime : nthPrime (2 * N) ≤ 2 ^ K * nthPrime N) :
    exceptionalIndexDyadicCount N ≤
      ∑ j ∈ Finset.range K, exceptionalDyadicCount (2 ^ j * nthPrime N) := by
  exact (Finset.card_le_card
    (exceptionalIndexDyadicGaps_subset_prime_shells hK hprime)).trans
      Finset.card_biUnion_le

/-- The number of exceptional indices in `[N,2N)` is `o(N)`. -/
theorem exceptionalIndexDyadicCount_isLittleO :
    (fun N : ℕ ↦ (exceptionalIndexDyadicCount N : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ)) := by
  obtain ⟨K, hK, hprime⟩ := exists_nthPrime_two_mul_le_dilation
  have hsum :
      (fun N : ℕ ↦ ∑ j ∈ Finset.range K,
        (exceptionalDyadicCount (2 ^ j * nthPrime N) : ℝ)) =o[atTop]
          (fun N : ℕ ↦ (N : ℝ)) := by
    have hterms : ∀ j ∈ Finset.range K,
        (fun N : ℕ ↦ (exceptionalDyadicCount (2 ^ j * nthPrime N) : ℝ))
          =o[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
      intro j hj
      exact exceptionalDyadicCount_mul_nthPrime_isLittleO (2 ^ j) (by positivity)
    have hs := Asymptotics.IsLittleO.sum hterms
    exact hs.congr' (Eventually.of_forall fun N ↦ by simp) (EventuallyEq.refl _ _)
  have hbound :
      (fun N : ℕ ↦ (exceptionalIndexDyadicCount N : ℝ)) =O[atTop]
        (fun N : ℕ ↦ ∑ j ∈ Finset.range K,
          (exceptionalDyadicCount (2 ^ j * nthPrime N) : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [hprime] with N hprimeN
    have hnat := exceptionalIndexDyadicCount_le_prime_shell_sum hK hprimeN
    have hleft : (0 : ℝ) ≤ exceptionalIndexDyadicCount N := Nat.cast_nonneg _
    have hright : (0 : ℝ) ≤ ∑ j ∈ Finset.range K,
        (exceptionalDyadicCount (2 ^ j * nthPrime N) : ℝ) := by positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hleft, abs_of_nonneg hright, one_mul]
    exact_mod_cast hnat
  exact hbound.trans_isLittleO hsum

lemma exceptionalPrefixCount_two_mul (N : ℕ) :
    exceptionalPrefixCount (2 * N) =
      exceptionalPrefixCount N + exceptionalIndexDyadicCount N := by
  classical
  change ((Finset.range (2 * N)).filter ExceptionalGap).card =
    ((Finset.range N).filter ExceptionalGap).card +
      ((Finset.Ico N (2 * N)).filter ExceptionalGap).card
  have hunion : Finset.range (2 * N) =
      Finset.range N ∪ Finset.Ico N (2 * N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hunion, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  have hnRange := (Finset.mem_filter.mp hn₁).1
  have hnIco := (Finset.mem_filter.mp hn₂).1
  rw [Finset.mem_range] at hnRange
  rw [Finset.mem_Ico] at hnIco
  omega

lemma exceptionalPrefixCount_pow_two (k : ℕ) :
    exceptionalPrefixCount (2 ^ k) =
      exceptionalPrefixCount 1 +
        ∑ j ∈ Finset.range k, exceptionalIndexDyadicCount (2 ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_comm, exceptionalPrefixCount_two_mul, ih,
        Finset.sum_range_succ]
      omega

lemma exceptionalIndexDyadicCount_pow_two_isLittleO :
    (fun k : ℕ ↦ (exceptionalIndexDyadicCount (2 ^ k) : ℝ)) =o[atTop]
      (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  have hpow : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop := by
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  have hcomp := exceptionalIndexDyadicCount_isLittleO.comp_tendsto hpow
  apply hcomp.congr'
  · exact Eventually.of_forall fun _ ↦ rfl
  · filter_upwards with k
    simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]

lemma tendsto_sum_two_pow_atTop :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (2 : ℝ) ^ j) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨m : ℕ, hm⟩ := exists_nat_ge M
  refine ⟨m, fun k hk ↦ hm.trans ?_⟩
  calc
    (m : ℝ) = ∑ _j ∈ Finset.range m, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ Finset.range m, (2 : ℝ) ^ j := by
      gcongr with j hj
      exact one_le_pow₀ (by norm_num)
    _ ≤ ∑ j ∈ Finset.range k, (2 : ℝ) ^ j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono hk
      · intro j hjk hjm
        positivity

lemma sum_exceptionalIndexDyadicCount_pow_two_isLittleO :
    (fun k : ℕ ↦ ∑ j ∈ Finset.range k,
      (exceptionalIndexDyadicCount (2 ^ j) : ℝ)) =o[atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  have hsum :
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k,
        (exceptionalIndexDyadicCount (2 ^ j) : ℝ)) =o[atTop]
          (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (2 : ℝ) ^ j) :=
    exceptionalIndexDyadicCount_pow_two_isLittleO.sum_range
      (fun _ ↦ by positivity) tendsto_sum_two_pow_atTop
  have hgeom :
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (2 : ℝ) ^ j) =O[atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with k
    have hsumNonneg : 0 ≤ ∑ j ∈ Finset.range k, (2 : ℝ) ^ j := by positivity
    have hpowNonneg : 0 ≤ (2 : ℝ) ^ k := by positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hsumNonneg,
      abs_of_nonneg hpowNonneg, one_mul]
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  exact hsum.trans_isBigO hgeom

lemma exceptionalPrefixCount_pow_two_isLittleO :
    (fun k : ℕ ↦ (exceptionalPrefixCount (2 ^ k) : ℝ)) =o[atTop]
      (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  have hconst : (fun _k : ℕ ↦ (exceptionalPrefixCount 1 : ℝ)) =o[atTop]
      (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
    have hone : (fun _k : ℕ ↦ (1 : ℝ)) =o[atTop]
        (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
      simpa using (isLittleO_pow_const_const_pow_of_one_lt
        (R := ℝ) 0 (by norm_num : (1 : ℝ) < 2))
    simpa only [mul_one] using
      hone.const_mul_left (exceptionalPrefixCount 1 : ℝ)
  have hadd := hconst.add sum_exceptionalIndexDyadicCount_pow_two_isLittleO
  apply hadd.congr'
  · filter_upwards with k
    have heq := congrArg (fun n : ℕ ↦ (n : ℝ))
      (exceptionalPrefixCount_pow_two k).symm
    push_cast at heq
    exact heq
  · exact EventuallyEq.refl _ _

lemma tendsto_log_succ_atTop :
    Tendsto (fun N : ℕ ↦ Nat.log 2 N + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp tendsto_natLog_two_atTop) M
  exact ⟨N₀, fun N hN ↦ by have := hN₀ N hN; omega⟩

lemma prefixCount_mono_aux (S : Set ℕ) : Monotone (prefixCount S) := by
  intro M N hMN
  classical
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hn.1).trans_le hMN), hn.2⟩

/-- The complete quantitative-to-density transfer on the index scale. -/
theorem exceptionalPrefixCount_isLittleO :
    (fun N : ℕ ↦ (exceptionalPrefixCount N : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (N : ℝ)) := by
  let k : ℕ → ℕ := fun N ↦ Nat.log 2 N + 1
  have hpower := exceptionalPrefixCount_pow_two_isLittleO.comp_tendsto
    (show Tendsto k atTop atTop by simpa [k] using tendsto_log_succ_atTop)
  have hcover :
      (fun N : ℕ ↦ (exceptionalPrefixCount N : ℝ)) =O[atTop]
        (fun N : ℕ ↦ (exceptionalPrefixCount (2 ^ k N) : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpow : N ≤ 2 ^ k N := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) N
      simpa [k] using hlt.le
    have hmono := prefixCount_mono_aux exceptionalGapIndices hNpow
    have hleft : (0 : ℝ) ≤ exceptionalPrefixCount N := Nat.cast_nonneg _
    have hright : (0 : ℝ) ≤ exceptionalPrefixCount (2 ^ k N) := Nat.cast_nonneg _
    simp only [Real.norm_eq_abs, abs_of_nonneg hleft,
      abs_of_nonneg hright, one_mul]
    exact_mod_cast hmono
  have hpowscale :
      (fun N : ℕ ↦ ((2 : ℝ) ^ k N)) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpowlog : 2 ^ Nat.log 2 N ≤ N :=
      Nat.pow_log_le_self 2 (by omega)
    have hbound : 2 ^ k N ≤ 2 * N := by
      simpa [k, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
        Nat.mul_le_mul_left 2 hpowlog
    have hleft : (0 : ℝ) ≤ (2 : ℝ) ^ k N := by positivity
    have hright : (0 : ℝ) ≤ (N : ℝ) := by positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hleft,
      abs_of_nonneg hright]
    exact_mod_cast hbound
  exact hcover.trans_isLittleO (hpower.trans_isBigO hpowscale)

@[simp] lemma exceptionalGapIndices_eq_compl :
    exceptionalGapIndices = goodGapIndicesᶜ := by
  ext n
  simp [exceptionalGapIndices, goodGapIndices, ExceptionalGap]

/-! ## The elementary density transfer -/

/-- Away from the empty initial interval, the partial density of a complement
is one minus the original partial density. -/
lemma partialDensity_compl (S : Set ℕ) (n : ℕ) (hn : 0 < n) :
    Sᶜ.partialDensity Set.univ n = 1 - S.partialDensity Set.univ n := by
  have hsubset : S ∩ Iio n ⊆ Iio n := inter_subset_right
  have hcard : (Sᶜ ∩ Iio n).ncard = n - (S ∩ Iio n).ncard := by
    calc
      (Sᶜ ∩ Iio n).ncard = (Iio n \ (S ∩ Iio n)).ncard := by
        congr 1
        ext x
        simp [and_comm]
      _ = (Iio n).ncard - (S ∩ Iio n).ncard := Set.ncard_sdiff hsubset
      _ = n - (S ∩ Iio n).ncard := by simp
  simp only [Set.partialDensity]
  simp only [inter_univ, univ_inter]
  rw [hcard, show (Iio n).ncard = n by simp]
  have hle : (S ∩ Iio n).ncard ≤ n := by
    simpa using Set.ncard_le_ncard hsubset
  rw [Nat.cast_sub hle]
  field_simp

/-- A zero-density exceptional set has a density-one complement. -/
lemma hasDensity_compl_one_of_zero (S : Set ℕ) (hS : S.HasDensity 0) :
    Sᶜ.HasDensity 1 := by
  rw [Set.HasDensity] at hS ⊢
  have hsub := hS.const_sub 1
  norm_num at hsub ⊢
  apply hsub.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (partialDensity_compl S n hn).symm

/-- The final logical transfer used by the resolution: proving that the
exceptional gaps have density zero is exactly enough for Erdős's assertion. -/
lemma goodGapIndices_density_one_of_exceptional_density_zero
    (h : exceptionalGapIndices.HasDensity 0) :
    goodGapIndices.HasDensity 1 := by
  have hc := hasDensity_compl_one_of_zero exceptionalGapIndices h
  rw [exceptionalGapIndices_eq_compl, compl_compl] at hc
  exact hc

/-- `prefixCount` is the numerator occurring in natural partial density. -/
lemma prefixCount_eq_ncard (S : Set ℕ) (N : ℕ) :
    prefixCount S N = (S ∩ Iio N).ncard := by
  classical
  change ((Finset.range N).filter (· ∈ S)).card = (S ∩ Iio N).ncard
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- Partial density on the naturals is the corresponding prefix count divided
by the prefix length. -/
lemma partialDensity_eq_prefixCount_ratio (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N = (prefixCount S N : ℝ) / N := by
  rw [Set.partialDensity]
  simp only [inter_univ, univ_inter]
  rw [← prefixCount_eq_ncard]
  simp

/-- A vanishing prefix-count ratio gives natural density zero. -/
theorem hasDensity_zero_of_prefixCount_ratio_tendsto (S : Set ℕ)
    (h : Tendsto (fun N : ℕ ↦ (prefixCount S N : ℝ) / N) atTop (𝓝 0)) :
    S.HasDensity 0 := by
  rw [Set.HasDensity]
  simpa only [partialDensity_eq_prefixCount_ratio] using h

/-- The exceptional gaps have natural density zero. -/
theorem exceptionalGapIndices_density_zero :
    exceptionalGapIndices.HasDensity 0 := by
  apply hasDensity_zero_of_prefixCount_ratio_tendsto
  simpa only [Pi.div_apply] using
    exceptionalPrefixCount_isLittleO.tendsto_div_nhds_zero

/-- Erdős Problem 682, in its literal density-one form. -/
theorem erdos_682 :
    {n : ℕ | ∃ m : ℕ,
      nthPrime n < m ∧ m < nthPrime (n + 1) ∧
        nthPrime (n + 1) - nthPrime n ≤ Nat.minFac m}.HasDensity 1 := by
  change goodGapIndices.HasDensity 1
  exact goodGapIndices_density_one_of_exceptional_density_zero
    exceptionalGapIndices_density_zero

/-! ## Erdős's explicit conditional family -/

end

end

#print axioms erdos_682
-- 'Erdos682.erdos_682' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos682
