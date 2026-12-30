import Mathlib
set_option linter.flexible false
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.unusedVariables false

namespace Erdos808

/-
# Erdős Problem 808

Let $c,\epsilon>0$ and $n$ be sufficiently large. If $A\subset \mathbb{N}$ has $\lvert A\rvert=n$
and $G$ is any graph on $A$ with at least $n^{1+c}$ edges then
\[\max(\lvert A+_GA\rvert,\lvert A\cdot_G A\rvert) \geq \lvert A\rvert^{1+c-\epsilon},\]
where
\[A+_GA = \{ a+b : (a,b)\in G\}\]
and similarly for $A\cdot_GA$.

The conjecture is false, as Alon, Ruzsa and Solymosi showed. `erdos_808` disproves it: it is not
true that for all $c, \epsilon > 0$ there is an $n_0$ such that for every $n$-element $A \subset
\mathbb{N}$ with $n \geq n_0$ and every graph $G$ on $A$ with at least $n^{1+c}$ edges, $\max(\lvert
A+_GA\rvert, \lvert A\cdot_GA\rvert) \geq n^{1+c-\epsilon}$. The counterexample uses $c = 29/34$ and
$\epsilon = 1/68$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos808.lean`), with Codex and GPT-5.6
Sol as formal authors; the 599 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed, and with the final
theorem named `erdos_808` (upstream `not_erdos_808`). No mathematical content is changed.

Declarations that `erdos_808` does not depend on have been removed.
-/
universe u v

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

/-! ### Upstream module `Util/IncidenceGeometry/Basic.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/IsAffineLine.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/LineIncidences.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryPolygonalDrawing.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CrossingNumber.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonRerouteCrossingCountBound.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonRerouteOrderedBetaTailData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonRerouteSpliceCount.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonRerouteLocalSegmentDirection.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSet.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonRerouteContactOldEdgeOwner.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonRerouteFinitePresentationLocalBranch.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixAttachment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointGluedVertices.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointGluedSegmentOccurrence.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointGluedSegmentCertificates.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointGluedTailSegmentLift.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointGluedSegmentTransfer.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointGluedVerticesBasic.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFromConcatenatedPieces.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFromEndpointGluedPieces.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonReroutePrefixAssembly.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonRerouteBetaSpliceAssembly.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCarrierCompact.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonReroutePrefixContactClassification.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonRerouteNewEdgeClassification.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcAdjacentOutwardDirectionsNotSameRay.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorRayPair.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorRayPairExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SegmentSameRayInitialSubsegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcNoSharedSubarcTransverse.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteLocalizedPolygonalEdgeAssignmentCertification.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalSideStrips.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePointLineAvoidance.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ComplementComponent.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ComponentSegmentInOpenBall.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPath.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathConstant.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathExtendSegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathSegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonallyPathConnected.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OpenConnectedComponentPolygonallyConnected.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFinitePolygonalSet.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/StraightSegmentPolygonalArc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetUnionOfFiniteIntersection.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetSegmentIntersectionOfEndpointOffLines.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathInGeneralPosition.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SingletonPathInGeneralPosition.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SingleVertexPolygonalScreening.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinalVertexPolygonalScreening.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteAnchorListPolygonalScreening.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ScreenedVertexListPolygonalPath.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/LocalSubdivisionWindowControl.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalPerturbation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteWalkCycleErasure.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathPairwiseCutVertexSetExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathRawStraightLineComplex.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathRetainedElementaryEdges.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteElementarySegmentCutParameterList.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteSortedRealCutListEndpointEntries.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteSortedRealCutListCoversUnitInterval.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathSegmentSubdivisionDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathRetainedElementaryEdgesExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathRetainedElementaryEdgesDistinctMeetAtCommonEndpoints.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathRetainedElementaryRawWalkExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathRawStraightLineComplexExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathStraightLineComplex.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathStraightLineComplexOfRaw.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathStraightLineComplexToArc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathToPolygonalArc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixCoreSimplePath.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixEventInjectiveCharge.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarSphereGateInwardPointAvoidance.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcOrderedBallCutData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixEventBridge.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcPointCutData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFirstBallCutData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcOpenSegmentSubsetRelativeInterior.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingOrderedTailArc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcReverse.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcVertexMemCarrier.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorPointCutDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcContiguousVertexSubarc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcVertexPointCutDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcPointCutDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFirstBallCutDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcOrderedBallCutDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcOrderedThreePieceSplice.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixOneEventSplice.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixFiniteEventSplice.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixEventBallSurgery.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixOrderedTerminalSuffix.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixTerminalChain.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingEarlierPrefix.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFiniteInteriorFirstPoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFiniteFirstContactPrefix.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixTerminalAssembly.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointSidePrefixConstruction.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/BigonReroute.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CollinearAdjacentSubsegmentsMeetAtEndpoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryAdjacentEdgesFavorableTailFreeCandidate.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcVertexAvoidsNonincidentSegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/StraightSegmentEndpointSphereBranch.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/StraightSegmentInteriorSphereBranch.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchDataExistsBelow.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskDataExistsBelow.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryAdjacentEdgesFavorableTailFreeTerminalRefinement.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CrossingFreeEdgeInteriorDisjoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingImageWithoutEdge.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingSegmentDirectionsNotSamePositiveRay.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInitialEndpointSegmentLength.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcTerminalEndpointSegmentLength.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointIsolation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarControlRadii.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PositiveSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcVertexNonincidentSegmentSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarControlRadiiExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointIsolationExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcSourceEndpointRayCover.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcTargetEndpointRayCover.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingEndpointLocalGermCover.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90Norm.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90Orthogonal.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90CoefficientUniqueness.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90Decomposition.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90ConeAvoidsRay.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90ConeAvoidsFiniteRays.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointDiskCappedTaperModel.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointDiskCappedTaperChartTransport.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarFiniteRayCappedSideSectors.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingSelectedEdgeSourceCappedSectors.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryAdjacentEdgesSimultaneousBigonGeometryData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryAdjacentEdgesProtectedTrimmedPresentation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarMiddleSegmentData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarMiddleForbiddenMargins.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarMiddleTubeData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarSeparatedTubeData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarOrientedSeparatedTubeData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarCompatibleOrientedTubeData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarCompatibleOrientedTubeDataEndpointRefinement.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90LinearCombination.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90ScalarSameSideConesDisjoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90SameSideConesDisjoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarCompatibleOrientedTubeDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarControlRadiiExistsBelow.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarVertexLocalPieceData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarLocalSideData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarLocalTopologyData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarLocalSideDataOfLocalTopologyData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorTwoRaySectorModel.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointTaperedWedgeModel.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInitialEndpointDiskCappedTaperSideLabelling.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorTwoRaySectorOrientationChoice.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorTwoRaySectorChartTransport.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorIncomingFramePositiveHalfTubeSectorRouting.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorIncomingFrameSignedHalfTubeSectorRouting.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorOutgoingFrameSignedHalfTubeSectorRouting.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInteriorVertexMemRelativeInterior.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarLocalTopologyDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarVertexLocalPieceDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInitialEndpointCone.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcInitialEndpointLeftCone.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcTerminalEndpointCone.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcTerminalEndpointLeftCone.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarLocalTopologyDataWithEndpointCaps.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarMiddleForbiddenMarginsExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarMiddleSegmentDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcMiddleTubeBasicTopology.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcMiddleTubeWithoutRelativeInterior.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcSideStripRelativeInteriorCoverage.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcSideStripSetAlgebra.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcSideStripAssembly.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryAdjacentEdgesConcreteCollarGeometry.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarNonparallelHalfOpenTerminalTriangle.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarNonparallelTerminalCellChain.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryAdjacentEdgesTerminalCollarCompatibility.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCompactAvoidanceScale.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryAdjacentEdgesSimultaneousBigonGeometryExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskFamily.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskFamilyExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalTransportArc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCleanLocalCrossing.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCleanLocalCrossingAffineTransport.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointDiskAffineReduction.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitChordMultiplePointControl.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskChordEndpointParameters.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskChordCenterParameterList.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskAlternatingVertexList.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskAlternatingVertexListArc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalPieceMeetsOnlyIncidentChord.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalPiecesSameCenter.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskTriplePointInChosenDisk.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitMultiplePointDisks.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementStraightSegmentDisjointCutOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskChordSubsegmentUnitContainment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskAlternatingVertexListEdgeRoles.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskAlternatingVertexListEdgeEndpointRoles.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskAlternatingVertexListNodup.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskOrderedGapDiskIntersections.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskChordGapCutDiskIntersections.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCleanLocalCrossingOfOpenSegments.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskAssemblyFromLocalReplacements.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointRectangularGoodHeights.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointRectangularWireReplacement.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalChordFrame.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalConnectorSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalFivePointVerticesAvoid.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalSpliceNoShared.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalSpliceNoTripleUnique.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalSpliceTransverse.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalTransportWireFamily.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointRectangularWireCrossingsOpen.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalSpliceCrossingsOpen.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskLocalReplacement.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointUnitDiskWireConstruction.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EndpointFixedPolygonalDiskFillingClean.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskFillingFamily.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskFillingFamilyExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/StraightSegmentClosedBallGateCut.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchGateCarrier.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/StraightSegmentRetainedOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchDataPrefixTruncation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchDataSuffixTruncation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchDataThreePiecePrefixLift.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchDataThreePieceSuffixLift.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchSubstitution.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcRetainedOpenSubsegmentSingleLift.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryCrossingLocalBranchSubstitutionDisjointDiskStability.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskFiniteEdgeSubstitution.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskWholeEdgeAssignmentLocalization.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryLabeledCrossingDiskCleanification.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryAdjacentEdgesCleanificationConsequences.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/AdjacentEdgeTailFreeReroute.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/NatSInfRangeAttained.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingPartialData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingVertexPlacementExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingEmptyPartialData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingPartialDataComplete.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingAuxiliaryBendPointAvoidance.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingPartialDataOneEdgeAvoidance.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingPartialDataOneEdgeExtension.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TwoSegmentPolygonalArc.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryPolygonalDrawingNonempty.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/NoAdjacentMinimalDrawing.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryPolygonalDrawingDeleteEdges.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingImage.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DrawingFaceComponent.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneFaceData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SumFaceDegrees.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DartSuccessorPreservesFace.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ComplementComponentNearestPointContactApproach.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ConnectedGraphVertexIncidentDart.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingImageContactDichotomy.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingImageCompact.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneFaceDataEdgeInteriorLocalSideIncidentFace.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ComplementComponentAbsorbsConnectedSubset.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneFaceDataVertexSectorIncidentFace.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EveryFaceIncidentDart.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FaceDegreeLowerBound.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathCarrierConnected.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneFaceDataOneFaceOfPolygonallyPathConnectedComplement.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFinitePolygonalSetWithVertices.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingAttachmentClearance.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingInitialConeAvoidsBackwardGerm.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingCollarBridgeData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingFirstSegmentPrefixPoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingFirstSegmentIndex.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingOrientedCrossingData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingOldPrefixDisjointTail.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingTailSourcePrefixData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarSlitDiskEndpointConesAvoidRay.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingTerminalSlitDiskData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathFiniteOccurrenceLocalCuts.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingBypassRegionData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingSegmentOccurrenceParameters.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathOriginalSegmentGap.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingSegmentParameterGapPiece.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingSegmentBoundaryGapPiece.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingCutWindowParameters.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingSegmentOrderedWindowParameters.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingSegmentOrderedPieceList.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingSegmentChainAssembly.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathConcat.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathFiniteChainConcat.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingLocalSideApproaches.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ArcCrossingEliminationInCollar.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PendantArcComplementConnected.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneTreeLeafDeletionDrawingData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneTreeLeafDeletionGraphData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneTreeLeafPendantAttachment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneTreeNoEdgeComplementConnected.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneTreeDrawingComplementConnected.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneTreeOneFace.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteAuxiliaryFaceQuotient.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeletedEdgeDrawingImageComplementIdentity.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarSeparatedTubeDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarLocalSideDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarMiddleTubeDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcSideStripsAvoidCompact.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollarLocalSideDataExistsWithEndpointCaps.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCappedCollarAssemblyExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcSideStripsAvoidCompactWithEndpointConeCaps.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingSelectedEdgeAwayFromEndpointCompact.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingSelectedEdgeEndpointGermApertures.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingEdgeArcSideStripsAvoidImage.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ConnectedSubsetContainedInUniqueComplementComponent.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcCollar.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeletedEdgeLocalIncidentFaces.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeletedEdgeCandidateFaceSetBasic.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeletedEdgePathAtomClassification.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeletedEdgeCandidateFaceSetMaximal.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeletedEdgeCandidateFacesComplete.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeletedEdgeCandidatePointUnique.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeletedEdgeComplementComponents.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartArcData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartArcDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartVertexStarData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartVertexSectorGeometry.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartCollarChoiceData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartArcEndpointAwaySeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcEndpointLeftHalfTubeSubsetLeftCones.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalSideStripsReverseOfSameCarrier.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartCoherentSideStripsForPair.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartCoherentSideStripsExist.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartCollarChoiceDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartSideStripData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartSectorWitnessData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartSectorWitnessDataFromCollarChoices.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartSideStripDataFromCollarChoices.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartSideStripsWithSectorWitnessesExist.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DartSuccessorFromLocalClockwiseNext.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarClockwiseTwoRayEndpointConesInSector.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarClockwiseSweptTwoRayEndpointConesInSector.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteCyclicAngleSuccessor.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarNormalizedAngleRepresentation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90AngleCoordinateDecomposition.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90ClockwiseWedgeSignCriterion.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90ClockwiseWedgeTauTrig.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90ClockwiseWedgeAngleCriterion.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarRot90ClockwiseWedgeRayPartition.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePlanarClockwiseSuccessorSectors.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartSourceEndpointRayCovers.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartUnitFirstGermsForRadii.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartVertexLocalDiskIdentity.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartGeometricClockwiseSectors.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartFirstGermsForRadii.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartVertexSectorGeometryExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartLocalGeometryDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartSectorData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDrawingDartSectorCompatibility.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeleteEdgeInheritedFaceData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeleteEdgeOldFaceMap.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TwoPointFiberSurjectiveCard.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeleteEdgeOldFaceMapTwoFaceQuotient.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SimpleClosedPolygonalCurve.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CurveLocalSideSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanLocalSideData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanCurveSimultaneousCollarData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SimpleClosedCurveAsFinitePolygonalSet.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanCurveSimultaneousCollarDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanLocalSideConstruction.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathIntersectionMultiplicity.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicCurvePresentation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicCurvePresentationIntersectionMultiplicity.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicPresentationTriangleGeneralPosition.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicTraversalCuts.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicListedPointOnElementarySegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicElementarySegmentCutList.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SimpleClosedPolygonalCurveEdgeArcTraversalList.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicElementarySegmentOccurrenceFamily.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicGlobalPieceStreamEnumeration.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicGlobalPieceStreamTransitionStep.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicUnnormalizedListedPointOccurrences.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicActualStreamAdjacencyBridge.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicActualStreamEndpointContinuityBridge.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicSourceOccurrenceCollapse.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicSameElementarySegmentSourceSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicPieceSourceNotSegmentTarget.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicSameEdgeArcSourceSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicPieceSourceNotArcTarget.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicGlobalSourceSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicActualNormalizedSourceCycle.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicNormalizedSourceSuccessorOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicFilteredStreamIntervals.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicActualStreamIntervalBlocks.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicArcCarrierInteriorBasics.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicActualPieceCoverage.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicActualArcPieceOrderFacts.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicActualPieceStreamCases.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicStreamPredecessorUnlistedInBlock.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicActualPieceStreamBlockUnique.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicArcInteriorsDisjointOfPieceIntersectionsListed.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicSameArcSeparatedActualPiecesDisjoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicNonadjacentActualPiecesDisjoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicResidualEndpointTouch.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicSuccessorOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SegmentFiniteSetComplementDense.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicPieceFiniteDeletionDense.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicOrderedPieceCoveredByListedSegments.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicOrderedPieceContainedInListedSegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicAdjacentPiecesSameListedSegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicArcCarrierContainedInListedSegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicAdjacentPieceCarriersMeetAtJunction.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/RealSegmentChainUnion.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CollinearSegmentChainUnion.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicSuccessorPiecesContained.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetListedSegmentsCoveredByCyclicPieces.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetOpenIntersectionPartition.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetCyclicCurvePresentation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathMultiplicityCyclicPresentation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicFanMiddleSumEven.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleBoundaryCyclicIntersectionMultiplicity.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleBoundaryCyclicIntersectionOccurrenceSet.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleBoundaryMultiplicityEqualsOccurrenceNcard.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicToggleWeightSumEven.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/AffineInterpolationInteriorZeroParity.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleAffineBasisBarycentricCoordinates.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleNoncollinearAffineBasis.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleSegmentBarycentricBoundaryExclusions.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleSegmentBarycentricEndpointClosedSideExclusions.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleSegmentParametrizationInjective.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleSegmentBarycentricSideParameterCounts.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleSegmentBarycentricSideParameterFiniteness.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleSegmentNoOverlapIntersectionSubsingleton.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ThreeCoordinateInsideToOutsideSideCountOdd.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ThreeCoordinateOutsideToOutsideSideCountEven.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ThreeCoordinateSideEventNonconstantOfFinite.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleSegmentBoundaryParityToggle.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleBoundaryOccurrenceSetEvenByIntervals.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TriangleBoundaryEvenIntersections.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicPresentationTriangleFanMiddleSumEven.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicPresentationRetainedSideSum.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicPresentationRetainedSideFanBridge.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicPresentationRetainedApexBasicAvoidance.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CyclicPresentationClosedPathEvenIntersections.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ClosedPolygonalPathEvenIntersections.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SimpleClosedPolygonalCurveComplementOpen.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanLocalSideDistinctComponents.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanExteriorLocalSideUnbounded.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteStraightLineComplexCarrierCompact.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/EuclideanPlaneClosedBallExteriorConnected.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanGenericRayReachesLocalSide.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanUnboundedComplementComponentUnique.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanRayComponentClassification.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/JordanComponentFrontiers.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalJordanSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneFaceDataJordanCurveSideStripsSeparated.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SimpleClosedPolygonalCurveOfCyclicArcList.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeleteNonbridgeReturnPathWitness.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeleteNonbridgePathArcList.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneDartArcLocalGeometry.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeleteNonbridgeSimpleClosedCurveWitness.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeleteNonbridgeSideFacesDistinct.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/DeleteNonbridgeMergesFaces.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ConnectedEulerFormula.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ComplementComponentDisjointUnionRight.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ComplementComponentsFiniteHitFamily.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePointComplementBaseCase.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetElementaryComplex.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetElementaryComplexExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteStraightLineComplexComplementComponents.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteConnectedIntersectionGrouping.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeEndpointNonincidentFeatureSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeEndpointRadiusRefinement.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeEndpointGermPositiveRayDistinct.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeEndpointSectorComplementPackage.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeMiddleParametersFromEndpointRadii.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeMiddleOpenSegmentNeighborhood.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/StraightSegmentFirstHitPrefix.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalPathOrderedFirstHitPrefix.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeGroupedLocalPieceHit.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeRawLocalFiniteCover.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeMiddleRectangleEndpointBallOverlaps.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeMiddleRectangleSidePieces.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OneEdgeOldComponentBookkeeping.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteStraightLineComplexOneEdgeComplementComponents.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePolygonalSetComplementComponents.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/OrdinaryDrawingImageFinitePolygonalSet.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlaneFaceDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/ConnectedPlanarEdgeBound.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/InducedSubdrawingBridge.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SimpleGraphComponentEdgeSumBound.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PlanarEdgeBound.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/LinearCrossingInequality.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FinitePowersetBernoulliFamilyMoment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CrossingLemma.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/GeometricArcDrawing.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementControlDiskData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementControlCenterDisks.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/GeometricArcCarrierEndpointOrInterior.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/GeometricArcCarrierCompact.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/TwoCirclesIntersectionsAtMostTwo.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CircularArcInteriorSphereBranch.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CircularArcEndpointSphereBranch.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementControlDisks.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementTubeChainData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementBoundaryPointData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementBoundaryPointDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/GeometricArcDrawingEdgeParametrization.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementBoundaryPointParametersExist.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementEdgeBoundaryEndpointData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementEdgeBoundaryEndpointDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementEndpointBoundaryParamOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementEndpointDeletedIntervals.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementIntersectionCenterEndpointParamOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementIntersectionDiskCutOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementIntersectionCutOpenBallIff.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementPerEdgeCutSequence.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementRetainedParameterIntervals.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualPieceSkeletonData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualPieceSkeleton.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPieceBasicData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualPieceSkeletonParameterBounds.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPieceBasicDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementRetainedIntervalVertexDiskAvoidance.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementRetainedIntervalCutAvoidance.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementRetainedIntervalCutCoverage.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementRetainedIntervalIntersectionDiskComplement.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPieceControlComplement.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualPieceData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPieceEndpointBoundaryAlternatives.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPieceVertexAttachment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPieceBoundaryFields.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPieceExactIntersectionGaps.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPieceIntersectionAttachment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementOutsideControlDisksDistinctEdgesDisjoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualIntervalPiecesPairwiseDisjoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualPieceDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualPieceTubeNeighborhoods.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementStraightResidualPieceSegment.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementStraightResidualPieceChainInTube.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualPieceEndpointParameterSeparation.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementSourceEndpointControlDiskNeighborhood.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementTargetEndpointControlDiskNeighborhood.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircleOutsideNearSupportingCoordinate.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularResidualPieceCircleData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularSourceEndpointCenterOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularSourceRetainedPoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularSourceRetainedHalfspacePoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularTargetEndpointCenterOrder.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularTargetRetainedPoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularTargetRetainedHalfspacePoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularEndpointSupportingHalfspace.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularEndpointChordPair.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementResidualOriginalPieceClosedBallContactOnlyEndpoint.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularMiddleSubarcSafeInTube.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularMiddleSubarcFiniteSafeConvexCover.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCompactIntervalOpenCoverStrictSample.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularMiddleSubarcSampledBySafeCover.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CircleLineNoThreePoints.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CircularOrderedSamplesBasicChordControls.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CircularOrderedSamplesNonadjacentChordInteriors.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalArcFromCircularOrderedSamples.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularResidualPieceChainInTube.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularSourceEndpointChordControlFromHalfspace.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularSourceEndpointChordControl.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularTargetEndpointChordControlFromHalfspace.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCircularTargetEndpointChordControl.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementTubeChains.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementLocalDiskFillingData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementIntersectionDiskChains.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementVertexDiskSpokes.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementLocalDiskFillings.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementEdgeAssemblyData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementLocalPieceLists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementEdgeAssemblies.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementOrdinaryDrawingFromAssemblies.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/CrossingInjectionIntoBranchPairs.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementCrossingNumberFromLocalSum.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PolygonalReplacementForGeometricArcs.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PointLineConsecutivePairGraphData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PointLineConsecutivePairLineFamilyData.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/FiniteRealAdjacentPairsExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PointLineConsecutivePairLineFamilyDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PointLineConsecutivePairGraphDataExists.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PointLineConsecutivePairStraightDrawing.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/PointLineConsecutivePairDrawing.lean` -/

/-! ### Upstream module `Util/IncidenceGeometry/SzemerediTrotter.lean` -/

/-! ### Upstream module `ErdosProblems/Erdos808.lean` -/

section
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/- Original license: Apache 2.0. Note: This file has been modified. -/
/-
This is a Lean formalization of a solution to Erdős Problem 808.
https://www.erdosproblems.com/forum/thread/808

Informal authors:
- Noga Alon
- Imre Ruzsa
- József Solymosi

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos808.md
-/
/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Boris Alexeev
-/

/-!
# Erdős Problem 808

Erdős Problem 808 asked for a very strong graph-restricted sum--product
estimate.  Alon, Ruzsa, and Solymosi disproved it.  This file formalizes the
literal negation of the conjecture by an explicit prime-block construction.
It also formalizes their complementary Szemerédi--Trotter lower bound for
arbitrary finite sets of distinct real labels.

The graph is represented on a finite vertex type together with an embedding
of that type in the ambient number system.  This is equivalent to putting a
simple graph on the finite image of the embedding, but avoids repeatedly
transporting a graph across a subtype equivalence.
-/

open _root_.Filter
noncomputable section

/-- The values of a symmetric operation along the unordered edges of `G`. -/
def edgeValues {V R : Type*} [Fintype V] [DecidableEq R]
    (op : V → V → R) (hop : ∀ u v, op u v = op v u)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset R :=
  G.edgeFinset.image (Sym2.lift ⟨op, hop⟩)

/-- Restricted sums along the edges of a finite graph. -/
def edgeSums {V R : Type*} [Fintype V] [DecidableEq R] [AddCommMagma R]
    (a : V → R) (G : SimpleGraph V) [DecidableRel G.Adj] : Finset R :=
  edgeValues (fun u v ↦ a u + a v) (fun u v ↦ add_comm (a u) (a v)) G

/-- Restricted products along the edges of a finite graph. -/
def edgeProducts {V R : Type*} [Fintype V] [DecidableEq R] [CommMagma R]
    (a : V → R) (G : SimpleGraph V) [DecidableRel G.Adj] : Finset R :=
  edgeValues (fun u v ↦ a u * a v) (fun u v ↦ mul_comm (a u) (a v)) G

lemma mem_edgeValues_iff {V R : Type*} [Fintype V] [DecidableEq R]
    (op : V → V → R) (hop : ∀ u v, op u v = op v u)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : R) :
    r ∈ edgeValues op hop G ↔
      ∃ u v, G.Adj u v ∧ r = op u v := by
  constructor
  · intro hr
    obtain ⟨e, he, her⟩ := Finset.mem_image.mp hr
    induction e using Sym2.inductionOn with
    | _ u v =>
        refine ⟨u, v, ?_, ?_⟩
        · simpa using he
        · simpa [Sym2.lift_mk] using her.symm
  · rintro ⟨u, v, huv, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨s(u, v), ?_, by simp [Sym2.lift_mk]⟩
    simpa

/-- The literal strong conjecture in Problem 808.  Exponentiation is real
exponentiation (`Real.rpow`), as required because `c` and `ε` are real. -/
def StrongErdos808 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (a : V ↪ ℕ)
      (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      (Fintype.card V : ℝ) ^ (1 + c) ≤ (G.edgeFinset.card : ℝ) →
      (Fintype.card V : ℝ) ^ (1 + c - ε) ≤
        max ((edgeSums a G).card : ℝ) ((edgeProducts a G).card : ℝ)

/-! ## The complementary Alon--Ruzsa--Solymosi lower bound -/

/-! ## The prime block and the sifted interval -/

/-- The `i`th prime in the block beginning at prime index `q²`. -/
def blockPrime (q : ℕ) (i : Fin q) : ℕ :=
  nth_prime (q ^ 2 + i)

lemma blockPrime_prime (q : ℕ) (i : Fin q) : (blockPrime q i).Prime := by
  exact Nat.prime_nth_prime _

lemma blockPrime_injective (q : ℕ) : Function.Injective (blockPrime q) := by
  intro i j hij
  apply Fin.ext
  exact Nat.add_left_cancel
    (Nat.nth_injective Nat.infinite_setOfPred_prime hij)

lemma sq_le_blockPrime (q : ℕ) (i : Fin q) : q ^ 2 ≤ blockPrime q i := by
  exact (Nat.le_add_right (q ^ 2) (i : ℕ)).trans
    ((Nat.le_add_right _ 2).trans (Nat.add_two_le_nth_prime _))

/-- A deliberately coarse polynomial upper bound for the selected primes.
The wide exponent keeps the later arithmetic completely elementary. -/
lemma blockPrime_le_seventh_eventually :
    ∀ᶠ q : ℕ in atTop, ∀ i : Fin q, blockPrime q i ≤ q ^ 7 := by
  obtain ⟨C, hC, hbound⟩ := nth_prime_asymp.isBigO.exists_pos
  obtain ⟨M : ℕ, hCM⟩ := exists_nat_ge C
  have hbound' := hbound.bound
  rw [eventually_atTop] at hbound'
  obtain ⟨N, hN⟩ := hbound'
  filter_upwards [eventually_ge_atTop (max (max N M) 2)] with q hq
  intro i
  let r : ℕ := q ^ 2 + i
  have hNq : N ≤ q :=
    (le_max_left N M).trans ((le_max_left (max N M) 2).trans hq)
  have hMq : M ≤ q :=
    (le_max_right N M).trans ((le_max_left (max N M) 2).trans hq)
  have hq2 : 2 ≤ q := (le_max_right (max N M) 2).trans hq
  have hNr : N ≤ r := by
    dsimp [r]
    nlinarith
  have hrq3 : r ≤ q ^ 3 := by
    dsimp [r]
    have hi : (i : ℕ) < q := i.isLt
    nlinarith
  have hrpos : (0 : ℝ) ≤ r := by positivity
  have hlog : Real.log (r : ℝ) ≤ r := Real.log_le_self hrpos
  have hb := hN r hNr
  have hpnnonneg : (0 : ℝ) ≤ nth_prime r := by positivity
  have hrlognonneg : (0 : ℝ) ≤ (r : ℝ) * Real.log r := by
    have : (1 : ℕ) ≤ r := by
      dsimp [r]
      nlinarith
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast this))
  simp only [Real.norm_eq_abs, abs_of_nonneg hpnnonneg,
    abs_of_nonneg hrlognonneg] at hb
  have hCq : C ≤ (q : ℝ) := hCM.trans (by exact_mod_cast hMq)
  have hb' : (nth_prime r : ℝ) ≤ q ^ 7 := by
    calc
      (nth_prime r : ℝ) ≤ C * (r : ℝ) * Real.log r := by
        simpa [mul_assoc] using hb
      _ ≤ (q : ℝ) * r * r := by gcongr
      _ ≤ (q : ℝ) * q ^ 3 * q ^ 3 := by
        gcongr <;> exact_mod_cast hrq3
      _ = (q : ℝ) ^ 7 := by ring
  exact_mod_cast hb'

/-- Positive integers at most `q¹⁵` which avoid every prime in the block. -/
def goodNumbers (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q ^ 15)).filter
    (fun u ↦ ∀ i : Fin q, ¬ blockPrime q i ∣ u)

@[simp] lemma mem_goodNumbers {q u : ℕ} :
    u ∈ goodNumbers q ↔
      1 ≤ u ∧ u ≤ q ^ 15 ∧ ∀ i : Fin q, ¬ blockPrime q i ∣ u := by
  simp [goodNumbers, and_assoc]

lemma goodNumbers_pos {q u : ℕ} (hu : u ∈ goodNumbers q) : 0 < u := by
  exact (mem_goodNumbers.mp hu).1

lemma goodNumbers_le {q u : ℕ} (hu : u ∈ goodNumbers q) : u ≤ q ^ 15 := by
  exact (mem_goodNumbers.mp hu).2.1

/-- Multiples of one selected prime in the ambient interval. -/
def blockMultiples (q : ℕ) (i : Fin q) : Finset ℕ :=
  (Finset.Icc 1 (q ^ 15)).filter (fun u ↦ blockPrime q i ∣ u)

/-- The complement of `goodNumbers` inside the ambient interval. -/
def badNumbers (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q ^ 15)).filter
    (fun u ↦ ¬ ∀ i : Fin q, ¬ blockPrime q i ∣ u)

lemma blockMultiples_card_le (q : ℕ) (i : Fin q) :
    (blockMultiples q i).card ≤ q ^ 13 := by
  have heq : blockMultiples q i =
      (Finset.Ioc 0 (q ^ 15)).filter (fun u ↦ blockPrime q i ∣ u) := by
    ext u
    simp only [blockMultiples, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc]
    omega
  rw [heq, Nat.Ioc_filter_dvd_card_eq_div]
  apply Nat.div_le_of_le_mul
  calc
    q ^ 15 = q ^ 13 * q ^ 2 := by ring
    _ ≤ q ^ 13 * blockPrime q i :=
      Nat.mul_le_mul_left _ (sq_le_blockPrime q i)
    _ = blockPrime q i * q ^ 13 := by ac_rfl

lemma badNumbers_subset_biUnion (q : ℕ) :
    badNumbers q ⊆
      (Finset.univ : Finset (Fin q)).biUnion (blockMultiples q) := by
  intro u hu
  rw [Finset.mem_biUnion]
  rw [badNumbers, Finset.mem_filter] at hu
  push Not at hu
  obtain ⟨i, hi⟩ := hu.2
  exact ⟨i, Finset.mem_univ _, by
    exact Finset.mem_filter.mpr ⟨hu.1, hi⟩⟩

lemma badNumbers_card_le (q : ℕ) : (badNumbers q).card ≤ q ^ 14 := by
  calc
    (badNumbers q).card ≤
        ((Finset.univ : Finset (Fin q)).biUnion (blockMultiples q)).card :=
      Finset.card_le_card (badNumbers_subset_biUnion q)
    _ ≤ ∑ i : Fin q, (blockMultiples q i).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin q, q ^ 13 :=
      Finset.sum_le_sum fun i _ ↦ blockMultiples_card_le q i
    _ = q ^ 14 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simpa using (pow_succ' q 13).symm

lemma goodNumbers_card_add_badNumbers_card (q : ℕ) :
    (goodNumbers q).card + (badNumbers q).card = q ^ 15 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 (q ^ 15))
    (p := fun u ↦ ∀ i : Fin q, ¬ blockPrime q i ∣ u)
  have hcard : (Finset.Icc 1 (q ^ 15)).card = q ^ 15 := by
    simp [Nat.card_Icc]
  simpa only [goodNumbers, badNumbers, hcard] using h

lemma goodNumbers_card_lower (q : ℕ) :
    q ^ 15 - q ^ 14 ≤ (goodNumbers q).card := by
  have hsum := goodNumbers_card_add_badNumbers_card q
  have hbad := badNumbers_card_le q
  omega

lemma goodNumbers_card_half {q : ℕ} (hq : 2 ≤ q) :
    q ^ 15 ≤ 2 * (goodNumbers q).card := by
  have hlower := goodNumbers_card_lower q
  have hpowers : 2 * q ^ 14 ≤ q ^ 15 := by
    calc
      2 * q ^ 14 ≤ q * q ^ 14 := Nat.mul_le_mul_right _ hq
      _ = q ^ 15 := by ring
  omega

lemma goodNumbers_card_upper (q : ℕ) :
    (goodNumbers q).card ≤ q ^ 15 := by
  exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])

/-! ## Vertices and their integer labels -/

/-- Sifted positive integers used as the first vertex coordinate. -/
abbrev Good (q : ℕ) := ↑(goodNumbers q)

/-- Ordered pairs of distinct block indices. -/
abbrev OrientedPair (q : ℕ) :=
  ↑((Finset.univ : Finset (Fin q)).offDiag)

/-- The vertices of the counterexample. -/
abbrev CounterVertex (q : ℕ) := Good q × OrientedPair q

/-- Product of all block primes except the one indexed by `i`. -/
def primeQuotient (q : ℕ) (i : Fin q) : ℕ :=
  ∏ k ∈ (Finset.univ : Finset (Fin q)).erase i, blockPrime q k

/-- Product of all block primes. -/
def primeProduct (q : ℕ) : ℕ :=
  ∏ k : Fin q, blockPrime q k

lemma blockPrime_mul_primeQuotient (q : ℕ) (i : Fin q) :
    blockPrime q i * primeQuotient q i = primeProduct q := by
  exact Finset.mul_prod_erase (Finset.univ : Finset (Fin q))
    (blockPrime q) (Finset.mem_univ i)

lemma primeQuotient_pos (q : ℕ) (i : Fin q) : 0 < primeQuotient q i := by
  exact Finset.prod_pos fun k _ ↦ (blockPrime_prime q k).pos

lemma blockPrime_dvd_primeQuotient {q : ℕ} {i k : Fin q} (hki : k ≠ i) :
    blockPrime q k ∣ primeQuotient q i := by
  exact Finset.dvd_prod_of_mem (blockPrime q) (by simp [hki])

lemma blockPrime_not_dvd_primeQuotient (q : ℕ) (i : Fin q) :
    ¬ blockPrime q i ∣ primeQuotient q i := by
  apply (blockPrime_prime q i).prime.not_dvd_finsetProd
  intro k hk hdvd
  have hik : i = k := (blockPrime_injective q)
    ((Nat.prime_dvd_prime_iff_eq (blockPrime_prime q i)
      (blockPrime_prime q k)).mp hdvd)
  exact (Finset.mem_erase.mp hk).1 hik.symm

/-- The label `u p_j (D / p_i)`, written without natural-number division. -/
def counterLabel (q : ℕ) (x : CounterVertex q) : ℕ :=
  x.1.1 * blockPrime q x.2.1.2 * primeQuotient q x.2.1.1

lemma oriented_ne (q : ℕ) (x : CounterVertex q) : x.2.1.1 ≠ x.2.1.2 := by
  exact (Finset.mem_offDiag.mp x.2.2).2.2

lemma index_prime_not_dvd_counterLabel (q : ℕ) (x : CounterVertex q) :
    ¬ blockPrime q x.2.1.1 ∣ counterLabel q x := by
  intro hdvd
  rcases (blockPrime_prime q x.2.1.1).dvd_mul.mp hdvd with hdvd | hdvd
  · rcases (blockPrime_prime q x.2.1.1).dvd_mul.mp hdvd with hu | hp
    · exact (mem_goodNumbers.mp x.1.2).2.2 x.2.1.1 hu
    · exact (oriented_ne q x)
        ((blockPrime_injective q)
          ((Nat.prime_dvd_prime_iff_eq (blockPrime_prime q x.2.1.1)
            (blockPrime_prime q x.2.1.2)).mp hp))
  · exact blockPrime_not_dvd_primeQuotient q x.2.1.1 hdvd

lemma blockPrime_dvd_counterLabel_of_ne (q : ℕ) (x : CounterVertex q)
    (k : Fin q) (hki : k ≠ x.2.1.1) :
    blockPrime q k ∣ counterLabel q x := by
  exact dvd_mul_of_dvd_right (blockPrime_dvd_primeQuotient hki)
    (x.1.1 * blockPrime q x.2.1.2)

lemma counterLabel_injective (q : ℕ) : Function.Injective (counterLabel q) := by
  intro x y hxy
  have hi : x.2.1.1 = y.2.1.1 := by
    by_contra hne
    have hdvd := blockPrime_dvd_counterLabel_of_ne q y x.2.1.1 hne
    rw [← hxy] at hdvd
    exact index_prime_not_dvd_counterLabel q x hdvd
  have hcore :
      x.1.1 * blockPrime q x.2.1.2 =
        y.1.1 * blockPrime q y.2.1.2 := by
    apply Nat.mul_right_cancel (m := primeQuotient q x.2.1.1)
      (primeQuotient_pos q x.2.1.1)
    simpa only [counterLabel, hi] using hxy
  have hjdvd : blockPrime q x.2.1.2 ∣
      y.1.1 * blockPrime q y.2.1.2 := by
    rw [← hcore]
    exact ⟨x.1.1, by ac_rfl⟩
  have hj : x.2.1.2 = y.2.1.2 := by
    rcases (blockPrime_prime q x.2.1.2).dvd_mul.mp hjdvd with hu | hp
    · exact False.elim ((mem_goodNumbers.mp y.1.2).2.2 x.2.1.2 hu)
    · exact (blockPrime_injective q)
        ((Nat.prime_dvd_prime_iff_eq (blockPrime_prime q x.2.1.2)
          (blockPrime_prime q y.2.1.2)).mp hp)
  have hu : x.1.1 = y.1.1 := by
    apply Nat.mul_right_cancel (m := blockPrime q x.2.1.2)
      (blockPrime_prime q x.2.1.2).pos
    simpa only [hj] using hcore
  apply Prod.ext
  · exact Subtype.ext hu
  · apply Subtype.ext
    exact Prod.ext hi hj

/-- The label embedding used in the statement of Problem 808. -/
def counterEmbedding (q : ℕ) : CounterVertex q ↪ ℕ :=
  ⟨counterLabel q, counterLabel_injective q⟩

lemma counterVertex_card (q : ℕ) :
    Fintype.card (CounterVertex q) =
      (goodNumbers q).card * (q * q - q) := by
  simp only [Fintype.card_prod, Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin]

lemma counterVertex_card_upper (q : ℕ) :
    Fintype.card (CounterVertex q) ≤ q ^ 17 := by
  rw [counterVertex_card]
  calc
    (goodNumbers q).card * (q * q - q) ≤ q ^ 15 * q ^ 2 := by
      apply Nat.mul_le_mul (goodNumbers_card_upper q)
      simp [pow_two]
    _ = q ^ 17 := by ring

lemma orderedPair_card_half {q : ℕ} (hq : 2 ≤ q) :
    q ^ 2 ≤ 2 * (q * q - q) := by
  have hlin : q ≤ 2 * (q - 1) := by omega
  have hfac : q * q - q = q * (q - 1) := by
    rw [Nat.mul_sub_left_distrib]
    simp
  calc
    q ^ 2 = q * q := by ring
    _ ≤ q * (2 * (q - 1)) := Nat.mul_le_mul_left q hlin
    _ = 2 * (q * q - q) := by rw [hfac]; ring

lemma counterVertex_card_quarter {q : ℕ} (hq : 2 ≤ q) :
    q ^ 17 ≤ 4 * Fintype.card (CounterVertex q) := by
  rw [counterVertex_card]
  calc
    q ^ 17 = q ^ 15 * q ^ 2 := by ring
    _ ≤ (2 * (goodNumbers q).card) * (2 * (q * q - q)) :=
      Nat.mul_le_mul (goodNumbers_card_half hq) (orderedPair_card_half hq)
    _ = 4 * ((goodNumbers q).card * (q * q - q)) := by ring

/-! ## The swap graph -/

/-- Two vertices are adjacent when their ordered prime indices are reversed. -/
def counterGraph (q : ℕ) : SimpleGraph (CounterVertex q) where
  Adj x y := x.2.1.1 = y.2.1.2 ∧ x.2.1.2 = y.2.1.1
  symm := ⟨by
      intro x y h
      exact ⟨h.2.symm, h.1.symm⟩⟩
  loopless := ⟨by
      intro x h
      exact oriented_ne q x h.1⟩

open Classical in
instance counterGraph_decidableAdj (q : ℕ) :
    DecidableRel (counterGraph q).Adj := fun _ _ ↦ inferInstance

@[simp] lemma counterGraph_adj {q : ℕ} {x y : CounterVertex q} :
    (counterGraph q).Adj x y ↔
      x.2.1.1 = y.2.1.2 ∧ x.2.1.2 = y.2.1.1 := Iff.rfl

/-- The unique neighbor of `x` with prescribed sifted coordinate `u`. -/
def swapNeighbor (q : ℕ) (x : CounterVertex q) (u : Good q) :
    CounterVertex q :=
  ⟨u, ⟨(x.2.1.2, x.2.1.1), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, (oriented_ne q x).symm⟩⟩⟩

lemma swapNeighbor_injective (q : ℕ) (x : CounterVertex q) :
    Function.Injective (swapNeighbor q x) := by
  intro u v huv
  exact congrArg Prod.fst huv

def swapNeighborEmbedding (q : ℕ) (x : CounterVertex q) :
    Good q ↪ CounterVertex q :=
  ⟨swapNeighbor q x, swapNeighbor_injective q x⟩

lemma neighborFinset_counterGraph (q : ℕ) (x : CounterVertex q) :
    (counterGraph q).neighborFinset x =
      (Finset.univ : Finset (Good q)).map (swapNeighborEmbedding q x) := by
  ext y
  constructor
  · intro hy
    have hadj : (counterGraph q).Adj x y := by simpa using hy
    apply Finset.mem_map.mpr
    refine ⟨y.1, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact Prod.ext hadj.2 hadj.1
  · intro hy
    obtain ⟨u, _hu, rfl⟩ := Finset.mem_map.mp hy
    apply ((counterGraph q).mem_neighborFinset x _).mpr
    exact ⟨rfl, rfl⟩

lemma counterGraph_degree (q : ℕ) (x : CounterVertex q) :
    (counterGraph q).degree x = (goodNumbers q).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_counterGraph, Finset.card_map]
  simp

lemma counterGraph_twice_edges (q : ℕ) :
    2 * (counterGraph q).edgeFinset.card =
      Fintype.card (CounterVertex q) * (goodNumbers q).card := by
  rw [← (counterGraph q).sum_degrees_eq_twice_card_edges]
  simp only [counterGraph_degree, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rfl

lemma counterGraph_many_edges {q : ℕ} (hq : 2 ≤ q) :
    q ^ 32 ≤ 16 * (counterGraph q).edgeFinset.card := by
  calc
    q ^ 32 = q ^ 17 * q ^ 15 := by ring
    _ ≤ (4 * Fintype.card (CounterVertex q)) *
        (2 * (goodNumbers q).card) :=
      Nat.mul_le_mul (counterVertex_card_quarter hq) (goodNumbers_card_half hq)
    _ = 8 * (Fintype.card (CounterVertex q) *
        (goodNumbers q).card) := by ring
    _ = 8 * (2 * (counterGraph q).edgeFinset.card) := by
      rw [counterGraph_twice_edges]
    _ = 16 * (counterGraph q).edgeFinset.card := by ring

/-! ## The two restricted image bounds -/

/-- Product of all block primes except `p_i` and `p_j`. -/
def primeRest (q : ℕ) (i j : Fin q) : ℕ :=
  ∏ k ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j,
    blockPrime q k

lemma primeRest_symm (q : ℕ) (i j : Fin q) :
    primeRest q i j = primeRest q j i := by
  unfold primeRest
  apply Finset.prod_congr
  · ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  · intro k _
    rfl

lemma primeQuotient_eq_mul_rest {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    primeQuotient q i = blockPrime q j * primeRest q i j := by
  symm
  exact Finset.mul_prod_erase
    ((Finset.univ : Finset (Fin q)).erase i) (blockPrime q)
    (by simp [hij.symm])

lemma counterLabel_mul_of_adj {q : ℕ} {x y : CounterVertex q}
    (hxy : (counterGraph q).Adj x y) :
    counterLabel q x * counterLabel q y =
      (x.1.1 * y.1.1) * primeProduct q ^ 2 := by
  have hxi := blockPrime_mul_primeQuotient q x.2.1.1
  have hxj := blockPrime_mul_primeQuotient q x.2.1.2
  rw [counterLabel, counterLabel, ← hxy.1, ← hxy.2]
  calc
    (x.1.1 * blockPrime q x.2.1.2 * primeQuotient q x.2.1.1) *
        (y.1.1 * blockPrime q x.2.1.1 * primeQuotient q x.2.1.2) =
      (x.1.1 * y.1.1) *
        (blockPrime q x.2.1.1 * primeQuotient q x.2.1.1) *
        (blockPrime q x.2.1.2 * primeQuotient q x.2.1.2) := by ring
    _ = (x.1.1 * y.1.1) * primeProduct q ^ 2 := by
      rw [hxi, hxj]
      ring

lemma counterLabel_add_of_adj {q : ℕ} {x y : CounterVertex q}
    (hxy : (counterGraph q).Adj x y) :
    counterLabel q x + counterLabel q y =
      primeRest q x.2.1.1 x.2.1.2 *
        (x.1.1 * blockPrime q x.2.1.2 ^ 2 +
          y.1.1 * blockPrime q x.2.1.1 ^ 2) := by
  have hne := oriented_ne q x
  have hQi := primeQuotient_eq_mul_rest (q := q) hne
  have hQj := primeQuotient_eq_mul_rest (q := q) hne.symm
  rw [counterLabel, counterLabel, ← hxy.1, ← hxy.2, hQi, hQj,
    ← primeRest_symm q x.2.1.1 x.2.1.2]
  ring

/-- A one-dimensional target containing every restricted product. -/
def productTargets (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q ^ 30)).image
    (fun t ↦ t * primeProduct q ^ 2)

lemma edgeProducts_subset_productTargets (q : ℕ) :
    edgeProducts (counterEmbedding q) (counterGraph q) ⊆ productTargets q := by
  intro r hr
  rw [edgeProducts, mem_edgeValues_iff] at hr
  obtain ⟨x, y, hxy, rfl⟩ := hr
  change counterLabel q x * counterLabel q y ∈ productTargets q
  rw [counterLabel_mul_of_adj hxy]
  apply Finset.mem_image.mpr
  refine ⟨x.1.1 * y.1.1, ?_, rfl⟩
  exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (goodNumbers_pos x.1.2)
    (goodNumbers_pos y.1.2), by
      calc
        x.1.1 * y.1.1 ≤ q ^ 15 * q ^ 15 :=
          Nat.mul_le_mul (goodNumbers_le x.1.2) (goodNumbers_le y.1.2)
        _ = q ^ 30 := by ring⟩

lemma productTargets_card_le (q : ℕ) :
    (productTargets q).card ≤ q ^ 30 := by
  calc
    (productTargets q).card ≤ (Finset.Icc 1 (q ^ 30)).card :=
      Finset.card_image_le
    _ ≤ q ^ 30 := by simp [Nat.card_Icc]

lemma counter_edgeProducts_card_le (q : ℕ) :
    (edgeProducts (counterEmbedding q) (counterGraph q)).card ≤ q ^ 30 :=
  (Finset.card_le_card (edgeProducts_subset_productTargets q)).trans
    (productTargets_card_le q)

/-- A target containing every restricted sum, indexed by its two omitted
primes and by its bounded numerator. -/
def sumTargets (q : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin q)).biUnion fun i ↦
    (Finset.univ : Finset (Fin q)).biUnion fun j ↦
      (Finset.Icc 1 (2 * q ^ 29)).image (fun t ↦ primeRest q i j * t)

lemma edgeSums_subset_sumTargets (q : ℕ)
    (hp : ∀ i : Fin q, blockPrime q i ≤ q ^ 7) :
    edgeSums (counterEmbedding q) (counterGraph q) ⊆ sumTargets q := by
  intro r hr
  rw [edgeSums, mem_edgeValues_iff] at hr
  obtain ⟨x, y, hxy, rfl⟩ := hr
  change counterLabel q x + counterLabel q y ∈ sumTargets q
  rw [counterLabel_add_of_adj hxy]
  rw [sumTargets, Finset.mem_biUnion]
  refine ⟨x.2.1.1, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨x.2.1.2, Finset.mem_univ _, ?_⟩
  apply Finset.mem_image.mpr
  let t := x.1.1 * blockPrime q x.2.1.2 ^ 2 +
    y.1.1 * blockPrime q x.2.1.1 ^ 2
  refine ⟨t, ?_, rfl⟩
  apply Finset.mem_Icc.mpr
  constructor
  · dsimp [t]
    have hxpos : 0 < x.1.1 := goodNumbers_pos x.1.2
    have hppos : 0 < blockPrime q x.2.1.2 :=
      (blockPrime_prime q x.2.1.2).pos
    have hpos : 0 < x.1.1 * blockPrime q x.2.1.2 ^ 2 := by
      exact Nat.mul_pos hxpos (pow_pos hppos 2)
    omega
  · dsimp [t]
    calc
      x.1.1 * blockPrime q x.2.1.2 ^ 2 +
          y.1.1 * blockPrime q x.2.1.1 ^ 2 ≤
        q ^ 15 * (q ^ 7) ^ 2 + q ^ 15 * (q ^ 7) ^ 2 :=
          Nat.add_le_add
            (Nat.mul_le_mul (goodNumbers_le x.1.2)
              (pow_le_pow_left' (hp x.2.1.2) 2))
            (Nat.mul_le_mul (goodNumbers_le y.1.2)
              (pow_le_pow_left' (hp x.2.1.1) 2))
      _ = 2 * q ^ 29 := by ring

lemma sumTargets_card_le (q : ℕ) :
    (sumTargets q).card ≤ 2 * q ^ 31 := by
  calc
    (sumTargets q).card ≤
        ∑ _i : Fin q, ∑ _j : Fin q,
          ((Finset.Icc 1 (2 * q ^ 29)).image
            (fun t ↦ primeRest q _i _j * t)).card := by
      exact Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le)
    _ ≤ ∑ _i : Fin q, ∑ _j : Fin q, 2 * q ^ 29 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Finset.card_image_le.trans (by simp [Nat.card_Icc])
    _ = 2 * q ^ 31 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hpow : q ^ 2 * q ^ 29 = q ^ 31 := by
        rw [← pow_add]
      calc
        q * (q * (2 * q ^ 29)) = 2 * (q ^ 2 * q ^ 29) := by ring
        _ = 2 * q ^ 31 := by rw [hpow]

lemma counter_edgeSums_card_le (q : ℕ)
    (hp : ∀ i : Fin q, blockPrime q i ≤ q ^ 7) :
    (edgeSums (counterEmbedding q) (counterGraph q)).card ≤ 2 * q ^ 31 :=
  (Finset.card_le_card (edgeSums_subset_sumTargets q hp)).trans
    (sumTargets_card_le q)

/-! ## Real-power comparisons and the disproof -/

/-- A fixed multiple of a smaller real power of a natural parameter is
eventually at most a larger power. -/
lemma eventually_const_mul_rpow_le_rpow_nat
    {C a b : ℝ} (_hC : 0 ≤ C) (hab : a < b) :
    ∀ᶠ q : ℕ in atTop, C * (q : ℝ) ^ a ≤ (q : ℝ) ^ b := by
  have htop : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop (eventually_ge_atTop C), eventually_ge_atTop (1 : ℕ)]
    with q hqC hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (zero_lt_one.trans_le hq)
  calc
    C * (q : ℝ) ^ a ≤ (q : ℝ) ^ (b - a) * (q : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hqC (Real.rpow_nonneg hqpos.le _)
    _ = (q : ℝ) ^ b := by
      rw [← Real.rpow_add hqpos]
      congr 1
      ring

lemma pow_rpow_eq_rpow_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (a : ℝ) :
    (x ^ n) ^ a = x ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast]
  exact (Real.rpow_mul hx (n : ℝ) a).symm

lemma counterGraph_edge_threshold_eventually :
    ∀ᶠ q : ℕ in atTop,
      (Fintype.card (CounterVertex q) : ℝ) ^ ((63 : ℝ) / 34) ≤
        ((counterGraph q).edgeFinset.card : ℝ) := by
  have habsorb : ∀ᶠ q : ℕ in atTop,
      16 * (q : ℝ) ^ ((63 : ℝ) / 2) ≤ (q : ℝ) ^ (32 : ℝ) :=
    eventually_const_mul_rpow_le_rpow_nat (by norm_num)
      (by norm_num : (63 : ℝ) / 2 < 32)
  filter_upwards [habsorb, eventually_ge_atTop 2] with q hab hq
  let n := Fintype.card (CounterVertex q)
  let m := (counterGraph q).edgeFinset.card
  have hn : (n : ℝ) ≤ (q : ℝ) ^ 17 := by
    exact_mod_cast counterVertex_card_upper q
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  have hqnonneg : (0 : ℝ) ≤ q := by positivity
  have hmono : (n : ℝ) ^ ((63 : ℝ) / 34) ≤
      ((q : ℝ) ^ 17) ^ ((63 : ℝ) / 34) :=
    Real.rpow_le_rpow hnnonneg hn (by norm_num)
  have hrexp : ((q : ℝ) ^ 17) ^ ((63 : ℝ) / 34) =
      (q : ℝ) ^ ((63 : ℝ) / 2) := by
    rw [pow_rpow_eq_rpow_mul _ hqnonneg]
    congr 1
    norm_num
  have hedgeNat := counterGraph_many_edges hq
  have hedge : ((q ^ 32 : ℕ) : ℝ) ≤ 16 * (m : ℝ) := by
    exact_mod_cast hedgeNat
  have hpowEq : (q : ℝ) ^ (32 : ℝ) = ((q ^ 32 : ℕ) : ℝ) := by
    norm_num [Real.rpow_natCast]
  have hqm : (q : ℝ) ^ ((63 : ℝ) / 2) ≤ (m : ℝ) := by
    linarith [hab, hedge]
  exact hmono.trans_eq hrexp |>.trans hqm

lemma counterGraph_output_small_eventually :
    ∀ᶠ q : ℕ in atTop,
      max ((edgeSums (counterEmbedding q) (counterGraph q)).card : ℝ)
          ((edgeProducts (counterEmbedding q) (counterGraph q)).card : ℝ) <
        (Fintype.card (CounterVertex q) : ℝ) ^ ((125 : ℝ) / 68) := by
  let b : ℝ := 125 / 68
  let scale : ℝ := (4 : ℝ) ^ b
  have hscale : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  have habsorb : ∀ᶠ q : ℕ in atTop,
      (3 * scale) * (q : ℝ) ^ (31 : ℝ) ≤
        (q : ℝ) ^ ((125 : ℝ) / 4) :=
    eventually_const_mul_rpow_le_rpow_nat
      (mul_nonneg (by norm_num) hscale.le)
      (by norm_num : (31 : ℝ) < 125 / 4)
  filter_upwards [habsorb, blockPrime_le_seventh_eventually,
    eventually_ge_atTop 2] with q hab hp hq
  let n := Fintype.card (CounterVertex q)
  have hsumNat := counter_edgeSums_card_le q hp
  have hprodNat := counter_edgeProducts_card_le q
  have hprodCoarse : (edgeProducts (counterEmbedding q)
      (counterGraph q)).card ≤ 2 * q ^ 31 := by
    calc
      (edgeProducts (counterEmbedding q) (counterGraph q)).card ≤ q ^ 30 :=
        hprodNat
      _ ≤ 2 * q ^ 31 := by
        have hpows : q ^ 30 ≤ q ^ 31 :=
          pow_le_pow_right' (by omega : 1 ≤ q) (by omega)
        omega
  have hout : max ((edgeSums (counterEmbedding q)
      (counterGraph q)).card : ℝ)
      ((edgeProducts (counterEmbedding q) (counterGraph q)).card : ℝ) ≤
      2 * (q : ℝ) ^ (31 : ℝ) := by
    have houtNat : max (edgeSums (counterEmbedding q)
        (counterGraph q)).card
        (edgeProducts (counterEmbedding q) (counterGraph q)).card ≤
        2 * q ^ 31 := max_le hsumNat hprodCoarse
    have houtCast :
        max ((edgeSums (counterEmbedding q) (counterGraph q)).card : ℝ)
          ((edgeProducts (counterEmbedding q) (counterGraph q)).card : ℝ) ≤
          ((2 * q ^ 31 : ℕ) : ℝ) := by
      exact_mod_cast houtNat
    calc
      max ((edgeSums (counterEmbedding q) (counterGraph q)).card : ℝ)
          ((edgeProducts (counterEmbedding q) (counterGraph q)).card : ℝ) ≤
          ((2 * q ^ 31 : ℕ) : ℝ) := houtCast
      _ = 2 * (q : ℝ) ^ (31 : ℝ) := by
        norm_num [Real.rpow_natCast]
  have hnNat := counterVertex_card_quarter hq
  have hn : (q : ℝ) ^ 17 ≤ 4 * (n : ℝ) := by
    exact_mod_cast hnNat
  have hqnonneg : (0 : ℝ) ≤ q := by positivity
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  have hbase : (q : ℝ) ^ ((125 : ℝ) / 4) ≤
      scale * (n : ℝ) ^ b := by
    calc
      (q : ℝ) ^ ((125 : ℝ) / 4) =
          ((q : ℝ) ^ 17) ^ b := by
        rw [pow_rpow_eq_rpow_mul _ hqnonneg]
        dsimp [b]
        congr 1
        norm_num
      _ ≤ (4 * (n : ℝ)) ^ b :=
        Real.rpow_le_rpow (by positivity) hn (by dsimp [b]; norm_num)
      _ = scale * (n : ℝ) ^ b := by
        rw [Real.mul_rpow (by norm_num) hnnonneg]
  have hscaled : scale * (3 * (q : ℝ) ^ (31 : ℝ)) ≤
      scale * (n : ℝ) ^ b := by
    calc
      scale * (3 * (q : ℝ) ^ (31 : ℝ)) =
          (3 * scale) * (q : ℝ) ^ (31 : ℝ) := by ring
      _ ≤ (q : ℝ) ^ ((125 : ℝ) / 4) := hab
      _ ≤ scale * (n : ℝ) ^ b := hbase
  have hqpowpos : 0 < (q : ℝ) ^ (31 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < q by omega)) _
  have hstrictScaled :
      scale * (2 * (q : ℝ) ^ (31 : ℝ)) <
        scale * (3 * (q : ℝ) ^ (31 : ℝ)) := by
    exact mul_lt_mul_of_pos_left (by linarith) hscale
  have hstrict : 2 * (q : ℝ) ^ (31 : ℝ) < (n : ℝ) ^ b :=
    lt_of_mul_lt_mul_left (hstrictScaled.trans_le hscaled) hscale.le
  exact hout.trans_lt (by simpa only [b, n] using hstrict)

/-- Alon--Ruzsa--Solymosi's construction refutes the literal strong
graph-restricted sum--product conjecture. -/
theorem erdos808_disproved : ¬ StrongErdos808 := by
  intro hstrong
  obtain ⟨n₀, hstrong⟩ := hstrong ((29 : ℝ) / 34) (by norm_num)
    ((1 : ℝ) / 68) (by norm_num)
  have hcounter : ∀ᶠ q : ℕ in atTop,
      (∀ i : Fin q, blockPrime q i ≤ q ^ 7) ∧
      (Fintype.card (CounterVertex q) : ℝ) ^ ((63 : ℝ) / 34) ≤
        ((counterGraph q).edgeFinset.card : ℝ) ∧
      max ((edgeSums (counterEmbedding q) (counterGraph q)).card : ℝ)
          ((edgeProducts (counterEmbedding q) (counterGraph q)).card : ℝ) <
        (Fintype.card (CounterVertex q) : ℝ) ^ ((125 : ℝ) / 68) ∧
      max (4 * n₀) 2 ≤ q := by
    filter_upwards [blockPrime_le_seventh_eventually,
      counterGraph_edge_threshold_eventually,
      counterGraph_output_small_eventually,
      eventually_ge_atTop (max (4 * n₀) 2)] with q hp hedge hout hq
    exact ⟨hp, hedge, hout, hq⟩
  obtain ⟨q, hp, hedge, hout, hq⟩ := hcounter.exists
  have hq2 : 2 ≤ q := (le_max_right (4 * n₀) 2).trans hq
  have hqlarge : 4 * n₀ ≤ q := (le_max_left (4 * n₀) 2).trans hq
  have hqpow : q ≤ q ^ 17 := le_self_pow (by omega) (by norm_num)
  have hnlarge : n₀ ≤ Fintype.card (CounterVertex q) := by
    have hv := counterVertex_card_quarter hq2
    omega
  have hclaimed := hstrong (CounterVertex q) (counterEmbedding q)
    (counterGraph q) hnlarge (by simpa only [show (1 : ℝ) + 29 / 34 = 63 / 34 by norm_num]
      using hedge)
  have hclaimed' :
      (Fintype.card (CounterVertex q) : ℝ) ^ ((125 : ℝ) / 68) ≤
        max ((edgeSums (counterEmbedding q) (counterGraph q)).card : ℝ)
          ((edgeProducts (counterEmbedding q) (counterGraph q)).card : ℝ) := by
    simpa only [show (1 : ℝ) + 29 / 34 - 1 / 68 = 125 / 68 by norm_num]
      using hclaimed
  exact (not_lt_of_ge hclaimed') hout

/-- The repository's conventional name for the resolution of Problem 808. -/
theorem erdos_808 : ¬ (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
  ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (a : V ↪ ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj],
    n₀ ≤ Fintype.card V →
    (Fintype.card V : ℝ) ^ (1 + c) ≤ (G.edgeFinset.card : ℝ) →
    (Fintype.card V : ℝ) ^ (1 + c - ε) ≤
      Max.max ((Erdos808.edgeSums a G).card : ℝ)
        ((Erdos808.edgeProducts a G).card : ℝ)) :=
  erdos808_disproved

end
end

#print axioms erdos_808
-- 'Erdos808.erdos_808' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos808
