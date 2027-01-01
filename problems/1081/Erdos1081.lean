import Mathlib

namespace Erdos1081

/-
# Erdős Problem 1081

Let $A(x)$ count the number of $n\leq x$ which are the sum of two squarefull numbers (a number $m$
is squarefull if $p\mid m$ implies $p^2\mid m$). Is it true that
\[A(x)\sim c\frac{x}{\sqrt{\log x}}\]
for some $c>0$?

The answer is **no**, as Odoni proved. `erdos_1081` proves it.

Formalised by `haoruilee` in `haoruilee/jsp-000898-lean` (`Solution.lean`); the 107 modules forming
its import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. The final theorem `erdos_1081` is upstream's `ambient_erdos_1081_pure_mathlib`. Some
Mathlib definitions, such as the real operations and integrals, which the module system hides
upstream, are made irreducible at the top. The lemma name `over` is quoted, because Mathlib uses it
as a keyword, four proofs have raised heartbeat limits, and upstream's own `erdos_1081` is renamed
`erdos_1081_upstream`. No mathematical content is changed.

Declarations that `erdos_1081` does not depend on have been removed.
-/
universe u

-- Lean's module system hides Mathlib's private definitions of the operations on `ℝ` from upstream's
-- files. This file is not a module, so they are made irreducible instead.
open private Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf from Mathlib.Basic.Real.Basic
attribute [local irreducible] Real.zero Real.one Real.add Real.neg Real.mul Real.inv'
  Real.lt Real.le Real.sup Real.inf
-- The same holds for these, which Mathlib declared irreducible before it used the module system.
attribute [local irreducible] nhds tprod finsum finprod tangentConeAt fderiv fderivWithin
  Asymptotics.IsBigO Asymptotics.IsBigOWith Asymptotics.IsLittleO Complex.exp NormedSpace.exp
  Polynomial.eval₂ LinearMap.det Module.rank Module.Basis.addHaar stdOrthonormalBasis
  Metric.hausdorffEDist StieltjesFunction.measure MeasureTheory.integral MeasureTheory.L1.integral
  MeasureTheory.lintegral MeasureTheory.toMeasurable MeasureTheory.condExp MeasureTheory.condLExp
  MeasureTheory.Measure.map MeasureTheory.Measure.pi MeasureTheory.Measure.prod
  MeasureTheory.Measure.rnDeriv MeasureTheory.Measure.singularPart
  ProbabilityTheory.Kernel.compProd ProbabilityTheory.Kernel.parallelComp

/-! ### Upstream module `JSP000898/Defs.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Definitions for Erdős Problem #1081 (`JSP-000898`)

Exact statement definitions matching `FormalConjectures/ErdosProblems/1081.lean`
and `FormalConjecturesForMathlib/Data/Nat/Full.lean`.
-/

open _root_.Nat in
/-- A natural number `n` is `k`-full (`k`-powerful) if for every prime factor `p` of `n`,
`p ^ k ∣ n`. -/
def _root_.Nat.Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

open _root_.Nat in
/-- A powerful (squarefull) number is a `2`-full natural number. -/
abbrev _root_.Nat.Powerful : ℕ → Prop := (2).Full

/-- `IsSumOfTwoSquarefull n`: `n = a + b` for positive squarefull numbers `a, b`. -/
def IsSumOfTwoSquarefull (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Powerful ∧ b.Powerful ∧ n = a + b

/-- `A(x)`: the number of integers `1 ≤ n ≤ x` which are the sum of two squarefull numbers. -/
noncomputable def A (x : ℝ) : ℕ :=
  {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ IsSumOfTwoSquarefull n}.ncard

/-- Any perfect square is powerful. -/
lemma powerful_sq (x : ℕ) : (x ^ 2).Powerful := by
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  have hqd : q ∣ x := hq.1.dvd_of_dvd_pow hq.2.1
  exact pow_dvd_pow_of_dvd hqd 2

/-- For any `p` and `y`, `p ^ 3 * y ^ 2` is powerful. -/
lemma powerful_cube_mul_sq (p y : ℕ) : (p ^ 3 * y ^ 2).Powerful := by
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  rcases hq.1.dvd_mul.mp hq.2.1 with hqp | hqy
  · have hqdiv : q ∣ p := hq.1.dvd_of_dvd_pow hqp
    have hq2 : q ^ 2 ∣ p ^ 2 := pow_dvd_pow_of_dvd hqdiv 2
    have hp23 : p ^ 2 ∣ p ^ 3 := ⟨p, by ring⟩
    exact dvd_mul_of_dvd_left (hq2.trans hp23) _
  · have hqdiv : q ∣ y := hq.1.dvd_of_dvd_pow hqy
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqdiv 2) _

/-- If `n = x^2 + p^3 * y^2` with `p ≥ 1`, `n` squarefree, `n > 1`, and `¬ p ∣ n`,
then `n` is a sum of two positive powerful numbers. -/
lemma isSumOfTwoSquarefull_of_sq_add_cube_sq {p n : ℕ} {x y : ℤ}
    (hp : 0 < p) (hn1 : 1 < n) (hsqf : Squarefree n) (hpnd : ¬ p ∣ n)
    (heq : (n : ℤ) = x ^ 2 + (p : ℤ) ^ 3 * y ^ 2) :
    IsSumOfTwoSquarefull n := by
  have hnat : n = x.natAbs ^ 2 + p ^ 3 * y.natAbs ^ 2 := by
    have h1 : (n : ℤ) = (x.natAbs ^ 2 + p ^ 3 * y.natAbs ^ 2 : ℕ) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact heq
    exact_mod_cast h1
  have hy0 : y.natAbs ≠ 0 := by
    intro hy
    rw [hy] at hnat
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hnat
    have hunit : IsUnit x.natAbs := hsqf x.natAbs ⟨1, by simpa [sq] using hnat⟩
    rw [Nat.isUnit_iff] at hunit
    rw [hunit] at hnat
    omega
  have hx0 : x.natAbs ≠ 0 := by
    intro hx
    rw [hx] at hnat
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hnat
    apply hpnd
    rw [hnat]
    exact dvd_mul_of_dvd_left ⟨p ^ 2, by ring⟩ _
  refine ⟨x.natAbs ^ 2, p ^ 3 * y.natAbs ^ 2, ?_, ?_, powerful_sq _, powerful_cube_mul_sq _ _, hnat⟩
  · positivity
  · positivity

end

/-! ### Upstream module `JSP000898/SignSum.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Discrete Fourier Sign-Sum Lemma in an Odd-Order Finite Abelian Group

This module proves `JSP000898.exists_sign_prod_eq_one`: for any finite abelian group `G` of odd
order, there exists `M : ℕ` (depending only on `G`) such that any finite family `g : ι → G` for
which every non-trivial character `χ : G →* ℂˣ` satisfies `χ (g i) ≠ 1` at least `M` times
admits signs `ε : ι → ℤ` (`ε i = 1 ∨ ε i = -1`) with `∏ i, (g i) ^ (ε i) = 1`.
-/

namespace JSP000898

open scoped Classical

private def signInt (b : Bool) : ℤ :=
  if b then 1 else -1

private lemma signInt_eq_one_or_neg_one (b : Bool) : signInt b = 1 ∨ signInt b = -1 := by
  cases b <;> simp [signInt]

private lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n :=
  HasEnoughRootsOfUnity.of_card_le (le_of_eq (Complex.card_rootsOfUnity n).symm)

private lemma norm_avg_add_inv_eq_abs_re {n : ℕ} [NeZero n] {z : ℂˣ}
    (hz : z ∈ rootsOfUnity n ℂ) :
    ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ = |(z : ℂ).re| := by
  have hconj : starRingEnd ℂ (z : ℂ) = ((z⁻¹ : ℂˣ) : ℂ) := Complex.conj_rootsOfUnity hz
  have havg : (((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2 = (((z : ℂ).re : ℝ) : ℂ) := by
    rw [← hconj]
    apply Complex.ext
    · simp
    · simp
  rw [havg, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_avg_add_inv_le_one {n : ℕ} [NeZero n] {z : ℂˣ}
    (hz : z ∈ rootsOfUnity n ℂ) :
    ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ ≤ 1 := by
  rw [norm_avg_add_inv_eq_abs_re hz]
  have hnorm : ‖(z : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity hz
  exact (Complex.abs_re_le_norm (z : ℂ)).trans hnorm.le

private lemma norm_avg_add_inv_lt_one_of_odd {n : ℕ} [NeZero n] (hodd : Odd n)
    {z : ℂˣ} (hz : z ∈ rootsOfUnity n ℂ) (hne : z ≠ 1) :
    ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ < 1 := by
  have hle : ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ ≤ 1 := norm_avg_add_inv_le_one hz
  refine lt_of_le_of_ne hle ?_
  rw [norm_avg_add_inv_eq_abs_re hz]
  intro habs
  have hnorm : ‖(z : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity hz
  have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 : Complex.normSq (z : ℂ) = ‖(z : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [hnorm, one_pow, Complex.normSq_apply] at h1
    nlinarith
  have hre_sq : (z : ℂ).re ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => x ^ 2) habs
    simpa [sq_abs] using this
  have him : (z : ℂ).im = 0 := by nlinarith
  rcases eq_or_eq_neg_of_abs_eq habs with hre1 | hre_neg1
  · apply hne
    apply Units.ext
    apply Complex.ext
    · simp [hre1]
    · simp [him]
  · have hval : (z : ℂ) = -1 := by
      apply Complex.ext
      · simp [hre_neg1]
      · simp [him]
    rw [_root_.mem_rootsOfUnity] at hz
    have hpow : ((z : ℂ)) ^ n = 1 := by
      have := congrArg (fun u : ℂˣ => (u : ℂ)) hz
      simpa [Units.val_pow_eq_pow_val] using this
    rw [hval, hodd.neg_one_pow] at hpow
    norm_num at hpow

private lemma exists_uniform_root_bound {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ z : ℂˣ, z ∈ rootsOfUnity n ℂ → z ≠ 1 →
        ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ ≤ r := by
  have : HasEnoughRootsOfUnity ℂ n := hasEnoughRootsOfUnity_complex n
  have : Fintype (rootsOfUnity n ℂ) := Fintype.ofFinite (rootsOfUnity n ℂ)
  let S : Finset (rootsOfUnity n ℂ) := Finset.univ.filter fun u => (u : ℂˣ) ≠ 1
  by_cases hS : S.Nonempty
  · let f : rootsOfUnity n ℂ → ℝ :=
      fun u => ‖((((u : ℂˣ) : ℂ) + ((((u : ℂˣ)⁻¹ : ℂˣ) : ℂ)))) / 2‖
    refine ⟨S.sup' hS f, ?_, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hS
      exact (norm_nonneg _).trans (Finset.le_sup' f hu)
    · rw [Finset.sup'_lt_iff]
      intro u hu
      have hne : (u : ℂˣ) ≠ 1 := (Finset.mem_filter.mp hu).2
      exact norm_avg_add_inv_lt_one_of_odd hodd u.2 hne
    · intro z hz hne
      have hmem : (⟨z, hz⟩ : rootsOfUnity n ℂ) ∈ S := by
        simp [S, hne]
      exact Finset.le_sup' f hmem
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro z hz hne
    exfalso
    exact hS ⟨⟨z, hz⟩, by simp [S, hne]⟩

private lemma sum_char_apply
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent G)] [Fintype (G →* ℂˣ)]
    (x : G) :
    ∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ) =
      if x = 1 then (Fintype.card (G →* ℂˣ) : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    simp
  · obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
    have hne : ((χ₀ x : ℂˣ) : ℂ) ≠ 1 := by
      intro h
      exact hχ₀ (Units.ext h)
    have hmul :
        ((χ₀ x : ℂˣ) : ℂ) * (∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ)) =
          ∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      calc
        ∑ χ : G →* ℂˣ, ((χ₀ x : ℂˣ) : ℂ) * ((χ x : ℂˣ) : ℂ)
            = ∑ χ : G →* ℂˣ, ((((χ₀ * χ) x : ℂˣ) : ℂ)) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              simp [MonoidHom.mul_apply, Units.val_mul]
        _ = ∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ) :=
              Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ (fun _ => rfl)
    have hsub :
        (((χ₀ x : ℂˣ) : ℂ) - 1) * (∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ)) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Discrete Fourier Sign-Sum Lemma in an odd-order finite abelian group:
There exists `M : ℕ` (depending only on `G`) such that for any finite family `g : ι → G`,
if every non-trivial character `χ : G →* ℂˣ` satisfies `χ (g i) ≠ 1` for at least `M` indices `i`,
then there exist signs `ε : ι → ℤ` (`ε i = 1 ∨ ε i = -1`) such that `∏ i, (g i) ^ (ε i) = 1`. -/
theorem exists_sign_prod_eq_one
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) :
    ∃ M : ℕ, ∀ {ι : Type*} [Fintype ι] (g : ι → G),
      (∀ χ : G →* ℂˣ, χ ≠ 1 → M ≤ (Finset.univ.filter fun i => χ (g i) ≠ 1).card) →
      ∃ ε : ι → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∏ i : ι, (g i) ^ (ε i) = 1 := by
  have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent G)
  have : Fintype (G →* ℂˣ) := Fintype.ofFinite (G →* ℂˣ)
  obtain ⟨r, hr0, hr1, hr_bound⟩ := exists_uniform_root_bound hodd
  have hcard_pos : (0 : ℝ) < (Fintype.card (G →* ℂˣ) : ℝ) := by
    have : Nonempty (G →* ℂˣ) := ⟨1⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨M, hM_lt⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (Fintype.card (G →* ℂˣ) : ℝ) by
    positivity) hr1
  have hM_bound : (Fintype.card (G →* ℂˣ) : ℝ) * r ^ M < 1 := by
    have hmul := mul_lt_mul_of_pos_left hM_lt hcard_pos
    rwa [mul_one_div_cancel hcard_pos.ne'] at hmul
  refine ⟨M, fun {ι} _ g hcount => ?_⟩
  by_contra hno
  have hno_bool : ∀ ε : ι → Bool, ∏ i : ι, (g i) ^ signInt (ε i) ≠ 1 := by
    intro ε hprod
    exact hno ⟨fun i => signInt (ε i), fun i => signInt_eq_one_or_neg_one (ε i), hprod⟩
  let term : (G →* ℂˣ) → ℂ :=
    fun χ => ∏ i : ι, (((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2
  have hsum_zero : ∑ χ : G →* ℂˣ, term χ = 0 := by
    have hexpand :
        ∀ χ : G →* ℂˣ,
          term χ =
            ∑ ε : ι → Bool,
              ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / (2 : ℂ) ^ Fintype.card ι := by
      intro χ
      have hfactor :
          ∀ i : ι,
            (((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2 =
              ∑ b : Bool, ((χ ((g i) ^ signInt b) : ℂˣ) : ℂ) / 2 := by
        intro i
        rw [Fintype.sum_bool, ← add_div]
        simp [signInt]
      calc
        term χ = ∏ i : ι, ∑ b : Bool, ((χ ((g i) ^ signInt b) : ℂˣ) : ℂ) / 2 := by
          refine Finset.prod_congr rfl fun i _ => hfactor i
        _ = ∑ ε : ι → Bool, ∏ i : ι, ((χ ((g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / 2 :=
          Fintype.prod_sum _
        _ = ∑ ε : ι → Bool,
              ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / (2 : ℂ) ^ Fintype.card ι := by
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
          congr 1
          exact (map_prod ((Units.coeHom ℂ).comp χ) _ _).symm
    calc
      ∑ χ : G →* ℂˣ, term χ
          = ∑ χ : G →* ℂˣ,
              ∑ ε : ι → Bool,
                ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / (2 : ℂ) ^ Fintype.card ι :=
            Finset.sum_congr rfl fun χ _ => hexpand χ
      _ = ∑ ε : ι → Bool,
            ∑ χ : G →* ℂˣ,
              ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / (2 : ℂ) ^ Fintype.card ι :=
            Finset.sum_comm
      _ = ∑ ε : ι → Bool,
            (∑ χ : G →* ℂˣ, ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ)) /
              (2 : ℂ) ^ Fintype.card ι := by
            refine Finset.sum_congr rfl fun ε _ => ?_
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun ε _ => ?_
            rw [sum_char_apply, ite_eq_right_iff.mpr (fun h => absurd h (hno_bool ε)), zero_div]
  have hterm_one : term 1 = 1 := by
    simp only [term, MonoidHom.one_apply, inv_one, Units.val_one]
    norm_num
  have hmem_root : ∀ (χ : G →* ℂˣ) (x : G), χ x ∈ rootsOfUnity (Fintype.card G) ℂ := by
    intro χ x
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]
  have hterm_bound : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖term χ‖ ≤ r ^ M := by
    intro χ hχ
    let T : Finset ι := Finset.univ.filter fun i => χ (g i) ≠ 1
    have hTM : M ≤ T.card := hcount χ hχ
    have hnorm_prod :
        ‖term χ‖ =
          (∏ i ∈ T, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖) *
            (∏ i ∈ Tᶜ, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖) := by
      simp only [term, norm_prod]
      exact (Finset.prod_mul_prod_compl T _).symm
    have hT_le :
        ∏ i ∈ T, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖ ≤ r ^ T.card := by
      calc
        ∏ i ∈ T, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖
            ≤ ∏ _i ∈ T, r := by
              refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i hi => ?_
              exact hr_bound (χ (g i)) (hmem_root χ (g i)) (Finset.mem_filter.mp hi).2
        _ = r ^ T.card := by rw [Finset.prod_const]
    have hTc_le :
        ∏ i ∈ Tᶜ, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖ ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      exact norm_avg_add_inv_le_one (hmem_root χ (g i))
    have hpow_le : r ^ T.card ≤ r ^ M := pow_le_pow_of_le_one hr0 hr1.le hTM
    rw [hnorm_prod]
    calc
      (∏ i ∈ T, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖) *
          (∏ i ∈ Tᶜ, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖)
          ≤ r ^ T.card * 1 :=
        mul_le_mul hT_le hTc_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hr0 _)
      _ = r ^ T.card := mul_one _
      _ ≤ r ^ M := hpow_le
  have hsum_split :
      term 1 + ∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, term χ = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    exact hsum_zero
  have hrest_eq : ∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, term χ = -1 := by
    rw [hterm_one] at hsum_split
    exact eq_neg_of_add_eq_zero_right hsum_split
  have hrest_norm : ‖∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, term χ‖ < 1 := by
    calc
      ‖∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, term χ‖
          ≤ ∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, ‖term χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, r ^ M := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            exact hterm_bound χ (Finset.ne_of_mem_erase hχ)
      _ = (((Finset.univ : Finset (G →* ℂˣ)).erase 1).card : ℝ) * r ^ M := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (G →* ℂˣ) : ℝ) * r ^ M := by
            gcongr
            exact_mod_cast (Finset.card_erase_le : ((Finset.univ : Finset (G →* ℂˣ)).erase 1).card ≤
              (Finset.univ : Finset (G →* ℂˣ)).card)
      _ < 1 := hM_bound
  rw [hrest_eq, norm_neg, norm_one] at hrest_norm
  exact lt_irrefl 1 hrest_norm

end JSP000898

end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

noncomputable section

-- APIs intended for uniform use over number fields

open NumberField IsDedekindDomain
namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e :=
  Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f :=
  Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'

/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩

end PPlace

namespace Place

variable (v : Place K)

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.Erdos1081.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

/-- Restrict along a field embedding. -/
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)

@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]

@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]

end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x

namespace Place

variable (v : Place K)

lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)

/-- Wrapped completion of K. -/
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv

def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }

instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl

instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : UniformSpace.Completion (WithAbs v.abv) ≃ᵢ v.Completion :=
    ⟨(AbsoluteValue.Completion.equiv v.abv).symm.toEquiv.trans v.completionEquiv.symm.toEquiv,
      Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩

instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩

lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)

section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)

include hf

omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)

/-- Extend a norm-preserving embedding to completion. -/
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp
    ((AbsoluteValue.Completion.equiv v.abv).toRingHom.comp v.completionEquiv.toRingHom)

lemma extend_isometry : Isometry (v.extend f hf) :=
  ((v.isometry_comp_withAbs f hf).completion_extension.comp
    (Isometry.of_dist_eq fun _ _ => rfl)).comp v.completionEquiv_isometry

@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)

@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0

end

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
end PPlace

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/Value.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped _root_.NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹

lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp, WithZero.log]

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _

lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]

lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl

end FinPlace

namespace PPlace

@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]

instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

namespace Place

variable (v : Place K)

@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..

lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩

lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)

lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)

lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)

lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open _root_.Filter

lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))

lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim

lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩

instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype

lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm

instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/Padic.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose

@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]

variable {p}

lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ

instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩

variable (v : PPlace K p)

lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm

lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm

instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]

variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)

instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩

instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _

lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional

lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)

lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy

lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)

/-- Extend a field embedding to a completion. -/
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose

@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x

variable (F) in
def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)

/-- A chosen embedding into an algebraic closure of ℚ_p. -/
def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val

@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property

@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding

lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ

lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]

end PPlace

namespace FinPlace

open scoped nonZeroDivisors

theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

end PPlace

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Infinite-place completions, orienting by a square root of -1

* Bridge `Place.inf` completions to Mathlib's `InfinitePlace` completions.
* Real normed-algebra structure, equivalences with ℝ or ℂ as appropriate.
* When `K` contains a square root of -1 (specified using `RootI`),
  `RootI.embedding` and `RootI.equiv` are oriented embeddings to ℂ.
-/

noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

open NumberField.InfinitePlace

variable (v : InfinitePlace K)

def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _ := rfl

lemma isometry_equivMathlib : Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl

def embedding : (Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom

lemma isometry_embedding : Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)

@[simp] lemma embedding_algebraMap (x : K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)

@[simp] lemma norm_embedding (x) : ‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x

variable {v}

def ringEquivReal (hv : v.IsReal) : (Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)

@[simp] lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _

lemma isometry_ringEquivReal (hv : v.IsReal) : Isometry (ringEquivReal hv) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)

def ringEquivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)

variable (v)

lemma exists_ofReal :
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩

instance : NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra := (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x := by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real]

@[simp] lemma embedding_algebraMap_real (r : ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r

variable {v}

def equivReal (hv : v.IsReal) : (Place.inf v).Completion ≃ₐ[ℝ] ℝ where
  __ := ringEquivReal hv
  commutes' x := Complex.ofReal_injective
    ((coe_ringEquivReal hv _).trans (embedding_algebraMap_real v x))

@[simp] lemma coe_equivReal (hv : v.IsReal) (x) :
    (equivReal hv x : ℂ) = embedding v x :=
  coe_ringEquivReal hv x

lemma isometry_equivReal (hv : v.IsReal) : Isometry (equivReal hv) :=
  isometry_ringEquivReal hv

@[simp] lemma norm_equivReal (hv : v.IsReal) (x) : ‖equivReal hv x‖ = ‖x‖ :=
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x

def equivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __ := ringEquivComplex hv
  commutes' := embedding_algebraMap_real v

lemma equivComplex_apply (hv : v.IsComplex) (x) :
    equivComplex hv x = embedding v x := rfl

@[simp] lemma norm_equivComplex (hv : v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _

variable (v)

lemma finrank : Module.finrank ℝ (Place.inf v).Completion = v.mult := by
  rw [InfinitePlace.mult]
  split
  · rename_i h; rw [(equivReal h).toLinearEquiv.finrank_eq, Module.finrank_self]
  · rename_i h
    rw [not_isReal_iff_isComplex] at h
    rw [(equivComplex h).toLinearEquiv.finrank_eq, Complex.finrank_real_complex]

instance : FiniteDimensional ℝ (Place.inf v).Completion :=
  FiniteDimensional.of_finrank_pos (by rw [finrank]; exact InfinitePlace.mult_pos)

lemma proper : ProperSpace (Place.inf v).Completion := inferInstance

end Place.Infinity

/-- A chosen square root of -1. -/
@[ext] structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1

namespace RootI
variable (i : RootI K) (v : InfinitePlace K)
section
omit i
end

end RootI

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/Approx.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

noncomputable section

open NumberField _root_.Function _root_.Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

instance (v : Place K) : ProperSpace v.Completion := by
  cases v with
  | inf w => exact Infinity.proper w
  | fin w =>
    have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    exact PPlace.proper (⟨w,rfl⟩ : PPlace K w.resPrime.val)

private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)

lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩

lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi

end Place

namespace FinPlace

lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le

/-- Approximate at every finite place. The targets are integral and the radii
are at least one at all but finitely many places. -/
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2

lemma approx_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : K, (∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v) ∧
      ∀ v ∉ s, v.abv x ≤ 1 := by
  let R v := if v ∈ s then ε v / 2 else 1
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · simpa [R,hv] using hε v hv
    · simp [R,hv]
  obtain ⟨x,hx⟩ := strong_approx (fun v => if v ∈ s then a v else 0)
    (by filter_upwards [hs'] with v hv; simp [hv])
    hR (by filter_upwards [hs'] with v hv; simp [R,hv])
  refine ⟨x, fun v hv => ?_, fun v hv => ?_⟩
  · exact lt_of_le_of_lt (by simpa [R,hv] using hx v) (half_lt_self (hε v hv))
  · simpa [R,hv] using hx v

lemma approx_integer_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion) (ha : ∀ v ∈ s, ‖a v‖ ≤ 1)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : 𝓞 K, ∀ v ∈ s, ‖algebraMap K _ (x:K) - a v‖ < ε v := by
  obtain ⟨x,hx,hx'⟩ := approx_set hs a (ε := fun v => min 1 (ε v))
    (fun v hv => lt_min zero_lt_one (hε v hv))
  have hi : IsIntegral ℤ x := by
    rw [isIntegral_iff]
    intro v
    by_cases hv : v ∈ s
    · have h := IsUltrametricDist.norm_add_le_max
        (algebraMap K v.place.Completion x - a v) (a v)
      rw [sub_add_cancel, Place.norm_algebraMap] at h
      exact h.trans (max_le ((hx v hv).le.trans (min_le_left _ _)) (ha v hv))
    · exact hx' v hv
  exact ⟨⟨x,hi⟩, fun v hv => (hx v hv).trans_le (min_le_right _ _)⟩

variable (v : FinPlace K)

lemma approx_integer (a : v.place.Completion) (ha : ‖a‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : 𝓞 K, ‖algebraMap K _ (x:K) - a‖ < ε := by
  obtain ⟨x,hx⟩ := approx_integer_set (Set.finite_singleton v) (Pi.single v a)
    (by simpa) (ε := fun _ => ε) (fun _ _ => hε)
  exact ⟨x, by simpa using hx v rfl⟩

lemma exists_abv_eq_norm (a : v.place.Completion) : ∃ x, v.abv x = ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨x,hx⟩ := v.place.denseRange_algebraMap.exists_dist_lt a (norm_pos_iff.mpr ha)
  rw [dist_comm, dist_eq_norm] at hx
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne
  rw [sub_add_cancel, Place.norm_algebraMap, max_eq_right hx.le] at e
  exact ⟨x,e⟩

lemma norm_eq_step {a : v.place.Completion} (ha : a ≠ 0) :
    ∃ n : ℤ, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  have hx0 : x ≠ 0 := v.abv.pos_iff.mp (by rw [hx]; exact norm_pos_iff.mpr ha)
  exact ⟨_, hx.symm.trans (v.abv_eq_step hx0)⟩

lemma norm_lt_step_iff (a : v.place.Completion) : ‖a‖ < v.step ↔ ‖a‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  rw [← hx, abv_lt_step_iff]

lemma exists_norm_eq_step_zpow (n : ℤ) : ∃ a : v.place.Completion, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow n
  exact ⟨algebraMap K _ x, by simpa⟩

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

-- Name with no local notation involving section variables.
abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

/-- Local radius of a fractional ideal: the maximum absolute value it attains. -/
def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := ite_eq_left rfl
  map_one' := by rw [ite_eq_right one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

end FinPlace

/-! ### Maps on completions -/

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {u : Place M} {v : Place K} {w : Place L}

lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]

lemma continuous_ringHom_ext {E : Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {f g : v.Completion →+* E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K _ x) = g (algebraMap K _ x)) : f = g :=
  DFunLike.coe_injective (v.denseRange_algebraMap.equalizer hf hg (funext h))

/-- Map on completions when one place extends another. -/
def map (i : K →+* L) (h : w.comap i = v) : v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp i) (by subst v; simp)

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  v.extend_apply _ _ _

lemma map_isometry (i : K →+* L) (h : w.comap i = v) : Isometry (map i h) :=
  v.extend_isometry _ _

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) :
    ‖map i h x‖ = ‖x‖ :=
  v.norm_extend ..

lemma continuous_map (i : K →+* L) (h : w.comap i = v) : Continuous (map i h) :=
  (map_isometry i h).continuous

@[simp] lemma map_id (v : Place K) :
    map (RingHom.id K) v.comap_id = RingHom.id _ :=
  continuous_ringHom_ext (continuous_map _ _) continuous_id (by simp)

lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  continuous_ringHom_ext (continuous_map _ _)
    ((continuous_map j h').comp (continuous_map i h)) (by simp)

lemma map_comp_apply (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) (x) :
    map (j.comp i) (comap_comp_eq h h') x = map j h' (map i h x) :=
  RingHom.congr_fun (map_comp i j h h') _

/-- Not an instance; scalar extension between compatible completions. -/
abbrev mapAlgebra (i : K →+* L) (h : w.comap i = v) :
    NormedAlgebra v.Completion w.Completion where
  toAlgebra := (map i h).toAlgebra
  norm_smul_le x y := by
    change ‖map i h x * y‖ ≤ _
    rw [norm_mul, norm_map]

lemma map_commutes_of_dense {F : Type*} [NormedField F] [CharZero F]
    [NormedAlgebra F v.Completion] [NormedAlgebra F w.Completion]
    (hd : DenseRange ((↑) : ℚ → F))
    (i : K →+* L) (h : w.comap i = v) (y : F) :
    map i h (algebraMap F _ y) = algebraMap F _ y := by
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast, map_ratCast, map_ratCast]

section
variable (K) [Algebra K L]

/-- Non-instance for a subfield acting. -/
abbrev subAlgebra (w : Place L) : Algebra K w.Completion :=
  Algebra.compHom _ (algebraMap K L)

end

lemma mapAlgebra_tower [Algebra K L] [Algebra K w.Completion]
    [IsScalarTower K L w.Completion] (h : w.comap (algebraMap K L) = v) :
    letI := mapAlgebra _ h
    IsScalarTower K v.Completion w.Completion := by
  let := mapAlgebra _ h
  exact IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (map_algebraMap _ h x).symm)

end Place

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Local/Basic.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Local fields: standard instances

Our valued fields are always normed fields (rank-one), avoiding ambiguity in the choice of
valuation. `integers` is the valuation subring of elements of norm at most one; in any
extension of normed fields the valuation rings are canonically algebras.

Conventions:

* **Open `OAI.NumberTheory.Transcendence.Arith.Local` to activate scoped instances**, e.g. automatic
  `IsScalarTower ℚ_[p] _ _`, `NontriviallyNormedField` and `ProperSpace` on intermediate
  fields (the latter for finite extensions), finite dimensionality over `ℚ_[p]` from
  `ProperSpace`.
* In `ℂ_[p]`, opening this namespace fixes Mathlib's diamond on `SMul ℚ`, taking
  the instance from the canonical `Algebra ℚ`. This is **not** defeq to the SMul instance
  from completion. Don't add a `UniformContinuousConstSMul ℚ (Qpbar p)` global instance
  (would enable a conflicting completion module). Also note Mathlib selects `Algebra ℤ`
  (resp. ℕ) on `ℂ_[p]` which agrees in SMul but not algebraMap by definitional equality
  with `Ring.toIntAlgebra` (resp. the analogous instance).
* Whenever a `ℤ_[p]`-algebra structure on a `ℚ_[p]`-algebra A is needed, prefer
  accepting `[Algebra ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]`. This avoids some
  instance diamonds. These are automatic for `Qpbar p`, `ℂ_[p]` and intermediate
  fields. For `Algebra ℤ_[p] (integers A)` these extra instances on A aren't needed.
* For `Algebra` diamonds on intermediate fields, see also
  `attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

/-- Ring of integers, determined just by the norm (no choice of valuation). -/
def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring

variable (p : ℕ) [Fact p.Prime]

/-! ### Field instances -/

scoped instance {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)

section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)

scoped instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩

scoped instance [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F

end IntermediateField

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

/-! ### The valuation ring and its topology -/

@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl

variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp

variable (K) in
theorem isOpen_integers : IsOpen (integers K : Set K) := by
  rw [coe_integers]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

instance [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)

/-! ### Algebras on valuation rings -/

/-! ### The p-adic integers -/

/-! ### Functoriality -/

end OAI.NumberTheory.Transcendence.Arith.Local

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Adele/Defs.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Adeles and ideles

Standard objects for a number field. We use a unified index `Place K` so that
we can use `RestrictedProduct` directly; both finite and infinite places run
through exactly once. Each completion has exactly the standard topology;
we work with our normalized norm, which extends the norm below.
`Adele` is defined directly as the usual restricted product (and differs in
implementation from Mathlib's `NumberField.AdeleRing`, which treats the
infinite places separately).
`Idele` is the restricted product, and equivalent as a topological group to
the units of the adeles, with Mathlib's unit topology.

Diagonals: `algebraMap` and `Idele.diag`. Single-place injections: `single`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open _root_.Filter _root_.Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Place

variable (v : Place K)

/-- Valuation ring at finite places; full field at infinity. -/
def subring : Subring v.Completion :=
  match v with
  | .fin w => (Local.integers (fin w).Completion).toSubring
  | .inf _ => ⊤

@[simp] lemma subring_inf (w : InfinitePlace K) : (inf w).subring = ⊤ := rfl

@[simp] lemma mem_subring_fin (w : FinPlace K) (x : (fin w).Completion) :
    x ∈ (fin w).subring ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma mem_subring (x : v.Completion) :
    x ∈ v.subring ↔ (¬v.IsInf → ‖x‖ ≤ 1) := by cases v <;> simp

lemma isOpen_subring : IsOpen (v.subring : Set v.Completion) := by
  cases v with
  | inf => exact isOpen_univ
  | fin => exact Local.isOpen_integers _

instance : Fact (∀ v : Place K, IsOpen (v.subring : Set v.Completion)) :=
  ⟨isOpen_subring⟩

lemma isCompact_subring (hv : ¬v.IsInf) : IsCompact (v.subring : Set v.Completion) := by
  cases v with
  | inf => simp at hv
  | fin w =>
    exact isCompact_iff_compactSpace.mpr
      (inferInstanceAs (CompactSpace (Local.integers (fin w).Completion)))

/-- Local units at finite places; full multiplicative group at infinity. -/
def subgroup : Subgroup v.Completionˣ :=
  v.subring.toSubmonoid.units

lemma mem_subgroup_subring (x : v.Completionˣ) :
    x ∈ v.subgroup ↔ (x : v.Completion) ∈ v.subring ∧
      ((x⁻¹ : v.Completionˣ) : v.Completion) ∈ v.subring := Iff.rfl

@[simp] lemma subgroup_inf (w : InfinitePlace K) : (inf w).subgroup = ⊤ := by
  ext; simp [mem_subgroup_subring]

@[simp] lemma mem_subgroup_fin (w : FinPlace K) (x : (fin w).Completionˣ) :
    x ∈ (fin w).subgroup ↔ ‖(x : (fin w).Completion)‖ = 1 := by
  rw [mem_subgroup_subring, mem_subring_fin, mem_subring_fin, Units.val_inv_eq_inv_val,
    norm_inv, inv_le_one₀ (norm_pos_iff.mpr x.ne_zero), le_antisymm_iff]

lemma mem_subgroup (x : v.Completionˣ) :
    x ∈ v.subgroup ↔ (¬v.IsInf → ‖(x : v.Completion)‖ = 1) := by cases v <;> simp

lemma isOpen_subgroup : IsOpen (v.subgroup : Set v.Completionˣ) :=
  (v.isOpen_subring.preimage Units.continuous_val).inter
    (v.isOpen_subring.preimage (Units.continuous_val.comp continuous_inv))

instance : Fact (∀ v : Place K, IsOpen (v.subgroup : Set v.Completionˣ)) :=
  ⟨isOpen_subgroup⟩

lemma isCompact_subgroup (hv : ¬v.IsInf) : IsCompact (v.subgroup : Set v.Completionˣ) := by
  have he : Units.val '' (v.subgroup : Set v.Completionˣ) = Metric.sphere 0 1 := by
    ext x
    rw [Metric.mem_sphere, _root_.dist_zero_right]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (v.mem_subgroup a).mp ha hv
    · intro hx
      have : x ≠ 0 := norm_pos_iff.mp (hx ▸ zero_lt_one)
      exact ⟨Units.mk0 x this, (v.mem_subgroup _).mpr fun _ => hx, rfl⟩
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff, he]
  exact isCompact_sphere _ _

end Place

variable (K) in
/-- Ring of adeles (all places). -/
abbrev Adele := Πʳ v : Place K, [v.Completion, v.subring]

variable (K) in
/-- Group of ideles (all places). -/
abbrev Idele := Πʳ v : Place K, [v.Completionˣ, v.subgroup]

namespace Adele

variable (v : Place K)

instance : LocallyCompactSpace (Adele K) :=
  RestrictedProduct.locallyCompactSpace_of_addGroup _
    (Place.eventually_not_isInf.mono fun v hv => v.isCompact_subring hv)

lemma ext {x y : Adele K} (h : ∀ v, x v = y v) : x = y :=
  RestrictedProduct.ext _ _ h

instance : Algebra K (Adele K) :=
  RingHom.toAlgebra
   { toFun := fun x => ⟨fun v => algebraMap _ _ x, by
       filter_upwards [Place.eventually_le_one x] with w hw
       exact (w.mem_subring _).mpr fun _ => by simpa using hw⟩
     map_zero' := ext fun v => map_zero (algebraMap K v.Completion)
     map_one' := ext fun v => map_one (algebraMap K v.Completion)
     map_mul' := fun x y => ext fun v => map_mul (algebraMap K v.Completion) x y
     map_add' := fun x y => ext fun v => map_add (algebraMap K v.Completion) x y }

@[simp] lemma algebraMap_apply (x : K) :
    algebraMap K (Adele K) x v = algebraMap K v.Completion x := rfl

def eval : Adele K →ₐ[K] v.Completion :=
  { RestrictedProduct.evalRingHom _ v with commutes' := algebraMap_apply v }

instance : Nontrivial (Adele K) :=
  let w : InfinitePlace K := Classical.ofNonempty
  (eval (.inf w)).toRingHom.domain_nontrivial

/-- Injection of the local field into the adeles, zero at all other places. -/
def single : v.Completion →+ Adele K where
  toFun := RestrictedProduct.single Place.subring v
  map_zero' := RestrictedProduct.single_zero _ _
  map_add' := RestrictedProduct.single_add _ _

@[simp] lemma single_same (x : v.Completion) : single v x v = x :=
  RestrictedProduct.single_eq_same _ _ _

variable {v} in
@[simp] lemma single_ne {w : Place K} (h : w ≠ v) (x : v.Completion) :
    single v x w = 0 := RestrictedProduct.single_eq_of_ne _ _ h

lemma mul_single (x : Adele K) (y : v.Completion) :
    x * single v y = single v (x v * y) :=
  (RestrictedProduct.mul_single _ _ _ _).symm

lemma eventually_mem (x : Adele K) : ∀ᶠ v in cofinite, x v ∈ v.subring := x.2

end Adele

namespace Idele

variable (v : Place K)

instance : LocallyCompactSpace (Idele K) :=
  RestrictedProduct.locallyCompactSpace_of_group _
    (Place.eventually_not_isInf.mono fun v hv => v.isCompact_subgroup hv)

lemma ext {x y : Idele K} (h : ∀ v, x v = y v) : x = y :=
  RestrictedProduct.ext _ _ h

def unitsEquiv : Idele K ≃* (Adele K)ˣ :=
  (RestrictedProduct.unitsEquiv Place.Completion (B := Place.subring (K := K))
    (𝓕 := cofinite)).symm

def toAdele : Idele K →* Adele K :=
  (Units.coeHom _).comp unitsEquiv.toMonoidHom

lemma toAdele_injective : Function.Injective (toAdele (K := K)) :=
  Units.val_injective.comp unitsEquiv.injective

def eval : Idele K →* v.Completionˣ :=
  RestrictedProduct.evalMonoidHom _ v

@[simp] lemma eval_apply (x : Idele K) : eval v x = x v := rfl

lemma continuous_eval : Continuous (eval v) := RestrictedProduct.continuous_eval v

/-- Principal ideles. -/
def diag : Kˣ →* Idele K :=
  unitsEquiv.symm.toMonoidHom.comp (Units.map (algebraMap _ _).toMonoidHom)

@[simp] lemma diag_apply_val (x : Kˣ) :
    (diag x v : v.Completion) = algebraMap K v.Completion (x : K) := rfl

@[simp] lemma toAdele_diag (x : Kˣ) :
    toAdele (diag x) = algebraMap K (Adele K) (x : K) := rfl

lemma diag_injective : Function.Injective (diag (K := K)) :=
  fun _ _ h => Units.ext ((algebraMap K (Adele K)).injective
    (congrArg toAdele h))

/-- Injection of the local multiplicative group into the ideles. -/
def single : v.Completionˣ →* Idele K where
  toFun := RestrictedProduct.mulSingle Place.subgroup v
  map_one' := RestrictedProduct.mulSingle_one _ _
  map_mul' := RestrictedProduct.mulSingle_mul Place.subgroup v

@[simp] lemma single_same (x : v.Completionˣ) : single v x v = x :=
  RestrictedProduct.mulSingle_eq_same (G := fun v : Place K => v.Completionˣ) Place.subgroup v x

variable {v} in
@[simp] lemma single_ne {w : Place K} (h : w ≠ v) (x : v.Completionˣ) :
    single v x w = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne (G :=
  fun v : Place K => v.Completionˣ) Place.subgroup x h

lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Idele K) (w : Place K) :
    (∏ i ∈ s, f i) w = ∏ i ∈ s, f i w :=
  map_prod (eval w) f s

@[simp] lemma pow_apply (x : Idele K) (n : ℕ) (w : Place K) : (x ^ n) w = x w ^ n := rfl
lemma eventually_mem (x : Idele K) : ∀ᶠ v in cofinite, x v ∈ v.subgroup := x.2

end Idele

/-! ### Topology -/

namespace RProd

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)}

open RestrictedProduct

lemma tendsto_iff (ha : ∀ i, IsOpen (A i))
    {α : Type*} {l : Filter α} {f : α → Πʳ i, [X i, A i]} {x : Πʳ i, [X i, A i]} :
    Tendsto f l (𝓝 x) ↔
      (∀ i, Tendsto (fun a => f a i) l (𝓝 (x i))) ∧
        ∃ S ∈ (cofinite : Filter ι), ∀ᶠ a in l, ∀ i ∈ S, f a i ∈ A i := by
  constructor
  · intro h
    refine ⟨fun i => ((continuous_eval i).tendsto x).comp h, {i | x i ∈ A i}, x.2, ?_⟩
    exact h ((isOpen_forall_imp_mem ha).mem_nhds (fun i h => h))
  · rintro ⟨hc, S, hs, hf⟩
    let T := S ∩ {i | x i ∈ A i}
    have ht : cofinite ≤ 𝓟 T := le_principal_iff.mpr (inter_mem hs x.2)
    let x' : Πʳ i, [X i, A i]_[𝓟 T] := ⟨x, fun _ hi => hi.2⟩
    let g (a : α) : Πʳ i, [X i, A i]_[𝓟 T] :=
      if h : ∀ i ∈ S, f a i ∈ A i then ⟨f a, fun i hi => h i hi.1⟩ else x'
    have he : inclusion X A ht ∘ g =ᶠ[l] f := by
      filter_upwards [hf] with a ha'
      dsimp only [Function.comp_apply, g]
      erw [dite_eq_left ha']
      rfl
    have hg : Tendsto g l (𝓝 x') := by
      rw [isEmbedding_coe_of_principal.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
      intro i
      exact (hc i).congr' (he.mono fun a e => DFunLike.congr_fun e.symm i)
    exact (((continuous_inclusion ht).tendsto x').comp hg).congr' he

lemma secondCountable [Countable ι] [∀ i, SecondCountableTopology (X i)]
    (ha : ∀ i, IsOpen (A i)) : SecondCountableTopology (Πʳ i, [X i, A i]) := by
  have h (s : Finset ι) : cofinite ≤ 𝓟 (s : Set ι)ᶜ := by simp
  let U (s : Finset ι) := Set.range (inclusion X A (h s))
  have (s : Finset ι) : SecondCountableTopology (U s) :=
    letI : SecondCountableTopology (Πʳ i, [X i, A i]_[𝓟 (s : Set ι)ᶜ]) :=
      isEmbedding_coe_of_principal.isInducing.secondCountableTopology
    (isEmbedding_inclusion_principal (h s)).toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun s => (isOpenEmbedding_inclusion_principal ha (h s)).isOpen_range)
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : {i | x i ∉ A i}.Finite := x.2
  refine Set.mem_iUnion.mpr ⟨hx.toFinset, exists_inclusion_eq_of_eventually _ _ _ (fun i hi => ?_)⟩
  exact of_not_not (fun he => hi (hx.mem_toFinset.mpr he))

end RProd

instance (v : Place K) : SecondCountableTopology v.Completionˣ :=
  Units.isOpenEmbedding_val.isEmbedding.isInducing.secondCountableTopology

namespace Adele

instance : SecondCountableTopology (Adele K) :=
  RProd.secondCountable Place.isOpen_subring

lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Adele K} {x : Adele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subring :=
  RProd.tendsto_iff Place.isOpen_subring

end Adele

namespace Idele

instance : SecondCountableTopology (Idele K) :=
  RProd.secondCountable Place.isOpen_subgroup

lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Idele K} {x : Idele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subgroup :=
  RProd.tendsto_iff Place.isOpen_subgroup

lemma continuous_of_eventually
    {X : Type*} [TopologicalSpace X] {f : X → Idele K}
    (hc : ∀ v, Continuous (fun x => f x v))
    (he : ∀ᶠ v in cofinite, ∀ x, f x v ∈ v.subgroup) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => tendsto_iff.mpr
    ⟨fun v => (hc v).tendsto x, _, he, .of_forall fun y _ hv => hv y⟩

lemma continuous_single (v : Place K) : Continuous (single v) := by
  refine continuous_of_eventually ?_ ?_
  · intro w
    rcases eq_or_ne w v with rfl | h
    · simp only [single_same]; exact continuous_id
    · simp only [single_ne h]; exact continuous_const
  · filter_upwards [eventually_cofinite_ne v] with w hw x
    simp [single_ne hw]

lemma continuous_toAdele : Continuous (toAdele (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨hc, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 x))
  exact Adele.tendsto_iff.mpr
    ⟨fun v => (Units.continuous_val.tendsto _).comp (hc v),
      S, hs, he.mono fun y hy v hv => (hy v hv).1⟩

end Idele

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/Relative.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Relative places, orders, local norms -/

noncomputable section

open NumberField _root_.Function _root_.Filter

namespace OAI.NumberTheory.Transcendence.Arith

variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

namespace FinPlace

def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)

end FinPlace

namespace Place

/-- Multiplicative group embedding into the completion. -/
def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom

@[simp] lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl

variable {i : K →+* L} {v : Place K} {w : Place L}

/-- Completion map on units. -/
def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom

end Place

namespace FinPlace
open Place
variable (v : FinPlace K)

/-- Normalized discrete valuation (positive for small elements). -/
def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose

lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec

lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]

@[simp] lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]

@[simp] lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]

def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul

lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩

def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose

@[simp] lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec

end FinPlace
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Places.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! Places over a set of primes. -/

end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/SUnit.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there.
-/

end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Adele/Ray.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Boxes, S-units and generation

Boxes are a basis; open subgroups of the ideles have full-level tails.
Single-place generation; generation away from any finite set, mod the diagonal.
Finite S-ideles plus the diagonal will also generate when S is large enough;
we define the clearing condition here and prove its existence separately by
the finiteness of the ideal class group.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open _root_.Filter _root_.Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace RProd

open RestrictedProduct

variable {ι : Type*} {X : ι → Type*} {A : (i : ι) → Set (X i)}

def pi (U : (i : ι) → Set (X i)) : Set (Πʳ i, [X i, A i]) := {x | ∀ i, x i ∈ U i}

variable [∀ i, TopologicalSpace (X i)] {U : (i : ι) → Set (X i)}
    {x : Πʳ i, [X i, A i]}

lemma mem_nhds_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, U i ∈ 𝓝 (x i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    pi U ∈ 𝓝 x := by
  obtain ⟨hc, S, hs, hx⟩ := (tendsto_iff ha).mp (tendsto_id (x := 𝓝 x))
  let T := S ∩ {i | A i ⊆ U i}
  have ht : Tᶜ.Finite := inter_mem hs he
  have hu : ∀ᶠ y in 𝓝 x, ∀ i ∈ Tᶜ, y i ∈ U i :=
    (eventually_all_finite ht).mpr fun i _ => hc i (hU i)
  filter_upwards [hx, hu] with y hy hu' i
  by_cases hi : i ∈ T
  · exact hi.2 (hy i hi.1)
  exact hu' i hi

lemma isOpen_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, IsOpen (U i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    IsOpen (pi U : Set (Πʳ i, [X i, A i])) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => mem_nhds_pi ha (fun i => (hU i).mem_nhds (hx i)) he

lemma exists_pi (ha : ∀ i, IsOpen (A i)) {s : Set (Πʳ i, [X i, A i])} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ i, U i ∈ 𝓝 (x i)) ∧ (∀ᶠ i in cofinite, U i = A i) ∧ pi U ⊆ s := by
  let S := {i | x i ∈ A i}
  let x' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨x, fun _ hi => hi⟩
  have h : cofinite ≤ 𝓟 S := le_principal_iff.mpr x.2
  have h' : inclusion X A h ⁻¹' s ∈ 𝓝 x' := (continuous_inclusion h).tendsto x' hs
  rw [isEmbedding_coe_of_principal.isInducing.nhds_eq_comap, nhds_pi, mem_comap] at h'
  obtain ⟨t, ht, hts⟩ := h'
  obtain ⟨I, hI, u, hu, hut⟩ := Filter.mem_pi.mp ht
  let U i := {y | (i ∈ S → y ∈ A i) ∧ (i ∈ I → y ∈ u i)}
  refine ⟨U, fun i => ?_, ?_, fun y hy => ?_⟩
  · change {y | i ∈ S → y ∈ A i} ∩ {y | i ∈ I → y ∈ u i} ∈ 𝓝 (x' i)
    refine inter_mem ?_ (mem_of_superset (hu i) (fun _ h' _ => h'))
    by_cases hi : i ∈ S
    · exact mem_of_superset ((ha i).mem_nhds hi) (fun _ ha' _ => ha')
    exact mem_of_superset univ_mem (fun _ _ hi' => (hi hi').elim)
  · have : Iᶜ ∈ cofinite := by simpa
    filter_upwards [le_principal_iff.mp h, this] with i hi hi'
    ext
    simp [U, hi, show i ∉ I from hi']
  · let y' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨y, fun i hi => (hy i).1 hi⟩
    exact @hts y' (hut fun i => (hy i).2)

lemma isCompact_pi (ha : ∀ i, IsOpen (A i)) (hU : ∀ i, IsCompact (U i))
    (he : ∀ᶠ i in cofinite, U i ⊆ A i) :
    IsCompact (pi U : Set (Πʳ i, [X i, A i])) := by
  have (i : ι) : CompactSpace (U i) := isCompact_iff_compactSpace.mp (hU i)
  let f (y : Π i, U i) : Πʳ i, [X i, A i] :=
    ⟨fun i => y i, he.mono fun i hi => hi (y i).2⟩
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (tendsto_iff ha).mpr
      ⟨fun i => (continuous_subtype_val.comp (continuous_apply i)).tendsto _,
        _, he, .of_forall fun y i hi => hi (y i).2⟩
  have hr : Set.range f = pi U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, rfl⟩ i; exact (y i).2
    exact fun y hy => ⟨fun i => ⟨y i, hy i⟩, rfl⟩
  exact hr ▸ isCompact_range hc

end RProd

namespace Adele

def pi (U : ∀ v : Place K, Set v.Completion) : Set (Adele K) := RProd.pi U

variable {U : ∀ v : Place K, Set v.Completion}

lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subring h he

lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subring : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subring h he

end Adele

namespace Idele

def pi (U : ∀ v : Place K, Set v.Completionˣ) : Set (Idele K) := RProd.pi U

variable {U : ∀ v : Place K, Set v.Completionˣ}

lemma exists_pi {x : Idele K} {s : Set (Idele K)} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ᶠ v in cofinite, U v = (v.subgroup : Set _)) ∧ pi U ⊆ s :=
  RProd.exists_pi Place.isOpen_subgroup hs

lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subgroup : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subgroup h he

lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subgroup : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subgroup h he

end Idele

namespace Idele

variable {v : Place K} {x : Idele K} {U : ∀ v : Place K, Subgroup v.Completionˣ}
    {H : Subgroup (Idele K)}

def box (V : ∀ v : Place K, Subgroup v.Completionˣ) : Subgroup (Idele K) where
  carrier := pi fun v => V v
  one_mem' := fun v => (V v).one_mem
  mul_mem' hx hy v := (V v).mul_mem (hx v) (hy v)
  inv_mem' hx v := (V v).inv_mem (hx v)

lemma mem_box : x ∈ box U ↔ ∀ v, x v ∈ U v := Iff.rfl

lemma single_mem_box {y : v.Completionˣ} : single v y ∈ box U ↔ y ∈ U v := by
  constructor
  · intro h; simpa using h v
  intro h w
  rcases eq_or_ne w v with rfl | hne
  · simpa
  simp [single_ne hne]

lemma isOpen_box (h : ∀ w, IsOpen (U w : Set w.Completionˣ)) (he : ∀ᶠ w in cofinite, w.subgroup ≤ U w) :
    IsOpen (box U : Set (Idele K)) := isOpen_pi h he

lemma prod_single_apply (s : Finset (Place K)) (x : ∀ v : Place K, v.Completionˣ)
    (w : Place K) :
    (∏ v ∈ s, single v (x v)) w = if w ∈ s then x w else 1 := by
  rw [prod_apply]
  split
  · rw [Finset.prod_eq_single_of_mem w ‹_› (by intro a _ h; simp [single_ne h.symm]),
      single_same]
  · apply Finset.prod_eq_one
    exact fun a ha => single_ne (by rintro rfl; contradiction) _

lemma hasProd_single (x : Idele K) : HasProd (fun w => single w (x w)) x := by
  change Tendsto _ atTop (𝓝 x)
  refine tendsto_iff.mpr ⟨fun w => ?_, _, x.2, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({w} : Finset (Place K))] with s hs
    rw [prod_single_apply, ite_eq_left (hs (by simp))]
  · exact .of_forall fun s w hw => by rw [prod_single_apply]; split; exact hw; simp

lemma hom_ext {G : Type*} [CommMonoid G] [TopologicalSpace G] [T2Space G]
    {f g : Idele K →* G} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w y, f (single w y) = g (single w y)) : f = g := by
  apply MonoidHom.ext
  intro x
  refine ((hasProd_single x).map f hf).unique ?_
  simpa only [Function.comp_def, h] using (hasProd_single x).map g hg

lemma eventually_single_le (hH : IsOpen (H : Set (Idele K))) :
    ∀ᶠ w in cofinite, w.subgroup ≤ H.comap (single w) := by
  obtain ⟨V, hV, he, hVH⟩ := exists_pi (hH.mem_nhds H.one_mem)
  filter_upwards [he] with w hw y hy
  apply hVH
  intro v
  rcases eq_or_ne v w with rfl | hne
  · rw [single_same, hw]
    exact hy
  rw [single_ne hne]
  exact mem_of_mem_nhds (hV v)

/-! ### Block coordinates -/

variable {S : Set (Place K)}

lemma mem_subgroup_ord {v : FinPlace K} {y : (Place.fin v).Completionˣ} :
    v.ord y = 0 ↔ y ∈ (Place.fin v).subgroup := by
  simp [FinPlace.ord_eq_iff]

/-! ### S-ideles -/

/-- Units away from S (at finite places). -/
def level (S : Set (Place K)) : Subgroup (Idele K) :=
  box fun w => if w ∈ S then ⊤ else w.subgroup

lemma mem_level : x ∈ level S ↔ ∀ v ∉ S, x v ∈ v.subgroup := by
  rw [level, mem_box]
  exact forall_congr' fun v => by split <;> simp [*]

lemma isOpen_level (S : Set (Place K)) : IsOpen (level S : Set (Idele K)) := by
  apply isOpen_box
  · intro w
    split
    · exact isOpen_univ
    · exact w.isOpen_subgroup
  · exact .of_forall fun w => by split <;> simp

lemma single_mem_level (y : v.Completionˣ) :
    single v y ∈ level S ↔ (v ∉ S → y ∈ v.subgroup) := by
  rw [level, single_mem_box]
  split <;> simp [*]

def clearsPow (S : Set (Place K)) (m : ℕ) : Prop :=
  ∀ x : Idele K, x ^ m ∈ level S ⊔ diag.range

section Extend

variable {m : ℕ} (h : clearsPow S m) {G : Type*} [CommGroup G] (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1)

def represents (S : Set (Place K)) (m : ℕ) (x : Idele K) (y : level S) : Prop :=
  x ^ m / (y : Idele K) ∈ diag.range

lemma clearsPow.represents (h : clearsPow S m) (x : Idele K) :
    ∃ y, represents S m x y := by
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup.mp (h x)
  refine ⟨⟨y, hy⟩, ?_⟩
  change x ^ m / y ∈ diag.range
  rwa [← e, mul_div_cancel_left]

def extendFun (h : clearsPow S m) (f : level S →* G) (x : Idele K) : G :=
  f (h.represents x).choose

include hf

lemma extendFun_eq {x : Idele K} {y : level S} (hy : represents S m x y) :
    extendFun h f x = f y := by
  let z := (h.represents x).choose
  change f z = f y
  have hz : represents S m x z := (h.represents x).choose_spec
  have hh : (z : Idele K) / y ∈ diag.range := by
    have he := diag.range.div_mem hy hz
    rwa [div_div_div_cancel_left] at he
  obtain ⟨a, ha⟩ := hh
  have ha' : diag a ∈ level S := ha ▸ (level S).div_mem z.2 y.2
  rw [← div_eq_one, ← map_div, show z / y = ⟨diag a, ha'⟩ from Subtype.ext ha.symm, hf]

/-- Extension of an m-th power to all ideles, trivial on principal ideles. -/
def extend (h : clearsPow S m) (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1) :
    Idele K →* G where
  toFun := extendFun h f
  map_one' := by
    have : represents S m 1 1 := by simp [represents]
    rw [extendFun_eq h f hf this, map_one]
  map_mul' x y := by
    obtain ⟨u, hu⟩ := h.represents x
    obtain ⟨v, hv⟩ := h.represents y
    rw [extendFun_eq h f hf hu, extendFun_eq h f hf hv, ← map_mul]
    apply extendFun_eq h f hf
    rw [represents, mul_pow, Subgroup.coe_mul, mul_div_mul_comm]
    exact diag.range.mul_mem hu hv

@[simp] lemma extend_apply (y : level S) : extend h f hf y = f y ^ m := by
  rw [← map_pow]
  exact extendFun_eq h f hf (by simp [represents])

lemma continuous_extend [TopologicalSpace G] [IsTopologicalGroup G] (hc : Continuous f) :
    Continuous (extend h f hf) := by
  apply continuous_of_continuousAt_one
  refine ContinuousWithinAt.continuousAt ?_ ((isOpen_level S).mem_nhds (level S).one_mem)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (level S).one_mem]
  exact ((hc.pow m).congr (fun y => (extend_apply h f hf y).symm)).continuousAt

end Extend

/-! ### Ray quotients -/

end Idele
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Adelic/Defs.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

-- Kept local; one may re-enable in client code.
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
attribute [local instance] primes_fact

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

/-- Completed algebraic closure; reduces to `ℂ`/`PadicComplex`.
As usual with Mathlib's completion, watch out for diamonds for `SMul ℚ` and
`Algebra ℤ`. E.g., `eval₂` with `Int.castRingHom` may work better than `aeval`
for integer coefficients. -/
abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]

section
variable (p : Option Nat.Primes)

instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance

instance : CharZero (closureAt p) := by cases p <;> infer_instance
instance : CharZero (completedAt p) := by cases p <;> infer_instance

instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance

end

/-- Embeddings into algebraic closures of completions of ℚ. -/
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

def abv : AbsoluteValue K ℝ := NumberField.place v.hom

def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩

section
variable (f : K →+* L) (w : Emb L)

@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl

end

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open _root_.Filter _root_.Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)

def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field

namespace Stage

variable {K}

instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd

instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩

instance : Preorder (Stage K) := Preorder.lift field

instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

/-- Averaging over all embeddings at a fixed rational place.

For each finite subextension we average over one lift of each of its embeddings.
Pass to an ultrafilter limit over finite subextensions, giving a mean on bounded
functions. Extend linearly without any requirements to all functions.
-/
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))

variable {K} {p : Option Nat.Primes}

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

/-- Contribution at the rational place p. -/
@[expose] def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

variable (K) in
/-- A linear functional summing local means whenever these are summable. -/
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/Product.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

noncomputable section

open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx

lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

end Place

open _root_.Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl

lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)

end

namespace Emb

attribute [local instance] primes_fact

/-- Place induced by an embedding. -/
def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place

@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)

@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)

lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim

variable {E : Type*} [Field E]

variable [CharZero E] [Algebra.IsAlgebraic ℚ E]

lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)

lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)

lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf

end Emb

namespace Place

lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v

lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm

lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh

lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)

lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm

lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (ite_eq_right h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl

lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one

end Place

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/RelativeLemmas.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Basic facts on places in extensions -/

noncomputable section

open NumberField _root_.Function _root_.Filter _root_.Topology
namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

/-- Fibre over a place. -/
abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}

instance (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩

lemma norm_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ := norm_map i h x

@[simp] lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)

lemma mapUnits_comp (h : w.comap i = v) (h' : u.comap j = w) (x : v.Completionˣ) :
    mapUnits (comap_comp_eq h h') x = mapUnits h' (mapUnits h x) :=
  Units.ext (map_comp_apply i j h h' x)

@[simp] lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)

end Place

namespace FinPlace

open Place

variable (v : FinPlace K)

lemma ord_inv (x : (fin v).Completionˣ) : v.ord x⁻¹ = -v.ord x :=
  map_inv v.ordHom x

lemma ord_nonneg_iff (x : (fin v).Completionˣ) :
    0 ≤ v.ord x ↔ ‖(x : (fin v).Completion)‖ ≤ 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).le_iff_le,
    neg_nonpos]

open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)

@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))

variable {v} {w : FinPlace L} {i : K →+* L}

lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)

omit [NumberField K] [NumberField L] in
lemma «over» (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h

omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩

omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal

end FinPlace

namespace Place

lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)

end Place

namespace FinPlace

abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}

open Place

variable (i : K →+* L) (v : FinPlace K)

def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, «over» w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩

instance : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩

end FinPlace

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Adele/Norm.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Functoriality of ideles

* `map` (extension): covariant, placewise.
* `normMap` (norm): contravariant, product over places above.
* Their functoriality, continuity, interaction with single-place
  elements; projection formula; action on level subgroups.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open _root_.Filter _root_.Topology NumberField
variable {K : Type*} [Field K] [NumberField K]

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
variable {v : Place K} {w : Place L}

namespace Place
variable {i : K →+* L}

lemma mapUnits_mem (h : w.comap i = v) (x : v.Completionˣ) :
    mapUnits h x ∈ w.subgroup ↔ x ∈ v.subgroup := by
  subst v
  rw [mem_subgroup, mem_subgroup, isInf_comap, norm_mapUnits]

end Place

namespace Idele

variable (i : K →+* L)

def map : Idele K →* Idele L :=
  RestrictedProduct.mapAlongMonoidHom (fun v : Place K => v.Completionˣ)
    (fun w : Place L => w.Completionˣ) (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.mapUnits rfl)
    (.of_forall fun _ _ => (Place.mapUnits_mem rfl _).mpr)

lemma map_apply (x : Idele K) (w : Place L) :
    map i x w = Place.mapUnits (i := i) rfl (x (w.comap i)) := rfl

variable {i} in
lemma map_apply_of (h : w.comap i = v) (x : Idele K) :
    map i x w = Place.mapUnits h (x v) := by subst v; rfl

@[simp] lemma map_diag (a : Kˣ) :
    map i (diag a) = diag (Units.map i.toMonoidHom a) :=
  ext fun w => Place.mapUnits_algebraUnits (i := i) (w := w) rfl a

@[simp] lemma map_id : map (RingHom.id K) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  apply ext
  intro v
  rw [map_apply_of v.comap_id, Place.mapUnits_id]
  rfl

lemma map_comp (j : L →+* M) : map (j.comp i) = (map j).comp (map i) := by
  apply MonoidHom.ext
  intro x
  apply ext
  intro u
  rw [map_apply_of (Place.comap_comp ..), MonoidHom.comp_apply, map_apply, map_apply]
  exact Place.mapUnits_comp rfl rfl _

lemma map_mem_level (S : Set (Place K)) (x : Idele K) :
    map i x ∈ level (Place.comap i ⁻¹' S) ↔ x ∈ level S := by
  simp only [mem_level, Set.mem_preimage, map_apply, Place.mapUnits_mem]
  symm
  exact (Place.comap_surjective i).forall

end Idele
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Adele/Ideal.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# The ideal and ideal class maps; compact representatives; discreteness

Ideals obtained from valuations. S-ideles generate mod the diagonal when
S kills the class group, thus for S sufficiently large. Also, away from
the class-group obstruction, we can use S-ideles for arbitrary S after
taking the classNumber-th power.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open _root_.Filter _root_.Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

open FractionalIdeal
lemma ideal_ext {I J : (FracIdeal K)ˣ} (h : ∀ v, count K v I.val = count K v J.val) :
    I = J := by
  apply Units.ext
  exact (finprod_heightOneSpectrum_factorization' K I.ne_zero).symm.trans
    (by simp_rw [h]; exact finprod_heightOneSpectrum_factorization' K J.ne_zero)

def idealFn (x : Idele K) : (FracIdeal K)ˣ :=
  Units.mk0 (∏ᶠ v : FinPlace K, (v.asIdeal : FracIdeal K) ^ v.ord (x (.fin v))) (by
    apply finprod_ne_zero
    intro v
    exact zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))

lemma count_idealFn (x : Idele K) (v : FinPlace K) :
    count K v (idealFn x).val = v.ord (x (.fin v)) :=
  count_finprod K v _ ((Place.eventually_iff_fin.mp x.2).mono fun _ hv => mem_subgroup_ord.mpr hv)

/-- Ideal from valuations. -/
def ideal : Idele K →* (FracIdeal K)ˣ where
  toFun := idealFn
  map_one' := ideal_ext (fun _ => by rw [count_idealFn, Units.val_one, count_one]; simp)
  map_mul' x y := ideal_ext (fun _ => by
    rw [count_idealFn, Units.val_mul,
      count_mul _ _ (idealFn x).ne_zero (idealFn y).ne_zero, count_idealFn, count_idealFn]; simp)

@[simp] lemma count_ideal (x : Idele K) (v : FinPlace K) :
    count K v (ideal x).val = v.ord (x (.fin v)) :=
  count_idealFn _ _

lemma ideal_surjective : Function.Surjective (ideal (K := K)) := by
  intro I
  choose u hu using fun v : FinPlace K => v.ord_surjective (count K v I.val)
  let y (w : Place K) : w.Completionˣ :=
    match w with
    | .fin v => u v
    | .inf _ => 1
  have he : ∀ᶠ w in cofinite, y w ∈ w.subgroup :=
    Place.eventually_iff_fin.mpr ((finite_factors I.val).mono fun v hv =>
      mem_subgroup_ord.mp ((hu v).trans hv))
  exact ⟨⟨y, he⟩, ideal_ext fun v => (count_ideal _ v).trans (hu v)⟩

@[simp] lemma ideal_diag (a : Kˣ) :
    ideal (diag a) = toPrincipalIdeal (𝓞 K) K a := by
  apply ideal_ext
  intro v
  rw [count_ideal, coe_toPrincipalIdeal]
  exact FinPlace.ord_algebraUnits _ _

lemma ideal_eq_one (x : Idele K) : ideal x = 1 ↔ x ∈ level ∅ := by
  rw [mem_level]
  constructor
  · intro h w _
    cases w with
    | fin v =>
      rw [← mem_subgroup_ord, ← count_ideal, h]
      exact count_one ..
    | inf => simp
  · intro h
    refine ideal_ext (fun v => ?_)
    rw [count_ideal, Units.val_one, count_one, mem_subgroup_ord]
    exact h _ (by simp)

def classMap : Idele K →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp ideal

lemma classMap_surjective : Function.Surjective (classMap (K := K)) := by
  refine ClassGroup.induction K (fun I => ?_)
  obtain ⟨x, rfl⟩ := ideal_surjective I
  exact ⟨x, rfl⟩

lemma classMap_eq_one (x : Idele K) :
    classMap x = 1 ↔ ideal x ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  rw [classMap, MonoidHom.comp_apply, ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff, mem_principal_ideals_iff]
  exact exists_congr fun _ => eq_comm

@[simp] lemma classMap_diag (a : Kˣ) : classMap (diag a) = 1 :=
  (classMap_eq_one _).mpr ⟨a, (ideal_diag a).symm⟩

lemma ker_classMap : (classMap (K := K)).ker = level ∅ ⊔ diag.range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := (classMap_eq_one x).mp hx
    have : ideal (x / diag a) = 1 := by rw [map_div, ideal_diag, ha, div_self']
    exact Subgroup.mem_sup.mpr ⟨_, (ideal_eq_one _).mp this, _, ⟨a, rfl⟩, div_mul_cancel ..⟩
  · refine sup_le (fun x hx => ?_) ?_
    · change classMap x = 1
      rw [classMap, MonoidHom.comp_apply, (ideal_eq_one x).mpr hx, map_one]
    rintro _ ⟨a, rfl⟩
    exact classMap_diag a

/-! ### Compact representatives modulo the diagonal and arbitrary open subgroups -/

/-- Ideles of absolute value one at every place. -/
def unitBall (K : Type*) [Field K] [NumberField K] : Set (Idele K) :=
  pi fun v => {y | ‖(y : v.Completion)‖ = 1}

variable (K) in
lemma isCompact_unitBall : IsCompact (unitBall K) := by
  apply isCompact_pi
  · intro v
    rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
    have : Units.val '' {y : v.Completionˣ | ‖(y : v.Completion)‖ = 1}
        = Metric.sphere 0 1 := by
      ext a
      rw [Metric.mem_sphere, _root_.dist_zero_right]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
        fun h => ⟨Units.mk0 a (norm_pos_iff.mp (by rw [h]; norm_num)), h, rfl⟩⟩
    rw [this]
    exact isCompact_sphere ..
  · exact .of_forall fun v y h => (v.mem_subgroup y).mpr fun _ => h

private def radial (x : Idele K) (t : ℝ) (v : Place K) : v.Completionˣ :=
  match v with
  | .inf w =>
    let u := Place.inf w
    Units.map (algebraMap ℝ u.Completion).toMonoidHom
      (Units.mk0 _ (Real.exp_ne_zero (t * Real.log ‖(x u : u.Completion)‖)))
  | .fin _ => 1

lemma exists_unitBall {x : Idele K} (hx : x ∈ level ∅) :
    ∃ y ∈ unitBall K, ∀ H : Subgroup (Idele K), IsOpen (H : Set (Idele K)) →
      x / y ∈ H := by
  have hm t v : radial x t v ∈ v.subgroup := by cases v <;> simp [radial]
  let f (t : ℝ) : Idele K := ⟨radial x t, .of_forall (hm t)⟩
  have hc : Continuous f := by
    refine continuous_of_eventually ?_ (.of_forall fun v t => hm t v)
    intro v
    change Continuous fun t => radial x t v
    cases v with
    | fin => exact continuous_const
    | inf w =>
      rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff]
      simp only [Function.comp_def, radial, Units.coe_map, Units.val_mk0,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      fun_prop
  have h0 : f 0 = 1 := by
    apply ext; intro v
    change radial x 0 v = 1
    cases v with
    | fin => rfl
    | inf => ext; simp [radial]
  refine ⟨x / f 1, fun v => ?_, fun H hH => ?_⟩
  · change ‖(x v / radial x 1 v : v.Completionˣ).val‖ = 1
    cases v with
    | fin w =>
      simpa [radial] using (mem_level.mp hx (.fin w) (by simp))
    | inf w =>
      have hp := norm_pos_iff.mpr (x (.inf w)).ne_zero
      simp [radial, norm_algebraMap', Real.exp_log hp, hp.ne']
  · rw [div_div_cancel]
    have he : f ⁻¹' (H : Set (Idele K)) = Set.univ :=
      (IsClopen.preimage ⟨H.isClosed_of_isOpen hH, hH⟩ hc).eq_univ
        ⟨0, by simp [h0]⟩
    exact Set.eq_univ_iff_forall.mp he 1

open scoped Pointwise in
variable (K) in
lemma compact_reps :
    ∃ s, IsCompact s ∧ ∀ x : Idele K, ∃ y ∈ s, ∀ H : Subgroup (Idele K),
      IsOpen (H : Set (Idele K)) → diag.range ≤ H → x / y ∈ H := by
  choose g hg using (classMap_surjective (K := K))
  refine ⟨Set.range g * unitBall K, (Set.finite_range _).isCompact.mul (isCompact_unitBall K),
    fun x => ?_⟩
  have : x / g (classMap x) ∈ classMap.ker := by
    change classMap _ = 1
    rw [map_div, hg, div_self']
  rw [ker_classMap] at this
  obtain ⟨u, hu, a, ha, e⟩ := Subgroup.mem_sup.mp this
  obtain ⟨y, hy, h⟩ := exists_unitBall hu
  exact ⟨_, Set.mul_mem_mul (Set.mem_range_self (classMap x)) hy, fun H hH hd => by
    rw [← div_div, ← e, mul_div_right_comm]
    exact H.mul_mem (h H hH) (hd ha)⟩

lemma finiteIndex {H : Subgroup (Idele K)} (hH : IsOpen (H : Set (Idele K)))
    (hd : diag.range ≤ H) : H.FiniteIndex := by
  have : DiscreteTopology (Idele K ⧸ H) := QuotientGroup.discreteTopology_iff.mpr hH
  obtain ⟨s, hc, hs⟩ := compact_reps K
  have : CompactSpace (Idele K ⧸ H) := by
    have he : QuotientGroup.mk '' s = (Set.univ : Set (Idele K ⧸ H)) := by
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
      obtain ⟨y, hy, hy'⟩ := hs x
      exact ⟨y, hy, (QuotientGroup.eq_iff_div_mem.mpr (hy' H hH hd)).symm⟩
    exact ⟨he ▸ hc.image QuotientGroup.continuous_mk⟩
  have : Finite (Idele K ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

end Idele

namespace Adele

variable (K) in
abbrev principal := (algebraMap K (Adele K)).range.toAddSubgroup

lemma trivial_of_small (a : K) (ha : ∀ v : Place K, v.abv a ≤ 1)
    (ha' : ∃ v : Place K, v.abv a < 1) : a = 0 := by
  by_contra hne
  obtain ⟨w, hw⟩ := ha'
  let f (v : Place K) := v.weight * Real.log (v.abv a)
  have hn v : f v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le
    (Real.log_nonpos (v.abv.nonneg _) (ha v))
  have hw' : f w < 0 := mul_neg_of_pos_of_neg w.weight_pos (Real.log_neg (w.abv.pos hne) hw)
  have hf : (Function.support f).Finite :=
    (Place.hasFiniteSupport_log a).subset (fun v hv h => hv (by simp [f, h]))
  have : ∑ᶠ v, f v < 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp)]
    exact Finset.sum_neg' (fun v _ => hn v) ⟨w, hf.mem_toFinset.mpr hw'.ne, hw'⟩
  exact this.ne (Place.product_formula a)

instance : DiscreteTopology (principal K) := by
  apply discreteTopology_of_isOpen_singleton_zero
  let U (v : Place K) := if v.IsInf then Metric.ball (0 : v.Completion) 1 else (v.subring : Set _)
  have ho : IsOpen (pi U) := by
    refine isOpen_pi (fun v => ?_) ?_
    · by_cases h : v.IsInf
      · simp [U, h]
      · simpa [U, h] using v.isOpen_subring
    · exact Place.eventually_not_isInf.mono fun v hv => by simp [U, hv]
  have he : Subtype.val ⁻¹' pi U = ({0} : Set (principal K)) := by
    apply Set.Subset.antisymm
    · rintro ⟨_, a, rfl⟩ hx
      have hv v : algebraMap K v.Completion a ∈ U v := hx v
      have : a = 0 := by
        apply trivial_of_small
        · intro v
          cases v with
          | fin w => simpa [U] using hv (.fin w)
          | inf w => exact le_of_lt (by simpa [U] using hv (.inf w))
        · let w : InfinitePlace K := Classical.ofNonempty
          exact ⟨.inf w, by simpa [U] using hv (.inf w)⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext (by simp [this]))
    · rw [Set.singleton_subset_iff]
      intro v
      change 0 ∈ U v
      cases v <;> simp [U]
  exact he ▸ ho.preimage continuous_subtype_val

end Adele

namespace Idele

instance : DiscreteTopology (diag (K := K)).range := by
  let f (x : (diag (K := K)).range) : Adele.principal K :=
    ⟨toAdele x, by obtain ⟨_, a, rfl⟩ := x; exact ⟨_, (toAdele_diag a).symm⟩⟩
  have hc : Continuous f := (continuous_toAdele.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (toAdele_injective (congrArg Subtype.val e))
  apply discreteTopology_of_isOpen_singleton_one
  rw [← Set.preimage_image_eq ({1} : Set (diag (K := K)).range) hi]
  exact (isOpen_discrete _).preimage hc

end Idele
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Basic.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

/-- The algebraic numbers, inside ℂ. Use `↥qbar` or just `qbar` as type. -/
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

-- Bridge for instance synthesis with the default ℚ-algebra instance (diamond
-- with the IntermediateField instance; defeq at default transparency).
instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
end OAI.NumberTheory.Transcendence

end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Galois.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

noncomputable section

open IntermediateField _root_.Filter
namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

/-- Absolute Galois group of the rationals, using `qbar`. -/
abbrev GQ := Gal(qbar/ℚ)

variable (K : IntermediateField ℚ ℂ)

/-- The algebraic part of a complex field. -/
def qPart : IntermediateField ℚ qbar := K.comap qbar.val

/-- Subgroup of the absolute Galois group fixing the algebraic numbers in `K`. -/
def GK : Subgroup GQ := (qPart K).fixingSubgroup

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K

/-- Inclusion into the algebraic numbers. -/
def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)

/-- Identification with the algebraic part. -/
def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm

instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance

end Finite

end OAI.NumberTheory.Transcendence

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/CFT/Char.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Characters

Characters valued in the algebraic numbers (`qbar`) with open kernel.
Used for reciprocity; range not required to be finite (automatic over compact
domains).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

/-- Character into `qbar` with open kernel. -/
structure Char (G : Type*) [Group G] [TopologicalSpace G] extends G →* qbar where
  isOpen_ker : IsOpen (toMonoidHom.ker : Set G)

namespace Char

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

lemma injective_toMonoidHom : Function.Injective (toMonoidHom (G := G)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : FunLike (Char G) G qbar where
  coe χ := χ.toMonoidHom
  coe_injective _ _ h := injective_toMonoidHom (DFunLike.coe_injective h)

instance : MonoidHomClass (Char G) G qbar where
  map_one χ := map_one χ.toMonoidHom
  map_mul χ := map_mul χ.toMonoidHom

variable (χ : Char G)

@[ext] lemma ext {χ ψ : Char G} (h : ∀ g, χ g = ψ g) : χ = ψ :=
  DFunLike.ext _ _ h

/-- Character valued in units. -/
def toUnits : G →* (↥qbar)ˣ := χ.toMonoidHom.toHomUnits

@[simp] lemma ne_zero (g : G) : χ g ≠ 0 := (χ.toUnits g).ne_zero

lemma mem_ker {g : G} : g ∈ χ.ker ↔ χ g = 1 := Iff.rfl

/-- Pull back a character along a continuous homomorphism. -/
def comp (f : H →* G) (hf : Continuous f) : Char H where
  toMonoidHom := χ.toMonoidHom.comp f
  isOpen_ker := χ.isOpen_ker.preimage hf

variable [IsTopologicalGroup G]

lemma locallyConstant_aux {M : Type*} [MulOneClass M] (χ : G →* M)
    (h : IsOpen (χ.ker : Set G)) : IsLocallyConstant χ := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨_, h.preimage (continuous_const (y := x⁻¹) |>.mul continuous_id), ?_, fun x' hx => ?_⟩
  · change x⁻¹ * x ∈ χ.ker
    simp
  · change χ (x⁻¹ * x') = 1 at hx
    calc χ x' = χ (x * (x⁻¹ * x')) := by simp
         _ = χ x := by rw [map_mul, hx, mul_one]

lemma locallyConstant : IsLocallyConstant χ :=
  locallyConstant_aux χ.toMonoidHom χ.isOpen_ker

lemma finite_range [CompactSpace G] : (Set.range χ).Finite := χ.locallyConstant.range_finite

instance : One (Char G) := ⟨⟨1, by simp⟩⟩

instance : Mul (Char G) :=
  ⟨fun χ ψ => ⟨χ.toMonoidHom * ψ.toMonoidHom, (χ.locallyConstant.mul ψ.locallyConstant) {1}⟩⟩

instance : Inv (Char G) :=
  ⟨fun χ => ⟨(invMonoidHom : qbar →* qbar).comp χ.toMonoidHom, χ.locallyConstant.inv {1}⟩⟩

omit [IsTopologicalGroup G] in
@[simp] lemma one_apply (g : G) : (1 : Char G) g = 1 := rfl
@[simp] lemma mul_apply (ψ : Char G) (g : G) : (χ * ψ) g = χ g * ψ g := rfl
@[simp] lemma inv_apply (g : G) : (χ⁻¹) g = (χ g)⁻¹ := rfl

instance : CommGroup (Char G) where
  mul_assoc _ _ _ := ext fun _ => mul_assoc ..
  one_mul _ := ext fun _ => one_mul _
  mul_one _ := ext fun _ => mul_one _
  inv_mul_cancel χ := ext fun g => inv_mul_cancel₀ (χ.ne_zero g)
  mul_comm _ _ := ext fun _ => mul_comm ..

/-- Evaluation at an element as a homomorphism on character group. -/
def eval (g : G) : Char G →* qbar where
  toFun χ := χ g
  map_one' := one_apply g
  map_mul' χ ψ := χ.mul_apply ψ g

@[simp] lemma div_apply (ψ : Char G) (g : G) : (χ / ψ) g = χ g / ψ g := map_div (eval g) ..
@[simp] lemma pow_apply (n : ℕ) (g : G) : (χ ^ n) g = χ g ^ n := map_pow (eval g) ..
@[simp] lemma zpow_apply (n : ℤ) (g : G) : (χ ^ n) g = χ g ^ n := map_zpow (eval g) ..

omit [IsTopologicalGroup G] in
lemma isCyclic_quotient (h : χ.ker.FiniteIndex) : IsCyclic (G ⧸ χ.ker) := by
  apply isCyclic_of_injective_ringHom (QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl)
  rw [injective_iff_map_eq_one]
  rintro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  exact (QuotientGroup.eq_one_iff (N := χ.ker) g).mpr

lemma orderOf_eq (h : χ.ker.FiniteIndex) : orderOf χ = χ.ker.index := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    refine ext fun g => ?_
    rw [one_apply, pow_apply, ← map_pow]
    exact χ.ker.pow_index_mem g
  have := χ.isCyclic_quotient h
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  rw [Subgroup.index, ← hx]
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [χ.mem_ker, map_pow, ← pow_apply, pow_orderOf_eq_one, one_apply]

end Char

end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/CFT/Hecke.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Finite order Hecke characters

Characters of the idele class group with open kernel (in particular finite order),
valued in our fixed algebraic closure `qbar`.
Euler values use uniformizers (not inverse), at ramified places set to zero.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open _root_.Filter _root_.Topology NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Finite order Hecke character, in the language of ideles. -/
structure Hecke extends Char (Idele K) where
  principal : ∀ x, toChar (Idele.diag x) = 1

namespace Hecke

variable {K} (ψ : Hecke K)

lemma injective_toChar : Function.Injective (toChar (K := K)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : FunLike (Hecke K) (Idele K) qbar where
  coe ψ := ψ.toChar
  coe_injective _ _ h := injective_toChar (DFunLike.coe_injective h)

instance : MonoidHomClass (Hecke K) (Idele K) qbar where
  map_one ψ := map_one ψ.toChar
  map_mul ψ := map_mul ψ.toChar

@[simp] lemma coe_toChar : (ψ.toChar : Idele K → qbar) = ψ := rfl

@[ext] lemma ext {ψ η : Hecke K} (h : ∀ x, ψ x = η x) : ψ = η := DFunLike.ext _ _ h

@[simp] lemma apply_diag (x : Kˣ) : ψ (Idele.diag x) = 1 := ψ.principal x

lemma locallyConstant : IsLocallyConstant ψ := ψ.toChar.locallyConstant

@[fun_prop] lemma continuous : Continuous ψ := ψ.locallyConstant.continuous

instance : One (Hecke K) := ⟨⟨1, by simp⟩⟩
instance : Mul (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar * η.toChar, by simp⟩⟩
instance : Inv (Hecke K) := ⟨fun ψ => ⟨ψ.toChar⁻¹, by simp⟩⟩
instance : Div (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar / η.toChar, by simp⟩⟩
instance : Pow (Hecke K) ℕ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
instance : Pow (Hecke K) ℤ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
instance : CommGroup (Hecke K) :=
  injective_toChar.commGroup toChar rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- `toChar` as a multiplicative homomorphism. -/
def toCharHom : Hecke K →* Char (Idele K) where
  toFun := toChar
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma orderOf_toChar : orderOf ψ.toChar = orderOf ψ :=
  orderOf_injective toCharHom injective_toChar _

@[simp] lemma one_apply (x : Idele K) : (1 : Hecke K) x = 1 := rfl
@[simp] lemma inv_apply (x : Idele K) : (ψ⁻¹) x = (ψ x)⁻¹ := rfl
@[simp] lemma pow_apply (n : ℕ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.pow_apply n x
/-- Local character. -/
def component (v : Place K) : Char v.Completionˣ :=
  ψ.toChar.comp (Idele.single v) (Idele.continuous_single v)

lemma component_apply (v : Place K) (x) : ψ.component v x = ψ (Idele.single v x) := rfl

/-- Component map. -/
def componentHom (v : Place K) : Hecke K →* Char v.Completionˣ where
  toFun ψ := ψ.component v
  map_one' := Char.ext fun _ => rfl
  map_mul' _ _ := Char.ext fun _ => rfl

section
variable (η : Hecke K) (v : Place K)
@[simp] lemma component_one : (1 : Hecke K).component v = 1 := map_one (componentHom v)
@[simp] lemma component_pow (n : ℕ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_pow (componentHom v) ..
end

/-- Value at minus one at an archimedean place. -/
def parity (v : InfinitePlace K) : qbar := ψ.component (.inf v) (-1)

lemma parity_eq_or (v : InfinitePlace K) :
    ψ.parity v = 1 ∨ ψ.parity v = -1 := by
  rw [parity, ← mul_self_eq_one_iff, ← map_mul]
  simp

open Place

/-- Unramified at a finite place, i.e. trivial on local units. -/
def Unramified (v : FinPlace K) : Prop :=
  ∀ x ∈ (fin v).subgroup, ψ.component (fin v) x = 1

/-- Value on uniformizer when unramified; zero otherwise. -/
def euler (v : FinPlace K) : qbar :=
  if ψ.Unramified v then ψ.component (fin v) v.uniformizer else 0

section
variable {ψ} {v : FinPlace K}

lemma Unramified.euler_eq (h : ψ.Unramified v) :
    ψ.euler v = ψ.component (fin v) v.uniformizer := ite_eq_left h

@[simp] lemma unramified_one : (1 : Hecke K).Unramified v := by simp [Unramified]

@[simp] lemma euler_one : (1 : Hecke K).euler v = 1 := by simp [euler]

lemma Unramified.pow (h : ψ.Unramified v) (n : ℕ) : (ψ ^ n).Unramified v := by
  intro x hx; simp [h x hx]

lemma Unramified.euler_pow (h : ψ.Unramified v) (n : ℕ) :
    (ψ ^ n).euler v = ψ.euler v ^ n := by simp [euler, h, h.pow]

end

end Hecke
end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

/-! ### Upstream module `JSP000898/RingClassGroup.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Ring class group of `ℤ[p√(-p)]` for primes `p ≡ 3 (mod 8)`, `p ≥ 11`

For every prime `p` with `p % 8 = 3` and `11 ≤ p`, this module constructs:
* the imaginary quadratic field `K = ℚ(√(-p))`,
* the open subgroup `ringOpenSubgroup P ≤ Idele K` corresponding to the order `ℤ[p√(-p)]`,
* the finite abelian ring class group `RingClassGroup P` of odd cardinality,
* the split places `splitPlace₁`, `splitPlace₂` above `q ∈ Sp p`,
* the Hecke character lift `toHecke`,
* the norm-extraction theorem `isSumOfTwoSquarefull_of_sign_prod_eq_one`.
-/

noncomputable section

namespace JSP000898

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

/-! ### Good primes and the split-prime set `Sp` -/

/-- A prime `p` with `p % 8 = 3` and `11 ≤ p`. -/
structure GoodPrime where
  p : ℕ
  prime : p.Prime
  mod8 : p % 8 = 3
  ge11 : 11 ≤ p

/-- The set of odd primes `q ≠ p` that split in `ℚ(√(-p))`. -/
def Sp (p : ℕ) : Set ℕ :=
  {q | ∃ hq : q.Prime, q ≠ 2 ∧ q ≠ p ∧
    letI : Fact q.Prime := ⟨hq⟩
    legendreSym q (-(p : ℤ)) = 1}

namespace GoodPrime

lemma pos (P : GoodPrime) : 0 < P.p := P.prime.pos
lemma ne_zero (P : GoodPrime) : P.p ≠ 0 := P.prime.ne_zero
lemma odd (P : GoodPrime) : Odd P.p := ⟨P.p / 2, by have := P.mod8; omega⟩
lemma mod4 (P : GoodPrime) : P.p % 4 = 3 := by have := P.mod8; omega

/-- `(p + 1) / 4`, which is an odd natural number when `p ≡ 3 (mod 8)`. -/
def kVal (P : GoodPrime) : ℕ := (P.p + 1) / 4

lemma four_mul_kVal (P : GoodPrime) : 4 * P.kVal = P.p + 1 := by
  have := P.mod8
  unfold kVal
  omega

lemma kVal_odd (P : GoodPrime) : Odd P.kVal := by
  have := P.mod8
  refine ⟨P.kVal / 2, ?_⟩
  unfold kVal
  omega

end GoodPrime

/-! ### The imaginary quadratic field `K = ℚ(√(-p))` -/

/-- The defining polynomial `X^2 + p` over `ℚ`. -/
def quadPoly (P : GoodPrime) : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C (P.p : ℚ)

lemma quadPoly_monic (P : GoodPrime) : (quadPoly P).Monic := by
  unfold quadPoly
  have h1 : (Polynomial.X ^ 2 : Polynomial ℚ).Monic := Polynomial.monic_X_pow 2
  refine h1.add_of_left ?_
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_C_le.trans_lt (by decide)

lemma quadPoly_natDegree (P : GoodPrime) : (quadPoly P).natDegree = 2 := by
  unfold quadPoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

lemma quadPoly_ne_zero (P : GoodPrime) : quadPoly P ≠ 0 :=
  (quadPoly_monic P).ne_zero

lemma quadPoly_irreducible (P : GoodPrime) : Irreducible (quadPoly P) := by
  have hdeg2 : (quadPoly P).natDegree = 2 := quadPoly_natDegree P
  have hne0 : quadPoly P ≠ 0 := quadPoly_ne_zero P
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne0)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg2]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff]
      refine ⟨a.coeff 0, isUnit_iff_ne_zero.mpr (fun hc => ha0 ?_),
        (Polynomial.eq_C_of_natDegree_eq_zero ha).symm⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff]
        refine ⟨b.coeff 0, isUnit_iff_ne_zero.mpr (fun hc => hb0 ?_),
          (Polynomial.eq_C_of_natDegree_eq_zero hb).symm⟩
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        set r : ℚ := -(a.coeff 0) / a.coeff 1
        have har : a.eval r = 0 := by
          have haeq := Polynomial.eq_X_add_C_of_degree_le_one (p := a)
            (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; decide)
          rw [haeq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r]
          field_simp [hlc]
          ring
        have hqr : (quadPoly P).eval r = 0 := by
          rw [hab, Polynomial.eval_mul, har, zero_mul]
        simp only [quadPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hqr
        have hp : (0 : ℚ) < (P.p : ℚ) := Nat.cast_pos.mpr P.pos
        have hsq : (0 : ℚ) ≤ r ^ 2 := sq_nonneg r
        linarith

instance (P : GoodPrime) : Fact (Irreducible (quadPoly P)) :=
  ⟨quadPoly_irreducible P⟩

/-- The imaginary quadratic field `ℚ(√(-p))`. -/
abbrev QuadField (P : GoodPrime) : Type := AdjoinRoot (quadPoly P)

instance (P : GoodPrime) : Field (QuadField P) :=
  inferInstanceAs (Field (AdjoinRoot (quadPoly P)))

instance (P : GoodPrime) : CharZero (QuadField P) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (QuadField P)).injective

/-- The power basis `{1, √(-p)}` of `QuadField P` over `ℚ`. -/
def quadPowerBasis (P : GoodPrime) : PowerBasis ℚ (QuadField P) :=
  AdjoinRoot.powerBasis (quadPoly_ne_zero P)

lemma quadPowerBasis_dim (P : GoodPrime) : (quadPowerBasis P).dim = 2 := by
  simp [quadPowerBasis, AdjoinRoot.powerBasis_dim, quadPoly_natDegree]

instance (P : GoodPrime) : Module.Finite ℚ (QuadField P) :=
  (quadPowerBasis P).finite

instance (P : GoodPrime) : NumberField (QuadField P) :=
  NumberField.of_module_finite ℚ (QuadField P)

lemma finrank_quadField (P : GoodPrime) : Module.finrank ℚ (QuadField P) = 2 := by
  rw [(quadPowerBasis P).finrank, quadPowerBasis_dim]

/-- The distinguished square root `√(-p) ∈ QuadField P`. -/
def sqP (P : GoodPrime) : QuadField P := AdjoinRoot.root (quadPoly P)

@[simp] lemma sqP_sq (P : GoodPrime) : sqP P ^ 2 = -(P.p : QuadField P) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (quadPoly P)) (sqP P)
      (Polynomial.X ^ 2 + Polynomial.C (P.p : ℚ)) = 0 :=
    AdjoinRoot.eval₂_root (quadPoly P)
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [map_natCast] at h
  exact eq_neg_of_add_eq_zero_left h

lemma sqP_ne_zero (P : GoodPrime) : sqP P ≠ 0 := by
  intro h
  have hsq := sqP_sq P
  rw [h, zero_pow two_ne_zero] at hsq
  have hp : (P.p : QuadField P) ≠ 0 := Nat.cast_ne_zero.mpr P.ne_zero
  exact hp (neg_eq_zero.mp hsq.symm)

/-! ### Rational coordinates and Galois conjugation -/

def fin2Equiv (P : GoodPrime) : Fin (quadPowerBasis P).dim ≃ Fin 2 :=
  finCongr (quadPowerBasis_dim P)

/-- The `ℚ`-basis `{1, √(-p)}` of `QuadField P`. -/
def quadBasis (P : GoodPrime) : Module.Basis (Fin 2) ℚ (QuadField P) :=
  (quadPowerBasis P).basis.reindex (fin2Equiv P)

@[simp] lemma quadBasis_zero (P : GoodPrime) : quadBasis P 0 = 1 := by
  rw [quadBasis, Module.Basis.reindex_apply, (quadPowerBasis P).basis_eq_pow]
  have h0 : ((fin2Equiv P).symm 0 : ℕ) = 0 := rfl
  rw [h0, pow_zero]

@[simp] lemma quadBasis_one (P : GoodPrime) : quadBasis P 1 = sqP P := by
  rw [quadBasis, Module.Basis.reindex_apply, (quadPowerBasis P).basis_eq_pow]
  have h1 : ((fin2Equiv P).symm 1 : ℕ) = 1 := rfl
  rw [h1, pow_one]
  simp [quadPowerBasis, sqP]

/-- Real (rational) coordinate of `z = a + b √(-p)`. -/
def reQ {P : GoodPrime} : QuadField P →ₗ[ℚ] ℚ :=
  (quadBasis P).coord 0

/-- Imaginary (`√(-p)`) coordinate of `z = a + b √(-p)`. -/
def imQ {P : GoodPrime} : QuadField P →ₗ[ℚ] ℚ :=
  (quadBasis P).coord 1

lemma eq_reQ_add_imQ {P : GoodPrime} (z : QuadField P) :
    z = (reQ z : QuadField P) + (imQ z : QuadField P) * sqP P := by
  have h := ((quadBasis P).sum_repr z).symm
  rw [Fin.sum_univ_two] at h
  simp only [quadBasis_zero, quadBasis_one, Algebra.smul_def, mul_one] at h
  exact h

@[simp] lemma reQ_ratCast {P : GoodPrime} (a : ℚ) : reQ (a : QuadField P) = a := by
  have h : (a : QuadField P) = a • quadBasis P 0 := by simp [Algebra.smul_def]
  rw [h, map_smul, reQ, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

@[simp] lemma imQ_ratCast {P : GoodPrime} (a : ℚ) : imQ (a : QuadField P) = 0 := by
  have h : (a : QuadField P) = a • quadBasis P 0 := by simp [Algebra.smul_def]
  rw [h, map_smul, imQ, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

@[simp] lemma reQ_one {P : GoodPrime} : reQ (1 : QuadField P) = 1 := by
  simpa using reQ_ratCast (P := P) 1

@[simp] lemma reQ_sqP (P : GoodPrime) : reQ (sqP P) = 0 := by
  rw [← quadBasis_one P, reQ, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

@[simp] lemma imQ_sqP (P : GoodPrime) : imQ (sqP P) = 1 := by
  rw [← quadBasis_one P, imQ, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

lemma reQ_add_mul_sqP {P : GoodPrime} (a b : ℚ) :
    reQ ((a : QuadField P) + (b : QuadField P) * sqP P) = a := by
  have h : (b : QuadField P) * sqP P = b • sqP P := by simp [Algebra.smul_def]
  rw [map_add, reQ_ratCast, h, map_smul, reQ_sqP, smul_zero, add_zero]

lemma imQ_add_mul_sqP {P : GoodPrime} (a b : ℚ) :
    imQ ((a : QuadField P) + (b : QuadField P) * sqP P) = b := by
  have h : (b : QuadField P) * sqP P = b • sqP P := by simp [Algebra.smul_def]
  rw [map_add, imQ_ratCast, h, map_smul, imQ_sqP, smul_eq_mul, mul_one, zero_add]

lemma quadField_ext {P : GoodPrime} {x y : QuadField P}
    (hr : reQ x = reQ y) (hi : imQ x = imQ y) : x = y := by
  rw [eq_reQ_add_imQ x, eq_reQ_add_imQ y, hr, hi]

lemma reQ_mul {P : GoodPrime} (x y : QuadField P) :
    reQ (x * y) = reQ x * reQ y - (P.p : ℚ) * imQ x * imQ y := by
  conv_lhs => rw [eq_reQ_add_imQ x, eq_reQ_add_imQ y]
  have hmul :
      ((reQ x : QuadField P) + (imQ x : QuadField P) * sqP P) *
      ((reQ y : QuadField P) + (imQ y : QuadField P) * sqP P) =
      (((reQ x * reQ y - (P.p : ℚ) * imQ x * imQ y : ℚ) : QuadField P) +
        ((reQ x * imQ y + imQ x * reQ y : ℚ) : QuadField P) * sqP P) := by
    push_cast
    linear_combination (imQ x : QuadField P) * (imQ y : QuadField P) * sqP_sq P
  rw [hmul, reQ_add_mul_sqP]

lemma imQ_mul {P : GoodPrime} (x y : QuadField P) :
    imQ (x * y) = reQ x * imQ y + imQ x * reQ y := by
  conv_lhs => rw [eq_reQ_add_imQ x, eq_reQ_add_imQ y]
  have hmul :
      ((reQ x : QuadField P) + (imQ x : QuadField P) * sqP P) *
      ((reQ y : QuadField P) + (imQ y : QuadField P) * sqP P) =
      (((reQ x * reQ y - (P.p : ℚ) * imQ x * imQ y : ℚ) : QuadField P) +
        ((reQ x * imQ y + imQ x * reQ y : ℚ) : QuadField P) * sqP P) := by
    push_cast
    linear_combination (imQ x : QuadField P) * (imQ y : QuadField P) * sqP_sq P
  rw [hmul, imQ_add_mul_sqP]

/-- Galois conjugation `√(-p) ↦ -√(-p)` on `QuadField P`. -/
def conjHom (P : GoodPrime) : QuadField P →ₐ[ℚ] QuadField P :=
  AdjoinRoot.liftAlgHom (quadPoly P) (Algebra.ofId ℚ (QuadField P)) (-sqP P) (by
    simp [quadPoly, sqP_sq])

@[simp] lemma conjHom_sqP (P : GoodPrime) : conjHom P (sqP P) = -sqP P :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma conjHom_invol (P : GoodPrime) (z : QuadField P) : conjHom P (conjHom P z) = z := by
  rw [eq_reQ_add_imQ z]
  simp [map_add, map_mul, conjHom_sqP]

/-- Galois conjugation as a `ℚ`-algebra automorphism of `QuadField P`. -/
def conj (P : GoodPrime) : QuadField P ≃ₐ[ℚ] QuadField P :=
  AlgEquiv.ofAlgHom (conjHom P) (conjHom P)
    (AlgHom.ext (conjHom_invol P)) (AlgHom.ext (conjHom_invol P))

@[simp] lemma conj_sqP (P : GoodPrime) : conj P (sqP P) = -sqP P := conjHom_sqP P
@[simp] lemma conj_conj (P : GoodPrime) (z : QuadField P) : conj P (conj P z) = z :=
  conjHom_invol P z

@[simp] lemma reQ_conj {P : GoodPrime} (z : QuadField P) : reQ (conj P z) = reQ z := by
  conv_lhs => rw [eq_reQ_add_imQ z]
  have : conj P ((reQ z : QuadField P) + (imQ z : QuadField P) * sqP P) =
      (reQ z : QuadField P) + ((-imQ z : ℚ) : QuadField P) * sqP P := by
    simp [map_add, map_mul, conj_sqP]
  rw [this, reQ_add_mul_sqP]

@[simp] lemma imQ_conj {P : GoodPrime} (z : QuadField P) : imQ (conj P z) = -imQ z := by
  conv_lhs => rw [eq_reQ_add_imQ z]
  have : conj P ((reQ z : QuadField P) + (imQ z : QuadField P) * sqP P) =
      (reQ z : QuadField P) + ((-imQ z : ℚ) : QuadField P) * sqP P := by
    simp [map_add, map_mul, conj_sqP]
  rw [this, imQ_add_mul_sqP]

lemma add_conj {P : GoodPrime} (z : QuadField P) :
    z + conj P z = ((2 * reQ z : ℚ) : QuadField P) := by
  apply quadField_ext <;> simp [two_mul]

lemma mul_conj {P : GoodPrime} (z : QuadField P) :
    z * conj P z = ((reQ z ^ 2 + (P.p : ℚ) * imQ z ^ 2 : ℚ) : QuadField P) := by
  apply quadField_ext
  · rw [reQ_mul, reQ_conj, imQ_conj, reQ_ratCast]; ring
  · rw [imQ_mul, reQ_conj, imQ_conj, imQ_ratCast]; ring

lemma algebraNorm_quadField {P : GoodPrime} (z : QuadField P) :
    Algebra.norm ℚ z = reQ z ^ 2 + (P.p : ℚ) * imQ z ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (quadBasis P)]
  rw [Matrix.det_fin_two]
  have h00 : Algebra.leftMulMatrix (quadBasis P) z 0 0 = reQ z := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, reQ]
  have h10 : Algebra.leftMulMatrix (quadBasis P) z 1 0 = imQ z := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, imQ]
  have h01 : Algebra.leftMulMatrix (quadBasis P) z 0 1 = -(P.p : ℚ) * imQ z := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, quadBasis_one]
    change reQ (z * sqP P) = _
    rw [reQ_mul, reQ_sqP, imQ_sqP]
    ring
  have h11 : Algebra.leftMulMatrix (quadBasis P) z 1 1 = reQ z := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, quadBasis_one]
    change imQ (z * sqP P) = _
    rw [imQ_mul, reQ_sqP, imQ_sqP]
    ring
  rw [h00, h10, h01, h11]
  ring

/-! ### Ring of integers `𝓞 (QuadField P) = ℤ[(1 + √(-p)) / 2]` -/

/-- The generator `ω = (1 + √(-p)) / 2` of `𝓞 (QuadField P)`. -/
def omegaK (P : GoodPrime) : QuadField P :=
  ((1 / 2 : ℚ) : QuadField P) + ((1 / 2 : ℚ) : QuadField P) * sqP P

lemma omegaK_sq (P : GoodPrime) :
    omegaK P ^ 2 - omegaK P + (P.kVal : QuadField P) = 0 := by
  have hkK : (4 : QuadField P) * (P.kVal : QuadField P) = (P.p : QuadField P) + 1 := by
    exact_mod_cast P.four_mul_kVal
  unfold omegaK
  push_cast
  linear_combination (1 / 4 : QuadField P) * sqP_sq P + (1 / 4 : QuadField P) * hkK

lemma isIntegral_omegaK (P : GoodPrime) : IsIntegral ℤ (omegaK P) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (P.kVal : ℤ), ?_, ?_⟩
  · have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).Monic := by
      have hm : (Polynomial.X ^ 2 : Polynomial ℤ).Monic := Polynomial.monic_X_pow 2
      exact hm.sub_of_left (by simp)
    exact h1.add_of_left (by
      have hdeg : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).degree = 2 := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp
      rw [hdeg]
      exact Polynomial.degree_C_le.trans_lt (by decide))
  · simp [omegaK_sq]

/-- `ω = (1 + √(-p)) / 2` as an element of `𝓞 (QuadField P)`. -/
def omegaO (P : GoodPrime) : 𝓞 (QuadField P) := ⟨omegaK P, isIntegral_omegaK P⟩

@[simp] lemma coe_omegaO (P : GoodPrime) : (omegaO P : QuadField P) = omegaK P := rfl

lemma isIntegral_sqP (P : GoodPrime) : IsIntegral ℤ (sqP P) := by
  have h : sqP P = 2 * omegaK P - 1 := by
    unfold omegaK
    push_cast
    ring
  rw [h]
  exact ((isIntegral_intCast (R := ℤ) 2).mul (isIntegral_omegaK P)).sub isIntegral_one

/-- `√(-p)` as an element of `𝓞 (QuadField P)`. -/
def sqPO (P : GoodPrime) : 𝓞 (QuadField P) := ⟨sqP P, isIntegral_sqP P⟩

@[simp] lemma coe_sqPO (P : GoodPrime) : (sqPO P : QuadField P) = sqP P := rfl

lemma sqPO_sq (P : GoodPrime) : sqPO P ^ 2 = -(P.p : 𝓞 (QuadField P)) := by
  ext
  simp

lemma two_mul_omegaO (P : GoodPrime) : 2 * omegaO P = 1 + sqPO P := by
  ext
  change (2 : QuadField P) * omegaK P = 1 + sqP P
  unfold omegaK
  push_cast
  ring

private lemma isIntegral_ratCast_iff {P : GoodPrime} (q : ℚ) :
    IsIntegral ℤ (q : QuadField P) ↔ ∃ k : ℤ, (k : ℚ) = q := by
  constructor
  · intro h
    have hq : IsIntegral ℤ q := by
      rwa [show (q : QuadField P) = algebraMap ℚ (QuadField P) q from rfl,
        isIntegral_algebraMap_iff] at h
    exact IsIntegrallyClosed.isIntegral_iff.mp hq
  · rintro ⟨k, rfl⟩
    simpa using isIntegral_intCast (R := ℤ) (B := QuadField P) k

lemma isIntegral_quadField_iff {P : GoodPrime} (z : QuadField P) :
    IsIntegral ℤ z ↔ ∃ m n : ℤ, z = (m : QuadField P) + (n : QuadField P) * omegaK P := by
  constructor
  · intro hz
    have hzc : IsIntegral ℤ (conj P z) := hz.map ((conj P).toAlgHom.restrictScalars ℤ)
    have htr : IsIntegral ℤ ((2 * reQ z : ℚ) : QuadField P) := by
      rw [← add_conj]; exact hz.add hzc
    have hnm : IsIntegral ℤ ((reQ z ^ 2 + (P.p : ℚ) * imQ z ^ 2 : ℚ) : QuadField P) := by
      rw [← mul_conj]; exact hz.mul hzc
    obtain ⟨u, hu⟩ := (isIntegral_ratCast_iff _).mp htr
    obtain ⟨N, hN⟩ := (isIntegral_ratCast_iff _).mp hnm
    set q : ℚ := 2 * imQ z
    have hqeq : (P.p : ℚ) * q ^ 2 = (4 * N - u ^ 2 : ℤ) := by
      push_cast
      rw [hu, hN]
      dsimp [q]
      ring
    have hden1 : q.den = 1 := by
      have hmul : (P.p : ℤ) * q.num ^ 2 = (4 * N - u ^ 2) * (q.den : ℤ) ^ 2 := by
        have hq' : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have h1 : (P.p : ℚ) * (q.num : ℚ) ^ 2 =
            ((4 * N - u ^ 2 : ℤ) : ℚ) * (q.den : ℚ) ^ 2 := by
          have hqeq' : (P.p : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = ((4 * N - u ^ 2 : ℤ) : ℚ) := by
            rw [hq']; exact hqeq
          rw [div_pow] at hqeq'
          field_simp [hden0] at hqeq'
          linarith
        exact_mod_cast h1
      have hdvd : (q.den ^ 2 : ℕ) ∣ P.p * q.num.natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        rw [sq_abs, hmul]
        exact ⟨4 * N - u ^ 2, by ring⟩
      have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) :=
        (q.reduced.symm).pow 2 2
      have hdvd_p : q.den ^ 2 ∣ P.p := hcop.dvd_of_dvd_mul_right hdvd
      rcases (Nat.dvd_prime P.prime).mp hdvd_p with h1 | hp
      · exact Nat.pow_eq_one.mp h1 |>.resolve_right two_ne_zero
      · exfalso
        have hle : q.den ∣ P.p := dvd_trans (dvd_pow_self q.den two_ne_zero) hdvd_p
        rcases (Nat.dvd_prime P.prime).mp hle with h1 | h2
        · rw [h1] at hp; norm_num at hp; exact P.prime.ne_one hp.symm
        · rw [h2] at hp
          have : P.p * P.p = P.p * 1 := by simpa [sq] using hp
          have := mul_left_cancel₀ P.ne_zero this
          exact P.prime.ne_one this
    obtain ⟨v, hv⟩ : ∃ v : ℤ, (v : ℚ) = q := ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp⟩
    have heq4 : u ^ 2 + (P.p : ℤ) * v ^ 2 = 4 * N := by
      have : ((u ^ 2 + (P.p : ℤ) * v ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
        push_cast
        rw [hv, hqeq]
        push_cast
        ring
      exact_mod_cast this
    have hpar : u % 2 = v % 2 := by
      have hp4 : (P.p : ℤ) % 4 = 3 := by exact_mod_cast P.mod4
      have hmod : (u ^ 2 + (P.p : ℤ) * v ^ 2) % 4 = 0 := by omega
      have hu2 : (u % 4) ^ 2 % 4 = u ^ 2 % 4 := by
        rw [sq, sq, ← Int.mul_emod]
      have hv2 : (v % 4) ^ 2 % 4 = v ^ 2 % 4 := by
        rw [sq, sq, ← Int.mul_emod]
      have h1 : ((u % 4) ^ 2 + 3 * (v % 4) ^ 2) % 4 = 0 := by
        have hstep : (u ^ 2 + (P.p : ℤ) * v ^ 2) % 4 =
            ((u % 4) ^ 2 + 3 * (v % 4) ^ 2) % 4 := by
          conv_lhs => rw [Int.add_emod, Int.mul_emod, hp4, ← hu2, ← hv2]
          simp [Int.add_emod, Int.mul_emod]
        omega
      set r := u % 4
      set s := v % 4
      have hr0 : 0 ≤ r := Int.emod_nonneg u (by norm_num)
      have hr4 : r < 4 := Int.emod_lt_of_pos u (by norm_num)
      have hs0 : 0 ≤ s := Int.emod_nonneg v (by norm_num)
      have hs4 : s < 4 := Int.emod_lt_of_pos v (by norm_num)
      have hur : u % 2 = r % 2 := by dsimp [r]; omega
      have hvs : v % 2 = s % 2 := by dsimp [s]; omega
      rw [hur, hvs]
      have hrs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      have hss : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases hrs with hr | hr | hr | hr <;>
        rcases hss with hs | hs | hs | hs <;>
        (rw [hr, hs] at h1 ⊢; try omega)
    refine ⟨(u - v) / 2, v, ?_⟩
    apply quadField_ext
    · have h2m : (2 : ℤ) * ((u - v) / 2) = u - v := by omega
      have h2mq : (2 : ℚ) * (((u - v) / 2 : ℤ) : ℚ) = (u : ℚ) - (v : ℚ) := by exact_mod_cast h2m
      unfold omegaK
      rw [mul_add, ← add_assoc, ← mul_assoc]
      have h1 : ((u - v) / 2 : ℤ) + (v : QuadField P) * ((1 / 2 : ℚ) : QuadField P) =
          ((((u - v) / 2 : ℤ) + (v : ℚ) * (1 / 2) : ℚ) : QuadField P) := by push_cast; ring
      have h2 : (v : QuadField P) * ((1 / 2 : ℚ) : QuadField P) * sqP P =
          (((v : ℚ) * (1 / 2) : ℚ) : QuadField P) * sqP P := by push_cast; ring
      rw [h1, h2, reQ_add_mul_sqP]
      linarith [hu, hv, h2mq]
    · unfold omegaK
      rw [mul_add, ← add_assoc, ← mul_assoc]
      have h1 : ((u - v) / 2 : ℤ) + (v : QuadField P) * ((1 / 2 : ℚ) : QuadField P) =
          ((((u - v) / 2 : ℤ) + (v : ℚ) * (1 / 2) : ℚ) : QuadField P) := by push_cast; ring
      have h2 : (v : QuadField P) * ((1 / 2 : ℚ) : QuadField P) * sqP P =
          (((v : ℚ) * (1 / 2) : ℚ) : QuadField P) * sqP P := by push_cast; ring
      rw [h1, h2, imQ_add_mul_sqP]
      dsimp [q] at hv
      linarith [hv]
  · rintro ⟨m, n, rfl⟩
    exact (isIntegral_intCast m).add ((isIntegral_intCast n).mul (isIntegral_omegaK P))

lemma mem_ringOfIntegers_iff {P : GoodPrime} (x : 𝓞 (QuadField P)) :
    ∃ m n : ℤ, x = (m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P := by
  obtain ⟨m, n, h⟩ := (isIntegral_quadField_iff (x : QuadField P)).mp x.property
  exact ⟨m, n, by ext; simpa using h⟩

lemma algebraNorm_int {P : GoodPrime} (x : 𝓞 (QuadField P)) :
    (Algebra.norm ℤ x : ℚ) = reQ (x : QuadField P) ^ 2 + (P.p : ℚ) * imQ (x : QuadField P) ^ 2 := by
  have h := Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := QuadField P) x
  rw [← algebraNorm_quadField (x : QuadField P)]
  simpa using h.symm

lemma algebraNorm_int_coords {P : GoodPrime} (m n : ℤ) :
    Algebra.norm ℤ ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
      m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2 := by
  have hk : (4 : ℚ) * (P.kVal : ℚ) = (P.p : ℚ) + 1 := by exact_mod_cast P.four_mul_kVal
  have hq : (Algebra.norm ℤ ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) : ℚ) =
      ((m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2 : ℤ) : ℚ) := by
    rw [algebraNorm_int]
    have hre : reQ (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P : 𝓞 (QuadField P)) :
        QuadField P) = (m : ℚ) + (n : ℚ) / 2 := by
      have h1 : (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P : 𝓞 (QuadField P)) :
          QuadField P) = (((m : ℚ) + (n : ℚ) / 2 : ℚ) : QuadField P) +
            (((n : ℚ) / 2 : ℚ) : QuadField P) * sqP P := by
        simp [omegaK]; ring
      rw [h1, reQ_add_mul_sqP]
    have him : imQ (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P : 𝓞 (QuadField P)) :
        QuadField P) = (n : ℚ) / 2 := by
      have h1 : (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P : 𝓞 (QuadField P)) :
          QuadField P) = (((m : ℚ) + (n : ℚ) / 2 : ℚ) : QuadField P) +
            (((n : ℚ) / 2 : ℚ) : QuadField P) * sqP P := by
        simp [omegaK]; ring
      rw [h1, imQ_add_mul_sqP]
    rw [hre, him]
    push_cast
    linear_combination -((n : ℚ) ^ 2 / 4) * hk
  exact_mod_cast hq

lemma ringOfIntegers_unit_eq_one_or_neg_one {P : GoodPrime} (u : (𝓞 (QuadField P))ˣ) :
    (u : 𝓞 (QuadField P)) = 1 ∨ (u : 𝓞 (QuadField P)) = -1 := by
  have hunit : IsUnit (Algebra.norm ℤ (u : 𝓞 (QuadField P))) :=
    u.isUnit.map (Algebra.norm ℤ)
  have hnonneg : (0 : ℚ) ≤ (Algebra.norm ℤ (u : 𝓞 (QuadField P)) : ℚ) := by
    rw [algebraNorm_int]
    have hp : (0 : ℚ) ≤ (P.p : ℚ) := Nat.cast_nonneg _
    positivity
  have hnorm1 : Algebra.norm ℤ (u : 𝓞 (QuadField P)) = 1 := by
    rcases Int.isUnit_iff.mp hunit with h1 | h1
    · exact h1
    · exfalso; rw [h1] at hnonneg; norm_num at hnonneg
  obtain ⟨m, n, hmn⟩ := mem_ringOfIntegers_iff (u : 𝓞 (QuadField P))
  rw [hmn, algebraNorm_int_coords] at hnorm1
  have h4 : (2 * m + n) ^ 2 + (P.p : ℤ) * n ^ 2 = 4 := by
    have hk : (4 : ℤ) * (P.kVal : ℤ) = (P.p : ℤ) + 1 := by exact_mod_cast P.four_mul_kVal
    nlinarith
  have hn0 : n = 0 := by
    by_contra hn
    have hn2 : 1 ≤ n ^ 2 := by
      have h1 : (1 : ℤ) ≤ (n.natAbs : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
      have h2 : (1 : ℤ) ≤ (n.natAbs : ℤ) ^ 2 := by nlinarith
      rwa [Int.natAbs_sq] at h2
    have hp11 : (11 : ℤ) ≤ (P.p : ℤ) := by exact_mod_cast P.ge11
    nlinarith [sq_nonneg (2 * m + n)]
  subst hn0
  have hm : m = 1 ∨ m = -1 := by
    have : m ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp this with h | h <;> [left; right] <;> exact h
  rcases hm with rfl | rfl
  · left; simpa using hmn
  · right; simpa using hmn

lemma int_coords_inj {P : GoodPrime} {m₁ n₁ m₂ n₂ : ℤ}
    (h : (m₁ : 𝓞 (QuadField P)) + (n₁ : 𝓞 (QuadField P)) * omegaO P =
         (m₂ : 𝓞 (QuadField P)) + (n₂ : 𝓞 (QuadField P)) * omegaO P) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hK : ((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) + ((n₁ : ℚ) / 2 : QuadField P) * sqP P =
      ((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) + ((n₂ : ℚ) / 2 : QuadField P) * sqP P := by
    have hc := congrArg (algebraMap (𝓞 (QuadField P)) (QuadField P)) h
    simp only [map_add, map_mul, map_intCast, coe_omegaO, omegaK] at hc
    push_cast at hc ⊢
    linear_combination hc
  have hre := congrArg reQ hK
  have him := congrArg imQ hK
  have hre1 : reQ (((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) +
      ((n₁ : ℚ) / 2 : QuadField P) * sqP P) = (m₁ : ℚ) + (n₁ : ℚ) / 2 := by
    have : (((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) + ((n₁ : ℚ) / 2 : QuadField P) * sqP P) =
        ((((m₁ : ℚ) + (n₁ : ℚ) / 2 : ℚ) : QuadField P) +
          (((n₁ : ℚ) / 2 : ℚ) : QuadField P) * sqP P) := by push_cast; rfl
    rw [this, reQ_add_mul_sqP]
  have hre2 : reQ (((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) +
      ((n₂ : ℚ) / 2 : QuadField P) * sqP P) = (m₂ : ℚ) + (n₂ : ℚ) / 2 := by
    have : (((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) + ((n₂ : ℚ) / 2 : QuadField P) * sqP P) =
        ((((m₂ : ℚ) + (n₂ : ℚ) / 2 : ℚ) : QuadField P) +
          (((n₂ : ℚ) / 2 : ℚ) : QuadField P) * sqP P) := by push_cast; rfl
    rw [this, reQ_add_mul_sqP]
  have him1 : imQ (((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) +
      ((n₁ : ℚ) / 2 : QuadField P) * sqP P) = (n₁ : ℚ) / 2 := by
    have : (((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) + ((n₁ : ℚ) / 2 : QuadField P) * sqP P) =
        ((((m₁ : ℚ) + (n₁ : ℚ) / 2 : ℚ) : QuadField P) +
          (((n₁ : ℚ) / 2 : ℚ) : QuadField P) * sqP P) := by push_cast; rfl
    rw [this, imQ_add_mul_sqP]
  have him2 : imQ (((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) +
      ((n₂ : ℚ) / 2 : QuadField P) * sqP P) = (n₂ : ℚ) / 2 := by
    have : (((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) + ((n₂ : ℚ) / 2 : QuadField P) * sqP P) =
        ((((m₂ : ℚ) + (n₂ : ℚ) / 2 : ℚ) : QuadField P) +
          (((n₂ : ℚ) / 2 : ℚ) : QuadField P) * sqP P) := by push_cast; rfl
    rw [this, imQ_add_mul_sqP]
  rw [hre1, hre2] at hre
  rw [him1, him2] at him
  have hn : n₁ = n₂ := by
    have : (n₁ : ℚ) = (n₂ : ℚ) := by linarith
    exact_mod_cast this
  have hm : m₁ = m₂ := by
    have : (m₁ : ℚ) = (m₂ : ℚ) := by linarith
    exact_mod_cast this
  exact ⟨hm, hn⟩

lemma ideal_eq_of_le_of_absNorm_eq {P : GoodPrime} {I J : Ideal (𝓞 (QuadField P))}
    (hle : I ≤ J) (hI : I ≠ ⊥) (hnorm : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  have hJ : J ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hle))
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
  have hnormJ_pos : 0 < Ideal.absNorm J := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hJ (Ideal.absNorm_eq_zero_iff.mp h0)
  have hmul : Ideal.absNorm J * Ideal.absNorm K = Ideal.absNorm J * 1 := by
    rw [← map_mul, ← hK, hnorm, mul_one]
  have hK1 : Ideal.absNorm K = 1 := Nat.eq_of_mul_eq_mul_left hnormJ_pos hmul
  have hKtop : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hK1
  rw [hK, hKtop, Ideal.mul_top]

lemma absNorm_span_natCast {P : GoodPrime} (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 (QuadField P))}) = n ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hnorm : Algebra.norm ℤ (n : 𝓞 (QuadField P)) = (n : ℤ) ^ 2 := by
    have hq : (Algebra.norm ℤ (n : 𝓞 (QuadField P)) : ℚ) = ((n : ℤ) ^ 2 : ℤ) := by
      rw [algebraNorm_int]
      have hc : ((n : 𝓞 (QuadField P)) : QuadField P) = ((n : ℚ) : QuadField P) := by simp
      rw [hc, reQ_ratCast, imQ_ratCast]
      push_cast
      ring
    exact_mod_cast hq
  rw [hnorm]
  exact_mod_cast Int.natAbs_pow (n : ℤ) 2

/-! ### The unique finite places above `2` and `p` -/

lemma mem_span_two_iff {P : GoodPrime} (m n : ℤ) :
    (m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P ∈
      Ideal.span {(2 : 𝓞 (QuadField P))} ↔ (2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, b, rfl⟩ := mem_ringOfIntegers_iff y
    have heq : (m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P =
        ((2 * a : ℤ) : 𝓞 (QuadField P)) + ((2 * b : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
      rw [hy]; push_cast; ring
    obtain ⟨hm, hn⟩ := int_coords_inj heq
    exact ⟨⟨a, hm⟩, ⟨b, hn⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨(a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * omegaO P, by push_cast; ring⟩

lemma two_dvd_norm_iff {P : GoodPrime} (x : 𝓞 (QuadField P)) :
    (2 : ℤ) ∣ Algebra.norm ℤ x ↔ x ∈ Ideal.span {(2 : 𝓞 (QuadField P))} := by
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff x
  rw [algebraNorm_int_coords, mem_span_two_iff]
  obtain ⟨t, ht⟩ := P.kVal_odd
  have hk : (P.kVal : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  constructor
  · intro hd
    have hmod : (m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    have hm2 : (m % 2) ^ 2 % 2 = m ^ 2 % 2 := by rw [sq, sq, ← Int.mul_emod]
    have hn2 : (n % 2) ^ 2 % 2 = n ^ 2 % 2 := by rw [sq, sq, ← Int.mul_emod]
    have hmn : (m % 2) * (n % 2) % 2 = (m * n) % 2 := (Int.mul_emod m n 2).symm
    have hk2 : (P.kVal : ℤ) % 2 = 1 := by omega
    have h1 : ((m % 2) ^ 2 + (m % 2) * (n % 2) + (n % 2) ^ 2) % 2 = 0 := by
      have hstep : (m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2) % 2 =
          ((m % 2) ^ 2 + (m % 2) * (n % 2) + (n % 2) ^ 2) % 2 := by
        rw [Int.add_emod (m ^ 2 + m * n), Int.add_emod (m ^ 2), Int.mul_emod (P.kVal : ℤ), hk2,
          ← hm2, ← hmn, ← hn2]
        simp [Int.add_emod, Int.mul_emod]
      omega
    set r := m % 2
    set s := n % 2
    have hr : r = 0 ∨ r = 1 := by have := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0); have := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2); omega
    have hs : s = 0 ∨ s = 1 := by have := Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0); have := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 2); omega
    have hrs : r = 0 ∧ s = 0 := by
      rcases hr with hr | hr <;> rcases hs with hs | hs
      · exact ⟨hr, hs⟩
      · rw [hr, hs] at h1; omega
      · rw [hr, hs] at h1; omega
      · rw [hr, hs] at h1; omega
    exact ⟨Int.dvd_of_emod_eq_zero hrs.1, Int.dvd_of_emod_eq_zero hrs.2⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨2 * a ^ 2 + 2 * a * b + 2 * (P.kVal : ℤ) * b ^ 2, by ring⟩

lemma span_two_isPrime (P : GoodPrime) : (Ideal.span {(2 : 𝓞 (QuadField P))}).IsPrime := by
  refine ⟨?_, fun {x y} hxy => ?_⟩
  · intro htop
    have h1 : (1 : 𝓞 (QuadField P)) ∈ Ideal.span {(2 : 𝓞 (QuadField P))} := by
      rw [htop]; trivial
    have h1' : ((1 : ℤ) : 𝓞 (QuadField P)) + ((0 : ℤ) : 𝓞 (QuadField P)) * omegaO P ∈
        Ideal.span {(2 : 𝓞 (QuadField P))} := by simpa using h1
    have := ((mem_span_two_iff (P := P) 1 0).mp h1').1
    omega
  · rw [← two_dvd_norm_iff, map_mul] at hxy
    rw [← two_dvd_norm_iff, ← two_dvd_norm_iff]
    exact (Int.prime_two.dvd_mul).mp hxy

/-- The unique finite place of `QuadField P` lying above `2` (inert). -/
def placeTwo (P : GoodPrime) : FinPlace (QuadField P) where
  asIdeal := Ideal.span {(2 : 𝓞 (QuadField P))}
  isPrime := span_two_isPrime P
  ne_bot := by
    intro h
    have h2 : (2 : 𝓞 (QuadField P)) ∈ Ideal.span {(2 : 𝓞 (QuadField P))} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at h2
    exact (by norm_num : (2 : 𝓞 (QuadField P)) ≠ 0) h2

@[simp] lemma placeTwo_asIdeal (P : GoodPrime) :
    (placeTwo P).asIdeal = Ideal.span {(2 : 𝓞 (QuadField P))} := rfl

lemma placeTwo_resPrime (P : GoodPrime) : (placeTwo P).resPrime.val = 2 := by
  rw [← (placeTwo P).prime_mem_iff 2 Nat.prime_two]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma eq_placeTwo_of_resPrime_eq_two {P : GoodPrime} {v : FinPlace (QuadField P)}
    (h : v.resPrime.val = 2) : v = placeTwo P := by
  have hmem : (2 : 𝓞 (QuadField P)) ∈ v.asIdeal := by
    have := (v.prime_mem_iff 2 Nat.prime_two).mpr h
    simpa using this
  have hle : (placeTwo P).asIdeal ≤ v.asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  exact HeightOneSpectrum.ext ((placeTwo P).isMaximal.eq_of_le v.isPrime.ne_top hle).symm

lemma mem_span_sqPO_iff {P : GoodPrime} (m n : ℤ) :
    (m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P ∈
      Ideal.span {sqPO P} ↔ (P.p : ℤ) ∣ (2 * m + n) := by
  rw [Ideal.mem_span_singleton]
  have hk : (4 : ℤ) * (P.kVal : ℤ) = (P.p : ℤ) + 1 := by exact_mod_cast P.four_mul_kVal
  have hprod_eq : ∀ a b : ℤ,
      sqPO P * ((a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * omegaO P) =
        ((-a - 2 * (P.kVal : ℤ) * b : ℤ) : 𝓞 (QuadField P)) +
          ((2 * a + b : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
    intro a b
    ext
    have hsq : sqP P = 2 * omegaK P - 1 := by unfold omegaK; push_cast; ring
    have hom : omegaK P ^ 2 = omegaK P - (P.kVal : QuadField P) :=
      eq_sub_of_add_eq (by linear_combination omegaK_sq P)
    simp only [map_mul, map_add, map_intCast, coe_sqPO, coe_omegaO]
    push_cast
    rw [hsq]
    linear_combination (2 * (b : QuadField P)) * hom
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, b, rfl⟩ := mem_ringOfIntegers_iff y
    rw [hprod_eq] at hy
    obtain ⟨hm, hn⟩ := int_coords_inj hy
    refine ⟨-b, ?_⟩
    linear_combination 2 * hm + hn - b * hk
  · rintro ⟨t, ht⟩
    have hpar : (n - t) % 2 = 0 := by
      have hp2 : (P.p : ℤ) % 2 = 1 := by obtain ⟨r, hr⟩ := P.odd; omega
      have h1 : ((P.p : ℤ) * t) % 2 = t % 2 := by rw [Int.mul_emod, hp2]; simp
      omega
    set a : ℤ := (n + t) / 2
    set b : ℤ := -t
    have ha : 2 * a = n + t := by dsimp [a]; omega
    refine ⟨(a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * omegaO P, ?_⟩
    rw [hprod_eq]
    congr 1
    · congr 1
      have : 2 * (-a - 2 * (P.kVal : ℤ) * b) = 2 * m := by
        dsimp [b]
        linear_combination -ha - ht + t * hk
      linarith
    · congr 2
      dsimp [b]; omega

lemma p_dvd_norm_iff {P : GoodPrime} (x : 𝓞 (QuadField P)) :
    (P.p : ℤ) ∣ Algebra.norm ℤ x ↔ x ∈ Ideal.span {sqPO P} := by
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff x
  rw [algebraNorm_int_coords, mem_span_sqPO_iff]
  have hk : (4 : ℤ) * (P.kVal : ℤ) = (P.p : ℤ) + 1 := by exact_mod_cast P.four_mul_kVal
  have h4 : 4 * (m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2) = (2 * m + n) ^ 2 + (P.p : ℤ) * n ^ 2 := by
    nlinarith
  have hp : Prime (P.p : ℤ) := Nat.prime_iff_prime_int.mp P.prime
  constructor
  · intro hd
    have h1 : (P.p : ℤ) ∣ (2 * m + n) ^ 2 := by
      have h2 : (P.p : ℤ) ∣ (2 * m + n) ^ 2 + (P.p : ℤ) * n ^ 2 := by
        rw [← h4]; exact dvd_mul_of_dvd_right hd 4
      exact (dvd_add_left ⟨n ^ 2, rfl⟩).mp h2
    exact hp.dvd_of_dvd_pow h1
  · intro hd
    have h1 : (P.p : ℤ) ∣ 4 * (m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2) := by
      rw [h4]
      exact dvd_add (dvd_pow hd two_ne_zero) ⟨n ^ 2, rfl⟩
    rcases hp.dvd_or_dvd h1 with h4d | hres
    · exfalso
      have hnat : P.p ∣ 4 := by exact_mod_cast h4d
      have hle := Nat.le_of_dvd (by norm_num) hnat
      have := P.ge11; omega
    · exact hres

lemma span_sqPO_isPrime (P : GoodPrime) : (Ideal.span {sqPO P}).IsPrime := by
  have hp : Prime (P.p : ℤ) := Nat.prime_iff_prime_int.mp P.prime
  refine ⟨?_, fun {x y} hxy => ?_⟩
  · intro htop
    have h1 : (1 : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} := by rw [htop]; trivial
    have h1' : ((1 : ℤ) : 𝓞 (QuadField P)) + ((0 : ℤ) : 𝓞 (QuadField P)) * omegaO P ∈
        Ideal.span {sqPO P} := by simpa using h1
    have hd := (mem_span_sqPO_iff (P := P) 1 0).mp h1'
    have hnat : P.p ∣ 2 := by exact_mod_cast hd
    have hle := Nat.le_of_dvd (by norm_num) hnat
    have := P.ge11; omega
  · rw [← p_dvd_norm_iff, map_mul] at hxy
    rw [← p_dvd_norm_iff, ← p_dvd_norm_iff]
    exact hp.dvd_or_dvd hxy

/-- The unique finite place of `QuadField P` lying above `p` (ramified). -/
def placeP (P : GoodPrime) : FinPlace (QuadField P) where
  asIdeal := Ideal.span {sqPO P}
  isPrime := span_sqPO_isPrime P
  ne_bot := by
    intro h
    have hmem : sqPO P ∈ Ideal.span {sqPO P} := Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at hmem
    exact sqP_ne_zero P (congrArg Subtype.val hmem)

@[simp] lemma placeP_asIdeal (P : GoodPrime) :
    (placeP P).asIdeal = Ideal.span {sqPO P} := rfl

lemma placeP_asIdeal_sq (P : GoodPrime) :
    (placeP P).asIdeal ^ 2 = Ideal.span {(P.p : 𝓞 (QuadField P))} := by
  rw [placeP_asIdeal, Ideal.span_singleton_pow, sqPO_sq, Ideal.span_singleton_neg]

lemma placeP_resPrime (P : GoodPrime) : (placeP P).resPrime.val = P.p := by
  rw [← (placeP P).prime_mem_iff P.p P.prime]
  have h : (P.p : 𝓞 (QuadField P)) ∈ (placeP P).asIdeal ^ 2 := by
    rw [placeP_asIdeal_sq]; exact Ideal.subset_span (Set.mem_singleton _)
  exact Ideal.pow_le_self two_ne_zero h

lemma eq_placeP_of_resPrime_eq_p {P : GoodPrime} {v : FinPlace (QuadField P)}
    (h : v.resPrime.val = P.p) : v = placeP P := by
  have hmem : (P.p : 𝓞 (QuadField P)) ∈ v.asIdeal := by
    rw [v.prime_mem_iff P.p P.prime]; exact h
  have hle : (placeP P).asIdeal ^ 2 ≤ v.asIdeal := by
    rw [placeP_asIdeal_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hle1 : (placeP P).asIdeal ≤ v.asIdeal := v.isPrime.le_of_pow_le hle
  exact HeightOneSpectrum.ext ((placeP P).isMaximal.eq_of_le v.isPrime.ne_top hle1).symm

lemma placeP_e (P : GoodPrime) : (placeP P).e = 2 := by
  have h1 : (placeP P).e = multiplicity (placeP P).asIdeal (Ideal.span {(P.p : 𝓞 (QuadField P))}) := by
    rw [FinPlace.e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      ((placeP P).asIdeal.under ℤ), FinPlace.under_int, placeP_resPrime, Ideal.map_span,
      Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [FinPlace.under_int, placeP_resPrime]
    simp [P.ne_zero]
  rw [h1, ← placeP_asIdeal_sq]
  exact multiplicity_pow_self (placeP P).ne_bot
    (by rw [Ideal.isUnit_iff]; exact (placeP P).isPrime.ne_top) 2

/-! ### Split places above `q ∈ Sp P.p` and classification of degree-1 places -/

lemma exists_sqrt_neg_p {P : GoodPrime} {q : ℕ} (hq : q ∈ Sp P.p) :
    ∃ r : ℤ, (q : ℤ) ∣ r ^ 2 + (P.p : ℤ) := by
  rcases hq with ⟨hq_prime, _, _, hleg⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  have hsq : IsSquare (-(P.p : ZMod q)) := by
    have hne : ((-(P.p : ℤ) : ZMod q)) ≠ 0 := by
      intro h0
      have h0' : legendreSym q (-(P.p : ℤ)) = 0 :=
        (legendreSym.eq_zero_iff q (-(P.p : ℤ))).mpr (by simpa using h0)
      rw [h0'] at hleg
      norm_num at hleg
    have h1 := (legendreSym.eq_one_iff q (a := -(P.p : ℤ)) (by simpa using hne)).mp (by convert hleg)
    simpa using h1
  obtain ⟨t, ht⟩ := hsq
  refine ⟨(t.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have htval : ((t.val : ℕ) : ZMod q) = t := ZMod.natCast_zmod_val t
  rw [htval]
  have ht' : t ^ 2 = -(P.p : ZMod q) := by rw [sq, ← ht]
  rw [ht', neg_add_cancel]

def splitRoot (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) : ℤ :=
  (exists_sqrt_neg_p hq).choose

lemma splitRoot_spec (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (q : ℤ) ∣ (splitRoot P hq) ^ 2 + (P.p : ℤ) :=
  (exists_sqrt_neg_p hq).choose_spec

lemma splitRoot_zmod_sq (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    ((splitRoot P hq : ZMod q)) ^ 2 = -(P.p : ZMod q) := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (splitRoot_spec P hq)
  push_cast at hd
  exact eq_neg_of_add_eq_zero_left hd

/-- Construct a ring homomorphism `𝓞 (QuadField P) →+* ZMod q` sending `√(-p) ↦ s`
when `s^2 = -p` in `ZMod q` and `q` is an odd prime. -/
def mkSplitHom (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    𝓞 (QuadField P) →+* ZMod q := by
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hq_prime.ne_one h1
    · exact hq2 h2
  let w : ZMod q := (1 + s) * (2 : ZMod q)⁻¹
  have hw : w ^ 2 - w + (P.kVal : ZMod q) = 0 := by
    have h4ne : (4 : ZMod q) ≠ 0 := by
      rw [show (4 : ZMod q) = 2 * 2 by norm_num]
      exact mul_ne_zero h2ne h2ne
    have hk : (4 : ZMod q) * (P.kVal : ZMod q) = (P.p : ZMod q) + 1 := by
      have h := congrArg (Nat.cast (R := ZMod q)) P.four_mul_kVal
      simpa using h
    have h2w : (2 : ZMod q) * w = 1 + s := by
      dsimp [w]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    apply mul_left_cancel₀ h4ne
    rw [mul_zero]
    have hcalc : (4 : ZMod q) * (w ^ 2 - w + (P.kVal : ZMod q)) =
        ((2 : ZMod q) * w) ^ 2 - 2 * ((2 : ZMod q) * w) + (4 : ZMod q) * (P.kVal : ZMod q) := by
      ring
    rw [hcalc, h2w, hk]
    linear_combination hs
  let f : 𝓞 (QuadField P) → ZMod q := fun x =>
    let mn := mem_ringOfIntegers_iff x
    (mn.choose : ZMod q) + (mn.choose_spec.choose : ZMod q) * w
  have hf_eval : ∀ m n : ℤ,
      f ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
        (m : ZMod q) + (n : ZMod q) * w := by
    intro m n
    dsimp [f]
    set mn := mem_ringOfIntegers_iff ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P)
    obtain ⟨hm, hn⟩ := int_coords_inj mn.choose_spec.choose_spec
    exact congrArg₂ (fun a b : ℤ => (a : ZMod q) + (b : ZMod q) * w) hm.symm hn.symm
  refine
    { toFun := f
      map_one' := by
        simpa using hf_eval 1 0
      map_zero' := by
        simpa using hf_eval 0 0
      map_add' := fun x y => by
        obtain ⟨m₁, n₁, rfl⟩ := mem_ringOfIntegers_iff x
        obtain ⟨m₂, n₂, rfl⟩ := mem_ringOfIntegers_iff y
        have hadd : ((m₁ : 𝓞 (QuadField P)) + (n₁ : 𝓞 (QuadField P)) * omegaO P) +
            ((m₂ : 𝓞 (QuadField P)) + (n₂ : 𝓞 (QuadField P)) * omegaO P) =
            ((m₁ + m₂ : ℤ) : 𝓞 (QuadField P)) + ((n₁ + n₂ : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
          push_cast; ring
        rw [hadd, hf_eval, hf_eval, hf_eval]
        push_cast; ring
      map_mul' := fun x y => by
        obtain ⟨m₁, n₁, rfl⟩ := mem_ringOfIntegers_iff x
        obtain ⟨m₂, n₂, rfl⟩ := mem_ringOfIntegers_iff y
        have hom : omegaO P ^ 2 = omegaO P - (P.kVal : 𝓞 (QuadField P)) := by
          ext
          change omegaK P ^ 2 = omegaK P - (P.kVal : QuadField P)
          linear_combination omegaK_sq P
        have hmul : ((m₁ : 𝓞 (QuadField P)) + (n₁ : 𝓞 (QuadField P)) * omegaO P) *
            ((m₂ : 𝓞 (QuadField P)) + (n₂ : 𝓞 (QuadField P)) * omegaO P) =
            ((m₁ * m₂ - (P.kVal : ℤ) * n₁ * n₂ : ℤ) : 𝓞 (QuadField P)) +
              ((m₁ * n₂ + n₁ * m₂ + n₁ * n₂ : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
          push_cast
          linear_combination (n₁ : 𝓞 (QuadField P)) * (n₂ : 𝓞 (QuadField P)) * hom
        rw [hmul, hf_eval, hf_eval, hf_eval]
        push_cast
        linear_combination -(n₁ : ZMod q) * (n₂ : ZMod q) * hw }

lemma mkSplitHom_eval (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) (m n : ℤ) :
    mkSplitHom P hq_prime hq2 s hs
      ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
      (m : ZMod q) + (n : ZMod q) * ((1 + s) * (2 : ZMod q)⁻¹) := by
  have : Fact q.Prime := ⟨hq_prime⟩
  dsimp [mkSplitHom]
  set mn := mem_ringOfIntegers_iff ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P)
  obtain ⟨hm, hn⟩ := int_coords_inj mn.choose_spec.choose_spec
  exact congrArg₂ (fun a b : ℤ => (a : ZMod q) + (b : ZMod q) * ((1 + s) * (2 : ZMod q)⁻¹))
    hm.symm hn.symm

lemma mkSplitHom_sqPO (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    mkSplitHom P hq_prime hq2 s hs (sqPO P) = s := by
  have : Fact q.Prime := ⟨hq_prime⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hq_prime.ne_one h1
    · exact hq2 h2
  have hsq : sqPO P = ((-1 : ℤ) : 𝓞 (QuadField P)) + ((2 : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
    have := two_mul_omegaO P
    push_cast
    linear_combination -this
  rw [hsq, mkSplitHom_eval]
  push_cast
  have h22 : (2 : ZMod q) * ((1 + s) * (2 : ZMod q)⁻¹) = 1 + s := by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  rw [h22]
  ring

lemma mkSplitHom_surjective (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    Function.Surjective (mkSplitHom P hq_prime hq2 s hs) := by
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  intro z
  refine ⟨(z.val : 𝓞 (QuadField P)), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

def mkSplitPlace (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) : FinPlace (QuadField P) := by
  haveI : Fact q.Prime := ⟨hq_prime⟩
  let φ := mkSplitHom P hq_prime hq2 s hs
  have hsurj := mkSplitHom_surjective P hq_prime hq2 s hs
  have hmax : (RingHom.ker φ).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField (ZMod q))
  refine ⟨RingHom.ker φ, hmax.isPrime, ?_⟩
  intro hbot
  have hqmem : (q : 𝓞 (QuadField P)) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  rw [hbot, Ideal.mem_bot] at hqmem
  exact (Nat.cast_ne_zero.mpr hq_prime.ne_zero) hqmem

lemma mkSplitPlace_absNorm (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    (mkSplitPlace P hq_prime hq2 s hs).asIdeal.absNorm = q := by
  have : Fact q.Prime := ⟨hq_prime⟩
  have hsurj := mkSplitHom_surjective P hq_prime hq2 s hs
  have heq : 𝓞 (QuadField P) ⧸ (mkSplitPlace P hq_prime hq2 s hs).asIdeal ≃+* ZMod q :=
    RingHom.quotientKerEquivOfSurjective hsurj
  rw [Ideal.absNorm_apply, Submodule.cardQuot]
  change Nat.card (𝓞 (QuadField P) ⧸ (mkSplitPlace P hq_prime hq2 s hs).asIdeal) = q
  rw [Nat.card_congr heq.toEquiv, Nat.card_zmod]

lemma mkSplitPlace_resPrime (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    (mkSplitPlace P hq_prime hq2 s hs).resPrime.val = q := by
  rw [← (mkSplitPlace P hq_prime hq2 s hs).prime_mem_iff q hq_prime]
  change mkSplitHom P hq_prime hq2 s hs (q : 𝓞 (QuadField P)) = 0
  rw [map_natCast, ZMod.natCast_self]

/-- First split finite place of `QuadField P` above `q ∈ Sp P.p`. -/
def splitPlace₁ (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) : FinPlace (QuadField P) :=
  mkSplitPlace P hq.1 hq.2.1 (splitRoot P hq : ZMod q) (splitRoot_zmod_sq P hq)

/-- Second split finite place of `QuadField P` above `q ∈ Sp P.p`. -/
def splitPlace₂ (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) : FinPlace (QuadField P) :=
  mkSplitPlace P hq.1 hq.2.1 (-(splitRoot P hq : ZMod q)) (by
    rw [neg_sq]; exact splitRoot_zmod_sq P hq)

theorem splitPlace₁_absNorm (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₁ P hq).asIdeal.absNorm = q :=
  mkSplitPlace_absNorm P hq.1 hq.2.1 _ _

theorem splitPlace₂_absNorm (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₂ P hq).asIdeal.absNorm = q :=
  mkSplitPlace_absNorm P hq.1 hq.2.1 _ _

lemma splitPlace₁_resPrime (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₁ P hq).resPrime.val = q :=
  mkSplitPlace_resPrime P hq.1 hq.2.1 _ _

lemma splitPlace₂_resPrime (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₂ P hq).resPrime.val = q :=
  mkSplitPlace_resPrime P hq.1 hq.2.1 _ _

lemma splitPlace₁_ne_splitPlace₂ (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    splitPlace₁ P hq ≠ splitPlace₂ P hq := by
  have : Fact q.Prime := ⟨hq.1⟩
  intro heq
  set r := splitRoot P hq
  have hmem₁ : (r : 𝓞 (QuadField P)) - sqPO P ∈ (splitPlace₁ P hq).asIdeal := by
    change mkSplitHom P hq.1 hq.2.1 (r : ZMod q) _ ((r : 𝓞 (QuadField P)) - sqPO P) = 0
    rw [map_sub, map_intCast, mkSplitHom_sqPO, sub_self]
  rw [heq] at hmem₁
  change mkSplitHom P hq.1 hq.2.1 (-(r : ZMod q)) _ ((r : 𝓞 (QuadField P)) - sqPO P) = 0 at hmem₁
  rw [map_sub, map_intCast, mkSplitHom_sqPO, sub_neg_eq_add, ← two_mul] at hmem₁
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hq.1.ne_one h1
    · exact hq.2.1 h2
  have hr0 : (r : ZMod q) = 0 := (mul_eq_zero.mp hmem₁).resolve_left h2ne
  have hsq := splitRoot_zmod_sq P hq
  rw [hr0, zero_pow two_ne_zero] at hsq
  have hp0 : (P.p : ZMod q) = 0 := neg_eq_zero.mp hsq.symm
  have hd : q ∣ P.p := (ZMod.natCast_eq_zero_iff P.p q).mp hp0
  rcases (Nat.dvd_prime P.prime).mp hd with h1 | hqp
  · exact hq.1.ne_one h1
  · exact hq.2.2.1 hqp

lemma splitPlace_mul_asIdeal (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₁ P hq).asIdeal * (splitPlace₂ P hq).asIdeal =
      Ideal.span {(q : 𝓞 (QuadField P))} := by
  have hcop : IsCoprime (splitPlace₁ P hq).asIdeal (splitPlace₂ P hq).asIdeal :=
    Ideal.isCoprime_iff_sup_eq.mpr
      ((splitPlace₁ P hq).isMaximal.coprime_of_ne (splitPlace₂ P hq).isMaximal
        (fun h => splitPlace₁_ne_splitPlace₂ P hq (HeightOneSpectrum.ext h)))
  have hle₁ : Ideal.span {(q : 𝓞 (QuadField P))} ≤ (splitPlace₁ P hq).asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (((splitPlace₁ P hq).prime_mem_iff q hq.1).mpr (splitPlace₁_resPrime P hq)))
  have hle₂ : Ideal.span {(q : 𝓞 (QuadField P))} ≤ (splitPlace₂ P hq).asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (((splitPlace₂ P hq).prime_mem_iff q hq.1).mpr (splitPlace₂_resPrime P hq)))
  have hle : Ideal.span {(q : 𝓞 (QuadField P))} ≤
      (splitPlace₁ P hq).asIdeal * (splitPlace₂ P hq).asIdeal := by
    rw [Ideal.mul_eq_inf_of_isCoprime hcop]
    exact le_inf hle₁ hle₂
  have hne : Ideal.span {(q : 𝓞 (QuadField P))} ≠ ⊥ := by
    intro h
    have hqmem : (q : 𝓞 (QuadField P)) ∈ Ideal.span {(q : 𝓞 (QuadField P))} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at hqmem
    exact Nat.cast_ne_zero.mpr hq.1.ne_zero hqmem
  have hnorm : Ideal.absNorm (Ideal.span {(q : 𝓞 (QuadField P))}) =
      Ideal.absNorm ((splitPlace₁ P hq).asIdeal * (splitPlace₂ P hq).asIdeal) := by
    rw [absNorm_span_natCast, map_mul, splitPlace₁_absNorm, splitPlace₂_absNorm, sq]
  exact (ideal_eq_of_le_of_absNorm_eq hle hne hnorm).symm

lemma conj_omegaO (P : GoodPrime) :
    RingOfIntegers.mapRingHom (conj P).toRingHom (omegaO P) = 1 - omegaO P := by
  ext
  change conj P (omegaK P) = 1 - omegaK P
  unfold omegaK
  simp only [map_add, map_mul, map_ratCast, conj_sqP]
  push_cast
  ring

lemma splitPlace₁_comap_conj (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₁ P hq).comap (conj P).toRingHom = splitPlace₂ P hq := by
  have : Fact q.Prime := ⟨hq.1⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hq.1.ne_one h1
    · exact hq.2.1 h2
  apply HeightOneSpectrum.ext
  ext x
  rw [FinPlace.mem_comap_asIdeal]
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff x
  have hmap : RingOfIntegers.mapRingHom (conj P).toRingHom
      ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
      ((m + n : ℤ) : 𝓞 (QuadField P)) + ((-n : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
    rw [map_add, map_mul, map_intCast, map_intCast, conj_omegaO]
    push_cast; ring
  rw [hmap]
  change mkSplitHom P hq.1 hq.2.1 (splitRoot P hq : ZMod q) _ _ = 0 ↔
    mkSplitHom P hq.1 hq.2.1 (-(splitRoot P hq : ZMod q)) _ _ = 0
  rw [mkSplitHom_eval, mkSplitHom_eval]
  have heq : ((m + n : ℤ) : ZMod q) + ((-n : ℤ) : ZMod q) *
      ((1 + (splitRoot P hq : ZMod q)) * (2 : ZMod q)⁻¹) =
      (m : ZMod q) + (n : ZMod q) * ((1 + -(splitRoot P hq : ZMod q)) * (2 : ZMod q)⁻¹) := by
    push_cast
    have hinv : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    linear_combination -(n : ZMod q) * hinv
  rw [heq]

lemma splitPlace₂_comap_conj (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₂ P hq).comap (conj P).toRingHom = splitPlace₁ P hq := by
  rw [← splitPlace₁_comap_conj P hq, ← FinPlace.comap_comp]
  have hcomp : (conj P).toRingHom.comp (conj P).toRingHom = RingHom.id (QuadField P) :=
    RingHom.ext (conj_conj P)
  rw [hcomp, FinPlace.comap_id]

theorem degOne_place_classify (P : GoodPrime) (v : FinPlace (QuadField P))
    (hprime : (v.asIdeal.absNorm).Prime) (h2 : v.asIdeal.absNorm ≠ 2)
    (hp : v.asIdeal.absNorm ≠ P.p) :
    ∃ hq : v.asIdeal.absNorm ∈ Sp P.p, v = splitPlace₁ P hq ∨ v = splitPlace₂ P hq := by
  set q := v.asIdeal.absNorm with hq_def
  have : Fact q.Prime := ⟨hprime⟩
  have hres : v.resPrime.val = q := by
    have habs : q = v.resPrime.val ^ v.f := FinPlace.absNorm_eq v
    have hf1 : v.f = 1 := by
      have hfpos := v.f_pos
      have hdeg : v.e * v.f ≤ 2 := by
        simpa [FinPlace.deg, finrank_quadField] using Place.deg_le_finrank (Place.fin v)
      have hfle : v.f ≤ 2 := le_trans (Nat.le_mul_of_pos_left v.f v.e_pos) hdeg
      rcases (by omega : v.f = 1 ∨ v.f = 2) with h1 | h2'
      · exact h1
      · exfalso
        rw [h2'] at habs
        have hsq : v.resPrime.val ∣ q := by rw [habs]; exact ⟨v.resPrime.val, by ring⟩
        rcases (Nat.dvd_prime hprime).mp hsq with h1 | hEq
        · exact v.resPrime.property.ne_one h1
        · rw [hEq] at habs
          have : q * 1 = q * q := by simpa [sq] using habs
          have := mul_left_cancel₀ hprime.ne_zero this
          exact hprime.ne_one this.symm
    rw [hf1, pow_one] at habs
    exact habs.symm
  have hqmem : (q : 𝓞 (QuadField P)) ∈ v.asIdeal := by
    rw [v.prime_mem_iff q hprime]; exact hres
  have hleg : legendreSym q (-(P.p : ℤ)) = 1 := by
    let F := 𝓞 (QuadField P) ⧸ v.asIdeal
    have : Field F := Ideal.Quotient.field v.asIdeal
    have hcardF : Nat.card F = q := by
      change (v.asIdeal.toAddSubgroup).index = q
      rw [← Submodule.cardQuot, ← Ideal.absNorm_apply, ← hq_def]
    have : Finite F := Nat.finite_of_card_ne_zero (by rw [hcardF]; exact hprime.ne_zero)
    have : Fintype F := Fintype.ofFinite F
    have : CharP F q := by
      rw [CharP.charP_iff_prime_eq_zero hprime]
      change (Ideal.Quotient.mk v.asIdeal (q : 𝓞 (QuadField P))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hqmem
    let ι : ZMod q →+* F := ZMod.castHom (dvd_refl q) F
    have hinj : Function.Injective ι := ι.injective
    have hbij : Function.Bijective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr
        ⟨hinj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcardF]⟩
    let e : ZMod q ≃+* F := RingEquiv.ofBijective ι hbij
    let s : ZMod q := e.symm (Ideal.Quotient.mk v.asIdeal (sqPO P))
    have hs2 : s ^ 2 = -(P.p : ZMod q) := by
      apply e.injective
      rw [map_pow, RingEquiv.apply_symm_apply, ← map_pow, sqPO_sq, map_neg, map_natCast,
        map_neg, map_natCast]
    have hne0 : ((-(P.p : ℤ) : ZMod q) ≠ 0) := by
      intro h0
      have hp0 : (P.p : ZMod q) = 0 := by simpa using h0
      have hd : q ∣ P.p := (ZMod.natCast_eq_zero_iff P.p q).mp hp0
      rcases (Nat.dvd_prime P.prime).mp hd with h1 | hqp
      · exact hprime.ne_one h1
      · exact hp hqp
    rw [legendreSym.eq_one_iff q (by simpa using hne0)]
    refine ⟨s, ?_⟩
    simpa [sq] using hs2.symm
  have hq : q ∈ Sp P.p := ⟨hprime, h2, hp, by convert hleg⟩
  refine ⟨hq, ?_⟩
  have hprod : (splitPlace₁ P hq).asIdeal * (splitPlace₂ P hq).asIdeal ≤ v.asIdeal := by
    rw [splitPlace_mul_asIdeal P hq, Ideal.span_le, Set.singleton_subset_iff]
    exact hqmem
  rcases v.isPrime.mul_le.mp hprod with h1 | h2'
  · left
    exact HeightOneSpectrum.ext ((splitPlace₁ P hq).isMaximal.eq_of_le v.isPrime.ne_top h1).symm
  · right
    exact HeightOneSpectrum.ext ((splitPlace₂ P hq).isMaximal.eq_of_le v.isPrime.ne_top h2').symm

lemma finPlace_conj_principal (P : GoodPrime) (v : FinPlace (QuadField P)) :
    (v.comap (conj P).toRingHom = v → v.asIdeal.IsPrincipal) ∧
    (v.asIdeal * (v.comap (conj P).toRingHom).asIdeal).IsPrincipal := by
  by_cases h2 : v.resPrime.val = 2
  · have hv : v = placeTwo P := eq_placeTwo_of_resPrime_eq_two h2
    subst hv
    have hfix : (placeTwo P).comap (conj P).toRingHom = placeTwo P :=
      eq_placeTwo_of_resPrime_eq_two (by rw [FinPlace.resPrime_comap, placeTwo_resPrime])
    rw [hfix]
    refine ⟨fun _ => ⟨⟨2, rfl⟩⟩, ?_⟩
    rw [placeTwo_asIdeal, Ideal.span_singleton_mul_span_singleton]
    exact ⟨⟨2 * 2, rfl⟩⟩
  · by_cases hp : v.resPrime.val = P.p
    · have hv : v = placeP P := eq_placeP_of_resPrime_eq_p hp
      subst hv
      have hfix : (placeP P).comap (conj P).toRingHom = placeP P :=
        eq_placeP_of_resPrime_eq_p (by rw [FinPlace.resPrime_comap, placeP_resPrime])
      rw [hfix]
      refine ⟨fun _ => ⟨⟨sqPO P, rfl⟩⟩, ?_⟩
      rw [← sq, placeP_asIdeal_sq]
      exact ⟨⟨(P.p : 𝓞 (QuadField P)), rfl⟩⟩
    · have hdeg : v.e * v.f ≤ 2 := by
        simpa [FinPlace.deg, finrank_quadField] using Place.deg_le_finrank (Place.fin v)
      have hfle : v.f ≤ 2 := le_trans (Nat.le_mul_of_pos_left v.f v.e_pos) hdeg
      have hfpos := v.f_pos
      rcases (by omega : v.f = 1 ∨ v.f = 2) with hf1 | hf2
      · have habs : v.asIdeal.absNorm = v.resPrime.val := by
          rw [FinPlace.absNorm_eq, hf1, pow_one]
        obtain ⟨hq, hv⟩ := degOne_place_classify P v
          (habs ▸ v.resPrime.property) (habs ▸ h2) (habs ▸ hp)
        rcases hv with hv1 | hv2
        · rw [hv1, splitPlace₁_comap_conj P hq]
          refine ⟨fun h => (splitPlace₁_ne_splitPlace₂ P hq h.symm).elim, ?_⟩
          rw [splitPlace_mul_asIdeal P hq]
          exact ⟨⟨_, rfl⟩⟩
        · rw [hv2, splitPlace₂_comap_conj P hq]
          refine ⟨fun h => (splitPlace₁_ne_splitPlace₂ P hq h).elim, ?_⟩
          rw [mul_comm, splitPlace_mul_asIdeal P hq]
          exact ⟨⟨_, rfl⟩⟩
      · have hv_eq : v.asIdeal = Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} := by
          have hle : Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} ≤ v.asIdeal :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v.resPrime_mem)
          have hne : Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} ≠ ⊥ := by
            intro h
            have hm : (v.resPrime.val : 𝓞 (QuadField P)) ∈
                Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} :=
              Ideal.subset_span (Set.mem_singleton _)
            rw [h, Ideal.mem_bot] at hm
            exact Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero hm
          have hnorm : Ideal.absNorm (Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))}) =
              Ideal.absNorm v.asIdeal := by
            rw [absNorm_span_natCast, FinPlace.absNorm_eq, hf2]
          exact (ideal_eq_of_le_of_absNorm_eq hle hne hnorm).symm
        have hfix : v.comap (conj P).toRingHom = v := by
          apply HeightOneSpectrum.ext
          have hle : Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} ≤
              (v.comap (conj P).toRingHom).asIdeal := by
            refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
            rw [SetLike.mem_coe, FinPlace.mem_comap_asIdeal, map_natCast]
            exact v.resPrime_mem
          rw [← hv_eq] at hle
          exact (v.isMaximal.eq_of_le (v.comap (conj P).toRingHom).isPrime.ne_top hle).symm
        rw [hfix, hv_eq]
        refine ⟨fun _ => ⟨⟨_, rfl⟩⟩, ?_⟩
        rw [Ideal.span_singleton_mul_span_singleton]
        exact ⟨⟨_, rfl⟩⟩

/-! ### Open local unit subgroups and the ring class group -/

private lemma ultrametric_norm_sum_le {F : Type*} [NormedField F] [IsUltrametricDist F]
    {ι : Type*} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private lemma ultrametric_norm_sub_pow_lt_one {F : Type*} [NormedField F] [IsUltrametricDist F]
    {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have hfac : x ^ (m + 1) - y ^ (m + 1) =
        (x - y) * ∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i) := by
      rw [mul_comm]
      simpa using (geom_sum₂_mul x y (m + 1)).symm
    rw [hfac, norm_mul]
    have hsum : ‖∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i)‖ ≤ 1 := by
      refine ultrametric_norm_sum_le _ _ zero_le_one fun i _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖x‖ ^ i * ‖y‖ ^ (m - i)
          ≤ 1 * 1 := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) hx
            · exact pow_le_one₀ (norm_nonneg _) hy
        _ = 1 := one_mul 1
    calc ‖x - y‖ * ‖∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i)‖
        ≤ ‖x - y‖ * 1 := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = ‖x - y‖ := mul_one _
      _ < 1 := hxy

private lemma ultrametric_norm_eq_one_of_sub_lt_one {F : Type*} [NormedField F] [IsUltrametricDist F]
    {x y : F} (hx : ‖x‖ = 1) (hxy : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y‖ ≤ 1 := by
    have : y = (y - x) + x := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxy.le hx.le)
  have h2 : 1 ≤ ‖y‖ := by
    by_contra hlt
    push Not at hlt
    have : x = y + -(y - x) := by ring
    have hxlt : ‖x‖ < 1 := by
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt ?_)
      rwa [norm_neg]
    linarith
  exact le_antisymm h1 h2

/-- Open unit subgroup at `placeTwo P`: `{x ∈ 𝓞_{v₂}ˣ | ‖x - 1‖ < 1}`. -/
def localUnitTwo (P : GoodPrime) : Subgroup (Place.fin (placeTwo P)).Completionˣ where
  carrier := {x | x ∈ (Place.fin (placeTwo P)).subgroup ∧
    ‖(x : (Place.fin (placeTwo P)).Completion) - 1‖ < 1}
  one_mem' := ⟨(Place.fin (placeTwo P)).subgroup.one_mem, by simp⟩
  mul_mem' {x y} hx hy := by
    refine ⟨(Place.fin (placeTwo P)).subgroup.mul_mem hx.1 hy.1, ?_⟩
    have hy1 : ‖(y : (Place.fin (placeTwo P)).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin _ _).mp hy.1
    have heq : ((x * y : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) - 1 =
        ((x : (Place.fin (placeTwo P)).Completion) - 1) * (y : (Place.fin (placeTwo P)).Completion) +
          ((y : (Place.fin (placeTwo P)).Completion) - 1) := by
      push_cast; ring
    rw [heq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hy.2)
    rw [norm_mul, hy1, mul_one]
    exact hx.2
  inv_mem' {x} hx := by
    refine ⟨(Place.fin (placeTwo P)).subgroup.inv_mem hx.1, ?_⟩
    have hx1 : ‖(x : (Place.fin (placeTwo P)).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin _ _).mp hx.1
    have heq : ((x⁻¹ : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) - 1 =
        -((x : (Place.fin (placeTwo P)).Completion)⁻¹ * ((x : (Place.fin (placeTwo P)).Completion) - 1)) := by
      rw [Units.val_inv_eq_inv_val]
      field_simp [x.ne_zero]
      ring
    rw [heq, norm_neg, norm_mul, norm_inv, hx1, inv_one, one_mul]
    exact hx.2

lemma isOpen_localUnitTwo (P : GoodPrime) :
    IsOpen (localUnitTwo P : Set (Place.fin (placeTwo P)).Completionˣ) := by
  have heq : (localUnitTwo P : Set (Place.fin (placeTwo P)).Completionˣ) =
      ((Place.fin (placeTwo P)).subgroup : Set _) ∩
        (Units.val ⁻¹' Metric.ball (1 : (Place.fin (placeTwo P)).Completion) 1) := by
    ext x
    simp [localUnitTwo, Metric.mem_ball, dist_eq_norm]
  rw [heq]
  exact (Place.fin (placeTwo P)).isOpen_subgroup.inter
    (Metric.isOpen_ball.preimage Units.continuous_val)

private lemma cube_sub_one_mem_placeTwo {P : GoodPrime} (c : 𝓞 (QuadField P))
    (hc : c ∉ (placeTwo P).asIdeal) : c ^ 3 - 1 ∈ (placeTwo P).asIdeal := by
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff c
  rw [placeTwo_asIdeal] at hc ⊢
  rw [mem_span_two_iff] at hc
  have hom : omegaO P ^ 2 = omegaO P - (P.kVal : 𝓞 (QuadField P)) := by
    ext
    change omegaK P ^ 2 = omegaK P - (P.kVal : QuadField P)
    linear_combination omegaK_sq P
  have hom3 : omegaO P ^ 3 =
      -(P.kVal : 𝓞 (QuadField P)) + (1 - (P.kVal : 𝓞 (QuadField P))) * omegaO P := by
    have h : omegaO P ^ 3 = omegaO P * omegaO P ^ 2 := by ring
    rw [h, hom]
    linear_combination hom
  have hexp : ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) ^ 3 - 1 =
      ((m ^ 3 - 3 * m * n ^ 2 * (P.kVal : ℤ) - n ^ 3 * (P.kVal : ℤ) - 1 : ℤ) : 𝓞 (QuadField P)) +
        ((3 * m ^ 2 * n + 3 * m * n ^ 2 + n ^ 3 * (1 - (P.kVal : ℤ)) : ℤ) : 𝓞 (QuadField P)) *
          omegaO P := by
    push_cast
    linear_combination (3 * (m : 𝓞 (QuadField P)) * (n : 𝓞 (QuadField P)) ^ 2) * hom +
      ((n : 𝓞 (QuadField P)) ^ 3) * hom3
  rw [hexp, mem_span_two_iff]
  change ((2 : ℕ) : ℤ) ∣ _ ∧ ((2 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hnot0 : ¬ ((m : ZMod 2) = 0 ∧ (n : ZMod 2) = 0) := by
    rintro ⟨hm0, hn0⟩
    exact hc ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp hm0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp hn0⟩
  obtain ⟨t, ht⟩ := P.kVal_odd
  have hk2 : ((P.kVal : ℤ) : ZMod 2) = 1 := by
    have : (P.kVal : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
    rw [this]; push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul, zero_add]
  push_cast
  have hk2' : (P.kVal : ZMod 2) = 1 := by simpa using hk2
  rw [hk2']
  generalize (m : ZMod 2) = a at hnot0 ⊢
  generalize (n : ZMod 2) = b at hnot0 ⊢
  fin_cases a <;> fin_cases b
  · exact (hnot0 ⟨rfl, rfl⟩).elim
  · decide
  · decide
  · decide

lemma pow_three_mem_localUnitTwo (P : GoodPrime)
    {x : (Place.fin (placeTwo P)).Completionˣ}
    (hx : x ∈ (Place.fin (placeTwo P)).subgroup) :
    x ^ 3 ∈ localUnitTwo P := by
  refine ⟨(Place.fin (placeTwo P)).subgroup.pow_mem hx 3, ?_⟩
  have hx1 : ‖(x : (Place.fin (placeTwo P)).Completion)‖ = 1 :=
    (Place.mem_subgroup_fin _ _).mp hx
  obtain ⟨z, hz⟩ := (Place.denseRange_algebraMap (Place.fin (placeTwo P))).exists_mem_open
    Metric.isOpen_ball ⟨(x : (Place.fin (placeTwo P)).Completion), Metric.mem_ball_self zero_lt_one⟩
  have hxz : ‖algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z -
      (x : (Place.fin (placeTwo P)).Completion)‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hz1 : ‖algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z‖ = 1 :=
    ultrametric_norm_eq_one_of_sub_lt_one hx1 hxz
  have hz_abv : (placeTwo P).abv z = 1 := by
    simpa [Place.norm_algebraMap] using hz1
  obtain ⟨a, b, hab⟩ := (placeTwo P).exists_primeCompl_mul_eq_of_integer z
    (((placeTwo P).abv_le_one_iff z).mp hz_abv.le)
  have hb_not : b.val ∉ (placeTwo P).asIdeal := b.property
  have hb_abv : (placeTwo P).abv (b.val : QuadField P) = 1 :=
    ((placeTwo P).abv_eq_one_iff b.val).mpr hb_not
  have ha_abv : (placeTwo P).abv (a : QuadField P) = 1 := by
    have hmul : (placeTwo P).abv (z * (b.val : QuadField P)) = (placeTwo P).abv (a : QuadField P) :=
      congrArg (placeTwo P).abv hab
    rw [map_mul, hz_abv, hb_abv, mul_one] at hmul
    exact hmul.symm
  have ha_not : a ∉ (placeTwo P).asIdeal := ((placeTwo P).abv_eq_one_iff a).mp ha_abv
  have ha3 : a ^ 3 - 1 ∈ (placeTwo P).asIdeal := cube_sub_one_mem_placeTwo a ha_not
  have hb3 : b.val ^ 3 - 1 ∈ (placeTwo P).asIdeal := cube_sub_one_mem_placeTwo b.val hb_not
  have hab3 : a ^ 3 - b.val ^ 3 ∈ (placeTwo P).asIdeal := by
    have : a ^ 3 - b.val ^ 3 = (a ^ 3 - 1) - (b.val ^ 3 - 1) := by ring
    rw [this]
    exact (placeTwo P).asIdeal.sub_mem ha3 hb3
  have hz3_abv : (placeTwo P).abv (z ^ 3 - 1) < 1 := by
    have hb0 : (b.val : QuadField P) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hb_abv
      norm_num at hb_abv
    have heq : (z ^ 3 - 1) * (b.val : QuadField P) ^ 3 = ((a ^ 3 - b.val ^ 3 : 𝓞 (QuadField P)) : QuadField P) := by
      push_cast
      have h3 : z ^ 3 * (b.val : QuadField P) ^ 3 = (a : QuadField P) ^ 3 := by
        rw [← mul_pow, hab]
      linear_combination h3
    have hlt := ((placeTwo P).abv_lt_one_iff (a ^ 3 - b.val ^ 3)).mpr hab3
    rw [← heq, map_mul, map_pow, hb_abv, one_pow, mul_one] at hlt
    exact hlt
  have hz3_norm : ‖(algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z) ^ 3 - 1‖ < 1 := by
    rw [← map_pow, ← map_one (algebraMap (QuadField P) _), ← map_sub, Place.norm_algebraMap]
    exact hz3_abv
  have hdiff : ‖((x ^ 3 : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) -
      (algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z) ^ 3‖ < 1 := by
    rw [Units.val_pow_eq_pow_val]
    refine ultrametric_norm_sub_pow_lt_one hx1.le hz1.le ?_ 3
    rwa [norm_sub_rev]
  have hdecomp : ((x ^ 3 : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) - 1 =
      (((x ^ 3 : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) -
        (algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z) ^ 3) +
      ((algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z) ^ 3 - 1) := by ring
  rw [hdecomp]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hdiff hz3_norm)

/-- Open unit subgroup at `placeP P`: `{x ∈ 𝓞_{v_p}ˣ | ‖x^(p-1) - 1‖ ≤ ‖p‖}`. -/
def localUnitP (P : GoodPrime) : Subgroup (Place.fin (placeP P)).Completionˣ where
  carrier := {x | x ∈ (Place.fin (placeP P)).subgroup ∧
    ‖(x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1‖ ≤
      ‖(P.p : (Place.fin (placeP P)).Completion)‖}
  one_mem' := ⟨(Place.fin (placeP P)).subgroup.one_mem, by simp⟩
  mul_mem' {x y} hx hy := by
    refine ⟨(Place.fin (placeP P)).subgroup.mul_mem hx.1 hy.1, ?_⟩
    have hy1 : ‖(y : (Place.fin (placeP P)).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin _ _).mp hy.1
    have heq : ((x * y : (Place.fin (placeP P)).Completionˣ) : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1 =
        ((x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1) *
          (y : (Place.fin (placeP P)).Completion) ^ (P.p - 1) +
        ((y : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1) := by
      push_cast; rw [mul_pow]; ring
    rw [heq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy.2)
    rw [norm_mul, norm_pow, hy1, one_pow, mul_one]
    exact hx.2
  inv_mem' {x} hx := by
    refine ⟨(Place.fin (placeP P)).subgroup.inv_mem hx.1, ?_⟩
    have hx1 : ‖(x : (Place.fin (placeP P)).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin _ _).mp hx.1
    have heq : ((x⁻¹ : (Place.fin (placeP P)).Completionˣ) : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1 =
        -(((x : (Place.fin (placeP P)).Completion)⁻¹) ^ (P.p - 1) *
          ((x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1)) := by
      rw [Units.val_inv_eq_inv_val]
      have hne : (x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) ≠ 0 := pow_ne_zero _ x.ne_zero
      rw [inv_pow]
      field_simp [hne]
      ring
    rw [heq, norm_neg, norm_mul, norm_pow, norm_inv, hx1, inv_one, one_pow, one_mul]
    exact hx.2

lemma norm_p_placeP (P : GoodPrime) :
    ‖(P.p : (Place.fin (placeP P)).Completion)‖ = (P.p : ℝ)⁻¹ := by
  have hcast : (P.p : (Place.fin (placeP P)).Completion) =
      algebraMap (QuadField P) (Place.fin (placeP P)).Completion (P.p : QuadField P) := by
    simp
  rw [hcast, Place.norm_algebraMap]
  simpa [placeP_resPrime] using (placeP P).abv_resPrime

lemma isOpen_localUnitP (P : GoodPrime) :
    IsOpen (localUnitP P : Set (Place.fin (placeP P)).Completionˣ) := by
  have heq : (localUnitP P : Set (Place.fin (placeP P)).Completionˣ) =
      ((Place.fin (placeP P)).subgroup : Set _) ∩
        ((fun x : (Place.fin (placeP P)).Completionˣ =>
          (x : (Place.fin (placeP P)).Completion) ^ (P.p - 1)) ⁻¹'
          Metric.closedBall (1 : (Place.fin (placeP P)).Completion)
            ‖(P.p : (Place.fin (placeP P)).Completion)‖) := by
    ext x
    simp [localUnitP, Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  have hne : ‖(P.p : (Place.fin (placeP P)).Completion)‖ ≠ 0 := by
    rw [norm_p_placeP]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr P.ne_zero)
  exact (Place.fin (placeP P)).isOpen_subgroup.inter
    ((IsUltrametricDist.isOpen_closedBall _ hne).preimage
      ((continuous_pow (P.p - 1)).comp Units.continuous_val))

private lemma pow_sub_one_mem_placeP {P : GoodPrime} (c : 𝓞 (QuadField P))
    (hc : c ∉ (placeP P).asIdeal) : c ^ (P.p - 1) - 1 ∈ (placeP P).asIdeal := by
  have : Fact P.p.Prime := ⟨P.prime⟩
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff c
  rw [placeP_asIdeal] at hc ⊢
  rw [mem_span_sqPO_iff] at hc
  have h2c : (2 : 𝓞 (QuadField P)) * ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
      ((2 * m + n : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * sqPO P := by
    have h2om := two_mul_omegaO P
    push_cast
    linear_combination (n : 𝓞 (QuadField P)) * h2om
  have hcong : ((2 : 𝓞 (QuadField P)) * ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P)) ^ (P.p - 1) -
      ((2 * m + n : ℤ) : 𝓞 (QuadField P)) ^ (P.p - 1) ∈ Ideal.span {sqPO P} := by
    rw [h2c]
    have hdiv : ((n : 𝓞 (QuadField P)) * sqPO P) ∣
        (((2 * m + n : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * sqPO P) ^ (P.p - 1) -
          ((2 * m + n : ℤ) : 𝓞 (QuadField P)) ^ (P.p - 1) := by
      have hsub := sub_dvd_pow_sub_pow
        (((2 * m + n : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * sqPO P)
        ((2 * m + n : ℤ) : 𝓞 (QuadField P)) (P.p - 1)
      simpa using hsub
    obtain ⟨w, hw⟩ := hdiv
    rw [hw]
    exact Ideal.mem_span_singleton.mpr ⟨(n : 𝓞 (QuadField P)) * w, by ring⟩
  have hflt : ∀ a : ℤ, ¬ (P.p : ℤ) ∣ a →
      ((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) ∈ Ideal.span {sqPO P} := by
    intro a ha
    have ha0 : (a : ZMod P.p) ≠ 0 := by
      intro h0
      exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a P.p).mp h0)
    have hpow : (a : ZMod P.p) ^ (P.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
    have hdvd : (P.p : ℤ) ∣ a ^ (P.p - 1) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    have heq : (a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1 =
        (P.p : 𝓞 (QuadField P)) * (t : 𝓞 (QuadField P)) := by
      have : ((a ^ (P.p - 1) - 1 : ℤ) : 𝓞 (QuadField P)) =
          (((P.p : ℤ) * t : ℤ) : 𝓞 (QuadField P)) := congrArg Int.cast ht
      simpa using this
    rw [heq]
    have hp_mem : (P.p : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} := by
      have hsq : -(P.p : 𝓞 (QuadField P)) = sqPO P * sqPO P := by rw [← sq, sqPO_sq]
      exact Ideal.mem_span_singleton.mpr ⟨-sqPO P, by linear_combination -hsq⟩
    exact (Ideal.span {sqPO P}).mul_mem_right _ hp_mem
  have hflt1 := hflt (2 * m + n) hc
  have hflt2 : (2 : 𝓞 (QuadField P)) ^ (P.p - 1) - 1 ∈ Ideal.span {sqPO P} := by
    have h2nd : ¬ (P.p : ℤ) ∣ 2 := by
      intro hd
      have hnat : P.p ∣ 2 := by exact_mod_cast hd
      have hle := Nat.le_of_dvd (by norm_num) hnat
      have := P.ge11; omega
    simpa using hflt 2 h2nd
  have hmul_mem : (2 : 𝓞 (QuadField P)) ^ (P.p - 1) *
      (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) ^ (P.p - 1) - 1) ∈
      Ideal.span {sqPO P} := by
    have heq : (2 : 𝓞 (QuadField P)) ^ (P.p - 1) *
        (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) ^ (P.p - 1) - 1) =
        (((2 : 𝓞 (QuadField P)) * ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P)) ^ (P.p - 1) -
          ((2 * m + n : ℤ) : 𝓞 (QuadField P)) ^ (P.p - 1)) +
        (((2 * m + n : ℤ) : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) -
        ((2 : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) := by
      rw [mul_pow]; ring
    rw [heq]
    exact (Ideal.span {sqPO P}).sub_mem ((Ideal.span {sqPO P}).add_mem hcong hflt1) hflt2
  rcases (span_sqPO_isPrime P).mem_or_mem hmul_mem with h2pow | hres
  · exfalso
    have h2in : (2 : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} :=
      (span_sqPO_isPrime P).mem_of_pow_mem _ h2pow
    have h2in' : ((2 : ℤ) : 𝓞 (QuadField P)) + ((0 : ℤ) : 𝓞 (QuadField P)) * omegaO P ∈
        Ideal.span {sqPO P} := by simpa using h2in
    have hd := (mem_span_sqPO_iff (P := P) 2 0).mp h2in'
    have hnat : P.p ∣ 4 := by exact_mod_cast hd
    have hle := Nat.le_of_dvd (by norm_num) hnat
    have := P.ge11; omega
  · exact hres

lemma pow_p_mem_localUnitP (P : GoodPrime)
    {x : (Place.fin (placeP P)).Completionˣ}
    (hx : x ∈ (Place.fin (placeP P)).subgroup) :
    x ^ P.p ∈ localUnitP P := by
  refine ⟨(Place.fin (placeP P)).subgroup.pow_mem hx P.p, ?_⟩
  have hx1 : ‖(x : (Place.fin (placeP P)).Completion)‖ = 1 :=
    (Place.mem_subgroup_fin _ _).mp hx
  -- Step 1: show ‖x^(p-1) - 1‖ < 1 by density of K in K_{v_p}
  set y : (Place.fin (placeP P)).Completion :=
    (x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1
  have hy_lt : ‖y‖ < 1 := by
    obtain ⟨z, hz⟩ := (Place.denseRange_algebraMap (Place.fin (placeP P))).exists_mem_open
      Metric.isOpen_ball ⟨(x : (Place.fin (placeP P)).Completion), Metric.mem_ball_self zero_lt_one⟩
    have hxz : ‖algebraMap (QuadField P) (Place.fin (placeP P)).Completion z -
        (x : (Place.fin (placeP P)).Completion)‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz1 : ‖algebraMap (QuadField P) (Place.fin (placeP P)).Completion z‖ = 1 :=
      ultrametric_norm_eq_one_of_sub_lt_one hx1 hxz
    have hz_abv : (placeP P).abv z = 1 := by
      simpa [Place.norm_algebraMap] using hz1
    obtain ⟨a, b, hab⟩ := (placeP P).exists_primeCompl_mul_eq_of_integer z
      (((placeP P).abv_le_one_iff z).mp hz_abv.le)
    have hb_not : b.val ∉ (placeP P).asIdeal := b.property
    have hb_abv : (placeP P).abv (b.val : QuadField P) = 1 :=
      ((placeP P).abv_eq_one_iff b.val).mpr hb_not
    have ha_abv : (placeP P).abv (a : QuadField P) = 1 := by
      have hmul := congrArg (placeP P).abv hab
      rw [map_mul, hz_abv, hb_abv, mul_one] at hmul
      exact hmul.symm
    have ha_not : a ∉ (placeP P).asIdeal := ((placeP P).abv_eq_one_iff a).mp ha_abv
    have ha_mem := pow_sub_one_mem_placeP a ha_not
    have hb_mem := pow_sub_one_mem_placeP b.val hb_not
    have hab_mem : a ^ (P.p - 1) - b.val ^ (P.p - 1) ∈ (placeP P).asIdeal := by
      have : a ^ (P.p - 1) - b.val ^ (P.p - 1) = (a ^ (P.p - 1) - 1) - (b.val ^ (P.p - 1) - 1) := by
        ring
      rw [this]
      exact (placeP P).asIdeal.sub_mem ha_mem hb_mem
    have hz_pow_abv : (placeP P).abv (z ^ (P.p - 1) - 1) < 1 := by
      have heq : (z ^ (P.p - 1) - 1) * (b.val : QuadField P) ^ (P.p - 1) =
          ((a ^ (P.p - 1) - b.val ^ (P.p - 1) : 𝓞 (QuadField P)) : QuadField P) := by
        push_cast
        have hpow : z ^ (P.p - 1) * (b.val : QuadField P) ^ (P.p - 1) = (a : QuadField P) ^ (P.p - 1) := by
          rw [← mul_pow, hab]
        linear_combination hpow
      have hlt := ((placeP P).abv_lt_one_iff (a ^ (P.p - 1) - b.val ^ (P.p - 1))).mpr hab_mem
      rw [← heq, map_mul, map_pow, hb_abv, one_pow, mul_one] at hlt
      exact hlt
    have hz_pow_norm : ‖(algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1) - 1‖ < 1 := by
      have hcast :
          (algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1) - 1 =
          algebraMap (QuadField P) (Place.fin (placeP P)).Completion (z ^ (P.p - 1) - 1) := by
        simp
      rw [hcast, Place.norm_algebraMap]
      exact hz_pow_abv
    have hdiff : ‖(x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) -
        (algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1)‖ < 1 := by
      refine ultrametric_norm_sub_pow_lt_one hx1.le hz1.le ?_ (P.p - 1)
      rwa [norm_sub_rev]
    have hdecomp : y =
        ((x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) -
          (algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1)) +
        ((algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1) - 1) := by
      dsimp [y]; ring
    rw [hdecomp]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hdiff hz_pow_norm)
  -- Step 2: since e(v_p) = 2 and ‖y‖ < 1, we have ‖y‖^2 ≤ ‖p‖
  have hy2 : ‖y‖ ^ 2 ≤ ‖(P.p : (Place.fin (placeP P)).Completion)‖ := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · set yu : (Place.fin (placeP P)).Completionˣ := Units.mk0 y hy0
      set n : ℤ := (placeP P).ord yu
      have hnorm : ‖y‖ = (placeP P).step ^ (-n) := (placeP P).norm_eq yu
      have hstep : 1 < (placeP P).step := (placeP P).one_lt_step
      have hn_pos : 1 ≤ n := by
        have hlt : (placeP P).step ^ (-n) < (placeP P).step ^ (0 : ℤ) := by
          simpa [hnorm] using hy_lt
        have hneg : -n < 0 := (zpow_lt_zpow_iff_right₀ hstep).mp hlt
        omega
      have hle : (placeP P).step ^ (-n) ≤ (placeP P).step ^ (-1 : ℤ) :=
        (zpow_le_zpow_iff_right₀ hstep).mpr (by omega)
      rw [norm_p_placeP]
      calc ‖y‖ ^ 2
          = ((placeP P).step ^ (-n)) ^ 2 := by rw [hnorm]
        _ ≤ ((placeP P).step ^ (-1 : ℤ)) ^ 2 := by
            gcongr
        _ = ((placeP P).step ^ (placeP P).e)⁻¹ := by
            rw [placeP_e, zpow_neg_one, inv_pow]
        _ = (P.p : ℝ)⁻¹ := by
            rw [(placeP P).step_pow_e, placeP_resPrime]
  -- Step 3: expand ((x^p)^(p-1) - 1) = (1 + y)^p - 1 via binomial theorem
  have hbin : ((x ^ P.p : (Place.fin (placeP P)).Completionˣ) : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1 =
      (∑ k ∈ Finset.Ico 1 P.p, y ^ k * (P.p.choose k : (Place.fin (placeP P)).Completion)) + y ^ P.p := by
    have hpow : ((x ^ P.p : (Place.fin (placeP P)).Completionˣ) : (Place.fin (placeP P)).Completion) ^ (P.p - 1) =
        (y + 1) ^ P.p := by
      rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul]
      dsimp [y]; ring
    rw [hpow, add_pow]
    have hsplit : Finset.range (P.p + 1) = insert P.p (insert 0 (Finset.Ico 1 P.p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := P.pos
      omega
    rw [hsplit, Finset.sum_insert (by simp; have := P.pos; omega),
      Finset.sum_insert (by simp)]
    simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, pow_zero, Nat.choose_zero_right]
    ring
  rw [hbin]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine ultrametric_norm_sum_le _ _ (norm_nonneg _) fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hnd_fac : ∀ m < P.p, ¬ P.p ∣ m.factorial := by
      intro m hm
      induction m with
      | zero =>
        intro hd
        have := Nat.le_of_dvd one_pos hd
        have := P.ge11; omega
      | succ m ih =>
        rw [Nat.factorial_succ]
        intro hd
        rcases P.prime.dvd_mul.mp hd with h1 | h2
        · have := Nat.le_of_dvd (Nat.succ_pos m) h1; omega
        · exact ih (by omega) h2
    have hdvd_choose : P.p ∣ P.p.choose k := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (le_of_lt hk.2)
      have hp_dvd : P.p ∣ P.p.factorial := Nat.dvd_factorial P.pos le_rfl
      rw [← hfac] at hp_dvd
      have hnd1 : ¬ P.p ∣ k.factorial := hnd_fac k hk.2
      have hnd2 : ¬ P.p ∣ (P.p - k).factorial := hnd_fac (P.p - k) (by omega)
      rcases P.prime.dvd_mul.mp hp_dvd with h1 | h2
      · exact (P.prime.dvd_mul.mp h1).resolve_right hnd1
      · exact (hnd2 h2).elim
    obtain ⟨c, hc⟩ := hdvd_choose
    have hc_norm : ‖(c : (Place.fin (placeP P)).Completion)‖ ≤ 1 := by
      have hcast : (c : (Place.fin (placeP P)).Completion) =
          algebraMap (QuadField P) _ ((c : 𝓞 (QuadField P)) : QuadField P) := by simp
      rw [hcast, Place.norm_algebraMap]
      exact (placeP P).abv_le_one (c : 𝓞 (QuadField P))
    rw [hc, Nat.cast_mul, norm_mul, norm_mul, norm_pow]
    calc ‖y‖ ^ k * (‖(P.p : (Place.fin (placeP P)).Completion)‖ * ‖(c : (Place.fin (placeP P)).Completion)‖)
        ≤ 1 * (‖(P.p : (Place.fin (placeP P)).Completion)‖ * 1) := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hy_lt.le
      _ = ‖(P.p : (Place.fin (placeP P)).Completion)‖ := by ring
  · rw [norm_pow]
    calc ‖y‖ ^ P.p
        = ‖y‖ ^ 2 * ‖y‖ ^ (P.p - 2) := by
          rw [← pow_add, show 2 + (P.p - 2) = P.p by have := P.ge11; omega]
      _ ≤ ‖(P.p : (Place.fin (placeP P)).Completion)‖ * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hy_lt.le
      _ = ‖(P.p : (Place.fin (placeP P)).Completion)‖ := mul_one _

/-- The open local unit box `U_p ≤ Idele (QuadField P)` corresponding to the order `ℤ[p√(-p)]`. -/
def ringLocalBox (P : GoodPrime) : Subgroup (Idele (QuadField P)) where
  carrier := {x | x ∈ Idele.level ∅ ∧
    x (.fin (placeTwo P)) ∈ localUnitTwo P ∧
    x (.fin (placeP P)) ∈ localUnitP P}
  one_mem' := ⟨(Idele.level ∅).one_mem, (localUnitTwo P).one_mem, (localUnitP P).one_mem⟩
  mul_mem' hx hy := ⟨(Idele.level ∅).mul_mem hx.1 hy.1,
    (localUnitTwo P).mul_mem hx.2.1 hy.2.1,
    (localUnitP P).mul_mem hx.2.2 hy.2.2⟩
  inv_mem' hx := ⟨(Idele.level ∅).inv_mem hx.1,
    (localUnitTwo P).inv_mem hx.2.1,
    (localUnitP P).inv_mem hx.2.2⟩

lemma isOpen_ringLocalBox (P : GoodPrime) :
    IsOpen (ringLocalBox P : Set (Idele (QuadField P))) := by
  have heq : (ringLocalBox P : Set (Idele (QuadField P))) =
      ((Idele.level (K := QuadField P) ∅ : Set _) ∩
        (Idele.eval (.fin (placeTwo P)) ⁻¹' (localUnitTwo P : Set _))) ∩
        (Idele.eval (.fin (placeP P)) ⁻¹' (localUnitP P : Set _)) := by
    ext x
    simp [ringLocalBox, Set.mem_inter_iff, and_assoc]
  rw [heq]
  exact ((Idele.isOpen_level ∅).inter
    ((isOpen_localUnitTwo P).preimage (Idele.continuous_eval _))).inter
    ((isOpen_localUnitP P).preimage (Idele.continuous_eval _))

lemma ringLocalBox_le_level_empty (P : GoodPrime) :
    ringLocalBox P ≤ Idele.level ∅ :=
  fun _ hx => hx.1

lemma pow_three_mul_p_mem_ringLocalBox (P : GoodPrime) {y : Idele (QuadField P)}
    (hy : y ∈ Idele.level ∅) :
    y ^ (3 * P.p) ∈ ringLocalBox P := by
  refine ⟨(Idele.level ∅).pow_mem hy _, ?_, ?_⟩
  · rw [Idele.pow_apply, pow_mul]
    exact (localUnitTwo P).pow_mem
      (pow_three_mem_localUnitTwo P (Idele.mem_level.mp hy (.fin (placeTwo P)) (by simp))) _
  · rw [Idele.pow_apply, mul_comm, pow_mul]
    exact (localUnitP P).pow_mem
      (pow_p_mem_localUnitP P (Idele.mem_level.mp hy (.fin (placeP P)) (by simp))) _

/-- The open subgroup `diag(Kˣ) ⊔ U_p ≤ Idele (QuadField P)` defining the ring class group
of `ℤ[p√(-p)]`. -/
def ringOpenSubgroup (P : GoodPrime) : Subgroup (Idele (QuadField P)) :=
  Idele.diag.range ⊔ ringLocalBox P

lemma diag_range_le_ringOpenSubgroup (P : GoodPrime) :
    Idele.diag.range ≤ ringOpenSubgroup P :=
  le_sup_left

lemma ringLocalBox_le_ringOpenSubgroup (P : GoodPrime) :
    ringLocalBox P ≤ ringOpenSubgroup P :=
  le_sup_right

lemma isOpen_ringOpenSubgroup (P : GoodPrime) :
    IsOpen (ringOpenSubgroup P : Set (Idele (QuadField P))) :=
  (ringOpenSubgroup P).isOpen_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_ringLocalBox P).mem_nhds (ringLocalBox P).one_mem)
      (ringLocalBox_le_ringOpenSubgroup P))

/-- The finite abelian ring class group of the order `ℤ[p√(-p)]`. -/
abbrev RingClassGroup (P : GoodPrime) :=
  Idele (QuadField P) ⧸ ringOpenSubgroup P

instance (P : GoodPrime) : (ringOpenSubgroup P).FiniteIndex :=
  Idele.finiteIndex (isOpen_ringOpenSubgroup P) (diag_range_le_ringOpenSubgroup P)

instance (P : GoodPrime) : Fintype (RingClassGroup P) :=
  Fintype.ofFinite (RingClassGroup P)

/-- The class in `RingClassGroup P` of a finite place `v` (via its uniformizer). -/
def classOfPlace (P : GoodPrime) (v : FinPlace (QuadField P)) : RingClassGroup P :=
  QuotientGroup.mk (Idele.single (.fin v) v.uniformizer)

private lemma nat_diag_mem_localUnitTwo (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2) :
    Idele.diag (Units.mk0 (q : QuadField P) (Nat.cast_ne_zero.mpr hq_prime.ne_zero))
      (.fin (placeTwo P)) ∈ localUnitTwo P := by
  have hodd : Odd q := hq_prime.odd_of_ne_two hq2
  obtain ⟨k, hk⟩ := hodd
  have hq_not : (q : 𝓞 (QuadField P)) ∉ (placeTwo P).asIdeal := by
    rw [(placeTwo P).prime_mem_iff q hq_prime, placeTwo_resPrime]
    exact hq2.symm
  have hsub : ((q : 𝓞 (QuadField P)) - 1) ∈ (placeTwo P).asIdeal := by
    rw [placeTwo_asIdeal, Ideal.mem_span_singleton]
    refine ⟨(k : 𝓞 (QuadField P)), ?_⟩
    have : (q : 𝓞 (QuadField P)) = 2 * (k : 𝓞 (QuadField P)) + 1 := by exact_mod_cast hk
    rw [this]; ring
  refine ⟨(Place.mem_subgroup_fin _ _).mpr ?_, ?_⟩
  · rw [Idele.diag_apply_val, Units.val_mk0, Place.norm_algebraMap]
    exact ((placeTwo P).abv_eq_one_iff (q : 𝓞 (QuadField P))).mpr hq_not
  · rw [Idele.diag_apply_val, Units.val_mk0, ← map_one (algebraMap (QuadField P) _), ← map_sub,
      Place.norm_algebraMap]
    exact ((placeTwo P).abv_lt_one_iff ((q : 𝓞 (QuadField P)) - 1)).mpr hsub

private lemma nat_diag_mem_localUnitP (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hqp : q ≠ P.p) :
    Idele.diag (Units.mk0 (q : QuadField P) (Nat.cast_ne_zero.mpr hq_prime.ne_zero))
      (.fin (placeP P)) ∈ localUnitP P := by
  have : Fact P.p.Prime := ⟨P.prime⟩
  have hq_not : (q : 𝓞 (QuadField P)) ∉ (placeP P).asIdeal := by
    rw [(placeP P).prime_mem_iff q hq_prime, placeP_resPrime]
    exact hqp.symm
  have hq0 : (q : ZMod P.p) ≠ 0 := by
    intro h0
    have hd : P.p ∣ q := (ZMod.natCast_eq_zero_iff q P.p).mp h0
    rcases (Nat.dvd_prime hq_prime).mp hd with h1 | hEq
    · exact P.prime.ne_one h1
    · exact hqp hEq.symm
  have hflt : (q : ZMod P.p) ^ (P.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hdvd : (P.p : ℤ) ∣ (q : ℤ) ^ (P.p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hflt, sub_self]
  obtain ⟨t, ht⟩ := hdvd
  have hsub_mem : ((q : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) ∈ (placeP P).asIdeal ^ 2 := by
    rw [placeP_asIdeal_sq, Ideal.mem_span_singleton]
    refine ⟨(t : 𝓞 (QuadField P)), ?_⟩
    have : (((q : ℤ) ^ (P.p - 1) - 1 : ℤ) : 𝓞 (QuadField P)) =
        (((P.p : ℤ) * t : ℤ) : 𝓞 (QuadField P)) := congrArg Int.cast ht
    simpa using this
  refine ⟨(Place.mem_subgroup_fin _ _).mpr ?_, ?_⟩
  · rw [Idele.diag_apply_val, Units.val_mk0, Place.norm_algebraMap]
    exact ((placeP P).abv_eq_one_iff (q : 𝓞 (QuadField P))).mpr hq_not
  · rw [Idele.diag_apply_val, Units.val_mk0]
    have hcast :
        (algebraMap (QuadField P) (Place.fin (placeP P)).Completion (q : QuadField P)) ^ (P.p - 1) - 1 =
        algebraMap (QuadField P) (Place.fin (placeP P)).Completion ((q : QuadField P) ^ (P.p - 1) - 1) := by
      simp
    rw [hcast, Place.norm_algebraMap, norm_p_placeP]
    have hle := ((placeP P).mem_pow_iff ((q : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) 2).mp hsub_mem
    have hstep : (placeP P).step ^ (-(2 : ℤ)) = (P.p : ℝ)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((placeP P).e : ℤ) from by rw [placeP_e]; rfl,
        zpow_natCast, (placeP P).step_pow_e, placeP_resPrime]
    simpa [hstep] using hle

theorem splitPlace_mul_eq_one (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    classOfPlace P (splitPlace₁ P hq) * classOfPlace P (splitPlace₂ P hq) = 1 := by
  set w₁ := splitPlace₁ P hq
  set w₂ := splitPlace₂ P hq
  set x : Idele (QuadField P) :=
    Idele.single (.fin w₁) w₁.uniformizer * Idele.single (.fin w₂) w₂.uniformizer
  set qU : (QuadField P)ˣ := Units.mk0 (q : QuadField P) (Nat.cast_ne_zero.mpr hq.1.ne_zero)
  set d : Idele (QuadField P) := Idele.diag qU
  change QuotientGroup.mk x = (1 : RingClassGroup P)
  rw [QuotientGroup.eq_one_iff]
  have hu_ideal : Idele.ideal (x / d) = 1 := by
    rw [map_div, div_eq_one]
    apply Idele.ideal_ext
    intro (v : FinPlace (QuadField P))
    rw [Idele.count_ideal, Idele.count_ideal]
    have hdiag_eq : FractionalIdeal.spanSingleton (𝓞 (QuadField P))⁰ (qU : QuadField P) =
        ((w₁.asIdeal * w₂.asIdeal : Ideal (𝓞 (QuadField P))) :
          FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) := by
      rw [splitPlace_mul_asIdeal P hq]
      change FractionalIdeal.spanSingleton (𝓞 (QuadField P))⁰ ((q : 𝓞 (QuadField P)) : QuadField P) = _
      rw [FractionalIdeal.coeIdeal_span_singleton]
    have hcount_d : FractionalIdeal.count (QuadField P) v
        (FractionalIdeal.spanSingleton (𝓞 (QuadField P))⁰ (qU : QuadField P)) =
        (if v = w₁ then 1 else 0) + (if v = w₂ then 1 else 0) := by
      rw [hdiag_eq, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.count_mul _ _ (FractionalIdeal.coeIdeal_ne_zero.mpr w₁.ne_bot)
          (FractionalIdeal.coeIdeal_ne_zero.mpr w₂.ne_bot),
        FractionalIdeal.count_maximal, FractionalIdeal.count_maximal]
      simp only [eq_comm]
    have hord_d : v.ord (d (.fin v)) = (if v = w₁ then 1 else 0) + (if v = w₂ then 1 else 0) := by
      rw [← Idele.count_ideal, Idele.ideal_diag]
      simpa [toPrincipalIdeal] using hcount_d
    have hord_x : v.ord (x (.fin v)) = (if v = w₁ then 1 else 0) + (if v = w₂ then 1 else 0) := by
      dsimp [x]
      rw [FinPlace.ord_mul]
      congr 1
      · by_cases h1 : v = w₁
        · subst h1; simp
        · simp [Idele.single_ne (mt Place.fin.inj h1), h1]
      · by_cases h2 : v = w₂
        · subst h2; simp
        · simp [Idele.single_ne (mt Place.fin.inj h2), h2]
    rw [hord_x, hord_d]
  have hu_level : x / d ∈ Idele.level ∅ := (Idele.ideal_eq_one _).mp hu_ideal
  have hw₁_ne2 : placeTwo P ≠ w₁ := by
    intro h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [placeTwo_resPrime, splitPlace₁_resPrime] at this
    exact hq.2.1 this.symm
  have hw₂_ne2 : placeTwo P ≠ w₂ := by
    intro h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [placeTwo_resPrime, splitPlace₂_resPrime] at this
    exact hq.2.1 this.symm
  have hw₁_nep : placeP P ≠ w₁ := by
    intro h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [placeP_resPrime, splitPlace₁_resPrime] at this
    exact hq.2.2.1 this.symm
  have hw₂_nep : placeP P ≠ w₂ := by
    intro h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [placeP_resPrime, splitPlace₂_resPrime] at this
    exact hq.2.2.1 this.symm
  have hu_box : x / d ∈ ringLocalBox P := by
    refine ⟨hu_level, ?_, ?_⟩
    · have hx2 : x (.fin (placeTwo P)) = 1 := by
        dsimp [x]
        rw [Idele.single_ne (mt Place.fin.inj hw₁_ne2),
          Idele.single_ne (mt Place.fin.inj hw₂_ne2), mul_one]
      change (x / d) (.fin (placeTwo P)) ∈ localUnitTwo P
      rw [show (x / d) (.fin (placeTwo P)) = x (.fin (placeTwo P)) / d (.fin (placeTwo P)) from rfl,
        hx2, one_div]
      exact (localUnitTwo P).inv_mem (nat_diag_mem_localUnitTwo P hq.1 hq.2.1)
    · have hxp : x (.fin (placeP P)) = 1 := by
        dsimp [x]
        rw [Idele.single_ne (mt Place.fin.inj hw₁_nep),
          Idele.single_ne (mt Place.fin.inj hw₂_nep), mul_one]
      change (x / d) (.fin (placeP P)) ∈ localUnitP P
      rw [show (x / d) (.fin (placeP P)) = x (.fin (placeP P)) / d (.fin (placeP P)) from rfl,
        hxp, one_div]
      exact (localUnitP P).inv_mem (nat_diag_mem_localUnitP P hq.1 hq.2.2.1)
  have hmul : x = d * (x / d) := (mul_div_cancel d x).symm
  rw [hmul]
  exact (ringOpenSubgroup P).mul_mem (diag_range_le_ringOpenSubgroup P ⟨qU, rfl⟩)
    (ringLocalBox_le_ringOpenSubgroup P hu_box)

/-! ### Odd cardinality of `RingClassGroup P` -/

private lemma comap_conj_invol (P : GoodPrime) (v : FinPlace (QuadField P)) :
    (v.comap (conj P).toRingHom).comap (conj P).toRingHom = v := by
  rw [← FinPlace.comap_comp]
  have hcomp : (conj P).toRingHom.comp (conj P).toRingHom = RingHom.id (QuadField P) :=
    RingHom.ext (conj_conj P)
  rw [hcomp, FinPlace.comap_id]

private lemma e_comap_conj (P : GoodPrime) (v : FinPlace (QuadField P)) :
    (v.comap (conj P).toRingHom).e = v.e := by
  have h1 : (v.comap (conj P).toRingHom).e ∣ v.e :=
    ⟨v.relE (conj P).toRingHom, FinPlace.e_eq rfl⟩
  have h2 : v.e ∣ (v.comap (conj P).toRingHom).e := by
    have h := FinPlace.e_eq (i := (conj P).toRingHom) (w := v.comap (conj P).toRingHom)
      (v := v) (comap_conj_invol P v)
    exact ⟨_, h⟩
  exact Nat.dvd_antisymm h1 h2

private lemma step_comap_conj (P : GoodPrime) (v : FinPlace (QuadField P)) :
    (v.comap (conj P).toRingHom).step = v.step := by
  simp only [FinPlace.step, FinPlace.resPrime_comap, e_comap_conj]

private lemma ord_map_conj (P : GoodPrime) (x : Idele (QuadField P))
    (v : FinPlace (QuadField P)) :
    v.ord (Idele.map (conj P).toRingHom x (.fin v)) =
      (v.comap (conj P).toRingHom).ord (x (.fin (v.comap (conj P).toRingHom))) := by
  rw [FinPlace.ord_eq_iff, Idele.map_apply_of (FinPlace.«over» rfl), Place.norm_mapUnits,
    FinPlace.norm_eq, step_comap_conj]

private lemma classGroup_mk0_eq_one_of_isPrincipal {P : GoodPrime}
    {I : (Ideal (𝓞 (QuadField P)))⁰} (h : (I : Ideal (𝓞 (QuadField P))).IsPrincipal) :
    ClassGroup.mk0 I = 1 := by
  rw [← ClassGroup.mk_mk0 (K := QuadField P), ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff]
  obtain ⟨a, ha⟩ := h
  have ha0 : a ≠ 0 := by
    intro h0
    simp only [h0, Submodule.span_zero_singleton] at ha
    exact (nonZeroDivisors.ne_zero I.2) ha
  refine ⟨Units.mk0 (a : QuadField P) (fun h0 => ha0 (Subtype.ext h0)), ?_⟩
  rw [FractionalIdeal.coe_mk0, Units.val_mk0, ha, FractionalIdeal.coeIdeal_span_singleton]

private lemma classGroup_prod_conj_invariant (P : GoodPrime) :
    ∀ n : ℕ, ∀ (S : Finset (FinPlace (QuadField P))) (f : FinPlace (QuadField P) → ℤ),
      S.card ≤ n →
      (∀ v ∈ S, v.comap (conj P).toRingHom ∈ S) →
      (∀ v ∈ S, f (v.comap (conj P).toRingHom) = f v) →
      ∏ v ∈ S, ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ f v = 1 := by
  intro n
  induction n with
  | zero =>
    intro S f hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [hS]
  | succ n ih =>
    intro S f hcard hclosed hinv
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · set w := v.comap (conj P).toRingHom
      have hw : w ∈ S := hclosed v hv
      have hwv : w.comap (conj P).toRingHom = v := comap_conj_invol P v
      by_cases hvw : w = v
      · have hprin : v.asIdeal.IsPrincipal := (finPlace_conj_principal P v).1 hvw
        have hmk1 : ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ = 1 :=
          classGroup_mk0_eq_one_of_isPrincipal hprin
        rw [← Finset.mul_prod_erase S _ hv, hmk1, one_zpow, one_mul]
        refine ih (S.erase v) f ?_ ?_ ?_
        · have hlt : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hv
          omega
        · intro u hu
          rw [Finset.mem_erase] at hu ⊢
          refine ⟨?_, hclosed u hu.2⟩
          intro heq
          apply hu.1
          have := congrArg (fun z => z.comap (conj P).toRingHom) heq
          rw [comap_conj_invol] at this
          exact this.trans hvw
        · intro u hu
          exact hinv u (Finset.mem_of_mem_erase hu)
      · have hprin : (v.asIdeal * w.asIdeal).IsPrincipal := (finPlace_conj_principal P v).2
        have hmk1 : ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ *
            ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ = 1 := by
          rw [← map_mul]
          exact classGroup_mk0_eq_one_of_isPrincipal hprin
        have hw_er : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hvw, hw⟩
        rw [← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase (S.erase v) _ hw_er]
        have hfvw : f w = f v := hinv v hv
        rw [hfvw, ← mul_assoc, ← mul_zpow, hmk1, one_zpow, one_mul]
        refine ih ((S.erase v).erase w) f ?_ ?_ ?_
        · have h1 : ((S.erase v).erase w).card < (S.erase v).card :=
            Finset.card_erase_lt_of_mem hw_er
          have h2 : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hv
          omega
        · intro u hu
          rw [Finset.mem_erase, Finset.mem_erase] at hu ⊢
          refine ⟨?_, ?_, hclosed u hu.2.2⟩
          · intro heq
            apply hu.2.1
            have := congrArg (fun z => z.comap (conj P).toRingHom) heq
            rw [comap_conj_invol, hwv] at this
            exact this
          · intro heq
            apply hu.1
            have := congrArg (fun z => z.comap (conj P).toRingHom) heq
            rw [comap_conj_invol] at this
            exact this
        · intro u hu
          exact hinv u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))

private lemma classMap_eq_one_of_conj_invariant (P : GoodPrime) (x : Idele (QuadField P))
    (h : ∀ v : FinPlace (QuadField P),
      v.ord (x (.fin v)) = (v.comap (conj P).toRingHom).ord (x (.fin (v.comap (conj P).toRingHom)))) :
    Idele.classMap x = 1 := by
  have hfin : {v : FinPlace (QuadField P) | v.ord (x (.fin v)) ≠ 0}.Finite := by
    have hev := Place.eventually_iff_fin.mp x.2
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun v hv => by
      intro hmem
      exact hv (Idele.mem_subgroup_ord.mpr hmem)
  set S : Finset (FinPlace (QuadField P)) := hfin.toFinset
  have hideal : Idele.ideal x =
      ∏ v ∈ S, FractionalIdeal.mk0 (QuadField P)
        ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ v.ord (x (.fin v)) := by
    apply Idele.ideal_ext
    intro (w : FinPlace (QuadField P))
    rw [Idele.count_ideal]
    have hprod_count : ∀ T : Finset (FinPlace (QuadField P)),
        FractionalIdeal.count (QuadField P) w
          ((∏ v ∈ T, FractionalIdeal.mk0 (QuadField P)
            ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ v.ord (x (.fin v)) :
            (FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P))ˣ) :
            FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
          if w ∈ T then w.ord (x (.fin w)) else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        simp [FractionalIdeal.count_one]
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha, Units.val_mul,
          FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _), ih,
          Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0, FractionalIdeal.count_zpow,
          FractionalIdeal.count_maximal]
        by_cases hwa : w = a
        · subst hwa
          simp [ha]
        · have haw : a ≠ w := Ne.symm hwa
          simp [hwa, haw]
    rw [hprod_count S]
    by_cases hw : w ∈ S
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      have hnot : ¬ w.ord (x (.fin w)) ≠ 0 := by
        intro hne
        exact hw (hfin.mem_toFinset.mpr hne)
      exact not_not.mp hnot
  rw [Idele.classMap, MonoidHom.comp_apply, hideal, map_prod]
  simp_rw [map_zpow, ClassGroup.mk_mk0]
  refine classGroup_prod_conj_invariant P S.card S (fun v => v.ord (x (.fin v))) le_rfl ?_ ?_
  · intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    change (v.comap (conj P).toRingHom).ord (x (.fin (v.comap (conj P).toRingHom))) ≠ 0
    rw [← h v]
    exact hv
  · intro v _
    exact (h v).symm

private lemma classGroup_sq_eq_one_imp (P : GoodPrime)
    (c : ClassGroup (𝓞 (QuadField P))) (hc : c ^ 2 = 1) : c = 1 := by
  obtain ⟨x, rfl⟩ := Idele.classMap_surjective c
  set y : Idele (QuadField P) := Idele.map (conj P).toRingHom x
  have hxy : Idele.classMap (x * y) = 1 := by
    apply classMap_eq_one_of_conj_invariant P (x * y)
    intro v
    change v.ord (x (.fin v) * y (.fin v)) =
      (v.comap (conj P).toRingHom).ord
        (x (.fin (v.comap (conj P).toRingHom)) * y (.fin (v.comap (conj P).toRingHom)))
    rw [FinPlace.ord_mul, FinPlace.ord_mul, ord_map_conj, ord_map_conj, comap_conj_invol, add_comm]
  have hyc : Idele.classMap y = Idele.classMap x := by
    have hmul : Idele.classMap x * Idele.classMap y = 1 := by rwa [← map_mul]
    have hinv : Idele.classMap y = (Idele.classMap x)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hself : (Idele.classMap x)⁻¹ = Idele.classMap x := by
      have h2 : Idele.classMap x * Idele.classMap x = 1 := by simpa [sq] using hc
      exact (eq_inv_of_mul_eq_one_left h2).symm
    rw [hinv, hself]
  have hdiv_ker : y / x ∈ (Idele.classMap (K := QuadField P)).ker := by
    change Idele.classMap (y / x) = 1
    rw [map_div, hyc, div_self']
  rw [Idele.ker_classMap] at hdiv_ker
  obtain ⟨u, hu, _, ⟨γ, rfl⟩, hγeq⟩ := Subgroup.mem_sup.mp hdiv_ker
  -- u * Idele.diag γ = y / x
  have hmap_invol : ∀ z : Idele (QuadField P),
      Idele.map (conj P).toRingHom (Idele.map (conj P).toRingHom z) = z := by
    intro z
    rw [← MonoidHom.comp_apply, ← Idele.map_comp]
    have hcomp : (conj P).toRingHom.comp (conj P).toRingHom = RingHom.id (QuadField P) :=
      RingHom.ext (conj_conj P)
    rw [hcomp, Idele.map_id]; rfl
  have hmap_yx : Idele.map (conj P).toRingHom (y / x) = x / y := by
    rw [map_div, hmap_invol]
  have hconj_eq : Idele.map (conj P).toRingHom u * Idele.diag (Units.map (conj P).toMonoidHom γ) =
      x / y := by
    have := congrArg (Idele.map (conj P).toRingHom) hγeq
    rw [map_mul, Idele.map_diag, hmap_yx] at this
    exact this
  have hprod_one : (u * Idele.map (conj P).toRingHom u) *
      Idele.diag (γ * Units.map (conj P).toMonoidHom γ) = 1 := by
    calc (u * Idele.map (conj P).toRingHom u) *
          Idele.diag (γ * Units.map (conj P).toMonoidHom γ)
        = (u * Idele.diag γ) *
            (Idele.map (conj P).toRingHom u * Idele.diag (Units.map (conj P).toMonoidHom γ)) := by
          rw [map_mul, mul_mul_mul_comm]
      _ = (y / x) * (x / y) := by rw [hγeq, hconj_eq]
      _ = 1 := by rw [div_mul_div_cancel', div_self']
  have hu_conj : Idele.map (conj P).toRingHom u ∈ Idele.level ∅ := by
    have := (Idele.map_mem_level (conj P).toRingHom ∅ u).mpr hu
    simpa using this
  have hdiag_level : Idele.diag (γ * Units.map (conj P).toMonoidHom γ) ∈ Idele.level ∅ := by
    have hinv : Idele.diag (γ * Units.map (conj P).toMonoidHom γ) =
        (u * Idele.map (conj P).toRingHom u)⁻¹ := eq_inv_of_mul_eq_one_right hprod_one
    rw [hinv]
    exact (Idele.level ∅).inv_mem ((Idele.level ∅).mul_mem hu hu_conj)
  set Nγ : (QuadField P)ˣ := γ * Units.map (conj P).toMonoidHom γ
  have hNγ_int : IsIntegral ℤ (Nγ : QuadField P) := by
    have h := (FinPlace.isIntegral_iff (K := QuadField P) (Nγ : QuadField P)).mpr fun v => by
      have hv := Idele.mem_level.mp hdiag_level (.fin v) (by simp)
      rw [Place.mem_subgroup_fin, Idele.diag_apply_val, Place.norm_algebraMap] at hv
      exact hv.le
    convert h
    exact Algebra.algebra_ext _ _ fun n => by simp
  have hNγ_inv_int : IsIntegral ℤ ((Nγ⁻¹ : (QuadField P)ˣ) : QuadField P) := by
    have h := (FinPlace.isIntegral_iff (K := QuadField P)
      ((Nγ⁻¹ : (QuadField P)ˣ) : QuadField P)).mpr fun v => by
      have hv := Idele.mem_level.mp ((Idele.level ∅).inv_mem hdiag_level) (.fin v) (by simp)
      rw [← map_inv, Place.mem_subgroup_fin, Idele.diag_apply_val, Place.norm_algebraMap] at hv
      exact hv.le
    convert h
    exact Algebra.algebra_ext _ _ fun n => by simp
  have hNγ_unit : IsUnit (⟨(Nγ : QuadField P), hNγ_int⟩ : 𝓞 (QuadField P)) := by
    refine ⟨⟨⟨(Nγ : QuadField P), hNγ_int⟩, ⟨((Nγ⁻¹ : (QuadField P)ˣ) : QuadField P), hNγ_inv_int⟩,
      ?_, ?_⟩, rfl⟩
    · ext; exact Nγ.mul_inv
    · ext; exact Nγ.inv_mul
  have hNγ_val : (Nγ : QuadField P) =
      ((reQ (γ : QuadField P) ^ 2 + (P.p : ℚ) * imQ (γ : QuadField P) ^ 2 : ℚ) : QuadField P) := by
    change (γ : QuadField P) * conj P (γ : QuadField P) = _
    exact mul_conj (γ : QuadField P)
  have hNγ_one : Nγ = 1 := by
    obtain ⟨uO, huO⟩ := hNγ_unit
    rcases ringOfIntegers_unit_eq_one_or_neg_one uO with h1 | hm1
    · apply Units.ext
      exact congrArg (fun z : 𝓞 (QuadField P) => (z : QuadField P)) (huO.symm.trans h1)
    · exfalso
      have hneg : (Nγ : QuadField P) = -1 :=
        congrArg (fun z : 𝓞 (QuadField P) => (z : QuadField P)) (huO.symm.trans hm1)
      rw [hNγ_val] at hneg
      have hre := congrArg reQ hneg
      rw [reQ_ratCast, map_neg, reQ_one] at hre
      have hp : (0 : ℚ) ≤ (P.p : ℚ) := Nat.cast_nonneg _
      have hpos : (0 : ℚ) ≤ reQ (γ : QuadField P) ^ 2 + (P.p : ℚ) * imQ (γ : QuadField P) ^ 2 := by
        positivity
      linarith
  -- Hilbert 90: find β : (QuadField P)ˣ with γ = β / conj(β)
  have h90 : ∃ β : (QuadField P)ˣ, γ = β / Units.map (conj P).toMonoidHom β := by
    by_cases hgm1 : (γ : QuadField P) = -1
    · refine ⟨Units.mk0 (sqP P) (sqP_ne_zero P), ?_⟩
      apply Units.ext
      rw [Units.val_div_eq_div_val, Units.coe_map, Units.val_mk0, hgm1]
      change -1 = sqP P / conj P (sqP P)
      rw [conj_sqP, div_neg, div_self (sqP_ne_zero P)]
    · have hne0 : (1 : QuadField P) + (γ : QuadField P) ≠ 0 := by
        intro h0
        exact hgm1 (eq_neg_of_add_eq_zero_right h0)
      refine ⟨Units.mk0 (1 + (γ : QuadField P)) hne0, ?_⟩
      apply Units.ext
      rw [Units.val_div_eq_div_val, Units.coe_map, Units.val_mk0]
      change (γ : QuadField P) = (1 + (γ : QuadField P)) / conj P (1 + (γ : QuadField P))
      have hgc : (γ : QuadField P) * conj P (γ : QuadField P) = 1 := by
        exact congrArg Units.val hNγ_one
      have hconj_ne : conj P (1 + (γ : QuadField P)) ≠ 0 :=
        (conj P).injective.ne hne0 |> fun h => by simpa using h
      rw [eq_div_iff hconj_ne, map_add, map_one, mul_add, mul_one, hgc, add_comm]
  obtain ⟨β, hβ⟩ := h90
  set x' : Idele (QuadField P) := Idele.diag β * x
  have hcx' : Idele.classMap x' = Idele.classMap x := by
    simp [x']
  rw [← hcx']
  apply classMap_eq_one_of_conj_invariant P x'
  intro v
  rw [← ord_map_conj P x' v]
  have hmap_x' : Idele.map (conj P).toRingHom x' = x' * u := by
    dsimp [x']
    rw [map_mul, Idele.map_diag]
    have hy_eq : y = u * Idele.diag γ * x := by
      rw [hγeq, div_mul_cancel]
    change Idele.diag (Units.map (conj P).toMonoidHom β) * y = Idele.diag β * x * u
    rw [hy_eq, hβ, map_div]
    calc Idele.diag (Units.map (conj P).toMonoidHom β) *
          (u * (Idele.diag β / Idele.diag (Units.map (conj P).toMonoidHom β)) * x)
        = (Idele.diag (Units.map (conj P).toMonoidHom β) *
            (Idele.diag β / Idele.diag (Units.map (conj P).toMonoidHom β))) * x * u := by
          ac_rfl
      _ = Idele.diag β * x * u := by rw [mul_div_cancel]
  rw [hmap_x', show (x' * u) (.fin v) = x' (.fin v) * u (.fin v) from rfl, FinPlace.ord_mul,
    Idele.mem_subgroup_ord.mpr (Idele.mem_level.mp hu (.fin v) (by simp)), add_zero]

private lemma ringClassGroup_sq_eq_one_imp (P : GoodPrime)
    (g : RingClassGroup P) (hg : g ^ 2 = 1) : g = 1 := by
  have hle : ringOpenSubgroup P ≤ (Idele.classMap (K := QuadField P)).ker := by
    rw [ringOpenSubgroup, Idele.ker_classMap]
    exact sup_le le_sup_right ((ringLocalBox_le_level_empty P).trans le_sup_left)
  let φ : RingClassGroup P →* ClassGroup (𝓞 (QuadField P)) :=
    QuotientGroup.lift (ringOpenSubgroup P) Idele.classMap hle
  have hφg : φ g = 1 :=
    classGroup_sq_eq_one_imp P (φ g) (by rw [← map_pow, hg, map_one])
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (ringOpenSubgroup P) g
  have hx_ker : x ∈ (Idele.classMap (K := QuadField P)).ker := hφg
  rw [Idele.ker_classMap] at hx_ker
  obtain ⟨y, hy, d, hd, rfl⟩ := Subgroup.mem_sup.mp hx_ker
  have hpow : (y * d) ^ (3 * P.p) ∈ ringOpenSubgroup P := by
    rw [mul_pow]
    exact (ringOpenSubgroup P).mul_mem
      (ringLocalBox_le_ringOpenSubgroup P (pow_three_mul_p_mem_ringLocalBox P hy))
      (diag_range_le_ringOpenSubgroup P (Idele.diag.range.pow_mem hd _))
  have hg_odd : (QuotientGroup.mk' (ringOpenSubgroup P) (y * d)) ^ (3 * P.p) = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hpow
  obtain ⟨k, hk⟩ : Odd (3 * P.p) := Odd.mul (by decide) P.odd
  rw [hk, pow_add, pow_mul, hg, one_pow, one_mul, pow_one] at hg_odd
  exact hg_odd

theorem odd_card_ringClassGroup (P : GoodPrime) : Odd (Fintype.card (RingClassGroup P)) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hg2 : g ^ 2 = 1 := by
    rw [← hg]; exact pow_orderOf_eq_one g
  have hg1 : g = 1 := ringClassGroup_sq_eq_one_imp P g hg2
  rw [hg1, orderOf_one] at hg
  norm_num at hg

/-! ### Hecke character lift -/

lemma mem_qbar_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    z ∈ qbar := by
  have hint : IsIntegral ℚ z := by
    refine ⟨Polynomial.X ^ n - 1, ?_, ?_⟩
    · refine (Polynomial.monic_X_pow n).sub_of_left ?_
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_one_le.trans_lt (by exact_mod_cast hn)
    · simp [hz]
  exact mem_algebraicClosure_iff'.mpr hint

/-- Lift a complex character `χ : RingClassGroup P →* ℂˣ` to a finite-order Hecke character
in `CFT.Hecke (QuadField P)`. -/
def toHecke (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ) : CFT.Hecke (QuadField P) :=
  let H := Fintype.card (RingClassGroup P)
  have hH : 0 < H := Fintype.card_pos
  let χq : RingClassGroup P →* qbar :=
    { toFun := fun g =>
        ⟨(χ g : ℂ), mem_qbar_of_pow_eq_one hH (by
          have h1 : (χ g) ^ H = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
          rw [← Units.val_pow_eq_pow_val, h1, Units.val_one])⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  let f : Idele (QuadField P) →* qbar := χq.comp (QuotientGroup.mk' (ringOpenSubgroup P))
  { toMonoidHom := f
    isOpen_ker := by
      have hle : ringOpenSubgroup P ≤ f.ker := by
        intro x hx
        change χq (QuotientGroup.mk x) = 1
        rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]
      exact f.ker.isOpen_of_mem_nhds
        (Filter.mem_of_superset ((isOpen_ringOpenSubgroup P).mem_nhds (ringOpenSubgroup P).one_mem)
          hle)
    principal := fun a => by
      change χq (QuotientGroup.mk (Idele.diag a)) = 1
      rw [(QuotientGroup.eq_one_iff (Idele.diag a)).mpr (diag_range_le_ringOpenSubgroup P ⟨a, rfl⟩),
        map_one] }

@[simp] lemma toHecke_coe_apply (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ)
    (x : Idele (QuadField P)) :
    (toHecke P χ x : ℂ) = (χ (QuotientGroup.mk x) : ℂ) := rfl

theorem toHecke_ne_one (P : GoodPrime) {χ : RingClassGroup P →* ℂˣ} (hχ : χ ≠ 1) :
    toHecke P χ ≠ 1 := by
  intro heq
  apply hχ
  apply MonoidHom.ext
  intro g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (ringOpenSubgroup P) g
  apply Units.ext
  have h1 := congrArg (fun ψ : CFT.Hecke (QuadField P) => (ψ x : ℂ)) heq
  simpa [toHecke_coe_apply] using h1

private lemma toHecke_unramified_of_ne (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ)
    {v : FinPlace (QuadField P)} (hv2 : v ≠ placeTwo P) (hvp : v ≠ placeP P) :
    (toHecke P χ).Unramified v := by
  intro u hu
  have hbox : Idele.single (.fin v) u ∈ ringLocalBox P := by
    refine ⟨(Idele.single_mem_level u).mpr (fun _ => hu), ?_, ?_⟩
    · rw [Idele.single_ne (mt Place.fin.inj hv2.symm)]; exact (localUnitTwo P).one_mem
    · rw [Idele.single_ne (mt Place.fin.inj hvp.symm)]; exact (localUnitP P).one_mem
  have hmem : Idele.single (.fin v) u ∈ ringOpenSubgroup P :=
    ringLocalBox_le_ringOpenSubgroup P hbox
  apply Subtype.ext
  change (toHecke P χ (Idele.single (.fin v) u) : ℂ) = 1
  rw [toHecke_coe_apply, (QuotientGroup.eq_one_iff _).mpr hmem, map_one, Units.val_one]

theorem toHecke_unramified_of_mem_Sp (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ)
    {q : ℕ} (hq : q ∈ Sp P.p) :
    (toHecke P χ).Unramified (splitPlace₁ P hq) ∧ (toHecke P χ).Unramified (splitPlace₂ P hq) := by
  constructor
  · refine toHecke_unramified_of_ne P χ ?_ ?_
    · intro h
      have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
      rw [splitPlace₁_resPrime, placeTwo_resPrime] at this
      exact hq.2.1 this
    · intro h
      have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
      rw [splitPlace₁_resPrime, placeP_resPrime] at this
      exact hq.2.2.1 this
  · refine toHecke_unramified_of_ne P χ ?_ ?_
    · intro h
      have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
      rw [splitPlace₂_resPrime, placeTwo_resPrime] at this
      exact hq.2.1 this
    · intro h
      have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
      rw [splitPlace₂_resPrime, placeP_resPrime] at this
      exact hq.2.2.1 this

theorem toHecke_euler_eq_one_iff (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ)
    {q : ℕ} (hq : q ∈ Sp P.p) :
    ((toHecke P χ).euler (splitPlace₁ P hq) = 1 ↔ χ (classOfPlace P (splitPlace₁ P hq)) = 1) ∧
    ((toHecke P χ).euler (splitPlace₂ P hq) = 1 ↔ χ (classOfPlace P (splitPlace₁ P hq)) = 1) := by
  obtain ⟨hu₁, hu₂⟩ := toHecke_unramified_of_mem_Sp P χ hq
  have h1 : (toHecke P χ).euler (splitPlace₁ P hq) = 1 ↔
      χ (classOfPlace P (splitPlace₁ P hq)) = 1 := by
    rw [hu₁.euler_eq, CFT.Hecke.component_apply, ← Subtype.coe_inj, toHecke_coe_apply]
    change (χ (classOfPlace P (splitPlace₁ P hq)) : ℂ) = 1 ↔ _
    rw [← Units.val_one, Units.ext_iff]
  have h2 : (toHecke P χ).euler (splitPlace₂ P hq) = 1 ↔
      χ (classOfPlace P (splitPlace₂ P hq)) = 1 := by
    rw [hu₂.euler_eq, CFT.Hecke.component_apply, ← Subtype.coe_inj, toHecke_coe_apply]
    change (χ (classOfPlace P (splitPlace₂ P hq)) : ℂ) = 1 ↔ _
    rw [← Units.val_one, Units.ext_iff]
  have hinv : classOfPlace P (splitPlace₂ P hq) = (classOfPlace P (splitPlace₁ P hq))⁻¹ :=
    eq_inv_of_mul_eq_one_right (splitPlace_mul_eq_one P hq)
  refine ⟨h1, ?_⟩
  rw [h2, hinv, map_inv, inv_eq_one]

/-! ### Norm extraction to `Erdos1081.IsSumOfTwoSquarefull` -/

private lemma p_dvd_im_of_pow_sub_one_mem_span_p {P : GoodPrime} {a b : ℤ}
    (ha : ¬ (P.p : ℤ) ∣ a)
    (hmem : ((a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * sqPO P) ^ (P.p - 1) - 1 ∈
      Ideal.span {(P.p : 𝓞 (QuadField P))}) :
    (P.p : ℤ) ∣ b := by
  have hp2 : 2 ≤ P.p - 1 := by have := P.ge11; omega
  have hbin : ((a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * sqPO P) ^ (P.p - 1) =
      (a : 𝓞 (QuadField P)) ^ (P.p - 1) +
        ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
          (b : 𝓞 (QuadField P)) * sqPO P +
        ∑ k ∈ Finset.Ico 2 P.p,
          ((b : 𝓞 (QuadField P)) * sqPO P) ^ k * (a : 𝓞 (QuadField P)) ^ (P.p - 1 - k) *
            ((P.p - 1).choose k : 𝓞 (QuadField P)) := by
    rw [add_comm, add_pow]
    have hsplit : Finset.range (P.p - 1 + 1) = insert 0 (insert 1 (Finset.Ico 2 P.p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := P.ge11; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right, show P.p - 1 - 1 = P.p - 2 by omega]
    ring
  have htail_mem : ∑ k ∈ Finset.Ico 2 P.p,
      ((b : 𝓞 (QuadField P)) * sqPO P) ^ k * (a : 𝓞 (QuadField P)) ^ (P.p - 1 - k) *
        ((P.p - 1).choose k : 𝓞 (QuadField P)) ∈ Ideal.span {(P.p : 𝓞 (QuadField P))} := by
    refine (Ideal.span {(P.p : 𝓞 (QuadField P))}).sum_mem fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk2 : k = 2 + (k - 2) := by omega
    rw [mul_pow, hk2, pow_add (sqPO P) 2 (k - 2), sqPO_sq]
    rw [Ideal.mem_span_singleton]
    refine ⟨-((b : 𝓞 (QuadField P)) ^ (2 + (k - 2)) * sqPO P ^ (k - 2) *
      (a : 𝓞 (QuadField P)) ^ (P.p - 1 - (2 + (k - 2))) *
      ((P.p - 1).choose (2 + (k - 2)) : 𝓞 (QuadField P))), ?_⟩
    ring
  have hlead_mem : ((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) +
      ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
        (b : 𝓞 (QuadField P)) * sqPO P ∈ Ideal.span {(P.p : 𝓞 (QuadField P))} := by
    have hsub := (Ideal.span {(P.p : 𝓞 (QuadField P))}).sub_mem hmem htail_mem
    have heq : (((a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * sqPO P) ^ (P.p - 1) - 1) -
        ∑ k ∈ Finset.Ico 2 P.p,
          ((b : 𝓞 (QuadField P)) * sqPO P) ^ k * (a : 𝓞 (QuadField P)) ^ (P.p - 1 - k) *
            ((P.p - 1).choose k : 𝓞 (QuadField P)) =
        ((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) +
        ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
          (b : 𝓞 (QuadField P)) * sqPO P := by
      rw [hbin]; ring
    rwa [heq] at hsub
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hlead_mem
  obtain ⟨m', n', rfl⟩ := mem_ringOfIntegers_iff w
  have hwK := congrArg (algebraMap (𝓞 (QuadField P)) (QuadField P)) hw
  have him_lhs : imQ (algebraMap (𝓞 (QuadField P)) (QuadField P)
      (((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) +
        ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
          (b : 𝓞 (QuadField P)) * sqPO P)) =
      ((P.p - 1 : ℕ) : ℚ) * (a : ℚ) ^ (P.p - 2) * (b : ℚ) := by
    have hcast : algebraMap (𝓞 (QuadField P)) (QuadField P)
        (((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) +
          ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
            (b : 𝓞 (QuadField P)) * sqPO P) =
        (((a : ℚ) ^ (P.p - 1) - 1 : ℚ) : QuadField P) +
          ((((P.p - 1 : ℕ) : ℚ) * (a : ℚ) ^ (P.p - 2) * (b : ℚ) : ℚ) : QuadField P) * sqP P := by
      simp [coe_sqPO]
    rw [hcast, imQ_add_mul_sqP]
  have him_rhs : imQ (algebraMap (𝓞 (QuadField P)) (QuadField P)
      ((P.p : 𝓞 (QuadField P)) * ((m' : 𝓞 (QuadField P)) + (n' : 𝓞 (QuadField P)) * omegaO P))) =
      (P.p : ℚ) * ((n' : ℚ) / 2) := by
    have hcast : algebraMap (𝓞 (QuadField P)) (QuadField P)
        ((P.p : 𝓞 (QuadField P)) * ((m' : 𝓞 (QuadField P)) + (n' : 𝓞 (QuadField P)) * omegaO P)) =
        (((P.p : ℚ) * ((m' : ℚ) + (n' : ℚ) / 2) : ℚ) : QuadField P) +
          (((P.p : ℚ) * ((n' : ℚ) / 2) : ℚ) : QuadField P) * sqP P := by
      simp [coe_omegaO, omegaK]; ring
    rw [hcast, imQ_add_mul_sqP]
  have him_eq : ((P.p - 1 : ℕ) : ℚ) * (a : ℚ) ^ (P.p - 2) * (b : ℚ) =
      (P.p : ℚ) * ((n' : ℚ) / 2) := by
    rw [← him_lhs, ← him_rhs, hwK]
  have hint_eq : (2 : ℤ) * ((P.p - 1 : ℕ) : ℤ) * a ^ (P.p - 2) * b = (P.p : ℤ) * n' := by
    have hq : (((2 : ℤ) * ((P.p - 1 : ℕ) : ℤ) * a ^ (P.p - 2) * b : ℤ) : ℚ) =
        (((P.p : ℤ) * n' : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq
  have hdvd : (P.p : ℤ) ∣ (2 : ℤ) * ((P.p - 1 : ℕ) : ℤ) * a ^ (P.p - 2) * b :=
    ⟨n', hint_eq⟩
  have hp_int : Prime (P.p : ℤ) := Nat.prime_iff_prime_int.mp P.prime
  have hnd2 : ¬ (P.p : ℤ) ∣ 2 := by
    intro h
    have : P.p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) this
    have := P.ge11; omega
  have hndpm1 : ¬ (P.p : ℤ) ∣ ((P.p - 1 : ℕ) : ℤ) := by
    intro h
    have hnat : P.p ∣ P.p - 1 := by exact_mod_cast h
    have := Nat.le_of_dvd (by have := P.ge11; omega) hnat
    omega
  have hnda : ¬ (P.p : ℤ) ∣ a ^ (P.p - 2) := fun h => ha (hp_int.dvd_of_dvd_pow h)
  rcases hp_int.dvd_or_dvd hdvd with h1 | hb
  · exfalso
    rcases hp_int.dvd_or_dvd h1 with h2 | h3
    · rcases hp_int.dvd_or_dvd h2 with h4 | h5
      · exact hnd2 h4
      · exact hndpm1 h5
    · exact hnda h3
  · exact hb

private lemma squarefree_prod_primes (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    Squarefree (∏ q ∈ T, q) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hq : q.Prime := hT q (Finset.mem_insert_self q s)
    have hs : Squarefree (∏ r ∈ s, r) := ih fun r hr => hT r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrp : r.Prime := hT r (Finset.mem_insert_of_mem hr)
      have hne : q ≠ r := fun h => hqs (h ▸ hr)
      exact (hq.coprime_iff_not_dvd).mpr fun hd =>
        hne (((Nat.dvd_prime hrp).mp hd).resolve_left hq.ne_one)
    exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, hs⟩

theorem isSumOfTwoSquarefull_of_sign_prod_eq_one (P : GoodPrime)
    (T : Finset ℕ) (hTne : T.Nonempty) (hT : ∀ q ∈ T, q ∈ Sp P.p)
    (ε : T → ℤ) (hε : ∀ q, ε q = 1 ∨ ε q = -1)
    (hprod : ∏ q : T, (classOfPlace P (splitPlace₁ P (hT q.1 q.2))) ^ (ε q) = 1) :
    Erdos1081.IsSumOfTwoSquarefull (∏ q ∈ T, q) := by
  let w : T → FinPlace (QuadField P) := fun q =>
    if ε q = 1 then splitPlace₁ P (hT q.1 q.2) else splitPlace₂ P (hT q.1 q.2)
  have hw_absNorm : ∀ q : T, (w q).asIdeal.absNorm = q.1 := by
    intro q
    dsimp [w]
    split
    · exact splitPlace₁_absNorm P (hT q.1 q.2)
    · exact splitPlace₂_absNorm P (hT q.1 q.2)
  have hw_resPrime : ∀ q : T, (w q).resPrime.val = q.1 := by
    intro q
    dsimp [w]
    split
    · exact splitPlace₁_resPrime P (hT q.1 q.2)
    · exact splitPlace₂_resPrime P (hT q.1 q.2)
  have hw_inj : Function.Injective w := by
    intro q₁ q₂ h
    apply Subtype.ext
    have h1 := congrArg (fun v : FinPlace (QuadField P) => v.asIdeal.absNorm) h
    rwa [hw_absNorm, hw_absNorm] at h1
  have hw_class : ∀ q : T,
      classOfPlace P (w q) = (classOfPlace P (splitPlace₁ P (hT q.1 q.2))) ^ (ε q) := by
    intro q
    rcases hε q with h1 | hm1
    · simp [w, h1]
    · have hne : ε q ≠ 1 := by omega
      have h1 : w q = splitPlace₂ P (hT q.1 q.2) := by simp [w, hne]
      rw [h1, hm1, zpow_neg_one]
      have hinv : classOfPlace P (splitPlace₂ P (hT q.1 q.2)) =
          (classOfPlace P (splitPlace₁ P (hT q.1 q.2)))⁻¹ :=
        eq_inv_of_mul_eq_one_right (splitPlace_mul_eq_one P (hT q.1 q.2))
      exact hinv
  set x : Idele (QuadField P) := ∏ q : T, Idele.single (.fin (w q)) (w q).uniformizer
  have hx_mem : x ∈ ringOpenSubgroup P := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (ringOpenSubgroup P) x = 1
    rw [map_prod]
    have hcongr : (∏ q : T, QuotientGroup.mk' (ringOpenSubgroup P)
        (Idele.single (.fin (w q)) (w q).uniformizer)) =
        ∏ q : T, (classOfPlace P (splitPlace₁ P (hT q.1 q.2))) ^ (ε q) :=
      Finset.prod_congr rfl fun q _ => hw_class q
    rw [hcongr, hprod]
  rw [ringOpenSubgroup] at hx_mem
  obtain ⟨_, ⟨α, rfl⟩, u, hu, hαu⟩ := Subgroup.mem_sup.mp hx_mem
  -- Idele.diag α * u = x, so Idele.diag α = x * u⁻¹
  have hdiag_eq : Idele.diag α = x * u⁻¹ := eq_mul_inv_of_mul_eq hαu
  have hx_ord : ∀ v : FinPlace (QuadField P),
      v.ord (x (.fin v)) = if ∃ q : T, w q = v then 1 else 0 := by
    intro v
    have hx_eval : x (.fin v) = ∏ q : T, Idele.single (.fin (w q)) (w q).uniformizer (.fin v) :=
      Idele.prod_apply Finset.univ _ (.fin v)
    rw [hx_eval]
    by_cases hv : ∃ q : T, w q = v
    · obtain ⟨q₀, hq₀⟩ := hv
      rw [ite_eq_left ⟨q₀, hq₀⟩]
      rw [Finset.prod_eq_single q₀]
      · subst hq₀; simp
      · intro q _ hne
        exact Idele.single_ne (fun h => hne (hw_inj (hq₀.trans (Place.fin.inj h)).symm)) _
      · intro h; exact (h (Finset.mem_univ q₀)).elim
    · rw [ite_eq_right hv]
      rw [Finset.prod_eq_one]
      · simp
      · intro q _
        exact Idele.single_ne (fun h => hv ⟨q, (Place.fin.inj h).symm⟩) _
  have hα_ord : ∀ v : FinPlace (QuadField P),
      v.ord (Idele.diag α (.fin v)) = if ∃ q : T, w q = v then 1 else 0 := by
    intro v
    rw [hdiag_eq, show (x * u⁻¹) (.fin v) = x (.fin v) * (u (.fin v))⁻¹ from rfl,
      FinPlace.ord_mul, FinPlace.ord_inv,
      Idele.mem_subgroup_ord.mpr (Idele.mem_level.mp hu.1 (.fin v) (by simp)),
      neg_zero, add_zero, hx_ord]
  -- α is integral
  have hα_int : IsIntegral ℤ (α : QuadField P) := by
    have h := (FinPlace.isIntegral_iff (K := QuadField P) (α : QuadField P)).mpr fun v => by
      have hnn : 0 ≤ v.ord (Idele.diag α (.fin v)) := by
        rw [hα_ord]; split <;> omega
      have hv := (v.ord_nonneg_iff (Idele.diag α (.fin v))).mp hnn
      simpa [Idele.diag_apply_val, Place.norm_algebraMap] using hv
    convert h
    exact Algebra.algebra_ext _ _ fun n => by simp
  set αO : 𝓞 (QuadField P) := ⟨(α : QuadField P), hα_int⟩
  -- Ideal.span {αO} = ∏ q : T, (w q).asIdeal
  have hspan_eq : Ideal.span {αO} = ∏ q : T, (w q).asIdeal := by
    have hprod_ne_bot : ∀ S : Finset T, (∏ q ∈ S, (w q).asIdeal) ≠ ⊥ := by
      intro S
      change (∏ q ∈ S, (w q).asIdeal) ≠ 0
      rw [Finset.prod_ne_zero_iff]
      exact fun q _ => (w q).ne_bot
    have hfrac : (Ideal.span {αO} : FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
        ((∏ q : T, (w q).asIdeal : Ideal (𝓞 (QuadField P))) :
          FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) := by
      have hU : Units.mk0 (Ideal.span {αO} : FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P))
          (FractionalIdeal.coeIdeal_ne_zero.mpr (by
            intro h
            have hmem : αO ∈ Ideal.span {αO} := Ideal.subset_span (Set.mem_singleton _)
            rw [h, Ideal.mem_bot] at hmem
            exact α.ne_zero (congrArg Subtype.val hmem))) =
          Units.mk0 ((∏ q : T, (w q).asIdeal : Ideal (𝓞 (QuadField P))) :
            FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P))
          (FractionalIdeal.coeIdeal_ne_zero.mpr (hprod_ne_bot Finset.univ)) := by
        apply Idele.ideal_ext
        intro (v : FinPlace (QuadField P))
        have hlhs : FractionalIdeal.count (QuadField P) v
            (Ideal.span {αO} : FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
            v.ord (Idele.diag α (.fin v)) := by
          rw [← Idele.count_ideal, Idele.ideal_diag, coe_toPrincipalIdeal,
            FractionalIdeal.coeIdeal_span_singleton]
          rfl
        have hrhs : FractionalIdeal.count (QuadField P) v
            ((∏ q : T, (w q).asIdeal : Ideal (𝓞 (QuadField P))) :
              FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
            if ∃ q : T, w q = v then 1 else 0 := by
          have hgen : ∀ S : Finset T,
              FractionalIdeal.count (QuadField P) v
                ((∏ q ∈ S, (w q).asIdeal : Ideal (𝓞 (QuadField P))) :
                  FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
                if ∃ q ∈ S, w q = v then 1 else 0 := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              simp [FractionalIdeal.count_one]
            | @insert q S hqS ih =>
              rw [Finset.prod_insert hqS, FractionalIdeal.coeIdeal_mul,
                FractionalIdeal.count_mul _ _ (FractionalIdeal.coeIdeal_ne_zero.mpr (w q).ne_bot)
                  (FractionalIdeal.coeIdeal_ne_zero.mpr (hprod_ne_bot S)),
                FractionalIdeal.count_maximal, ih]
              by_cases hqv : w q = v
              · have hnot : ¬ ∃ r ∈ S, w r = v := by
                  rintro ⟨r, hrS, hrv⟩
                  exact hqS (hw_inj (hqv.trans hrv.symm) ▸ hrS)
                simp [hqv, hnot]
              · simp [hqv]
          simpa using hgen Finset.univ
        simp only [Units.val_mk0, hlhs, hrhs, hα_ord]
      exact congrArg Units.val hU
    exact FractionalIdeal.coeIdeal_injective hfrac
  have habsNorm_eq : (Algebra.norm ℤ αO).natAbs = ∏ q ∈ T, q := by
    rw [← Ideal.absNorm_span_singleton, hspan_eq, map_prod]
    simp_rw [hw_absNorm]
    exact Finset.prod_coe_sort T (fun q => q)
  have hnorm_nonneg : 0 ≤ Algebra.norm ℤ αO := by
    have hq : (0 : ℚ) ≤ (Algebra.norm ℤ αO : ℚ) := by
      rw [algebraNorm_int]
      have hp : (0 : ℚ) ≤ (P.p : ℚ) := Nat.cast_nonneg _
      positivity
    exact_mod_cast hq
  have hnorm_eq : Algebra.norm ℤ αO = ((∏ q ∈ T, q : ℕ) : ℤ) := by
    rw [← habsNorm_eq, Int.natAbs_of_nonneg hnorm_nonneg]
  -- Check α at placeTwo P: α ∈ ℤ[√(-p)]
  have hw_ne2 : ∀ q : T, w q ≠ placeTwo P := by
    intro q h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [hw_resPrime, placeTwo_resPrime] at this
    exact (hT q.1 q.2).2.1 this
  have hw_nep : ∀ q : T, w q ≠ placeP P := by
    intro q h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [hw_resPrime, placeP_resPrime] at this
    exact (hT q.1 q.2).2.2.1 this
  have hx2 : x (.fin (placeTwo P)) = 1 := by
    rw [Idele.prod_apply]
    exact Finset.prod_eq_one fun q _ => Idele.single_ne (mt Place.fin.inj (hw_ne2 q).symm) _
  have hxp : x (.fin (placeP P)) = 1 := by
    rw [Idele.prod_apply]
    exact Finset.prod_eq_one fun q _ => Idele.single_ne (mt Place.fin.inj (hw_nep q).symm) _
  have hα_u2 : Idele.diag α (.fin (placeTwo P)) ∈ localUnitTwo P := by
    rw [hdiag_eq, show (x * u⁻¹) (.fin (placeTwo P)) = x (.fin (placeTwo P)) * (u (.fin (placeTwo P)))⁻¹ from rfl,
      hx2, one_mul]
    exact (localUnitTwo P).inv_mem hu.2.1
  have hα_up : Idele.diag α (.fin (placeP P)) ∈ localUnitP P := by
    rw [hdiag_eq, show (x * u⁻¹) (.fin (placeP P)) = x (.fin (placeP P)) * (u (.fin (placeP P)))⁻¹ from rfl,
      hxp, one_mul]
    exact (localUnitP P).inv_mem hu.2.2
  -- Extract a, b : ℤ with αO = a + b * sqPO P
  obtain ⟨m, n, hα_mn⟩ := mem_ringOfIntegers_iff αO
  have hα_sub2 : αO - 1 ∈ (placeTwo P).asIdeal := by
    rw [← (placeTwo P).abv_lt_one_iff]
    have h2 := hα_u2.2
    rw [Idele.diag_apply_val] at h2
    have hcast : algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion (α : QuadField P) - 1 =
        algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion ((αO - 1 : 𝓞 (QuadField P)) : QuadField P) := by
      have hsub : ((αO - 1 : 𝓞 (QuadField P)) : QuadField P) = (α : QuadField P) - 1 := by
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_one]; rfl
      rw [hsub, map_sub, map_one]
    rw [hcast, Place.norm_algebraMap] at h2
    exact h2
  have hn_even : (2 : ℤ) ∣ n := by
    have h1 : ((m - 1 : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P ∈
        Ideal.span {(2 : 𝓞 (QuadField P))} := by
      have heq : ((m - 1 : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P = αO - 1 := by
        rw [hα_mn]; push_cast; ring
      rw [heq]; exact hα_sub2
    exact ((mem_span_two_iff (P := P) (m - 1) n).mp h1).2
  obtain ⟨b, hb⟩ := hn_even
  set a : ℤ := m + b
  have hα_ab : αO = (a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * sqPO P := by
    rw [hα_mn, hb]
    have h2om := two_mul_omegaO P
    dsimp [a]
    push_cast
    linear_combination (b : 𝓞 (QuadField P)) * h2om
  -- Check ¬ p ∣ a and p ∣ b from hα_up
  have ha_nd : ¬ (P.p : ℤ) ∣ a := by
    intro hpa
    have hmem_p : αO ∈ (placeP P).asIdeal := by
      rw [hα_ab, placeP_asIdeal]
      obtain ⟨t, ht⟩ := hpa
      rw [ht]
      have hp_mem : (P.p : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} := by
        have hsq : -(P.p : 𝓞 (QuadField P)) = sqPO P * sqPO P := by rw [← sq, sqPO_sq]
        exact Ideal.mem_span_singleton.mpr ⟨-sqPO P, by linear_combination -hsq⟩
      have h1 : (((P.p : ℤ) * t : ℤ) : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} := by
        push_cast; exact (Ideal.span {sqPO P}).mul_mem_right _ hp_mem
      have h2 : (b : 𝓞 (QuadField P)) * sqPO P ∈ Ideal.span {sqPO P} :=
        (Ideal.span {sqPO P}).mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
      exact (Ideal.span {sqPO P}).add_mem h1 h2
    have h1 := (Place.mem_subgroup_fin _ _).mp hα_up.1
    rw [Idele.diag_apply_val, Place.norm_algebraMap] at h1
    exact ((placeP P).abv_eq_one_iff αO).mp h1 hmem_p
  have hpow_mem_p : αO ^ (P.p - 1) - 1 ∈ Ideal.span {(P.p : 𝓞 (QuadField P))} := by
    rw [← placeP_asIdeal_sq, (placeP P).mem_pow_iff]
    have hp_le := hα_up.2
    rw [Idele.diag_apply_val, norm_p_placeP] at hp_le
    have hcast : (algebraMap (QuadField P) (Place.fin (placeP P)).Completion (α : QuadField P)) ^ (P.p - 1) - 1 =
        algebraMap (QuadField P) (Place.fin (placeP P)).Completion
          ((αO ^ (P.p - 1) - 1 : 𝓞 (QuadField P)) : QuadField P) := by
      have hsub : ((αO ^ (P.p - 1) - 1 : 𝓞 (QuadField P)) : QuadField P) =
          (α : QuadField P) ^ (P.p - 1) - 1 := by
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow, map_one]; rfl
      rw [hsub, map_sub, map_pow, map_one]
    rw [hcast, Place.norm_algebraMap] at hp_le
    have hstep : (placeP P).step ^ (-(2 : ℤ)) = (P.p : ℝ)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((placeP P).e : ℤ) from by rw [placeP_e]; rfl,
        zpow_natCast, (placeP P).step_pow_e, placeP_resPrime]
    simpa [hstep] using hp_le
  have hb_dvd : (P.p : ℤ) ∣ b :=
    p_dvd_im_of_pow_sub_one_mem_span_p ha_nd (hα_ab ▸ hpow_mem_p)
  obtain ⟨y, hy⟩ := hb_dvd
  -- Compute norm: ∏ q ∈ T, q = a^2 + p^3 * y^2
  have hnorm_ab : Algebra.norm ℤ αO = a ^ 2 + (P.p : ℤ) ^ 3 * y ^ 2 := by
    have hq : (Algebra.norm ℤ αO : ℚ) = ((a ^ 2 + (P.p : ℤ) ^ 3 * y ^ 2 : ℤ) : ℚ) := by
      rw [algebraNorm_int]
      have hαK : (αO : QuadField P) = ((a : ℚ) : QuadField P) + ((b : ℚ) : QuadField P) * sqP P := by
        have := congrArg (algebraMap (𝓞 (QuadField P)) (QuadField P)) hα_ab
        simpa [coe_sqPO] using this
      rw [hαK, reQ_add_mul_sqP, imQ_add_mul_sqP, hy]
      push_cast; ring
    exact_mod_cast hq
  have heq_n : ((∏ q ∈ T, q : ℕ) : ℤ) = a ^ 2 + (P.p : ℤ) ^ 3 * y ^ 2 :=
    hnorm_eq.symm.trans hnorm_ab
  -- Verify Erdos1081.isSumOfTwoSquarefull_of_sq_add_cube_sq hypotheses
  have hn1 : 1 < ∏ q ∈ T, q := by
    obtain ⟨q₀, hq₀⟩ := hTne
    rw [← Finset.mul_prod_erase T _ hq₀]
    have hq0_gt : 1 < q₀ := (hT q₀ hq₀).1.one_lt
    have hrest_pos : 1 ≤ ∏ q ∈ T.erase q₀, q :=
      Finset.one_le_prod fun q hq => (hT q (Finset.mem_of_mem_erase hq)).1.one_le
    nlinarith
  have hsqf : Squarefree (∏ q ∈ T, q) :=
    squarefree_prod_primes T fun q hq => (hT q hq).1
  have hpnd : ¬ P.p ∣ ∏ q ∈ T, q := by
    intro hd
    rw [Prime.dvd_finsetProd_iff (Nat.prime_iff.mp P.prime)] at hd
    obtain ⟨q, hqT, hqp⟩ := hd
    have hqp_eq : P.p = q := ((Nat.dvd_prime (hT q hqT).1).mp hqp).resolve_left P.prime.ne_one
    exact (hT q hqT).2.2.1 hqp_eq.symm
  exact Erdos1081.isSumOfTwoSquarefull_of_sq_add_cube_sq P.pos hn1 hsqf hpnd heq_n

end JSP000898

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Positive.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Landau positivity via a closed exponential cone on the ray

If the restriction of an entire function to (1,∞) belongs to the pointwise closed
cone generated by nonnegative declining exponentials, then its derivatives on this
ray have alternating signs. Indeed even the cone is stable under negative forward
differences, hence under negative derivatives.

Combined with Mathlib's Taylor positivity, this gives an inequality between values at
0 and 2. Compare the variation for Dirichlet series in Mathlib.
-/

noncomputable section

open _root_.Set _root_.Filter
open scoped ComplexOrder _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis.Landau

abbrev Ray := Ioi (1:ℝ)

def term (c : ℂ) (q : ℝ) : Ray → ℂ :=
  fun x => c * (q ^ (-(x:ℝ)) : ℝ)

def cone : AddSubmonoid (Ray → ℂ) :=
  (AddSubmonoid.closure {f | ∃ c q, 0 ≤ c ∧ 1 ≤ q ∧ term c q = f}).topologicalClosure

variable {f g : Ray → ℂ}

lemma cone_closed : IsClosed (cone : Set (Ray → ℂ)) :=
  AddSubmonoid.isClosed_topologicalClosure _

lemma term_mem {c : ℂ} {q : ℝ} (hc : 0 ≤ c) (hq : 1 ≤ q) : term c q ∈ cone := by
  apply AddSubmonoid.le_topologicalClosure
  exact AddSubmonoid.subset_closure ⟨_,_,hc,hq,rfl⟩

lemma cone_induction (P : (Ray → ℂ) → Prop) (hc : IsClosed {f | P f}) (hz : P 0)
    (ha : ∀ f g, P f → P g → P (f + g))
    (ht : ∀ c q, 0 ≤ c → 1 ≤ q → P (term c q)) (hf : f ∈ cone) : P f := by
  let S := AddSubmonoid.closure {f | ∃ c q, 0 ≤ c ∧ 1 ≤ q ∧ term c q = f}
  change f ∈ closure (S : Set (Ray → ℂ)) at hf
  refine closure_minimal ?_ hc hf
  intro g hg
  refine AddSubmonoid.closure_induction (motive := fun x _ => P x)
    ?_ hz (fun x y _ _ => ha x y) hg
  rintro _ ⟨c,q,hc,hq,rfl⟩
  exact ht _ _ hc hq

lemma cone_nonneg (hf : f ∈ cone) (x) : 0 ≤ f x := by
  refine cone_induction (fun f => 0 ≤ f x) (isClosed_le continuous_const (continuous_apply x))
    le_rfl (fun _ _ => add_nonneg) ?_ hf
  intro c q hc hq
  exact mul_nonneg hc (by positivity)

lemma cone_const {c : ℂ} (hc : 0 ≤ c) : (fun _ => c) ∈ cone := by
  rw [show (fun _ => c) = term c 1 by ext x; simp [term]]
  exact term_mem hc le_rfl

lemma cone_mul (hf : f ∈ cone) (hg : g ∈ cone) : f * g ∈ cone := by
  refine cone_induction (fun f => f * g ∈ cone)
    (cone_closed.preimage (continuous_id.mul continuous_const)) (by simp)
    (fun x y hx hy => by rw [add_mul]; exact cone.add_mem hx hy) ?_ hf
  intro c q hc hq
  refine cone_induction (fun g => term c q * g ∈ cone)
    (cone_closed.preimage (continuous_const.mul continuous_id)) (by simp)
    (fun x y hx hy => by rw [mul_add]; exact cone.add_mem hx hy) ?_ hg
  intro d p hd hp
  convert term_mem (mul_nonneg hc hd) (one_le_mul_of_one_le_of_one_le hq hp) using 1
  ext x
  simp only [Pi.mul_apply, term, Real.mul_rpow (by positivity : 0 ≤ q) (by positivity : 0 ≤ p),
    Complex.ofReal_mul]
  ring

def ringCone : Subsemiring (Ray → ℂ) where
  toAddSubmonoid := cone
  one_mem' := cone_const zero_le_one
  mul_mem' := cone_mul

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Ray → ℂ}
    (ht : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (hf : ∀ᶠ i in l, F i ∈ ringCone) :
    f ∈ ringCone :=
  cone_closed.mem_of_tendsto (tendsto_pi_nhds.mpr ht) hf

lemma geometric (hf : f ∈ ringCone) (hn : ∀ x, ‖f x‖ < 1) :
    (fun x => (1 - f x)⁻¹) ∈ ringCone := by
  refine limit (F := fun S => ∑ n ∈ S, f ^ n) (l := (atTop : Filter (Finset ℕ))) ?_
    (Eventually.of_forall fun S => ringCone.sum_mem fun n _ => ringCone.pow_mem hf n)
  intro x
  simp only [Finset.sum_apply, Pi.pow_apply]
  exact hasSum_geometric_of_norm_lt_one (hn x)

lemma difference (hf : f ∈ cone) {h : ℝ} (hh : 0 ≤ h) (g : Ray → Ray)
    (hg : ∀ x, (g x:ℝ) = x + h) : (fun x => f x - f (g x)) ∈ cone := by
  refine cone_induction (fun f => (fun x => f x - f (g x)) ∈ cone) ?_ ?_ ?_ ?_ hf
  · exact cone_closed.preimage (f := fun (f : Ray → ℂ) x => f x - f (g x)) (by fun_prop)
  · simpa only [Pi.zero_apply, sub_self] using! cone.zero_mem
  · intro a b ha hb
    convert cone.add_mem ha hb using 1
    ext x; simp only [Pi.add_apply]; ring
  · intro c q hc hq
    have hn : 0 ≤ c * (1 - (q ^ (-h) : ℝ)) :=
      mul_nonneg hc (sub_nonneg.mpr (by
        exact_mod_cast Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hh)))
    convert term_mem hn hq using 1
    ext x
    simp only [term, hg, neg_add, Real.rpow_add (by positivity : 0 < q), Complex.ofReal_mul]
    ring

variable {F : ℂ → ℂ}

lemma neg_deriv (hF : (fun x : Ray => F x) ∈ cone) (hd : Differentiable ℂ F) :
    (fun x : Ray => -deriv F x) ∈ cone := by
  refine limit (l := 𝓝[>] (0:ℝ)) (F := fun h x => h⁻¹ • (F x - F ((x:ℝ) + h : ℝ))) ?_ ?_
  · intro x
    simpa only [← smul_neg, neg_sub] using
      (hd x).hasDerivAt.comp_ofReal.tendsto_slope_zero_right.neg
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 := (show 0 < h from hh).le
    simp only [Complex.real_smul]
    exact cone_mul (cone_const (by positivity))
      (difference hF hh0 (fun x => ⟨x + h, lt_add_of_lt_of_nonneg x.2 hh0⟩) (fun _ => rfl))

lemma alternating (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (n : ℕ) :
    (fun x : Ray => (-1)^n * iteratedDeriv n F x) ∈ cone := by
  have ha (n) : Differentiable ℂ (iteratedDeriv n F) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => simpa using! hF
  | succ n ih =>
    simpa only [iteratedDeriv_succ, pow_succ', deriv_const_mul_field, neg_mul, one_mul]
      using neg_deriv (F := fun x => (-1)^n * iteratedDeriv n F x) ih ((ha n).const_mul _)

lemma zero_ne (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (hn : F 2 ≠ 0) :
    F 0 ≠ 0 := by
  let two : Ray := ⟨2,show (1:ℝ) < 2 by norm_num⟩
  have ha (n) : 0 ≤ (-1)^n * iteratedDeriv n F 2 := by
    simpa [two] using cone_nonneg (alternating hF hd n) two
  have hpos : 0 < F 2 := lt_of_le_of_ne (by simpa using ha 0) (Ne.symm hn)
  exact (hpos.trans_le (hd.apply_le_of_iteratedDeriv_alternating
    (fun n _ => ha n) (show (0:ℂ) ≤ 2 by norm_num))).ne'

end OAI.NumberTheory.Transcendence.Arith.Thesis.Landau

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/Below.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Sets of places above finite primes
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

/-- Finite places over `p`. -/
def pPlaces (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset

variable {K}

@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} :
    v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _

variable (K) in
lemma card_pPlaces_le (p : ℕ) [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K (PadicAlgCl p), ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun σ => (PPlace.ofEmb σ).val) fun v hv => ?_
  let w : PPlace K p := ⟨v, mem_pPlaces.mp hv⟩
  exact ⟨w.embedding, Finset.mem_univ _, congrArg Subtype.val w.ofEmb_embedding⟩

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Prime/Summable.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Convergence over prime ideals -/

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

lemma FinPlace.summable_absNorm {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).mul_left (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (by positivity) _) fun S =>
    le_trans ?_ (h.sum_le_tsum (S.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-s)) ?_) ?_
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, v.absNorm_eq]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr v.resPrime.property.pos)
      (Nat.cast_le.mpr (Nat.le_self_pow v.f_pos.ne' _)) (neg_nonpos.mpr (zero_le_one.trans hs.le))
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
        (card_pPlaces_le K (p w)))) (by positivity)

end OAI.NumberTheory.Transcendence.Arith

end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Local.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Local Fourier data

The additive character ψ (positive sign at infinity), module and Haar measures,
Fourier with negative sign and self-dual normalization, and test functions.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

def phase : AddChar ℝ ℂ where
  toFun x := Real.fourierChar x
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := by rw [AddChar.map_add_eq_mul]; rfl

lemma phase_def (x : ℝ) : phase x = Complex.exp ((2 * Real.pi * x : ℝ) * (Complex.I : ℂ)) :=
  Real.fourierChar_apply x

@[fun_prop] lemma continuous_phase : Continuous phase := by
  simp_rw [show (phase : ℝ → ℂ) = _ from funext phase_def]
  fun_prop

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _

lemma phase_eq_one (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phase_def, Complex.exp_eq_one_iff]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine exists_congr fun n => ?_
  rw [← mul_assoc _ _ Complex.I, mul_left_inj' Complex.I_ne_zero,
    mul_comm (n:ℂ), mul_right_inj' (mul_ne_zero (by norm_num) hπ)]
  exact_mod_cast Iff.rfl

@[simp] lemma phase_ne_zero (x : ℝ) : phase x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

def Congruent (y : K) (x : ∀ v : FinPlace K, (Place.fin v).Completion) : Prop :=
  ∀ w, ‖algebraMap K _ y - x w‖ ≤ 1

variable {y z : K} {x x' : ∀ v : FinPlace K, (Place.fin v).Completion}

lemma Congruent.add (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y+z) (x+x') := fun w => by
  rw [Pi.add_apply, map_add, add_sub_add_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h w) (h' w))

lemma Congruent.neg (h : Congruent y x) : Congruent (-y) (-x) := fun w => by
  rw [Pi.neg_apply, map_neg, ← neg_sub', norm_neg]
  exact h w

lemma Congruent.sub (h : Congruent y x) (h' : Congruent z x') :
    Congruent (y-z) (x-x') :=
  by rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma Congruent.phase_eq (h : Congruent y x) (h' : Congruent z x) :
    phase (-(Algebra.trace ℚ K y:ℝ)) = phase (-(Algebra.trace ℚ K z:ℝ)) := by
  have d := h'.sub h
  rw [sub_self] at d
  have hd : IsIntegral ℤ (z-y) := (FinPlace.isIntegral_iff _).mpr fun v => by simpa [-map_sub] using d v
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hd)
  rw [← div_eq_one_iff_eq (phase_ne_zero _), ← AddChar.map_sub_eq_div, phase_eq_one]
  refine ⟨n, ?_⟩
  rw [neg_sub_neg, ← Rat.cast_sub, ← map_sub, ← hn]
  simp

lemma exists_congruent (x : ∀ v : FinPlace K, (Place.fin v).Completion)
    (h : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) :
    ∃ y, Congruent y x :=
  FinPlace.strong_approx _ h (R := fun _ => 1) (fun _ => zero_lt_one) (by simp)

variable (v : FinPlace K)

theorem exists_representative (x : (Place.fin v).Completion) :
    ∃ y : K, Congruent y (Pi.single v x) :=
  exists_congruent _
    (by filter_upwards [eventually_cofinite_ne v] with w hw; simp [hw])

def psiFin (x : (Place.fin v).Completion) : ℂ :=
  phase (-(Algebra.trace ℚ K (exists_representative v x).choose : ℝ))

lemma psiFin_eq (x : (Place.fin v).Completion) (h : Congruent y (Pi.single v x)) :
    psiFin v x = phase (-(Algebra.trace ℚ K y : ℝ)) :=
  Congruent.phase_eq (exists_representative v x).choose_spec h

lemma psiFin_eq_one (x : (Place.fin v).Completion) (h : ‖x‖ ≤ 1) :
    psiFin v x = 1 := by
  rw [psiFin_eq v x (y := 0)]
  · simp
  intro w
  by_cases hw : w = v
  · subst w; simpa
  simp [hw]

lemma psiFin_add (x x' : (Place.fin v).Completion) :
    psiFin v (x+x') = psiFin v x * psiFin v x' := by
  obtain ⟨y, hy⟩ := exists_representative v x
  obtain ⟨z, hz⟩ := exists_representative v x'
  rw [psiFin_eq v x hy, psiFin_eq v x' hz, psiFin_eq (y := y+z)]
  · rw [map_add,Rat.cast_add,neg_add,phase.map_add_eq_mul]
  rw [Pi.single_add]; exact hy.add hz

end Thesis
open Thesis

namespace Place

variable (v : Place K)

def Infinity.localTrace (w : InfinitePlace K) : (inf w).Completion →+ ℝ where
  toFun x := (w.mult : ℝ) * (Infinity.embedding w x).re
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

@[fun_prop] lemma Infinity.continuous_localTrace (w : InfinitePlace K) :
    Continuous (localTrace w) :=
  continuous_const.mul (Complex.continuous_re.comp (isometry_embedding w).continuous)

/-- Standard local additive character (archimedean positive sign).
At finite places this is defined using global approximation. -/
def psi : AddChar v.Completion ℂ :=
  match v with
  | .inf w => phase.compAddMonoidHom (Infinity.localTrace w)
  | .fin w => ⟨psiFin w, psiFin_eq_one w 0 (by simp), psiFin_add w⟩

lemma psi_inf (w : InfinitePlace K) (x) :
    (inf w).psi x = phase (Infinity.localTrace w x) := rfl

lemma psi_inf_real {w : InfinitePlace K} (hw : w.IsReal) (x) :
    (inf w).psi x = phase (Infinity.equivReal hw x) := by
  rw [psi_inf]
  congr 1
  change _ * (Infinity.embedding w x).re = _
  rw [← Infinity.coe_equivReal hw, Complex.ofReal_re]
  simp [InfinitePlace.mult, hw]

lemma psi_fin_eq_one (w : FinPlace K) (x : (fin w).Completion) (hx : ‖x‖ ≤ 1) :
    (fin w).psi x = 1 :=
  psiFin_eq_one w x hx

@[simp] lemma norm_psi (x) : ‖v.psi x‖ = 1 := by
  cases v <;> exact norm_phase _

@[simp] lemma psi_ne_zero (x) : v.psi x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

lemma locallyConstant_psi_fin (w : FinPlace K) : IsLocallyConstant (fin w).psi := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [← div_eq_one_iff_eq (psi_ne_zero _ _), ← AddChar.map_sub_eq_div]
  exact psi_fin_eq_one _ _ (le_of_lt (by rwa [← dist_eq_norm]))

@[fun_prop] lemma continuous_psi : Continuous v.psi := by
  cases v with
  | inf w => exact continuous_phase.comp (Infinity.continuous_localTrace w)
  | fin w => exact (locallyConstant_psi_fin w).continuous

instance : MeasurableSpace v.Completion := borel _
instance : BorelSpace v.Completion := ⟨rfl⟩

lemma unitsBorelSpace (F : Type*) [GroupWithZero F] [TopologicalSpace F] [ContinuousInv₀ F]
    [MeasurableSpace F] [BorelSpace F] : BorelSpace Fˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace F› = _
  rw [BorelSpace.measurable_eq (α := F), ← borel_comap, ← Units.isEmbedding_val₀.eq_induced]

instance : BorelSpace v.Completionˣ := unitsBorelSpace _

/-- Absolute module, with local-degree exponent. -/
def moduleCharacter : v.Completion →*₀ ℝ where
  toFun x := ‖x‖ ^ v.deg
  map_mul' _ _ := by rw [norm_mul, mul_pow]
  map_one' := by simp
  map_zero' := by simp [v.deg_pos.ne']

lemma moduleCharacter_def (x) : v.moduleCharacter x = ‖x‖ ^ v.deg := rfl

lemma moduleCharacter_nonneg (x) : 0 ≤ v.moduleCharacter x := by
  rw [moduleCharacter_def]; positivity

lemma moduleCharacter_pos (x : v.Completionˣ) : 0 < v.moduleCharacter x := by
  rw [moduleCharacter_def]; exact pow_pos (norm_pos_iff.mpr x.ne_zero) _

@[fun_prop] lemma continuous_moduleCharacter : Continuous v.moduleCharacter :=
  continuous_norm.pow _

/-- Annihilator of the unit ball. -/
def dualBall : Set v.Completion :=
  {x | ∀ y : v.Completion, ‖y‖ ≤ 1 → v.psi (x*y) = 1}

/-- Fallback to one if a normalization is not positive.
This guard allows Haar measures to be defined before the nondegeneracy proof. -/
def positiveOrOne (x : ℝ) : ℝ :=
  if 0 < x then x else 1

lemma positiveOrOne_pos (x : ℝ) : 0 < positiveOrOne x := by
  unfold positiveOrOne
  split <;> simp [*]

def finDx : Measure v.Completion :=
  let μ : Measure v.Completion := Measure.addHaar
  let c := (Real.sqrt (μ.real (Metric.closedBall 0 1) * μ.real v.dualBall))⁻¹
  ENNReal.ofReal (positiveOrOne c) • μ

/-- Self-dual additive Haar measure. -/
def dx : Measure v.Completion :=
  match v with
  | .fin w => (fin w).finDx
  | .inf w =>
    if h : w.IsReal then
      Measure.map (Infinity.equivReal h).symm volume
    else
      Measure.map (Infinity.equivComplex (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm
        ((2 : ENNReal) • volume)

lemma dx_real {w : InfinitePlace K} (h : w.IsReal) :
    (inf w).dx = Measure.map (Infinity.equivReal h).symm volume := by
  simp [dx, h]

lemma dx_complex {w : InfinitePlace K} (h : w.IsComplex) :
    (inf w).dx = Measure.map (Infinity.equivComplex h).symm ((2 : ENNReal) • volume) := by
  simp [dx, show ¬w.IsReal from InfinitePlace.not_isReal_iff_isComplex.mpr h]

instance : Measure.IsAddHaarMeasure v.dx := by
  cases v with
  | fin w =>
    rw [dx]
    unfold finDx
    apply Measure.IsAddHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (positiveOrOne_pos _)).ne'
    · exact ENNReal.ofReal_ne_top
  | inf w =>
    by_cases h : w.IsReal
    · rw [dx_real h]
      let e := (Infinity.equivReal h).symm.toLinearEquiv.toContinuousLinearEquiv
      exact Measure.isAddHaarMeasure_map volume e.toLinearMap.toAddMonoidHom
        e.continuous e.surjective e.toHomeomorph.map_cocompact.le
    · have h' := InfinitePlace.not_isReal_iff_isComplex.mp h
      rw [dx_complex h']
      let e := (Infinity.equivComplex h').symm.toLinearEquiv.toContinuousLinearEquiv
      have : Measure.IsAddHaarMeasure ((2 : ENNReal) • (volume : Measure ℂ)) :=
        Measure.IsAddHaarMeasure.smul _ (by norm_num) (by simp)
      exact Measure.isAddHaarMeasure_map ((2 : ENNReal) • volume) e.toLinearMap.toAddMonoidHom
        e.continuous e.surjective e.toHomeomorph.map_cocompact.le

def densityDmul : Measure v.Completionˣ :=
  (Measure.comap Units.val v.dx).withDensity
    (fun x => ENNReal.ofReal ((v.moduleCharacter x)⁻¹))

/-- Multiplicative Haar measure: at finite places the compact open units have volume
one; at infinite places use dx divided by module. (The definition includes a fallback
until we prove this is Haar.) -/
def dmul : Measure v.Completionˣ :=
  if v.IsInf then
    if Measure.IsHaarMeasure v.densityDmul then v.densityDmul else Measure.haar
  else
    let μ : Measure v.Completionˣ := Measure.haar
    let c := (μ.real {x : v.Completionˣ | ‖x.val‖ = 1})⁻¹
    ENNReal.ofReal (positiveOrOne c) • μ

instance : Measure.IsHaarMeasure v.dmul := by
  unfold dmul
  split
  · split <;> infer_instance
  · apply Measure.IsHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (positiveOrOne_pos _)).ne'
    · exact ENNReal.ofReal_ne_top

/-- Fourier transform, negative sign. -/
def fourier (f : v.Completion → ℂ) (x : v.Completion) : ℂ :=
  ∫ y, f y * v.psi (-(x * y)) ∂v.dx

/-- Local test function. -/
def Test : (v.Completion → ℂ) → Prop :=
  match v with
  | .fin _ => fun f => IsLocallyConstant f ∧ HasCompactSupport f
  | .inf w => fun f => ∃ g : SchwartzMap (inf w).Completion ℂ, (g : _ → ℂ) = f

/-- Standard test at finite places. -/
def basic : v.Completion → ℂ :=
  {x | ‖x‖ ≤ 1}.indicator (fun _ => 1)

lemma test_zero : v.Test (fun _ => 0) := by
  cases v with
  | inf w => exact ⟨0,rfl⟩
  | fin w => exact ⟨.const 0, .zero⟩

variable {v} {f g : v.Completion → ℂ}

lemma Test.add (hf : v.Test f) (hg : v.Test g) : v.Test (fun x => f x + g x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    obtain ⟨g,rfl⟩ := hg
    exact ⟨f+g,rfl⟩
  | fin w => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma Test.const_mul (hf : v.Test f) (z : ℂ) : v.Test (fun x => z * f x) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact ⟨z • f,rfl⟩
  | fin w =>
    exact ⟨hf.1.comp (z * ·), hf.2.mul_left (f := fun _ => z)⟩

lemma Test.continuous (hf : v.Test f) : Continuous f := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.continuous
  | fin w => exact hf.1.continuous

lemma Test.integrable (hf : v.Test f) : Integrable f v.dx := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    exact f.integrable
  | fin w => exact hf.continuous.integrable_of_hasCompactSupport hf.2

lemma Test.dilate (hf : v.Test f) (a : v.Completionˣ) :
    v.Test (fun x => f (a * x)) := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    let e := ((LinearEquiv.smulOfUnit (M := (inf w).Completion) a).restrictScalars ℝ).toContinuousLinearEquiv
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f, rfl⟩
  | fin w =>
    let e := Homeomorph.mulLeft₀ _ a.ne_zero
    exact ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e⟩

lemma test_indicator {w : FinPlace K} {s : Set (fin w).Completion}
    (hc : IsCompact s) (ho : IsOpen s) (z : ℂ) :
    (fin w).Test (s.indicator (fun _ => z)) := by
  refine ⟨?_, .of_support_subset_isCompact hc support_indicator_subset⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [ho.mem_nhds hx] with y hy
    simp [hx,hy]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
  simp [hx, show y ∉ s from hy]

lemma test_basic (w : FinPlace K) : (fin w).Test (fin w).basic := by
  rw [basic, show {x : (fin w).Completion | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by
    ext; simp]
  exact test_indicator (isCompact_closedBall ..)
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).isOpen _

lemma Test.norm_decay (hf : v.Test f) (n : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ n * ‖f x‖ ≤ C := by
  cases v with
  | inf w =>
    obtain ⟨f,rfl⟩ := hf
    simpa using! f.decay' n 0
  | fin w =>
    let g (x : (fin w).Completion) := ‖x‖ ^ n
    have h : HasCompactSupport (fun x => g x * ‖f x‖) :=
      hf.2.norm.mul_left (f := g)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow _).mul hf.continuous.norm)
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

lemma Test.decay (hf : v.Test f) (n : ℕ) :
    ∃ C, 0 < C ∧ ∀ x, max 1 (v.moduleCharacter x) ^ n * ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.norm_decay (v.deg*n)
  obtain ⟨D,hD⟩ := hf.norm_decay 0
  refine ⟨max 1 (max C D), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x => ?_⟩
  refine le_trans ?_ (le_max_right ..)
  rcases le_total 1 (v.moduleCharacter x) with h|h
  · rw [max_eq_right h, moduleCharacter_def, ← pow_mul]
    exact (hC x).trans (le_max_left ..)
  · rw [max_eq_left h]
    refine le_trans ?_ (le_max_right ..)
    simpa using hD x

lemma basic_eq_one (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.basic x = 1 :=
  indicator_of_mem (s := {x : v.Completion | ‖x‖ ≤ 1}) hx _

lemma basic_dilate (a : v.Completion) (ha : ‖a‖ = 1) (x) :
    v.basic (a*x) = v.basic x := by
  simp only [basic, indicator, mem_ofPred, norm_mul, ha, one_mul]

lemma basic_decay (n : ℕ) (x : v.Completion) :
    max 1 (v.moduleCharacter x) ^ n * ‖v.basic x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [moduleCharacter_def, max_eq_left (pow_le_one₀ (norm_nonneg x) hx), basic_eq_one x hx]
    simp
  simp [basic,hx]

end Place
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Global.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Global tests and twists

Tests here are pure tensors, basic at almost every place.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open _root_.Function

namespace RProd

/- Elementary helpers -/

open scoped RestrictedProduct

lemma continuous_tensor {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M]
    (ha : ∀ i, IsOpen (A i)) (f : ∀ i, X i → M) (hc : ∀ i, Continuous (f i))
    (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    Continuous (fun x : Πʳ i, [X i, A i] => ∏ᶠ i, f i (x i)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := {i | x i ∈ A i ∧ ∀ y ∈ A i, f i y = 1}
  have hs : Sᶜ.Finite := x.2.and h
  have nh : {y : Πʳ i, [X i, A i] | ∀ i ∈ S, y i ∈ A i} ∈ 𝓝 x :=
    (RestrictedProduct.isOpen_forall_imp_mem ha).mem_nhds fun i hi => hi.1
  have hf : Continuous (fun y : Πʳ i, [X i, A i] => ∏ i ∈ hs.toFinset, f i (y i)) :=
    continuous_finsetProd _ fun i _ => (hc i).comp (RestrictedProduct.continuous_eval i)
  refine hf.continuousAt.congr ?_
  filter_upwards [nh] with y hy
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  rw [hs.coe_toFinset]
  intro i hi his
  exact hi (his.2 _ (hy i his))

end RProd

namespace Adele

instance : MeasurableSpace (Adele K) := borel _
instance : BorelSpace (Adele K) := ⟨rfl⟩

lemma eventually_norm_le (x : Adele K) : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1 := by
  filter_upwards [x.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subring _).mp h hv

/-- Product of local size bounds. -/
def height (x : Adele K) : ℝ := ∏ᶠ v, max 1 (Place.moduleCharacter v (x v))

@[fun_prop] lemma continuous_height : Continuous (height (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subring (fun v x => max 1 (Place.moduleCharacter v x))
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  exact max_eq_left (pow_le_one₀ (norm_nonneg x) ((v.mem_subring _).mp hx hv))

lemma finite_height (x : Adele K) :
    HasFiniteMulSupport (fun v => max 1 (Place.moduleCharacter v (x v))) :=
  show ∀ᶠ v in cofinite, max 1 (Place.moduleCharacter v (x v)) = 1 by
    filter_upwards [x.eventually_norm_le] with v hv
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hv)

lemma one_le_height (x : Adele K) : 1 ≤ x.height :=
  one_le_finprod (fun _ => le_max_left ..)

lemma height_pos (x : Adele K) : 0 < x.height :=
  zero_lt_one.trans_le x.one_le_height

end Adele

namespace Idele

instance : MeasurableSpace (Idele K) := borel _
instance : BorelSpace (Idele K) := ⟨rfl⟩

lemma eventually_norm_eq (t : Idele K) : ∀ᶠ v in cofinite, ‖(t v).val‖ = 1 := by
  filter_upwards [t.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subgroup _).mp h hv

lemma finite_moduleCharacter (t : Idele K) :
    HasFiniteMulSupport (fun v : Place K => v.moduleCharacter (t v)) :=
  show ∀ᶠ v : Place K in cofinite, v.moduleCharacter (t v) = 1 by
    filter_upwards [t.eventually_norm_eq] with v hv
    simp [Place.moduleCharacter_def, hv]

/-- Idelic norm. -/
def moduleCharacter : Idele K →* ℝ where
  toFun t := ∏ᶠ v : Place K, v.moduleCharacter (t v)
  map_one' := by
    change ∏ᶠ v : Place K, v.moduleCharacter 1 = 1
    simp
  map_mul' t u := by
    change ∏ᶠ v : Place K, v.moduleCharacter ((t v).val * (u v).val) = _
    simp_rw [map_mul]
    exact finprod_mul_distrib t.finite_moduleCharacter u.finite_moduleCharacter

lemma moduleCharacter_def (t : Idele K) :
    moduleCharacter t = ∏ᶠ v : Place K, v.moduleCharacter (t v) := rfl

lemma moduleCharacter_pos (t : Idele K) : 0 < moduleCharacter t :=
  lt_of_le_of_ne (finprod_nonneg fun _ => Place.moduleCharacter_nonneg ..)
    ((Group.isUnit t).map moduleCharacter).ne_zero.symm

@[fun_prop] lemma continuous_moduleCharacter : Continuous (moduleCharacter (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subgroup
    (fun v x => v.moduleCharacter x)
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  rw [Place.moduleCharacter_def, (v.mem_subgroup _).mp hx hv, one_pow]

@[simp] lemma moduleCharacter_diag (x : Kˣ) : moduleCharacter (diag x) = 1 := by
  simp_rw [moduleCharacter_def, diag_apply_val, Place.moduleCharacter_def, Place.norm_algebraMap]
  exact Place.finprod_abv_pow_deg x.ne_zero

@[simp] lemma moduleCharacter_single (v : Place K) (x : v.Completionˣ) :
    moduleCharacter (single v x) = v.moduleCharacter x := by
  rw [moduleCharacter_def, finprod_eq_single _ v, single_same]
  intro w h
  rw [single_ne h, Units.val_one, map_one]

/-- Normalized on some compact neighborhood box (suffices by uniqueness of Haar
up to scale). -/
def CorrectVolume (μ : Measure (Idele K)) : Prop :=
  ∃ B : ∀ v : Place K, Set v.Completionˣ, (∀ v, IsCompact (B v)) ∧
    (∀ v, B v ∈ 𝓝 1) ∧ (∀ᶠ v in cofinite, B v = v.subgroup) ∧
    μ {x | ∀ v, x v ∈ B v} = ∏ᶠ v : Place K, v.dmul (B v)

/-- Restricted product multiplicative Haar. -/
def dmul (K : Type*) [Field K] [NumberField K] : Measure (Idele K) :=
  if h : ∃ μ : Measure (Idele K), μ.IsHaarMeasure ∧ CorrectVolume μ
  then h.choose else Measure.haar

instance : (dmul K).IsHaarMeasure := by
  unfold dmul
  split
  · next h => exact h.choose_spec.1
  · infer_instance

variable (K) in
/-- Choice of fundamental domain for principal ideles. -/
def fund : Set (Idele K) :=
  Classical.epsilon fun s => IsFundamentalDomain ((diag (K := K)).range) s (dmul K)

variable (K) in
def classSlice : Measure (Idele K) :=
  (dmul K).restrict (fund K)

/-- Periodization along principal ideles. -/
def periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Idele K → E) (t : Idele K) : E :=
  ∑' x : Kˣ, f (t * diag x)

end Idele

namespace Thesis

variable (K) in
abbrev Tests := ∀ v : Place K, v.Completion → ℂ

/-- Pure tensor. -/
def tensor {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completion → M) (x : Adele K) : M :=
  ∏ᶠ v, f v (x v)

def tensorMul {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completionˣ → M) (t : Idele K) : M :=
  ∏ᶠ v, f v (t v)

structure Test (f : Tests K) : Prop where
  each : ∀ v : Place K, v.Test (f v)
  basic : ∀ᶠ v in cofinite, f v = v.basic

def hat (f : Tests K) : Tests K :=
  fun v => v.fourier (f v)

def dilate (f : Tests K) (t : Idele K) : Tests K :=
  fun v x => f v ((t v).val * x)

variable {f : Tests K}

lemma Test.eventually_one (hf : Test f) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, f v x = 1 := by
  filter_upwards [hf.basic, Place.eventually_not_isInf] with v hv hv' x hx
  rw [hv]
  exact Place.basic_eq_one _ ((v.mem_subring _).mp hx hv')

lemma Test.finite (hf : Test f) (x : Adele K) :
    HasFiniteMulSupport (fun v => f v (x v)) :=
  show ∀ᶠ v in cofinite, f v (x v) = 1 by
    filter_upwards [hf.eventually_one, x.eventually_mem] with v hv hx
    exact hv _ hx

lemma Test.continuous (hf : Test f) : Continuous (tensor f) :=
  RProd.continuous_tensor Place.isOpen_subring f (fun v => (hf.each v).continuous) hf.eventually_one

lemma Test.dilate (hf : Test f) (t : Idele K) : Test (Thesis.dilate f t) where
  each v := (hf.each v).dilate (t v)
  basic := by
    filter_upwards [hf.basic, t.eventually_norm_eq] with v hv ht
    funext x
    rw [Thesis.dilate, hv, Place.basic_dilate _ ht]

/-- Theta sum, including zero. -/
def theta (f : Tests K) (t : Idele K) : ℂ :=
  ∑' x : K, tensor f (t.toAdele * algebraMap K (Adele K) x)

end Thesis

namespace Thesis

def unitOf {F : Type*} [GroupWithZero F] (x : F) : Fˣ :=
  if h : x ≠ 0 then Units.mk0 x h else 1

@[simp] lemma unitOf_val {F : Type*} [GroupWithZero F] (x : Fˣ) :
    unitOf x.val = x := by
  rw [unitOf, dite_eq_left x.ne_zero]; exact Units.ext rfl

lemma val_unitOf {F : Type*} [GroupWithZero F] {x : F} (hx : x ≠ 0) :
    (unitOf x).val = x := by
  rw [unitOf, dite_eq_left hx]; rfl

lemma continuousAt_unitOf {F : Type*} [NormedField F] {x : F} (hx : x ≠ 0) :
    ContinuousAt unitOf x := by
  rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
  exact continuousAt_id.congr (by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (val_unitOf hy).symm)

end Thesis
open Thesis

namespace CFT

/-- Test on local units. -/
def Char.unitTest (v : Place K) (χ : Char v.Completionˣ) (x : v.Completion) : ℂ :=
  if ‖x‖ = 1 then (χ (unitOf x) : ℂ) else 0

lemma Char.unitTest_val (v : Place K) (χ : Char v.Completionˣ) (x : v.Completionˣ) :
    χ.unitTest v x = if ‖x.val‖ = 1 then (χ x : ℂ) else 0 := by simp [unitTest]

lemma Char.test_unitTest (v : FinPlace K) (χ : Char (Place.fin v).Completionˣ) :
    (Place.fin v).Test (χ.unitTest (Place.fin v)) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin v).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (continuousAt_unitOf hx0).eventually
          (χ.locallyConstant.eventually_eq (unitOf x))] with y hy hχ
      simp [unitTest,hx,show ‖y‖ = 1 by simpa using hy,hχ]
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
      with y hy
    simp [unitTest,hx,hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (ite_eq_right (by simpa using hn))

namespace Hecke

variable (ψ : Hecke K)

/-- χ times |·|^s. -/
def zetaTwist (s : ℂ) : Idele K →* ℂ where
  toFun t := (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s
  map_one' := by simp
  map_mul' t u := by
    rw [map_mul, map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (Idele.moduleCharacter_pos _).le (Idele.moduleCharacter_pos _).le]
    exact mul_mul_mul_comm (ψ t : ℂ) (ψ u : ℂ) _ _

lemma zetaTwist_apply (s : ℂ) (t) :
    ψ.zetaTwist s t = (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s := rfl

@[fun_prop] lemma continuous_zetaTwist (s : ℂ) : Continuous (ψ.zetaTwist s) :=
  (continuous_subtype_val.comp ψ.continuous).mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      (fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t)))

@[simp] lemma zetaTwist_diag (s) (x : Kˣ) : ψ.zetaTwist s (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]

def localTwist (v : Place K) (s : ℂ) : v.Completionˣ →* ℂ :=
  (ψ.zetaTwist s).comp (Idele.single v)

lemma localTwist_apply (v : Place K) (s) (x) :
    ψ.localTwist v s x = (ψ.component v x : ℂ) * (v.moduleCharacter x : ℂ)^s := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]
  rfl

@[fun_prop] lemma continuous_localTwist (v : Place K) (s : ℂ) :
    Continuous (ψ.localTwist v s) :=
  (ψ.continuous_zetaTwist s).comp (Idele.continuous_single v)

/-- Local zeta integral. -/
def localZeta (v : Place K) (f : v.Completion → ℂ) (s : ℂ) : ℂ :=
  ∫ x : v.Completionˣ, f x * ψ.localTwist v s x ∂v.dmul

end Hecke
end CFT
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/L.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Hecke L-functions — interface

Chosen as a meromorphic continuation of the Euler product (with fallback), unique
as meromorphic function in normal form; value at a pole defined to be zero.
`Thesis.LTheory` is the assembly node giving the continuation and its properties.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type u} [Field K] [NumberField K]

namespace CFT.Hecke

variable (ψ : Hecke K) (S : Finset (FinPlace K))

/-- The inverse local Euler factor. Arithmetic-Frobenius normalization. -/
def eulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  1 - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)

/-- Specification of the (S-imprimitive) L-function. -/
structure IsL (f : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn f univ
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (f s)

/-- Hecke L-function omitting primes in S. -/
def L : ℂ → ℂ :=
  if h : ∃ f, ψ.IsL S f then h.choose else 0

structure LProperties : Prop where
  isL (S : Finset (FinPlace K)) : ψ.IsL S (ψ.L S)
  excise (S : Finset (FinPlace K)) (s : ℂ) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s
  analytic (S : Finset (FinPlace K)) (s : ℂ) : (ψ = 1 → s ≠ 1) → AnalyticAt ℂ (ψ.L S) s
  ne (S : Finset (FinPlace K)) (s : ℂ) : 1 < s.re → ψ.L S s ≠ 0
  order (S : Finset (FinPlace K)) : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0
  ne_special [IsTotallyReal K] (n : ℤ) :
    n ≤ 0 → (∀ v, ψ.parity v = (-1)^(1-n)) → ψ.L ∅ n ≠ 0
  den_ne (v : FinPlace K) (s : ℂ) : s.re ≠ 0 → ψ.eulerDen v s ≠ 0

lemma eulerDen_zero (v) : ψ.eulerDen v 0 = 1 - (ψ.euler v : ℂ) := by
  simp [eulerDen]

lemma analyticAt_eulerDen (v : FinPlace K) (s : ℂ) : AnalyticAt ℂ (ψ.eulerDen v) s := by
  have h : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop

end CFT.Hecke

class Thesis.LTheory : Prop where
  properties : ∀ {K : Type u} [Field K] [NumberField K] (ψ : CFT.Hecke K), ψ.LProperties

namespace CFT.Hecke

variable [Thesis.LTheory.{u}] (ψ : Hecke K) (S : Finset (FinPlace K))

lemma L_properties : ψ.LProperties := Thesis.LTheory.properties _

lemma L_empty_ne_zero [IsTotallyReal K] {n : ℤ} (hn : n ≤ 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L ∅ n ≠ 0 :=
  ψ.L_properties.ne_special n hn h

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Spec.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Tate thesis — interface for Eisenstein series

Assembly node `Thesis.Theory`. Also see independent `Thesis.LTheory` for
Hecke continuation.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type u} [Field K] [NumberField K]

lemma hasProd_places {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) {p : M} (h : HasProd (fun v => f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * p) := by
  let e : InfinitePlace K ⊕ FinPlace K ≃ Place K :=
    { toFun := Sum.elim Place.inf Place.fin
      invFun := fun v =>
        match v with
        | .inf w => .inl w
        | .fin w => .inr w
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  apply e.hasProd_iff.mp
  exact HasProd.sum (hasProd_fintype _) h

end OAI.NumberTheory.Transcendence.Arith.Thesis

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Shared/Wave.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Gaussian and Hermite waves

For the real place calculations in Tate's thesis and the diagonal
restriction of Eisenstein series. The Fourier convention throughout
is the negative-sign one.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory
open scoped SchwartzMap ContDiff _root_.Real

namespace OAI.NumberTheory.Transcendence.Wave

theorem gaussian_decay {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r)^n * Real.exp (-a*r^2) ≤ C := by
  refine ⟨Real.exp ((n:ℝ)^2/(4*a)), (Real.exp_pos _).le, fun r hr => ?_⟩
  calc
    _ ≤ Real.exp r ^ n * Real.exp (-a*r^2) := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp r
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((n:ℝ)-2*a*r)]

section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℝ}

/-- Real Gaussian as Schwartz function. -/
def realSchwartz (ha : 0 < a) : 𝓢(E, ℝ) where
  toFun x := Real.exp (-a*‖x‖^2)
  smooth' := Real.contDiff_exp.comp
    (show Function.HasTemperateGrowth (fun x : E => -a*‖x‖^2) from by fun_prop).1
  decay' m n := by
    let f (x : E) := -a*‖x‖^2
    have ht : Function.HasTemperateGrowth f := by unfold f; fun_prop
    obtain ⟨k,D,hD,h⟩ := ht.norm_iteratedFDeriv_le_uniform n
    obtain ⟨C,hC,hc⟩ := gaussian_decay ha (m+k*n)
    refine ⟨C * n.factorial * (D+1)^n, fun x => ?_⟩
    calc
      _ ≤ (1+‖x‖)^m * (n.factorial * Real.exp (f x) * ((D+1)*(1+‖x‖)^k)^n) := by
        refine mul_le_mul (by gcongr; simp) ?_ (norm_nonneg _) (by positivity)
        refine norm_iteratedFDeriv_comp_le Real.contDiff_exp ht.1 (mod_cast le_top) x ?_ ?_
        · intro i hi
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
            Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        · intro i hi hi'
          have h1 : 1 ≤ (D+1)*(1+‖x‖)^k :=
            one_le_mul_of_one_le_of_one_le (by simpa) (one_le_pow₀ (by simp))
          exact (h i hi' x).trans (le_trans (by gcongr; simp) (le_self_pow₀ h1 (by omega)))
      _ = ((1+‖x‖)^(m+k*n) * Real.exp (f x)) * n.factorial * (D+1)^n := by
        rw [pow_add, pow_mul, mul_pow (D+1)]
        ring
      _ ≤ _ := by gcongr; exact hc _ (norm_nonneg _)

/-- Gaussian as complex-valued Schwartz function. -/
def schwartz (ha : 0 < a) : 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (realSchwartz E ha)

end

/-! ## A Hermite recursion

The same family works simultaneously for Fourier, Mellin and hyperbolic
orbit integrals. Use a monic recurrence at variance `a` so no square roots
enter.
-/

def a : ℝ := (2*π)⁻¹

def H : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | k+2 => fun x => x * H (k+1) x - (k+1 : ℝ)*a * H k x

variable (k : ℕ)

theorem H_zero (x : ℝ) : H 0 x = 1 := by rw [H]

theorem H_one (x : ℝ) : H 1 x = x := by rw [H]

theorem H_step (x : ℝ) :
    H (k+2) x = x * H (k+1) x - (k+1 : ℝ)*a * H k x := by rw [H]

theorem H_temperate : Function.HasTemperateGrowth (H k) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [H]; fun_prop
  | one => rw [H]; fun_prop
  | more k ih ih' => rw [H]; fun_prop

theorem H_neg (x : ℝ) : H k (-x) = (-1)^k * H k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [H_zero]
  | one => simp [H_one]
  | more k ih ih' =>
    rw [H_step, H_step k x, ih, ih', pow_succ _ k, pow_add]
    ring

def gaussian (x : ℝ) := Real.exp (-π*x^2)

/-- Hyperbolic wave. -/
def G (y x : ℝ) := H k (x+y) * (gaussian x * gaussian y)

theorem G_neg (y x : ℝ) : G k (-y) (-x) = (-1)^k * G k y x := by
  rw [G, G, ← neg_add, H_neg]
  simp [gaussian, mul_assoc]

theorem G_step (y x : ℝ) :
    G (k+2) y x = (x+y)*G (k+1) y x - (k+1 : ℝ)*a * G k y x := by
  rw [G, H_step, G, G]
  ring

theorem G_schwartz (y : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ x, f x = (G k y x : ℂ) := by
  have ht : Function.HasTemperateGrowth
      (fun x => (H k (x+y) : ℂ) * gaussian y) := by
    have : Function.HasTemperateGrowth (fun x => H k (x+y)) :=
      (H_temperate k).comp (by fun_prop)
    fun_prop
  refine ⟨(SchwartzMap.smulLeftCLM ℂ (fun x => (H k (x+y):ℂ) * gaussian y))
    (schwartz ℝ Real.pi_pos), fun x => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]
  change _ * (Real.exp (-π*‖x‖^2) : ℂ) = _
  simp [G, gaussian]
  ring

/-! ## Mellin transform -/

open _root_.Set

theorem radial_gaussian_mellin {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ x : ℝ in Ioi 0, (x:ℂ)^(s-1) * (Real.exp (-b*x^2):ℂ)
      = (b:ℂ)^(-(s/2)) * Complex.Gamma (s/2) := by
  have hp : 0 < (s/2).re := by simpa using hs
  have hb' := Complex.cpow_mul_ofReal_nonneg hb.le (-1) (s/2)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Real.rpow_neg_one, ← one_div, Complex.ofReal_div] at hb'
  rw [hb', ← Complex.integral_cpow_mul_exp_neg_mul_Ioi hp hb]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
  rw [Complex.real_smul, ← Complex.cpow_mul_ofReal_nonneg (mem_Ioi.mp hx).le]
  rw [show s-1=1+2*(s/2-1) by ring, Complex.cpow_add _ _ hx', Complex.cpow_one]
  push_cast
  norm_num
  ring

/-- Recover an even function's integral if its positive-axis
integral is nonzero (which implies integrability). -/
theorem even_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : E}
    (he : ∀ x, f (-x) = f x) (ha : ∫ x in Ioi 0, f x = a) (hne : a ≠ 0) :
    Integrable f ∧ ∫ x, f x = a + a := by
  have hb : ∫ x in Iic 0, f x = a := by
    simpa only [he, ha, neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  have hi₁ : IntegrableOn f (Ioi 0) :=
    of_not_not (fun h => hne (ha.symm.trans (integral_undef h)))
  have hi₂ : IntegrableOn f (Iic 0) :=
    of_not_not (fun h => hne (hb.symm.trans (integral_undef h)))
  have hi : Integrable f := by simpa using hi₂.union hi₁
  exact ⟨hi, by simpa [ha,hb] using (integral_add_compl (s := Ioi 0) measurableSet_Ioi hi).symm⟩

/-- Meromorphic factor by recurrence. -/
def J : ℕ → ℂ → ℂ
  | 0 => Complex.Gammaℝ
  | 1 => fun s => Complex.Gammaℝ (s+1)
  | k+2 => fun s => J (k+1) (s+1) - (k+1:ℂ)*a * J k s

theorem J_zero (s : ℂ) : J 0 s = Complex.Gammaℝ s := by rw [J]

theorem J_one (s : ℂ) : J 1 s = Complex.Gammaℝ (s+1) := by rw [J]

private def mellin (k : ℕ) (s : ℂ) (x : ℝ) :=
  (G k 0 x:ℂ) * (Real.sign x:ℂ)^k * (↑|x|:ℂ)^(s-1)

private theorem mellin_zero {s : ℂ} (hs : 0 < s.re) :
    Integrable (mellin 0 s) ∧ ∫ x, mellin 0 s x = J 0 s := by
  have hi : ∫ x in Ioi 0, mellin 0 s x = Complex.Gammaℝ s / 2 := by
    rw [eq_div_iff (by simp), mul_comm, Complex.Gammaℝ_def,
      neg_div, ← radial_gaussian_mellin Real.pi_pos hs]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp [mellin, G, H_zero, gaussian, abs_of_pos (mem_Ioi.mp hx), mul_comm]
  simpa [J_zero] using even_integral (by simp [mellin, G, H_zero, gaussian]) hi
    (div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs) (by simp))

private theorem mellin_even (s : ℂ) :
    ∀ x, mellin k s (-x) = mellin k s x := by
  intro x
  have h := G_neg k 0 x
  rw [neg_zero] at h
  rw [mellin, h, Real.sign_neg, abs_neg, mellin]
  push_cast
  rw [mul_right_comm ((-1:ℂ)^k), ← mul_pow]
  simp [mul_comm]

private theorem mellin_one_step (s : ℂ) :
    mellin 1 s =ᵐ[volume] mellin 0 (s+1) := by
  filter_upwards [volume.ae_ne 0] with x hx
  wlog hp : 0 < x generalizing x
  · rw [← mellin_even, ← mellin_even 0 _ x]
    exact this (-x) (neg_ne_zero.mpr hx) (by grind)
  simp only [mellin, Real.sign_of_pos hp, abs_of_pos hp, G, H_zero, H_one]
  rw [show s+1-1=s-1+1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hx),
    Complex.cpow_one]
  push_cast
  ring

private theorem mellin_step (s : ℂ) :
    mellin (k+2) s =ᵐ[volume]
      fun x => mellin (k+1) (s+1) x - (k+1:ℂ)*a * mellin k s x := by
  filter_upwards [volume.ae_ne 0] with x hx
  wlog hp : 0 < x generalizing x
  · simpa only [mellin_even] using this (-x) (neg_ne_zero.mpr hx) (by grind)
  simp only [mellin, Real.sign_of_pos hp, abs_of_pos hp, G_step]
  rw [show s+1-1=s-1+1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hx),
    Complex.cpow_one]
  push_cast
  simp only [one_pow]
  ring

theorem G_mellin {s : ℂ} (hs : 0 < s.re) :
    let f (x : ℝ) :=
      (G k 0 x:ℂ) * (Real.sign x:ℂ)^k * (↑|x|:ℂ)^(s-1)
    Integrable f ∧ ∫ x, f x = J k s := by
  change Integrable (mellin k s) ∧ ∫ x, mellin k s x = _
  induction k using Nat.twoStepInduction generalizing s with
  | zero => exact mellin_zero hs
  | one =>
    rw [J_one, integral_congr_ae (mellin_one_step s)]
    exact ⟨(mellin_zero (by simpa using add_pos hs one_pos)).1.congr (mellin_one_step s).symm,
      (mellin_zero (by simpa using add_pos hs one_pos)).2.trans (J_zero _)⟩
  | more k ih ih' =>
    obtain ⟨hi,he⟩ := ih hs
    obtain ⟨hi',he'⟩ := ih' (s := s+1) (by simpa using add_pos hs one_pos)
    refine ⟨(hi'.sub (hi.const_mul _)).congr (mellin_step k s).symm, ?_⟩
    rw [integral_congr_ae (mellin_step k s), integral_sub hi' (hi.const_mul _),
      integral_const_mul, he', he]
    exact (by conv_rhs => rw [J])

/-- Companion Gaussian integral for a complex place. -/
theorem complex_mellin {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ z : ℂ, (Real.exp (-(2*π)*‖z‖^2):ℂ) * (‖z‖:ℂ)^(2*(s-1))
      = π * Complex.Gammaℂ s := by
  rw [integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun x => (Real.exp (-(2*π)*x^2):ℂ) * (x:ℂ)^(2*(s-1)))]
  have h : ∫ x : ℝ in Ioi 0, x • ((Real.exp (-(2*π)*x^2):ℂ) * (x:ℂ)^(2*(s-1)))
      = ∫ x : ℝ in Ioi 0, (x:ℂ)^(2*s-1) * (Real.exp (-(2*π)*x^2):ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
    rw [Complex.real_smul, show 2*s-1=2*(s-1)+1 by ring,
      Complex.cpow_add _ _ hx', Complex.cpow_one]
    ring
  have hm := radial_gaussian_mellin (b := 2*π) (by positivity) (s := 2*s) (by simpa)
  rw [show 2*s/2=s by ring, Complex.ofReal_mul, Complex.ofReal_ofNat] at hm
  have hv : volume.real (Metric.ball (0:ℂ) 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [show Module.finrank ℝ ℂ = 2 by simp, hv]
  simp only [Nat.reduceSub, pow_one]
  rw [h, Complex.real_smul, two_smul, Complex.Gammaℂ_def]
  linear_combination 2 * (π:ℂ) * hm

end OAI.NumberTheory.Transcendence.Wave

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/LocalHaar.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Local Haar module

Scaling of `dx` by the module character, normalization of `dmul`. Also local integrability
and estimates for height and Mellin integrals via contraction.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open scoped Pointwise _root_.NNReal _root_.ENNReal
open Metric Thesis

lemma dx_fin_closedBall_one (v : FinPlace K) :
    (fin v).dx (closedBall 0 1) =
      v.asIdeal.absNorm * (fin v).dx (ball 0 1) := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  choose r hr using (Ideal.Quotient.mk_surjective (I := v.asIdeal))
  let j (a : 𝓞 K) := algebraMap K (fin v).Completion (a : K)
  have hdist (a b : 𝓞 K) :
      dist (j a) (j b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
    rw [Ideal.Quotient.eq, ← FinPlace.abv_lt_one_iff]
    simp [j, dist_eq_norm, ← map_sub]
  have d : Pairwise (Function.onFun Disjoint (fun i => ball (j (r i)) 1)) := by
    intro i k ne
    refine disjoint_left.mpr fun x h h' => ne ?_
    have e := (hdist (r i) (r k)).mp ((IsUltrametricDist.dist_triangle_max _ x _).trans_lt
      (max_lt (by rw [dist_comm]; exact h) h'))
    rwa [hr,hr] at e
  have cover : closedBall 0 1 = ⋃ i, ball (j (r i)) 1 := by
    ext x
    rw [mem_closedBall, mem_iUnion]
    constructor
    · intro hx
      rw [_root_.dist_zero_right] at hx
      obtain ⟨a,ha⟩ := v.approx_integer x hx zero_lt_one
      refine ⟨Ideal.Quotient.mk v.asIdeal a, (IsUltrametricDist.dist_triangle_max x (j a) _).trans_lt
        (max_lt (by rw [dist_comm, dist_eq_norm]; exact ha)
          ((hdist ..).mpr (hr _).symm))⟩
    · rintro ⟨i,hi⟩
      refine (IsUltrametricDist.dist_triangle_max x (j (r i)) _).trans (max_le (le_of_lt hi) ?_)
      simpa [j] using v.abv_le_one (r i)
  rw [cover, measure_iUnion d (fun i => measurableSet_ball)]
  have vol (x) : (fin v).dx (ball x 1) = (fin v).dx (ball 0 1) := by
    rw [← vadd_ball_zero 1 x, measure_vadd]
  simp_rw [show ∀ i, _ from fun i => vol (j (r i))]
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Ideal.absNorm_apply, Submodule.cardQuot_apply]

variable (v : Place K)

lemma distrib_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ≥0∞) =
      v.dx (ball 0 ‖a.val‖) / v.dx (ball 0 1) := by
  rw [distribHaarChar_eq_div (measure_ball_pos v.dx 0 zero_lt_one).ne'
    measure_ball_lt_top.ne, Units.smul_def, smul_unitBall a.ne_zero]

private lemma distrib_real_of {a : v.Completionˣ} (r : ℝ) (hr : 0 ≤ r)
    (h : v.dx (ball 0 ‖a.val‖) = ENNReal.ofReal r * v.dx (ball 0 1)) :
    (distribHaarChar v.Completion a : ℝ) = r := by
  rw [← ENNReal.coe_toReal]
  rw [distrib_eq, h, ENNReal.mul_div_cancel_right (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne, ENNReal.toReal_ofReal hr]

private lemma distrib_step (w : FinPlace K) (a : (fin w).Completionˣ) (ha : ‖a.val‖ = w.step) :
    (distribHaarChar (fin w).Completion a : ℝ) = w.step ^ w.deg := by
  rw [w.step_pow_deg]
  apply distrib_real_of _ _ (by positivity)
  have heq : ball (0 : (fin w).Completion) w.step = closedBall 0 1 := by
    ext x; simpa using w.norm_lt_step_iff x
  rw [ha, heq, dx_fin_closedBall_one, ENNReal.ofReal_natCast]

lemma distribHaarChar_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ) = v.moduleCharacter a := by
  cases v with
  | inf w =>
    apply distrib_real_of _ _ ((inf w).moduleCharacter_nonneg _)
    rw [Measure.addHaar_ball _ _ (norm_nonneg _), Infinity.finrank]
    rfl
  | fin w =>
    obtain ⟨n,hn⟩ := w.norm_eq_step a.ne_zero
    obtain ⟨b,hb⟩ := w.ord_surjective (-1)
    have hb' : ‖b.val‖ = w.step := by rw [w.norm_eq, hb, neg_neg, zpow_one]
    have e : distribHaarChar (fin w).Completion a = distribHaarChar (fin w).Completion (b^n) := by
      apply ENNReal.coe_injective
      rw [distrib_eq, distrib_eq, Units.val_zpow_eq_zpow_val, norm_zpow, hb', hn]
    rw [e, map_zpow, NNReal.coe_zpow, distrib_step _ _ hb', moduleCharacter_def, hn, deg_fin,
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma dx_smul (a : v.Completionˣ) (s : Set v.Completion) :
    v.dx (a • s) = ENNReal.ofReal (v.moduleCharacter a) * v.dx s := by
  rw [← distribHaarChar_mul, ← distribHaarChar_eq, ENNReal.ofReal_coe_nnreal]

lemma map_mul_dx (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change v.dx ((a • ·) ⁻¹' s) = _
  rw [preimage_smul, dx_smul, Units.val_inv_eq_inv_val, map_inv₀]
  rfl

lemma integral_mul_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : v.Completionˣ) (f : v.Completion → E) :
    ∫ x, f (a.val * x) ∂v.dx = (v.moduleCharacter a)⁻¹ • ∫ x, f x ∂v.dx := by
  have he : MeasurableEmbedding (a.val * ·) :=
    (Homeomorph.mulLeft₀ _ a.ne_zero).measurableEmbedding
  rw [← he.integral_map, map_mul_dx, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos _)).le]

lemma fourier_dilate (f : v.Completion → ℂ) (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x) := by
  unfold fourier
  rw [← Complex.ofReal_inv, ← Complex.real_smul, ← integral_mul_dx]
  congr 1
  funext y
  rw [mul_mul_mul_comm, inv_mul_cancel₀ a.ne_zero, one_mul]

lemma measurableEmbedding_val : MeasurableEmbedding (Units.val : v.Completionˣ → _) :=
  Units.isOpenEmbedding_val.measurableEmbedding

def unitsDx : Measure v.Completionˣ := v.dx.comap Units.val

lemma map_unitsDx : v.unitsDx.map Units.val = v.dx := by
  rw [unitsDx, v.measurableEmbedding_val.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [show ∀ᵐ x ∂v.dx, x ≠ 0 by simp [ae_iff]] with x hx
  exact ⟨Units.mk0 x hx, rfl⟩

lemma map_mul_unitsDx (a : v.Completionˣ) :
    v.unitsDx.map (a * ·) = ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.unitsDx := by
  have h := v.measurableEmbedding_val
  apply h.map_injective
  rw [Measure.map_smul, map_unitsDx, ← map_mul_dx]
  conv_rhs =>
    rw [← map_unitsDx, Measure.map_map (by fun_prop) h.measurable]
  · rw [Measure.map_map h.measurable (by fun_prop)]
    rfl
  · exact h.measurable.aemeasurable

instance : v.unitsDx.IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap _ Units.isOpenEmbedding_val

instance : IsFiniteMeasureOnCompacts v.unitsDx := by
  constructor
  intro s hs
  rw [unitsDx, v.measurableEmbedding_val.comap_apply]
  exact (hs.image Units.continuous_val).measure_lt_top

private def weightDmul (a : v.Completionˣ) : ℝ≥0∞ :=
  ENNReal.ofReal ((v.moduleCharacter a)⁻¹)

private lemma densityDmul_def :
    v.densityDmul = v.unitsDx.withDensity v.weightDmul := rfl

private lemma weightDmul_pos (a) : 0 < v.weightDmul a :=
  ENNReal.ofReal_pos.mpr (inv_pos.mpr (v.moduleCharacter_pos _))

private lemma weightDmul_fin (a) : v.weightDmul a < ∞ := ENNReal.ofReal_lt_top

private lemma weightDmul_mul (a b) :
    v.weightDmul (a*b) = v.weightDmul a * v.weightDmul b := by
  rw [weightDmul, Units.val_mul, map_mul, mul_inv,
    ENNReal.ofReal_mul (inv_pos.mpr (v.moduleCharacter_pos _)).le]
  rfl

lemma continuous_inv_moduleCharacter :
    Continuous (fun a : v.Completionˣ => (v.moduleCharacter a)⁻¹) :=
  Continuous.inv₀ (by fun_prop) (fun a => (v.moduleCharacter_pos a).ne')

private lemma weightDmul_measurable : Measurable v.weightDmul :=
  (ENNReal.continuous_ofReal.comp v.continuous_inv_moduleCharacter).measurable

instance : v.densityDmul.IsHaarMeasure := by
  rw [densityDmul_def]
  have : IsLocallyFiniteMeasure (v.unitsDx.withDensity v.weightDmul) :=
    IsLocallyFiniteMeasure.withDensity_ofReal v.continuous_inv_moduleCharacter
  have : (v.unitsDx.withDensity v.weightDmul).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' v.weightDmul_measurable.aemeasurable
      (Eventually.of_forall fun a => (v.weightDmul_pos a).ne')).isOpenPosMeasure
  refine { map_mul_left_eq_self := fun a => ?_ }
  ext s hs
  have hm : Measurable (a * ·) := by fun_prop
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  apply (ENNReal.mul_right_inj (v.weightDmul_pos a).ne' (v.weightDmul_fin a).ne).mp
  have h := setLIntegral_map (μ := v.unitsDx) hs v.weightDmul_measurable hm
  simp_rw [map_mul_unitsDx, Measure.restrict_smul, lintegral_smul_measure, weightDmul_mul] at h
  rw [lintegral_const_mul' _ _ (v.weightDmul_fin _).ne] at h
  exact h.symm

lemma dmul_of_isInf (hv : v.IsInf) : v.dmul = v.densityDmul := by
  rw [dmul, ite_eq_left hv, ite_eq_left (inferInstance : v.densityDmul.IsHaarMeasure)]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weightDmul_toReal (a) :
    (v.weightDmul a).toReal = (v.moduleCharacter a.val)⁻¹ :=
  ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos a)).le

/-- Archimedean multiplicative integration = additive with density.
State the two conclusions together; the variant with explicit `unitOf` follows. -/
lemma dmul_transfer (hv : v.IsInf)
    (f : v.Completionˣ → E) (g : v.Completion → E)
    (h : ∀ x : v.Completionˣ, (v.moduleCharacter x)⁻¹ • f x = g x) :
    (Integrable f v.dmul ↔ Integrable g v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, g x ∂v.dx := by
  rw [dmul_of_isInf v hv, densityDmul_def, ← map_unitsDx,
    v.measurableEmbedding_val.integral_map, v.measurableEmbedding_val.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin),
    integral_withDensity_eq_integral_toReal_smul v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin)]
  simp [weightDmul_toReal,h,Function.comp_def]

end

private lemma scaled_volume {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (h₀ : 0 < μ s) (h₁ : μ s < ∞) :
    (ENNReal.ofReal (positiveOrOne ((μ.real s)⁻¹)) • μ) s = 1 := by
  have hp := ENNReal.toReal_pos h₀.ne' h₁.ne
  rw [Measure.smul_apply, smul_eq_mul, measureReal_def, positiveOrOne, ite_eq_left (inv_pos.mpr hp),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal h₁.ne, ENNReal.inv_mul_cancel h₀.ne' h₁.ne]

lemma dmul_units (w : FinPlace K) :
    (fin w).dmul ((fin w).subgroup : Set _) = 1 := by
  have hv := not_isInf_fin w
  have e : {x : (fin w).Completionˣ | ‖x.val‖ = 1} = ((fin w).subgroup : Set _) := by
    ext; simp
  rw [dmul, ite_eq_right hv, e]
  exact scaled_volume _ _
    ((fin w).isOpen_subgroup.measure_pos _ ⟨1, Subgroup.one_mem _⟩)
    (((fin w).isCompact_subgroup hv).measure_lt_top)

namespace Infinity

variable {w : InfinitePlace K}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NumberField K] in
lemma degReal (hw : w.IsReal) : (inf w).deg = 1 :=
  InfinitePlace.mult_isReal ⟨w,hw⟩

omit [NumberField K] in
lemma degComplex (hw : w.IsComplex) : (inf w).deg = 2 :=
  InfinitePlace.mult_isComplex ⟨w,hw⟩

lemma moduleReal (hw : w.IsReal) (x) :
    (inf w).moduleCharacter x = |equivReal hw x| := by
  rw [moduleCharacter_def, degReal hw, pow_one, ← Real.norm_eq_abs, norm_equivReal]

lemma moduleComplex (hw : w.IsComplex) (x) :
    (inf w).moduleCharacter x = ‖equivComplex hw x‖^2 := by
  rw [moduleCharacter_def, degComplex hw, norm_equivComplex]

lemma integral_dx_real (hw : w.IsReal) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = ∫ x, f ((equivReal hw).symm x) := by
  rw [dx_real hw]
  let e := (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  exact e.measurableEmbedding.integral_map f

lemma integral_dx_complex (hw : w.IsComplex) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = (2 : ℝ) • ∫ x, f ((equivComplex hw).symm x) := by
  rw [dx_complex hw]
  have he : MeasurableEmbedding (equivComplex hw).symm :=
    (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [he.integral_map, integral_smul_measure]
  simp

/-- Multiplicative integral at a real place as a Lebesgue integral.
`g` should include the density factor; no need to know its value at 0. -/
lemma dmul_real (hw : w.IsReal)
    (f : (inf w).Completionˣ → ℂ) (g : ℝ → ℂ)
    (h : ∀ x : (inf w).Completionˣ, f x / (|equivReal hw x| : ℝ) = g (equivReal hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivReal hw x)) (by
    intro x
    rw [←h, moduleReal hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivReal hw).symm :=
      (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_real hw, emb.integrable_map_iff]
    simp [Function.comp_def]
  · rw [integral_dx_real hw]; simp

lemma dmul_complex (hw : w.IsComplex)
    (f : (inf w).Completionˣ → ℂ) (g : ℂ → ℂ)
    (h : ∀ x : (inf w).Completionˣ,
      f x / (‖equivComplex hw x‖^2 : ℝ) = g (equivComplex hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = 2 * ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivComplex hw x)) (by
    intro x
    rw [←h, moduleComplex hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivComplex hw).symm :=
      (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_complex hw, emb.integrable_map_iff,
      integrable_smul_measure (by norm_num) (by simp)]
    simp [Function.comp_def]
  · rw [integral_dx_complex hw, Complex.real_smul]; simp

end Infinity

/-! ## Local integrability and estimates -/

private lemma eLp_le_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) {C : ℝ} (hc : 0 ≤ C) :
    eLpNorm f 1 μ ≤ ENNReal.ofReal C ↔ Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  by_cases hi : Integrable f μ
  · rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.ofReal_le_ofReal_iff hc]
    simp [hi, abs_of_nonneg (hp _)]
  simp only [hi, false_and, iff_false]
  intro h
  have hf : MemLp f 1 μ := h.trans_lt ENNReal.ofReal_lt_top
  exact hi (memLp_one_iff_integrable.mp hf)

/-- Contraction bound. Used with powers of the module, on the additive or
multiplicative group. -/
private lemma contraction_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (ht : MeasurableEmbedding T) {c d : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hd : 0 ≤ d) (hcd : c*d < 1) (hmap : μ.map T = ENNReal.ofReal d • μ)
    {s : Set α} (hs : MeasurableSet s) (hs' : μ s < ∞)
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (h : ∀ x ∉ s, f x ≤ c * f (T x)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ μ.real s / (1 - c*d) := by
  have hd' := sub_pos.mpr hcd
  have hc0 := div_nonneg (measureReal_nonneg (μ := μ) (s := s)) hd'.le
  let F (n : ℕ) (x) := max 0 (f x - c^n)
  have hfm (n) : Measurable (F n) := measurable_const.max (hm.sub_const _)
  have hfp (n x) : 0 ≤ F n x := le_max_left ..
  rw [← eLp_le_iff hm hp hc0]
  have htend (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [sub_zero,max_eq_right (hp x)] using
      (tendsto_const_nhds (x := (0:ℝ))).max
        ((tendsto_const_nhds (x := f x)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc'))
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => ?_)
    (fun n => (hfm n).aestronglyMeasurable) hm.aestronglyMeasurable (Eventually.of_forall htend)
  rw [eLp_le_iff (hfm n) (hfp n) hc0]
  induction n with
  | zero =>
    have he : F 0 = 0 := by funext x; simp [F,hb]
    simp [he,hc0]
  | succ n ih =>
    have step (x) : F (n+1) x ≤ s.indicator 1 x + c * F n (T x) := by
      have hmul := mul_nonneg hc (hfp n (T x))
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact (max_le zero_le_one ((sub_le_self _ (pow_nonneg hc _)).trans (hb _))).trans
          (le_add_of_nonneg_right hmul)
      rw [indicator_of_notMem hx, zero_add]
      refine max_le hmul (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hc))
      rw [pow_succ', mul_sub]
      gcongr
      exact h x hx
    have hi : Integrable (s.indicator (1 : α → ℝ)) μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const hs'.ne)
    have hi' : Integrable (fun x => c * F n (T x)) μ := by
      apply Integrable.const_mul
      apply (ht.integrable_map_iff (g := F n)).mp
      rw [hmap]
      exact ih.1.smul_measure ENNReal.ofReal_ne_top
    have hi'' := (hi.add hi').mono_nonneg (hfm _).aestronglyMeasurable
      (Eventually.of_forall (hfp _)) (Eventually.of_forall step)
    refine ⟨hi'', (integral_mono hi'' (hi.add hi') step).trans ?_⟩
    rw [integral_add' hi hi', integral_indicator_one hs, integral_const_mul,
      ← ht.integral_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul,
      ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hc hd)
    linarith [div_mul_cancel₀ (μ.real s) hd'.ne']

lemma exists_large_unit : ∃ a : v.Completionˣ, 1 < ‖a.val‖ := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm v.Completion
  exact ⟨Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha)), ha⟩

lemma one_lt_mc {x : v.Completion} (hx : 1 < ‖x‖) : 1 < v.moduleCharacter x :=
  one_lt_pow₀ hx v.deg_pos.ne'

lemma one_le_mc {x : v.Completion} (hx : 1 ≤ ‖x‖) : 1 ≤ v.moduleCharacter x :=
  one_le_pow₀ hx

lemma mc_le_one {x : v.Completion} (hx : ‖x‖ ≤ 1) : v.moduleCharacter x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) hx

def invCube (x : v.Completion) : ℝ :=
  (max 1 (v.moduleCharacter x) ^ 3)⁻¹

lemma invCube_small (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.invCube x = 1 := by
  simp [invCube, mc_le_one v hx]

lemma invCube_nonneg (x) : 0 ≤ v.invCube x := by
  unfold invCube; positivity

lemma invCube_le (x) : v.invCube x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left ..))

@[fun_prop] lemma continuous_invCube : Continuous v.invCube := by
  unfold invCube
  exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)

lemma invCube_bound (a : v.Completionˣ) (ha : 1 < ‖a.val‖) :
    Integrable v.invCube v.dx ∧
    (∫ x, v.invCube x ∂v.dx) ≤ v.dx.real (ball 0 ‖a.val‖) / (1 - (v.moduleCharacter a ^ 2)⁻¹) := by
  have ha' := v.one_lt_mc ha
  have hp := zero_lt_one.trans ha'
  have he : (v.moduleCharacter a ^ 2)⁻¹ = (v.moduleCharacter a ^ 3)⁻¹ * v.moduleCharacter a := by
    field_simp
  rw [he]
  refine contraction_bound
    (T := fun x => (a⁻¹).val * x)
    (Homeomorph.mulLeft₀ _ (a⁻¹).ne_zero).measurableEmbedding (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide))) hp.le
    (by rw [←he]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide)))
    ?_ measurableSet_ball measure_ball_lt_top v.continuous_invCube.measurable v.invCube_nonneg
    v.invCube_le ?_
  · rw [map_mul_dx, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  intro x hx
  have hx' : ‖a.val‖ ≤ ‖x‖ := by simpa using hx
  rw [Units.val_inv_eq_inv_val]
  have h : 1 ≤ ‖a.val⁻¹ * x‖ := by
    rw [norm_mul,norm_inv,le_inv_mul_iff₀ (zero_lt_one.trans ha),mul_one]
    exact hx'
  rw [invCube, invCube, max_eq_right (v.one_le_mc (ha.le.trans hx')),
    max_eq_right (v.one_le_mc h), map_mul, map_inv₀,
    ← mul_inv, ← mul_pow, mul_inv_cancel_left₀ hp.ne']

lemma integrable_invCube : Integrable v.invCube v.dx := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  exact (v.invCube_bound a ha).1

lemma invCube_bound_fin (w : FinPlace K)
    (hv : (fin w).dx ((fin w).subring : Set _) = 1) :
    (∫ x, (fin w).invCube x ∂(fin w).dx) ≤
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2:ℝ)))⁻¹ := by
  obtain ⟨a,ha⟩ := w.ord_surjective (-1)
  have ha' : ‖a.val‖ = w.step := by rw [w.norm_eq,ha,neg_neg,zpow_one]
  have he : ball (0 : (fin w).Completion) w.step = ((fin w).subring : Set _) := by
    ext x; simpa using w.norm_lt_step_iff x
  refine ((fin w).invCube_bound a (ha'.symm ▸ w.one_lt_step)).2.trans_eq ?_
  rw [moduleCharacter_def, ha', deg_fin, w.step_pow_deg, he, measureReal_def, hv,
    ENNReal.toReal_one, one_div, Real.rpow_neg (by positivity)]
  norm_num

/-- Local module power, truncated to the unit ball. -/
def smallPower (s : ℝ) (x : v.Completionˣ) : ℝ :=
  if ‖x.val‖ ≤ 1 then (v.moduleCharacter x)^s else 0

lemma smallPower_nonneg (s) (x) : 0 ≤ v.smallPower s x := by
  unfold smallPower
  split
  · exact Real.rpow_nonneg (v.moduleCharacter_pos x).le _
  exact le_rfl

lemma isCompact_units_preimage {s : Set v.Completion}
    (hs : IsCompact s) (h0 : 0 ∉ s) : IsCompact (Units.val ⁻¹' s) := by
  have sub : s ⊆ range Units.val := fun x hx =>
    ⟨Units.mk0 x (by rintro rfl; contradiction), rfl⟩
  rwa [Units.isEmbedding_val₀.isInducing.isCompact_iff, image_preimage_eq_of_subset sub]

lemma isCompact_units_shell {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsCompact {x : v.Completionˣ | ‖x.val‖ ∈ Icc r R} := by
  apply v.isCompact_units_preimage (s := {x | ‖x‖ ∈ Icc r R})
  · apply (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    intro x hx
    simpa using hx.2
  simp [hr.not_ge]

lemma integrable_smallPower {s : ℝ} (hs : 0 < s) :
    Integrable (v.smallPower s) v.dmul := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  have hp := Real.one_lt_rpow (v.one_lt_mc ha) hs
  have hc := inv_lt_one_of_one_lt₀ hp
  have hc0 := inv_pos.mpr (zero_lt_one.trans hp)
  have ha' := zero_lt_one.trans ha
  have hcp := v.isCompact_units_shell (inv_pos.mpr ha') 1
  refine (contraction_bound (T := fun x => a*x) (Homeomorph.mulLeft a).measurableEmbedding hc0.le hc
    zero_le_one (by rwa [mul_one]) (by simpa using map_mul_left_eq_self v.dmul a)
    hcp.measurableSet hcp.measure_lt_top ?_ (v.smallPower_nonneg s) ?_ ?_).1
  · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const
  · intro x
    unfold smallPower
    split
    · next hx => exact Real.rpow_le_one (v.moduleCharacter_pos x).le (v.mc_le_one hx) hs.le
    · exact zero_le_one
  · intro x hx
    rw [smallPower]
    split
    · next hx' =>
      have h : ‖x.val‖ ≤ ‖a.val‖⁻¹ := le_of_not_ge fun h => hx ⟨h,hx'⟩
      have h' : ‖(a*x).val‖ ≤ 1 := by rwa [Units.val_mul,norm_mul,← le_inv_mul_iff₀ ha',mul_one]
      rw [smallPower, ite_eq_left h', Units.val_mul, map_mul,
        Real.mul_rpow (v.moduleCharacter_pos a).le (v.moduleCharacter_pos x).le,
        inv_mul_cancel_left₀ (zero_lt_one.trans hp).ne']
    · exact mul_nonneg hc0.le (v.smallPower_nonneg _ _)

lemma Test.integrable_mul_power {v : Place K} {f : v.Completion → ℂ}
    (hf : v.Test f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : v.Completionˣ => ‖f x‖ * (v.moduleCharacter x)^s) v.dmul := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨C,hc,hb⟩ := hf.decay n
  have hi := ((v.integrable_smallPower hs).add
    (v.integrable_smallPower (sub_pos.mpr hn)).comp_inv).const_mul C
  have hfc := hf.continuous
  apply hi.mono_nonneg
  · apply Measurable.aestronglyMeasurable; fun_prop
  · exact Eventually.of_forall fun x =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (v.moduleCharacter_pos x).le _)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.add_apply,mul_add]
  specialize hb x
  have hp := v.moduleCharacter_pos x
  rcases le_total ‖x.val‖ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc.le (v.smallPower_nonneg _ _))
    rw [max_eq_left (v.mc_le_one h), one_pow, one_mul] at hb
    rw [smallPower, ite_eq_left h]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)
  · refine le_add_of_nonneg_of_le (mul_nonneg hc.le (v.smallPower_nonneg _ _)) ?_
    rw [max_eq_right (v.one_le_mc h)] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (v.smallPower_nonneg _ _))
    have h' : ‖(x⁻¹).val‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h
    rw [smallPower, ite_eq_left h', Units.val_inv_eq_inv_val, map_inv₀, Real.inv_rpow hp.le,
      ← Real.rpow_neg hp.le, mul_comm (_^n), mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hp, neg_sub, add_sub_cancel]

end OAI.NumberTheory.Transcendence.Arith.Place

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/CFT/HeckeExt.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Uniqueness by almost-all Euler data
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open _root_.Filter NumberField Place

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma le_ker_diag : Idele.diag.range ≤ ψ.ker := by
  rintro _ ⟨x, rfl⟩
  exact ψ.principal x

lemma eventually_unramified : ∀ᶠ v : FinPlace K in cofinite, ψ.Unramified v :=
  (Place.eventually_iff_fin.mp (Idele.eventually_single_le ψ.isOpen_ker)).mono
    (fun _ h _ hx => h hx)

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/LocalGlobal.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Local-global decompositions and stabilizers -/

end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Place/BaseField.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Local norms and traces to ℝ, ℚ_p; signs -/

noncomputable section

open NumberField _root_.Function
namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable {p : ℕ} [Fact p.Prime]

variable (v : PPlace ℚ p)

variable {v} {i : ℚ →+* L} {w : PPlace L p}

variable (L v)

variable (p) {L}

end PPlace

namespace Place.Infinity

variable {v : InfinitePlace K} {w : InfinitePlace L} {i : K →+* L}

lemma norm_isReal (hv : v.IsReal) (x : (inf v).Completion) :
    Algebra.norm ℝ x = equivReal hv x := by
  rw [← Algebra.norm_eq_of_algEquiv (equivReal hv), Algebra.norm_self]
  rfl

variable (v)

lemma norm_unit_ne (x : (inf v).Completionˣ) : Algebra.norm ℝ x.val ≠ 0 :=
  (Units.map (Algebra.norm ℝ) x).ne_zero

/-- Sign character, trivial at complex places. -/
def sign : (inf v).Completionˣ →* ℤˣ where
  toFun x := if 0 < Algebra.norm ℝ x.val then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, mul_pos_iff]
    rcases (norm_unit_ne v x).lt_or_gt with h | h <;>
      rcases (norm_unit_ne v y).lt_or_gt with g | g <;>
      simp [h,g, not_lt_of_ge h.le, not_lt_of_ge g.le]

lemma sign_eq_one (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < Algebra.norm ℝ x.val := by
  simp [sign]

lemma sign_eq_neg_one (x : (inf v).Completionˣ) :
    sign v x = -1 ↔ Algebra.norm ℝ x.val < 0 := by
  simp [sign, le_iff_lt_or_eq]

lemma sign_sq (x : (inf v).Completionˣ) : sign v (x ^ 2) = 1 := by
  rw [map_pow]
  rcases Int.units_eq_one_or (sign v x) with h|h <;> simp [h]

lemma exists_path (x : (inf v).Completionˣ)
    (hx : ∀ hv : v.IsReal, 0 < equivReal hv x.val) :
    ∃ f : ℝ → (inf v).Completionˣ, Continuous f ∧ f 0 = 1 ∧ f 1 = x ∧
      ∀ a b, f (a+b) = f a * f b := by
  rcases v.isReal_or_isComplex with h|h
  · let e := equivReal h
    let r := Real.log (e x.val)
    have hr : Real.exp r = e x.val :=
      Real.exp_log (hx h)
    refine ⟨fun a => Units.mk0 (e.symm (Real.exp (a * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Real.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Real.continuous_exp.comp (continuous_id.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Real.exp_add]
  · let e := equivComplex h
    let r := Complex.log (e x.val)
    have hr : Complex.exp r = e x.val :=
      Complex.exp_log ((map_ne_zero_iff e e.injective).mpr x.ne_zero)
    refine ⟨fun a => Units.mk0 (e.symm (Complex.exp ((a:ℂ) * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Complex.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Complex.exp_add]

lemma sign_eq_one_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∀ hv : v.IsReal, 0 < equivReal hv x.val := by
  constructor
  · intro hx hv
    rw [← norm_isReal]
    exact (sign_eq_one ..).mp hx
  · intro hx
    obtain ⟨f, _, _, h1, hadd⟩ := exists_path v x hx
    rw [← h1, show (1:ℝ) = 1/2 + 1/2 by norm_num, hadd, ← sq, sign_sq]

lemma sign_ker_le {H : Subgroup (inf v).Completionˣ} (hH : IsOpen (H : Set (inf v).Completionˣ)) :
    (sign v).ker ≤ H := by
  intro x hx
  obtain ⟨f, hc, h0, h1, _⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  exact (isPreconnected_range hc).subset_isClopen
    ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, ⟨0,h0⟩, H.one_mem⟩ ⟨1, h1⟩

variable {v}

lemma sign_real (hv : v.IsReal) (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < equivReal hv x.val := by rw [sign_eq_one, norm_isReal hv]

lemma sign_neg_one (hv : v.IsReal) : sign v (-1) = -1 := by
  rw [sign_eq_neg_one, norm_isReal hv]; simp

lemma sign_complex (hv : v.IsComplex) (x : (inf v).Completionˣ) :
    sign v x = 1 :=
  (sign_eq_one_iff ..).mpr (fun h =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr hv h).elim)

end Place.Infinity

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/CFT/HeckeFinite.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Finite order and archimedean components
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Place NumberField

variable {K : Type*} [Field K] [NumberField K] (ψ : Hecke K)

lemma finiteIndex_ker : ψ.ker.FiniteIndex :=
  Idele.finiteIndex ψ.isOpen_ker ψ.le_ker_diag

lemma orderOf_eq : orderOf ψ = ψ.ker.index :=
  (orderOf_toChar ψ).symm.trans (ψ.toChar.orderOf_eq ψ.finiteIndex_ker)

lemma orderOf_pos : 0 < orderOf ψ := by
  rw [orderOf_eq]
  exact Nat.pos_of_ne_zero ψ.finiteIndex_ker.index_ne_zero

lemma apply_pow_orderOf (x : Idele K) : ψ x ^ orderOf ψ = 1 := by
  rw [← pow_apply, pow_orderOf_eq_one, one_apply]

lemma norm_map_apply {k : Type*} [NormedField k] (i : qbar →+* k) (x : Idele K) :
    ‖i (ψ x)‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one ψ.orderOf_pos.ne' |>.mp
  rw [← norm_pow, ← map_pow, apply_pow_orderOf, map_one, norm_one, one_pow]

lemma norm_apply (x : Idele K) : ‖ψ x‖ = 1 :=
  ψ.norm_map_apply (RingHom.id _) x

@[simp] lemma norm_coe_apply (x : Idele K) : ‖(ψ x : ℂ)‖ = 1 :=
  ψ.norm_apply x

lemma norm_component (v : Place K) (x) : ‖ψ.component v x‖ = 1 :=
  ψ.norm_apply _

@[simp] lemma norm_coe_component (v : Place K) (x) : ‖(ψ.component v x : ℂ)‖ = 1 :=
  ψ.norm_component v x

open Infinity

lemma component_inf (v : InfinitePlace K) (x) :
    ψ.component (.inf v) x = if sign v x = 1 then 1 else ψ.parity v := by
  have h := sign_ker_le v (ψ.component (.inf v)).isOpen_ker
  rcases Int.units_eq_one_or (sign v x) with h' | h'
  · rw [ite_eq_left h']; exact h h'
  have hr : v.IsReal := by
    by_contra hn
    have := sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hn) x
    simp [h'] at this
  rw [ite_eq_right (by simp [h']), parity,
    ← div_eq_one_iff_eq ((ψ.component (.inf v)).ne_zero _), ← map_div]
  apply h
  rw [MonoidHom.mem_ker, map_div, sign_neg_one hr, h', div_self']

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Mellin.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Zeta factors at finite places

Also general twists, analytic behavior under absolute convergence throughout ℂ.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

lemma analyticAt_power_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (f : X → ℂ) (hi : ∀ s : ℂ, Integrable (fun x => f x * (m x : ℂ)^s) μ)
    (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ∫ x, f x * (m x : ℂ)^s ∂μ) s := by
  let F (t : ℂ) x := f x * (m x : ℂ)^t
  let G (t : ℂ) x := F t x * Complex.log (m x)
  have hd (x) (t) : HasDerivAt (F · x) (G t x) t := by
    have hn : (m x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
    unfold G F
    simp_rw [Complex.cpow_def_of_ne_zero hn, mul_assoc]
    exact (by simpa using (((hasDerivAt_id' t).const_mul (Complex.log (m x))).cexp.const_mul (f x)))
  suffices h : Differentiable ℂ (fun t => ∫ x, F t x ∂μ) from h.analyticAt _
  intro t
  have hb (x u) (hu : u.re ∈ Ioo (t.re-1) (t.re+1)) :
      ‖G u x‖ ≤ ‖F (t-2) x‖ + ‖F (t+2) x‖ := by
    simp only [G,F,norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp x),
      ← Complex.ofReal_log (hp x).le, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.add_re, Complex.re_ofNat]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total 1 (m x) with h|h
    · refine le_add_of_nonneg_of_le (Real.rpow_nonneg (hp x).le _) ?_
      rw [abs_of_nonneg (Real.log_nonneg h)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (hp x).le)
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← Real.rpow_add_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hu.2])
    · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg (hp x).le _)
      rw [abs_of_nonpos (Real.log_nonpos (hp x).le h), ← Real.log_inv]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr (hp x).le))
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← div_eq_mul_inv, ← Real.rpow_sub_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_ge (hp x) h (by linarith [hu.1])
  have hs : Complex.re ⁻¹' Ioo (t.re-1) (t.re+1) ∈ 𝓝 t :=
    Complex.continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hm' : AEStronglyMeasurable (G t) μ :=
    (hi t).1.mul (Measurable.aestronglyMeasurable (by fun_prop))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hs (Eventually.of_forall fun u => (hi u).1) (hi t)
    hm' (Eventually.of_forall hb)
    ((hi (t-2)).norm.add (hi (t+2)).norm)
    (Eventually.of_forall fun x u _ => hd x u)).2.differentiableAt

end Thesis

namespace CFT.Hecke

open Thesis Place

variable (ψ : Hecke K)

lemma norm_zetaTwist (s : ℂ) (t : Idele K) :
    ‖ψ.zetaTwist s t‖ = Idele.moduleCharacter t ^ s.re := by
  rw [zetaTwist_apply,norm_mul,norm_coe_apply,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]

lemma norm_localTwist (v : Place K) (s : ℂ) (x) :
    ‖ψ.localTwist v s x‖ = v.moduleCharacter x ^ s.re := by
  rw [localTwist_apply,norm_mul,norm_coe_component,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]

lemma localZeta_integrable {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul := by
  have hc := hf.continuous
  exact (hf.integrable_mul_power hs).mono' (by fun_prop) (Eventually.of_forall fun x => by
    rw [norm_mul,norm_localTwist])

lemma localTwist_of_unit (w : FinPlace K) (h : ψ.Unramified w)
    (x : (fin w).Completionˣ) (hx : x ∈ (fin w).subgroup) (s) :
    ψ.localTwist (fin w) s x = 1 := by
  simp [localTwist_apply,h x hx,moduleCharacter_def,(mem_subgroup_fin ..).mp hx]

lemma eventually_localTwist :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, ∀ s, ψ.localTwist v s x = 1 :=
  eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => ψ.localTwist_of_unit w h)

lemma finite_localTwist (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) :=
  show ∀ᶠ v in cofinite, ψ.localTwist v s (t v) = 1 by
    filter_upwards [ψ.eventually_localTwist,t.eventually_mem] with v hv hx
    exact hv _ hx _

lemma prod_localTwist (s) (t : Idele K) :
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v) := by
  have h : HasProd (fun v => ψ.localTwist v s (t v)) (ψ.zetaTwist s t) :=
    (Idele.hasProd_single t).map (ψ.zetaTwist s) (ψ.continuous_zetaTwist s)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (ψ.finite_localTwist ..))

lemma localZeta_dilate (v : Place K) (f : v.Completion → ℂ) (a : v.Completionˣ) (s) :
    ψ.localZeta v (fun x => f (a.val * x)) s =
      ψ.localTwist v s (a⁻¹) * ψ.localZeta v f s := by
  unfold localZeta
  rw [← integral_mul_left_eq_self _ a⁻¹, ← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ a.ne_zero,
    map_mul,mul_left_comm]

lemma localZeta_sub {v : Place K} {f g : v.Completion → ℂ}
    (hf : v.Test f) (hg : v.Test g) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (fun x => f x - g x) s = ψ.localZeta v f s - ψ.localZeta v g s := by
  simp only [localZeta,sub_mul]
  exact integral_sub (ψ.localZeta_integrable hf hs) (ψ.localZeta_integrable hg hs)

variable (w : FinPlace K)

lemma localTwist_uniformizer (h : ψ.Unramified w) (s) :
    ψ.localTwist (fin w) s w.uniformizer = (ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [localTwist_apply, h.euler_eq, moduleCharacter_def, deg_fin, w.norm_eq,
    w.ord_uniformizer, zpow_neg, zpow_one, inv_pow, w.step_pow_deg]
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    Complex.arg_ofReal_of_nonneg (by positivity), ite_eq_right Real.pi_ne_zero.symm,
    Complex.ofReal_natCast, Complex.cpow_neg]

private lemma basic_diff (x : (fin w).Completion) :
    (fin w).basic x - (fin w).basic ((w.uniformizer⁻¹).val * x) =
      if ‖x‖ = 1 then 1 else 0 := by
  have e : ‖(w.uniformizer⁻¹).val * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
    rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
      mul_lt_iff_lt_one_right w.step_pos]
  simp only [basic,indicator,mem_ofPred,e]
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

lemma localZeta_unitTest (s) :
    ψ.localZeta (fin w)
      (CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹)) s = 1 := by
  have e (x : (fin w).Completionˣ) :
      CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹) x * ψ.localTwist (fin w) s x =
        ((fin w).subgroup : Set _).indicator (fun _ => (1 : ℂ)) x := by
    rw [Char.unitTest_val,localTwist_apply,moduleCharacter_def]
    have h : ((ψ.component (fin w) x) : ℂ) ≠ 0 := by
      apply norm_ne_zero_iff.mp; simp
    by_cases hx : ‖x.val‖ = 1 <;> simp [indicator,hx,h]
  simp_rw [localZeta,e]
  rw [integral_indicator (fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, dmul_units]
  simp

lemma localZeta_basic (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (fin w).basic s = (ψ.eulerDen w s)⁻¹ := by
  have hv := test_basic w
  have e := ψ.localZeta_sub hv (hv.dilate w.uniformizer⁻¹) hs
  rw [localZeta_dilate, inv_inv, localTwist_uniformizer _ _ h] at e
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_comm, sub_mul, one_mul, ← e, ← ψ.localZeta_unitTest w s]
  unfold localZeta
  congr 1
  funext x
  dsimp only
  rw [basic_diff,Char.unitTest_val]
  split
  · next hx => simp [h x ((mem_subgroup_fin ..).mpr hx)]
  rfl

private lemma one_lt_q : 1 < (w.asIdeal.absNorm : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w

lemma integral_norm_basic {s : ℂ} (hs : 0 < s.re) :
    (∫ x : (fin w).Completionˣ, ‖(fin w).basic x * ψ.localTwist (fin w) s x‖ ∂(fin w).dmul)
      = (1 - (w.asIdeal.absNorm : ℝ)^(-s.re))⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg,
    ← integral_complex_ofReal]
  have e := localZeta_basic (1 : Hecke K) w unramified_one (s := s.re) (by simpa)
  rw [eulerDen,euler_one] at e
  change _ = (1 - 1 * _)⁻¹ at e
  rw [one_mul] at e
  rw [←e,localZeta]
  congr 1
  funext x
  rw [norm_mul,norm_localTwist,Complex.ofReal_mul,
    Complex.ofReal_cpow ((fin w).moduleCharacter_pos x).le, localTwist_apply]
  by_cases h : ‖x.val‖ ≤ 1 <;> simp [basic,h]

lemma norm_euler_term (h : ψ.Unramified w) (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ =
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  rw [norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (one_lt_q w)),
    Complex.neg_re,h.euler_eq,norm_coe_component,one_mul]

lemma norm_euler_term_le (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  by_cases h : ψ.Unramified w
  · exact (ψ.norm_euler_term w h s).le
  simp [euler,h, Real.rpow_nonneg]

lemma den_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen w s ≠ 0 := by
  by_cases h : ψ.Unramified w
  · intro he
    have eq := ψ.norm_euler_term w h s
    rw [←sub_eq_zero.mp he,norm_one] at eq
    have e : -s.re = 0 := (Real.strictMono_rpow_of_base_gt_one (one_lt_q w)).injective
      (eq.symm.trans (Real.rpow_zero _).symm)
    exact hs (by simpa using e)
  simp [eulerDen,euler,h]

end CFT.Hecke

namespace CFT.Hecke
open Place Place.Infinity

variable (ψ : Hecke K) {w : InfinitePlace K}

lemma component_real_pow (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (x : (inf w).Completionˣ) :
    (ψ.component (inf w) x : ℂ) = (Real.sign (equivReal hw x) : ℂ)^k := by
  have hx : equivReal hw x ≠ 0 := (map_ne_zero_iff _ (equivReal hw).injective).mpr x.ne_zero
  simp only [component_inf, sign_real hw]
  split
  · next h => rw [Real.sign_of_pos h]; simp
  · next h =>
    rw [Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp h) hx),hk]
    simp

lemma localZeta_real (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (f : ℝ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivReal hw x)) s =
      ∫ x : ℝ, f x * (Real.sign x : ℂ)^k * (↑|x| : ℂ)^(s-1) := by
  apply (dmul_real hw _ _ _).2
  intro x
  rw [localTwist_apply, component_real_pow _ hw k hk, moduleReal hw]
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleReal hw] at hp
  rw [Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one,
    ← mul_assoc, mul_div_assoc]

lemma localZeta_complex (hw : w.IsComplex) (f : ℂ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivComplex hw x)) s =
      2 * ∫ x : ℂ, f x * (‖x‖ : ℂ)^(2*(s-1)) := by
  apply (dmul_complex hw _ _ _).2
  intro x
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleComplex hw] at hp
  have e (r : ℝ) (hr : 0 ≤ r) :
      (r : ℂ)^(2*(s-1)) = ((r^2 : ℝ) : ℂ)^(s-1) := by
    simpa using Complex.cpow_mul_ofReal_nonneg hr 2 (s-1)
  rw [localTwist_apply, component_inf, ite_eq_left (sign_complex hw _), moduleComplex hw,
    e _ (norm_nonneg _), Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one]
  have h1 : ((1:qbar) : ℂ) = 1 := rfl
  rw [h1,one_mul,mul_div_assoc]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Psi.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Global additive character and separation

We use archimedean coordinates given by ordinary field trace; they suffice to
prove separation modulo the principal adeles and boundedness of local dual
balls. Also prove existence of compact representatives.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open _root_.Function

namespace Thesis

/-- Product of the archimedean completions. -/
abbrev ArchPart (K : Type*) [Field K] [NumberField K] :=
  ∀ w : InfinitePlace K, (Place.inf w).Completion

namespace ArchPart

open Place.Infinity

def tr (x : ArchPart K) : ℝ :=
  ∑ w, localTrace w (x w)

@[fun_prop] lemma continuous_tr : Continuous (tr (K := K)) := by
  unfold tr; fun_prop

lemma tr_diag (x : K) :
    tr (algebraMap K (ArchPart K) x) = Algebra.trace ℚ K x := by
  have emb : (Algebra.trace ℚ K x : ℝ) = ∑ σ : K →+* ℂ, (σ x).re := by
    have h := trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ
    rw [← (RingHom.equivRatAlgHom K ℂ).sum_comp (fun σ => σ x)] at h
    simpa using congrArg Complex.re h
  rw [emb, tr, ← Finset.sum_fiberwise _ InfinitePlace.mk (fun σ => (σ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change _ * (embedding w (algebraMap K _ x)).re = _
  rw [embedding_algebraMap, ← InfinitePlace.card_filter_mk_eq w, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ h => ?_
  rw [← (Finset.mem_filter.mp h).2]
  rcases InfinitePlace.embedding_mk_eq σ with h|h
  · rw [h]
  · rw [h]; rfl

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma expand {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K) (x : ArchPart K) :
    ∑ i, tr (x * algebraMap K _ (b i)) • algebraMap K _ (b.traceDual i) = x := by
  refine (Place.denseRange_algebraMap_pi Place.inf_injective).induction_on x
    (isClosed_eq (by fun_prop) continuous_id) ?_
  intro y
  have e := congrArg (algebraMap K (ArchPart K)) (b.traceDual.sum_repr y)
  simpa only [← map_mul, tr_diag, map_sum, Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, map_rat_smul, Rat.cast_smul_eq_qsmul] using e

def denomBound (v : FinPlace K) : ℝ :=
  max 1 (⨆ i, v.abv ((integralBasis K).traceDual i))

lemma one_le_denomBound (v : FinPlace K) : 1 ≤ denomBound v := le_max_left ..

lemma eventually_denomBound : ∀ᶠ v : FinPlace K in cofinite, denomBound v = 1 := by
  have h : ∀ᶠ v : FinPlace K in cofinite, ∀ i, v.abv ((integralBasis K).traceDual i) ≤ 1 :=
    eventually_all.mpr fun i =>
      Place.eventually_iff_fin.mp (Place.eventually_le_one ((integralBasis K).traceDual i))
  filter_upwards [h] with v hv
  exact max_eq_left (ciSup_le hv)

lemma of_integral_trace (x : ArchPart K)
    (h : ∀ a : 𝓞 K, phase (tr (x * algebraMap K _ (a : K))) = 1) :
    ∃ y : K, algebraMap K _ y = x ∧
      ∀ v : FinPlace K, ‖algebraMap K v.place.Completion y‖ ≤ denomBound v := by
  choose z hz using fun i => (phase_eq_one _).mp (h ((RingOfIntegers.basis K) i))
  refine ⟨∑ i, z i • (integralBasis K).traceDual i, ?_, fun v => ?_⟩
  · rw [map_sum]
    refine Eq.trans ?_ (expand (integralBasis K) x)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, integralBasis_apply, hz, Int.cast_smul_eq_zsmul]
  · rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (zero_le_one.trans (one_le_denomBound v)) fun i _ => ?_
    rw [map_zsmul]
    refine (IsUltrametricDist.norm_zsmul_le ..).trans ?_
    rw [Place.norm_algebraMap]
    exact le_max_of_le_right (le_ciSup (finite_range (fun i => v.abv ((integralBasis K).traceDual i))).bddAbove i)

variable (K) in
lemma compact_reps :
    ∃ s : Set (ArchPart K), IsCompact s ∧
      ∀ x, ∃ a : 𝓞 K, x - algebraMap K _ (a : K) ∈ s := by
  let g (r : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) : ArchPart K :=
    ∑ i, r i • algebraMap K _ ((integralBasis K) i)
  refine ⟨g '' Icc 0 1, isCompact_Icc.image ?_, fun x => ?_⟩
  · unfold g; fun_prop
  let c := fun i => tr (x * algebraMap K _ ((integralBasis K).traceDual i))
  refine ⟨∑ i, ⌊c i⌋ • (RingOfIntegers.basis K) i, fun i => Int.fract (c i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
  have hc : g c = x := by
    simpa only [Module.Basis.traceDual_traceDual] using expand (integralBasis K).traceDual x
  unfold g
  simp_rw [Int.fract, sub_smul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) hc ?_
  simp only [integralBasis_apply, map_zsmul, map_sum,
    Int.cast_smul_eq_zsmul]

end ArchPart

lemma phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase.map_add_eq_mul, ih]

lemma outside_finset {ι : Type*} {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ s : Finset ι, ∀ i ∉ s, P i := by
  have hf : {i | ¬P i}.Finite := h
  exact ⟨hf.toFinset, by simp⟩

lemma prod_psiFin {x : ∀ v : FinPlace K, (Place.fin v).Completion} {y : K}
    (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) (hy : Congruent y x) :
    ∏ᶠ v, psiFin v (x v) = phase (-(Algebra.trace ℚ K y : ℝ)) := by
  obtain ⟨s,hs⟩ := outside_finset hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
  swap
  · intro v hv
    by_contra hn
    exact hv (psiFin_eq_one _ _ (hs v hn))
  choose z hz using fun v => exists_representative v (x v)
  have hsum : Congruent (∑ v ∈ s, z v) x := by
    intro w
    have h : ‖algebraMap K _ (∑ v ∈ s, z v) - (if w ∈ s then x w else 0)‖ ≤ 1 := by
      rw [map_sum, ← Finset.sum_pi_single, ← Finset.sum_sub_distrib]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun v _ => hz v w)
    by_cases hw : w ∈ s
    · rwa [ite_eq_left hw] at h
    rw [ite_eq_right hw, sub_zero] at h
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (by rw [norm_neg]; exact hs w hw))
  rw [hy.phase_eq hsum, map_sum, Rat.cast_sum, ← Finset.sum_neg_distrib, phase_sum]
  exact Finset.prod_congr rfl fun v _ => psiFin_eq _ _ (hz v)

end Thesis
open Thesis

namespace Adele

lemma eventually_norm_le_fin (x : Adele K) :
    ∀ᶠ v : FinPlace K in cofinite, ‖x (.fin v)‖ ≤ 1 :=
  Place.eventually_iff_fin.mp x.eventually_norm_le

lemma eventually_psi :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, v.psi x = 1 :=
  Place.eventually_iff_fin.mpr (Eventually.of_forall fun w x hx =>
    Place.psi_fin_eq_one w x ((Place.mem_subring_fin ..).mp hx))

lemma finite_psi (x : Adele K) :
    HasFiniteMulSupport (fun v => Place.psi v (x v)) :=
  show ∀ᶠ v : Place K in cofinite, v.psi (x v) = 1 by
    filter_upwards [eventually_psi, x.eventually_mem] with v hv hx
    exact hv _ hx

def psi : AddChar (Adele K) ℂ where
  toFun x := ∏ᶠ v, Place.psi v (x v)
  map_zero_eq_one' := by
    change ∏ᶠ v : Place K, v.psi 0 = 1
    simp
  map_add_eq_mul' x y := by
    change ∏ᶠ v, Place.psi v (x v + y v) = _
    simp_rw [AddChar.map_add_eq_mul]
    exact finprod_mul_distrib x.finite_psi y.finite_psi

lemma psi_def (x : Adele K) :
    psi x = ∏ᶠ v, Place.psi v (x v) := rfl

@[fun_prop] lemma continuous_psi : Continuous (psi (K := K)) :=
  RProd.continuous_tensor Place.isOpen_subring _ Place.continuous_psi eventually_psi

@[simp] lemma norm_psi (x : Adele K) : ‖psi x‖ = 1 := by
  change (normHom : ℂ →*₀ ℝ) (psi x) = _
  rw [psi_def, map_finprod _ x.finite_psi]
  simp

@[simp] lemma psi_single (v : Place K) (x) : psi (single v x) = v.psi x := by
  rw [psi_def, finprod_eq_single _ v, single_same]
  intro w hw
  rw [single_ne hw, AddChar.map_zero_eq_one]

def archPart : Adele K →ₐ[K] ArchPart K where
  toFun x w := x (.inf w)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma psi_of_congruent (x : Adele K) (y : K)
    (h : Congruent y (fun v => x (.fin v))) :
    psi x = phase (ArchPart.tr (archPart x) - Algebra.trace ℚ K y) := by
  rw [psi_def, Place.finprod_split x.finite_psi, sub_eq_add_neg,
    AddChar.map_add_eq_mul, ArchPart.tr, phase_sum, ← prod_psiFin x.eventually_norm_le_fin h]
  rfl

@[simp] lemma psi_diag (x : K) : psi (algebraMap K (Adele K) x) = 1 := by
  rw [psi_of_congruent _ x, AlgHom.commutes, ArchPart.tr_diag, sub_self, AddChar.map_zero_eq_one]
  intro v
  simp

/-- Integral at all finite places. -/
def FinIntegral (x : Adele K) : Prop :=
  ∀ v : FinPlace K, ‖x (.fin v)‖ ≤ 1

variable {x y : Adele K}

lemma exists_finIntegral (x : Adele K) :
    ∃ a : K, FinIntegral (x - algebraMap K _ a) := by
  obtain ⟨a,h⟩ := exists_congruent _ x.eventually_norm_le_fin
  exact ⟨a, fun v => (norm_sub_rev ..).trans_le (h v)⟩

lemma finIntegral_diag (a : 𝓞 K) :
    FinIntegral (algebraMap K (Adele K) (a : K)) := by
  intro v
  simpa using v.abv_le_one a

lemma FinIntegral.sub (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x-y) := by
  intro v
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ (- y (.fin v))).trans
    (max_le (hx v) ((norm_neg _).trans_le (hy v)))

lemma FinIntegral.mul (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x*y) := fun v =>
  (norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (hx v)).trans (hy v))

lemma FinIntegral.psi_eq (hx : FinIntegral x) : psi x = phase (ArchPart.tr (archPart x)) := by
  rw [psi_of_congruent _ 0]
  · simp
  intro v
  simpa using hx v

variable (K) in
lemma compact_reps :
    ∃ s : Set (Adele K), IsCompact s ∧ ∀ x, ∃ a, x - algebraMap K _ a ∈ s := by
  obtain ⟨s,hc,hs⟩ := ArchPart.compact_reps K
  let U : ∀ v : Place K, Set v.Completion
    | .fin w => (Place.fin w).subring
    | .inf w => (fun x : ArchPart K => x w) '' s
  refine ⟨pi U, isCompact_pi ?_ ?_, fun x => ?_⟩
  · rintro (w|w)
    · exact hc.image (continuous_apply w)
    · exact (Place.fin w).isCompact_subring (by simp)
  · exact Place.eventually_iff_fin.mpr (Eventually.of_forall fun _ => Subset.rfl)
  obtain ⟨a,ha⟩ := exists_finIntegral x
  obtain ⟨b,hb⟩ := hs (archPart (x - algebraMap K _ a))
  refine ⟨a + (b : K), ?_⟩
  rw [map_add, ← sub_sub]
  rintro (w|w)
  · exact ⟨_,hb,rfl⟩
  · exact (Place.mem_subring_fin ..).mpr (ha.sub (finIntegral_diag b) w)

/-- Criterion for being principal up to finite-place error, using integral
frequencies only. -/
lemma near_principal (x : Adele K)
    (h : ∀ a : 𝓞 K, psi (x * algebraMap K _ (a : K)) = 1) :
    ∃ z : K, archPart x = algebraMap K _ z ∧
      ∀ v : FinPlace K, ‖x (.fin v) - algebraMap K _ z‖ ≤ ArchPart.denomBound v := by
  obtain ⟨a,ha⟩ := exists_finIntegral x
  have tr (b : 𝓞 K) : phase (ArchPart.tr
      (archPart (x - algebraMap K _ a) * algebraMap K _ (b : K))) = 1 := by
    rw [← archPart.commutes (b : K), ← map_mul,
      ← (ha.mul (finIntegral_diag b)).psi_eq,
      sub_mul, AddChar.map_sub_eq_div, h b, ← map_mul, psi_diag, div_one]
  obtain ⟨y,hy,hv⟩ := ArchPart.of_integral_trace _ tr
  refine ⟨a+y, ?_, fun v => ?_⟩
  · rw [map_add,hy,map_sub,AlgHom.commutes,add_sub_cancel]
  rw [map_add, ←sub_sub, sub_eq_add_neg (_ - _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (ha v).trans (ArchPart.one_le_denomBound v)
  · exact (norm_neg _).trans_le (hv v)

lemma norm_le_of_orthogonal (x : Adele K) (hx : archPart x = 0)
    (h : ∀ a : 𝓞 K, psi (x * algebraMap K _ (a : K)) = 1)
    (v : FinPlace K) :
    ‖x (.fin v)‖ ≤ ArchPart.denomBound v := by
  obtain ⟨z,hz,hv⟩ := near_principal x h
  have hz0 := (algebraMap K (ArchPart K)).injective (hz.symm.trans (hx.trans (map_zero _).symm))
  simpa [hz0] using hv v

lemma psi_separates (x : Adele K)
    (h : ∀ a : K, psi (x * algebraMap K _ a) = 1) :
    ∃ z : K, algebraMap K _ z = x := by
  obtain ⟨z,hz,-⟩ := near_principal x (fun a => h a)
  refine ⟨z, (sub_eq_zero.mp ?_).symm⟩
  let y := x - algebraMap K _ z
  have hy : archPart y = 0 := by rw [map_sub, hz, AlgHom.commutes, sub_self]
  change y = 0
  apply ext
  rintro (w|w)
  · exact congrFun hy w
  change y (.fin w) = 0
  have hb (a : K) : ‖y (.fin w)‖ * w.abv a ≤ ArchPart.denomBound w := by
    have hx : archPart (y * algebraMap K _ a) = 0 := by rw [map_mul,hy,zero_mul]
    have h' := norm_le_of_orthogonal _ hx (by
      intro b
      unfold y
      rw [mul_assoc, ← map_mul, sub_mul, AddChar.map_sub_eq_div, h, ← map_mul, psi_diag, div_one]) w
    simpa using h'
  by_contra hn
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt
    (ArchPart.denomBound w / ‖y (.fin w)‖) w.one_lt_step
  obtain ⟨a,ha⟩ := w.exists_abv_eq_step_zpow n
  rw [zpow_natCast] at ha
  rw [← ha, div_lt_iff₀' (norm_pos_iff.mpr hn)] at hn'
  exact hn'.not_ge (hb a)

end Adele

namespace Place

open Metric

variable (w : FinPlace K)

lemma norm_le_of_mem_dualBall (x : (fin w).Completion) (h : x ∈ (fin w).dualBall) :
    ‖x‖ ≤ ArchPart.denomBound w := by
  rw [← Adele.single_same (fin w) x]
  apply Adele.norm_le_of_orthogonal
  · funext v
    exact Adele.single_ne (by simp) x
  · intro a
    rw [mul_comm, Adele.mul_single, Adele.psi_single, mul_comm]
    exact h _ (Adele.finIntegral_diag a w)

lemma closedBall_subset_dualBall :
    closedBall 0 1 ⊆ (fin w).dualBall := by
  intro x hx y hy
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  exact psi_fin_eq_one w _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hy))

lemma eventually_dualBall :
    ∀ᶠ w : FinPlace K in cofinite, (fin w).dualBall = closedBall 0 1 := by
  filter_upwards [ArchPart.eventually_denomBound] with w hw
  refine Subset.antisymm ?_ (closedBall_subset_dualBall w)
  intro x hx
  simpa [hw] using norm_le_of_mem_dualBall w x hx

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma isCompact_dualBall : IsCompact (fin w).dualBall := by
  apply (isCompact_closedBall 0 (ArchPart.denomBound w)).of_isClosed_subset
  · unfold dualBall
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  · intro x hx
    simpa using norm_le_of_mem_dualBall w x hx

lemma exists_dual_radius :
    ∃ a : (fin w).Completionˣ, (fin w).dualBall = closedBall 0 ‖a.val‖ := by
  have h1 : 1 ∈ (fin w).dualBall := closedBall_subset_dualBall w (by simp)
  obtain ⟨x,hx,h⟩ := (isCompact_dualBall w).exists_isMaxOn ⟨1,h1⟩ continuous_norm.continuousOn
  have hx' : 1 ≤ ‖x‖ := by simpa using h h1
  have hx0 := zero_lt_one.trans_le hx'
  have hxne := norm_pos_iff.mp hx0
  refine ⟨Units.mk0 x hxne, Subset.antisymm ?_ ?_⟩
  · intro y hy; simpa using h hy
  · intro y hy z hz
    have hb : ‖y / x‖ ≤ 1 := by
      rw [norm_div, div_le_one hx0]; simpa using hy
    rw [show y*z = x*(y/x*z) by field_simp]
    exact hx _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hz))

private lemma normalize_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let c := ENNReal.ofReal (positiveOrOne (Real.sqrt (a*b))⁻¹)
    c.toReal * a * (c.toReal * b) = 1 := by
  have hp : 0 < Real.sqrt (a*b) := by positivity
  dsimp
  rw [positiveOrOne, ite_eq_left (inv_pos.mpr hp), ENNReal.toReal_ofReal (inv_pos.mpr hp).le,
    mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (mul_pos ha hb).le,
    inv_mul_cancel₀ (mul_pos ha hb).ne']

lemma dx_dualBall :
    (fin w).dx.real (closedBall 0 1) * (fin w).dx.real (fin w).dualBall = 1 := by
  let μ : Measure (fin w).Completion := Measure.addHaar
  have hp := measure_closedBall_pos μ 0 zero_lt_one
  have hd := hp.trans_le (measure_mono (closedBall_subset_dualBall w))
  rw [dx, finDx]
  rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  apply normalize_eq
  · exact ENNReal.toReal_pos hp.ne' measure_closedBall_lt_top.ne
  · exact ENNReal.toReal_pos hd.ne' (isCompact_dualBall w).measure_lt_top.ne

lemma eventually_dx :
    ∀ᶠ w : FinPlace K in cofinite, (fin w).dx (closedBall 0 1) = 1 := by
  filter_upwards [eventually_dualBall] with w hw
  have h := dx_dualBall w
  rw [hw] at h
  rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def]
  nlinarith [show 0 ≤ (fin w).dx.real (closedBall 0 1) from measureReal_nonneg]

lemma eventually_dx_subring :
    ∀ᶠ v : Place K in cofinite, v.dx (v.subring : Set _) = 1 := by
  apply eventually_iff_fin.mpr
  filter_upwards [eventually_dx] with w hw
  have e : ((fin w).subring : Set (fin w).Completion) = closedBall 0 1 := by ext; simp
  rwa [e]

end Place
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Fourier.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Local Fourier inversion

At finite places, induct on test functions starting with the unit-ball indicator
and using dilation, translation and linearity. At infinity reduce to the real
inner-product-space Fourier transform.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.Place

variable {K : Type*} [Field K] [NumberField K]

open Metric _root_.Function

/-! ## Finite -/

section Finite

variable (w : FinPlace K)

local notation "F" => Completion (fin w)

lemma finite_induction {p : (F → ℂ) → Prop} {f} (hf : (fin w).Test f)
    (zero : p 0)
    (add : ∀ g h, p g → p h → p (g + h))
    (ballCase : ∀ (x : F) (a : Fˣ) (z : ℂ),
      p ((closedBall x ‖a.val‖).indicator (fun _ => z))) :
    p f := by
  have hc : IsCompact (tsupport f) := hf.2
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hc hf.1.isOpen_fiber
    (fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩)
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt F hδ
  let I := {s : Set F // ∃ x z, s = closedBall x ‖a‖ ∧ ∀ y ∈ s, f y = z}
  let U : I → Set F := Subtype.val
  have op (i : I) : IsOpen (U i) := by
    obtain ⟨_,x,z,rfl,-⟩ := i
    exact (IsUltrametricDist.isClopen_closedBall x ha.ne').isOpen
  have cover : tsupport f ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨z,hz⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨_, x, z, rfl, fun y hy => hz (closedBall_subset_ball ha' hy)⟩,
      mem_closedBall_self ha.le⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U op cover
  have disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    rintro ⟨_,x,z,rfl,_⟩ ⟨_,y,z',rfl,_⟩ ne
    exact (IsUltrametricDist.closedBall_eq_or_disjoint x y ‖a‖).resolve_left
      (fun he => ne (Subtype.ext he))
  have he : ∑ i ∈ t, (U i).indicator f = f := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : f y = 0
    · simp [indicator,hy]
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht (subset_tsupport f hy))
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hiy]
    intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (disj hji) hj hiy) _
  rw [← he]
  apply Finset.sum_induction _ p add zero
  rintro ⟨_,x,z,rfl,hz⟩ _
  change p ((closedBall x ‖a‖).indicator f)
  rw [indicator_congr hz]
  exact ballCase x (Units.mk0 a (norm_pos_iff.mp ha)) z

end Finite

section

variable {v : Place K} {f g : v.Completion → ℂ}

lemma Test.integrable_psi (hf : v.Test f) (x) :
    Integrable (fun y => f y * v.psi (-(x*y))) v.dx := by
  have hc := hf.continuous
  exact hf.integrable.mono (by fun_prop) (by simp)

lemma fourier_add (hf : v.Test f) (hg : v.Test g) :
    v.fourier (f+g) = v.fourier f + v.fourier g := by
  funext x
  simp only [fourier,Pi.add_apply,add_mul]
  exact integral_add (hf.integrable_psi x) (hg.integrable_psi x)

variable (v f)

lemma fourier_zero : v.fourier 0 = 0 := by ext; simp [fourier]

lemma fourier_mul (z : ℂ) :
    v.fourier (fun y => z * f y) = fun x => z * v.fourier f x := by
  funext x; simp only [fourier,mul_assoc,integral_const_mul]

lemma fourier_translate (b : v.Completion) :
    v.fourier (fun y => f (y-b)) = fun x => v.fourier f x * v.psi (-(x*b)) := by
  funext x
  unfold fourier
  rw [← integral_mul_const, ← integral_add_right_eq_self _ b]
  simp only [add_sub_cancel_right, mul_add, neg_add, AddChar.map_add_eq_mul, mul_assoc]

lemma fourier_modulate (b x : v.Completion) :
    v.fourier (fun y => f y * v.psi (-(y*b))) x = v.fourier f (b+x) := by
  simp only [fourier, add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc, mul_comm b]

lemma fourier_indicator (s t : Set v.Completion) (hs : MeasurableSet s)
    (h : ∀ b ∈ s, ∀ y, y-b ∈ s ↔ y ∈ s)
    (ht : ∀ x, x ∈ t ↔ ∀ y ∈ s, v.psi (x*y) = 1) (z : ℂ) :
    v.fourier (s.indicator (fun _ => z)) = t.indicator (fun _ => v.dx.real s * z) := by
  funext x
  by_cases hx : x ∈ t
  · rw [indicator_of_mem hx, fourier]
    have eq (y) :
        s.indicator (fun _ => z) y * v.psi (-(x*y)) = s.indicator (fun _ => z) y := by
      by_cases hy : y ∈ s
      · rw [AddChar.map_neg_eq_inv, (ht x).mp hx y hy, inv_one, mul_one]
      simp [hy]
    simp_rw [eq, integral_indicator hs, setIntegral_const, Complex.real_smul]
  rw [indicator_of_notMem hx]
  rw [ht] at hx
  push Not at hx
  obtain ⟨b,hb,hxb⟩ := hx
  have htr := congrFun (v.fourier_translate (s.indicator (fun _ => z)) b) x
  have eq : (fun y => s.indicator (fun _ => z) (y-b)) = s.indicator (fun _ => z) := by
    funext y
    simp only [indicator,h b hb]
  rw [eq, AddChar.map_neg_eq_inv] at htr
  by_contra hn
  exact hxb (by simpa using (mul_eq_left₀ hn).mp htr.symm)

end

section

variable (w : FinPlace K)
local notation "F" => Completion (fin w)

lemma dual_dual (x : F) :
    x ∈ closedBall (0:F) 1 ↔ ∀ y ∈ (fin w).dualBall, (fin w).psi (x*y) = 1 := by
  simp only [mem_closedBall,_root_.dist_zero_right]
  constructor
  · intro hx y hy
    rw [mul_comm]
    exact hy _ hx
  intro h
  obtain ⟨a,ha⟩ := exists_dual_radius w
  have hx : x * a.val ∈ (fin w).dualBall := by
    intro y hy
    rw [mul_assoc]
    apply h
    rw [ha,mem_closedBall,_root_.dist_zero_right,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  rw [ha,mem_closedBall,_root_.dist_zero_right,norm_mul] at hx
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr a.ne_zero)

private lemma stable (r : ℝ) (b : F) (hb : b ∈ closedBall (0:F) r) (y : F) :
    y-b ∈ closedBall (0:F) r ↔ y ∈ closedBall (0:F) r := by
  rw [mem_closedBall,_root_.dist_zero_right, IsUltrametricDist.closedBall_eq_of_mem hb,
    mem_closedBall,dist_eq_norm]

lemma basic_eq_closedBall :
    (fin w).basic = (closedBall (0:F) 1).indicator (fun _ => 1) := by
  funext x; simp [basic,indicator]

lemma fourier_basic_fin :
    (fin w).fourier (fin w).basic = (fin w).dualBall.indicator
      (fun _ => ((fin w).dx.real (closedBall 0 1) : ℂ)) := by
  rw [basic_eq_closedBall, fourier_indicator _ _ (fin w).dualBall measurableSet_closedBall
    (stable w 1), mul_one]
  intro x
  simp [dualBall]

lemma fourier_fourier_basic_fin :
    (fin w).fourier ((fin w).fourier (fin w).basic) = (fin w).basic := by
  rw [fourier_basic_fin, fourier_indicator _ _ _ (isCompact_dualBall w).measurableSet _
    (dual_dual w), basic_eq_closedBall, ← Complex.ofReal_mul,
    mul_comm, dx_dualBall, Complex.ofReal_one]
  obtain ⟨a,ha⟩ := exists_dual_radius w
  rw [ha]
  exact stable w _

lemma fourier_basic :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic := by
  rw [eventually_iff_fin]
  filter_upwards [eventually_dualBall,eventually_dx] with w hw hv
  rw [fourier_basic_fin, basic_eq_closedBall, hw, measureReal_def, hv]
  simp

lemma basic_scaled (a : Fˣ) (x : F) :
    (fin w).basic (a.val⁻¹ * x) = if ‖x‖ ≤ ‖a.val‖ then 1 else 0 := by
  rw [basic,indicator]
  simp only [mem_ofPred, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]

lemma exists_fourier_basic_scaled :
    ∃ (a : Fˣ) (z : ℂ), (fin w).fourier (fin w).basic =
      fun x => z * (fin w).basic (a.val * x) := by
  obtain ⟨a,ha⟩ := exists_dual_radius w
  refine ⟨a⁻¹, ((fin w).dx.real (closedBall 0 1) : ℂ), ?_⟩
  funext x
  rw [fourier_basic_fin, ha, Units.val_inv_eq_inv_val, basic_scaled]
  simp [indicator]

private structure Inverts (f : F → ℂ) : Prop where
  test : (fin w).Test f
  test_hat : (fin w).Test ((fin w).fourier f)
  inversion : ∀ x, (fin w).fourier ((fin w).fourier f) x = f (-x)

private lemma basic_inverts : Inverts w (fin w).basic where
  test := test_basic _
  test_hat := by
    obtain ⟨a,z,he⟩ := exists_fourier_basic_scaled w
    rw [he]
    exact ((test_basic w).dilate a).const_mul z
  inversion x := by rw [fourier_fourier_basic_fin]; simp [basic,indicator]

private lemma zero_inverts : Inverts w 0 where
  test := test_zero _
  test_hat := by rw [fourier_zero]; exact test_zero _
  inversion _ := by rw [fourier_zero,fourier_zero]; rfl

variable {w} {f g : (fin w).Completion → ℂ}

private lemma Inverts.add (hf : Inverts w f) (hg : Inverts w g) : Inverts w (f+g) where
  test := hf.test.add hg.test
  test_hat := by rw [fourier_add hf.test hg.test]; exact hf.test_hat.add hg.test_hat
  inversion x := by
    rw [fourier_add hf.test hg.test, fourier_add hf.test_hat hg.test_hat, Pi.add_apply,
      hf.inversion,hg.inversion]
    rfl

private lemma Inverts.const_mul (hf : Inverts w f) (z : ℂ) :
    Inverts w (fun y => z * f y) where
  test := hf.test.const_mul z
  test_hat := by rw [fourier_mul]; exact hf.test_hat.const_mul z
  inversion x := by simp only [fourier_mul, hf.inversion]

private lemma Inverts.translate (hf : Inverts w f) (b : F) :
    Inverts w (fun y => f (y-b)) where
  test := by
    let e := Homeomorph.subRight b
    have h := hf.test.1.comp_continuous e.continuous
    exact ⟨h,hf.test.2.comp_homeomorph e⟩
  test_hat := by
    rw [fourier_translate]
    let g (x : F) := (fin w).psi (-(x*b))
    have hc : Continuous (fun x : F => -(x*b)) := (continuous_id.mul continuous_const).neg
    have hg := (locallyConstant_psi_fin w).comp_continuous hc
    change IsLocallyConstant g at hg
    exact ⟨hf.test_hat.1.mul hg, hf.test_hat.2.mul_right (f' := g)⟩
  inversion x := by
    rw [fourier_translate, fourier_modulate, hf.inversion, neg_add_rev, ← sub_eq_add_neg]

private lemma Inverts.dilate (hf : Inverts w f) (a : Fˣ) :
    Inverts w (fun y => f (a.val * y)) := by
  have e := funext (fourier_dilate (fin w) f a)
  rw [← Units.val_inv_eq_inv_val] at e
  refine ⟨hf.test.dilate a, ?_, fun x => ?_⟩
  · rw [e]
    exact (hf.test_hat.dilate a⁻¹).const_mul _
  rw [e, fourier_mul]
  dsimp only
  rw [fourier_dilate, hf.inversion, Units.val_inv_eq_inv_val,
    inv_inv, map_inv₀, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀, mul_neg]
  exact_mod_cast ((fin w).moduleCharacter_pos a).ne'

private lemma inverts_of_finite (hf : (fin w).Test f) : Inverts w f := by
  refine finite_induction w (p := Inverts w) hf (zero_inverts _) (fun _ _ => Inverts.add)
    (fun x a z => ?_)
  have he : (closedBall x ‖a.val‖).indicator (fun _ => z) =
      fun y => z * (fin w).basic ((a⁻¹).val * (y-x)) := by
    funext y
    rw [Units.val_inv_eq_inv_val,basic_scaled]
    simp [indicator,dist_eq_norm]
  rw [he]
  exact (((basic_inverts w).dilate a⁻¹).translate x).const_mul z

end

/-! ## Archimedean -/

open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Infinity

private lemma mathlib_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : 𝓢(E, ℂ)) (x : E) :
    𝓕 (𝓕 (f : E → ℂ)) x = f (-x) := by
  have h := congrArg (fun g : 𝓢(E, ℂ) => g (-x)) (FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg, neg_neg] using h

variable {w : InfinitePlace K}

lemma test_iff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (inf w).Completion ≃L[ℝ] E) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(E, ℂ), f = (fun x => g (e x)) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm g, ?_⟩
    funext x
    change g x = g (e.symm (e x))
    rw [e.symm_apply_apply]
  · rintro ⟨g,rfl⟩
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g, rfl⟩

lemma test_iff_real (hw : w.IsReal) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℝ, ℂ), f = (fun x => g (equivReal hw x)) :=
  test_iff_comp (equivReal hw).toLinearEquiv.toContinuousLinearEquiv _

lemma test_iff_complex (hw : w.IsComplex) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℂ, ℂ), f = (fun x => g (equivComplex hw x)) :=
  test_iff_comp (equivComplex hw).toLinearEquiv.toContinuousLinearEquiv _

lemma fourier_real (hw : w.IsReal) (f : ℝ → ℂ) :
    (inf w).fourier (fun x => f (equivReal hw x)) = fun x => 𝓕 f (equivReal hw x) := by
  funext x
  rw [fourier, integral_dx_real hw, Real.fourier_real_eq]
  congr 1
  funext y
  rw [AlgEquiv.apply_symm_apply, psi_inf_real hw, map_neg, map_mul,
    AlgEquiv.apply_symm_apply, mul_comm _ y, mul_comm (f y)]
  rfl

private lemma inversion_real (hw : w.IsReal) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_real hw _).mp hf
  rw [fourier_real, fourier_real, test_iff_real hw]
  exact ⟨⟨𝓕 g,rfl⟩, fun x => by simpa using mathlib_inversion g (equivReal hw x)⟩

lemma psi_inf_complex (hw : w.IsComplex) (x) :
    (inf w).psi x = Thesis.phase (2 * (equivComplex hw x).re) := by
  rw [psi_inf]
  change Thesis.phase (((inf w).deg : ℝ) * (embedding w x).re) = _
  rw [degComplex hw, equivComplex_apply, Nat.cast_ofNat]

lemma fourier_complex (hw : w.IsComplex) (f : ℂ → ℂ) :
    (inf w).fourier (fun x => f (equivComplex hw x)) =
      fun x => 2 * 𝓕 f (conj (equivComplex hw (2 * x))) := by
  funext x
  rw [fourier, integral_dx_complex hw, Complex.real_smul, Complex.ofReal_ofNat, Real.fourier_eq]
  congr 2
  funext y
  have h : inner ℝ y (conj (equivComplex hw (2*x))) = 2 * (equivComplex hw x * y).re := by
    rw [Complex.inner, ← map_mul, Complex.conj_re, map_mul, map_ofNat, mul_assoc]
    simp only [two_mul,Complex.add_re]
  rw [h, psi_inf_complex hw, AlgEquiv.apply_symm_apply, map_neg, map_mul (equivComplex hw),
    AlgEquiv.apply_symm_apply, Complex.neg_re, mul_neg, mul_comm (f y)]
  rfl

private lemma complex_dual (hw : w.IsComplex) (f : 𝓢(ℂ, ℂ)) :
    let g (x : (inf w).Completion) := 2 * f (conj (equivComplex hw (2*x)))
    (inf w).Test g ∧ ∀ x, (inf w).fourier g x = 𝓕 f (equivComplex hw x) := by
  let a : (inf w).Completionˣ := Units.mk0 2 two_ne_zero
  let h : ℂ → ℂ := f ∘ Complex.conjLIE
  let k (y) := h (equivComplex hw y)
  have hk : (inf w).Test k := (test_iff_complex hw _).mpr
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      Complex.conjLIE.toContinuousLinearEquiv f, rfl⟩
  refine ⟨(hk.dilate a).const_mul 2, fun x => ?_⟩
  change (inf w).fourier (fun y => 2 * k (a.val*y)) x = _
  have hd : (inf w).moduleCharacter a = 4 := by
    rw [moduleComplex hw]
    change ‖equivComplex hw 2‖ ^ 2 = 4
    rw [map_ofNat]; norm_num
  have he : 2 * (a.val⁻¹ * x) = x := mul_inv_cancel_left₀ a.ne_zero _
  rw [fourier_mul]
  dsimp only
  rw [fourier_dilate, hd, fourier_complex hw h]
  dsimp only [h]
  rw [he, Real.fourier_comp_linearIsometry, Complex.conjLIE_apply, starRingEnd_self_apply,
    ← SchwartzMap.fourier_coe]
  push_cast
  ring

private lemma inversion_complex (hw : w.IsComplex) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_complex hw _).mp hf
  obtain ⟨h,e⟩ := complex_dual hw (𝓕 g)
  rw [fourier_complex, ← SchwartzMap.fourier_coe]
  refine ⟨h, fun x => ?_⟩
  rw [e x, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    mathlib_inversion]
  simp only [map_neg]

end Infinity

variable {v : Place K} {f : v.Completion → ℂ}

lemma Test.inversion (hf : v.Test f) :
    v.Test (v.fourier f) ∧ ∀ x, v.fourier (v.fourier f) x = f (-x) := by
  cases v with
  | fin w =>
    exact ⟨(inverts_of_finite hf).test_hat,(inverts_of_finite hf).inversion⟩
  | inf w =>
    rcases w.isReal_or_isComplex with h|h
    · exact Infinity.inversion_real h _ hf
    · exact Infinity.inversion_complex h _ hf

lemma Test.fourier (hf : v.Test f) : v.Test (v.fourier f) := hf.inversion.1

lemma Test.fourier_fourier (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x) := hf.inversion.2 x

end OAI.NumberTheory.Transcendence.Arith.Place

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K] {f : Tests K}

lemma Test.hat (hf : Test f) : Test (hat f) where
  each v := (hf.each v).fourier
  basic := by
    filter_upwards [hf.basic, Place.fourier_basic] with v hv hb
    rw [Thesis.hat,hv,hb]

lemma tensor_hat_hat (hf : Test f) (x) :
    tensor (hat (hat f)) x = tensor f (-x) := by
  exact finprod_congr (fun v => (hf.each v).fourier_fourier (x v))

lemma tensor_hat_dilate (hf : Test f) (t : Idele K) (x) :
    tensor (hat (dilate f t)) x = (Idele.moduleCharacter t : ℂ)⁻¹ *
      tensor (hat f) (Idele.toAdele (t⁻¹) * x) := by
  unfold tensor
  rw [Idele.moduleCharacter_def]
  have ht := t.finite_moduleCharacter
  rw [show ((∏ᶠ v : Place K, v.moduleCharacter (t v) : ℝ) : ℂ) = _
        from map_finprod Complex.ofRealHom ht,
    ← finprod_inv_distrib, ← finprod_mul_distrib _ (hf.hat.finite _)]
  · refine finprod_congr fun v => ?_
    change _ = _ * v.fourier (f v) (((t v)⁻¹).val * x v)
    rw [Units.val_inv_eq_inv_val]
    exact v.fourier_dilate (f v) (t v) (x v)
  · exact (ht.fun_comp (map_one Complex.ofRealHom)).inv

end OAI.NumberTheory.Transcendence.Arith.Thesis

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Standard.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Standard test tensors and gamma factors

See also `Shared.Wave` for the wave computations.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Place.Infinity

variable {w : InfinitePlace K}

/-- Pullback of a real Hermite wave to the local field. -/
def wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x : (inf w).Completion) : ℂ :=
  Wave.G k y (equivReal hw x)

lemma test_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) :
    (inf w).Test (wave hw k y) := by
  obtain ⟨g,hg⟩ := Wave.G_schwartz k y
  exact (test_iff_real hw _).mpr ⟨g,funext fun _ => (hg _).symm⟩

end Place.Infinity

namespace CFT.Hecke
open Thesis Place Infinity

variable (ψ : Hecke K)

lemma localZeta_wave {w : InfinitePlace K} (hw : w.IsReal) (k : ℕ)
    (hk : ψ.parity w = (-1)^k) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (wave hw k 0) s = Wave.J k s :=
  (ψ.localZeta_real hw k hk (fun x => Wave.G k 0 x) s).trans (Wave.G_mellin k hs).2

/-- 0 or 1 at each infinite place. -/
def parityBit (w : InfinitePlace K) : ℕ :=
  if ψ.parity w = 1 then 0 else 1

lemma parityBit_small (w : InfinitePlace K) :
    ψ.parityBit w = 0 ∨ ψ.parityBit w = 1 := by
  unfold parityBit; split <;> simp

lemma parity_eq_bit (w : InfinitePlace K) : ψ.parity w = (-1)^(ψ.parityBit w) := by
  unfold parityBit; split
  · simpa
  · next h => simpa using (ψ.parity_eq_or w).resolve_left h

lemma parityBit_one (w : InfinitePlace K) : (1 : Hecke K).parityBit w = 0 := by
  simp [parityBit, parity]

/-- Standard test giving L. -/
def standard : Tests K
  | .inf w =>
    if h : w.IsReal then wave h (ψ.parityBit w) 0
    else fun x => Real.exp (-(2*Real.pi) * ‖x‖^2)
  | .fin w =>
    if ψ.Unramified w then (fin w).basic
    else CFT.Char.unitTest (fin w) ((ψ.component (fin w))⁻¹)

lemma standard_real {w : InfinitePlace K} (hw : w.IsReal) :
    ψ.standard (inf w) = wave hw (ψ.parityBit w) 0 := by
  rw [standard,dite_eq_left hw]

lemma standard_complex {w : InfinitePlace K} (hw : w.IsComplex) :
    ψ.standard (inf w) =
      fun x => (Real.exp (-(2*Real.pi) * ‖equivComplex hw x‖^2) : ℂ) := by
  rw [standard,dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]
  simp

lemma test_standard : Thesis.Test ψ.standard where
  each v := by
    cases v with
    | inf w =>
      rcases w.isReal_or_isComplex with hw|hw
      · rw [standard_real _ hw]; exact test_wave ..
      · rw [standard_complex _ hw,test_iff_complex hw]
        exact ⟨Wave.schwartz ℂ (show 0 < 2*Real.pi by positivity),rfl⟩
    | fin w =>
      rw [standard]
      split
      · exact test_basic _
      · exact CFT.Char.test_unitTest ..
  basic := eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => by rw [standard,ite_eq_left h])

lemma localZeta_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (ψ.standard (fin w)) s = (ψ.eulerDen w s)⁻¹ := by
  rw [standard]
  split
  · next h => exact ψ.localZeta_basic w h hs
  · next h => simp [localZeta_unitTest,eulerDen,euler,h]

/-- Gamma factor, with constant from our complex multiplicative measure. -/
def gammaFactor (w : InfinitePlace K) (s : ℂ) : ℂ :=
  if w.IsReal then Complex.Gammaℝ (s + ψ.parityBit w)
  else Real.pi * Complex.Gammaℂ s

lemma localZeta_standard_inf (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (ψ.standard (inf w)) s = ψ.gammaFactor w s := by
  rw [gammaFactor]
  split
  · next hw =>
    rw [standard_real _ hw,localZeta_wave _ hw _ (ψ.parity_eq_bit w) hs]
    rcases ψ.parityBit_small w with h|h <;> simp [h,Wave.J_zero,Wave.J_one]
  · next hw =>
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [standard_complex _ hc]
    exact (ψ.localZeta_complex hc (fun z => Real.exp (-(2*Real.pi) * ‖z‖^2)) s).trans
      (Wave.complex_mellin hs)

lemma gammaFactor_ne (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.gammaFactor w s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re,Complex.natCast_re]; positivity)
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)))

lemma differentiable_gammaFactor_inv (w : InfinitePlace K) :
    Differentiable ℂ (fun s => (ψ.gammaFactor w s)⁻¹) := by
  have h := Complex.differentiable_Gammaℝ_inv
  unfold gammaFactor
  split
  · exact h.comp (differentiable_id.add_const _)
  · simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact (differentiable_const _).mul (h.mul (h.comp (differentiable_id.add_const _)))

/-- Reciprocal archimedean factor. -/
def invArch (s : ℂ) : ℂ :=
  ∏ w, (ψ.gammaFactor w s)⁻¹

lemma analyticAt_invArch (s : ℂ) : AnalyticAt ℂ ψ.invArch s :=
  (Differentiable.fun_finsetProd (fun w _ => ψ.differentiable_gammaFactor_inv w)).analyticAt _

lemma invArch_ne {s : ℂ} (hs : 0 < s.re) : ψ.invArch s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (ψ.gammaFactor_ne w hs)

lemma invArch_one_zero : (1 : Hecke K).invArch 0 = 0 := by
  have h : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
  let w := Classical.arbitrary (InfinitePlace K)
  unfold invArch
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  unfold gammaFactor
  split
  · simp [parityBit_one,h]
  · simp [← Complex.Gammaℝ_mul_Gammaℝ_add_one,h]

lemma standard_product {s L Z : ℂ} (hs : 0 < s.re)
    (hL : HasProd (fun w => (ψ.eulerDen w s)⁻¹) L)
    (hZ : HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z) :
    ψ.invArch s * Z = L := by
  have hf : HasProd (fun w => ψ.localZeta (fin w) (ψ.standard (fin w)) s) L := by
    simpa only [localZeta_standard_fin _ _ hs]
  rw [hZ.unique (hasProd_places _ hf), ← mul_assoc, invArch]
  simp_rw [localZeta_standard_inf _ _ hs, ← Finset.prod_mul_distrib,
    inv_mul_cancel₀ (ψ.gammaFactor_ne _ hs)]
  simp

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Integration.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Integration on restricted products

`Projective μ ν`: for all sufficiently large finite blocks, projecting the measure μ
restricted to the corresponding open subgroup gives product of the local measures ν.

* `Projective.integral` — Euler product formula for pure tensors (absolute convergence).
* `projective_of_haar` turns normalization on one box into normalization on
  all large blocks, for Haar measures.

-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.RProd

open scoped RestrictedProduct _root_.ENNReal

variable {ι : Type*} {X : ι → Type*}

lemma eventually_outside {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ S : Finset ι in atTop, ∀ i ∉ S, P i := by
  have hf : {i | ¬ P i}.Finite := h
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS i hi
  by_contra h'
  exact hi (hS (hf.mem_toFinset.mpr h'))

variable [∀ i, MeasurableSpace (X i)]

section Projective

variable {A : ∀ i, Set (X i)}

def block (S : Finset ι) (x : Πʳ i, [X i, A i]) : (i : S) → X i := fun i => x i

def slice (S : Finset ι) : Set (Πʳ i, [X i, A i]) := {x | ∀ i ∉ S, x i ∈ A i}

variable [MeasurableSpace (Πʳ i, [X i, A i])]

structure Projective (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop where
  slice (S : Finset ι) : MeasurableSet (slice (A := A) S)
  eventually : ∀ᶠ S in atTop,
    MeasurePreserving (block S) (μ.restrict (RProd.slice S)) (.pi (fun i => ν i))

variable {μ : Measure (Πʳ i, [X i, A i])} {ν : ∀ i, Measure (X i)}
  [∀ i, SigmaFinite (ν i)] {k : Type*} [RCLike k]

/-- Euler integration with absolute convergence. -/
lemma Projective.integral [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k)
    (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hp : Multipliable (fun i => ∫ x, ‖f i x‖ ∂ν i)) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    HasProd (fun i => ∫ x, f i x ∂ν i) (∫ x, F x ∂μ) ∧
    HasProd (fun i => ∫ x, ‖f i x‖ ∂ν i) (∫ x, ‖F x‖ ∂μ) := by
  intro F
  have e : ∀ᶠ S in atTop,
      IntegrableOn F (RProd.slice S) μ ∧
      (∫ x in RProd.slice S, F x ∂μ) = (∏ i ∈ S, ∫ x, f i x ∂ν i) ∧
      (∫ x in RProd.slice S, ‖F x‖ ∂μ) = ∏ i ∈ S, ∫ x, ‖f i x‖ ∂ν i := by
    filter_upwards [h.eventually, eventually_outside he] with S hm he'
    let g (x : (i : S) → X i) := ∏ i : S, f i (x i)
    have hg : Integrable g (.pi fun i => ν i) :=
      .fintype_prod_dep fun i => hf i
    have eq : F =ᵐ[μ.restrict (RProd.slice S)] fun x => g (block S x) := by
      filter_upwards [ae_restrict_mem (h.slice S)] with x hx
      refine Eq.trans ?_ (S.prod_attach fun i => f i (x i)).symm
      refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
      by_contra hi'
      exact hi (he' i hi' _ (hx i hi'))
    refine ⟨((hm.integrable_comp hg.1).mpr hg).congr eq.symm, ?_, ?_⟩
    · rw [integral_congr_ae eq, ← integral_map hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.1), hm.map_eq]
      exact (integral_fintype_prod_eq_prod fun i : S => f i).trans
        (S.prod_attach fun i => ∫ x, f i x ∂ν i)
    · have eq' : (fun x => ‖F x‖) =ᵐ[μ.restrict (RProd.slice S)] fun x => ‖g (block S x)‖ :=
        eq.mono fun _ h' => congrArg norm h'
      rw [integral_congr_ae eq', ← integral_map (f := fun y => ‖g y‖) hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.norm.1), hm.map_eq]
      simp_rw [g, norm_prod]
      exact (integral_fintype_prod_eq_prod fun (i : S) x => ‖f i x‖).trans
        (S.prod_attach fun i => ∫ x, ‖f i x‖ ∂ν i)
  have hc : AECover μ atTop RProd.slice :=
    ⟨.of_forall fun x => eventually_outside x.2, h.slice⟩
  have hfi : Integrable F μ := by
    obtain ⟨I, hI⟩ := hp
    refine hc.integrable_of_integral_norm_tendsto I (fun S => ?_) ?_
    · obtain ⟨T, hT, hST⟩ := (e.and (eventually_ge_atTop S)).exists
      exact hT.1.mono_set fun _ hx i hi => hx i (mt (@hST i) hi)
    · exact hI.congr' (e.mono fun _ hS => hS.2.2.symm)
  exact ⟨hfi,
    (hc.integral_tendsto_of_countably_generated hfi).congr' (e.mono fun _ hS => hS.2.1),
    (hc.integral_tendsto_of_countably_generated hfi.norm).congr' (e.mono fun _ hS => hS.2.2)⟩

lemma Projective.integral_basic [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k) (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, MeasurableSet (A i) ∧ ν i (A i) = 1 ∧
        f i = (A i).indicator fun _ => 1) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    (∫ x, F x ∂μ) = (∏ᶠ i, ∫ x, f i x ∂ν i) ∧
    (∫ x, ‖F x‖ ∂μ) = ∏ᶠ i, ∫ x, ‖f i x‖ ∂ν i := by
  have hn : ∀ᶠ i in cofinite, (∫ x, ‖f i x‖ ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, norm_indicator_eq_indicator_norm, integral_indicator ha, Measure.real, hv]
  have hp : ∀ᶠ i in cofinite, (∫ x, f i x ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, integral_indicator ha, Measure.real, hv]
  obtain ⟨hi, h1, h2⟩ := h.integral f hf
    (he.mono fun i he x hx => by rw [he.2.2, indicator_of_mem hx])
    (multipliable_of_hasFiniteMulSupport hn)
  exact ⟨hi, h1.tprod_eq.symm.trans (tprod_eq_finprod hp),
    h2.tprod_eq.symm.trans (tprod_eq_finprod hn)⟩

end Projective

section Haar

@[to_additive]
lemma invariant_eq_haar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsHaarMeasure]
    (B : Set G) (hc : IsCompact B) (hn : B ∈ 𝓝 1) (he : μ B = ν B) : μ = ν := by
  have hi : (interior B).Nonempty := ⟨_, mem_interior_iff_mem_nhds.mpr hn⟩
  have := μ.isHaarMeasure_of_isCompact_nonempty_interior B hc hi
    (he.symm ▸ (ν.measure_pos_of_mem_nhds hn).ne')
    (he.symm ▸ hc.measure_lt_top (μ := ν) |>.ne)
  let k : TopologicalSpace.PositiveCompacts G := ⟨⟨B, hc⟩, hi⟩
  exact (μ.haarMeasure_unique k).trans
    ((congrArg (· • Measure.haarMeasure k) he).trans (ν.haarMeasure_unique k).symm)

variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, Group (X i)] [∀ i, IsTopologicalGroup (X i)]
  {A : ∀ i, Subgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]

@[to_additive AddNormalized]
def Normalized (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop :=
  ∃ B : ∀ i, Set (X i), (∀ i, IsCompact (B i)) ∧ (∀ i, B i ∈ 𝓝 1) ∧
    (∀ᶠ i in cofinite, B i = A i) ∧ μ (RProd.pi B) = ∏ᶠ i, ν i (B i)

omit [∀ i, BorelSpace (X i)] in
@[to_additive]
lemma exists_normalized_haar [∀ i, LocallyCompactSpace (X i)]
    (hc : ∀ᶠ i in cofinite, IsCompact (A i : Set (X i)))
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure] :
    ∃ μ : Measure (Πʳ i, [X i, A i]), μ.IsHaarMeasure ∧ Normalized μ ν := by
  have ho : ∀ i, IsOpen (A i : Set (X i)) := Fact.out
  have this (i) : ∃ B : Set (X i), IsCompact B ∧ B ∈ 𝓝 1 ∧
      (IsCompact (A i : Set (X i)) → B = A i) := by
    by_cases hi : IsCompact (A i : Set (X i))
    · exact ⟨_, hi, (ho i).mem_nhds (A i).one_mem, fun _ => rfl⟩
    obtain ⟨B, hB, hn⟩ := exists_compact_mem_nhds (1 : X i)
    exact ⟨_, hB, hn, fun h => (hi h).elim⟩
  choose B hcB hn he using this
  have he' : ∀ᶠ i in cofinite, B i = A i := hc.mono he
  have hg : RProd.pi B ∈ 𝓝 (1 : Πʳ i, [X i, A i]) :=
    RProd.mem_nhds_pi ho hn (he'.mono fun _ h => h.ge)
  let k : TopologicalSpace.PositiveCompacts (Πʳ i, [X i, A i]) :=
    ⟨⟨_, RProd.isCompact_pi ho hcB (he'.mono fun _ h => h.le)⟩,
      ⟨_, mem_interior_iff_mem_nhds.mpr hg⟩⟩
  let r := ∏ᶠ i, ν i (B i)
  refine ⟨r • Measure.haarMeasure k, Measure.IsHaarMeasure.smul _ ?_ ?_, B, hcB, hn, he', ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => ((ν i).measure_pos_of_mem_nhds (hn i)).ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => (hcB i).measure_lt_top.ne)
  · change r * Measure.haarMeasure k k = r
    rw [Measure.haarMeasure_self, mul_one]

@[to_additive]
lemma slice_mul_invariant (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (S : Finset ι) :
    ((μ.restrict (slice S)).map (block S)).IsMulLeftInvariant := by
  have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
    measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
  have hs : MeasurableSet (slice (A := fun i => (A i : Set (X i))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  refine ⟨fun x => ?_⟩
  let y : Πʳ i, [X i, A i] :=
    ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 1, by
      filter_upwards [show (S : Set ι)ᶜ ∈ cofinite by simp] with i hi
      rw [dite_eq_right (show i ∉ S from hi)]
      exact (A i).one_mem⟩
  have he : (y * ·) ⁻¹' slice S = slice S := by
    ext z
    apply forall₂_congr
    intro i hi
    change y i * z i ∈ _ ↔ _
    rw [show y i = 1 from dite_eq_right hi, one_mul]
  have he' : (x * ·) ∘ block S = block S ∘ (y * ·) := by
    have : x = block S y := Eq.symm (funext fun i => dite_eq_left i.property)
    rw [this]; rfl
  have h := (measurePreserving_mul_left μ y).restrict_preimage hs
  rw [he] at h
  rw [Measure.map_map (measurable_const_mul x) hm, he',
    ← Measure.map_map hm h.measurable, h.map_eq]

variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, LocallyCompactSpace (X i)]

@[to_additive]
lemma projective_of_haar (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure]
    (hν : ∀ᶠ i in cofinite, ν i (A i) = 1) (h : Normalized μ ν) :
    Projective μ ν where
  slice _ := (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  eventually := by
    obtain ⟨B, hc, hn, he, hB⟩ := h
    filter_upwards [eventually_outside hν, eventually_outside he] with S hv hs
    have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
      measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
    have := slice_mul_invariant μ S
    have hC := isCompact_univ_pi (s := fun i : S => B i) (fun i => hc _)
    refine ⟨hm, invariant_eq_haar _ _ _ hC ?_ ?_⟩
    · rw [nhds_pi]
      exact pi_mem_pi (finite_univ) (fun i _ => hn _)
    have hpre : (block S) ⁻¹' (univ.pi fun i : S => B i) ∩ slice S =
        RProd.pi (A := fun i => (A i : Set (X i))) B := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩ i
        by_cases hi : i ∈ S
        · exact hx ⟨i, hi⟩ trivial
        rw [hs i hi]; exact hx' i hi
      · intro hx
        refine ⟨fun i _ => hx _, fun i hi => ?_⟩
        exact (hs i hi).le (hx _)
    rw [Measure.map_apply hm hC.measurableSet,
      Measure.restrict_apply (hm hC.measurableSet), hpre, hB, Measure.pi_pi]
    refine Eq.trans ?_ (S.prod_attach fun i => ν i (B i)).symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
    by_contra h'
    exact hi (by dsimp only; rw [hs i h', hv i h'])

end Haar

end OAI.NumberTheory.Transcendence.Arith.RProd

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/MixedTate/Rankin/Petersson.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Petersson product: definitions and interface

We use hyperbolic volume on the upper half-plane. Normalize the integral
to an average; since this makes the product independent of the level at
which one computes, we package a single operation `petr` on functions.
Its validity as a model of the Petersson product is part of the interface.

Conventions: weight two, conjugate-linear in the *first* argument.
-/

end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/MixedTate/Rankin/Domain.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Integration, fundamental domains, and the Petersson product

We use honest (measurable) orbit representatives at a torsion-free
level; the extra condition in `SiegelDomain` is for growth control.
For level independence we prove a reusable abstract unfolding lemma,
`unfold_tile`. This file proves the interfaces of `Petersson`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open _root_.MeasureTheory _root_.Set
/-- A measurable fundamental domain inside any measurable set meeting
all orbits. -/
lemma exact_tile (G X : Type*) [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (free : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (s : Set X) (hs : MeasurableSet s) (meet : ∀ x : X, ∃ g : G, g • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x : X, ∃! g : G, g • x ∈ t := by
  classical
  choose U hU drop using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  obtain ⟨a, cover⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let v n := s ∩ interior (U (a n))
  have mv (n) : MeasurableSet (v n) := hs.inter isOpen_interior.measurableSet
  refine ⟨⋃ n, v n \ (⋃ m < n, ⋃ g : G, (g • ·) ⁻¹' v m),
    iUnion_subset fun _ _ h => h.1.1, ?_, ?_⟩
  · exact .iUnion fun n => (mv n).diff (.iUnion fun m => .iUnion fun _ =>
      .iUnion fun g => (mv m).preimage (measurable_const_smul g))
  intro x
  have h : ∃ n, ∃ g : G, g • x ∈ v n := by
    obtain ⟨g,hg⟩ := meet x
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover (mem_univ (g • x)))
    exact ⟨n,g,hg,hn⟩
  obtain ⟨g,hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.mpr ⟨_, hg, ?_⟩, ?_⟩
  · simp only [mem_iUnion, mem_preimage, not_exists]
    intro m hm k hk
    exact Nat.find_min h hm ⟨k*g, mul_smul k g x ▸ hk⟩
  · intro g' hg'
    obtain ⟨m,hm,hno⟩ := mem_iUnion.mp hg'
    have hle : Nat.find h ≤ m := Nat.find_min' h ⟨_, hm⟩
    rcases hle.eq_or_lt with rfl|hlt
    · have he := free (g' * g⁻¹) _ (drop (a (Nat.find h)) _
        ⟨_, ⟨_, interior_subset hg.2, by simp [mul_smul]⟩, interior_subset hm.2⟩)
      exact mul_inv_eq_one.mp he
    · refine (hno (mem_iUnion₂.mpr ⟨_, hlt, mem_iUnion.mpr ⟨g * g'⁻¹, ?_⟩⟩)).elim
      simpa only [mem_preimage, mul_smul, inv_smul_smul] using hg

end OAI.NumberTheory.Transcendence.MixedTate.Rankin

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Unfold.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Unfolding along a discrete subgroup

Existence of exact measurable fundamental domain (using `MixedTate.Rankin.exact_tile`).
Unfolding the periodization of an integrable function.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set
namespace OAI.NumberTheory.Transcendence.Arith.Thesis

section
variable {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma tile [Group G] [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h • x ∈ t := by
  have : ProperlyDiscontinuousSMul H G :=
    H.properlyDiscontinuousSMul_of_tendsto_cofinite (by
      rw [← cocompact_eq_cofinite]
      have : IsClosed (H : Set G) := inferInstance
      exact this.isClosedEmbedding_subtypeVal.tendsto_cocompact)
  have : Countable H := countable_of_Lindelof_of_discrete
  exact MixedTate.Rankin.exact_tile H G
    (fun h _ hx => Subtype.ext (mul_right_cancel (hx.trans (one_mul _).symm))) s hs hm

lemma tile_add [AddGroup G] [IsTopologicalAddGroup G] (H : AddSubgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h +ᵥ x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h +ᵥ x ∈ t := by
  let H' := H.toSubgroup
  have : DiscreteTopology H' := inferInstanceAs (DiscreteTopology H)
  exact @tile (Multiplicative G) _ ‹T2Space G› ‹SecondCountableTopology G›
    ‹LocallyCompactSpace G› (inferInstanceAs (MeasurableSpace G)) ‹BorelSpace G› _ _ H' _ s hs hm
end

@[to_additive unfold_periodize_add]
lemma unfold_periodize {G X E Γ : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ • x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ • x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ • x)) ν :=
    ((measurePreserving_smul (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g • x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g • x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne

section
variable {G E : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {H : Subgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[to_additive shift_add]
lemma shift (hs : IsFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h • x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g * x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g * x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g * ·) := (MeasurableEquiv.mulLeft g).measurableEmbedding
  have m := (measurePreserving_mul_left μ g).restrict_image_emb e s
  have h : IsFundamentalDomain H ((g * ·) '' s) μ := hs.smul_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩

lemma invert [MeasurableInv G] [μ.IsInvInvariant] (hs : IsFundamentalDomain H s μ)
    (f : G → E) (hf : ∀ (h : H) x, f (h • x) = f x) :
    (IntegrableOn (fun x => f x⁻¹) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f x⁻¹ ∂μ) = ∫ x in s, f x ∂μ := by
  have m := μ.measurePreserving_inv.restrict_image_emb measurableEmbedding_inv s
  have h : IsFundamentalDomain H (Inv.inv '' s) μ :=
    hs.image_of_equiv (Equiv.inv G)
      μ.measurePreserving_inv.quasiMeasurePreserving (Equiv.inv H) fun h x => by
        change ((h : G)⁻¹ * x)⁻¹ = h.val * x⁻¹
        simp [mul_comm]
  exact ⟨(m.integrable_comp_emb measurableEmbedding_inv).trans (h.integrableOn_iff hs hf),
    (m.integral_comp measurableEmbedding_inv f).trans (h.setIntegral_eq hs hf)⟩

end

end OAI.NumberTheory.Transcendence.Arith.Thesis

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Measure.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Adelic measures and fundamental domains
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

variable (K)

lemma exists_dx : ∃ μ : Measure (Adele K), μ.IsAddHaarMeasure ∧ RProd.Projective μ Place.dx := by
  let A (v : Place K) := v.subring.toAddSubgroup
  obtain ⟨μ, hμ, h⟩ := RProd.exists_normalized_addHaar (A := A)
    (Place.eventually_not_isInf.mono fun v => v.isCompact_subring) Place.dx
  exact ⟨μ, hμ, RProd.projective_of_addHaar (A := A) μ _ Place.eventually_dx_subring h⟩

def dx : Measure (Adele K) := (exists_dx K).choose

instance : (dx K).IsAddHaarMeasure := (exists_dx K).choose_spec.1

lemma projective : RProd.Projective (dx K) Place.dx := (exists_dx K).choose_spec.2

def principalEquiv : K ≃ principal K :=
  Equiv.ofInjective _ (algebraMap K (Adele K)).injective

instance principal_countable : Countable (principal K) := countable_of_Lindelof_of_discrete

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma exists_domain :
    ∃ s, IsAddFundamentalDomain (principal K) s (dx K) ∧ dx K s ≠ ⊤ := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  obtain ⟨s, hs, hm, hu⟩ := Thesis.tile_add (principal K) S hc.measurableSet fun x => by
    obtain ⟨a, ha⟩ := hS x
    exact ⟨-(principalEquiv K a), by
      change -(algebraMap _ _ a) + x ∈ S
      rwa [add_comm, ← sub_eq_add_neg]⟩
  exact ⟨s, .mk' hm.nullMeasurableSet hu, ((measure_mono hs).trans_lt hc.measure_lt_top).ne⟩

lemma compact_quotient : CompactSpace (Adele K ⧸ principal K) := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  let q := QuotientAddGroup.mk' (principal K)
  have he : q '' S = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨a, ha⟩ := hS x
    have hq : q (algebraMap _ _ a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact ⟨_, ha, by rw [map_sub, hq, sub_zero]; rfl⟩
  exact ⟨he ▸ hc.image (show Continuous q from QuotientAddGroup.continuous_mk)⟩

end Adele

lemma Place.eventually_dmul_one :
    ∀ᶠ v : Place K in cofinite, v.dmul v.subgroup = 1 :=
  Place.eventually_iff_fin.mpr (.of_forall Place.dmul_units)

namespace Idele

variable (K)

lemma correct_volume : CorrectVolume (dmul K) := by
  unfold dmul
  split
  · next h => exact h.choose_spec.2
  · next h =>
    exact (h (RProd.exists_normalized_haar (A := Place.subgroup)
      (Place.eventually_not_isInf.mono fun v => v.isCompact_subgroup) Place.dmul)).elim

lemma projective : RProd.Projective (dmul K) Place.dmul :=
  RProd.projective_of_haar (A := Place.subgroup) _ _ Place.eventually_dmul_one (correct_volume K)

def principalEquiv : Kˣ ≃ (diag (K := K)).range :=
  Equiv.ofInjective _ diag_injective

instance principal_countable : Countable (diag (K := K)).range := countable_of_Lindelof_of_discrete

lemma domain : IsFundamentalDomain (diag (K := K)).range (fund K) (dmul K) := by
  obtain ⟨s, -, hm, hu⟩ := Thesis.tile (diag (K := K)).range univ MeasurableSet.univ
    (fun _ => ⟨1, trivial⟩)
  exact Classical.epsilon_spec (show ∃ t, IsFundamentalDomain (diag (K := K)).range t (dmul K)
    from ⟨s, .mk' hm.nullMeasurableSet hu⟩)

variable {K}

lemma periodize_unfold {f : Idele K → ℂ} (hf : Integrable f (dmul K)) :
    Integrable (periodize f) (classSlice K) ∧
    ((∫ t, periodize f t ∂classSlice K) = ∫ t, f t ∂dmul K) ∧
    (∫ t, ‖periodize f t‖ ∂classSlice K) ≤ ∫ t, ‖f t‖ ∂dmul K := by
  have he : periodize f = fun t => ∑' x, f (principalEquiv K x • t) := by
    funext t
    apply tsum_congr
    intro x
    rw [mul_comm]
    rfl
  rw [he]
  have h := Thesis.unfold_periodize (domain K) (principalEquiv K) hf
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Principal invariance. -/
def Periodic {E : Type*} (F : Idele K → E) : Prop :=
  ∀ (t : Idele K) (x : Kˣ), F (t * diag x) = F t

lemma Periodic.smul {E : Type*} {F : Idele K → E} (h : Periodic F)
    (x : (diag (K := K)).range) (t : Idele K) : F (x • t) = F t := by
  obtain ⟨_, x, rfl⟩ := x
  change F (diag x * t) = _
  rw [mul_comm, h]

lemma Periodic.shift {F : Idele K → ℂ} (h : Periodic F) (a : Idele K) :
    (Integrable (fun t => F (a * t)) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F (a * t) ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.shift (domain K) F h.smul a

lemma Periodic.invert {F : Idele K → ℂ} (h : Periodic F) :
    (Integrable (fun t => F t⁻¹) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F t⁻¹ ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.invert (domain K) F h.smul

end Idele

end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Growth.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Adelic growth and summability
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

lemma Thesis.multipliable_of_bound (a : Place K → ℝ) {s : ℝ} (hs : 1 < s)
    (h : ∀ᶠ v : FinPlace K in cofinite, 1 ≤ a (.fin v) ∧
      a (.fin v) ≤ (1 - (v.asIdeal.absNorm : ℝ) ^ (-s))⁻¹) :
    Multipliable a := by
  have ha : Summable (fun v => a (.fin v) - 1) := by
    have hh := FinPlace.summable_absNorm K hs
    refine (hh.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [h, hh.tendsto_cofinite_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with v ⟨hv,hv'⟩ hx
    let x := (v.asIdeal.absNorm : ℝ) ^ (-s)
    have hx0 : 0 ≤ x := by unfold x; positivity
    change x ≤ 1/2 at hx
    have hi : (1-x)⁻¹ ≤ 1+2*x := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    exact sub_le_iff_le_add.mpr (hv'.trans (hi.trans (add_comm _ _).le))
  have hm : Multipliable (fun v => a (.fin v)) := by
    simpa only [add_sub_cancel, add_sub_cancel_right] using Real.multipliable_one_add_of_summable ha
  exact (Thesis.hasProd_places a hm.hasProd).multipliable

namespace Adele

open Place

def decay (x : Adele K) : ℝ := (x.height ^ 3)⁻¹

lemma decay_nonneg (x : Adele K) : 0 ≤ x.decay :=
  inv_nonneg.mpr (pow_nonneg x.height_pos.le _)

lemma tensor_invCube (x : Adele K) :
    ∏ᶠ v : Place K, v.invCube (x v) = x.decay := by
  simp_rw [invCube]
  rw [finprod_inv_distrib, ← finprod_pow x.finite_height]
  rfl

lemma integrable_decay : Integrable decay (dx K) := by
  rw [show decay = _ from funext (fun x : Adele K => (tensor_invCube x).symm)]
  refine ((projective K).integral _ integrable_invCube ?_ ?_).1
  · filter_upwards [eventually_not_isInf] with v hv x hx
    exact v.invCube_small _ ((v.mem_subring _).mp hx hv)
  have hm v x := Real.norm_of_nonneg (invCube_nonneg (K := K) v x)
  simp_rw [hm]
  refine Thesis.multipliable_of_bound _ (show (1:ℝ) < 2 by norm_num) ?_
  filter_upwards [eventually_iff_fin.mp eventually_dx_subring] with w hw
  refine ⟨?_, invCube_bound_fin w hw⟩
  let v := Place.fin w
  have hi : (∫ x in (v.subring : Set _), v.invCube x ∂v.dx) =
      ∫ _ in (v.subring : Set _), (1:ℝ) ∂v.dx :=
    setIntegral_congr_fun v.isOpen_subring.measurableSet (fun _ hx => v.invCube_small _ hx)
  rw [setIntegral_const, measureReal_def, hw, ENNReal.toReal_one, one_smul] at hi
  exact hi.ge.trans (setIntegral_le_integral v.integrable_invCube (.of_forall v.invCube_nonneg))

lemma height_neg (x : Adele K) : (-x).height = x.height := by
  simp [height, moduleCharacter_def]

variable (K) in
lemma height_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).height ≤ C * (x.height * y.height) := by
  let c (v : Place K) := if v.IsInf then (2:ℝ) else 1
  let d (v : Place K) := c v ^ v.deg
  have hc v : 1 ≤ c v := by unfold c; split <;> norm_num
  have hd v : 1 ≤ d v := one_le_pow₀ (hc v)
  have he : Function.HasFiniteMulSupport d := show ∀ᶠ v in cofinite, d v = 1 by
    filter_upwards [eventually_not_isInf] with v hv
    simp [d, c, hv]
  refine ⟨_, finprod_nonneg (fun v => zero_le_one.trans (hd v)), fun x y => ?_⟩
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine le_trans ?_ (finprod_mul_distrib he (x.finite_height.mul y.finite_height)).le
  refine finprod_le_finprod₀ (x+y).finite_height (by intro; positivity)
    (he.mul (x.finite_height.mul y.finite_height)) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (hd v)
      (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
  have h : ‖x v + y v‖ ≤ c v * max ‖x v‖ ‖y v‖ := by
    unfold c
    split
    · rw [two_mul]
      exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
    · rename_i hv
      rw [one_mul]
      have := v.isUltrametricDist hv
      exact IsUltrametricDist.norm_add_le_max _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h v.deg).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hd v))
  rcases max_choice ‖x v‖ ‖y v‖ with h'|h' <;> rw [h']
  · exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  · exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))

variable (K) in
lemma decay_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).decay ≤ (C * y.height)^3 * x.decay := by
  obtain ⟨C, hC, h⟩ := height_add_bound K
  refine ⟨C, hC, fun x y => ?_⟩
  have hh := h (-y) (x+y)
  rw [show -y+(x+y) = x by abel, height_neg, ← mul_assoc] at hh
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos (x+y).height_pos _) (pow_pos x.height_pos _), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ x.height_pos.le hh _

variable (K) in
lemma summable_decay :
    Summable (fun x : K => decay (algebraMap K (Adele K) x)) := by
  obtain ⟨s, hs, -⟩ := exists_domain K
  have : NeZero ((dx K).restrict s) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact hs.measure_ne_zero (NeZero.ne _)⟩
  obtain ⟨y, hy⟩ := (Thesis.unfold_periodize_add hs (principalEquiv K) integrable_decay).2.2.2.exists
  obtain ⟨C, -, h⟩ := decay_add_bound K
  refine .of_nonneg_of_le (fun _ => decay_nonneg _) ?_
    (hy.of_norm.mul_left ((C * (-y).height)^3))
  intro x
  have hh := h (algebraMap K (Adele K) x + y) (-y)
  rw [add_neg_cancel_right] at hh
  exact hh

end Adele
namespace Thesis

variable {f : Tests K}

lemma Test.height_bound (hf : Test f) (n : ℕ) :
    ∃ C ≥ 0, ∀ x : Adele K, x.height^n * ‖tensor f x‖ ≤ C := by
  choose C hc hb using fun v => (hf.each v).decay n
  let D (v : Place K) := if f v = v.basic then 1 else C v
  have hd v : 0 ≤ D v := by unfold D; split; exact zero_le_one; exact (hc v).le
  have he : Function.HasFiniteMulSupport D :=
    show ∀ᶠ v in cofinite, D v = 1 from hf.basic.mono fun v hv => ite_eq_left hv
  refine ⟨_, finprod_nonneg hd, fun x => ?_⟩
  have hn : Function.HasFiniteMulSupport (fun v => ‖f v (x v)‖) := by
    have hh : ∀ᶠ v in cofinite, f v (x v) = 1 := hf.finite x
    exact show ∀ᶠ v in cofinite, ‖f v (x v)‖ = 1 from hh.mono fun _ h => by rw [h, norm_one]
  rw [Adele.height, finprod_pow x.finite_height,
    show ‖tensor f x‖ = _ from map_finprod normHom (hf.finite x)]
  refine (finprod_mul_distrib (x.finite_height.pow n) hn).symm.le.trans ?_
  refine finprod_le_finprod₀ ((x.finite_height.pow n).mul hn)
    (by intro; simp only [Pi.pow_apply]; positivity) he (fun v => ?_)
  simp only [Pi.pow_apply, D]
  split
  · next h => rw [h]; apply Place.basic_decay
  exact hb _ _

lemma Test.decay (hf : Test f) :
    ∃ C ≥ 0, ∀ x : Adele K, ‖tensor f x‖ ≤ C * x.decay := by
  obtain ⟨C, hc, h⟩ := hf.height_bound 3
  refine ⟨C, hc, fun x => ?_⟩
  rw [Adele.decay, ← div_eq_mul_inv, le_div_iff₀' (pow_pos x.height_pos _)]
  exact h x

lemma Test.summable (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x)) := by
  obtain ⟨C, -, h⟩ := hf.decay
  exact ((Adele.summable_decay K).mul_left C).of_norm_bounded fun x => h _

lemma Test.period_continuous (hf : Test f) :
    Continuous (fun y : Adele K => ∑' x : K, tensor f (algebraMap K (Adele K) x + y)) := by
  obtain ⟨C, hc, h⟩ := hf.decay
  obtain ⟨D, hd, ha⟩ := Adele.decay_add_bound K
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨M, hm⟩ := exists_gt y.height
  refine (continuousOn_tsum
    (fun x => (hf.continuous.comp (continuous_const.add continuous_id)).continuousOn)
    (((Adele.summable_decay K).mul_left ((D * M)^3)).mul_left C)
    ?_).continuousAt (Adele.continuous_height.continuousAt.preimage_mem_nhds (ge_mem_nhds hm))
  intro x z hz
  refine (h _).trans (mul_le_mul_of_nonneg_left ((ha _ _).trans ?_) hc)
  gcongr
  · exact Adele.decay_nonneg _
  · exact mul_nonneg hd z.height_pos.le
  · exact hz

end Thesis
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/FourierSeries.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Absolutely convergent Fourier series on compact quotients

An orthogonal separating family of unitary functions, closed under multiplication
and inverse, is enough. We also formulate the zero evaluation on a compact quotient
with fundamental domain.
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set
open scoped Classical _root_.Topology Pointwise

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

section Series

variable {X Γ : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Γ]

lemma span_dense (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y) :
    Dense (Submodule.span ℂ (range χ) : Set C(X, ℂ)) := by
  let M : Submonoid C(X, ℂ) :=
    { carrier := range χ
      one_mem' := ⟨_, h0⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨_, hadd i j⟩ }
  have hstar : star (range χ) ⊆ range χ := by
    intro f hf
    obtain ⟨i, hi⟩ := show star f ∈ range χ from hf
    rw [← star_star f, ← hi]
    refine ⟨-i, ContinuousMap.ext fun x => ?_⟩
    rw [ContinuousMap.star_apply, Complex.star_def, ← Complex.inv_eq_conj (hn i x)]
    exact eq_inv_of_mul_eq_one_left (by rw [← ContinuousMap.mul_apply,
      ← hadd, neg_add_cancel, h0, ContinuousMap.one_apply])
  let A := StarAlgebra.adjoin ℂ (range χ)
  have he : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range χ) := by
    rw [StarAlgebra.adjoin_toSubalgebra, union_eq_self_of_subset_right hstar, Algebra.adjoin_eq_span]
    rw [show range χ = M from rfl, Submonoid.closure_eq]
  rw [← he]
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  intro x y hxy
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hs x y) hxy)
  exact ⟨_, ⟨χ i, StarAlgebra.subset_adjoin ℂ (range χ) ⟨_, rfl⟩, rfl⟩, hi⟩

variable [MeasurableSpace X] [BorelSpace X]
open scoped InnerProductSpace

lemma series (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y)
    (orth : ∀ i, i ≠ 0 → ∫ x, χ i x ∂μ = 0)
    (f : C(X, ℂ)) (c : Γ → ℂ) (hc : Summable c)
    (coeff : ∀ i, ∫ x, f x * χ (-i) x ∂μ = c i) :
    HasSum (fun i => c i • χ i) ((μ.real univ : ℂ) • f) := by
  have : Summable (fun i => c i • χ i) := by
    apply hc.norm.of_norm_bounded
    intro i
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (((χ i).norm_le zero_le_one).mpr
      (fun x => (hn i x).le))
  obtain ⟨g, hg⟩ := this
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let d := g - (μ.real univ : ℂ) • f
  suffices ⟪u d, u d⟫_ℂ = 0 by
    have hd : d = 0 :=
      ContinuousMap.toLp_injective μ ((inner_self_eq_zero.mp this).trans (map_zero u).symm)
    rw [← sub_eq_zero.mp hd]
    exact hg
  have key : ∀ i, ⟪u (χ i), u d⟫_ℂ = 0 := by
    intro i
    have hi x : starRingEnd ℂ (χ i x) = χ (-i) x := by
      rw [← Complex.inv_eq_conj (hn i x)]
      symm
      exact eq_inv_of_mul_eq_one_left (by
        rw [← ContinuousMap.mul_apply, ← hadd, neg_add_cancel, h0]
        rfl)
    have inner (v) : ⟪u (χ i), u v⟫_ℂ = ∫ x, v x * χ (-i) x ∂μ := by
      simpa only [hi] using ContinuousMap.inner_toLp μ (χ i) v
    have hχ (j) : ⟪u (χ i), u (χ j)⟫_ℂ = ∫ x, χ (j-i) x ∂μ := by
      rw [inner, sub_eq_add_neg, hadd]; rfl
    rw [show d = _ from rfl, map_sub, inner_sub_right, sub_eq_zero, map_smul,
      inner_smul_right, inner f, coeff]
    refine ((hg.mapL u).mapL (innerSL ℂ (u (χ i)))).unique ?_
    simp only [map_smul, innerSL_apply_apply, hχ, smul_eq_mul]
    rw [show (μ.real univ : ℂ) * c i = c i * ∫ x, χ (i-i) x ∂μ by simp [h0, mul_comm]]
    exact hasSum_single i (fun j h => by rw [orth _ (sub_ne_zero.mpr h), mul_zero])
  refine closure_minimal (t := {x | ⟪u x, u d⟫_ℂ = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) (span_dense χ h0 hadd hn hs d)
  intro x hx
  change ⟪u x, u d⟫_ℂ = 0
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact key i
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [map_smul, inner_smul_left, ha, mul_zero]

end Series

section Quotient

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] {H : AddSubgroup G}

private lemma lift_periodic (f : G → ℂ) (hf : Continuous f)
    (h : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    ∃ F : C(G ⧸ H, ℂ), ∀ x : G, F x = f x := by
  let F : G ⧸ H → ℂ := Quotient.lift f (by
    intro a b hab
    rw [← h ⟨-a+b, QuotientAddGroup.eq.mp (Quotient.sound hab)⟩ a]
    change f (-a+b+a) = _
    congr 1; abel)
  exact ⟨⟨F, (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr hf⟩, fun _ => rfl⟩

variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [Countable H]
  {μ : Measure G} [μ.IsAddHaarMeasure] {s : Set G}

private lemma quotient_pos [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hs : IsAddFundamentalDomain H s μ) :
    ((μ.restrict s).map (QuotientAddGroup.mk' H)).IsOpenPosMeasure := by
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  refine ⟨fun U ho hn => ?_⟩
  have op := ho.preimage hq.continuous
  rw [Measure.map_apply hq.continuous.measurable ho.measurableSet,
    Measure.restrict_apply op.measurableSet]
  intro hz
  apply (op.measure_pos μ (hn.preimage hq.surjective)).ne'
  refine hs.measure_zero_of_invariant _ (fun g => ?_) hz
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change q (-g.val + x) ∈ U ↔ q x ∈ U
  rw [map_add, map_neg, show q g.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr g.property,
    neg_zero, zero_add]

variable [CompactSpace (G ⧸ H)] {Γ : Type*} [AddCommGroup Γ]

lemma quotient_series (hs : IsAddFundamentalDomain H s μ) (hvol : μ s ≠ ⊤)
    (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i))
    (h0 : ∀ x, χ 0 x = 1)
    (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x)
    (hn : ∀ i x, ‖χ i x‖ = 1)
    (hper : ∀ i (g : H), χ i g = 1)
    (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H)
    (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1)
    (f : G → ℂ) (hf : Continuous f) (hp : ∀ (g : H) x, f (g +ᵥ x) = f x)
    (c : Γ → ℂ) (hsum : Summable c)
    (coeff : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = c i) :
    ∑' i, c i = (μ.real s : ℂ) * f 0 := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  let ν := (μ.restrict s).map q
  have hv : ν univ = μ s := by
    simp [ν, Measure.map_apply hq.continuous.measurable]
  have : IsFiniteMeasure ν := ⟨hv.trans_lt (lt_top_iff_ne_top.mpr hvol)⟩
  have : ν.IsOpenPosMeasure := quotient_pos hs
  have hi {u : G ⧸ H → ℂ} (hu : Continuous u) :
      ∫ x, u x ∂ν = ∫ x in s, u (x : G ⧸ H) ∂μ :=
    integral_map hq.continuous.measurable.aemeasurable hu.aestronglyMeasurable
  obtain ⟨F, hF⟩ := lift_periodic f hf hp
  have hp' (i) (g : H) (x) : χ i (g +ᵥ x) = χ i x := by
    change χ i (g.val + x) = _
    rw [AddChar.map_add_eq_mul, hper, one_mul]
  choose P hP using fun i => lift_periodic _ (hc i) (hp' i)
  have main : HasSum (fun i => c i • P i) ((ν.real univ : ℂ) • F) := by
    refine series ν P ?_ ?_ ?_ ?_ ?_ F c hsum ?_
    · ext ⟨x⟩; exact (hP 0 x).trans (h0 x)
    · intro i j; ext ⟨x⟩
      change P (i + j) (x : G ⧸ H) = P i (x : G ⧸ H) * P j (x : G ⧸ H)
      rw [hP, hP, hP, hadd]
    · rintro i ⟨x⟩
      exact (congrArg norm (hP i x)).trans (hn i x)
    · rintro ⟨x⟩ ⟨y⟩ hxy
      refine QuotientAddGroup.eq.mpr (hsep _ fun i => ?_)
      have eq := (hP i x).symm.trans ((hxy i).trans (hP i y))
      rw [AddChar.map_add_eq_mul, ← eq, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    · intro i hi0
      rw [hi (P i).continuous]
      simp_rw [hP]
      obtain ⟨x, hx⟩ := hne i hi0
      have he := (shift_add hs (χ i) (hp' i) x).2
      simp_rw [AddChar.map_add_eq_mul, integral_const_mul] at he
      by_contra h
      exact hx (mul_right_cancel₀ h (he.trans (one_mul _).symm))
    · intro i
      rw [hi (u := fun x => F x * P (-i) x) (F.continuous.mul (P _).continuous)]
      simp_rw [hF, hP]; apply coeff
  have eval := main.mapL (ContinuousMap.evalCLM ℂ ((0 : G) : G ⧸ H))
  change HasSum (fun i => c i * P i ↑(0 : G)) (↑(ν.real univ) * F ↑(0 : G)) at eval
  simpa only [hP, AddChar.map_zero_eq_one, mul_one, hF, Measure.real, hv] using eval.tsum_eq

end Quotient

end OAI.NumberTheory.Transcendence.Arith.Thesis

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Poisson.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Adelic Poisson summation
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

lemma global_fourier {f : Tests K} (hf : Test f) (x : Adele K) :
    Integrable (fun y => tensor f y * Adele.psi (-(x*y))) (Adele.dx K) ∧
    (∫ y, tensor f y * Adele.psi (-(x*y)) ∂Adele.dx K) = tensor (hat f) x := by
  let g : Tests K := fun v y => f v y * v.psi (-(x v * y))
  have he : (fun y => tensor f y * Adele.psi (-(x*y))) = tensor g := by
    funext y
    exact (finprod_mul_distrib (hf.finite y) (Adele.finite_psi (-(x*y)))).symm
  have hi v : Integrable (g v) v.dx := by
    refine (hf.each v).integrable.mono ?_ ?_
    · exact ((hf.each v).continuous.mul (by fun_prop)).aestronglyMeasurable
    · simp [g]
  obtain ⟨h,h',-⟩ := (Adele.projective K).integral_basic g hi (by
    filter_upwards [Place.eventually_dx_subring, hf.basic, x.eventually_mem,
      Place.eventually_not_isInf, Adele.eventually_psi] with v hv hb hx hv' hp
    refine ⟨v.isOpen_subring.measurableSet, hv, ?_⟩
    funext y
    by_cases hy : y ∈ v.subring
    · rw [indicator_of_mem hy]
      unfold g
      rw [hb, v.basic_eq_one _ ((v.mem_subring _).mp hy hv'),
        hp _ (neg_mem (mul_mem hx hy)), one_mul]
    have : ¬ ‖y‖ ≤ 1 := fun h => hy ((v.mem_subring _).mpr fun _ => h)
    simp [g, hb, Place.basic, this, indicator_of_notMem hy])
  rw [he]
  exact ⟨h, h'⟩

lemma psi_nondegenerate (a : K) (ha : a ≠ 0) :
    ∃ x, Adele.psi (algebraMap K (Adele K) a * x) ≠ 1 := by
  by_contra! h
  let v : InfinitePlace K := Classical.ofNonempty
  let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
  let x := Adele.single (.inf v) 1
  obtain ⟨z, hz⟩ := Adele.psi_separates x (by
    intro b
    simpa only [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] using
      h (algebraMap K (Adele K) a⁻¹ * x * algebraMap K (Adele K) b))
  have hv := congrArg (fun y : Adele K => y (.inf v)) hz
  have hw := congrArg (fun y : Adele K => y (.fin w)) hz
  simp [x, Adele.single_ne] at hw
  simp [x, hw] at hv

def traceSum (f : Tests K) : ℂ := ∑' x : K, tensor f (algebraMap K (Adele K) x)

set_option synthInstance.maxHeartbeats 80000 in
lemma traceSum_hat {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K))
    (hvol : Adele.dx K s ≠ ⊤) {f : Tests K} (hf : Test f) :
    traceSum (hat f) = ((Adele.dx K).real s : ℂ) * traceSum f := by
  let D := algebraMap K (Adele K)
  let χ (i : K) : AddChar (Adele K) ℂ :=
    { toFun := fun x => Adele.psi (D i * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  let P (y : Adele K) := ∑' x : K, tensor f (D x + y)
  have hp : P 0 = traceSum f := by simp [P, D, traceSum]
  rw [← hp]
  have := Adele.compact_quotient K
  have hχ (i : K) (x : Adele.principal K) : χ i x = 1 := by
    obtain ⟨_, a, rfl⟩ := x
    change Adele.psi (D i * D a) = _
    rw [← map_mul]
    exact Adele.psi_diag _
  refine quotient_series hs hvol χ (fun _ => Adele.continuous_psi.comp
    (continuous_const.mul continuous_id)) ?_ ?_ (fun _ _ => Adele.norm_psi _) hχ ?_
    psi_nondegenerate P hf.period_continuous ?_ _ hf.hat.summable ?_
  · intro x
    change Adele.psi (D 0 * x) = _
    simp
  · intro i j x
    change Adele.psi (D (i+j) * x) = _
    rw [map_add, add_mul, AddChar.map_add_eq_mul]; rfl
  · exact fun x hx => Adele.psi_separates x fun a => by rw [mul_comm]; exact hx a
  · rintro ⟨_, x, rfl⟩ y
    change P (D x + y) = _
    simp_rw [P, ← add_assoc, ← map_add]
    exact (Equiv.addRight x).tsum_eq (fun t => tensor f (D t + y))
  intro i
  let g (y) := tensor f y * χ (-i) y
  have he : g = (fun y => tensor f y * Adele.psi (-(D i * y))) := by
    funext y
    change _ * Adele.psi (D (-i) * y) = _
    rw [map_neg, neg_mul]
  have hi : Integrable g (Adele.dx K) := he.symm ▸ (global_fourier hf (D i)).1
  have eq : (fun y => P y * χ (-i) y) =
      fun y => ∑' x : K, g (Adele.principalEquiv K x +ᵥ y) := by
    funext y
    unfold P
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    change _ = tensor f (D x + y) * χ (-i) ((Adele.principalEquiv K x).val + y)
    rw [AddChar.map_add_eq_mul, hχ, one_mul]
  rw [eq, (unfold_periodize_add hs (Adele.principalEquiv K) hi).2.1, he]
  exact (global_fourier hf _).2

lemma traceSum_double_hat {f : Tests K} (hf : Test f) :
    traceSum (hat (hat f)) = traceSum f := by
  unfold traceSum
  simp_rw [tensor_hat_hat hf, ← map_neg]
  exact (Equiv.neg K).tsum_eq (fun x => tensor f (algebraMap _ _ x))

lemma poisson {f : Tests K} (hf : Test f) : traceSum f = traceSum (hat f) := by
  obtain ⟨s, hs, hv⟩ := Adele.exists_domain K
  have h2 := traceSum_hat hs hv hf.hat
  rw [traceSum_double_hat hf] at h2
  have r : 1 + ((Adele.dx K).real s : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + (Adele.dx K).real s by positivity).ne'
  apply mul_left_cancel₀ r
  rw [add_mul, add_mul, one_mul, one_mul, ← h2, ← traceSum_hat hs hv hf, add_comm]

lemma poisson_theta {f : Tests K} (hf : Test f) (t : Idele K) :
    theta f t = (Idele.moduleCharacter t : ℂ)⁻¹ * theta (hat f) t⁻¹ := by
  change traceSum (dilate f t) = _
  rw [poisson (hf.dilate t)]
  simp_rw [traceSum, tensor_hat_dilate hf, tsum_mul_left, theta]

end Thesis
end OAI.NumberTheory.Transcendence.Arith

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Mero.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Meromorphic identity principle

Convenience API for the complex plane.
* `mero_eq` propagate punctured identity
* `meroNF_ext` if functions in normal form
* `mero_extend` version on codiscrete filter
-/

section
open _root_.Filter _root_.Set
open scoped _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {f g : ℂ → ℂ} {x : ℂ}

lemma mero_eq_on {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[𝓝[≠] x] g)
    {y} (hy : y ∈ U) : f =ᶠ[𝓝[≠] y] g := by
  suffices e : meromorphicOrderAt (f-g) y = ⊤ by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp e
  by_contra n
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hc hy hx n
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using h))

lemma mero_eq (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g :=
  mero_eq_on isPreconnected_univ hf hg (mem_univ _) h (mem_univ _)

lemma mero_eval (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds

lemma meroNF_ext (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  funext y
  exact mero_eval (hf (mem_univ y)) (hg (mem_univ y))
    (mero_eq hf.meromorphicOn hg.meromorphicOn h y)

lemma mero_analytic (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
    (h : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ f x :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)

end OAI.NumberTheory.Transcendence.Arith.Thesis

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Functional.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

namespace Tate

open CFT Idele

def twist (f : Idele K → ℂ) (ψ : Hecke K) (s : ℂ) (t : Idele K) : ℂ :=
  f t * ψ.zetaTwist s t

def zeta (f : Idele K → ℂ) (ψ : Hecke K) (s : ℂ) : ℂ :=
  ∫ t, twist f ψ s t ∂classSlice K

structure Regular (f : Idele K → ℂ) : Prop where
  periodic : Periodic f
  int (ψ : Hecke K) {s : ℂ} : 1 < s.re → Integrable (twist f ψ s) (classSlice K)

/-- Transformation up to constant terms. -/
def Pair (f g : Idele K → ℂ) (u v : ℂ) : Prop :=
  ∀ t, f t + u = (moduleCharacter t : ℂ)⁻¹ * (g t⁻¹ + v)

variable {f g : Idele K → ℂ} {u v : ℂ} (ψ : Hecke K)

lemma Regular.periodic_twist (hf : Regular f) (s) : Periodic (twist f ψ s) := by
  intro t x
  simp [twist, hf.periodic t x]

lemma mc_ne (t : Idele K) : (moduleCharacter t : ℂ) ≠ 0 := by
  exact_mod_cast (moduleCharacter_pos t).ne'

lemma twist_invert (s) (t) :
    ψ⁻¹.zetaTwist (1-s) t⁻¹ = (moduleCharacter t : ℂ)⁻¹ * ψ.zetaTwist s t := by
  rw [map_inv, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply, Hecke.inv_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one]
  simp [div_eq_mul_inv]
  ring

lemma Pair.center_twist (hp : Pair f g 0 0) (s) :
    twist f ψ s = fun t => twist g ψ⁻¹ (1-s) t⁻¹ := by
  funext t
  have h := hp t
  simp only [add_zero] at h
  rw [twist, twist, twist_invert, h]
  ring

lemma Pair.center_integrable (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    Integrable (twist f ψ s) (classSlice K) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 |s.re|)
  have hr1 := (le_max_left ..).trans_lt hr
  have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right ..).trans_lt hr)
  have i₁ : Integrable (twist f ψ r) (classSlice K) := hf.int _ (by simpa)
  have i₂ : Integrable (twist f ψ (-r)) (classSlice K) := by
    rw [hp.center_twist, (hg.periodic_twist ψ⁻¹ _).invert.1]
    exact hg.int _ (by simp; linarith)
  refine (i₁.norm.add i₂.norm).mono' ?_ (.of_forall fun t => ?_)
  · have he : twist f ψ s =
        fun t => (twist f ψ r t * ψ.zetaTwist r t⁻¹) * ψ.zetaTwist s t := by
      funext t
      rw [twist, twist, mul_assoc (f t) _ (ψ.zetaTwist r t⁻¹),
        ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [he]
    exact (i₁.1.mul ((ψ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
      (ψ.continuous_zetaTwist _).aestronglyMeasurable
  simp only [twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
    Complex.ofReal_re, ← mul_add]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)

lemma Pair.center_analytic (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    AnalyticAt ℂ (zeta f ψ) s := by
  unfold zeta twist
  simp_rw [Hecke.zetaTwist_apply, ← mul_assoc]
  refine analyticAt_power_integral _ continuous_moduleCharacter.measurable moduleCharacter_pos
    (fun t => f t * (ψ t : ℂ)) (fun u => ?_) s
  simp_rw [mul_assoc]
  exact hp.center_integrable ψ hf hg u

def diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (t) := f t - k * f (a*t)

lemma Pair.diff (hp : Pair f g u v) (a : Idele K) (k : ℂ) :
    Pair (diff f a k) (diff g a⁻¹ (k / moduleCharacter a)) ((1-k)*u)
      ((1 - k/moduleCharacter a)*v) := by
  intro t
  have ha := hp (a*t)
  rw [map_mul, Complex.ofReal_mul, mul_inv, mul_inv] at ha
  unfold Tate.diff
  rw [div_eq_mul_inv]
  linear_combination hp t - k * ha

lemma twist_diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (s) :
    twist (diff f a k) ψ s =
      fun t => twist f ψ s t - (k * ψ.zetaTwist s a⁻¹) * twist f ψ s (a*t) := by
  funext t
  unfold twist diff
  rw [mul_mul_mul_comm k, ← map_mul, inv_mul_cancel_left]
  exact sub_mul ..

lemma Regular.diff (hf : Regular f) (a : Idele K) (k : ℂ) : Regular (diff f a k) where
  periodic t x := by
    unfold Tate.diff
    rw [← mul_assoc, hf.periodic, hf.periodic]
  int φ s hs := by
    rw [twist_diff]
    have hi := hf.int φ hs
    exact hi.sub ((((hf.periodic_twist φ s).shift a).1.mpr hi).const_mul _)

lemma Regular.zeta_diff (hf : Regular f) (a : Idele K) (k : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.diff f a k) ψ s = (1 - k * ψ.zetaTwist s a⁻¹) * zeta f ψ s := by
  have hp := (hf.periodic_twist ψ s).shift a
  have hi := hf.int ψ hs
  rw [zeta, twist_diff, integral_sub hi ((hp.1.mpr hi).const_mul _), integral_const_mul, hp.2,
    sub_mul, one_mul]
  rfl

def centered (f : Idele K → ℂ) (a : Idele K) :=
  diff (diff f a 1) a (moduleCharacter a)

lemma Regular.centered (hf : Regular f) (a : Idele K) : Regular (centered f a) :=
  (hf.diff _ _).diff _ _

lemma Pair.centered (hp : Pair f g u v) (a : Idele K) :
    Pair (centered f a) (centered g a⁻¹) 0 0 := by
  have h := (hp.diff a 1).diff a (moduleCharacter a)
  rw [div_self (mc_ne _), sub_self, zero_mul, zero_mul, mul_zero] at h
  convert! h using 1
  funext t
  unfold Tate.centered Tate.diff
  rw [map_inv, Complex.ofReal_inv, one_div]
  ring

lemma exists_exp (x : ℝ) :
    ∃ a, moduleCharacter a = Real.exp x ∧ ψ a = 1 := by
  let w : InfinitePlace K := Classical.ofNonempty
  let v := Place.inf w
  let y := Real.exp (x / v.deg / 2)
  let z : v.Completionˣ := Units.mk0 (algebraMap ℝ _ y) (by
    exact ((map_ne_zero _).mpr (Real.exp_pos _).ne'))
  refine ⟨single v (z ^ 2), ?_, ?_⟩
  · rw [moduleCharacter_single, Place.moduleCharacter_def, Units.val_pow_eq_pow_val, norm_pow]
    have : ‖z.val‖ = y :=
      (norm_algebraMap' _ _).trans (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    rw [this, show y = _ from rfl, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have : (v.deg : ℝ) ≠ 0 := by exact_mod_cast v.deg_pos.ne'
    congr 1
    push_cast
    field_simp
  · change ψ.component (Place.inf w) (z ^ 2) = _
    rw [Hecke.component_inf, ite_eq_left (Place.Infinity.sign_sq w _)]

variable (K) in
lemma exists_mc_ne : ∃ a : Idele K, moduleCharacter a ≠ 1 := by
  obtain ⟨a, ha, -⟩ := exists_exp (1 : Hecke K) 1
  exact ⟨a, by simp [ha]⟩

/-- Euler-like factor made by a difference operator. -/
def delta (a : Idele K) (s : ℂ) : ℂ :=
  1 - ψ.zetaTwist s a⁻¹

def denom (a : Idele K) (s : ℂ) : ℂ :=
  delta ψ a s * delta ψ a (s-1)

lemma exists_delta_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0) :
    ∃ a, moduleCharacter a ≠ 1 ∧ delta ψ a s ≠ 0 := by
  by_contra! h
  have hd a (ha : moduleCharacter a ≠ 1) : ψ.zetaTwist s a = 1 := by
    have he := h a ha
    rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    exact he
  have hall a : ψ.zetaTwist s a = 1 := by
    by_cases ha : moduleCharacter a = 1
    · obtain ⟨b, hb⟩ := exists_mc_ne K
      have e := hd (a*b) (by simpa [ha])
      simpa [hd b hb] using e
    exact hd a ha
  have eq : (fun x : ℝ => Complex.exp ((x : ℂ)*s)) = fun _ => 1 := by
    funext x
    obtain ⟨a, ha, he⟩ := exists_exp ψ x
    rw [← show Real.log (moduleCharacter a) = x by rw [ha, Real.log_exp]]
    simpa [Hecke.zetaTwist_apply, he, Complex.cpow_def_of_ne_zero (mc_ne a),
      ← Complex.ofReal_log (moduleCharacter_pos _).le] using hall a
  have der := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const s).cexp
  rw [eq] at der
  have : s = 0 := by simpa using der.unique (hasDerivAt_const _ _)
  subst s
  exact hs (Hecke.ext fun a => Subtype.ext (by
    simpa [Hecke.zetaTwist_apply] using hall a)) rfl

lemma delta_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s.re ≠ 0) : delta ψ a s ≠ 0 := by
  intro he
  rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
  have h := congrArg (fun z => Real.log ‖z‖) he
  rw [Hecke.norm_zetaTwist, Real.log_rpow (moduleCharacter_pos _), norm_one, Real.log_one] at h
  exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos _) ha) h

lemma denom_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : denom ψ a s ≠ 0 :=
  mul_ne_zero (delta_ne ψ ha (by linarith))
    (delta_ne ψ ha (by rw [Complex.sub_re, Complex.one_re]; linarith))

lemma exists_denom_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a, moduleCharacter a ≠ 1 ∧ denom ψ a s ≠ 0 := by
  by_cases h : s.re = 0
  · obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ s (fun he => (hs he).1)
    exact ⟨a, ha, mul_ne_zero hsa (delta_ne ψ ha (by simp [h]))⟩
  obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ (s-1) (fun he => sub_ne_zero.mpr (hs he).2)
  exact ⟨a, ha, mul_ne_zero (delta_ne ψ ha h) hsa⟩

lemma delta_analytic (a : Idele K) (s) : AnalyticAt ℂ (delta ψ a) s := by
  unfold delta
  simp_rw [Hecke.zetaTwist_apply, Complex.cpow_def_of_ne_zero (mc_ne _)]
  fun_prop

lemma denom_analytic (a : Idele K) (s) : AnalyticAt ℂ (denom ψ a) s :=
  (delta_analytic ..).mul ((delta_analytic ..).comp (analyticAt_id.sub analyticAt_const))

lemma delta_order {a : Idele K} (ha : moduleCharacter a ≠ 1) :
    meromorphicOrderAt (delta 1 a) 0 = 1 := by
  let z : ℂ := Real.log (moduleCharacter a⁻¹)
  have he : delta 1 a = fun s => 1 - Complex.exp (z*s) := by
    funext s
    simp only [delta, Hecke.zetaTwist_apply, Hecke.one_apply,
      Complex.cpow_def_of_ne_zero (mc_ne _), ← Complex.ofReal_log (moduleCharacter_pos _).le]
    change 1 - (1 : ℂ) * _ = _
    rw [one_mul]
  have hd : deriv (delta 1 a) 0 ≠ 0 := by
    rw [he, ((((hasDerivAt_id' _).const_mul z).cexp).const_sub 1).deriv]
    have h := Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos a⁻¹) (by rwa [map_inv, Ne, inv_eq_one])
    have hz : z ≠ 0 := by unfold z; exact_mod_cast h
    simpa
  rw [(delta_analytic ..).meromorphicOrderAt_eq,
    (delta_analytic ..).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [he]) hd]
  simp

lemma denom_order {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s = 0 ∨ s = 1) : meromorphicOrderAt (denom 1 a) s = 1 := by
  let D := delta 1 a
  have hr : AnalyticAt ℂ (fun t => t-1) s := by fun_prop
  have hh t : AnalyticAt ℂ D t := delta_analytic ..
  have ho : meromorphicOrderAt D 0 = 1 := delta_order ha
  have hn {t : ℂ} (h : t.re ≠ 0) : meromorphicOrderAt D t = 0 :=
    (hh t).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (delta_ne _ ha h)
  change meromorphicOrderAt (D * (D ∘ (fun t => t-1))) _ = _
  rw [meromorphicOrderAt_mul (hh s).meromorphicAt ((hh _).comp hr).meromorphicAt,
    meromorphicOrderAt_comp_of_deriv_ne_zero hr (by simp)]
  rcases hs with rfl|rfl
  · rw [ho, hn (by simp), add_zero]
  · rw [sub_self, ho, hn (by simp), zero_add]

lemma delta_shift (a : Idele K) (s) :
    delta ψ a (s-1) = 1 - moduleCharacter a * ψ.zetaTwist s a⁻¹ := by
  rw [delta, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one,
    map_inv moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
  ring

lemma Regular.zeta_centered (hf : Regular f) (a : Idele K) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.centered f a) ψ s = denom ψ a s * zeta f ψ s := by
  rw [Tate.centered, (hf.diff ..).zeta_diff _ _ _ hs, hf.zeta_diff _ _ _ hs, one_mul,
    denom, delta_shift, delta, ← mul_assoc, mul_comm (1 - (moduleCharacter a : ℂ) * _)]

def raw (f : Idele K → ℂ) (ψ : Hecke K) (a : Idele K) : ℂ → ℂ :=
  zeta (centered f a) ψ / denom ψ a

def completed (f : Idele K → ℂ) (ψ : Hecke K) : ℂ → ℂ :=
  toMeromorphicNFOn (raw f ψ (exists_mc_ne K).choose) univ

lemma completed_nf (f : Idele K → ℂ) (ψ : Hecke K) :
    MeromorphicNFOn (completed f ψ) univ :=
  meromorphicNFOn_toMeromorphicNFOn ..

lemma Regular.raw_eq (hf : Regular f) {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    raw f ψ a s = zeta f ψ s := by
  rw [raw, Pi.div_apply, hf.zeta_centered ψ a hs, mul_div_cancel_left₀ _ (denom_ne ψ ha hs)]

structure ZetaPair (f g : Idele K → ℂ) : Prop where
  left : Regular f
  right : Regular g
  pair : ∃ u v, Pair f g u v

namespace ZetaPair

lemma center_analytic (h : ZetaPair f g) (a : Idele K) (s) :
    AnalyticAt ℂ (zeta (centered f a) ψ) s := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact (hp.centered a).center_analytic ψ (h.left.centered _) (h.right.centered _) _

lemma raw_mero (h : ZetaPair f g) (a : Idele K) : MeromorphicOn (raw f ψ a) univ :=
  fun _ _ => (h.center_analytic ψ a _).meromorphicAt.div (denom_analytic ..).meromorphicAt

lemma completed_eq_raw (h : ZetaPair f g) {a : Idele K} (ha : moduleCharacter a ≠ 1) (s) :
    completed f ψ =ᶠ[𝓝[≠] s] raw f ψ a := by
  let b := (exists_mc_ne K).choose
  have hb : moduleCharacter b ≠ 1 := (exists_mc_ne K).choose_spec
  refine ((h.raw_mero ψ b).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)).trans
    (mero_eq (x := 2) (h.raw_mero ψ b) (h.raw_mero ψ a) ?_ s)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num)))] with t ht
  exact (h.left.raw_eq ψ hb ht).trans (h.left.raw_eq ψ ha ht).symm

lemma completed_eq (h : ZetaPair f g) {s : ℂ} (hs : 1 < s.re) :
    completed f ψ s = zeta f ψ s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hn : MeromorphicNFAt (raw f ψ a) s :=
    ((h.center_analytic ψ a s).div (denom_analytic ..) (denom_ne ψ ha hs)).meromorphicNFAt
  exact (mero_eval (completed_nf f ψ (mem_univ s)) hn
    (h.completed_eq_raw ψ ha s)).trans (h.left.raw_eq ψ ha hs)

lemma completed_analytic (h : ZetaPair f g) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (completed f ψ) s := by
  obtain ⟨a, ha, hn⟩ := exists_denom_ne ψ s hs
  exact mero_analytic (completed_nf f ψ (mem_univ _))
    ((h.center_analytic ψ a s).div (denom_analytic ..) hn) (h.completed_eq_raw ψ ha s)

lemma completed_order (h : ZetaPair f g) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (completed f 1) s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hc := h.center_analytic 1 a s
  rw [meromorphicOrderAt_congr (h.completed_eq_raw 1 ha s), raw,
    meromorphicOrderAt_div hc.meromorphicAt (denom_analytic ..).meromorphicAt,
    denom_order ha hs, sub_eq_add_neg]
  simpa using add_le_add_left hc.meromorphicOrderAt_nonneg (-1)

end ZetaPair
end Tate
end OAI.NumberTheory.Transcendence.Arith.Thesis

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Zeta.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Tate zeta for pure tensors
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

open CFT Idele

/-- Theta omitting the zero term. -/
def thetaStar (f : Tests K) : Idele K → ℂ :=
  periodize (fun t => tensor f (toAdele t))

lemma periodic_thetaStar (f : Tests K) : Periodic (thetaStar f) := by
  intro t x
  unfold thetaStar periodize
  simp_rw [mul_assoc, ← map_mul]
  exact (Equiv.mulLeft x).tsum_eq (fun y => tensor f (toAdele (t * diag y)))

variable {f : Tests K}

lemma Test.thetaStar_add (hf : Test f) (t : Idele K) :
    thetaStar f t + tensor f 0 = theta f t := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  rw [theta, hs.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq,
    map_zero, mul_zero, add_comm]
  · simp [thetaStar, periodize]
  intro x hx
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (ite_eq_left rfl)
  exact ⟨Units.mk0 x hx', rfl⟩

lemma Test.thetaStar_pair (hf : Test f) :
    Tate.Pair (thetaStar f) (thetaStar (Thesis.hat f)) (tensor f 0) (tensor (Thesis.hat f) 0) := by
  intro t
  rw [hf.thetaStar_add, hf.hat.thetaStar_add]
  exact poisson_theta hf t

variable (ψ : Hecke K)

lemma Test.unfolded (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Tate.twist (thetaStar f) ψ s) (classSlice K) ∧
    HasProd (fun v => ψ.localZeta v (f v) s) (Tate.zeta (thetaStar f) ψ s) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * ψ.localTwist v s x
  have he : Tate.twist (thetaStar f) ψ s = periodize (tensorMul g) := by
    have eq (t) : tensorMul g t = tensor f (toAdele t) * ψ.zetaTwist s t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (toAdele t)) (ψ.finite_localTwist ..)
    funext t
    unfold Tate.twist thetaStar periodize
    simp_rw [eq, map_mul (ψ.zetaTwist s), Hecke.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu x hx
    unfold g
    rw [hu x hx, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' := zero_lt_one.trans hs
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨(one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩), le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (projective K).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := periodize_unfold (f := tensorMul g) hi
  rw [Tate.zeta, he, he']
  exact ⟨hi', hp⟩

lemma Test.regular (hf : Test f) : Tate.Regular (thetaStar f) :=
  ⟨periodic_thetaStar _, fun _ _ hs => (hf.unfolded _ hs).1⟩

lemma Test.zetaPair (hf : Test f) : Tate.ZetaPair (thetaStar f) (thetaStar (Thesis.hat f)) :=
  ⟨hf.regular, hf.hat.regular, _, _, hf.thetaStar_pair⟩

/-- The meromorphic zeta integral. -/
def Z (f : Tests K) (ψ : Hecke K) : ℂ → ℂ :=
  Tate.completed (thetaStar f) ψ

lemma Z_nf (f : Tests K) (ψ : Hecke K) : MeromorphicNFOn (Z f ψ) univ :=
  Tate.completed_nf ..

lemma Test.Z_analytic (hf : Test f) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (Z f ψ) s :=
  hf.zetaPair.completed_analytic ψ s hs

lemma Test.Z_order (hf : Test f) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f 1) s :=
  hf.zetaPair.completed_order hs

lemma Test.Z_hasProd (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (Z f ψ s) := by
  rw [Z, hf.zetaPair.completed_eq ψ hs]
  exact (hf.unfolded ψ hs).2

end OAI.NumberTheory.Transcendence.Arith.Thesis

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Continuation.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-! # Continuation of Hecke L-functions
-/

noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis

variable (ψ : Hecke K)

private lemma euler_exists {s : ℂ} (hs : 1 < s.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fun w => (ψ.eulerDen w s)⁻¹) l := by
  let f (w : FinPlace K) := -((ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s))
  have hf : Summable (fun w => ‖f w‖) :=
    (FinPlace.summable_absNorm K hs).of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => by
      rw [show ‖f w‖ = _ from norm_neg _]
      apply norm_euler_term_le)
  have hm := multipliable_one_add_of_summable hf
  have hn := tprod_one_add_ne_zero_of_summable (fun w => ψ.den_ne w (by linarith : s.re ≠ 0)) hf
  refine ⟨_, inv_ne_zero hn, ?_⟩
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn

lemma IsL.canonical {ψ : Hecke K} {S} {f} (hf : ψ.IsL S f) : ψ.L S = f := by
  have he : ∃ g, ψ.IsL S g := ⟨f,hf⟩
  rw [L, dite_eq_left he]
  refine meroNF_ext (x := 2) he.choose_spec.nf hf.nf ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
  exact (he.choose_spec.euler s hs).unique (hf.euler s hs)

private lemma isL_empty_and_eq :
    ψ.IsL ∅ (ψ.L ∅) ∧
    ∀ s, ψ.L ∅ =ᶠ[𝓝[≠] s] ψ.invArch * Z ψ.standard ψ := by
  let f := ψ.invArch * Z ψ.standard ψ
  let g := toMeromorphicNFOn f univ
  have hf : MeromorphicOn f univ :=
    fun s hs => (ψ.analyticAt_invArch s).meromorphicAt.mul
      ((Z_nf ..) hs).meromorphicAt
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..
  have he (s) : g =ᶠ[𝓝[≠] s] f :=
    hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)
  have hL : ψ.IsL ∅ g := by
    refine ⟨hg,fun s hs => ?_⟩
    have hs' := zero_lt_one.trans hs
    have hf' : MeromorphicNFAt f s := (meromorphicNFAt_mul_iff_right
      (ψ.analyticAt_invArch s) (ψ.invArch_ne hs')).mpr (Z_nf _ ψ (mem_univ s))
    obtain ⟨l,-,hl⟩ := ψ.euler_exists hs
    have e : f s = l := ψ.standard_product hs' hl (ψ.test_standard.Z_hasProd ψ hs)
    rw [mero_eval (hg (mem_univ s)) hf' (he s), e]
    simpa using hl
  rw [hL.canonical]
  exact ⟨hL,he⟩

lemma L_empty_order (s) :
    meromorphicOrderAt (ψ.L ∅) s =
      meromorphicOrderAt ψ.invArch s + meromorphicOrderAt (Z ψ.standard ψ) s :=
  (meromorphicOrderAt_congr (ψ.isL_empty_and_eq.2 s)).trans
    (meromorphicOrderAt_mul (ψ.analyticAt_invArch s).meromorphicAt
      (Z_nf _ ψ (mem_univ s)).meromorphicAt)

lemma wtInt_step {k : ℤ} {a : WithTop ℤ} (h : k < a) : ((k + 1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (Int.add_one_le_iff.mpr (WithTop.coe_lt_coe.mp h))

private lemma L_empty_analytic (s : ℂ) (h : ψ = 1 → s ≠ 1) :
    AnalyticAt ℂ (ψ.L ∅) s := by
  apply (ψ.isL_empty_and_eq.1.nf (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [L_empty_order]
  have ha := ψ.analyticAt_invArch s
  by_cases he : ψ = 1 ∧ s = 0
  · obtain ⟨rfl,rfl⟩ := he
    have hn := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr
      (not_not.mpr invArch_one_zero)
    have hpos := wtInt_step (k := 0) (ha.meromorphicOrderAt_nonneg.lt_of_ne (Ne.symm hn))
    exact le_trans (by norm_num) (add_le_add hpos ((1 : Hecke K).test_standard.Z_order (.inl rfl)))
  exact add_nonneg ha.meromorphicOrderAt_nonneg (ψ.test_standard.Z_analytic ψ s
    (by grind)).meromorphicOrderAt_nonneg

variable (S : Finset (FinPlace K))

private def cut : ℂ → ℂ :=
  fun s => ∏ v ∈ S, ψ.eulerDen v s

private lemma cut_analytic (s) : AnalyticAt ℂ (ψ.cut S) s :=
  Finset.analyticAt_fun_prod _ (fun v _ => ψ.analyticAt_eulerDen v s)

private lemma cut_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.cut S s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => ψ.den_ne v hs

private lemma isL_cut : ψ.IsL S (ψ.L ∅ * ψ.cut S) where
  nf := by
    intro s hs
    by_cases h : s = 1
    · exact (meromorphicNFAt_mul_iff_left (ψ.cut_analytic S s)
        (ψ.cut_ne S (by simp [h]))).mpr (ψ.isL_empty_and_eq.1.nf hs)
    exact ((ψ.L_empty_analytic s (fun _ => h)).mul (ψ.cut_analytic S s)).meromorphicNFAt
  euler s hs := by
    have hc : HasProd (fun v => if v ∈ S then ψ.eulerDen v s else 1) (ψ.cut S s) := by
      have e : ψ.cut S s = ∏ v ∈ S, if v ∈ S then ψ.eulerDen v s else 1 :=
        Finset.prod_congr rfl (fun v hv => (ite_eq_left hv).symm)
      rw [e]
      exact hasProd_prod_of_ne_finset_one (fun v hv => ite_eq_right hv)
    convert! (ψ.isL_empty_and_eq.1.euler s hs).mul hc using 1
    funext v
    simp only [Finset.notMem_empty, ↓reduceIte]
    split
    · exact (inv_mul_cancel₀ (ψ.den_ne v (by linarith))).symm
    · rw [mul_one]

lemma isL_proof : ψ.IsL S (ψ.L S) :=
  (ψ.isL_cut S).canonical.symm ▸ ψ.isL_cut S

lemma L_excise_proof (s : ℂ) :
    ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  congrFun (ψ.isL_cut S).canonical s

lemma L_analytic_proof (s : ℂ) (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s := by
  rw [(ψ.isL_cut S).canonical]
  exact (ψ.L_empty_analytic s h).mul (ψ.cut_analytic S s)

lemma L_ne_proof (s : ℂ) (hs : 1 < s.re) : ψ.L S s ≠ 0 := by
  obtain ⟨l,hn,hl⟩ := ψ.euler_exists hs
  have he := (ψ.isL_empty_and_eq.1.euler s hs).unique (by simpa using hl)
  rw [L_excise_proof, he]
  exact mul_ne_zero hn (ψ.cut_ne S (by linarith))

lemma L_ord_one_eq_empty :
    meromorphicOrderAt (ψ.L S) 1 = meromorphicOrderAt (ψ.L ∅) 1 := by
  have ha := ψ.cut_analytic S 1
  rw [(ψ.isL_cut S).canonical, meromorphicOrderAt_mul
    ((ψ.isL_proof ∅).nf (mem_univ 1)).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (ψ.cut_ne S (by simp)), add_zero]

lemma L_ord_one_lower :
    (if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0) ≤ meromorphicOrderAt (ψ.L S) 1 := by
  split
  · next h =>
    rw [L_ord_one_eq_empty,L_empty_order,h]
    exact le_add_of_nonneg_of_le ((1 : Hecke K).analyticAt_invArch 1).meromorphicOrderAt_nonneg
      ((1 : Hecke K).test_standard.Z_order (.inr rfl))
  · next h => exact (ψ.L_analytic_proof S 1 (by simp [h])).meromorphicOrderAt_nonneg

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

/-! ### Upstream module `OAI/NumberTheory/Transcendence/Arith/Thesis/Nonvanishing.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
noncomputable section

open _root_.Filter _root_.MeasureTheory _root_.Set NumberField
open scoped Classical _root_.Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis Landau
open scoped ComplexOrder

open _root_.Polynomial in
private lemma prod_root {z : ℂ} (hz : 0 < orderOf z) (m : ℕ) (y : ℂ) :
    ∏ i ∈ Finset.range (orderOf z * m), (1 - z ^ i * y) = (1 - y ^ orderOf z) ^ m := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod (α := y) (IsPrimitiveRoot.orderOf z) hz rfl)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,one_pow] at h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    simp_rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    rw [← h]

private lemma cone_prod_roots {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1)
    {f : Ray → ℂ} (hf : f ∈ ringCone) (h : ∀ x, ‖f x‖ < 1) :
    (fun x => ∏ i ∈ Finset.range n, (1 - z ^ i * f x)⁻¹) ∈ ringCone := by
  obtain ⟨m,rfl⟩ := orderOf_dvd_of_pow_eq_one hz
  have hd := Nat.pos_of_mul_pos_right hn
  simp_rw [Finset.prod_inv_distrib, prod_root hd, ← inv_pow]
  exact ringCone.pow_mem (Landau.geometric (ringCone.pow_mem hf _) (fun x => by
    rw [Pi.pow_apply, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (h x) hd.ne')) m

variable (ψ : Hecke K) (S : Finset (FinPlace K))

private lemma local_cone {v} (hv : ψ.Unramified v) :
    (fun x : Ray => ∏ i ∈ Finset.range (orderOf ψ), ((ψ ^ i).eulerDen v x)⁻¹) ∈ ringCone := by
  have hz : (ψ.euler v : ℂ) ^ orderOf ψ = 1 := by
    have h := hv.euler_pow (orderOf ψ)
    rw [pow_orderOf_eq_one, euler_one] at h
    exact_mod_cast h.symm
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  simp_rw [eulerDen, hv.euler_pow, IntermediateField.coe_pow]
  refine cone_prod_roots ψ.orderOf_pos hz (f := fun x => _ ^ (-(x:ℂ))) ?_ ?_
  · change _ ∈ cone
    convert term_mem zero_le_one hq.le using 1
    funext x
    rw [term, one_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  · intro x
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos (zero_lt_one.trans x.2))

private def cycleL : ℂ → ℂ :=
  ∏ i ∈ Finset.range (orderOf ψ), (ψ ^ i).L S

private lemma cycle_cone (hS : ∀ v ∉ S, ψ.Unramified v) :
    (fun x : Ray => ψ.cycleL S x) ∈ ringCone := by
  let f (v : FinPlace K) (x : Ray) :=
    ∏ i ∈ Finset.range (orderOf ψ), if v ∈ S then 1 else ((ψ ^ i).eulerDen v x)⁻¹
  refine Landau.limit (l := atTop) (F := fun T => ∏ v ∈ T, f v) ?_ ?_
  · intro x
    simp only [Finset.prod_apply, f, cycleL]
    simp_rw [Finset.prod_comm (t := Finset.range (orderOf ψ))]
    exact tendsto_finsetProd _ (fun i _ =>
      ((ψ ^ i).isL_proof S).euler x (by simpa using (show 1 < (x:ℝ) from x.2)))
  · refine Eventually.of_forall fun T => ringCone.prod_mem fun v _ => ?_
    unfold f
    by_cases hv : v ∈ S
    · simpa only [ite_eq_left hv, Finset.prod_const_one] using! ringCone.one_mem
    · simp only [ite_eq_right hv]
      exact ψ.local_cone (hS v hv)

private lemma cycle_order (hS : ∀ v ∉ S, ψ.Unramified v) (hne : S.Nonempty) :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  have hm (s) : ∀ i ∈ Finset.range (orderOf ψ), MeromorphicAt ((ψ ^ i).L S) s :=
    fun i _ => (((ψ ^ i).isL_proof S).nf (mem_univ s)).meromorphicAt
  rw [← meromorphicOrderAt_prod (hm 1)]
  change meromorphicOrderAt (ψ.cycleL S) 1 < 0
  by_contra! h
  have ha {s} (hs : s ≠ 1) : AnalyticAt ℂ (ψ.cycleL S) s :=
    Finset.analyticAt_prod _ (fun _ _ => L_analytic_proof _ _ _ (fun _ => hs))
  let F := toMeromorphicNFOn (ψ.cycleL S) univ
  have hn : MeromorphicNFOn F univ := meromorphicNFOn_toMeromorphicNFOn ..
  have hg (s) : F =ᶠ[𝓝[≠] s] ψ.cycleL S :=
    MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (fun t _ => MeromorphicAt.prod (hm t)) (mem_univ _)
  have he {s} (hs : s ≠ 1) : F s = ψ.cycleL S s :=
    mero_eval (hn (mem_univ s)) (ha hs).meromorphicNFAt (hg s)
  have hd : Differentiable ℂ F := by
    intro s
    apply AnalyticAt.differentiableAt
    apply (hn (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_congr (hg s)]
    by_cases hs : s = 1
    · rwa [hs]
    exact (ha hs).meromorphicOrderAt_nonneg
  have hc : (fun x : Ray => F x) ∈ ringCone := by
    convert ψ.cycle_cone S hS using 1
    funext x
    exact he (by exact_mod_cast (show 1 < (x:ℝ) from x.2).ne')
  have h2 : F 2 ≠ 0 := by
    rw [he (by norm_num), cycleL, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => L_ne_proof _ _ _ (by norm_num)
  apply Landau.zero_ne hc hd h2
  rw [he zero_ne_one, cycleL, Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr ψ.orderOf_pos)
  rw [pow_zero, L_excise_proof]
  obtain ⟨v,hv⟩ := hne
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hv (by simp [eulerDen_zero]))

private lemma cycle_neg :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  obtain ⟨T,hT⟩ := outside_finset ψ.eventually_unramified
  let v := (Classical.arbitrary (PPlace K 2)).val
  have h := ψ.cycle_order (insert v T) (fun w hw => hT w
    (fun hw' => hw (Finset.mem_insert_of_mem hw'))) ⟨v,Finset.mem_insert_self ..⟩
  simp_rw [L_ord_one_eq_empty _ (insert v T)] at h
  simp_rw [L_ord_one_eq_empty _ S]
  exact h

lemma L_order_proof :
    meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  refine (L_ord_one_lower ψ S).eq_of_not_lt' ?_
  have h := ψ.cycle_neg S
  split
  · next he =>
    subst ψ
    simp at h
    intro hn
    exact h.not_ge (by simpa using wtInt_step hn)
  · next he =>
    intro hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr ψ.orderOf_pos),pow_zero] at h
    have hm : 1 < orderOf ψ := lt_of_le_of_ne ψ.orderOf_pos (Ne.symm
      (orderOf_eq_one_iff.not.mpr he))
    refine h.not_ge (le_trans ?_ (add_le_add (L_ord_one_lower 1 S)
      (Finset.single_le_sum ?_ (Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_range.mpr hm⟩))))
    · rw [ite_eq_left rfl,pow_one]
      exact le_trans (by norm_num) (add_le_add le_rfl (wtInt_step (k := 0) hn))
    · intro i hi
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      have hpow := pow_ne_one_of_lt_orderOf hne (Finset.mem_range.mp hmem)
      simpa only [ite_eq_right hpow] using L_ord_one_lower (ψ ^ i) S

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

/-! ### Upstream module `JSP000898/HeckeDivergence.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Hecke Divergence and Elementary Chebyshev Exclusion Bounds

This module proves:
1. `not_summable_degOne_euler_ne_one`: For any number field `K` and any non-trivial finite-order
   Hecke character `ψ : CFT.Hecke K`, the harmonic sum of `N(v)⁻¹` over unramified degree-1
   finite places `v` with `ψ.euler v ≠ 1` diverges.
2. `card_sqf_smooth_le`: A Chebyshev upper bound on squarefree `P`-smooth integers up to `X`.
3. `excluded_sqf_smooth_little_o`: For a prime set `P` with harmonic sum
   `≤ (1/2) log(log X) + C`, any divergent subset `E ⊆ P`, and any `M : ℕ`, the count of
   squarefree `P`-smooth integers `n ≤ X` with fewer than `M` prime factors in `E` is
   `o(X / √(log X))`.
-/

namespace JSP000898

open _root_.Filter _root_.Set NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical _root_.Topology

/-! ### Part 1: Divergence of degree-1 places where `ψ.euler v ≠ 1` -/

section HeckeDivergence

variable {K : Type*} [Field K] [NumberField K]

/-- Higher-degree finite places (those whose ideal norm is not prime) have summable `N(v)⁻¹`. -/
private lemma summable_nonPrime_absNorm_inv (K : Type*) [Field K] [NumberField K] :
    Summable (fun v : FinPlace K =>
      if ¬ (v.asIdeal.absNorm).Prime then (v.asIdeal.absNorm : ℝ)⁻¹ else 0) := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left
    (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (c := ∑' n : ℕ, (Module.finrank ℚ K : ℝ) * (n : ℝ) ^ (-2 : ℝ))
    (fun v => by split_ifs <;> positivity) fun S => ?_
  let S' := S.filter (fun v => ¬ (v.asIdeal.absNorm).Prime)
  have hsum_eq :
      ∑ v ∈ S, (if ¬ (v.asIdeal.absNorm).Prime then (v.asIdeal.absNorm : ℝ)⁻¹ else 0) =
        ∑ v ∈ S', (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  refine le_trans ?_ (h.sum_le_tsum (S'.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S'.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-2 : ℝ)) ?_) ?_
  · intro v hv
    have hvS' : v ∈ S' := (Finset.mem_filter.mp hv).1
    have hvp : p v = p w := (Finset.mem_filter.mp hv).2
    have hnotp : ¬ (v.asIdeal.absNorm).Prime := (Finset.mem_filter.mp hvS').2
    have hf_ge2 : 2 ≤ v.f := by
      have hfpos := v.f_pos
      by_contra hlt
      push Not at hlt
      have hf1 : v.f = 1 := by omega
      apply hnotp
      rw [v.absNorm_eq, hf1, pow_one]
      exact v.resPrime.property
    have hpow : (p w) ^ 2 ≤ v.asIdeal.absNorm := by
      rw [← hvp, v.absNorm_eq]
      exact Nat.pow_le_pow_right v.resPrime.property.pos hf_ge2
    have hpw_pos : (0 : ℝ) < (p w : ℝ) := Nat.cast_pos.mpr w.resPrime.property.pos
    have hcast : ((p w : ℝ) ^ (2 : ℕ)) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast hpow
    have hinv : (v.asIdeal.absNorm : ℝ)⁻¹ ≤ ((p w : ℝ) ^ (2 : ℕ))⁻¹ :=
      inv_anti₀ (pow_pos hpw_pos 2) hcast
    simpa [Real.rpow_neg hpw_pos.le, Real.rpow_two] using hinv
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    exact (Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
      (card_pPlaces_le K (p w))

/-- Elementary factor inequality: for `0 ≤ u ≤ 1/2`, `(1 + u) / (1 - u) ≤ exp (4 * u)`. -/
private lemma one_add_div_one_sub_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    (1 + u) / (1 - u) ≤ Real.exp (4 * u) := by
  have h1u : 0 < 1 - u := by linarith
  have hstep : (1 + u) / (1 - u) ≤ 1 + 4 * u := by
    rw [div_le_iff₀ h1u]
    nlinarith
  exact hstep.trans (by linarith [Real.add_one_le_exp (4 * u)])

/-- Local Euler-quotient norm bound at a finite place `v` for real `σ > 1`. -/
private lemma norm_euler_quot_le (ψ : CFT.Hecke K) (v : FinPlace K) {σ : ℝ} (hσ : 1 < σ) :
    ‖((1 : CFT.Hecke K).eulerDen v (σ : ℂ))⁻¹ / (ψ.eulerDen v (σ : ℂ))⁻¹‖ ≤
      Real.exp (4 * (v.asIdeal.absNorm : ℝ)⁻¹) := by
  rw [inv_div_inv]
  have hq_nat : 2 ≤ v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
  have hq : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast hq_nat
  have hq_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
  have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
  have hq_inv_le : (v.asIdeal.absNorm : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hq_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hrpow_le : (v.asIdeal.absNorm : ℝ) ^ (-σ) ≤ (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  have hnum : ‖ψ.eulerDen v (σ : ℂ)‖ ≤ 1 + (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [CFT.Hecke.eulerDen]
    have hle := ψ.norm_euler_term_le v (σ : ℂ)
    simp only [Complex.ofReal_re] at hle
    calc
      ‖(1 : ℂ) - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖(ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ))‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (v.asIdeal.absNorm : ℝ) ^ (-σ) := by rw [norm_one]; linarith
      _ ≤ 1 + (v.asIdeal.absNorm : ℝ)⁻¹ := by linarith
  have hden : 1 - (v.asIdeal.absNorm : ℝ)⁻¹ ≤ ‖(1 : CFT.Hecke K).eulerDen v (σ : ℂ)‖ := by
    rw [CFT.Hecke.eulerDen]
    have hle := (1 : CFT.Hecke K).norm_euler_term_le v (σ : ℂ)
    simp only [Complex.ofReal_re] at hle
    have hrev := norm_sub_norm_le (1 : ℂ)
      (((1 : CFT.Hecke K).euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ)))
    rw [norm_one] at hrev
    linarith
  have hden_pos : 0 < 1 - (v.asIdeal.absNorm : ℝ)⁻¹ := by linarith
  rw [norm_div]
  calc
    ‖ψ.eulerDen v (σ : ℂ)‖ / ‖(1 : CFT.Hecke K).eulerDen v (σ : ℂ)‖
        ≤ (1 + (v.asIdeal.absNorm : ℝ)⁻¹) / (1 - (v.asIdeal.absNorm : ℝ)⁻¹) :=
      div_le_div₀ (by positivity) hnum hden_pos hden
    _ ≤ Real.exp (4 * (v.asIdeal.absNorm : ℝ)⁻¹) :=
      one_add_div_one_sub_le_exp (by positivity) hq_inv_le

/-- The quotient `‖L(σ, 1; S) / L(σ, ψ; S)‖` blows up to `+∞` as `σ → 1⁺` when `ψ ≠ 1`. -/
private lemma tendsto_norm_L_one_div_L_atTop
    (ψ : CFT.Hecke K) (hψ : ψ ≠ 1) (S : Finset (FinPlace K)) :
    Tendsto (fun σ : ℝ => ‖(1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ)‖)
      (𝓝[>] (1 : ℝ)) atTop := by
  have h1_mero : MeromorphicAt ((1 : CFT.Hecke K).L S) 1 :=
    (((1 : CFT.Hecke K).isL_proof S).nf (mem_univ 1)).meromorphicAt
  have h1_ord : meromorphicOrderAt ((1 : CFT.Hecke K).L S) 1 = (-1 : ℤ) := by
    simpa using CFT.Hecke.L_order_proof (1 : CFT.Hecke K) S
  obtain ⟨g, hg_ana, hg1_ne, h1_eq⟩ := (meromorphicOrderAt_eq_int_iff h1_mero).mp h1_ord
  have hofReal_nhdsNE : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact Complex.ofReal_ne_one.mpr (ne_of_gt hσ)
  have hofReal_nhds : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hψ_ana : AnalyticAt ℂ (ψ.L S) 1 :=
    CFT.Hecke.L_analytic_proof ψ S 1 (fun h => (hψ h).elim)
  have hψ_ord : meromorphicOrderAt (ψ.L S) 1 = 0 := by
    simpa [hψ] using CFT.Hecke.L_order_proof ψ S
  have hψ1_ne : ψ.L S 1 ≠ 0 :=
    hψ_ana.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hψ_ord
  have hnorm_g : Tendsto (fun σ : ℝ => ‖g (σ : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 ‖g 1‖) :=
    (continuous_norm.tendsto _).comp (hg_ana.continuousAt.tendsto.comp hofReal_nhds)
  have hnorm_ψ : Tendsto (fun σ : ℝ => ‖ψ.L S (σ : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 ‖ψ.L S 1‖) :=
    (continuous_norm.tendsto _).comp (hψ_ana.continuousAt.tendsto.comp hofReal_nhds)
  have hratio : Tendsto (fun σ : ℝ => ‖g (σ : ℂ)‖ / ‖ψ.L S (σ : ℂ)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 (‖g 1‖ / ‖ψ.L S 1‖)) :=
    hnorm_g.div hnorm_ψ (norm_ne_zero_iff.mpr hψ1_ne)
  have hinv_top : Tendsto (fun σ : ℝ => (σ - 1)⁻¹) (𝓝[>] (1 : ℝ)) atTop := by
    have hsub : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Tendsto (fun σ : ℝ => σ - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1 : ℝ)) :=
          (continuous_sub_right (1 : ℝ)).tendsto 1
        simpa using hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact sub_pos.mpr (Set.mem_Ioi.mp hσ)
    exact tendsto_inv_nhdsGT_zero.comp hsub
  have hprod_top :
      Tendsto (fun σ : ℝ => (σ - 1)⁻¹ * (‖g (σ : ℂ)‖ / ‖ψ.L S (σ : ℂ)‖))
        (𝓝[>] (1 : ℝ)) atTop :=
    Filter.Tendsto.atTop_mul_pos
      (div_pos (norm_pos_iff.mpr hg1_ne) (norm_pos_iff.mpr hψ1_ne)) hinv_top hratio
  refine hprod_top.congr' ?_
  filter_upwards [hofReal_nhdsNE.eventually h1_eq, self_mem_nhdsWithin] with σ hσeq hσgt
  have h1val : (1 : CFT.Hecke K).L S (σ : ℂ) = ((σ : ℂ) - 1)⁻¹ * g (σ : ℂ) := by
    simpa [zpow_neg_one, smul_eq_mul] using hσeq
  rw [h1val, norm_div, norm_mul, norm_inv]
  have hsub_norm : ‖(σ : ℂ) - 1‖ = σ - 1 := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hσgt)]
  rw [hsub_norm, mul_div_assoc]

/-- Pillar 2a (from Tate's Thesis): For any number field `K` and any non-trivial finite-order
Hecke character `ψ : CFT.Hecke K`, the sum of `N(v)⁻¹` over unramified degree-1 finite places `v`
(meaning `v.asIdeal.absNorm` is prime) with `ψ.euler v ≠ 1` diverges. -/
theorem not_summable_degOne_euler_ne_one
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (hψ : ψ ≠ 1) :
    ¬ Summable (fun v : {v : FinPlace K //
      ψ.Unramified v ∧ ψ.euler v ≠ 1 ∧ (v.asIdeal.absNorm).Prime} =>
        (v.1.asIdeal.absNorm : ℝ)⁻¹) := by
  intro hsum
  have hfin_ram : {v : FinPlace K | ¬ ψ.Unramified v}.Finite :=
    Filter.eventually_cofinite.mp ψ.eventually_unramified
  let S : Finset (FinPlace K) := hfin_ram.toFinset
  have hS : ∀ v ∉ S, ψ.Unramified v := by
    intro v hv
    by_contra hnr
    exact hv (hfin_ram.mem_toFinset.mpr hnr)
  let D : Set (FinPlace K) :=
    {v : FinPlace K | ψ.Unramified v ∧ ψ.euler v ≠ 1 ∧ (v.asIdeal.absNorm).Prime}
  have hD_ind : Summable (fun v : FinPlace K =>
      if v ∈ D then (v.asIdeal.absNorm : ℝ)⁻¹ else 0) := by
    have h1 := (summable_subtype_iff_indicator (s := D)
      (f := fun v : FinPlace K => (v.asIdeal.absNorm : ℝ)⁻¹)).mp hsum
    convert h1 using 1
    funext v
    simp [Set.indicator_apply]
  have hhigh := summable_nonPrime_absNorm_inv K
  let a : FinPlace K → ℝ := fun v =>
    if v ∉ S ∧ ψ.euler v ≠ 1 then (v.asIdeal.absNorm : ℝ)⁻¹ else 0
  have ha_nonneg : ∀ v, 0 ≤ a v := fun v => by dsimp [a]; split_ifs <;> positivity
  have ha_sum : Summable a := by
    refine (hD_ind.add hhigh).of_nonneg_of_le ha_nonneg fun v => ?_
    dsimp [a]
    by_cases hbad : v ∉ S ∧ ψ.euler v ≠ 1
    · rw [ite_eq_left hbad]
      have hunram : ψ.Unramified v := hS v hbad.1
      by_cases hp : (v.asIdeal.absNorm).Prime
      · have hvD : v ∈ D := ⟨hunram, hbad.2, hp⟩
        simp [hvD, hp]
      · have hnotD : v ∉ D := fun h => hp h.2.2
        simp [hnotD, hp]
    · rw [ite_eq_right hbad]
      positivity
  let B : ℝ := ∑' v : FinPlace K, a v
  have hbound : ∀ σ : ℝ, 1 < σ →
      ‖(1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ)‖ ≤ Real.exp (4 * B) := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    let F1 : FinPlace K → ℂ := fun v =>
      if v ∈ S then 1 else ((1 : CFT.Hecke K).eulerDen v (σ : ℂ))⁻¹
    let Fψ : FinPlace K → ℂ := fun v =>
      if v ∈ S then 1 else (ψ.eulerDen v (σ : ℂ))⁻¹
    have hL1 : Tendsto (fun T : Finset (FinPlace K) => ∏ v ∈ T, F1 v)
        atTop (𝓝 ((1 : CFT.Hecke K).L S (σ : ℂ))) :=
      ((1 : CFT.Hecke K).isL_proof S).euler (σ : ℂ) hre
    have hLψ : Tendsto (fun T : Finset (FinPlace K) => ∏ v ∈ T, Fψ v)
        atTop (𝓝 (ψ.L S (σ : ℂ))) :=
      (ψ.isL_proof S).euler (σ : ℂ) hre
    have hLψ_ne : ψ.L S (σ : ℂ) ≠ 0 := ψ.L_ne_proof S (σ : ℂ) hre
    have hdiv : Tendsto
        (fun T : Finset (FinPlace K) => ∏ v ∈ T, (F1 v / Fψ v))
        atTop (𝓝 ((1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ))) :=
      (Tendsto.div hL1 hLψ hLψ_ne).congr fun T => by
        change (∏ v ∈ T, F1 v) / (∏ v ∈ T, Fψ v) = ∏ v ∈ T, (F1 v / Fψ v)
        exact (Finset.prod_div_distrib F1 Fψ).symm
    have hnorm : Tendsto
        (fun T : Finset (FinPlace K) => ∏ v ∈ T, ‖F1 v / Fψ v‖)
        atTop (𝓝 ‖(1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ)‖) := by
      have h := (continuous_norm.tendsto _).comp hdiv
      simpa only [Function.comp_def, norm_prod] using h
    refine le_of_tendsto hnorm (Eventually.of_forall fun T => ?_)
    calc
      ∏ v ∈ T, ‖F1 v / Fψ v‖
          ≤ ∏ v ∈ T, Real.exp (4 * a v) := by
        refine Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => ?_
        by_cases hvS : v ∈ S
        · simp [F1, Fψ, hvS, a]
        · dsimp only [F1, Fψ]
          rw [ite_eq_right hvS, ite_eq_right hvS]
          by_cases he : ψ.euler v = 1
          · have hden_eq : ψ.eulerDen v (σ : ℂ) = (1 : CFT.Hecke K).eulerDen v (σ : ℂ) := by
              simp [CFT.Hecke.eulerDen, he, CFT.Hecke.euler_one]
            have hne : ((1 : CFT.Hecke K).eulerDen v (σ : ℂ))⁻¹ ≠ 0 :=
              inv_ne_zero ((1 : CFT.Hecke K).den_ne v (by simpa using (zero_lt_one.trans hσ).ne'))
            rw [hden_eq, div_self hne, norm_one]
            exact Real.one_le_exp (mul_nonneg (by norm_num) (ha_nonneg v))
          · have hbad : v ∉ S ∧ ψ.euler v ≠ 1 := ⟨hvS, he⟩
            simpa [a, hbad] using norm_euler_quot_le ψ v hσ
      _ = Real.exp (4 * ∑ v ∈ T, a v) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (4 * B) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact ha_sum.sum_le_tsum T (fun v _ => ha_nonneg v)
  have htop := tendsto_norm_L_one_div_L_atTop ψ hψ S
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      Real.exp (4 * B) < ‖(1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ)‖ :=
    htop.eventually (eventually_gt_atTop (Real.exp (4 * B)))
  have hcomb : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), False := by
    filter_upwards [hev, self_mem_nhdsWithin] with σ hlt hσ
    exact not_le_of_gt hlt (hbound σ hσ)
  exact (Filter.eventually_false_iff_eq_bot.mp hcomb) |> fun hbot =>
    (nhdsWithin_Ioi_neBot (a := (1 : ℝ)) le_rfl).ne hbot

end HeckeDivergence

/-! ### Part 2: Elementary Chebyshev Bounds on Squarefree Smooth Integers -/

/-- Master Chebyshev upper bound for any hereditary family `ℱ` of squarefree integers in `[1, X]`. -/
private lemma card_hereditary_sqf_le
    {X : ℝ} (hX : 4 ≤ X) (ℱ : Finset ℕ)
    (hℱ_sub : ∀ n ∈ ℱ, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n)
    (hℱ_hered : ∀ n ∈ ℱ, ∀ q ∈ n.primeFactors, n / q ∈ ℱ) :
    (ℱ.card : ℝ) ≤
      Real.sqrt X + 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let ℱ_le := ℱ.filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt X)
  let ℱ_gt := ℱ.filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt X)
  have hcard_split : (ℱ.card : ℝ) = (ℱ_le.card : ℝ) + (ℱ_gt.card : ℝ) := by
    have hcard_nat : ℱ_le.card + ℱ_gt.card = ℱ.card := by
      have hunion : ℱ_le ∪ ℱ_gt = ℱ := by
        ext n
        by_cases h : (n : ℝ) ≤ Real.sqrt X
        · simp [ℱ_le, ℱ_gt, h]
        · simp [ℱ_le, ℱ_gt, h, not_le.mp h]
      have hdisj : Disjoint ℱ_le ℱ_gt := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hcard_nat.symm
  have hle_bound : (ℱ_le.card : ℝ) ≤ Real.sqrt X := by
    have hsub : ℱ_le ⊆ Finset.Icc 1 ⌊Real.sqrt X⌋₊ := by
      intro n hn
      have hnℱ : n ∈ ℱ := (Finset.mem_filter.mp hn).1
      have hnsq : (n : ℝ) ≤ Real.sqrt X := (Finset.mem_filter.mp hn).2
      refine Finset.mem_Icc.mpr ⟨(hℱ_sub n hnℱ).1, ?_⟩
      exact (Nat.le_floor_iff (Real.sqrt_nonneg X)).mpr hnsq
    calc
      (ℱ_le.card : ℝ) ≤ ((Finset.Icc 1 ⌊Real.sqrt X⌋₊).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (⌊Real.sqrt X⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hgt_weighted :
      (ℱ_gt.card : ℝ) * ((1 / 2 : ℝ) * Real.log X) ≤
        ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
    calc
      (ℱ_gt.card : ℝ) * ((1 / 2 : ℝ) * Real.log X)
          = ∑ _n ∈ ℱ_gt, ((1 / 2 : ℝ) * Real.log X) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ ℱ_gt, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnℱ : n ∈ ℱ := (Finset.mem_filter.mp hn).1
        have hngt : Real.sqrt X < (n : ℝ) := not_le.mp (Finset.mem_filter.mp hn).2
        have hsqf : Squarefree n := (hℱ_sub n hnℱ).2.2
        have hprod_real : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqf]
        have hlog_eq : Real.log (n : ℝ) = ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
          rw [hprod_real, Real.log_prod]
          intro q hq
          exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
        have hhalf_log : (1 / 2 : ℝ) * Real.log X = Real.log (Real.sqrt X) := by
          rw [Real.log_sqrt hX_pos.le]; ring
        rw [← hlog_eq, hhalf_log]
        exact Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hngt.le
      _ ≤ ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
        refine Finset.sum_nonneg fun q hq => ?_
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le
        exact Real.log_nonneg hq1
  have hreindex :
      ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) ≤
        Real.log 4 * X * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
    let S₁ : Finset (Σ _ : ℕ, ℕ) := ℱ.sigma (fun n => n.primeFactors)
    let S₂ : Finset (Σ _ : ℕ, ℕ) :=
      ℱ.sigma (fun m => (Finset.Ioc 0 ⌊X / (m : ℝ)⌋₊).filter Nat.Prime)
    let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
    have hf_maps : ∀ p ∈ S₁, f p ∈ S₂ := by
      intro p hp
      rcases p with ⟨n, q⟩
      rw [Finset.mem_sigma] at hp
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hp.2
      have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hp.2
      have hmℱ : n / q ∈ ℱ := hℱ_hered n hp.1 q hp.2
      have hm_pos : (0 : ℝ) < ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n / q by have := (hℱ_sub (n / q) hmℱ).1; omega)
      have hmul_eq : (n / q) * q = n := Nat.div_mul_cancel hq_dvd
      have hn_le_X : (n : ℝ) ≤ X :=
        (Nat.cast_le.mpr (hℱ_sub n hp.1).2.1).trans (Nat.floor_le hX_pos.le)
      have hq_le : (q : ℝ) ≤ X / ((n / q : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm_pos, mul_comm]
        have hcast : ((n / q : ℕ) : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast hmul_eq
        linarith
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨hmℱ, ⟨hq_prime.pos, (Nat.le_floor_iff (by positivity)).mpr hq_le⟩, hq_prime⟩
    have hf_inj : Set.InjOn f (S₁ : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨n₁, q₁⟩
      rcases p₂ with ⟨n₂, q₂⟩
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have hq_eq : q₁ = q₂ := by
        have := congrArg Sigma.snd heq
        simpa [f] using this
      have hdiv_eq : n₁ / q₁ = n₂ / q₂ := by
        have := congrArg Sigma.fst heq
        simpa [f] using this
      subst hq_eq
      have h1 : n₁ / q₁ * q₁ = n₁ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp₁.2)
      have h2 : n₂ / q₁ * q₁ = n₂ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp₂.2)
      have hn_eq : n₁ = n₂ := by rw [← h1, ← h2, hdiv_eq]
      subst hn_eq
      rfl
    have hsum1 :
        ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) =
          ∑ p ∈ S₁, Real.log (p.2 : ℝ) :=
      (Finset.sum_sigma ℱ (fun n => n.primeFactors) (fun p => Real.log (p.2 : ℝ))).symm
    have hsum2 :
        ∑ p ∈ S₂, Real.log (p.2 : ℝ) =
          ∑ m ∈ ℱ, Chebyshev.theta (X / (m : ℝ)) := by
      rw [Finset.sum_sigma]
      rfl
    have hstep_img : ∑ p ∈ S₁, Real.log (p.2 : ℝ) ≤ ∑ p ∈ S₂, Real.log (p.2 : ℝ) := by
      have himg_sub : S₁.image f ⊆ S₂ := Finset.image_subset_iff.mpr hf_maps
      calc
        ∑ p ∈ S₁, Real.log (p.2 : ℝ)
            = ∑ p ∈ S₁, Real.log ((f p).2 : ℝ) := rfl
        _ = ∑ y ∈ S₁.image f, Real.log (y.2 : ℝ) :=
          (Finset.sum_image (f := fun y : (Σ _ : ℕ, ℕ) => Real.log (y.2 : ℝ)) hf_inj).symm
        _ ≤ ∑ y ∈ S₂, Real.log (y.2 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun y hy _ => ?_
          rw [Finset.mem_sigma, Finset.mem_filter] at hy
          exact Real.log_nonneg (by exact_mod_cast hy.2.2.one_lt.le)
    calc
      ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ)
          ≤ ∑ m ∈ ℱ, Chebyshev.theta (X / (m : ℝ)) := by
        rw [hsum1, ← hsum2]; exact hstep_img
      _ ≤ ∑ m ∈ ℱ, Real.log 4 * (X / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m _ =>
          Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = Real.log 4 * X * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
  have hgt_bound :
      (ℱ_gt.card : ℝ) ≤ 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
    have hcomb := hgt_weighted.trans hreindex
    have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.log X := by positivity
    rw [← le_div_iff₀ hhalf_pos] at hcomb
    calc
      (ℱ_gt.card : ℝ) ≤ Real.log 4 * X * (∑ m ∈ ℱ, (m : ℝ)⁻¹) / ((1 / 2 : ℝ) * Real.log X) :=
        hcomb
      _ = 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by ring
  linarith

/-- Elementary bound on the `k`-th elementary symmetric sum:
`∑_{A ∈ S.powersetCard k} ∏_{x ∈ A} f x ≤ (∑_{x ∈ S} f x) ^ k` for nonnegative `f`. -/
private lemma sum_powersetCard_prod_le_pow {f : ℕ → ℝ} (S : Finset ℕ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (k : ℕ) :
    ∑ A ∈ S.powersetCard k, ∏ x ∈ A, f x ≤ (∑ x ∈ S, f x) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let T : Finset (ℕ × Finset ℕ) := S ×ˢ S.powersetCard k
    let g : Finset ℕ → ℕ × Finset ℕ := fun A =>
      if h : A.Nonempty then (A.min' h, A.erase (A.min' h)) else (0, ∅)
    have hg_maps : ∀ A ∈ S.powersetCard (k + 1), g A ∈ T := by
      intro A hA
      obtain ⟨hAS, hcard⟩ := Finset.mem_powersetCard.mp hA
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hmin_mem : A.min' hne ∈ A := Finset.min'_mem A hne
      simp only [g, dite_eq_left hne, T, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨hAS hmin_mem, (Finset.erase_subset _ _).trans hAS, ?_⟩
      rw [Finset.card_erase_of_mem hmin_mem, hcard]
      omega
    have hg_inj : Set.InjOn g (S.powersetCard (k + 1) : Set (Finset ℕ)) := by
      intro A hA B hB heq
      have hneA : A.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp hA).2]; omega)
      have hneB : B.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp hB).2]; omega)
      simp only [g, dite_eq_left hneA, dite_eq_left hneB, Prod.mk.injEq] at heq
      rw [← Finset.insert_erase (Finset.min'_mem A hneA),
        ← Finset.insert_erase (Finset.min'_mem B hneB), heq.2, heq.1]
    have hterm : ∀ A ∈ S.powersetCard (k + 1),
        ∏ x ∈ A, f x = f (g A).1 * ∏ x ∈ (g A).2, f x := by
      intro A hA
      have hneA : A.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp hA).2]; omega)
      simp only [g, dite_eq_left hneA]
      exact (Finset.mul_prod_erase A f (Finset.min'_mem A hneA)).symm
    calc
      ∑ A ∈ S.powersetCard (k + 1), ∏ x ∈ A, f x
          = ∑ A ∈ S.powersetCard (k + 1), (f (g A).1 * ∏ x ∈ (g A).2, f x) :=
        Finset.sum_congr rfl hterm
      _ = ∑ p ∈ (S.powersetCard (k + 1)).image g, (f p.1 * ∏ x ∈ p.2, f x) :=
        (Finset.sum_image (f := fun p : ℕ × Finset ℕ => f p.1 * ∏ x ∈ p.2, f x) hg_inj).symm
      _ ≤ ∑ p ∈ T, (f p.1 * ∏ x ∈ p.2, f x) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_maps)
          fun p hp _ => ?_
        rw [Finset.mem_product, Finset.mem_powersetCard] at hp
        exact mul_nonneg (hf p.1 hp.1) (Finset.prod_nonneg fun x hx => hf x (hp.2.1 hx))
      _ = (∑ x ∈ S, f x) * (∑ B ∈ S.powersetCard k, ∏ x ∈ B, f x) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
      _ ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ k :=
        mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
      _ = (∑ x ∈ S, f x) ^ (k + 1) := by rw [pow_succ']

/-- General Chebyshev upper bound on squarefree `P`-smooth integers up to `X`. -/
theorem card_sqf_smooth_le
    (P : Set ℕ) (hP : ∀ q ∈ P, q.Prime) (X : ℝ) (hX : 4 ≤ X) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
      Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ P).card : ℝ) ≤
      Real.sqrt X + 4 * Real.log 4 * (X / Real.log X) *
        Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P), (q : ℝ)⁻¹) := by
  let ℱ := (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ P
  let P_X := (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P)
  have hℱ_sub : ∀ n ∈ ℱ, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2.1⟩
  have hℱ_hered : ∀ n ∈ ℱ, ∀ q ∈ n.primeFactors, n / q ∈ ℱ := by
    intro n hn q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hdiv_dvd : n / q ∣ n := Nat.div_dvd_of_dvd hq_dvd
    have hn_pos : 0 < n := by omega
    have hdiv_pos : 0 < n / q :=
      Nat.div_pos (Nat.le_of_dvd hn_pos hq_dvd) (Nat.prime_of_mem_primeFactors hq).pos
    refine ⟨⟨hdiv_pos, (Nat.div_le_self n q).trans hn.1.2⟩,
      hn.2.1.squarefree_of_dvd hdiv_dvd, fun r hr => ?_⟩
    exact hn.2.2 r (Nat.primeFactors_mono hdiv_dvd hn_pos.ne' hr)
  have hmaster := card_hereditary_sqf_le hX ℱ hℱ_sub hℱ_hered
  have hrecip : ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤ Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) := by
    have hmaps : ∀ m ∈ ℱ, m.primeFactors ∈ P_X.powerset := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_powerset]
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hqP : q ∈ P := hm.2.2 q hq
      have hq_le : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      exact ⟨⟨(hP q hqP).pos, hq_le.trans hm.1.2⟩, hqP⟩
    have hinj : Set.InjOn Nat.primeFactors (ℱ : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [← Nat.prod_primeFactors_of_squarefree (hℱ_sub m₁ hm₁).2.2,
        ← Nat.prod_primeFactors_of_squarefree (hℱ_sub m₂ hm₂).2.2, heq]
    have hterm : ∀ m ∈ ℱ, (m : ℝ)⁻¹ = ∏ q ∈ m.primeFactors, (q : ℝ)⁻¹ := by
      intro m hm
      have hprod : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hℱ_sub m hm).2.2]
      rw [hprod, ← Finset.prod_inv_distrib]
    calc
      ∑ m ∈ ℱ, (m : ℝ)⁻¹
          = ∑ m ∈ ℱ, ∏ q ∈ m.primeFactors, (q : ℝ)⁻¹ := Finset.sum_congr rfl hterm
      _ = ∑ S ∈ ℱ.image Nat.primeFactors, ∏ q ∈ S, (q : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun S : Finset ℕ => ∏ q ∈ S, (q : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ S ∈ P_X.powerset, ∏ q ∈ S, (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ q ∈ P_X, (1 + (q : ℝ)⁻¹) := (Finset.prod_one_add P_X).symm
      _ ≤ Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) :=
        Real.prod_one_add_le_exp_sum P_X (fun _ => by positivity)
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hcoeff :
      2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤
        4 * Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) := by
    have h1 : 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤
        2 * Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    have h2 : 2 * Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) ≤
        4 * Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) := by
      have hfac : 0 ≤ Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) := by
        positivity
      linarith
    exact h1.trans h2
  exact hmaster.trans (add_le_add le_rfl hcoeff)

/-- Divergent harmonic sum over a set of primes `E` implies the partial sums tend to `+∞`. -/
private lemma tendsto_harmonic_partial_atTop
    (E : Set ℕ) (hE : ∀ q ∈ E, q.Prime)
    (hE_div : ¬ Summable (fun q : E => (q.1 : ℝ)⁻¹)) :
    Tendsto (fun X : ℝ => ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E), (q : ℝ)⁻¹) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hex : ∃ T : Finset E, B < ∑ q ∈ T, (q.1 : ℝ)⁻¹ := by
    by_contra hall
    push Not at hall
    exact hE_div (summable_of_sum_le (fun q => by positivity) hall)
  obtain ⟨T, hT⟩ := hex
  let supN : ℕ := (T.image Subtype.val).sup id
  refine ⟨(supN : ℝ) + 1, fun X hX => ?_⟩
  have hsub : T.image Subtype.val ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E) := by
    intro q hq
    obtain ⟨⟨q', hq'E⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hle_sup : q' ≤ supN :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hmem)
    have hX_nonneg : 0 ≤ X := by
      have : (0 : ℝ) ≤ (supN : ℝ) := Nat.cast_nonneg _
      linarith
    have hq_le_X : (q' : ℝ) ≤ X := by
      have hle_real : (q' : ℝ) ≤ (supN : ℝ) := by exact_mod_cast hle_sup
      linarith
    exact ⟨⟨(hE q' hq'E).pos, (Nat.le_floor_iff hX_nonneg).mpr hq_le_X⟩, hq'E⟩
  have hsum_img : ∑ q ∈ T.image Subtype.val, (q : ℝ)⁻¹ = ∑ q ∈ T, (q.1 : ℝ)⁻¹ :=
    Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
  have hle : ∑ q ∈ T.image Subtype.val, (q : ℝ)⁻¹ ≤
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E), (q : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  linarith

/-- Pillar 2b (Elementary Chebyshev exclusion bound):
For any prime set `P` whose partial harmonic sum is `≤ (1/2) log(log X) + C`,
any subset `E ⊆ P` with `∑_{q ∈ E} 1/q = +∞`, and any threshold `M : ℕ`,
the number of squarefree `P`-smooth integers `n ≤ X` with fewer than `M` prime factors in `E`
is `o(X / √(log X))`. -/
theorem excluded_sqf_smooth_little_o
    (P E : Set ℕ) (hP : ∀ q ∈ P, q.Prime) (hEP : E ⊆ P)
    (hE_div : ¬ Summable (fun q : E => (q.1 : ℝ)⁻¹))
    (C : ℝ) (hP_upper : ∀ᶠ X : ℝ in Filter.atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P), (q : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * Real.log (Real.log X) + C)
    (M : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ X : ℝ in Filter.atTop,
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ P) ∧
        ((n.primeFactors.filter (· ∈ E)).card < M)).card : ℝ) ≤
      ε * (X / Real.sqrt (Real.log X)) := by
  intro ε hε
  let H_E : ℝ → ℝ := fun X => ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E), (q : ℝ)⁻¹
  have hH_top : Tendsto H_E atTop atTop :=
    tendsto_harmonic_partial_atTop E (fun q hq => hP q (hEP hq)) hE_div
  have hpoly_exp :
      Tendsto (fun t : ℝ => ∑ k ∈ Finset.range M, t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range M) fun k _ =>
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hmain_zero :
      Tendsto (fun X : ℝ =>
        2 * Real.log 4 * Real.exp C * ∑ k ∈ Finset.range M, (H_E X) ^ k * Real.exp (-H_E X))
        atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hpoly_exp.comp hH_top))
  have hev_main :
      ∀ᶠ X : ℝ in atTop,
        2 * Real.log 4 * Real.exp C * ∑ k ∈ Finset.range M, (H_E X) ^ k * Real.exp (-H_E X) ≤
          ε / 2 :=
    hmain_zero.eventually (eventually_le_nhds (by linarith))
  have hlog_div_zero : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝 0) := by
    have ho := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa [id] using ho
  have hev_sqrt :
      ∀ᶠ X : ℝ in atTop, Real.sqrt (Real.log X / X) ≤ ε / 2 := by
    have hcont : Tendsto (fun X : ℝ => Real.sqrt (Real.log X / X)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hlog_div_zero
    rw [Real.sqrt_zero] at hcont
    exact hcont.eventually (eventually_le_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (4 : ℝ), hP_upper, hev_main, hev_sqrt]
    with X hX hPX hmain hsq
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hsqrt_logX_pos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX_pos
  let ℱ := (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ P) ∧
    (n.primeFactors.filter (· ∈ E)).card < M
  let P_X := (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P)
  let E_X := (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E)
  let R_X := P_X \ E_X
  have hEX_sub : E_X ⊆ P_X := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hEP hq.2⟩
  have hℱ_sub : ∀ n ∈ ℱ, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2.1⟩
  have hℱ_hered : ∀ n ∈ ℱ, ∀ q ∈ n.primeFactors, n / q ∈ ℱ := by
    intro n hn q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hdiv_dvd : n / q ∣ n := Nat.div_dvd_of_dvd hq_dvd
    have hn_pos : 0 < n := by omega
    have hdiv_pos : 0 < n / q :=
      Nat.div_pos (Nat.le_of_dvd hn_pos hq_dvd) (Nat.prime_of_mem_primeFactors hq).pos
    have hpf_sub : (n / q).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono hdiv_dvd hn_pos.ne'
    refine ⟨⟨hdiv_pos, (Nat.div_le_self n q).trans hn.1.2⟩,
      hn.2.1.squarefree_of_dvd hdiv_dvd,
      fun r hr => hn.2.2.1 r (hpf_sub hr), ?_⟩
    exact lt_of_le_of_lt
      (Finset.card_le_card (Finset.filter_subset_filter _ hpf_sub)) hn.2.2.2
  have hmaster := card_hereditary_sqf_le hX ℱ hℱ_sub hℱ_hered
  -- Bound the reciprocal sum over `ℱ` by factoring each `m ∈ ℱ` into its `E`-part and `(P \ E)`-part
  let A_set : Finset (Finset ℕ) := E_X.powerset.filter (fun s => s.card < M)
  let phi : ℕ → Finset ℕ × Finset ℕ := fun m =>
    (m.primeFactors.filter (· ∈ E), m.primeFactors.filter (· ∉ E))
  have hphi_maps : ∀ m ∈ ℱ, phi m ∈ A_set ×ˢ R_X.powerset := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨⟨?_, hm.2.2.2⟩, ?_⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      rw [Finset.mem_Icc]
      have hq_le : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq.1)
      exact ⟨⟨(hP q (hEP hq.2)).pos, hq_le.trans hm.1.2⟩, hq.2⟩
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
      have hqP : q ∈ P := hm.2.2.1 q hq.1
      have hq_le : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq.1)
      exact ⟨⟨⟨(hP q hqP).pos, hq_le.trans hm.1.2⟩, hqP⟩, fun h => hq.2 h.2⟩
  have hphi_inj : Set.InjOn phi (ℱ : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hu1 : (phi m₁).1 ∪ (phi m₁).2 = m₁.primeFactors := by
      ext q; simp [phi]; tauto
    have hu2 : (phi m₂).1 ∪ (phi m₂).2 = m₂.primeFactors := by
      ext q; simp [phi]; tauto
    have hpf_eq : m₁.primeFactors = m₂.primeFactors := by
      rw [← hu1, ← hu2, heq]
    rw [← Nat.prod_primeFactors_of_squarefree (hℱ_sub m₁ hm₁).2.2,
      ← Nat.prod_primeFactors_of_squarefree (hℱ_sub m₂ hm₂).2.2, hpf_eq]
  have hterm_eq : ∀ m ∈ ℱ,
      (m : ℝ)⁻¹ = (∏ q ∈ (phi m).1, (q : ℝ)⁻¹) * (∏ q ∈ (phi m).2, (q : ℝ)⁻¹) := by
    intro m hm
    have hprod : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hℱ_sub m hm).2.2]
    rw [hprod, ← Finset.prod_inv_distrib]
    exact (Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ∈ E) (fun q => (q : ℝ)⁻¹)).symm
  have hA_bound :
      ∑ A ∈ A_set, ∏ q ∈ A, (q : ℝ)⁻¹ ≤ ∑ k ∈ Finset.range M, (H_E X) ^ k := by
    have hA_eq : A_set = (Finset.range M).biUnion (fun k => E_X.powersetCard k) := by
      ext A
      simp [A_set, Finset.mem_powersetCard, Finset.mem_range, and_comm]
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) (fun k => E_X.powersetCard k) := by
      intro k₁ _ k₂ _ hne
      change Disjoint (E_X.powersetCard k₁) (E_X.powersetCard k₂)
      rw [Finset.disjoint_left]
      intro A h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [hA_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun k _ => ?_
    exact sum_powersetCard_prod_le_pow E_X (fun _ _ => by positivity) k
  have hR_bound :
      ∑ B ∈ R_X.powerset, ∏ q ∈ B, (q : ℝ)⁻¹ ≤
        Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X) := by
    have hsum_sdiff : ∑ q ∈ R_X, (q : ℝ)⁻¹ = ∑ q ∈ P_X, (q : ℝ)⁻¹ - H_E X :=
      Finset.sum_sdiff_eq_sub hEX_sub
    calc
      ∑ B ∈ R_X.powerset, ∏ q ∈ B, (q : ℝ)⁻¹
          = ∏ q ∈ R_X, (1 + (q : ℝ)⁻¹) := (Finset.prod_one_add R_X).symm
      _ ≤ Real.exp (∑ q ∈ R_X, (q : ℝ)⁻¹) :=
        Real.prod_one_add_le_exp_sum R_X (fun _ => by positivity)
      _ = Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹ - H_E X) := by rw [hsum_sdiff]
      _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (Real.log X) + C - H_E X) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((1 / 2 : ℝ) * Real.log (Real.log X)) * Real.exp C * Real.exp (-H_E X) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
      _ = Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X) := by
        congr 2
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogX_pos, mul_comm]
  have hrecip_ℱ :
      ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤
        (∑ k ∈ Finset.range M, (H_E X) ^ k) *
          (Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X)) := by
    calc
      ∑ m ∈ ℱ, (m : ℝ)⁻¹
          = ∑ m ∈ ℱ, ((∏ q ∈ (phi m).1, (q : ℝ)⁻¹) * (∏ q ∈ (phi m).2, (q : ℝ)⁻¹)) :=
        Finset.sum_congr rfl hterm_eq
      _ = ∑ p ∈ ℱ.image phi, ((∏ q ∈ p.1, (q : ℝ)⁻¹) * (∏ q ∈ p.2, (q : ℝ)⁻¹)) :=
        (Finset.sum_image
          (f := fun p : Finset ℕ × Finset ℕ =>
            (∏ q ∈ p.1, (q : ℝ)⁻¹) * (∏ q ∈ p.2, (q : ℝ)⁻¹)) hphi_inj).symm
      _ ≤ ∑ p ∈ A_set ×ˢ R_X.powerset, ((∏ q ∈ p.1, (q : ℝ)⁻¹) * (∏ q ∈ p.2, (q : ℝ)⁻¹)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hphi_maps)
          fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
            (Finset.prod_nonneg fun _ _ => by positivity)
      _ = (∑ A ∈ A_set, ∏ q ∈ A, (q : ℝ)⁻¹) * (∑ B ∈ R_X.powerset, ∏ q ∈ B, (q : ℝ)⁻¹) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
      _ ≤ (∑ k ∈ Finset.range M, (H_E X) ^ k) *
          (Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X)) :=
        mul_le_mul hA_bound hR_bound
          (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.sum_nonneg fun _ _ => pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
  -- Combine with the master Chebyshev bound
  have hsqrt_term : Real.sqrt X ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) := by
    have hmul : Real.sqrt (Real.log X / X) = Real.sqrt (Real.log X) / Real.sqrt X :=
      Real.sqrt_div hlogX_pos.le X
    rw [hmul, div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)] at hsq
    have hX_eq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    rw [mul_div_assoc', le_div_iff₀ hsqrt_logX_pos]
    calc
      Real.sqrt X * Real.sqrt (Real.log X)
          ≤ Real.sqrt X * (ε / 2 * Real.sqrt X) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg X)
      _ = ε / 2 * (Real.sqrt X * Real.sqrt X) := by ring
      _ = ε / 2 * X := by rw [hX_eq]
  have hmain_term :
      2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤
        (ε / 2) * (X / Real.sqrt (Real.log X)) := by
    have hlog_sq : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
      Real.mul_self_sqrt hlogX_pos.le
    have hdiv_eq : (X / Real.log X) * Real.sqrt (Real.log X) = X / Real.sqrt (Real.log X) := by
      field_simp [hlogX_pos.ne', hsqrt_logX_pos.ne']
      linarith [hlog_sq]
    have hsum_exp :
        (∑ k ∈ Finset.range M, (H_E X) ^ k) * Real.exp (-H_E X) =
          ∑ k ∈ Finset.range M, (H_E X) ^ k * Real.exp (-H_E X) := by
      rw [Finset.sum_mul]
    calc
      2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹
          ≤ 2 * Real.log 4 * (X / Real.log X) *
            ((∑ k ∈ Finset.range M, (H_E X) ^ k) *
              (Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X))) :=
        mul_le_mul_of_nonneg_left hrecip_ℱ (by
          have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          positivity)
      _ = (2 * Real.log 4 * Real.exp C *
            ((∑ k ∈ Finset.range M, (H_E X) ^ k) * Real.exp (-H_E X))) *
            ((X / Real.log X) * Real.sqrt (Real.log X)) := by ring
      _ = (2 * Real.log 4 * Real.exp C *
            ∑ k ∈ Finset.range M, (H_E X) ^ k * Real.exp (-H_E X)) *
            (X / Real.sqrt (Real.log X)) := by rw [hsum_exp, hdiv_eq]
      _ ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
  calc
    (ℱ.card : ℝ)
        ≤ Real.sqrt X + 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := hmaster
    _ ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) + (ε / 2) * (X / Real.sqrt (Real.log X)) :=
      add_le_add hsqrt_term hmain_term
    _ = ε * (X / Real.sqrt (Real.log X)) := by ring

end JSP000898

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/Indices.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/DivisorSums.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/DivisorBounds.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/Profiles.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/ProfileVariance.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/LevelMoments.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/OrthantIntegrals.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n

noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/MangoldtBounds.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/SingularSeries.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

theorem sum_reciprocal_sq_le {S : Finset ℕ} {y : ℕ} (hy : 0 < y)
    (hS : ∀ n ∈ S, y < n) : (∑ n ∈ S, (1:ℝ)/(n:ℝ)^2) ≤ 1/(y:ℝ) := by
  classical
  by_cases hempty : S = ∅
  · subst S
    simp
  let N := S.sup id
  have hsub : S ⊆ Finset.Ico y (N+1) := by
    intro n hn
    exact Finset.mem_Ico.mpr ⟨(hS n hn).le, Nat.lt_succ_iff.mpr (Finset.le_sup (f:=id) hn)⟩
  have hN : y ≤ N+1 := by
    obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    exact (Finset.mem_Ico.mp (hsub hn)).1.trans (Finset.mem_Ico.mp (hsub hn)).2.le
  have htel : (∑ n ∈ Finset.Ico y (N+1), ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
      1/(y:ℝ)-1/(N+1:ℕ) := by
    rw [Finset.sum_Ico_eq_sub _ hN]
    have hh (k : ℕ) : (∑ n ∈ Finset.range k, ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
        (1:ℝ)/(0:ℕ)-1/(k:ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        Finset.sum_range_sub' (fun n : ℕ => (1:ℝ)/(n:ℝ)) k
    rw [hh, hh]
    ring
  have hstep (n : ℕ) (hn : y < n) :
      (1:ℝ)/(n:ℝ)^2 ≤ (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) := by
    have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hid : (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) = 1/((n:ℝ)*((n:ℝ)-1)) := by
      field_simp [show (n:ℝ) ≠ 0 by linarith, show (n:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [hid]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

  let T := S.image (fun n => n-1)
  have hi : Set.InjOn (fun n : ℕ => n-1) ↑S := by
    intro n hn m hm he
    have := hS n hn
    have := hS m hm
    change n-1=m-1 at he
    omega
  have he : (∑ n ∈ S, ((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ))) =
      ∑ n ∈ T, ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)) := by
    rw [Finset.sum_image hi]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.cast_sub (by have := hS n hn; omega), Nat.cast_one]
    congr 2
    ring
  calc
    _ ≤ ∑ n ∈ S, ((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) :=
      Finset.sum_le_sum fun n hn => hstep n (hS n hn)
    _ = _ := he
    _ ≤ ∑ n ∈ Finset.Ico y (N+1), ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have := hS n hn
        have hsup : n ≤ N := Finset.le_sup (f:=id) hn
        simp only [Finset.mem_Ico]
        change y ≤ n-1 ∧ n-1<N+1
        omega
      · intro n hn _
        have hn0 : (0:ℝ)<n := by exact_mod_cast (hy.trans_le (Finset.mem_Ico.mp hn).1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
    _ = 1/(y:ℝ)-1/(N+1:ℕ) := htel
    _ ≤ _ := sub_le_self _ (by positivity)

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/SingularTails.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/BoxMeans.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/ZetaKernel.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/EulerFactors.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/EulerProducts.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

theorem sum_reciprocal_sq_injective_le {ι : Type*} (S : Finset ι) (n : ι → ℕ)
    (hn : Function.Injective n) {y : ℕ} (hy : 0<y) (hl : ∀ i∈S, y<n i) :
    (∑ i∈S, (1:ℝ)/(n i:ℝ)^2) ≤ 1/(y:ℝ) := by
  classical
  rw [← Finset.sum_image (f := fun k : ℕ => (1:ℝ)/(k:ℝ)^2) (fun _ _ _ _ h => hn h)]
  apply sum_reciprocal_sq_le hy
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨i,hi,rfl⟩
  exact hl i hi

theorem summable_tsum_le_of_reciprocal_sq {ι : Type*} (n : ι → ℕ)
    (hn : Function.Injective n) {y : ℕ} (hy : 0<y) (hl : ∀ i, y<n i)
    (f : ι → ℝ) {K : ℝ} (hK : 0≤K) (hf : ∀ i, 0≤f i)
    (hbound : ∀ i, f i≤K/(n i:ℝ)^2) :
    Summable f ∧ (∑' i, f i)≤K/(y:ℝ) := by
  have hh (S : Finset ι) : (∑ i∈S, f i)≤K/(y:ℝ) := by
    calc
      _ ≤ ∑ i∈S, K/(n i:ℝ)^2 := Finset.sum_le_sum fun i _ => hbound i
      _ = K*(∑ i∈S, (1:ℝ)/(n i:ℝ)^2) := by rw [Finset.mul_sum]; simp [div_eq_mul_inv]
      _ ≤ K*(1/(y:ℝ)) := mul_le_mul_of_nonneg_left
        (sum_reciprocal_sq_injective_le S n hn hy (fun i _ => hl i)) hK
      _ = _ := by ring
  exact ⟨summable_of_sum_le hf hh, Real.tsum_le_of_sum_le hf hh⟩

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/FourierNormalization.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/EulerChoices.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/ContourSums.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/FourierDerivatives.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/ContourIntegrals.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/LaplaceTransform.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/CumulativeProfiles.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/TensorProfiles.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/EqualityPatterns.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/Detectors.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/PatternMoments.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/WeightMoments.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/ProfileSymmetry.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/MarkedMoments.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/RestrictedWeights.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/PairedDetectors.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/DetectorMoments.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/CharacterErrors.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open scoped Classical

noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0

theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,Complex.ofReal_sum,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (Nat.totient_pos.mpr hq)
  simp only [primeCharacterError,mul_sub,Finset.sum_sub_distrib]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp

theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^(Nat.log 2 X):ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]

theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _ = ‖∑ n∈Finset.Ioc 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ n∈Finset.Ioc 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn,hsame n hn]
      · simp only [ite_eq_left hn,hzero n hn,zero_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq

theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ

theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/AdditiveSieve.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/MultiplicativeSieve.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/VaughanIdentity.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/VaughanBounds.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/DyadicMeans.lean` -/

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/ConductorBounds.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open _root_.Filter

open _root_.Asymptotics

def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(Real.log x)^(-A)

theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _),one_mul] using h

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/LogParameters.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction

noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s

theorem poleRemovedL_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ

theorem poleRemovedL_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

theorem primeLogDerivativeRegular_analyticAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs

theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/DirichletGrowth.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open _root_.Filter

open _root_.Set _root_.Filter _root_.MeasureTheory

open scoped _root_.Topology ContDiff

open _root_.Asymptotics

open scoped Classical

open _root_.Complex _root_.Filter _root_.Topology

noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))

lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf

lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg

open _root_.Finset

lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)

noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t

lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)

noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s

lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))

lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring

lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]

lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (Finset.Ioc 1 N) : Finset ℕ) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [Nat.cast_one, Complex.ofReal_natCast, Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring

lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp

lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring

lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)

lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le

lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring

lemma regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring

def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]

lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]

lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]

lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]

lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊

lemma discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have := Nat.lt_floor_add_one t
  linarith

lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs

lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring

lemma regularSeries_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert hder using 1
  ring

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/TaylorBounds.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open _root_.Filter

open scoped _root_.Topology ContDiff

open _root_.Complex _root_.Filter _root_.Topology

open _root_.Finset

lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl

lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := Finset.sum_le_sum (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith

noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp

lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]

lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]

open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr

open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1

open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]

lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let N : ℕ := ⌈60*Real.log Q⌉₊
  have hNlo : 60*Real.log Q ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : Real.log (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (5/6:ℝ)*(N:ℝ)) := by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ Real.exp (Real.log Q*(-10)) := by
        apply Real.exp_le_exp.mpr
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (Real.rpow_def_of_pos hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q⁻¹ := Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*Real.log z ≤ ε := by
      have := Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _ = Real.exp (Real.log z*(N:ℝ)) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z+(Real.log Q)*ε) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith

noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1

lemma zetaRegular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs

lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]

lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs

lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h

lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring

lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith

lemma zetaRegular_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

lemma LFunction_norm_polynomial {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]

noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s

lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Complex.differentiableOn_dslope hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd

lemma regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring

lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (closedBall_two_re_norm hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring

open _root_.Complex _root_.Finset _root_.ArithmeticFunction

open scoped ComplexOrder

def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)

lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl

lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]

lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]

lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]

lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]

lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))

noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))

lemma biquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))

lemma biquadraticCoefficients_comm {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [ArithmeticFunction.pmul_comm]
  ring

lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h

lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta := by
    intro k
    rw [ArithmeticFunction.pmul_apply,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*ArithmeticFunction.zeta = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/SiegelBounds.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

section

open _root_.Complex _root_.Filter _root_.Topology _root_.Set _root_.MeasureTheory _root_.Finset _root_.ArithmeticFunction

lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]

lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [Complex.mul_im,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,Complex.mul_im,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,Complex.mul_im,hc,he]

lemma quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]

lemma LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs

lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]

lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]

open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2

lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one

lemma quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)

end

noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)

lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h

lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]

lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]

lemma productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc

lemma productCharacter_toArithmeticFunction {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,productCharacter_apply]

section

open _root_.Complex _root_.Filter _root_.Topology _root_.Set _root_.MeasureTheory _root_.Finset

open scoped ComplexOrder in
lemma zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [Complex.ofReal_re]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring

lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (Complex.re_le_norm (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,Complex.sub_re,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith

end

open _root_.Complex _root_.Filter _root_.Topology _root_.Set _root_.MeasureTheory _root_.Finset _root_.ArithmeticFunction

lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]

lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)

lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := LSeries_zeta_complex_summable hs
  have hχ := LSeries_character_summable χ hs
  have hψ := LSeries_character_summable ψ hs
  have hp := LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) hp,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
    ArithmeticFunction.LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring

lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [Complex.mul_re,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)

lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg q
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [Nat.cast_mul] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]

lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,Complex.mul_im,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this

lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := Nat.cast_nonneg r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := Real.rpow_pos_of_pos hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←Real.rpow_add hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩

lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)

lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((Finset.univ : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)

theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := Nat.le_ceil Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/ZeroFreeBounds.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

section

open _root_.Complex _root_.Filter _root_.Topology _root_.Set _root_.MeasureTheory _root_.Finset

lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)

lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp

lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]

lemma discrepancy_characterMean_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := characterMean_norm_le χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
    have := Nat.lt_floor_add_one t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring

lemma LFunction_regularSeries_characterMean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,←χ.LFunction_eq_LSeries hs]

lemma LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring

noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)

lemma character_line_bounds {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := LFunction_deriv_norm_small_power hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := Nat.cast_nonneg q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n => χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht => discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith

lemma line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,_root_.dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,_root_.dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,_root_.dist_zero_right] at this; linarith)

end

lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith

open _root_.Complex _root_.Filter _root_.Topology _root_.Finset

lemma line_sample_norm {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]

lemma LFunction_norm_le_regular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)

lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]

lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo

lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := character_line_bounds (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [Real.rpow_neg hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
          (Real.rpow_nonneg hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh

lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using Complex.re_le_norm ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv

lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/PrincipalGrowth.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open _root_.Complex _root_.Filter _root_.Topology

lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := regularSeries_deriv_norm_small_power hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv

lemma horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,_root_.dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,_root_.dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,_root_.dist_zero_right] at this; linarith)

lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [Nat.cast_one,show (1:ℝ)+2=3 by norm_num] at hb
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := Complex.abs_im_le_norm (s-1)
      simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring

lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [Real.rpow_neg (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh

lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv

lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring

lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Complex.re_add_im z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := Real.one_le_rpow hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/RieszBounds.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open _root_.Complex _root_.Filter _root_.Topology

noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))

lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (z-w)
  rw [Complex.sub_re,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [Complex.abs_im_le_norm z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := Complex.abs_im_le_norm (z+1)
    simp only [Complex.add_im,Complex.one_im,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith

lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring

lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))

lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp

lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (((σ:ℂ)+I*t)-w)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]

lemma nonprincipal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,Real.rpow_neg hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/MellinSmoothing.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open _root_.Complex _root_.Real _root_.Set _root_.MeasureTheory _root_.Filter _root_.Topology

noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))

lemma hasMellin_rieszKernel {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh

lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]

lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm

lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1≤‖s+1‖ := by have h := Complex.re_le_norm (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith

lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb

lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]

lemma principal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := principal_deriv_growth hε hε1
  let K := 3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ := (|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

lemma primitive_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩ := principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [Nat.cast_one] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)

open scoped FourierTransform

lemma analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))

lemma vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv

noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))

lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))

lemma integrable_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) : Integrable g := by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma integral_norm_le_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) :
    ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t) := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb

lemma fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]

lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]

lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [ite_eq_right hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring

lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring

lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _

lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n

noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))

lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [ite_eq_right (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [ite_eq_right hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]

lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]

noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)

lemma hasMellin_poleRieszKernel {s : ℂ} (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁ := hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf

lemma poleRieszKernel_continuousAt {y : ℝ} (hy : 0<y) :
    ContinuousAt poleRieszKernel y := by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
  apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
  simp only [Complex.cpow_neg_one]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := Complex.continuous_ofReal.continuousAt
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')

lemma poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using Complex.re_le_norm ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))

lemma poleRiesz_mellinInv {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]

lemma poleRieszKernel_inv {x : ℝ} (hx : 1≤x) :
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x := one_div_pos.mpr hx0
  have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [Complex.cpow_neg_one,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring

lemma mellinInv_integrable {σ y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)) := by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc := he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]

lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/RieszDecay.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open _root_.Complex _root_.Real _root_.Set _root_.MeasureTheory _root_.Filter _root_.Topology

open scoped FourierTransform

noncomputable def logRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ := logRiesz (poleRemovedL χ) (σ+2*π*t*I)

lemma logRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring

lemma logRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  have he : logRieszVertical χ σ=(fun t : ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t

lemma logRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring

lemma logRieszVertical_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)

lemma logRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hi := logRieszVertical_integrable χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1/x))=Real.log x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (Real.log x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|Real.log x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(Real.log x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring

noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0

lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num

lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤Real.log n := by
  rw [primeCoefficients,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [hlog,he,characterMain]
  split_ifs <;> field_simp <;> ring

lemma logRiesz_verticalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ := by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi := (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I)) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi

lemma primeRiesz_mellinInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) := by
  have he : rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
    rw [←rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
      _ = _ := by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination -he

lemma primeRiesz_error_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n+1 := by
  obtain ⟨D,hD,hb⟩ := logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := primeRiesz_mellinInv χ hp hσ hσ2 (by linarith : 0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he' : rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n

lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have he : Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_Ioc] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,Finset.sum_union hd]
  have hs : (∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring

lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply Finset.sum_le_sum
      intro n hn'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)

lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn

lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp

lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/Real.log x)=Real.exp 1*x := by
  have hx0 : 0<x := by linarith
  have hlog : Real.log x≠0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_def_of_pos hx0]
  rw [mul_one_div_cancel hlog]
  ring

lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤Real.log x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*Real.exp 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hσ : 1<1+1/Real.log x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/Real.log x≤2 := by
    have : 1/Real.log x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/Real.log x)/(Real.log x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,Real.rpow_neg hlog.le,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := Nat.le_ceil a
      gcongr

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `OAI/NumberTheory/PrimeGaps/Main.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
namespace OAI

namespace LargePrimeGaps

open _root_.Complex _root_.Real _root_.Set _root_.MeasureTheory _root_.Filter _root_.Topology

lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤Real.log x → (Real.log x)^(2*A+2)≤x →
        (q:ℝ)≤(Real.log x)^B →
        ‖primeCharacterError x χ‖≤M*x*(Real.log x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := Real.log x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := Real.rpow_pos_of_pos hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := Real.one_le_rpow hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (Real.rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤Real.log (x+h) := Real.log_le_log hx0 hyx
  have hLy1 : 1≤Real.log (x+h) := hL.trans hLy
  have hLy2 : Real.log (x+h)≤2*L := by
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := Nat.cast_nonneg (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := Real.one_le_rpow hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(Real.log (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith : 0≤x+h)).mp (Finset.mem_Ioc.mp hn).2
    exact (primeCoefficients_norm_le χ n).trans ((Real.log_le_log hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈Finset.Ioc 0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  have hu := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←Real.rpow_add hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←Real.rpow_neg hL0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring

theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤Real.log x ∧ (Real.log x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [Real.rpow_one] using hp⟩
    rw [←Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog

end LargePrimeGaps

end OAI

end

/-! ### Upstream module `JSP000898/SmoothCount.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Smooth Integer Counts and Harmonic Prime Sums for `JSP-000898`

This module proves:
1. `harmonic_SpSet_upper`: `∑_{q ∈ SpSet p, q ≤ X} 1/q ≤ (1/2) log(log X) + C_p`.
2. `harmonic_SpSet_inter_upper`: `∑_{q ∈ SpSet p₁ ∩ SpSet p₂, q ≤ X} 1/q ≤ (1/4) log(log X) + C_{p₁, p₂}`
   for `p₁ ≠ p₂`.
3. `exists_smooth_lower_bound_divergent`: a lower bound `c(p) * (X / √(log X))` on squarefree
   `SpSet p`-smooth integers in `(1, X]` with `∑_{p ≡ 3 (mod 8), p ≥ 11} c(p) = +∞`.
-/

namespace JSP000898

open _root_.Filter _root_.Topology _root_.Set _root_.MeasureTheory _root_.Finset _root_.Real
open OAI.LargePrimeGaps
open scoped Classical

/-- The set of odd primes `q ≠ p` for which `-p` is a quadratic residue modulo `q`. -/
abbrev SpSet (p : ℕ) : Set ℕ :=
  {q | ∃ hq : q.Prime, q ≠ 2 ∧ q ≠ p ∧ @legendreSym q ⟨hq⟩ (-(p : ℤ)) = 1}

/-! ### Section 1: Quadratic Dirichlet character `χ_p` and characterization of `SpSet p` -/

/-- The quadratic Dirichlet character modulo a prime `p` lifted from `legendreSym p`. -/
private noncomputable def quadChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma quadChar_apply_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    quadChar p (a : ZMod p) = (legendreSym p a : ℂ) := by
  simp [quadChar, legendreSym]

private lemma quadChar_apply_nat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    quadChar p (n : ZMod p) = (legendreSym p (n : ℤ) : ℂ) := by
  simpa using quadChar_apply_int p (n : ℤ)

private lemma quadChar_sq_eq_one (p : ℕ) [Fact p.Prime] :
    (quadChar p) ^ 2 = 1 := by
  ext x
  rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
  simp only [quadChar, MulChar.ringHomComp_apply, Int.coe_castRingHom]
  have hx0 : (x : ZMod p) ≠ 0 := x.isUnit.ne_zero
  have hsq : quadraticChar (ZMod p) (x : ZMod p) * quadraticChar (ZMod p) (x : ZMod p) = 1 := by
    rcases quadraticChar_dichotomy hx0 with h | h <;> simp [h]
  exact_mod_cast hsq

private lemma legendreSym_two_of_mod_eight_eq_three {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    legendreSym p 2 = -1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_two hp2]
  have hmod : (p : ZMod 8) = 3 := by
    have : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
    rw [this, hp8]
    rfl
  rw [hmod]
  decide

private lemma quadChar_ne_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    quadChar p ≠ 1 := by
  intro h
  have hp2 : p ≠ 2 := by omega
  have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
    intro hd
    have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega)
  have hu : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hcop
  have h1 : quadChar p (2 : ZMod p) = 1 := by
    rw [h, MulChar.one_apply hu]
  have h2 : quadChar p (2 : ZMod p) = (-1 : ℂ) := by
    simpa [legendreSym_two_of_mod_eight_eq_three hp8] using quadChar_apply_nat p 2
  rw [h2] at h1
  norm_num at h1

private lemma quadChar_isPrimitive {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    (quadChar p).IsPrimitive := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd _ (quadChar p).conductor_dvd_level with h1 | hp'
  · exfalso
    exact quadChar_ne_one hp8 ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := quadChar p)).mpr h1)
  · exact hp'

private lemma legendreSym_neg_prime_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 3) (hq2 : q ≠ 2) :
    legendreSym q (-(p : ℤ)) = legendreSym p (q : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hq_odd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq2
  rw [show (-(p : ℤ)) = (-1 : ℤ) * (p : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one hq2,
    legendreSym.quadratic_reciprocity' hp2 hq2]
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hq4 with hq1 | hq3
  · have hχ : ZMod.χ₄ (q : ZMod 4) = 1 := by
      have : (q : ZMod 4) = ((q % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod q 4).symm
      rw [this, hq1]; decide
    have hpow : (-1 : ℤ) ^ (p / 2 * (q / 2)) = 1 := by
      rw [mul_comm, pow_mul, ZMod.neg_one_pow_div_two_of_one_mod_four hq1, one_pow]
    rw [hχ, hpow, one_mul, one_mul]
  · have hχ : ZMod.χ₄ (q : ZMod 4) = -1 := by
      have : (q : ZMod 4) = ((q % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod q 4).symm
      rw [this, hq3]; decide
    have hpow : (-1 : ℤ) ^ (p / 2 * (q / 2)) = -1 := by
      rw [pow_mul, ZMod.neg_one_pow_div_two_of_three_mod_four hp4,
        ZMod.neg_one_pow_div_two_of_three_mod_four hq3]
    rw [hχ, hpow]
    ring

private lemma quadChar_re_prime {p q : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3)
    (hq : q.Prime) (hqp : q ≠ p) :
    (if q ∈ SpSet p then (1 : ℝ) else 0) = (1 + (quadChar p (q : ZMod p)).re) / 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hval : (quadChar p (q : ZMod p)).re = (legendreSym p (q : ℤ) : ℝ) := by
    rw [quadChar_apply_nat]
    simp
  rw [hval]
  by_cases hq2 : q = 2
  · subst hq2
    have hnot : (2 : ℕ) ∉ SpSet p := by
      rintro ⟨_, h2, _, _⟩
      exact h2 rfl
    rw [ite_eq_right hnot]
    have h2 : legendreSym p ((2 : ℕ) : ℤ) = -1 := by
      simpa using legendreSym_two_of_mod_eight_eq_three hp8
    rw [h2]
    norm_num
  · have hleg : legendreSym q (-(p : ℤ)) = legendreSym p (q : ℤ) :=
      legendreSym_neg_prime_eq (by omega) hq2
    have hqne0 : ((q : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ q := by
        have h' : (q : ZMod p) = 0 := by simpa using hz
        exact (ZMod.natCast_eq_zero_iff q p).mp h'
      rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | hpeq
      · exact (Fact.out : p.Prime).ne_one h1
      · exact hqp hpeq.symm
    have hdich : legendreSym p (q : ℤ) = 1 ∨ legendreSym p (q : ℤ) = -1 := by
      rcases legendreSym.eq_one_or_neg_one p hqne0 with h | h
      · left; exact h
      · right; exact h
    rcases hdich with h1 | hm1
    · have hmem : q ∈ SpSet p := ⟨hq, hq2, hqp, by rw [hleg, h1]⟩
      rw [ite_eq_left hmem, h1]
      norm_num
    · have hnot : q ∉ SpSet p := by
        rintro ⟨_, _, _, h⟩
        rw [hleg, hm1] at h
        norm_num at h
      rw [ite_eq_right hnot, hm1]
      norm_num

private lemma indicator_SpSet_le {p q : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) (hq : q.Prime) :
    (if q ∈ SpSet p then (1 : ℝ) else 0) ≤ (1 + (quadChar p (q : ZMod p)).re) / 2 := by
  by_cases hqp : q = p
  · subst hqp
    have hnot : q ∉ SpSet q := by rintro ⟨_, _, hne, _⟩; exact hne rfl
    rw [ite_eq_right hnot, quadChar_apply_nat]
    have h0 : legendreSym q (q : ℤ) = 0 := (legendreSym.eq_zero_iff q (q : ℤ)).mpr (by simp)
    rw [h0]
    norm_num
  · exact le_of_eq (quadChar_re_prime hp8 hq hqp)

private lemma indicator_SpSet_inter_le {p₁ p₂ q : ℕ} [Fact p₁.Prime] [Fact p₂.Prime]
    (hp₁8 : p₁ % 8 = 3) (hp₂8 : p₂ % 8 = 3) (hq : q.Prime) :
    (if q ∈ SpSet p₁ ∩ SpSet p₂ then (1 : ℝ) else 0) ≤
      (1 + (quadChar p₁ (q : ZMod p₁)).re + (quadChar p₂ (q : ZMod p₂)).re +
        (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re) / 4 := by
  have him₁ : (quadChar p₁ (q : ZMod p₁)).im = 0 :=
    quadratic_character_im (quadChar_sq_eq_one p₁) _
  have him₂ : (quadChar p₂ (q : ZMod p₂)).im = 0 :=
    quadratic_character_im (quadChar_sq_eq_one p₂) _
  have hprod : (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re =
      (quadChar p₁ (q : ZMod p₁)).re * (quadChar p₂ (q : ZMod p₂)).re := by
    rw [productCharacter_apply, Complex.mul_re, him₁, him₂, mul_zero, sub_zero]
  rw [hprod]
  have h1 : 0 ≤ (1 + (quadChar p₁ (q : ZMod p₁)).re) / 2 := by
    have hb : |(quadChar p₁ (q : ZMod p₁)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((quadChar p₁).norm_le_one _)
    have := abs_le.mp hb
    linarith
  have h2 : 0 ≤ (1 + (quadChar p₂ (q : ZMod p₂)).re) / 2 := by
    have hb : |(quadChar p₂ (q : ZMod p₂)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((quadChar p₂).norm_le_one _)
    have := abs_le.mp hb
    linarith
  have hmul :
      ((1 + (quadChar p₁ (q : ZMod p₁)).re) / 2) * ((1 + (quadChar p₂ (q : ZMod p₂)).re) / 2) =
      (1 + (quadChar p₁ (q : ZMod p₁)).re + (quadChar p₂ (q : ZMod p₂)).re +
        (quadChar p₁ (q : ZMod p₁)).re * (quadChar p₂ (q : ZMod p₂)).re) / 4 := by ring
  rw [← hmul]
  by_cases hmem : q ∈ SpSet p₁ ∩ SpSet p₂
  · rw [ite_eq_left hmem]
    have hle1 : (1 : ℝ) ≤ (1 + (quadChar p₁ (q : ZMod p₁)).re) / 2 := by
      have := indicator_SpSet_le hp₁8 hq
      rwa [ite_eq_left hmem.1] at this
    have hle2 : (1 : ℝ) ≤ (1 + (quadChar p₂ (q : ZMod p₂)).re) / 2 := by
      have := indicator_SpSet_le hp₂8 hq
      rwa [ite_eq_left hmem.2] at this
    nlinarith
  · rw [ite_eq_right hmem]
    exact mul_nonneg h1 h2

/-! ### Section 2: Prime sum estimates from `siegelWalfisz` -/

/-- Real-valued prime Chebyshev sum weighted by a Dirichlet character. -/
private noncomputable def thetaChar {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (χ (q : ZMod d)).re * Real.log q

private lemma primeCharacterError_eventually_bound {d : ℕ} (hd : 0 < d)
    (χ : DirichletCharacter ℂ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ‖primeCharacterError x χ‖ ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := siegelWalfisz 2 1 (by norm_num) (by norm_num)
  refine ⟨M + 1, by linarith, ?_⟩
  have hcond_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hd
  have hcond_le : χ.conductor ≤ d := Nat.le_of_dvd hd χ.conductor_dvd_level
  have hev_log : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (4 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using eventually_log_rpow_le_rpow (4 : ℝ) (by norm_num : (0 : ℝ) < 1)
  have hev_d : ∀ᶠ x : ℝ in atTop, (d : ℝ) ≤ Real.log x := by
    filter_upwards [eventually_ge_atTop (Real.exp d)] with x hx
    rw [← Real.log_exp (d : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hev_c : ∀ᶠ x : ℝ in atTop,
      (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log d ≤ x / (Real.log x) ^ 2 := by
    filter_upwards [eventually_ge_atTop (max 2 (Real.exp (Real.log d / Real.log 2 + 1))),
      hev_log] with x hx hlog4
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxpos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnatlog : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := by
      by_cases hfl : ⌊x⌋₊ = 0
      · simp [hfl]; positivity
      · have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x := by
          calc (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊)
              = ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by norm_cast
            _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hfl
            _ ≤ x := Nat.floor_le hxpos.le
        have h1 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hpow
        exact (le_div_iff₀ hlog2_pos).mpr h1
    have hd_nonneg : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    have hbig : Real.log d / Real.log 2 ≤ Real.log x := by
      have h1 : Real.log d / Real.log 2 + 1 ≤ Real.log x := by
        rw [← Real.log_exp (Real.log d / Real.log 2 + 1)]
        exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
      linarith
    have hpow4 : (Real.log x) ^ 4 ≤ x := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hlog4
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    calc (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log d * (Real.log x) ^ 2
        ≤ (Real.log x / Real.log 2) * Real.log d * (Real.log x) ^ 2 := by gcongr
      _ = (Real.log d / Real.log 2) * (Real.log x) ^ 3 := by ring
      _ ≤ Real.log x * (Real.log x) ^ 3 := by gcongr
      _ = (Real.log x) ^ 4 := by ring
      _ ≤ x := hpow4
  filter_upwards [eventually_ge_atTop (max x₀ 2), hev_d, hev_c] with x hx hd_le hc
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcond_log : (χ.conductor : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (Nat.cast_le.mpr hcond_le).trans hd_le
  have hprim := hSW x hx0 χ.conductor hcond_pos hcond_log χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive
  have hrpow : (Real.log x) ^ (-(2 : ℝ)) = ((Real.log x) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hlog_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow, ← div_eq_mul_inv] at hprim
  have hle := primeCharacterError_le_primitive x hd χ
  calc ‖primeCharacterError x χ‖
      ≤ ‖primeCharacterError x χ.primitiveCharacter‖ + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log d := hle
    _ ≤ M * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := add_le_add hprim hc
    _ = (M + 1) * x / (Real.log x) ^ 2 := by ring

private lemma eventually_two_sqrt_mul_log_le :
    ∀ᶠ x : ℝ in atTop, 2 * Real.sqrt x * Real.log x ≤ x / (Real.log x) ^ 2 := by
  have hev := eventually_log_rpow_le_rpow (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [eventually_ge_atTop (16 : ℝ), hev] with x hx hlog
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h2le : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have : (2 : ℝ) ^ (4 : ℝ) ≤ x := by norm_num; linarith
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hpow3 : (Real.log x) ^ 3 ≤ x ^ (1 / 4 : ℝ) := by
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hlog
  rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
  calc 2 * Real.sqrt x * Real.log x * (Real.log x) ^ 2
      = 2 * Real.sqrt x * (Real.log x) ^ 3 := by ring
    _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : 2 * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2le (by positivity)
        exact mul_le_mul h1 hpow3 (by positivity) (by positivity)
    _ = x := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num

private lemma theta_sub_self_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hE⟩ := primeCharacterError_eventually_bound (d := 1) one_pos (1 : DirichletCharacter ℂ 1)
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hE, eventually_two_sqrt_mul_log_le] with x hx hEx hsq
  have hpsi : primeCharacterPrefix x (1 : DirichletCharacter ℂ 1) = (Chebyshev.psi x : ℂ) := by
    unfold primeCharacterPrefix Chebyshev.psi
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  have herr : |Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ 2 := by
    have : ‖primeCharacterError x (1 : DirichletCharacter ℂ 1)‖ = |Chebyshev.psi x - x| := by
      rw [primeCharacterError, ite_eq_left rfl, hpsi, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    linarith
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)
  calc |Chebyshev.theta x - x|
      = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by ring_nf
    _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
    _ ≤ C * x / (Real.log x) ^ 2 + 2 * Real.sqrt x * Real.log x := add_le_add herr hdiff
    _ ≤ C * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := add_le_add le_rfl hsq
    _ = (C + 1) * x / (Real.log x) ^ 2 := by ring

private lemma abs_re_prefix_sub_thetaChar_le {d : ℕ} (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 1 ≤ x) :
    |(primeCharacterPrefix x χ).re - thetaChar χ x| ≤ 2 * Real.sqrt x * Real.log x := by
  have hre : (primeCharacterPrefix x χ).re =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n := by
    unfold primeCharacterPrefix
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp
  have htheta : thetaChar χ x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
        (χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n := by
    unfold thetaChar
    apply Finset.sum_congr rfl
    intro q hq
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
  have hsplit : (primeCharacterPrefix x χ).re - thetaChar χ x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
        (χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n := by
    rw [hre, htheta, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime]
    ring
  have hpsi_sub : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    have h1 : Chebyshev.theta x =
        ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
      unfold Chebyshev.theta
      apply Finset.sum_congr rfl
      intro q hq
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
    unfold Chebyshev.psi
    rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime]
    ring
  rw [hsplit]
  calc |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
          (χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n|
      ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
          |(χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
          ArithmeticFunction.vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n _
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))
    _ = Chebyshev.psi x - Chebyshev.theta x := hpsi_sub.symm
    _ ≤ |Chebyshev.psi x - Chebyshev.theta x| := le_abs_self _
    _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx

private lemma thetaChar_bound {d : ℕ} (hd : 0 < d) {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |thetaChar χ x| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hE⟩ := primeCharacterError_eventually_bound hd χ
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hE, eventually_two_sqrt_mul_log_le] with x hx hEx hsq
  have h1 : |(primeCharacterPrefix x χ).re| ≤ C * x / (Real.log x) ^ 2 := by
    have : primeCharacterError x χ = primeCharacterPrefix x χ := by
      simp [primeCharacterError, hχ]
    rw [this] at hEx
    exact (Complex.abs_re_le_norm _).trans hEx
  have h2 := abs_re_prefix_sub_thetaChar_le χ (by linarith : 1 ≤ x)
  calc |thetaChar χ x|
      = |(primeCharacterPrefix x χ).re - ((primeCharacterPrefix x χ).re - thetaChar χ x)| := by
          ring_nf
    _ ≤ |(primeCharacterPrefix x χ).re| + |(primeCharacterPrefix x χ).re - thetaChar χ x| :=
          abs_sub _ _
    _ ≤ C * x / (Real.log x) ^ 2 + 2 * Real.sqrt x * Real.log x := add_le_add h1 h2
    _ ≤ C * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := add_le_add le_rfl hsq
    _ = (C + 1) * x / (Real.log x) ^ 2 := by ring

/-! ### Section 3: Abel summation for prime harmonic sums and character-twisted harmonic sums -/

/-- The Abel weight function `t ↦ (t * log t)⁻¹`. -/
private noncomputable def invMulLog (t : ℝ) : ℝ :=
  (t * Real.log t)⁻¹

private lemma hasDerivAt_invMulLog {t : ℝ} (ht : 1 < t) :
    HasDerivAt invMulLog (-(Real.log t + 1) / (t * Real.log t) ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hprod_ne : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog_pos.ne'
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
    have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)
    convert h using 1
    field_simp
  exact h1.inv hprod_ne

private lemma deriv_invMulLog {t : ℝ} (ht : 1 < t) :
    deriv invMulLog t = -(Real.log t + 1) / (t * Real.log t) ^ 2 :=
  (hasDerivAt_invMulLog ht).deriv

private lemma continuousOn_deriv_invMulLog {a : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv invMulLog) (Set.Ici a) := by
  have hcont : ContinuousOn (fun t : ℝ => -(Real.log t + 1) / (t * Real.log t) ^ 2) (Set.Ici a) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((Real.continuousOn_log.mono fun t ht => by
        have : a ≤ t := ht; exact ne_of_gt (by linarith)).add continuousOn_const).neg
    · exact (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by
        have : a ≤ t := ht; exact ne_of_gt (by linarith))).pow 2
    · intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le ha ht
      exact pow_ne_zero 2 (mul_ne_zero (by linarith) (Real.log_pos ht1).ne')
  exact hcont.congr fun t ht => deriv_invMulLog (lt_of_lt_of_le ha ht)

private lemma abs_deriv_invMulLog_le {t : ℝ} (ht : 3 ≤ t) :
    |deriv invMulLog t| ≤ 2 / (t ^ 2 * Real.log t) := by
  have ht1 : 1 < t := by linarith
  have hlog1 : 1 ≤ Real.log t := by
    have he : Real.exp 1 ≤ t := (Real.exp_one_lt_d9.le).trans (by linarith)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hlog0 : 0 < Real.log t := by linarith
  have ht0 : 0 < t := by linarith
  rw [deriv_invMulLog ht1, abs_div, abs_neg, abs_of_pos (by linarith : 0 < Real.log t + 1),
    abs_of_pos (sq_pos_of_pos (mul_pos ht0 hlog0))]
  rw [div_le_div_iff₀ (sq_pos_of_pos (mul_pos ht0 hlog0)) (mul_pos (sq_pos_of_pos ht0) hlog0)]
  nlinarith [sq_pos_of_pos ht0]

private lemma integral_inv_mul_log_cube {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (t * (Real.log t) ^ 3)⁻¹ =
      (2 * (Real.log a) ^ 2)⁻¹ - (2 * (Real.log b) ^ 2)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(2 * (Real.log x) ^ 2)⁻¹) ((t * (Real.log t) ^ 3)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt (fun x : ℝ => 2 * (Real.log x) ^ 2) (4 * Real.log t * t⁻¹) t := by
      have hsq := (Real.hasDerivAt_log ht0).pow 2
      convert hsq.const_mul 2 using 1
      ring
    have h2 := (h1.inv (by positivity : 2 * (Real.log t) ^ 2 ≠ 0)).neg
    convert h2 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 3)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
        ne_of_gt (by linarith [ht.1])).pow 3)
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact mul_ne_zero (by linarith) (pow_ne_zero 3 (Real.log_pos ht1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

private lemma integrableOn_inv_mul_log_cube {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 3)⁻¹) (Set.Ioi a) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((2 * (Real.log a) ^ 2)⁻¹) a ?_
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop) ?_
  · intro b
    by_cases hab : a ≤ b
    · have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 3)⁻¹) (Set.Icc a b) := by
        refine ContinuousOn.inv₀ ?_ ?_
        · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
            ne_of_gt (by linarith [ht.1])).pow 3)
        · intro t ht
          have ht1 : 1 < t := by linarith [ht.1]
          exact mul_ne_zero (by linarith) (pow_ne_zero 3 (Real.log_pos ht1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · simp only [id_eq]
      rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hab)]
      exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop a] with b hab
    simp only [id_eq]
    have hnn : ∀ t ∈ Set.Ioc a b, 0 ≤ (t * (Real.log t) ^ 3)⁻¹ := by
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hlog0 : 0 < Real.log t := Real.log_pos ht1
      positivity
    rw [intervalIntegral.integral_of_le hab]
    calc ∫ t in Set.Ioc a b, ‖(t * (Real.log t) ^ 3)⁻¹‖
        = ∫ t in Set.Ioc a b, (t * (Real.log t) ^ 3)⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          rw [Real.norm_of_nonneg (hnn t ht)]
      _ = ∫ t in a..b, (t * (Real.log t) ^ 3)⁻¹ := (intervalIntegral.integral_of_le hab).symm
      _ = (2 * (Real.log a) ^ 2)⁻¹ - (2 * (Real.log b) ^ 2)⁻¹ :=
          integral_inv_mul_log_cube ha hab
      _ ≤ (2 * (Real.log a) ^ 2)⁻¹ := by
          have hb1 : 1 < b := by linarith
          have hlogb : 0 < Real.log b := Real.log_pos hb1
          have : 0 ≤ (2 * (Real.log b) ^ 2)⁻¹ := by positivity
          linarith

private lemma integral_deriv_invMulLog_mul_self {b : ℝ} (hb : 2 ≤ b) :
    -(∫ t in Set.Ioc (2 : ℝ) b, deriv invMulLog t * t) =
      Real.log (Real.log b) - Real.log (Real.log 2) - (Real.log b)⁻¹ + (Real.log 2)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) b,
      HasDerivAt (fun x : ℝ => Real.log (Real.log x) - (Real.log x)⁻¹) (-(deriv invMulLog t * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have h1 := (Real.hasDerivAt_log ht0).log hlog_pos.ne'
    have h2 := (Real.hasDerivAt_log ht0).inv hlog_pos.ne'
    convert h1.sub h2 using 1
    rw [deriv_invMulLog ht1]
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => -(deriv invMulLog t * t)) (Set.uIcc (2 : ℝ) b) := by
    rw [Set.uIcc_of_le hb]
    exact (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
      (Set.Icc_subset_Ici_self)).mul continuousOn_id).neg
  rw [← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- Harmonic sum of primes up to `X` satisfies `∑_{q ≤ X} 1/q = log(log X) + O(1)`. -/
private lemma harmonic_primes_asymp :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
      |(∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) - Real.log (Real.log X)| ≤ C := by
  obtain ⟨K, hK, htheta⟩ := theta_sub_self_bound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp htheta
  let T : ℝ := max T₀ 3
  have hT2 : 2 ≤ T := le_trans (by norm_num) (le_max_right T₀ 3)
  have hT3 : 3 ≤ T := le_max_right T₀ 3
  have hTT₀ : T₀ ≤ T := le_max_left T₀ 3
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hsum_fc : ∀ X : ℝ,
      ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, invMulLog k * c k =
        ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ := by
    intro X
    rw [Finset.sum_filter]
    have h0 : (0 : ℕ) ∈ Finset.Icc 0 ⌊X⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    have hc0 : invMulLog (0 : ℕ) * c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
    have hIoc : Finset.Ioc 0 ⌊X⌋₊ = Finset.Icc 1 ⌊X⌋₊ := rfl
    rw [hIoc]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp only [c, ite_eq_left hk, invMulLog]
      have hklog : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne_zero
      field_simp
    · simp [c, ite_eq_right hk]
  let I₀ : ℝ := ∫ t in Set.Ioc (2 : ℝ) T, |deriv invMulLog t * (Chebyshev.theta t - t)|
  let C : ℝ := |Real.log (Real.log 2)| + (Real.log 2)⁻¹ + 1 + 2 + I₀ +
    2 * K * (2 * (Real.log T) ^ 2)⁻¹
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max T (Real.exp (K + 1)))] with X hX
  have hXT : T ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ≤ X := hT2.trans hXT
  have hXpos : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    have : K + 1 ≤ Real.log X := by
      rw [← Real.log_exp (K + 1)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hAbel := sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c]) X
    (fun t ht => (hasDerivAt_invMulLog (by linarith [ht.1])).differentiableAt)
    (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
      Set.Icc_subset_Ici_self).integrableOn_Icc)
  rw [hsum_fc X, hsum_c X] at hAbel
  simp_rw [hsum_c] at hAbel
  have hint_t : IntegrableOn (fun t : ℝ => deriv invMulLog t * t) (Set.Ioc 2 X) := by
    have hc : ContinuousOn (fun t : ℝ => deriv invMulLog t * t) (Set.Icc 2 X) :=
      ((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
        Set.Icc_subset_Ici_self).mul continuousOn_id
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_theta : IntegrableOn (fun t : ℝ => deriv invMulLog t * Chebyshev.theta t) (Set.Ioc 2 X) := by
    have h := integrableOn_mul_sum_Icc c (b := X) (m := 0) (by norm_num : (0 : ℝ) ≤ 2)
      (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
        Set.Icc_subset_Ici_self).integrableOn_Icc)
    simpa only [hsum_c] using h.mono_set Set.Ioc_subset_Icc_self
  have hint_err : IntegrableOn (fun t : ℝ => deriv invMulLog t * (Chebyshev.theta t - t)) (Set.Ioc 2 X) := by
    convert hint_theta.sub hint_t using 1
    ext t
    simp only [Pi.sub_apply]
    ring
  have hsplit_int :
      ∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * Chebyshev.theta t =
        (∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * t) +
        (∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t)) := by
    rw [← integral_add hint_t hint_err]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  rw [hsplit_int] at hAbel
  have hmain := integral_deriv_invMulLog_mul_self hX2
  have hrewrite :
      (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) - Real.log (Real.log X) =
        invMulLog X * Chebyshev.theta X - Real.log (Real.log 2) - (Real.log X)⁻¹ + (Real.log 2)⁻¹ -
          ∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t) := by
    linarith
  rw [hrewrite]
  -- Bound the boundary term `invMulLog X * theta X`
  have hbdry : |invMulLog X * Chebyshev.theta X| ≤ 2 := by
    have hnn : 0 ≤ invMulLog X * Chebyshev.theta X := by
      unfold invMulLog
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hXpos.le hlogX_pos.le)) (Chebyshev.theta_nonneg X)
    rw [abs_of_nonneg hnn]
    unfold invMulLog
    have hth : Chebyshev.theta X ≤ Real.log 4 * X := Chebyshev.theta_le_log4_mul_x hXpos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
        rw [← Real.exp_nat_mul] at this
        norm_num at this
        exact this
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    calc (X * Real.log X)⁻¹ * Chebyshev.theta X
        ≤ (X * Real.log X)⁻¹ * (Real.log 4 * X) := by gcongr
      _ = Real.log 4 / Real.log X := by field_simp
      _ ≤ 2 / 1 := div_le_div₀ (by norm_num) hlog4 zero_lt_one hlogX
      _ = 2 := by norm_num
  -- Bound the error integral on (2, X] = (2, T] ∪ (T, X]
  have hint_err_1 : IntegrableOn (fun t : ℝ => deriv invMulLog t * (Chebyshev.theta t - t)) (Set.Ioc 2 T) :=
    hint_err.mono_set (Set.Ioc_subset_Ioc_right hXT)
  have hint_err_2 : IntegrableOn (fun t : ℝ => deriv invMulLog t * (Chebyshev.theta t - t)) (Set.Ioc T X) :=
    hint_err.mono_set (Set.Ioc_subset_Ioc_left hT2)
  have hunion : Set.Ioc (2 : ℝ) X = Set.Ioc 2 T ∪ Set.Ioc T X := (Set.Ioc_union_Ioc_eq_Ioc hT2 hXT).symm
  have hdisj : Disjoint (Set.Ioc (2 : ℝ) T) (Set.Ioc T X) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have herr_split :
      ∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t) =
        (∫ t in Set.Ioc (2 : ℝ) T, deriv invMulLog t * (Chebyshev.theta t - t)) +
        (∫ t in Set.Ioc T X, deriv invMulLog t * (Chebyshev.theta t - t)) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_err_1 hint_err_2]
  have herr_1_le : |∫ t in Set.Ioc (2 : ℝ) T, deriv invMulLog t * (Chebyshev.theta t - t)| ≤ I₀ := by
    simpa only [I₀, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := fun t => deriv invMulLog t * (Chebyshev.theta t - t))
  have herr_2_le :
      |∫ t in Set.Ioc T X, deriv invMulLog t * (Chebyshev.theta t - t)| ≤
        2 * K * (2 * (Real.log T) ^ 2)⁻¹ := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * K * (t * (Real.log t) ^ 3)⁻¹) (Set.Ioc T X) :=
      ((integrableOn_inv_mul_log_cube hT2).mono_set Set.Ioc_subset_Ioi_self).const_mul (2 * K)
    calc |∫ t in Set.Ioc T X, deriv invMulLog t * (Chebyshev.theta t - t)|
        ≤ ∫ t in Set.Ioc T X, |deriv invMulLog t * (Chebyshev.theta t - t)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun t => deriv invMulLog t * (Chebyshev.theta t - t))
      _ ≤ ∫ t in Set.Ioc T X, 2 * K * (t * (Real.log t) ^ 3)⁻¹ := by
          refine setIntegral_mono_on hint_err_2.norm hdom measurableSet_Ioc fun t ht => ?_
          have htT : T ≤ t := ht.1.le
          have ht3 : 3 ≤ t := hT3.trans htT
          have ht0 : 0 < t := by linarith
          have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
          rw [abs_mul]
          calc |deriv invMulLog t| * |Chebyshev.theta t - t|
              ≤ (2 / (t ^ 2 * Real.log t)) * (K * t / (Real.log t) ^ 2) :=
                mul_le_mul (abs_deriv_invMulLog_le ht3) (hT₀ t (hTT₀.trans htT))
                  (abs_nonneg _) (by positivity)
            _ = 2 * K * (t * (Real.log t) ^ 3)⁻¹ := by field_simp
      _ = 2 * K * ∫ t in T..X, (t * (Real.log t) ^ 3)⁻¹ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hXT]
      _ = 2 * K * ((2 * (Real.log T) ^ 2)⁻¹ - (2 * (Real.log X) ^ 2)⁻¹) := by
          rw [integral_inv_mul_log_cube hT2 hXT]
      _ ≤ 2 * K * (2 * (Real.log T) ^ 2)⁻¹ := by
          have : 0 ≤ (2 * (Real.log X) ^ 2)⁻¹ := by positivity
          nlinarith
  have hinvX : |(Real.log X)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hlogX_pos)]
    exact inv_le_one_of_one_le₀ hlogX
  have hinv2 : |(Real.log 2)⁻¹| = (Real.log 2)⁻¹ :=
    abs_of_pos (inv_pos.mpr (Real.log_pos (by norm_num)))
  have herr_tot :
      |∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t)| ≤
        I₀ + 2 * K * (2 * (Real.log T) ^ 2)⁻¹ := by
    rw [herr_split]
    exact (abs_add_le _ _).trans (add_le_add herr_1_le herr_2_le)
  have htri :
      |invMulLog X * Chebyshev.theta X - Real.log (Real.log 2) - (Real.log X)⁻¹ + (Real.log 2)⁻¹ -
          ∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t)| ≤
        |invMulLog X * Chebyshev.theta X| + |Real.log (Real.log 2)| + |(Real.log X)⁻¹| +
          |(Real.log 2)⁻¹| +
          |∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t)| := by
    have h1 := abs_sub (invMulLog X * Chebyshev.theta X - Real.log (Real.log 2) - (Real.log X)⁻¹ + (Real.log 2)⁻¹)
      (∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t))
    have h2 := abs_add_le (invMulLog X * Chebyshev.theta X - Real.log (Real.log 2) - (Real.log X)⁻¹) (Real.log 2)⁻¹
    have h3 := abs_sub (invMulLog X * Chebyshev.theta X - Real.log (Real.log 2)) (Real.log X)⁻¹
    have h4 := abs_sub (invMulLog X * Chebyshev.theta X) (Real.log (Real.log 2))
    linarith
  dsimp only [C]
  linarith

/-- For any non-trivial Dirichlet character `χ` mod `d > 0`, the twisted prime harmonic sum
`∑_{q ≤ X} (χ q).re / q` converges to a finite real limit as `X → ∞`. -/
private lemma harmonic_char_tendsto {d : ℕ} (hd : 0 < d) {χ : DirichletCharacter ℂ d}
    (hχ : χ ≠ 1) :
    ∃ L : ℝ, Tendsto
      (fun X : ℝ => ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (χ (q : ZMod d)).re * (q : ℝ)⁻¹)
      atTop (𝓝 L) := by
  obtain ⟨K, hK, htheta⟩ := thetaChar_bound hd hχ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp htheta
  let T : ℝ := max T₀ 3
  have hT2 : 2 ≤ T := le_trans (by norm_num) (le_max_right T₀ 3)
  have hT3 : 3 ≤ T := le_max_right T₀ 3
  have hTT₀ : T₀ ≤ T := le_max_left T₀ 3
  let c : ℕ → ℝ := fun k => if k.Prime then (χ (k : ZMod d)).re * Real.log k else 0
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = thetaChar χ t := by
    intro t
    unfold thetaChar
    rw [Finset.sum_filter, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    have hc0 : c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
  have hsum_fc : ∀ X : ℝ,
      ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, invMulLog k * c k =
        ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (χ (q : ZMod d)).re * (q : ℝ)⁻¹ := by
    intro X
    rw [Finset.sum_filter, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    have hc0 : invMulLog (0 : ℕ) * c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
    have hIoc : Finset.Ioc 0 ⌊X⌋₊ = Finset.Icc 1 ⌊X⌋₊ := rfl
    rw [hIoc]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp only [c, ite_eq_left hk, invMulLog]
      have hklog : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne_zero
      field_simp
    · simp [c, ite_eq_right hk]
  -- Integrability of `deriv invMulLog t * thetaChar χ t` on `Ioi 2`
  have hint_loc : ∀ b : ℝ, 2 ≤ b →
      IntegrableOn (fun t : ℝ => deriv invMulLog t * thetaChar χ t) (Set.Ioc 2 b) := by
    intro b _
    have h := integrableOn_mul_sum_Icc c (m := 0) (by norm_num : (0 : ℝ) ≤ 2)
      (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
        Set.Icc_subset_Ici_self).integrableOn_Icc (b := b))
    simpa only [hsum_c] using h.mono_set Set.Ioc_subset_Icc_self
  have hint_tail : IntegrableOn (fun t : ℝ => deriv invMulLog t * thetaChar χ t) (Set.Ioi T) := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * K * (t * (Real.log t) ^ 3)⁻¹) (Set.Ioi T) :=
      (integrableOn_inv_mul_log_cube hT2).const_mul (2 * K)
    have hmeas : AEStronglyMeasurable (fun t : ℝ => deriv invMulLog t * thetaChar χ t)
        (volume.restrict (Set.Ioi T)) := by
      have hloc := locallyIntegrableOn_mul_sum_Icc c (m := 0) (by linarith : (0 : ℝ) ≤ T)
        ((continuousOn_deriv_invMulLog (by linarith : (1 : ℝ) < T)).locallyIntegrableOn
          measurableSet_Ici)
      have hloc' : LocallyIntegrableOn (fun t : ℝ => deriv invMulLog t * thetaChar χ t) (Set.Ici T) := by
        simpa only [hsum_c] using hloc
      exact (hloc'.aestronglyMeasurable).mono_set Set.Ioi_subset_Ici_self
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htT : T ≤ t := le_of_lt ht
    have ht3 : 3 ≤ t := hT3.trans htT
    have ht0 : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    calc |deriv invMulLog t| * |thetaChar χ t|
        ≤ (2 / (t ^ 2 * Real.log t)) * (K * t / (Real.log t) ^ 2) :=
          mul_le_mul (abs_deriv_invMulLog_le ht3) (hT₀ t (hTT₀.trans htT))
            (abs_nonneg _) (by positivity)
      _ = 2 * K * (t * (Real.log t) ^ 3)⁻¹ := by field_simp
  have hint_all : IntegrableOn (fun t : ℝ => deriv invMulLog t * thetaChar χ t) (Set.Ioi 2) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT2]
    exact (hint_loc T hT2).union hint_tail
  refine ⟨-(∫ t in Set.Ioi (2 : ℝ), deriv invMulLog t * thetaChar χ t), ?_⟩
  have hbdry_tendsto : Tendsto (fun X : ℝ => invMulLog X * thetaChar χ X) atTop (𝓝 0) := by
    have hlim : Tendsto (fun X : ℝ => K / (Real.log X) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (show 3 ≠ 0 by norm_num)).comp Real.tendsto_log_atTop)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop T] with X hXT
    have hX3 : 3 ≤ X := hT3.trans hXT
    have hX0 : 0 < X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    unfold invMulLog
    rw [abs_of_pos (inv_pos.mpr (mul_pos hX0 hlogX))]
    calc (X * Real.log X)⁻¹ * |thetaChar χ X|
        ≤ (X * Real.log X)⁻¹ * (K * X / (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left (hT₀ X (hTT₀.trans hXT)) (by positivity)
      _ = K / (Real.log X) ^ 3 := by field_simp
  have hint_tendsto :
      Tendsto (fun X : ℝ => ∫ t in (2 : ℝ)..X, deriv invMulLog t * thetaChar χ t)
        atTop (𝓝 (∫ t in Set.Ioi (2 : ℝ), deriv invMulLog t * thetaChar χ t)) :=
    intervalIntegral_tendsto_integral_Ioi 2 hint_all tendsto_id
  have hsub := hbdry_tendsto.sub hint_tendsto
  rw [zero_sub] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX2
  have hAbel := sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c]) X
    (fun t ht => (hasDerivAt_invMulLog (by linarith [ht.1])).differentiableAt)
    (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
      Set.Icc_subset_Ici_self).integrableOn_Icc)
  rw [hsum_fc X, hsum_c X] at hAbel
  simp_rw [hsum_c] at hAbel
  rw [intervalIntegral.integral_of_le hX2, hAbel]

/-! ### Exported Theorems 1 & 2: Harmonic Sum Upper Bounds -/

/-- Upper bound `(1/2) log(log X) + C` on the harmonic sum of `SpSet p`. -/
theorem harmonic_SpSet_upper {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (_hp11 : 11 ≤ p) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in Filter.atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p), (q : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * Real.log (Real.log X) + C := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨C₀, hC₀⟩ := harmonic_primes_asymp
  obtain ⟨L, hL⟩ := harmonic_char_tendsto hp.pos (quadChar_ne_one hp8)
  have hL_bdd : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹ ≤
        L + 1 := by
    filter_upwards [hL.eventually (gt_mem_nhds (by linarith : L < L + 1))] with X hX
    exact hX.le
  refine ⟨(C₀ + L + 1) / 2, ?_⟩
  filter_upwards [hC₀, hL_bdd] with X hX0 hXL
  have h1 : ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p), (q : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) := by
    have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p) =
        ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter (· ∈ SpSet p) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hI, hS⟩ => ⟨⟨hI, hS.1⟩, hS⟩, fun ⟨⟨hI, _⟩, hS⟩ => ⟨hI, hS⟩⟩
    rw [hsub, Finset.sum_filter, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hqpos : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    calc (if q ∈ SpSet p then (q : ℝ)⁻¹ else 0)
        = (if q ∈ SpSet p then (1 : ℝ) else 0) * (q : ℝ)⁻¹ := by split_ifs <;> simp
      _ ≤ ((1 + (quadChar p (q : ZMod p)).re) / 2) * (q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (indicator_SpSet_le hp8 hqp) hqpos
      _ = (1 / 2 : ℝ) * ((q : ℝ)⁻¹ + (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) := by ring
  have h0' : ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      Real.log (Real.log X) + C₀ := by
    linarith [(abs_le.mp hX0).2]
  exact h1.trans (by linarith)

/-- Upper bound `(1/4) log(log X) + C` on the harmonic sum of `SpSet p₁ ∩ SpSet p₂` for `p₁ ≠ p₂`. -/
theorem harmonic_SpSet_inter_upper {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₁8 : p₁ % 8 = 3) (_hp₁11 : 11 ≤ p₁)
    (hp₂ : p₂.Prime) (hp₂8 : p₂ % 8 = 3) (_hp₂11 : 11 ≤ p₂)
    (hne : p₁ ≠ p₂) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in Filter.atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p₁ ∩ SpSet p₂), (q : ℝ)⁻¹ ≤
        (1 / 4 : ℝ) * Real.log (Real.log X) + C := by
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩
  have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  obtain ⟨C₀, hC₀⟩ := harmonic_primes_asymp
  obtain ⟨L₁, hL₁⟩ := harmonic_char_tendsto hp₁.pos (quadChar_ne_one hp₁8)
  obtain ⟨L₂, hL₂⟩ := harmonic_char_tendsto hp₂.pos (quadChar_ne_one hp₂8)
  have hprod_ne : productCharacter (quadChar p₁) (quadChar p₂) ≠ 1 :=
    productCharacter_ne_one_of_levels_ne (quadChar_isPrimitive hp₁8) (quadChar_isPrimitive hp₂8)
      (quadChar_sq_eq_one p₂) hne
  obtain ⟨L₁₂, hL₁₂⟩ := harmonic_char_tendsto (Nat.mul_pos hp₁.pos hp₂.pos) hprod_ne
  have hL₁_bdd : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (quadChar p₁ (q : ZMod p₁)).re * (q : ℝ)⁻¹ ≤ L₁ + 1 :=
    hL₁.eventually (gt_mem_nhds (by linarith : L₁ < L₁ + 1)) |>.mono fun _ h => h.le
  have hL₂_bdd : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (quadChar p₂ (q : ZMod p₂)).re * (q : ℝ)⁻¹ ≤ L₂ + 1 :=
    hL₂.eventually (gt_mem_nhds (by linarith : L₂ < L₂ + 1)) |>.mono fun _ h => h.le
  have hL₁₂_bdd : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re * (q : ℝ)⁻¹ ≤
        L₁₂ + 1 :=
    hL₁₂.eventually (gt_mem_nhds (by linarith : L₁₂ < L₁₂ + 1)) |>.mono fun _ h => h.le
  refine ⟨(C₀ + L₁ + L₂ + L₁₂ + 3) / 4, ?_⟩
  filter_upwards [hC₀, hL₁_bdd, hL₂_bdd, hL₁₂_bdd] with X hX0 hX1 hX2 hX12
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p₁ ∩ SpSet p₂) =
      ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter (· ∈ SpSet p₁ ∩ SpSet p₂) := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hI, hS⟩ => ⟨⟨hI, hS.1.1⟩, hS⟩, fun ⟨⟨hI, _⟩, hS⟩ => ⟨hI, hS⟩⟩
  have hle :
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p₁ ∩ SpSet p₂), (q : ℝ)⁻¹ ≤
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (quadChar p₁ (q : ZMod p₁)).re * (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (quadChar p₂ (q : ZMod p₂)).re * (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re * (q : ℝ)⁻¹) := by
    rw [hsub, Finset.sum_filter]
    have hrhs :
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (quadChar p₁ (q : ZMod p₁)).re * (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (quadChar p₂ (q : ZMod p₂)).re * (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re * (q : ℝ)⁻¹) =
        ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          ((1 + (quadChar p₁ (q : ZMod p₁)).re + (quadChar p₂ (q : ZMod p₂)).re +
            (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re) / 4) *
            (q : ℝ)⁻¹ := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hrhs]
    apply Finset.sum_le_sum
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hqpos : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    calc (if q ∈ SpSet p₁ ∩ SpSet p₂ then (q : ℝ)⁻¹ else 0)
        = (if q ∈ SpSet p₁ ∩ SpSet p₂ then (1 : ℝ) else 0) * (q : ℝ)⁻¹ := by split_ifs <;> simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (indicator_SpSet_inter_le hp₁8 hp₂8 hqp) hqpos
  have h0' : ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      Real.log (Real.log X) + C₀ := by
    linarith [(abs_le.mp hX0).2]
  exact hle.trans (by linarith)

/-! ### Section 4: Lower bound on `∑_{q ∈ SpSet p, q ≤ Y} 1/q` via Euler product, Abel limit, and Siegel -/

private lemma neg_log_one_sub_le {t : ℝ} (ht : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ t + 2 * t ^ 2 := by
  have h1 : 0 < 1 - t := by linarith
  have hlog : Real.log (1 - t)⁻¹ ≤ (1 - t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hdiff : (1 - t)⁻¹ - 1 - (t + 2 * t ^ 2) = t ^ 2 * (2 * t - 1) / (1 - t) := by
    field_simp
    ring
  have hnonpos : t ^ 2 * (2 * t - 1) / (1 - t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)) h1.le
  linarith

private lemma abs_neg_log_one_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |-Real.log (1 - t)| ≤ 2 * |t| := by
  have ht_le : t ≤ 1 / 2 := (abs_le.mp ht).2
  have ht_ge : -(1 / 2) ≤ t := (abs_le.mp ht).1
  have h1 : 0 < 1 - t := by linarith
  have hupper : -Real.log (1 - t) ≤ 2 * |t| := by
    calc -Real.log (1 - t) ≤ t + 2 * t ^ 2 := neg_log_one_sub_le ht_le
      _ ≤ |t| + 2 * (|t| * (1 / 2)) := by
          have hsq : t ^ 2 ≤ |t| * (1 / 2) := by
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_left ht (abs_nonneg t)
          linarith [le_abs_self t]
      _ = 2 * |t| := by ring
  have hlower : -(2 * |t|) ≤ -Real.log (1 - t) := by
    have hlog : Real.log (1 - t) ≤ (1 - t) - 1 := Real.log_le_sub_one_of_pos h1
    linarith [neg_abs_le t]
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma summable_primes_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun q : Nat.Primes => (q : ℝ) ^ (-σ)) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  have hsub : Summable (fun q : Nat.Primes => (((q : ℕ) : ℝ) ^ σ)⁻¹) :=
    hnat.comp_injective Subtype.val_injective
  refine hsub.congr fun q => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]

private lemma summable_tsum_primes_inv_sq_le :
    Summable (fun q : Nat.Primes => ((q : ℕ) : ℝ)⁻¹ ^ 2) ∧
      (∑' q : Nat.Primes, ((q : ℕ) : ℝ)⁻¹ ^ 2) ≤ 1 := by
  have h := summable_tsum_le_of_reciprocal_sq (fun q : Nat.Primes => (q : ℕ))
    Subtype.val_injective one_pos (fun q => q.2.one_lt)
    (fun q => ((q : ℕ) : ℝ)⁻¹ ^ 2) (K := 1) zero_le_one
    (fun _ => sq_nonneg _)
    (fun q => by rw [one_div, inv_pow])
  simpa using h

private lemma log_LFunction_re_le_tsum_primes {p : ℕ} [Fact p.Prime]
    {σ : ℝ} (hσ : 1 < σ) :
    Real.log ((quadChar p).LFunction (σ : ℂ)).re ≤
      (∑' q : Nat.Primes, (quadChar p ((q : ℕ) : ZMod p)).re * ((q : ℕ) : ℝ) ^ (-σ)) + 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hE : Complex.exp (∑' q : Nat.Primes,
      -Complex.log (1 - quadChar p (q : ℕ) * ((q : ℕ) : ℂ) ^ (-(σ : ℂ)))) =
      (quadChar p).LFunction (σ : ℂ) := by
    rw [DirichletCharacter.LFunction_eq_LSeries (quadChar p) hs]
    exact DirichletCharacter.LSeries_eulerProduct_exp_log (quadChar p) hs
  let t : Nat.Primes → ℝ := fun q => (quadChar p ((q : ℕ) : ZMod p)).re * ((q : ℕ) : ℝ) ^ (-σ)
  have ht_abs : ∀ q : Nat.Primes, |t q| ≤ ((q : ℕ) : ℝ) ^ (-σ) := by
    intro q
    dsimp only [t]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast q.2.pos) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      ((Complex.abs_re_le_norm _).trans ((quadChar p).norm_le_one _))
  have ht_half : ∀ q : Nat.Primes, |t q| ≤ 1 / 2 := by
    intro q
    apply (ht_abs q).trans
    have hq2 : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.two_le
    calc ((q : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hterm_eq : ∀ q : Nat.Primes,
      -Complex.log (1 - quadChar p (q : ℕ) * ((q : ℕ) : ℂ) ^ (-(σ : ℂ))) =
        ((-Real.log (1 - t q) : ℝ) : ℂ) := by
    intro q
    have him : (quadChar p ((q : ℕ) : ZMod p)).im = 0 :=
      quadratic_character_im (quadChar_sq_eq_one p) _
    have hχeq : quadChar p ((q : ℕ) : ZMod p) = ((quadChar p ((q : ℕ) : ZMod p)).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    have hcpow : ((q : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((q : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, show -(σ : ℂ) = ((-σ : ℝ) : ℂ) by simp,
        Complex.ofReal_cpow (Nat.cast_nonneg _)]
    have hsub : 1 - quadChar p (q : ℕ) * ((q : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((1 - t q : ℝ) : ℂ) := by
      rw [hχeq, hcpow]
      dsimp only [t]
      push_cast
      rfl
    have hpos : 0 ≤ 1 - t q := by linarith [(abs_le.mp (ht_half q)).2]
    rw [hsub, ← Complex.ofReal_log hpos]
    simp
  have hlog_eq : Real.log ((quadChar p).LFunction (σ : ℂ)).re =
      ∑' q : Nat.Primes, -Real.log (1 - t q) := by
    have hre : ((quadChar p).LFunction (σ : ℂ)).re =
        Real.exp (∑' q : Nat.Primes, -Real.log (1 - t q)) := by
      rw [← hE]
      simp_rw [hterm_eq]
      rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hre, Real.log_exp]
  rw [hlog_eq]
  have hsum_rpow : Summable (fun q : Nat.Primes => ((q : ℕ) : ℝ) ^ (-σ)) :=
    summable_primes_rpow_neg hσ
  have hsum_t : Summable t :=
    hsum_rpow.of_norm_bounded (fun q => by simpa [Real.norm_eq_abs] using ht_abs q)
  have hsum_log : Summable (fun q : Nat.Primes => -Real.log (1 - t q)) := by
    refine (hsum_rpow.mul_left 2).of_norm_bounded fun q => ?_
    rw [Real.norm_eq_abs]
    exact (abs_neg_log_one_sub_le (ht_half q)).trans
      (mul_le_mul_of_nonneg_left (ht_abs q) (by norm_num))
  have hsq_le : ∀ q : Nat.Primes, (t q) ^ 2 ≤ ((q : ℕ) : ℝ)⁻¹ ^ 2 := by
    intro q
    have h1 : |t q| ≤ ((q : ℕ) : ℝ)⁻¹ := by
      apply (ht_abs q).trans
      have hq1 : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_le
      calc ((q : ℕ) : ℝ) ^ (-σ) ≤ ((q : ℕ) : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
        _ = ((q : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
    rw [← sq_abs (t q)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsum_sq : Summable (fun q : Nat.Primes => 2 * (t q) ^ 2) :=
    (summable_tsum_primes_inv_sq_le.1.mul_left 2).of_nonneg_of_le
      (fun q => by positivity) (fun q => mul_le_mul_of_nonneg_left (hsq_le q) (by norm_num))
  have htsum_sq_le : (∑' q : Nat.Primes, 2 * (t q) ^ 2) ≤ 2 := by
    calc ∑' q : Nat.Primes, 2 * (t q) ^ 2
        ≤ ∑' q : Nat.Primes, 2 * ((q : ℕ) : ℝ)⁻¹ ^ 2 :=
          hsum_sq.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_left (hsq_le q) (by norm_num))
            (summable_tsum_primes_inv_sq_le.1.mul_left 2)
      _ = 2 * ∑' q : Nat.Primes, ((q : ℕ) : ℝ)⁻¹ ^ 2 := tsum_mul_left
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left summable_tsum_primes_inv_sq_le.2 (by norm_num)
      _ = 2 := by ring
  calc ∑' q : Nat.Primes, -Real.log (1 - t q)
      ≤ ∑' q : Nat.Primes, (t q + 2 * (t q) ^ 2) :=
        hsum_log.tsum_le_tsum (fun q => neg_log_one_sub_le (abs_le.mp (ht_half q)).2)
          (hsum_t.add hsum_sq)
    _ = (∑' q : Nat.Primes, t q) + (∑' q : Nat.Primes, 2 * (t q) ^ 2) :=
        hsum_t.tsum_add hsum_sq
    _ ≤ (∑' q : Nat.Primes, t q) + 2 := add_le_add le_rfl htsum_sq_le

private lemma telescoping_diff_sum (c b : ℕ → ℝ) (M : ℕ) :
    ∀ N : ℕ, M ≤ N →
      ∑ k ∈ Finset.Icc M N, (c k - c (k - 1)) * b k =
        c N * b N - c (M - 1) * b M + ∑ k ∈ Finset.Ico M N, c k * (b k - b (k + 1)) := by
  intro N hMN
  induction N, hMN using Nat.le_induction with
  | base =>
    simp
    ring
  | succ N hMN ih =>
    have hIcc : Finset.Icc M (N + 1) = insert (N + 1) (Finset.Icc M N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 1 ∉ Finset.Icc M N := by simp
    have hIco : Finset.Ico M (N + 1) = insert N (Finset.Ico M N) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot' : N ∉ Finset.Ico M N := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, hIco, Finset.sum_insert hnot']
    simp only [Nat.add_sub_cancel]
    ring

private lemma telescoping_sub_Ico (b : ℕ → ℝ) (M : ℕ) :
    ∀ N : ℕ, M ≤ N →
      ∑ k ∈ Finset.Ico M N, (b k - b (k + 1)) = b M - b N := by
  intro N hMN
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    have hIco : Finset.Ico M (N + 1) = insert N (Finset.Ico M N) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    ring

/-- Abel's limit theorem for a Dirichlet series `∑ a_k k^{-(σ-1)}` with `|a_k| ≤ 1/k` and
convergent partial sums `∑_{k < N} a_k → L`. -/
private lemma abel_dirichlet_limit {a : ℕ → ℝ} {L : ℝ} (ha0 : a 0 = 0)
    (hbdd : ∀ k : ℕ, |a k| ≤ (k : ℝ)⁻¹)
    (htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k) atTop (𝓝 L)) :
    Tendsto (fun σ : ℝ => ∑' k : ℕ, a k * (k : ℝ) ^ (-(σ - 1))) (𝓝[>] 1) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε5 : 0 < ε / 5 := by linarith
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / 5) hε5
  let M : ℕ := max M₀ 2
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_right M₀ 2)
  have hMM₀ : M₀ ≤ M := le_max_left M₀ 2
  let c : ℕ → ℝ := fun n => (∑ k ∈ Finset.range (n + 1), a k) - L
  have hc_bound : ∀ n : ℕ, M - 1 ≤ n → |c n| ≤ ε / 5 := by
    intro n hn
    have hn1 : M₀ ≤ n + 1 := by omega
    have h := hM₀ (n + 1) hn1
    rw [Real.dist_eq] at h
    exact h.le
  have hhead_tend :
      Tendsto (fun σ : ℝ => ∑ k ∈ Finset.range M, a k * (k : ℝ) ^ (-(σ - 1)))
        (𝓝[>] 1) (𝓝 (∑ k ∈ Finset.range M, a k)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [ha0]
    · have h1 : ContinuousAt (fun σ : ℝ => -(σ - 1)) 1 :=
        (continuousAt_id.sub continuousAt_const).neg
      have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have h2 : ContinuousAt (fun σ : ℝ => a k * (k : ℝ) ^ (-(σ - 1))) 1 :=
        continuousAt_const.mul (ContinuousAt.rpow continuousAt_const h1 (Or.inl hkpos.ne'))
      simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
  have hhead_ev := (Metric.tendsto_nhds.mp hhead_tend) (ε / 5) hε5
  filter_upwards [self_mem_nhdsWithin, hhead_ev] with σ hσ hhead
  have hσ1 : 1 < σ := hσ
  have hδ : 0 < σ - 1 := sub_pos.mpr hσ1
  let b : ℕ → ℝ := fun k => (k : ℝ) ^ (-(σ - 1))
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hb_le_one : ∀ k : ℕ, 1 ≤ k → b k ≤ 1 := by
    intro k hk
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by linarith)
  have hb_anti : ∀ k : ℕ, 1 ≤ k → b (k + 1) ≤ b k := by
    intro k hk
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
      (by exact_mod_cast Nat.le_succ k) (by linarith)
  -- Summability of `a k * b k`
  have hsum_ab : Summable (fun k : ℕ => a k * b k) := by
    have hnat : Summable (fun k : ℕ => ((k : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ1
    refine hnat.of_norm_bounded fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg k)]
    by_cases hk : k = 0
    · subst hk; simp [ha0]; positivity
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      calc |a k| * b k ≤ (k : ℝ)⁻¹ * (k : ℝ) ^ (-(σ - 1)) :=
            mul_le_mul_of_nonneg_right (hbdd k) (hb_nonneg k)
        _ = (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (-(σ - 1)) := by rw [Real.rpow_neg_one]
        _ = (k : ℝ) ^ (-σ) := by rw [← Real.rpow_add hkpos]; congr 1; ring
        _ = ((k : ℝ) ^ σ)⁻¹ := Real.rpow_neg hkpos.le σ
  -- Tail bound via partial summation
  have htail_N : ∀ N : ℕ, M ≤ N →
      |∑ k ∈ Finset.Icc M N, a k * b k| ≤ 3 * (ε / 5) := by
    intro N hMN
    have hrew : ∑ k ∈ Finset.Icc M N, a k * b k =
        ∑ k ∈ Finset.Icc M N, (c k - c (k - 1)) * b k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := le_trans hM1 (Finset.mem_Icc.mp hk).1
      have hdiff : c k - c (k - 1) = a k := by
        dsimp only [c]
        have : k - 1 + 1 = k := Nat.sub_add_cancel hk1
        rw [this, Finset.sum_range_succ]
        ring
      rw [hdiff]
    rw [hrew, telescoping_diff_sum c b M N hMN]
    have hN1 : 1 ≤ N := hM1.trans hMN
    have h1 : |c N * b N| ≤ ε / 5 := by
      rw [abs_mul, abs_of_nonneg (hb_nonneg N)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb_le_one N hN1)).trans
        (hc_bound N (by omega))
    have h2 : |c (M - 1) * b M| ≤ ε / 5 := by
      rw [abs_mul, abs_of_nonneg (hb_nonneg M)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb_le_one M hM1)).trans
        (hc_bound (M - 1) le_rfl)
    have h3 : |∑ k ∈ Finset.Ico M N, c k * (b k - b (k + 1))| ≤ ε / 5 := by
      calc |∑ k ∈ Finset.Ico M N, c k * (b k - b (k + 1))|
          ≤ ∑ k ∈ Finset.Ico M N, |c k * (b k - b (k + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico M N, (ε / 5) * (b k - b (k + 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
            have hsub_nn : 0 ≤ b k - b (k + 1) := sub_nonneg.mpr (hb_anti k (hM1.trans hkM))
            rw [abs_mul, abs_of_nonneg hsub_nn]
            exact mul_le_mul_of_nonneg_right (hc_bound k (by omega)) hsub_nn
        _ = (ε / 5) * ∑ k ∈ Finset.Ico M N, (b k - b (k + 1)) := (Finset.mul_sum _ _ _).symm
        _ = (ε / 5) * (b M - b N) := by rw [telescoping_sub_Ico b M N hMN]
        _ ≤ (ε / 5) * 1 := by
            have : b M - b N ≤ 1 := by linarith [hb_le_one M hM1, hb_nonneg N]
            exact mul_le_mul_of_nonneg_left this hε5.le
        _ = ε / 5 := mul_one _
    have htri := abs_add_le (c N * b N - c (M - 1) * b M)
      (∑ k ∈ Finset.Ico M N, c k * (b k - b (k + 1)))
    have htri' := abs_sub (c N * b N) (c (M - 1) * b M)
    linarith
  have htail_tsum :
      |(∑' k : ℕ, a k * b k) - ∑ k ∈ Finset.range M, a k * b k| ≤ 3 * (ε / 5) := by
    have ht : Tendsto (fun N : ℕ => |(∑ k ∈ Finset.range (N + 1), a k * b k) -
        ∑ k ∈ Finset.range M, a k * b k|) atTop
        (𝓝 |(∑' k : ℕ, a k * b k) - ∑ k ∈ Finset.range M, a k * b k|) :=
      (((hsum_ab.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _).abs)
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    have hsplit : (∑ k ∈ Finset.range (N + 1), a k * b k) - ∑ k ∈ Finset.range M, a k * b k =
        ∑ k ∈ Finset.Icc M N, a k * b k := by
      have hunion : Finset.range (N + 1) = Finset.range M ∪ Finset.Icc M N := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.range M) (Finset.Icc M N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
        omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hsplit]
    exact htail_N N hMN
  rw [Real.dist_eq] at hhead ⊢
  have hM_err : |(∑ k ∈ Finset.range M, a k) - L| ≤ ε / 5 := by
    have : M = (M - 1) + 1 := (Nat.sub_add_cancel hM1).symm
    have h := hc_bound (M - 1) le_rfl
    simpa only [c, ← this] using h
  have h1 := abs_sub_le (∑' k : ℕ, a k * b k) (∑ k ∈ Finset.range M, a k * b k) L
  have h2 := abs_sub_le (∑ k ∈ Finset.range M, a k * b k) (∑ k ∈ Finset.range M, a k) L
  dsimp only [b] at htail_tsum h1 h2
  linarith

private lemma harmonic_char_limit_ge_log_LFunction {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    ∀ᶠ Y : ℝ in atTop,
      Real.log ‖(quadChar p).LFunction 1‖ - 3 ≤
        ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨L, hL⟩ := harmonic_char_tendsto hp.pos (quadChar_ne_one hp8)
  -- Connect `L` to `Real.log ‖(quadChar p).LFunction 1‖` via `σ → 1⁺`
  let a : ℕ → ℝ := fun k => if k.Prime then (quadChar p (k : ZMod p)).re * (k : ℝ)⁻¹ else 0
  have ha_tend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) := by
    have hsub : Tendsto (fun N : ℕ =>
        ∑ q ∈ (Finset.Icc 1 ⌊((N - 1 : ℕ) : ℝ)⌋₊).filter Nat.Prime,
          (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) atTop (𝓝 L) := by
      refine hL.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Nat.floor_natCast, Finset.sum_filter]
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), show a 0 = 0 by simp [a], zero_add]
  have habel := abel_dirichlet_limit (a := a) (by simp [a])
    (fun k => by
      by_cases hk : k.Prime
      · simp only [a, ite_eq_left hk, abs_mul]
        have hinv : |(k : ℝ)⁻¹| = (k : ℝ)⁻¹ := abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
        rw [hinv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg k))
          ((Complex.abs_re_le_norm _).trans ((quadChar p).norm_le_one _))
      · simp [a, ite_eq_right hk])
    ha_tend
  have htsum_eq : ∀ σ : ℝ, 1 < σ →
      (∑' k : ℕ, a k * (k : ℝ) ^ (-(σ - 1))) =
        ∑' q : Nat.Primes, (quadChar p ((q : ℕ) : ZMod p)).re * ((q : ℕ) : ℝ) ^ (-σ) := by
    intro σ hσ
    have hsupp : Function.support (fun k : ℕ => a k * (k : ℝ) ^ (-(σ - 1))) ⊆ {k : ℕ | k.Prime} := by
      intro k hk
      change k.Prime
      by_contra hnp
      exact hk (by simp [a, hnp])
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun q => ?_
    have hqp : (q : ℕ).Prime := q.2
    have hqpos : (0 : ℝ) < (q : ℕ) := by exact_mod_cast hqp.pos
    simp only [a, ite_eq_left hqp]
    rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hqpos]
    congr 2
    ring
  have hlog_tend :
      Tendsto (fun σ : ℝ => Real.log ((quadChar p).LFunction (σ : ℂ)).re)
        (𝓝[>] 1) (𝓝 (Real.log ((quadChar p).LFunction 1).re)) := by
    have hcont_L : Continuous (fun σ : ℝ => ((quadChar p).LFunction (σ : ℂ)).re) :=
      Complex.continuous_re.comp
        ((DirichletCharacter.differentiable_LFunction (quadChar_ne_one hp8)).continuous.comp
          Complex.continuous_ofReal)
    have hpos1 : 0 < ((quadChar p).LFunction 1).re :=
      quadratic_LFunction_re_pos_one (quadChar_ne_one hp8) (quadChar_sq_eq_one p)
    have hcont_log : ContinuousAt (fun σ : ℝ => Real.log ((quadChar p).LFunction (σ : ℂ)).re) 1 := by
      have h := Real.continuousAt_log (show ((quadChar p).LFunction ((1 : ℝ) : ℂ)).re ≠ 0 by
        simpa using hpos1.ne')
      exact ContinuousAt.comp (g := Real.log) (f := fun σ : ℝ => ((quadChar p).LFunction (σ : ℂ)).re)
        h hcont_L.continuousAt
    simpa using hcont_log.tendsto.mono_left nhdsWithin_le_nhds
  have hL_ge : Real.log ((quadChar p).LFunction 1).re ≤ L + 2 := by
    refine le_of_tendsto_of_tendsto hlog_tend (habel.add_const 2) ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [htsum_eq σ hσ]
    exact log_LFunction_re_le_tsum_primes hσ
  have hnorm_eq : ‖(quadChar p).LFunction 1‖ = ((quadChar p).LFunction 1).re := by
    have him : ((quadChar p).LFunction 1).im = 0 := by
      simpa using quadratic_LFunction_im (quadChar_ne_one hp8) (quadChar_sq_eq_one p) (x := 1) zero_lt_one
    have hpos : 0 < ((quadChar p).LFunction 1).re :=
      quadratic_LFunction_re_pos_one (quadChar_ne_one hp8) (quadChar_sq_eq_one p)
    have hcz : (quadChar p).LFunction 1 = ((((quadChar p).LFunction 1).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    nth_rw 1 [hcz]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hnorm_eq]
  filter_upwards [hL.eventually (lt_mem_nhds (by linarith : L - 1 < L))] with Y hY
  linarith

/-- Uniform lower bound on `∑_{q ∈ SpSet p, q ≤ Y} 1/q` with an absolute constant `C_abs`
independent of `p`. -/
private lemma harmonic_SpSet_lower_uniform :
    ∃ C_abs : ℝ, ∀ p : ℕ, p.Prime → p % 8 = 3 → 11 ≤ p →
      ∀ᶠ Y : ℝ in atTop,
        (1 / 2 : ℝ) * Real.log (Real.log Y) - (1 / 4 : ℝ) * Real.log ((p : ℝ) + 1) - C_abs ≤
          ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p), (q : ℝ)⁻¹ := by
  obtain ⟨C₀, hC₀⟩ := harmonic_primes_asymp
  obtain ⟨c_S, hc_S, hSiegel⟩ := quadratic_siegel (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C₀ / 2 - Real.log c_S / 2 + 2, ?_⟩
  intro p hp hp8 hp11
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsiegel_p := hSiegel p (quadChar p) (quadChar_isPrimitive hp8) (quadChar_ne_one hp8)
    (quadChar_sq_eq_one p)
  have hlog_siegel :
      Real.log c_S - (1 / 2 : ℝ) * Real.log ((p : ℝ) + 1) ≤ Real.log ‖(quadChar p).LFunction 1‖ := by
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hpos_lhs : 0 < c_S * ((p : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
      mul_pos hc_S (Real.rpow_pos_of_pos hp1 _)
    calc Real.log c_S - (1 / 2 : ℝ) * Real.log ((p : ℝ) + 1)
        = Real.log (c_S * ((p : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.log_mul hc_S.ne' (Real.rpow_pos_of_pos hp1 _).ne', Real.log_rpow hp1]
          ring
      _ ≤ Real.log ‖(quadChar p).LFunction 1‖ := Real.log_le_log hpos_lhs hsiegel_p
  filter_upwards [hC₀, harmonic_char_limit_ge_log_LFunction hp8,
    eventually_ge_atTop (p : ℝ)] with Y hY0 hYχ hYp
  have hp_mem : p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_le, Nat.le_floor hYp⟩, hp⟩
  have hsum_eq :
      ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p), (q : ℝ)⁻¹ =
        (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
        (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) -
        (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
    have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p) =
        ((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime).filter (· ∈ SpSet p) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hI, hS⟩ => ⟨⟨hI, hS.1⟩, hS⟩, fun ⟨⟨hI, _⟩, hS⟩ => ⟨hI, hS⟩⟩
    rw [hsub, Finset.sum_filter]
    have hcomb :
        (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
        (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) =
        ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          ((1 + (quadChar p (q : ZMod p)).re) / 2) * (q : ℝ)⁻¹ := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hcomb]
    have hdiff_sum :
        (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          ((1 + (quadChar p (q : ZMod p)).re) / 2) * (q : ℝ)⁻¹) -
        (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          if q ∈ SpSet p then (q : ℝ)⁻¹ else 0) = (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
      · have hnot : p ∉ SpSet p := by rintro ⟨_, _, hne, _⟩; exact hne rfl
        rw [ite_eq_right hnot, sub_zero, quadChar_apply_nat]
        have h0 : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)
        rw [h0]
        simp
      · intro q hq hqp
        have hqp' : q.Prime := (Finset.mem_filter.mp hq).2
        have hqeq := quadChar_re_prime hp8 hqp' hqp
        have : (if q ∈ SpSet p then (q : ℝ)⁻¹ else 0) =
            (if q ∈ SpSet p then (1 : ℝ) else 0) * (q : ℝ)⁻¹ := by split_ifs <;> simp
        rw [this, hqeq, sub_self]
      · intro hnot; exact (hnot hp_mem).elim
    linarith
  have h0_ge : Real.log (Real.log Y) - C₀ ≤
      ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ := by
    linarith [(abs_le.mp hY0).1]
  have hp_inv_le : (1 / 2 : ℝ) * (p : ℝ)⁻¹ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  exact le_trans (by linarith) hsum_eq.ge

/-! ### Section 5: Rankin-trick lower bound on squarefree `SpSet p`-smooth integers -/

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    exact this
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

private lemma sum_prime_log_div_le {Y : ℝ} (hY : 2 ≤ Y) :
    ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, Real.log q / q ≤ 2 * (1 + Real.log Y) := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hsum_fc :
      ∑ k ∈ Finset.Icc 0 ⌊Y⌋₊, (k : ℝ)⁻¹ * c k =
        ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, Real.log q / q := by
    rw [Finset.sum_filter, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    have hc0 : ((0 : ℕ) : ℝ)⁻¹ * c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
    have hIoc : Finset.Ioc 0 ⌊Y⌋₊ = Finset.Icc 1 ⌊Y⌋₊ := rfl
    rw [hIoc]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp only [c, ite_eq_left hk]; ring
    · simp [c, ite_eq_right hk]
  have hderiv_inv : ∀ t ∈ Set.Icc (2 : ℝ) Y,
      HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := fun t ht =>
    hasDerivAt_inv (by linarith [ht.1])
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) Y, deriv (fun x : ℝ => x⁻¹) t = -(t ^ 2)⁻¹ :=
    fun t ht => (hderiv_inv t ht).deriv
  have hcont_deriv : ContinuousOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc 2 Y) := by
    have hc : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc 2 Y) :=
      (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht =>
        pow_ne_zero 2 (ne_of_gt (by linarith [ht.1]))).neg
    exact hc.congr hderiv_eq
  have hAbel := sum_mul_eq_sub_integral_mul₁ (f := fun x : ℝ => x⁻¹) c
    (by simp [c]) (by simp [c]) Y (fun t ht => (hderiv_inv t ht).differentiableAt)
    hcont_deriv.integrableOn_Icc
  rw [hsum_fc, hsum_c Y] at hAbel
  simp_rw [hsum_c] at hAbel
  have hYpos : 0 < Y := by linarith
  have hbdry : Y⁻¹ * Chebyshev.theta Y ≤ 2 := by
    calc Y⁻¹ * Chebyshev.theta Y ≤ Y⁻¹ * (Real.log 4 * Y) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hYpos.le) (by positivity)
      _ = Real.log 4 := by field_simp
      _ ≤ 2 := log_four_le_two
  have hint_lhs : IntegrableOn (fun t : ℝ => -(deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t))
      (Set.Ioc 2 Y) := by
    have h := integrableOn_mul_sum_Icc c (b := Y) (m := 0) (by norm_num : (0 : ℝ) ≤ 2)
      hcont_deriv.integrableOn_Icc
    have h' : IntegrableOn (fun t : ℝ => deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t) (Set.Ioc 2 Y) := by
      simpa only [hsum_c] using h.mono_set Set.Ioc_subset_Icc_self
    convert h'.neg using 1
  have hint_rhs : IntegrableOn (fun t : ℝ => 2 * t⁻¹) (Set.Ioc 2 Y) := by
    have hc : ContinuousOn (fun t : ℝ => 2 * t⁻¹) (Set.Icc 2 Y) :=
      continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun t ht => by linarith [ht.1])
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_bound : -(∫ t in Set.Ioc (2 : ℝ) Y, deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t) ≤
      2 * Real.log Y := by
    rw [← integral_neg]
    calc ∫ t in Set.Ioc (2 : ℝ) Y, -(deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t)
        ≤ ∫ t in Set.Ioc (2 : ℝ) Y, 2 * t⁻¹ := by
          refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun t ht => ?_
          have ht2 : 2 ≤ t := ht.1.le
          have ht0 : 0 < t := by linarith
          rw [hderiv_eq t ⟨ht2, ht.2⟩]
          have hth : Chebyshev.theta t ≤ 2 * t :=
            (Chebyshev.theta_le_log4_mul_x ht0.le).trans
              (mul_le_mul_of_nonneg_right log_four_le_two ht0.le)
          calc -(-(t ^ 2)⁻¹ * Chebyshev.theta t)
              = (t ^ 2)⁻¹ * Chebyshev.theta t := by ring
            _ ≤ (t ^ 2)⁻¹ * (2 * t) := mul_le_mul_of_nonneg_left hth (by positivity)
            _ = 2 * t⁻¹ := by field_simp
      _ = 2 * ∫ t in (2 : ℝ)..Y, t⁻¹ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hY]
      _ = 2 * (Real.log Y - Real.log 2) := by
          rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) hYpos, Real.log_div hYpos.ne' (by norm_num)]
      _ ≤ 2 * Real.log Y := by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          linarith
  linarith

private lemma card_SpSet_lower {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    ∀ᶠ Z : ℝ in atTop,
      (1 / 3 : ℝ) * Z / Real.log Z ≤ (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨C₁, hC₁, hth1⟩ := theta_sub_self_bound
  obtain ⟨C₂, hC₂, hth2⟩ := thetaChar_bound hp.pos (quadChar_ne_one hp8)
  have hev_log : ∀ᶠ Z : ℝ in atTop, 6 * (C₁ + C₂) ≤ (Real.log Z) ^ 2 := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.sqrt (6 * (C₁ + C₂)) + 1))] with Z hZ
    have h1 : Real.sqrt (6 * (C₁ + C₂)) + 1 ≤ Real.log Z := by
      rw [← Real.log_exp (Real.sqrt (6 * (C₁ + C₂)) + 1)]
      exact Real.log_le_log (Real.exp_pos _) hZ
    have hsq : Real.sqrt (6 * (C₁ + C₂)) ^ 2 ≤ (Real.log Z) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  filter_upwards [eventually_ge_atTop (max (p : ℝ) (max 3 (12 * Real.log p))),
    hth1, hth2, hev_log] with Z hZ h1 h2 hlogsq
  have hZp : (p : ℝ) ≤ Z := (le_max_left _ _).trans hZ
  have hZ3 : 3 ≤ Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have hZ12 : 12 * Real.log p ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
  have hZpos : 0 < Z := by linarith
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  -- Express `∑_{q ∈ SpSet p, q ≤ Z} log q` in terms of `theta Z` and `thetaChar χ_p Z`
  have hp_mem : p ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hp.pos, Nat.le_floor hZp⟩, hp⟩
  have hthetaSp :
      ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log q =
        (1 / 2 : ℝ) * Chebyshev.theta Z + (1 / 2 : ℝ) * thetaChar (quadChar p) Z -
          (1 / 2 : ℝ) * Real.log p := by
    have hsub : (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p) =
        ((Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime).filter (· ∈ SpSet p) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hI, hS⟩ => ⟨⟨hI, hS.1⟩, hS⟩, fun ⟨⟨hI, _⟩, hS⟩ => ⟨hI, hS⟩⟩
    rw [hsub, Finset.sum_filter]
    have hcomb :
        (1 / 2 : ℝ) * Chebyshev.theta Z + (1 / 2 : ℝ) * thetaChar (quadChar p) Z =
        ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime,
          ((1 + (quadChar p (q : ZMod p)).re) / 2) * Real.log q := by
      unfold Chebyshev.theta thetaChar
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hcomb]
    have hdiff :
        (∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime,
          ((1 + (quadChar p (q : ZMod p)).re) / 2) * Real.log q) -
        (∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime,
          if q ∈ SpSet p then Real.log q else 0) = (1 / 2 : ℝ) * Real.log p := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
      · have hnot : p ∉ SpSet p := by rintro ⟨_, _, hne, _⟩; exact hne rfl
        rw [ite_eq_right hnot, sub_zero, quadChar_apply_nat]
        have h0 : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)
        rw [h0]
        simp
      · intro q hq hqp
        have hqp' : q.Prime := (Finset.mem_filter.mp hq).2
        have hqeq := quadChar_re_prime hp8 hqp' hqp
        have : (if q ∈ SpSet p then Real.log q else 0) =
            (if q ∈ SpSet p then (1 : ℝ) else 0) * Real.log q := by split_ifs <;> simp
        rw [this, hqeq, sub_self]
      · intro hnot; exact (hnot hp_mem).elim
    linarith
  have herr_small : (C₁ + C₂) * Z / (Real.log Z) ^ 2 ≤ Z / 6 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogZ) (by norm_num : (0 : ℝ) < 6)]
    nlinarith
  have hth_ge : (1 / 3 : ℝ) * Z ≤ ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log q := by
    have h1' : Z - C₁ * Z / (Real.log Z) ^ 2 ≤ Chebyshev.theta Z := by linarith [(abs_le.mp h1).1]
    have h2' : -(C₂ * Z / (Real.log Z) ^ 2) ≤ thetaChar (quadChar p) Z := by
      linarith [(abs_le.mp h2).1]
    rw [hthetaSp]
    have hsum_err : (1 / 2 : ℝ) * (C₁ * Z / (Real.log Z) ^ 2) +
        (1 / 2 : ℝ) * (C₂ * Z / (Real.log Z) ^ 2) =
        (1 / 2 : ℝ) * ((C₁ + C₂) * Z / (Real.log Z) ^ 2) := by ring
    linarith
  have hth_le : ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log q ≤
      (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) * Real.log Z := by
    calc ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log q
        ≤ ∑ _q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log Z := by
          apply Finset.sum_le_sum
          intro q hq
          have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          exact Real.log_le_log (by exact_mod_cast hqI.1) ((Nat.le_floor_iff hZpos.le).mp hqI.2)
      _ = _ := by simp
  have hdiv := (div_le_iff₀ hlogZ).mpr (hth_ge.trans hth_le)
  exact hdiv

private lemma prod_primes_props {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) :
    (∏ q ∈ s, q).primeFactors = s ∧ Squarefree (∏ q ∈ s, q) ∧ 0 < ∏ q ∈ s, q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    have hq : q.Prime := hs q (Finset.mem_insert_self q s)
    obtain ⟨hpf, hsqf, hpos⟩ := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hndvd : ¬ q ∣ ∏ r ∈ s, r := by
      intro hdvd
      have hmem : q ∈ (∏ r ∈ s, r).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hdvd, hpos.ne'⟩
      rw [hpf] at hmem
      exact hqs hmem
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := hq.coprime_iff_not_dvd.mpr hndvd
    rw [Finset.prod_insert hqs]
    refine ⟨?_, ?_, Nat.mul_pos hq.pos hpos⟩
    · rw [Nat.primeFactors_mul hq.ne_zero hpos.ne', hq.primeFactors, hpf]
      ext r
      simp [Finset.mem_insert]
    · exact Nat.squarefree_mul_iff.mpr ⟨hcop, hq.squarefree, hsqf⟩

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hexp : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hdiff : (1 - u)⁻¹ - (1 + 2 * u) = u * (2 * u - 1) / (1 - u) := by
    field_simp
    ring
  have hnonpos : u * (2 * u - 1) / (1 - u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu0 (by linarith)) hpos.le
  linarith

private lemma exp_sub_sq_le_one_add {u : ℝ} (hu0 : 0 ≤ u) :
    Real.exp (u - u ^ 2) ≤ 1 + u := by
  have hpos : 0 < 1 + u := by linarith
  have hlog : Real.log (1 + u)⁻¹ ≤ (1 + u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have h1 : u - u ^ 2 ≤ Real.log (1 + u) := by
    have hdiff : (1 - (1 + u)⁻¹) - (u - u ^ 2) = u ^ 3 / (1 + u) := by
      field_simp
      ring
    have hnn : 0 ≤ u ^ 3 / (1 + u) := div_nonneg (pow_nonneg hu0 3) hpos.le
    linarith
  calc Real.exp (u - u ^ 2) ≤ Real.exp (Real.log (1 + u)) := Real.exp_le_exp.mpr h1
    _ = 1 + u := Real.exp_log hpos

private lemma rankin_sum_lower_aux {p : ℕ} {X : ℝ} (hX : Real.exp 160 ≤ X) :
    let Y := X ^ (1 / 40 : ℝ)
    let T := (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p)
    (1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹) ≤
      ∑ s ∈ T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
        ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := by
  intro Y T
  have hlogX : 160 ≤ Real.log X := by
    rw [← Real.log_exp 160]
    exact Real.log_le_log (Real.exp_pos 160) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX1 : 1 < X := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (160 : ℝ)]) hX
  have hXpos : 0 < X := by linarith
  have hY2 : 2 ≤ Y := by
    have hlogY : Real.log 2 ≤ Real.log Y := by
      have : Real.log Y = (1 / 40 : ℝ) * Real.log X := by
        dsimp only [Y]; rw [Real.log_rpow hXpos]
      have hlog2 : Real.log 2 ≤ 1 := by
        calc Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          _ = 1 := by norm_num
      linarith
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
    exact (Real.log_le_log_iff (by norm_num) hYpos).mp hlogY
  have hT_prime : ∀ q ∈ T, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hT_le_Y : ∀ q ∈ T, (q : ℝ) ≤ Y := fun q hq =>
    (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  -- Full product identity: `∏ q ∈ T, (1 + q⁻¹) = ∑ s ∈ T.powerset, (∏ q ∈ s, q)⁻¹`
  have hfull : ∏ q ∈ T, (1 + (q : ℝ)⁻¹) =
      ∑ s ∈ T.powerset, ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s _
    rw [Nat.cast_prod, Finset.prod_inv_distrib]
  -- Rankin trick with `δ := 4 / Real.log X`
  let δ : ℝ := 4 / Real.log X
  have hδ_pos : 0 < δ := div_pos (by norm_num) hlogX_pos
  have htail_le :
      ∑ s ∈ T.powerset.filter (fun s => ¬ ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
        ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ ≤
        Real.exp (-2) * ∏ q ∈ T, (1 + (q : ℝ) ^ (δ - 1)) := by
    have hprod_δ : ∏ q ∈ T, (1 + (q : ℝ) ^ (δ - 1)) =
        ∑ s ∈ T.powerset, ((∏ q ∈ s, q : ℕ) : ℝ) ^ (δ - 1) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro s _
      rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun q _ => Nat.cast_nonneg q)]
    rw [hprod_δ, Finset.mul_sum]
    calc ∑ s ∈ T.powerset.filter (fun s => ¬ ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
            ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹
        ≤ ∑ s ∈ T.powerset.filter (fun s => ¬ ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
            Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ (δ - 1) := by
          apply Finset.sum_le_sum
          intro s hs
          have hgt : X ^ (1 / 2 : ℝ) < ((∏ q ∈ s, q : ℕ) : ℝ) :=
            lt_of_not_ge (Finset.mem_filter.mp hs).2
          have hmpos : 0 < ((∏ q ∈ s, q : ℕ) : ℝ) := by
            have := Real.rpow_pos_of_pos hXpos (1 / 2 : ℝ)
            linarith
          have hexp2 : Real.exp 2 = (X ^ (1 / 2 : ℝ)) ^ δ := by
            rw [← Real.rpow_mul hXpos.le, Real.rpow_def_of_pos hXpos]
            congr 1
            dsimp only [δ]
            field_simp
            ring
          have hpow : Real.exp 2 ≤ ((∏ q ∈ s, q : ℕ) : ℝ) ^ δ := by
            rw [hexp2]
            exact Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hgt.le hδ_pos.le
          have h1 : 1 ≤ Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ δ := by
            rw [Real.exp_neg, ← div_eq_inv_mul, one_le_div (Real.exp_pos 2)]
            exact hpow
          calc ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹
              = 1 * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := (one_mul _).symm
            _ ≤ (Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ δ) * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ (δ - 1) := by
                rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hmpos, sub_eq_add_neg]
      _ ≤ ∑ s ∈ T.powerset, Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ (δ - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  -- Compare `∏ (1 + q^(δ-1))` with `∏ (1 + q⁻¹)`
  have hratio_prod :
      ∏ q ∈ T, (1 + (q : ℝ) ^ (δ - 1)) ≤
        Real.exp ((8 / Real.log X) * ∑ q ∈ T, Real.log q / q) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro q _
      positivity
    · intro q hq
      have hqp : q.Prime := hT_prime q hq
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hqlog_nn : 0 ≤ Real.log q := Real.log_natCast_nonneg q
      have hqY : (q : ℝ) ≤ Y := hT_le_Y q hq
      have hu_le : δ * Real.log q ≤ 1 / 2 := by
        have hlogq : Real.log q ≤ (1 / 40 : ℝ) * Real.log X := by
          calc Real.log q ≤ Real.log Y := Real.log_le_log hqpos hqY
            _ = (1 / 40 : ℝ) * Real.log X := by dsimp only [Y]; rw [Real.log_rpow hXpos]
        dsimp only [δ]
        have : (4 / Real.log X) * Real.log q ≤ (4 / Real.log X) * ((1 / 40 : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_left hlogq (by positivity)
        have hcalc : (4 / Real.log X) * ((1 / 40 : ℝ) * Real.log X) = 1 / 10 := by
          field_simp; ring
        linarith
      have hqδ : (q : ℝ) ^ δ ≤ 1 + 2 * (δ * Real.log q) := by
        rw [Real.rpow_def_of_pos hqpos, mul_comm (Real.log q) δ]
        exact exp_le_one_add_two_mul (mul_nonneg hδ_pos.le hqlog_nn) hu_le
      have hqδ1 : (q : ℝ) ^ (δ - 1) = (q : ℝ) ^ δ * (q : ℝ)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hqpos, Real.rpow_neg_one]
      have hstep1 : 1 + (q : ℝ) ^ (δ - 1) ≤ (1 + (8 / Real.log X) * (Real.log q / q)) * (1 + (q : ℝ)⁻¹) := by
        rw [hqδ1]
        have h1 : (q : ℝ) ^ δ * (q : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ + (8 / Real.log X) * (Real.log q / q) := by
          calc (q : ℝ) ^ δ * (q : ℝ)⁻¹
              ≤ (1 + 2 * (δ * Real.log q)) * (q : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right hqδ (by positivity)
            _ = (q : ℝ)⁻¹ + (8 / Real.log X) * (Real.log q / q) := by
                dsimp only [δ]; field_simp; ring
        have h2 : 0 ≤ (8 / Real.log X) * (Real.log q / q) * (q : ℝ)⁻¹ := by positivity
        nlinarith
      have hstep2 : 1 + (8 / Real.log X) * (Real.log q / q) ≤
          Real.exp ((8 / Real.log X) * (Real.log q / q)) := by
        linarith [Real.add_one_le_exp ((8 / Real.log X) * (Real.log q / q))]
      exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (by positivity))
  -- Bound the exponent `(8 / log X) * ∑_{q ∈ T} log q / q ≤ 1 / 2`
  have hexp_bound : (8 / Real.log X) * ∑ q ∈ T, Real.log q / q ≤ 1 / 2 := by
    have hsub : T ⊆ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime := by
      intro q hq
      have h := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
    have hsum_le : ∑ q ∈ T, Real.log q / q ≤ 2 * (1 + Real.log Y) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
        div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))).trans
        (sum_prime_log_div_le hY2)
    have hlogY : Real.log Y = (1 / 40 : ℝ) * Real.log X := by
      dsimp only [Y]; rw [Real.log_rpow hXpos]
    rw [hlogY] at hsum_le
    calc (8 / Real.log X) * ∑ q ∈ T, Real.log q / q
        ≤ (8 / Real.log X) * (2 * (1 + (1 / 40 : ℝ) * Real.log X)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 16 / Real.log X + 2 / 5 := by field_simp; ring
      _ ≤ 16 / 160 + 2 / 5 := by
          gcongr
      _ = 1 / 2 := by norm_num
  have hexp_half : Real.exp (-2) * Real.exp ((8 / Real.log X) * ∑ q ∈ T, Real.log q / q) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have h1 : Real.exp (-2 + (8 / Real.log X) * ∑ q ∈ T, Real.log q / q) ≤ Real.exp (-(3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (3 / 2 : ℝ)])
    exact h1.trans h2
  have htail_half :
      ∑ s ∈ T.powerset.filter (fun s => ¬ ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
        ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by
    have hprod_nn : 0 ≤ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc _ ≤ Real.exp (-2) * ∏ q ∈ T, (1 + (q : ℝ) ^ (δ - 1)) := htail_le
      _ ≤ Real.exp (-2) * (Real.exp ((8 / Real.log X) * ∑ q ∈ T, Real.log q / q) *
            ∏ q ∈ T, (1 + (q : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hratio_prod (Real.exp_pos _).le
      _ = (Real.exp (-2) * Real.exp ((8 / Real.log X) * ∑ q ∈ T, Real.log q / q)) *
            ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by ring
      _ ≤ (1 / 2 : ℝ) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hexp_half hprod_nn
  -- Subtract from full sum
  have hsplit := Finset.sum_filter_add_sum_filter_not T.powerset
    (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ))
    (fun s => ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹)
  have hmain_ge :
      (1 / 2 : ℝ) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) ≤
        ∑ s ∈ T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
          ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := by
    linarith
  -- Lower bound `∏ q ∈ T, (1 + q⁻¹) ≥ exp(-1) * exp(∑ q ∈ T, q⁻¹)`
  have hprod_lower : Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹) ≤
      ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by
    have hsq_sum : ∑ q ∈ T, (q : ℝ)⁻¹ ^ 2 ≤ 1 := by
      have h := sum_reciprocal_sq_injective_le T (fun q : ℕ => q) Function.injective_id one_pos
        (fun q hq => (hT_prime q hq).one_lt)
      simpa [one_div, inv_pow] using h
    calc Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)
        = Real.exp ((∑ q ∈ T, (q : ℝ)⁻¹) - 1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((∑ q ∈ T, (q : ℝ)⁻¹) - ∑ q ∈ T, (q : ℝ)⁻¹ ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (∑ q ∈ T, ((q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2)) := by rw [Finset.sum_sub_distrib]
      _ = ∏ q ∈ T, Real.exp ((q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2) := Real.exp_sum _ _
      _ ≤ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
            (fun q _ => exp_sub_sq_le_one_add (inv_nonneg.mpr (Nat.cast_nonneg q)))
  calc (1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)
      = (1 / 2 : ℝ) * (Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)) := by ring
    _ ≤ (1 / 2 : ℝ) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hprod_lower (by norm_num)
    _ ≤ _ := hmain_ge

private lemma smooth_card_ge_rankin {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (1 / 40 : ℝ)
      let T := (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p)
      (X / (4 * Real.log X)) *
        (∑ s ∈ T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
          ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹) ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
          1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet p).card : ℝ) := by
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (card_SpSet_lower hp hp8)
  have hev_small : ∀ᶠ X : ℝ in atTop,
      X ^ (1 / 40 : ℝ) ≤ (1 / 12 : ℝ) * X ^ (1 / 2 : ℝ) / Real.log X := by
    have hlog := eventually_log_rpow_le_rpow (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [eventually_ge_atTop ((12 : ℝ) ^ (10 : ℝ)), hlog] with X hX hlogX
    have hX1 : 1 < X := by
      have : (1 : ℝ) < (12 : ℝ) ^ (10 : ℝ) := by norm_num
      linarith
    have hXpos : 0 < X := by linarith
    have hlogpos : 0 < Real.log X := Real.log_pos hX1
    have h12 : (12 : ℝ) ≤ X ^ (1 / 10 : ℝ) := by
      calc (12 : ℝ) = ((12 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ X ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hX (by norm_num)
    have hlog1 : Real.log X ≤ X ^ (1 / 4 : ℝ) := by simpa only [Real.rpow_one] using hlogX
    rw [le_div_iff₀ hlogpos]
    calc X ^ (1 / 40 : ℝ) * Real.log X
        ≤ X ^ (1 / 40 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = (1 / 12 : ℝ) * (12 * X ^ (11 / 40 : ℝ)) := by
          rw [← Real.rpow_add hXpos]; norm_num; ring
      _ ≤ (1 / 12 : ℝ) * (X ^ (1 / 10 : ℝ) * X ^ (11 / 40 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hXpos.le (11 / 40 : ℝ))
          linarith
      _ = (1 / 12 : ℝ) * X ^ (15 / 40 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ (1 / 12 : ℝ) * X ^ (1 / 2 : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (15 / 40 : ℝ) ≤ 1 / 2)
          linarith
  filter_upwards [eventually_ge_atTop (max (max Z₀ 2 ^ 2) 4), hev_small] with X hX hsmall
  intro Y T
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hsqrtX_ge : max Z₀ 2 ≤ X ^ (1 / 2 : ℝ) := by
    have h1 : (max Z₀ 2) ^ 2 ≤ X := (le_max_left _ _).trans hX
    have hnn : 0 ≤ max Z₀ 2 := le_trans (by norm_num) (le_max_right Z₀ 2)
    calc max Z₀ 2 = ((max Z₀ 2) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
      _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
  let S_low := T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ))
  let F : Finset ℕ → Finset ℕ := fun s =>
    (Finset.Ioc ⌊Y⌋₊ ⌊X / ((∏ q ∈ s, q : ℕ) : ℝ)⌋₊).filter (· ∈ SpSet p)
  let Pairs := S_low.sigma F
  let Smooth := (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet p
  let Φ : (s : Finset ℕ) × ℕ → ℕ := fun sr => (∏ q ∈ sr.1, q) * sr.2
  have hT_prime : ∀ q ∈ T, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hT_Sp : ∀ q ∈ T, q ∈ SpSet p := fun q hq => (Finset.mem_filter.mp hq).2
  have hT_le : ∀ q ∈ T, q ≤ ⌊Y⌋₊ := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hΦ_mem : ∀ sr ∈ Pairs, Φ sr ∈ Smooth := by
    rintro ⟨s, r⟩ hsr
    obtain ⟨hs, hr⟩ := Finset.mem_sigma.mp hsr
    have hsT : s ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    obtain ⟨hpf_s, hsqf_s, hpos_s⟩ := prod_primes_props fun q hq => hT_prime q (hsT hq)
    obtain ⟨hrI, hrSp⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrgt, hrle⟩ := Finset.mem_Ioc.mp hrI
    have hr_prime : r.Prime := hrSp.1
    have hr_not_s : r ∉ s := fun h => not_lt_of_ge (hT_le r (hsT h)) hrgt
    have hndvd : ¬ r ∣ ∏ q ∈ s, q := by
      intro hdvd
      have hmem : r ∈ (∏ q ∈ s, q).primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hdvd, hpos_s.ne'⟩
      rw [hpf_s] at hmem
      exact hr_not_s hmem
    have hcop : Nat.Coprime (∏ q ∈ s, q) r := (hr_prime.coprime_iff_not_dvd.mpr hndvd).symm
    have hprod_le_X : (((∏ q ∈ s, q) * r : ℕ) : ℝ) ≤ X := by
      have hmpos : (0 : ℝ) < (∏ q ∈ s, q : ℕ) := by exact_mod_cast hpos_s
      have hrle' : (r : ℝ) ≤ X / (∏ q ∈ s, q : ℕ) :=
        (Nat.le_floor_iff (div_nonneg hXpos.le hmpos.le)).mp hrle
      rw [Nat.cast_mul]
      exact (le_div_iff₀' hmpos).mp hrle'
    have h1lt : 1 < (∏ q ∈ s, q) * r := by
      have : 1 * 2 ≤ (∏ q ∈ s, q) * r := Nat.mul_le_mul hpos_s hr_prime.two_le
      omega
    have hsqf : Squarefree ((∏ q ∈ s, q) * r) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, hsqf_s, hr_prime.squarefree⟩
    have hpf : ((∏ q ∈ s, q) * r).primeFactors = insert r s := by
      rw [Nat.primeFactors_mul hpos_s.ne' hr_prime.ne_zero, hpf_s, hr_prime.primeFactors]
      ext q
      simp [Finset.mem_insert]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.le_of_lt h1lt, Nat.le_floor hprod_le_X⟩, h1lt, hsqf, ?_⟩
    intro q hq
    rw [hpf, Finset.mem_insert] at hq
    rcases hq with rfl | hqs
    · exact hrSp
    · exact hT_Sp q (hsT hqs)
  have hΦ_inj : Set.InjOn Φ (Pairs : Set ((s : Finset ℕ) × ℕ)) := by
    rintro ⟨s₁, r₁⟩ h₁ ⟨s₂, r₂⟩ h₂ heq
    obtain ⟨hs₁, hr₁⟩ := Finset.mem_sigma.mp h₁
    obtain ⟨hs₂, hr₂⟩ := Finset.mem_sigma.mp h₂
    have hs₁T : s₁ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1
    have hs₂T : s₂ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1
    obtain ⟨hpf₁, _, hpos₁⟩ := prod_primes_props fun q hq => hT_prime q (hs₁T hq)
    obtain ⟨hpf₂, _, hpos₂⟩ := prod_primes_props fun q hq => hT_prime q (hs₂T hq)
    have hr₁_gt : ⌊Y⌋₊ < r₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1
    have hr₂_gt : ⌊Y⌋₊ < r₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂).1).1
    have hr₁_p : r₁.Prime := (Finset.mem_filter.mp hr₁).2.1
    have hr₂_p : r₂.Prime := (Finset.mem_filter.mp hr₂).2.1
    have hpf_eq : insert r₁ s₁ = insert r₂ s₂ := by
      have h1 : ((∏ q ∈ s₁, q) * r₁).primeFactors = insert r₁ s₁ := by
        rw [Nat.primeFactors_mul hpos₁.ne' hr₁_p.ne_zero, hpf₁, hr₁_p.primeFactors]
        ext q; simp [Finset.mem_insert]
      have h2 : ((∏ q ∈ s₂, q) * r₂).primeFactors = insert r₂ s₂ := by
        rw [Nat.primeFactors_mul hpos₂.ne' hr₂_p.ne_zero, hpf₂, hr₂_p.primeFactors]
        ext q; simp [Finset.mem_insert]
      rw [← h1, ← h2]
      exact congrArg Nat.primeFactors heq
    have hr₁_eq : r₁ = r₂ := by
      have h1mem : r₁ ∈ insert r₂ s₂ := hpf_eq ▸ Finset.mem_insert_self r₁ s₁
      have h2mem : r₂ ∈ insert r₁ s₁ := hpf_eq.symm ▸ Finset.mem_insert_self r₂ s₂
      rcases Finset.mem_insert.mp h1mem with h | h
      · exact h
      · exfalso; exact not_lt_of_ge (hT_le r₁ (hs₂T h)) hr₁_gt
    subst hr₁_eq
    have hr_not₁ : r₁ ∉ s₁ := fun h => not_lt_of_ge (hT_le r₁ (hs₁T h)) hr₁_gt
    have hr_not₂ : r₁ ∉ s₂ := fun h => not_lt_of_ge (hT_le r₁ (hs₂T h)) hr₂_gt
    have hs_eq : s₁ = s₂ := by
      have h := congrArg (fun u => Finset.erase u r₁) hpf_eq
      rwa [Finset.erase_insert hr_not₁, Finset.erase_insert hr_not₂] at h
    subst hs_eq
    rfl
  have hcard_le : Pairs.card ≤ Smooth.card :=
    Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
  have hcard_eq : (Pairs.card : ℝ) = ∑ s ∈ S_low, ((F s).card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
  have hterm_ge : ∀ s ∈ S_low,
      (X / (4 * Real.log X)) * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ ≤ ((F s).card : ℝ) := by
    intro s hs
    have hsT : s ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hm_le : ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ) := (Finset.mem_filter.mp hs).2
    obtain ⟨_, _, hpos_s⟩ := prod_primes_props fun q hq => hT_prime q (hsT hq)
    have hm_pos : (0 : ℝ) < (∏ q ∈ s, q : ℕ) := by exact_mod_cast hpos_s
    have hm_one : (1 : ℝ) ≤ (∏ q ∈ s, q : ℕ) := by exact_mod_cast hpos_s
    let Z : ℝ := X / ((∏ q ∈ s, q : ℕ) : ℝ)
    have hZ_ge_sqrt : X ^ (1 / 2 : ℝ) ≤ Z := by
      dsimp only [Z]
      rw [le_div_iff₀ hm_pos]
      calc X ^ (1 / 2 : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ)
          ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = X := by rw [← Real.rpow_add hXpos]; norm_num
    have hZ_ge_Z₀ : Z₀ ≤ Z := ((le_max_left Z₀ 2).trans hsqrtX_ge).trans hZ_ge_sqrt
    have hZ_ge_2 : 2 ≤ Z := ((le_max_right Z₀ 2).trans hsqrtX_ge).trans hZ_ge_sqrt
    have hZ_le_X : Z ≤ X := div_le_self hXpos.le hm_one
    have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
    have hlogZ_le : Real.log Z ≤ Real.log X := Real.log_le_log (by linarith) hZ_le_X
    have hcard_Z : (1 / 3 : ℝ) * Z / Real.log X ≤
        (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) := by
      calc (1 / 3 : ℝ) * Z / Real.log X
          ≤ (1 / 3 : ℝ) * Z / Real.log Z :=
            div_le_div_of_nonneg_left (by positivity) hlogZ_pos hlogZ_le
        _ ≤ (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) := hZ₀ Z hZ_ge_Z₀
    have hsub_card : (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) - (⌊Y⌋₊ : ℝ) ≤
        ((F s).card : ℝ) := by
      have hY_le_Z : ⌊Y⌋₊ ≤ ⌊Z⌋₊ := by
        apply Nat.floor_le_floor
        have hY_le_sqrt : Y ≤ X ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact hY_le_sqrt.trans hZ_ge_sqrt
      have hunion : (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p) ⊆
          (Finset.Ioc 0 ⌊Y⌋₊) ∪ F s := by
        intro q hq
        obtain ⟨hqI, hqSp⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq0, hqZ⟩ := Finset.mem_Ioc.mp hqI
        rw [Finset.mem_union]
        by_cases hqY : q ≤ ⌊Y⌋₊
        · left; exact Finset.mem_Ioc.mpr ⟨hq0, hqY⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge hqY, hqZ⟩, hqSp⟩
      have hcle : ((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card ≤
          (Finset.Ioc 0 ⌊Y⌋₊).card + (F s).card :=
        (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
      have hcard_Ioc : (Finset.Ioc 0 ⌊Y⌋₊).card = ⌊Y⌋₊ := by simp
      rw [hcard_Ioc] at hcle
      have hcleR : (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) ≤
          (⌊Y⌋₊ : ℝ) + ((F s).card : ℝ) := by exact_mod_cast hcle
      linarith
    have hflY : (⌊Y⌋₊ : ℝ) ≤ (1 / 12 : ℝ) * Z / Real.log X := by
      calc (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (Real.rpow_nonneg hXpos.le _)
        _ ≤ (1 / 12 : ℝ) * X ^ (1 / 2 : ℝ) / Real.log X := hsmall
        _ ≤ (1 / 12 : ℝ) * Z / Real.log X := by gcongr
    have hfinal : (X / (4 * Real.log X)) * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) * Z / Real.log X := by
      dsimp only [Z]; field_simp
    have hdiff_eq : (1 / 3 : ℝ) * Z / Real.log X - (1 / 12 : ℝ) * Z / Real.log X =
        (1 / 4 : ℝ) * Z / Real.log X := by ring
    rw [hfinal]
    linarith
  calc (X / (4 * Real.log X)) * ∑ s ∈ S_low, ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹
      = ∑ s ∈ S_low, (X / (4 * Real.log X)) * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := Finset.mul_sum _ _ _
    _ ≤ ∑ s ∈ S_low, ((F s).card : ℝ) := Finset.sum_le_sum hterm_ge
    _ = (Pairs.card : ℝ) := hcard_eq.symm
    _ ≤ (Smooth.card : ℝ) := by exact_mod_cast hcard_le

/-! ### Section 6: Divergence over primes `p ≡ 3 (mod 8)` and Exported Theorem 3 -/

private lemma card_primes_three_mod_eight_lower :
    ∀ᶠ x : ℝ in atTop,
      (1 / 7 : ℝ) * x / Real.log x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p).card : ℝ) := by
  have hchars : ∀ χ : DirichletCharacter ℂ 8,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
        ‖primeCharacterError x χ‖ ≤ C * x / (Real.log x) ^ 2 :=
    fun χ => primeCharacterError_eventually_bound (by norm_num : 0 < 8) χ
  choose C_fun _hC_pos hC_ev using hchars
  let C_tot : ℝ := ∑ χ : DirichletCharacter ℂ 8, C_fun χ
  have hsum_ev : ∀ᶠ x : ℝ in atTop,
      ∑ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖ ≤
        C_tot * x / (Real.log x) ^ 2 := by
    have hall : ∀ᶠ x : ℝ in atTop,
        ∀ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖ ≤ C_fun χ * x / (Real.log x) ^ 2 :=
      eventually_all.mpr hC_ev
    filter_upwards [hall] with x hx
    calc ∑ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖
        ≤ ∑ χ : DirichletCharacter ℂ 8, C_fun χ * x / (Real.log x) ^ 2 :=
          Finset.sum_le_sum fun χ _ => hx χ
      _ = C_tot * x / (Real.log x) ^ 2 := by
          dsimp only [C_tot]
          rw [Finset.sum_mul, Finset.sum_div]
  have hev_log : ∀ᶠ x : ℝ in atTop, 20 * C_tot ≤ (Real.log x) ^ 2 := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.sqrt (max (20 * C_tot) 0) + 1))] with x hx
    have h1 : Real.sqrt (max (20 * C_tot) 0) + 1 ≤ Real.log x := by
      rw [← Real.log_exp (Real.sqrt (max (20 * C_tot) 0) + 1)]
      exact Real.log_le_log (Real.exp_pos _) hx
    have hsq : Real.sqrt (max (20 * C_tot) 0) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rw [Real.sq_sqrt (le_max_right _ _)] at hsq
    exact (le_max_left _ _).trans hsq
  filter_upwards [eventually_ge_atTop (max (Real.exp 7) (440 * Real.log 11)),
    hsum_ev, hev_log, eventually_two_sqrt_mul_log_le] with x hx hsum hlogsq hsq
  have hxexp7 : Real.exp 7 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 7).trans_le hxexp7
  have hlogx_ge7 : 7 ≤ Real.log x := by
    rw [← Real.log_exp 7]
    exact Real.log_le_log (Real.exp_pos 7) hxexp7
  have hlogx_pos : 0 < Real.log x := by linarith
  have htot8 : Nat.totient 8 = 4 := by decide
  have horth := endpointClassError_le_character_sum x (q := 8) (c := 3)
    (by norm_num) (by norm_num) (by decide)
  rw [htot8] at horth
  have hres_ge : (1 / 5 : ℝ) * x ≤ residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ 8 3 := by
    have herr : (∑ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖) / (4 : ℝ) ≤ x / 20 := by
      have h1 : C_tot * x / (Real.log x) ^ 2 ≤ x / 5 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogx_pos) (by norm_num : (0 : ℝ) < 5)]
        nlinarith
      have h2 : ∑ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖ ≤ x / 5 := hsum.trans h1
      linarith
    have hlow := (abs_le.mp horth).1
    norm_num at hlow
    linarith
  -- Strip non-primes and primes < 11
  have hnonprime :
      residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ 8 3 -
        ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p ≤
        2 * Real.sqrt x * Real.log x := by
    unfold residuePrefix residueSlice
    have hsplit :
        (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3), ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p) =
        ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ n % 8 = 3),
          ArithmeticFunction.vonMangoldt n := by
      have h1 : ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p =
          ∑ n ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3)).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt n := by
        have hset : (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3) =
            ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3)).filter Nat.Prime := by
          ext n; simp only [Finset.mem_filter]; tauto
        rw [hset]
        apply Finset.sum_congr rfl
        intro p hp
        exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
      have h2 : (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ n % 8 = 3) =
          ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3)).filter (fun n => ¬n.Prime) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not
        ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3)) Nat.Prime]
      ring
    rw [hsplit]
    have hsub : (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ n % 8 = 3) ⊆
        (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime) := by
      intro n hn
      obtain ⟨hI, hnp, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hI, hnp⟩
    have hpsi_sub : ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n = Chebyshev.psi x - Chebyshev.theta x := by
      have hth : Chebyshev.theta x = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n := by
        unfold Chebyshev.theta
        apply Finset.sum_congr rfl
        intro q hq
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
      unfold Chebyshev.psi
      rw [hth, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime]
      ring
    calc ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ n % 8 = 3),
            ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = Chebyshev.psi x - Chebyshev.theta x := hpsi_sub
      _ ≤ |Chebyshev.psi x - Chebyshev.theta x| := le_abs_self _
      _ ≤ 2 * Real.sqrt x * Real.log x :=
          Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith [Real.add_one_le_exp (7 : ℝ)])
  have hsmall_primes :
      (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p) -
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log p) ≤
        11 * Real.log 11 := by
    have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := rfl
    rw [hIoc]
    have hsplit :
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p) -
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log p) =
        ∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3)).filter (fun p => ¬11 ≤ p),
          Real.log p := by
      have hset : (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p) =
          ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3)).filter (fun p => 11 ≤ p) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [hset, ← Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3)) (fun p => 11 ≤ p)]
      ring
    rw [hsplit]
    have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3)).filter (fun p => ¬11 ≤ p) ⊆
        Finset.Icc 1 11 := by
      intro p hp
      have h := Finset.mem_filter.mp hp
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp h.1).1
      exact Finset.mem_Icc.mpr ⟨hI.1, by omega⟩
    calc _ ≤ ∑ p ∈ Finset.Icc (1 : ℕ) 11, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
      _ ≤ ∑ _p ∈ Finset.Icc (1 : ℕ) 11, Real.log 11 :=
          Finset.sum_le_sum fun p hp =>
            Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hp).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hp).2)
      _ = 11 * Real.log 11 := by simp
  have h2sqrt : 2 * Real.sqrt x * Real.log x ≤ x / 40 := by
    have h40 : (40 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    calc 2 * Real.sqrt x * Real.log x ≤ x / (Real.log x) ^ 2 := hsq
      _ ≤ x / 40 := div_le_div_of_nonneg_left hxpos.le (by norm_num) h40
  have h11 : 11 * Real.log 11 ≤ x / 40 := by
    have : 440 * Real.log 11 ≤ x := (le_max_right _ _).trans hx
    linarith
  have hsum_ge : (1 / 7 : ℝ) * x ≤
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log p := by
    linarith
  have hsum_le :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log p ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p).card : ℝ) *
          Real.log x := by
    calc _ ≤ ∑ _p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log x := by
          apply Finset.sum_le_sum
          intro p hp
          have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Real.log_le_log (by exact_mod_cast hI.1) ((Nat.le_floor_iff hxpos.le).mp hI.2)
      _ = _ := by simp
  exact (div_le_iff₀ hlogx_pos).mpr (hsum_ge.trans hsum_le)

/-! ### Exported Theorem 3: Divergent Smooth Lower Bound -/

/-- Lower bound on `SpSet p`-smooth squarefree integers `n ∈ (1, X]` with divergent sum of constants
over primes `p ≡ 3 (mod 8)`, `p ≥ 11`. -/
theorem exists_smooth_lower_bound_divergent :
    ∃ c : ℕ → ℝ,
      (∀ p, p.Prime → p % 8 = 3 → 11 ≤ p → 0 < c p) ∧
      (∀ B : ℝ, ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p) ∧
        B < ∑ p ∈ P, c p) ∧
      (∀ p, p.Prime → p % 8 = 3 → 11 ≤ p → ∀ᶠ X : ℝ in Filter.atTop,
        c p * (X / Real.sqrt (Real.log X)) ≤
          (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
            1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet p).card : ℝ)) := by
  obtain ⟨C_abs, hharm⟩ := harmonic_SpSet_lower_uniform
  let c₀ : ℝ := (1 / 8 : ℝ) * Real.exp (-1 - C_abs) / Real.sqrt 40
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let c : ℕ → ℝ := fun p => c₀ * ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ))
  refine ⟨c, ?_, ?_, ?_⟩
  · -- Positivity
    intro p _ _ _
    dsimp only [c]
    exact mul_pos hc₀ (Real.rpow_pos_of_pos (by positivity) _)
  · -- Divergence over primes `p ≡ 3 (mod 8)`, `p ≥ 11`
    intro B
    have hlog := eventually_log_rpow_le_rpow (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
    have hev : ∀ᶠ x : ℝ in atTop,
        B < ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), c p := by
      filter_upwards [card_primes_three_mod_eight_lower, hlog,
        eventually_ge_atTop (max 2 ((14 * (max B 0 + 1) / c₀) ^ 2))] with x hcard hlogx hx
      have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
      have hxpos : 0 < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
      let P := (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p)
      have hterm : ∀ p ∈ P, c₀ * (x + 1) ^ (-(1 / 4 : ℝ)) ≤ c p := by
        intro p hp
        dsimp only [c]
        have hpx : (p : ℝ) ≤ x :=
          (Nat.le_floor_iff hxpos.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        refine mul_le_mul_of_nonneg_left ?_ hc₀.le
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have hsum_ge : (P.card : ℝ) * (c₀ * (x + 1) ^ (-(1 / 4 : ℝ))) ≤ ∑ p ∈ P, c p := by
        calc (P.card : ℝ) * (c₀ * (x + 1) ^ (-(1 / 4 : ℝ)))
            = ∑ _p ∈ P, c₀ * (x + 1) ^ (-(1 / 4 : ℝ)) := by simp
          _ ≤ ∑ p ∈ P, c p := Finset.sum_le_sum hterm
      have hlog1 : Real.log x ≤ x ^ (1 / 4 : ℝ) := by simpa only [Real.rpow_one] using hlogx
      have hx1_le : (x + 1) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
        have h1 : x + 1 ≤ 2 * x := by linarith
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc (x + 1) ^ (1 / 4 : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hxpos.le
          _ ≤ 2 * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      have hprod_le : Real.log x * (x + 1) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
        calc Real.log x * (x + 1) ^ (1 / 4 : ℝ)
            ≤ x ^ (1 / 4 : ℝ) * (2 * x ^ (1 / 4 : ℝ)) :=
              mul_le_mul hlog1 hx1_le (by positivity) (by positivity)
          _ = 2 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
          _ = 2 * x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      have hsqrt_ge : 14 * (max B 0 + 1) / c₀ ≤ x ^ (1 / 2 : ℝ) := by
        have h1 : (14 * (max B 0 + 1) / c₀) ^ 2 ≤ x := (le_max_right _ _).trans hx
        have hnn : 0 ≤ 14 * (max B 0 + 1) / c₀ := by positivity
        calc 14 * (max B 0 + 1) / c₀ = ((14 * (max B 0 + 1) / c₀) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
          _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
      have hdiv_ge : (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) ≤
          x / Real.log x * (x + 1) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
        rw [le_div_iff₀ (mul_pos hlogpos (Real.rpow_pos_of_pos (by positivity) _))]
        calc (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * (Real.log x * (x + 1) ^ (1 / 4 : ℝ))
            ≤ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * (2 * x ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by ring
          _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      have hfinal : max B 0 + 1 ≤ ∑ p ∈ P, c p := by
        calc max B 0 + 1
            = (c₀ / 14) * (14 * (max B 0 + 1) / c₀) := by field_simp
          _ ≤ (c₀ / 14) * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
          _ = (c₀ / 7) * ((1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
          _ ≤ (c₀ / 7) * (x / Real.log x * (x + 1) ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
          _ = ((1 / 7 : ℝ) * x / Real.log x) * (c₀ * (x + 1) ^ (-(1 / 4 : ℝ))) := by ring
          _ ≤ (P.card : ℝ) * (c₀ * (x + 1) ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ ∑ p ∈ P, c p := hsum_ge
      have : B < max B 0 + 1 := by linarith [le_max_left B 0]
      exact this.trans_le hfinal
    obtain ⟨x, hx⟩ := hev.exists
    refine ⟨(Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), ?_, hx⟩
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  · -- Smooth count lower bound for each prime `p ≡ 3 (mod 8)`, `p ≥ 11`
    intro p hp hp8 hp11
    have hY_tend : Tendsto (fun X : ℝ => X ^ (1 / 40 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)
    have hharm_X := hY_tend.eventually (hharm p hp hp8 hp11)
    filter_upwards [smooth_card_ge_rankin hp hp8, hharm_X,
      eventually_ge_atTop (Real.exp 160)] with X hrank hsum hX
    have hlogX : 160 ≤ Real.log X := by
      rw [← Real.log_exp 160]
      exact Real.log_le_log (Real.exp_pos 160) hX
    have hXpos : 0 < X := (Real.exp_pos 160).trans_le hX
    have hlogX_pos : 0 < Real.log X := by linarith
    let Y := X ^ (1 / 40 : ℝ)
    let T := (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p)
    have hrank_aux := rankin_sum_lower_aux (p := p) hX
    have hlogY : Real.log Y = (1 / 40 : ℝ) * Real.log X := by
      dsimp only [Y]; rw [Real.log_rpow hXpos]
    have hlogY_pos : 0 < Real.log Y := by rw [hlogY]; linarith
    have hexp_ge :
        Real.exp (-C_abs) * ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (Real.log X) / Real.sqrt 40) ≤
          Real.exp (∑ q ∈ T, (q : ℝ)⁻¹) := by
      have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      calc Real.exp (-C_abs) * ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ)) *
              (Real.sqrt (Real.log X) / Real.sqrt 40)
          = Real.exp (-C_abs) * Real.exp (-(1 / 4 : ℝ) * Real.log ((p : ℝ) + 1)) *
              Real.exp ((1 / 2 : ℝ) * Real.log (Real.log Y)) := by
            have h1 : ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ)) =
                Real.exp (-(1 / 4 : ℝ) * Real.log ((p : ℝ) + 1)) := by
              rw [Real.rpow_def_of_pos hp1]; congr 1; ring
            have h2 : Real.sqrt (Real.log X) / Real.sqrt 40 =
                Real.exp ((1 / 2 : ℝ) * Real.log (Real.log Y)) := by
              rw [← Real.sqrt_div hlogX_pos.le, Real.sqrt_eq_rpow,
                Real.rpow_def_of_pos (div_pos hlogX_pos (by norm_num : (0 : ℝ) < 40))]
              congr 1
              rw [hlogY, show Real.log X / 40 = 1 / 40 * Real.log X by ring]
              ring
            rw [h1, h2]
        _ = Real.exp ((1 / 2 : ℝ) * Real.log (Real.log Y) -
              (1 / 4 : ℝ) * Real.log ((p : ℝ) + 1) - C_abs) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (∑ q ∈ T, (q : ℝ)⁻¹) := Real.exp_le_exp.mpr hsum
    have hmain :
        c p * (X / Real.sqrt (Real.log X)) ≤
          (X / (4 * Real.log X)) *
            ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)) := by
      calc c p * (X / Real.sqrt (Real.log X))
          = (X / (4 * Real.log X)) * ((1 / 2 : ℝ) * Real.exp (-1) *
              (Real.exp (-C_abs) * ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ)) *
                (Real.sqrt (Real.log X) / Real.sqrt 40))) := by
            dsimp only [c, c₀]
            have hs0 : Real.sqrt (Real.log X) ≠ 0 := (Real.sqrt_pos.mpr hlogX_pos).ne'
            have hexp_split : Real.exp (-1 - C_abs) = Real.exp (-1) * Real.exp (-C_abs) := by
              rw [← Real.exp_add]; congr 1
            have hdiv : Real.sqrt (Real.log X) / Real.log X = (Real.sqrt (Real.log X))⁻¹ := by
              rw [div_eq_iff hlogX_pos.ne', eq_inv_mul_iff_mul_eq₀ hs0,
                Real.mul_self_sqrt hlogX_pos.le]
            rw [hexp_split, div_eq_mul_inv X (Real.sqrt (Real.log X)), ← hdiv]
            ring
        _ ≤ (X / (4 * Real.log X)) *
              ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    calc c p * (X / Real.sqrt (Real.log X))
        ≤ (X / (4 * Real.log X)) *
            ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)) := hmain
      _ ≤ (X / (4 * Real.log X)) *
            (∑ s ∈ T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
              ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hrank_aux (by positivity)
      _ ≤ _ := hrank

end JSP000898

end

/-! ### Upstream module `JSP000898/Main.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Proof of Erdős Problem #1081 (`JSP-000898`, Odoni 1981)

Combines the four modular pillars:
1. `SignSum` + `RingClassGroup`: odd-order ring class group `G_p` for `K = ℚ(√(-p))` (`p ≡ 3 (mod 8)`,
   `p ≥ 11`), discrete Fourier sign-sum lemma, and norm extraction `n = x² + p³ y²`.
2. `HeckeDivergence`: Tate's Thesis nonvanishing at `s = 1` (`L_order_proof`) implying divergence of
   `∑_{q ∈ S_p, χ(c(q)) ≠ 1} 1/q`, plus elementary Chebyshev exclusion bound `o(X / √(log X))`.
3. `SmoothCount`: Siegel–Walfisz + Siegel's lower bound on `L(1, χ_p)` + Rankin's trick giving
   `N_p(X) ≥ c(p) * X / √(log X)` with `∑ c(p) = ∞`.
4. Pairwise intersection bound `|N_{p₁}(X) ∩ N_{p₂}(X)| = o(X / √(log X))` via Chebyshev +
   inclusion-exclusion over finitely many primes `p ≡ 3 (mod 8)`.
-/

section

open _root_.Filter _root_.Asymptotics
open scoped Classical _root_.Topology

namespace JSP000898

open OAI.NumberTheory.Transcendence.Arith

private lemma Sp_eq_SpSet (p : ℕ) : Sp p = SpSet p := rfl

/-- The set of primes `q ∈ Sp P.p` where a character `χ : RingClassGroup P →* ℂˣ`
is non-trivial on `splitPlace₁ P hq`. -/
private def badPrimes (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ) : Set ℕ :=
  {q : ℕ | ∃ hq : q ∈ Sp P.p, χ (classOfPlace P (splitPlace₁ P hq)) ≠ 1}

private lemma badPrimes_subset_Sp (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ) :
    badPrimes P χ ⊆ Sp P.p := fun _ ⟨hq, _⟩ => hq

private lemma splitPlace₁_eq_of_eq (P : GoodPrime) {q₁ q₂ : ℕ}
    (h₁ : q₁ ∈ Sp P.p) (h₂ : q₂ ∈ Sp P.p) (heq : q₁ = q₂) :
    splitPlace₁ P h₁ = splitPlace₁ P h₂ := by
  subst heq
  rfl

private lemma splitPlace₂_eq_of_eq (P : GoodPrime) {q₁ q₂ : ℕ}
    (h₁ : q₁ ∈ Sp P.p) (h₂ : q₂ ∈ Sp P.p) (heq : q₁ = q₂) :
    splitPlace₂ P h₁ = splitPlace₂ P h₂ := by
  subst heq
  rfl

/-- Only finitely many finite places of a number field have a given absolute norm. -/
private lemma finite_finPlace_absNorm_eq {K : Type*} [Field K] [NumberField K] (N : ℕ) :
    {v : FinPlace K | v.asIdeal.absNorm = N}.Finite := by
  by_cases hN : N = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    intro v hv
    change v.asIdeal.absNorm = N at hv
    have hpos : v.asIdeal.absNorm ≠ 0 := by
      rw [ne_eq, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    omega
  · have hsum : Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))) :=
      FinPlace.summable_absNorm K (show (1 : ℝ) < 2 by norm_num)
    have hpos : (0 : ℝ) < (N : ℝ) ^ (-(2 : ℝ)) := by positivity
    have hfin := hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
    rw [Filter.eventually_cofinite] at hfin
    refine hfin.subset ?_
    intro v hv
    change v.asIdeal.absNorm = N at hv
    change ¬ (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) < (N : ℝ) ^ (-(2 : ℝ))
    rw [hv]
    exact not_lt.mpr le_rfl

/-- For any non-trivial character `χ : RingClassGroup P →* ℂˣ`, the harmonic sum over
`badPrimes P χ` diverges (via Tate's Thesis `not_summable_degOne_euler_ne_one`). -/
private lemma not_summable_badPrimes (P : GoodPrime)
    {χ : RingClassGroup P →* ℂˣ} (hχ : χ ≠ 1) :
    ¬ Summable (fun q : badPrimes P χ => (q.1 : ℝ)⁻¹) := by
  intro hsum
  let ψ := toHecke P χ
  have hψ : ψ ≠ 1 := toHecke_ne_one P hχ
  apply not_summable_degOne_euler_ne_one ψ hψ
  -- Partition `D_ψ` into: finite set (`absNorm ∈ {2, P.p}`), `splitPlace₁`, and `splitPlace₂`.
  let D := {v : FinPlace (QuadField P) //
    ψ.Unramified v ∧ ψ.euler v ≠ 1 ∧ (v.asIdeal.absNorm).Prime}
  let f : D → ℝ := fun v => (v.1.asIdeal.absNorm : ℝ)⁻¹
  let S₀ : Set D := {v | v.1.asIdeal.absNorm = 2 ∨ v.1.asIdeal.absNorm = P.p}
  let S₁ : Set D := {v | ∃ hq : v.1.asIdeal.absNorm ∈ Sp P.p, v.1 = splitPlace₁ P hq}
  let S₂ : Set D := {v | ∃ hq : v.1.asIdeal.absNorm ∈ Sp P.p, v.1 = splitPlace₂ P hq}
  have hS₀_fin : S₀.Finite := by
    have h2 : {v : D | v.1.asIdeal.absNorm = 2}.Finite :=
      (finite_finPlace_absNorm_eq (K := QuadField P) 2).preimage
        (f := (Subtype.val : D → FinPlace (QuadField P))) (Subtype.val_injective.injOn)
    have hp : {v : D | v.1.asIdeal.absNorm = P.p}.Finite :=
      (finite_finPlace_absNorm_eq (K := QuadField P) P.p).preimage
        (f := (Subtype.val : D → FinPlace (QuadField P))) (Subtype.val_injective.injOn)
    exact h2.union hp
  have hS₀_sum : Summable (fun v : S₀ => f v.1) := by
    have : Finite S₀ := hS₀_fin.to_subtype
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  have hS₁_sum : Summable (fun v : S₁ => f v.1) := by
    let g : S₁ → badPrimes P χ := fun v =>
      ⟨v.1.1.asIdeal.absNorm, by
        rcases v.2 with ⟨hq, hv1⟩
        refine ⟨hq, ?_⟩
        intro htriv
        apply v.1.2.2.1
        rw [hv1]
        exact (toHecke_euler_eq_one_iff P χ hq).1.mpr htriv⟩
    have hginj : Function.Injective g := by
      intro a b hab
      have hnorm : a.1.1.asIdeal.absNorm = b.1.1.asIdeal.absNorm := congrArg Subtype.val hab
      rcases a.2 with ⟨hqa, hva⟩
      rcases b.2 with ⟨hqb, hvb⟩
      have hsp : splitPlace₁ P hqa = splitPlace₁ P hqb :=
        splitPlace₁_eq_of_eq P hqa hqb hnorm
      exact Subtype.ext (Subtype.ext (hva.trans (hsp.trans hvb.symm)))
    exact (hsum.comp_injective hginj).congr (fun _ => rfl)
  have hS₂_sum : Summable (fun v : S₂ => f v.1) := by
    let g : S₂ → badPrimes P χ := fun v =>
      ⟨v.1.1.asIdeal.absNorm, by
        rcases v.2 with ⟨hq, hv2⟩
        refine ⟨hq, ?_⟩
        intro htriv
        apply v.1.2.2.1
        rw [hv2]
        exact (toHecke_euler_eq_one_iff P χ hq).2.mpr htriv⟩
    have hginj : Function.Injective g := by
      intro a b hab
      have hnorm : a.1.1.asIdeal.absNorm = b.1.1.asIdeal.absNorm := congrArg Subtype.val hab
      rcases a.2 with ⟨hqa, hva⟩
      rcases b.2 with ⟨hqb, hvb⟩
      have hsp : splitPlace₂ P hqa = splitPlace₂ P hqb :=
        splitPlace₂_eq_of_eq P hqa hqb hnorm
      exact Subtype.ext (Subtype.ext (hva.trans (hsp.trans hvb.symm)))
    exact (hsum.comp_injective hginj).congr (fun _ => rfl)
  have hcover : (Set.univ : Set D) ⊆ S₀ ∪ (S₁ ∪ S₂) := by
    intro v _
    by_cases h2 : v.1.asIdeal.absNorm = 2
    · exact Or.inl (Or.inl h2)
    · by_cases hp : v.1.asIdeal.absNorm = P.p
      · exact Or.inl (Or.inr hp)
      · obtain ⟨hq, hv1 | hv2⟩ := degOne_place_classify P v.1 v.2.2.2 h2 hp
        · exact Or.inr (Or.inl ⟨hq, hv1⟩)
        · exact Or.inr (Or.inr ⟨hq, hv2⟩)
  have hi₀ : Summable (S₀.indicator f) := summable_subtype_iff_indicator.mp hS₀_sum
  have hi₁ : Summable (S₁.indicator f) := summable_subtype_iff_indicator.mp hS₁_sum
  have hi₂ : Summable (S₂.indicator f) := summable_subtype_iff_indicator.mp hS₂_sum
  refine (hi₀.add (hi₁.add hi₂)).of_nonneg_of_le (fun _ => by positivity) ?_
  intro v
  have hnn0 : 0 ≤ S₀.indicator f v := Set.indicator_nonneg (fun _ _ => by positivity) v
  have hnn1 : 0 ≤ S₁.indicator f v := Set.indicator_nonneg (fun _ _ => by positivity) v
  have hnn2 : 0 ≤ S₂.indicator f v := Set.indicator_nonneg (fun _ _ => by positivity) v
  rcases hcover (Set.mem_univ v) with hv0 | (hv1 | hv2)
  · rw [Set.indicator_of_mem hv0]; linarith
  · rw [Set.indicator_of_mem hv1]; linarith
  · rw [Set.indicator_of_mem hv2]; linarith

/-- Squarefree `SpSet p`-smooth integers in `(1, X]`. -/
private noncomputable def smoothFinset (p : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet p

/-- Subset of `smoothFinset P.p X` whose elements are provably sums of two positive
powerful numbers. -/
private noncomputable def goodFinset (P : GoodPrime) (X : ℝ) : Finset ℕ :=
  (smoothFinset P.p X).filter Erdos1081.IsSumOfTwoSquarefull

/-- Almost all squarefree `Sp P.p`-smooth integers up to `X` are sums of two powerful numbers:
the complement inside `smoothFinset P.p X` has size `o(X / √(log X))`. -/
private lemma smooth_sdiff_good_little_o (P : GoodPrime) :
    ∀ ε > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      (((smoothFinset P.p X \ goodFinset P X).card : ℝ)) ≤
        ε * (X / Real.sqrt (Real.log X)) := by
  obtain ⟨M, hM⟩ := exists_sign_prod_eq_one (odd_card_ringClassGroup P)
  obtain ⟨C, hC⟩ := harmonic_SpSet_upper P.prime P.mod8 P.ge11
  have hSp_prime : ∀ q ∈ Sp P.p, q.Prime := fun _ ⟨hq, _⟩ => hq
  -- Finite set of all non-trivial characters of `RingClassGroup P`.
  have : Finite (RingClassGroup P →* ℂˣ) := by
    have : NeZero (Fintype.card (RingClassGroup P)) := ⟨Fintype.card_ne_zero⟩
    exact Finite.of_injective (fun χ : RingClassGroup P →* ℂˣ => fun g =>
      (⟨χ g, by
        rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]⟩ :
        rootsOfUnity (Fintype.card (RingClassGroup P)) ℂ))
      (fun χ₁ χ₂ h => by
        ext g
        exact congrArg Units.val (congrArg Subtype.val (congrFun h g)))
  let _ : Fintype (RingClassGroup P →* ℂˣ) := Fintype.ofFinite _
  let nontrivialChars : Finset (RingClassGroup P →* ℂˣ) :=
    Finset.univ.filter (· ≠ 1)
  intro ε hε
  let K : ℝ := (nontrivialChars.card : ℝ) + 1
  have hKpos : 0 < K := by positivity
  have hC' : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ Sp P.p), (q : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * Real.log (Real.log X) + C := by
    filter_upwards [hC] with X hX
    convert hX using 2
    ext q
    simp [Sp_eq_SpSet]
  have h_each : ∀ χ ∈ nontrivialChars, ∀ᶠ X : ℝ in atTop,
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
        ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M)).card : ℝ) ≤
      (ε / K) * (X / Real.sqrt (Real.log X)) := by
    intro χ hχmem
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχmem).2
    exact excluded_sqf_smooth_little_o (Sp P.p) (badPrimes P χ) hSp_prime
      (badPrimes_subset_Sp P χ) (not_summable_badPrimes P hχ) C hC' M (ε / K)
      (div_pos hε hKpos)
  have hall : ∀ᶠ X : ℝ in atTop, ∀ χ ∈ nontrivialChars,
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
        ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M)).card : ℝ) ≤
      (ε / K) * (X / Real.sqrt (Real.log X)) :=
    Filter.eventually_all_finset nontrivialChars |>.mpr h_each
  filter_upwards [hall, eventually_ge_atTop (4 : ℝ)] with X hX hX4
  -- Every `n ∈ smoothFinset P.p X \ goodFinset P X` must fail the sign-sum condition
  -- for some non-trivial `χ ∈ nontrivialChars`.
  have hsub : smoothFinset P.p X \ goodFinset P X ⊆
      nontrivialChars.biUnion fun χ =>
        (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
          Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
          ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M) := by
    intro n hn
    rw [Finset.mem_sdiff, goodFinset, Finset.mem_filter, not_and] at hn
    obtain ⟨hnsm, hnotgood⟩ := hn
    have hnotpow : ¬ Erdos1081.IsSumOfTwoSquarefull n := hnotgood hnsm
    rw [smoothFinset, Finset.mem_filter] at hnsm
    obtain ⟨hnIcc, hn1, hsqf, hpf⟩ := hnsm
    have hpf' : ∀ q ∈ n.primeFactors, q ∈ Sp P.p := hpf
    by_contra hnotmem
    apply hnotpow
    -- All non-trivial characters have ≥ M primes in `n.primeFactors` where they are ≠ 1.
    have hgeM : ∀ χ : RingClassGroup P →* ℂˣ, χ ≠ 1 →
        M ≤ (Finset.univ.filter fun q : n.primeFactors =>
          χ (classOfPlace P (splitPlace₁ P (hpf' q.1 q.2))) ≠ 1).card := by
      intro χ hχ
      have hnotχ : n ∉ (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
          Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
          ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M) := by
        intro hmem
        apply hnotmem
        exact Finset.mem_biUnion.mpr ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩, hmem⟩
      rw [Finset.mem_filter] at hnotχ
      have hge : M ≤ (n.primeFactors.filter (· ∈ badPrimes P χ)).card := by
        by_contra hlt
        push Not at hlt
        exact hnotχ ⟨hnIcc, hsqf, hpf', hlt⟩
      -- Show the two filter cardinalities are equal via `Subtype.val`.
      have heq : (Finset.univ.filter fun q : n.primeFactors =>
            χ (classOfPlace P (splitPlace₁ P (hpf' q.1 q.2))) ≠ 1).card =
          (n.primeFactors.filter (· ∈ badPrimes P χ)).card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨q.2, hpf' q.1 q.2, hq.2⟩
        · intro a _ b _ hab
          exact Subtype.ext hab
        · intro q hq
          rw [Finset.mem_filter] at hq
          refine ⟨⟨q, hq.1⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hq.2 with ⟨hqSp, hne⟩
          exact hne
      omega
    obtain ⟨εs, hεs, hprod⟩ :=
      hM (fun q : n.primeFactors => classOfPlace P (splitPlace₁ P (hpf' q.1 q.2))) hgeM
    have hTne : n.primeFactors.Nonempty := by
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqdvd, by omega⟩⟩
    have hpow := isSumOfTwoSquarefull_of_sign_prod_eq_one P n.primeFactors hTne hpf' εs hεs hprod
    have hprod_eq : ∏ q ∈ n.primeFactors, q = n :=
      Nat.prod_primeFactors_of_squarefree hsqf
    rwa [hprod_eq] at hpow
  have hcard_le : ((smoothFinset P.p X \ goodFinset P X).card : ℝ) ≤
      ∑ χ ∈ nontrivialChars,
        (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
          Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
          ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hXpos : 0 ≤ X / Real.sqrt (Real.log X) := by
    have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
    positivity
  calc
    ((smoothFinset P.p X \ goodFinset P X).card : ℝ)
        ≤ ∑ χ ∈ nontrivialChars, (ε / K) * (X / Real.sqrt (Real.log X)) :=
          hcard_le.trans (Finset.sum_le_sum fun χ hχ => hX χ hχ)
    _ = (nontrivialChars.card : ℝ) * (ε / K) * (X / Real.sqrt (Real.log X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ε * (X / Real.sqrt (Real.log X)) := by
          have hrat : (nontrivialChars.card : ℝ) * (ε / K) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hKpos]
            have : (nontrivialChars.card : ℝ) ≤ K := by dsimp [K]; linarith
            nlinarith
          exact mul_le_mul_of_nonneg_right hrat hXpos

/-- Pairwise intersection of `goodFinset P₁ X` and `goodFinset P₂ X` has size
`o(X / √(log X))` for distinct good primes `P₁.p ≠ P₂.p`. -/
private lemma inter_good_little_o (P₁ P₂ : GoodPrime) (hne : P₁.p ≠ P₂.p) :
    ∀ ε > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      (((goodFinset P₁ X ∩ goodFinset P₂ X).card : ℝ)) ≤
        ε * (X / Real.sqrt (Real.log X)) := by
  obtain ⟨C, hC⟩ :=
    harmonic_SpSet_inter_upper P₁.prime P₁.mod8 P₁.ge11 P₂.prime P₂.mod8 P₂.ge11 hne
  intro ε hε
  -- `√X / (X / √(log X)) = √(log X) / √X → 0` and `(log X)^(-1/4) → 0`.
  have h1 : Tendsto (fun X : ℝ => Real.sqrt X / (X / Real.sqrt (Real.log X))) atTop (𝓝 0) := by
    have hlog : (fun X : ℝ => Real.log X) =o[atTop] (fun X : ℝ => X) :=
      Real.isLittleO_log_id_atTop
    have hlim : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝 0) := hlog.tendsto_div_nhds_zero
    have hsqrt : Tendsto (fun X : ℝ => Real.sqrt (Real.log X / X)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hlim
      rw [Real.sqrt_zero] at h
      exact h
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with X hX
    have hXpos : 0 < X := by linarith
    have hlognn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    rw [Real.sqrt_div hlognn, div_div_eq_mul_div,
      show Real.sqrt X * Real.sqrt (Real.log X) / X = Real.sqrt (Real.log X) / Real.sqrt X by
        have hspos : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
        field_simp [hspos]
        rw [Real.sq_sqrt hXpos.le]
        ring]
  have h2 : Tendsto (fun X : ℝ => (Real.log X) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp Real.tendsto_log_atTop
  have hK : 0 < 4 * Real.log 4 * Real.exp C := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hev1 : ∀ᶠ X : ℝ in atTop,
      Real.sqrt X / (X / Real.sqrt (Real.log X)) < ε / 2 :=
    h1.eventually (gt_mem_nhds (half_pos hε))
  have hev2 : ∀ᶠ X : ℝ in atTop,
      (Real.log X) ^ (-(1 / 4 : ℝ)) < ε / (2 * (4 * Real.log 4 * Real.exp C)) :=
    h2.eventually (gt_mem_nhds (div_pos hε (by positivity)))
  filter_upwards [hC, hev1, hev2, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (4 : ℝ)]
    with X hCX h1X h2X hXe hX4
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hXe
  have hlogpos : 0 < Real.log X := by linarith
  have hQpos : 0 < X / Real.sqrt (Real.log X) := by positivity
  have hsub : goodFinset P₁ X ∩ goodFinset P₂ X ⊆
      (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet P₁.p ∩ SpSet P₂.p := by
    intro n hn
    rw [Finset.mem_inter, goodFinset, goodFinset, Finset.mem_filter, Finset.mem_filter,
      smoothFinset, smoothFinset, Finset.mem_filter, Finset.mem_filter] at hn
    rw [Finset.mem_filter]
    exact ⟨hn.1.1.1, hn.1.1.2.2.1, fun q hq => ⟨hn.1.1.2.2.2 q hq, hn.2.1.2.2.2 q hq⟩⟩
  have hcheb := card_sqf_smooth_le (SpSet P₁.p ∩ SpSet P₂.p)
    (fun _ ⟨⟨hq, _⟩, _⟩ => hq) X hX4
  have hexp : Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet P₁.p ∩ SpSet P₂.p), (q : ℝ)⁻¹) ≤
      (Real.log X) ^ (1 / 4 : ℝ) * Real.exp C := by
    calc
      Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet P₁.p ∩ SpSet P₂.p), (q : ℝ)⁻¹)
          ≤ Real.exp ((1 / 4 : ℝ) * Real.log (Real.log X) + C) := Real.exp_le_exp.mpr hCX
      _ = Real.exp ((1 / 4 : ℝ) * Real.log (Real.log X)) * Real.exp C := Real.exp_add _ _
      _ = (Real.log X) ^ (1 / 4 : ℝ) * Real.exp C := by
            rw [mul_comm (1 / 4 : ℝ), ← Real.rpow_def_of_pos hlogpos]
  have hterm1 : Real.sqrt X ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) :=
    (div_lt_iff₀ hQpos).mp h1X |>.le
  have hpow_id : (X / Real.log X) * (Real.log X) ^ (1 / 4 : ℝ) =
      (Real.log X) ^ (-(1 / 4 : ℝ)) * (X / Real.sqrt (Real.log X)) := by
    rw [Real.sqrt_eq_rpow]
    have h1r : (Real.log X) ^ (1 / 4 : ℝ) / Real.log X =
        (Real.log X) ^ (-(1 / 4 : ℝ)) / (Real.log X) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub_one hlogpos.ne', ← Real.rpow_sub hlogpos]
      congr 1
      norm_num
    calc
      (X / Real.log X) * (Real.log X) ^ (1 / 4 : ℝ)
          = X * ((Real.log X) ^ (1 / 4 : ℝ) / Real.log X) := by ring
      _ = X * ((Real.log X) ^ (-(1 / 4 : ℝ)) / (Real.log X) ^ (1 / 2 : ℝ)) := by rw [h1r]
      _ = (Real.log X) ^ (-(1 / 4 : ℝ)) * (X / (Real.log X) ^ (1 / 2 : ℝ)) := by ring
  have hterm2 : 4 * Real.log 4 * (X / Real.log X) * ((Real.log X) ^ (1 / 4 : ℝ) * Real.exp C) ≤
      (ε / 2) * (X / Real.sqrt (Real.log X)) := by
    calc
      4 * Real.log 4 * (X / Real.log X) * ((Real.log X) ^ (1 / 4 : ℝ) * Real.exp C)
          = (4 * Real.log 4 * Real.exp C) * ((X / Real.log X) * (Real.log X) ^ (1 / 4 : ℝ)) := by
            ring
      _ = (4 * Real.log 4 * Real.exp C) *
            ((Real.log X) ^ (-(1 / 4 : ℝ)) * (X / Real.sqrt (Real.log X))) := by rw [hpow_id]
      _ = ((4 * Real.log 4 * Real.exp C) * (Real.log X) ^ (-(1 / 4 : ℝ))) *
            (X / Real.sqrt (Real.log X)) := by ring
      _ ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) := by
            apply mul_le_mul_of_nonneg_right _ hQpos.le
            have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (4 * Real.log 4 * Real.exp C) by positivity)).mp h2X
            linarith
  have hcard : ((goodFinset P₁ X ∩ goodFinset P₂ X).card : ℝ) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet P₁.p ∩ SpSet P₂.p).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcoeff_nn : 0 ≤ 4 * Real.log 4 * (X / Real.log X) := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hcheb' :
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet P₁.p ∩ SpSet P₂.p).card : ℝ) ≤
      Real.sqrt X + 4 * Real.log 4 * (X / Real.log X) *
        Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet P₁.p ∩ SpSet P₂.p), (q : ℝ)⁻¹) := by
    convert hcheb using 1
    · congr 2
      ext n
      simp
    · congr 4
      ext q
      simp
  calc
    ((goodFinset P₁ X ∩ goodFinset P₂ X).card : ℝ)
        ≤ Real.sqrt X + 4 * Real.log 4 * (X / Real.log X) *
            Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet P₁.p ∩ SpSet P₂.p),
              (q : ℝ)⁻¹) := hcard.trans hcheb'
    _ ≤ Real.sqrt X + 4 * Real.log 4 * (X / Real.log X) *
            ((Real.log X) ^ (1 / 4 : ℝ) * Real.exp C) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp hcoeff_nn)
    _ ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) + (ε / 2) * (X / Real.sqrt (Real.log X)) :=
          add_le_add hterm1 hterm2
    _ = ε * (X / Real.sqrt (Real.log X)) := by ring

/-- Bonferroni inclusion-exclusion lower bound for finite unions of finsets. -/
private lemma card_biUnion_ge_sum_sub_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → Finset β) :
    (∑ a ∈ S, (f a).card : ℤ) - ∑ a ∈ S, ∑ b ∈ S.erase a, (f a ∩ f b).card ≤
      ((S.biUnion f).card : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hcard_union : ((f a ∪ S.biUnion f).card : ℤ) =
        ((f a).card : ℤ) + ((S.biUnion f).card : ℤ) - ((f a ∩ S.biUnion f).card : ℤ) := by
      have h := Finset.card_union_add_card_inter (f a) (S.biUnion f)
      omega
    have hinter_le : ((f a ∩ S.biUnion f).card : ℤ) ≤ ∑ b ∈ S, ((f a ∩ f b).card : ℤ) := by
      rw [Finset.inter_biUnion]
      exact_mod_cast Finset.card_biUnion_le
    have hsum_inter :
        (∑ x ∈ insert a S, ∑ y ∈ (insert a S).erase x, ((f x ∩ f y).card : ℤ)) =
          (∑ y ∈ S, ((f a ∩ f y).card : ℤ)) +
          ∑ x ∈ S, (((f x ∩ f a).card : ℤ) + ∑ y ∈ S.erase x, ((f x ∩ f y).card : ℤ)) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have h_er : (insert a S).erase x = insert a (S.erase x) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyx, rfl | hyS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, hyS⟩
        · rintro (rfl | ⟨hyx, hyS⟩)
          · exact ⟨fun h => ha (h ▸ hx), Or.inl rfl⟩
          · exact ⟨hyx, Or.inr hyS⟩
      rw [h_er, Finset.sum_insert (by simp [ha])]
    push_cast at ih ⊢
    rw [hcard_union, hsum_inter, Finset.sum_add_distrib]
    have hnonneg : (0 : ℤ) ≤ ∑ x ∈ S, ((f x ∩ f a).card : ℤ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith

/-- Main theorem (Odoni 1981): `A(x)` is NOT asymptotic to `c * x / √(log x)` for any `c > 0`.
Indeed, `A(x) / (x / √(log x)) → +∞` as `x → +∞`. -/
theorem erdos_1081 :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦ (Erdos1081.A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) := by
  rintro ⟨c₀, hc₀, hasymp⟩
  obtain ⟨c, hc_pos, hc_div, hc_lower⟩ := exists_smooth_lower_bound_divergent
  obtain ⟨S, hS_good, hS_sum⟩ := hc_div (4 * c₀ + 2)
  -- Package each `p ∈ S` as a `GoodPrime`.
  let mkGP (p : ℕ) (hp : p ∈ S) : GoodPrime :=
    ⟨p, (hS_good p hp).1, (hS_good p hp).2.1, (hS_good p hp).2.2⟩
  -- For each `p ∈ S`, eventually `(goodFinset (mkGP p hp) X).card ≥ (c p / 2) * (X / √(log X))`.
  have hgood_lower : ∀ᶠ X : ℝ in atTop, ∀ p (hp : p ∈ S),
      (c p / 2) * (X / Real.sqrt (Real.log X)) ≤ ((goodFinset (mkGP p hp) X).card : ℝ) := by
    have h_each : ∀ p ∈ S, ∀ᶠ X : ℝ in atTop,
        ∀ hp : p ∈ S, (c p / 2) * (X / Real.sqrt (Real.log X)) ≤
          ((goodFinset (mkGP p hp) X).card : ℝ) := by
      intro p hp
      have hcp : 0 < c p := hc_pos p (hS_good p hp).1 (hS_good p hp).2.1 (hS_good p hp).2.2
      have hsm := hc_lower p (hS_good p hp).1 (hS_good p hp).2.1 (hS_good p hp).2.2
      have hdiff := smooth_sdiff_good_little_o (mkGP p hp) (c p / 2) (half_pos hcp)
      filter_upwards [hsm, hdiff] with X hsmX hdiffX hp'
      have hsub : goodFinset (mkGP p hp') X ⊆ smoothFinset p X := Finset.filter_subset _ _
      have hcard_eq : ((smoothFinset p X).card : ℝ) =
          ((goodFinset (mkGP p hp') X).card : ℝ) +
          ((smoothFinset p X \ goodFinset (mkGP p hp') X).card : ℝ) := by
        have h := Finset.card_sdiff_add_card_eq_card hsub
        have : (smoothFinset p X).card =
            (goodFinset (mkGP p hp') X).card + (smoothFinset p X \ goodFinset (mkGP p hp') X).card := by
          omega
        exact_mod_cast this
      have hsmX' : c p * (X / Real.sqrt (Real.log X)) ≤ ((smoothFinset p X).card : ℝ) := hsmX
      -- `mkGP p hp` and `mkGP p hp'` are definitionally equal by proof irrelevance.
      change (c p / 2) * (X / Real.sqrt (Real.log X)) ≤ ((goodFinset (mkGP p hp) X).card : ℝ)
      linarith
    have hall := (Filter.eventually_all_finset S).mpr h_each
    filter_upwards [hall] with X hX p hp using hX p hp hp
  -- Pairwise intersections are collectively `≤ (1/2) * (X / √(log X))`.
  let pairCount : ℝ := (S.card * S.card : ℕ) + 1
  have hpairPos : 0 < pairCount := by positivity
  have hinter_upper : ∀ᶠ X : ℝ in atTop,
      ∀ p (hp : p ∈ S), ∀ q (hq : q ∈ S.erase p),
        ((goodFinset (mkGP p hp) X ∩ goodFinset (mkGP q (Finset.mem_of_mem_erase hq)) X).card : ℝ) ≤
          (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) := by
    have h_each : ∀ p ∈ S, ∀ᶠ X : ℝ in atTop,
        ∀ hp : p ∈ S, ∀ q (hq : q ∈ S.erase p),
          ((goodFinset (mkGP p hp) X ∩
            goodFinset (mkGP q (Finset.mem_of_mem_erase hq)) X).card : ℝ) ≤
          (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) := by
      intro p hp
      have h_inner : ∀ q ∈ S.erase p, ∀ᶠ X : ℝ in atTop,
          ∀ hq : q ∈ S.erase p,
            ((goodFinset (mkGP p hp) X ∩
              goodFinset (mkGP q (Finset.mem_of_mem_erase hq)) X).card : ℝ) ≤
            (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) := by
        intro q hq
        have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
        have hlo := inter_good_little_o (mkGP p hp) (mkGP q (Finset.mem_of_mem_erase hq)) hne
          (1 / (2 * pairCount)) (by positivity)
        filter_upwards [hlo] with X hX hq' using hX
      have hall_q := (Filter.eventually_all_finset (S.erase p)).mpr h_inner
      filter_upwards [hall_q] with X hX hp' q hq using hX q hq hq
    have hall_p := (Filter.eventually_all_finset S).mpr h_each
    filter_upwards [hall_p] with X hX p hp q hq using hX p hp hp q hq
  -- From `hasymp`, eventually `(A X : ℝ) ≤ (3 / 2) * (c₀ * X / √(log X))`.
  have hA_upper : ∀ᶠ X : ℝ in atTop,
      (Erdos1081.A X : ℝ) ≤ (3 / 2 : ℝ) * (c₀ * X / Real.sqrt (Real.log X)) := by
    have hlo : (fun x : ℝ => (Erdos1081.A x : ℝ) - c₀ * x / Real.sqrt (Real.log x)) =o[atTop]
        (fun x : ℝ => c₀ * x / Real.sqrt (Real.log x)) := hasymp
    have hhalf := hlo.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hhalf, eventually_ge_atTop (4 : ℝ)] with X hX hX4
    have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
    have hrhs_pos : 0 < c₀ * X / Real.sqrt (Real.log X) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrhs_pos] at hX
    have := (abs_le.mp hX).2
    linarith
  -- Combine all three eventual bounds at a single large `X ≥ 4`.
  obtain ⟨X, hX4, hgl, hiu, hAu⟩ :=
    (eventually_ge_atTop (4 : ℝ) |>.and (hgood_lower.and (hinter_upper.and hA_upper))).exists
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hQpos : 0 < X / Real.sqrt (Real.log X) := by positivity
  -- Define the family `F : ℕ → Finset ℕ` on `S`.
  let F : ℕ → Finset ℕ := fun p =>
    if hp : p ∈ S then goodFinset (mkGP p hp) X else ∅
  -- Every element of `S.biUnion F` lies in `{n | 0 < n ∧ (n : ℝ) ≤ X ∧ IsSumOfTwoSquarefull n}`.
  have hU_sub : ((S.biUnion F : Finset ℕ) : Set ℕ) ⊆
      {n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Erdos1081.IsSumOfTwoSquarefull n} := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_biUnion] at hn
    obtain ⟨p, hpS, hnp⟩ := hn
    simp only [F, dite_eq_left hpS, goodFinset, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hnp
    refine ⟨by omega, ?_, hnp.2⟩
    exact (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp hnp.1.1.2
  have hset_fin : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Erdos1081.IsSumOfTwoSquarefull n}.Finite := by
    refine (Finset.Icc 1 ⌊X⌋₊).finite_toSet.subset ?_
    intro n ⟨hn0, hnX, _⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hn0, Nat.le_floor hnX⟩
  have hU_le_A : ((S.biUnion F).card : ℝ) ≤ (Erdos1081.A X : ℝ) := by
    unfold Erdos1081.A
    have h := Set.ncard_le_ncard hU_sub hset_fin
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have hbonf : (∑ p ∈ S, ((F p).card : ℝ)) -
      ∑ p ∈ S, ∑ q ∈ S.erase p, ((F p ∩ F q).card : ℝ) ≤ ((S.biUnion F).card : ℝ) := by
    have h := card_biUnion_ge_sum_sub_inter S F
    exact_mod_cast h
  have hsum_F : (∑ p ∈ S, c p / 2) * (X / Real.sqrt (Real.log X)) ≤
      ∑ p ∈ S, ((F p).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [F, dite_eq_left hp]
    exact hgl p hp
  have hsum_inter : ∑ p ∈ S, ∑ q ∈ S.erase p, ((F p ∩ F q).card : ℝ) ≤
      (1 / 2 : ℝ) * (X / Real.sqrt (Real.log X)) := by
    have h1 : ∑ p ∈ S, ∑ q ∈ S.erase p, ((F p ∩ F q).card : ℝ) ≤
        ∑ p ∈ S, ∑ _q ∈ S.erase p, (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      have hqS : q ∈ S := Finset.mem_of_mem_erase hq
      simp only [F, dite_eq_left hp, dite_eq_left hqS]
      exact hiu p hp q hq
    have h2 : ∑ p ∈ S, ∑ _q ∈ S.erase p, (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) ≤
        ((S.card * S.card : ℕ) : ℝ) * ((1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X))) := by
      have hcard_sum : (∑ p ∈ S, (S.erase p).card) ≤ S.card * S.card := by
        calc
          ∑ p ∈ S, (S.erase p).card ≤ ∑ _p ∈ S, S.card :=
            Finset.sum_le_sum fun p _ => Finset.card_erase_le
          _ = S.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      have hcs : (∑ p ∈ S, ((S.erase p).card : ℝ)) ≤ ((S.card * S.card : ℕ) : ℝ) := by
        exact_mod_cast hcard_sum
      exact mul_le_mul_of_nonneg_right hcs (by positivity)
    have h3 : ((S.card * S.card : ℕ) : ℝ) * (1 / (2 * pairCount)) ≤ 1 / 2 := by
      have hle : ((S.card * S.card : ℕ) : ℝ) ≤ pairCount := by dsimp [pairCount]; linarith
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * pairCount)]
      linarith
    calc
      ∑ p ∈ S, ∑ q ∈ S.erase p, ((F p ∩ F q).card : ℝ)
          ≤ ((S.card * S.card : ℕ) : ℝ) *
              ((1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X))) := h1.trans h2
      _ = (((S.card * S.card : ℕ) : ℝ) * (1 / (2 * pairCount))) *
              (X / Real.sqrt (Real.log X)) := by ring
      _ ≤ (1 / 2 : ℝ) * (X / Real.sqrt (Real.log X)) :=
            mul_le_mul_of_nonneg_right h3 hQpos.le
  have hsum_half : 2 * c₀ + 1 < ∑ p ∈ S, c p / 2 := by
    rw [← Finset.sum_div]
    linarith
  have hA_lower : (2 * c₀ + 1 / 2) * (X / Real.sqrt (Real.log X)) < (Erdos1081.A X : ℝ) := by
    have hstrict : (2 * c₀ + 1) * (X / Real.sqrt (Real.log X)) <
        (∑ p ∈ S, c p / 2) * (X / Real.sqrt (Real.log X)) :=
      mul_lt_mul_of_pos_right hsum_half hQpos
    linarith
  have hA_upper' : (Erdos1081.A X : ℝ) ≤ (3 / 2 * c₀) * (X / Real.sqrt (Real.log X)) := by
    have : (3 / 2 : ℝ) * (c₀ * X / Real.sqrt (Real.log X)) =
        (3 / 2 * c₀) * (X / Real.sqrt (Real.log X)) := by ring
    linarith
  have hcontra : (2 * c₀ + 1 / 2) * (X / Real.sqrt (Real.log X)) <
      (3 / 2 * c₀) * (X / Real.sqrt (Real.log X)) := lt_of_lt_of_le hA_lower hA_upper'
  have hcoeff : 2 * c₀ + 1 / 2 < 3 / 2 * c₀ := lt_of_mul_lt_mul_right hcontra hQpos.le
  linarith

end JSP000898

/--
**Erdős Problem #1081 (`JSP-000898`, Odoni 1981)**:
Let `A(x)` count the number of integers `1 ≤ n ≤ x` that are the sum of two positive
squarefull (powerful) numbers. Then there is no constant `c > 0` such that
`A(x) ~ c * x / √(log x)` as `x → ∞`.
-/
theorem erdos_1081_upstream :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦ (A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) :=
  JSP000898.erdos_1081

end
end

/-! ### Upstream module `JSP000898.lean` -/

/-! ### Upstream module `verification/SemanticBridge.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-
Copyright 2026 haoruilee.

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
# Independent Pure-Mathlib Semantic Bridge for JSP-000898 (Erdős Problem #1081 / Odoni 1981)

Verifies that the main theorem `Erdos1081.erdos_1081` implies the exact textbook
**pure-`Mathlib` statement** whose theorem signature refers to **zero** `JSP000898`,
`Erdos1081`, `Nat.Full`, `Nat.Powerful`, or `OAI` definitions:

- A positive integer `m` is squarefull (powerful) iff `∀ p ∈ m.primeFactors, p ^ 2 ∣ m`.
- `n` is a sum of two positive squarefull numbers iff
  `∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
    (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧ n = a + b`.
- `A(x)` is `{n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ ...}.ncard`.
- There is no `c > 0` such that `(fun x : ℝ ↦ (A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x)`.
-/

namespace JSP000898Audit

open _root_.Filter _root_.Asymptotics

/-- **Pure-Mathlib Statement of Erdős Problem #1081 (`JSP-000898`)**
(using zero `JSP000898`, `Erdos1081`, `Nat.Full`, `Nat.Powerful`, or `OAI` definitions
in its signature). -/
theorem ambient_erdos_1081_pure_mathlib :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦
        ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
            (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
            (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧
            n = a + b}.ncard : ℝ))
      ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) :=
  Erdos1081.erdos_1081_upstream

end JSP000898Audit

end

/-! ### Upstream module `Solution.lean` -/

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option warn.sorry true
/-!
# Proved Solution for JSP-000898 (Erdős Problem #1081 / Odoni 1981)

Delegates directly to the verified pure-Mathlib semantic bridge in `verification/SemanticBridge.lean`.
-/

section

open _root_.Filter _root_.Asymptotics

namespace JSP000898Palomar

theorem ambient_erdos_1081_pure_mathlib :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦
        ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
            (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
            (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧
            n = a + b}.ncard : ℝ))
      ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) :=
  JSP000898Audit.ambient_erdos_1081_pure_mathlib

end JSP000898Palomar

end
end


open scoped Asymptotics in
/-- Erdős Problem 1081: with `A(x)` the number of `n ≤ x` that are the sum of two squarefull numbers
`a, b ≥ 1`, there is no `c > 0` with `A(x) ~ c x / √(log x)`. -/
theorem erdos_1081 :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦ ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧ (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧
        n = a + b}.ncard : ℝ))
      ~[Filter.atTop] fun x ↦ c * x / Real.sqrt (Real.log x) :=
  JSP000898Palomar.ambient_erdos_1081_pure_mathlib

#print axioms erdos_1081
-- 'Erdos1081.erdos_1081' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos1081
