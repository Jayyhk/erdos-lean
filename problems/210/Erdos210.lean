import Mathlib

namespace Erdos210

/-
# Erdős Problem 210

Let $f(n)$ be minimal such that the following holds. For any $n$ points in $\mathbb{R}^2$, not all
on a line, there must be at least $f(n)$ many lines which contain exactly $2$ points (called
'ordinary lines'). Does $f(n)\to \infty$? How fast?

The answer is **yes**, as Motzkin proved. `erdos_210` proves that $f(n)\to\infty$, that $f(n)\geq
\frac{3n}{7}$ for $n\geq 3$ (Kelly and Moser), and that $f(n)\asymp n$.

Formalised by Alp Albayrak in `alpalbayrak91-boop/erdos210-palomar` (`Solution.lean`); the 11
modules forming its import closure are flattened here in dependency order, with the `module` and
`public` keywords removed. Upstream uses Lean 4.37.0-rc1; the proof is compiled here with Lean
4.37.0. The final theorem `erdos_210` combines upstream's `erdos_210.parts.i`,
`erdos_210.lower_bound` and `erdos_210.parts.ii`. Some Mathlib definitions, such as the real
operations and integrals, which the module system hides upstream, are made irreducible at the top.
No mathematical content is changed.

Declarations that `erdos_210` does not depend on have been removed.
-/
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

/-! ### Upstream module `Erdos210/Defs.lean` -/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open _root_.EuclideanGeometry in
noncomputable def _root_.EuclideanGeometry.ordinaryLines (s : Finset V) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (s.filter fun p => p ∈ L).card = 2

end

section

open _root_.EuclideanGeometry _root_.Filter _root_.Asymptotics

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

end

/-! ### Upstream module `Erdos210/KellyMoserCore.lean` -/

section

open _root_.EuclideanGeometry _root_.Filter _root_.Asymptotics
/-! ### 1. Homogeneous 3D Lift, Cross Products & Cramer's Identity -/

/-- Concrete 3-vector with instant definitional projection reduction. -/
@[ext]
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

/-- Homogeneous lift `(p₀, p₁) ↦ (p₀, p₁, 1) ∈ ℝ³`. -/
def lift3 (p : ℝ²) : Vec3 := ⟨p 0, p 1, 1⟩

/-- Standard dot product on `Vec3`. -/
def dot3 (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

/-- Standard cross product on `Vec3`. -/
def cross3 (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Scalar multiplication on `Vec3`. -/
def smul3 (c : ℝ) (u : Vec3) : Vec3 := ⟨c * u.x, c * u.y, c * u.z⟩

lemma dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  unfold dot3; ring

lemma dot3_cross3_self_left (u v : Vec3) : dot3 u (cross3 u v) = 0 := by
  dsimp [dot3, cross3]; ring

lemma dot3_cross3_self_right (u v : Vec3) : dot3 v (cross3 u v) = 0 := by
  dsimp [dot3, cross3]; ring

/-- **Scalar 3D Cramer Identity:** For any `u, v, w, a, b : Vec3`,
`det(u,v,w) * (b · a) = det(a,v,w)*(b · u) + det(u,a,w)*(b · v) + det(u,v,a)*(b · w)`. -/
theorem cramer3_dot (u v w a b : Vec3) :
    dot3 w (cross3 u v) * dot3 b a =
      dot3 a (cross3 v w) * dot3 b u +
      dot3 a (cross3 w u) * dot3 b v +
      dot3 a (cross3 u v) * dot3 b w := by
  dsimp [dot3, cross3]
  ring

/-- Two lifted points with proportional homogeneous vectors are equal. -/
lemma eq_of_smul_lift3 {p q : ℝ²} {a b : ℝ} (ha : a ≠ 0)
    (hx : a * (lift3 p).x = b * (lift3 q).x)
    (hy : a * (lift3 p).y = b * (lift3 q).y)
    (hz : a * (lift3 p).z = b * (lift3 q).z) : p = q := by
  dsimp [lift3] at hx hy hz
  have hab : a = b := by linarith
  subst hab
  ext i
  fin_cases i
  · exact mul_left_cancel₀ ha hx
  · exact mul_left_cancel₀ ha hy

/-- Distinct points in `ℝ²` have nonzero lifted cross product. -/
lemma cross3_lift3_ne_zero {p q : ℝ²} (hpq : p ≠ q) : cross3 (lift3 p) (lift3 q) ≠ ⟨0, 0, 0⟩ := by
  intro h0
  apply hpq
  have hx := congrArg Vec3.y h0
  have hy := congrArg Vec3.x h0
  dsimp [cross3, lift3] at hx hy
  ext i
  fin_cases i
  · change p 0 = q 0; linarith
  · change p 1 = q 1; linarith

/-- `r ∈ line[ℝ, p, q]` iff `dot3 (lift3 r) (cross3 (lift3 p) (lift3 q)) = 0` (for `p ≠ q`). -/
theorem mem_line_iff_dot3_cross3_eq_zero {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ dot3 (lift3 r) (cross3 (lift3 p) (lift3 q)) = 0 := by
  constructor
  · intro hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
    have h0 : t * (q 0 - p 0) + p 0 = r 0 := by
      have := congrArg (fun v : ℝ² => v 0) ht
      simpa [AffineMap.lineMap_apply] using this
    have h1 : t * (q 1 - p 1) + p 1 = r 1 := by
      have := congrArg (fun v : ℝ² => v 1) ht
      simpa [AffineMap.lineMap_apply] using this
    change r 0 * (p 1 * 1 - 1 * q 1) + r 1 * (1 * q 0 - p 0 * 1) + 1 * (p 0 * q 1 - p 1 * q 0) = 0
    rw [← h0, ← h1]
    ring
  · intro hdet
    change r 0 * (p 1 * 1 - 1 * q 1) + r 1 * (1 * q 0 - p 0 * 1) + 1 * (p 0 * q 1 - p 1 * q 0) = 0 at hdet
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    by_cases hx : p 0 = q 0
    · have hy : p 1 ≠ q 1 := by
        intro hy; apply hpq; ext i; fin_cases i
        · exact hx
        · exact hy
      have hsub : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hy.symm
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      have hrx : r 0 = q 0 := by
        rw [hx] at hdet
        have hprod : (r 0 - q 0) * (p 1 - q 1) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with hr0 | hp1
        · linarith
        · exfalso; apply hy; linarith
      ext i
      fin_cases i
      · change (r 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = r 0
        rw [hx, hrx]; ring
      · change (r 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = r 1
        field_simp [hsub]; ring
    · have hsub : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      fin_cases i
      · change (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = r 0
        field_simp [hsub]; ring
      · change (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = r 1
        field_simp [hsub]; linarith

/-! ### 2. Exact 3-Ray Cone Attachment & Proof of the Four Attachment Lemma -/

/-- Orient a dual plane normal `u` so that `dot3 u v > 0` (when `dot3 u v ≠ 0`). -/
noncomputable def orientPos (u v : Vec3) : Vec3 :=
  if 0 < dot3 u v then u else smul3 (-1) u

lemma dot3_orientPos_pos {u v : Vec3} (h : dot3 u v ≠ 0) : 0 < dot3 (orientPos u v) v := by
  unfold orientPos
  split_ifs with hpos
  · exact hpos
  · have hlt : dot3 u v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h
    dsimp [dot3, smul3] at hlt ⊢
    linarith

/-- Sign multiplier `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def sgnR (b : Bool) : ℝ := if b then 1 else -1

lemma sgnR_ne_zero (b : Bool) : sgnR b ≠ 0 := by cases b <;> simp [sgnR]

/-- Extreme ray `rayP` on `hq = 0, hr = 0` oriented with `dot3 hp rayP > 0`. -/
noncomputable def coneRayP (p q r : ℝ²) (sp sq : Bool) : Vec3 :=
  let v := cross3 (lift3 p) (lift3 q)
  let hq := smul3 (sgnR sq) (lift3 q)
  let hr := orientPos (lift3 r) v
  smul3 (sgnR (sp == sq)) (cross3 hq hr)

/-- Extreme ray `rayQ` on `hp = 0, hr = 0` oriented with `dot3 hq rayQ > 0`. -/
noncomputable def coneRayQ (p q r : ℝ²) (sp sq : Bool) : Vec3 :=
  let v := cross3 (lift3 p) (lift3 q)
  let hp := smul3 (sgnR sp) (lift3 p)
  let hr := orientPos (lift3 r) v
  smul3 (sgnR (sp == sq)) (cross3 hr hp)

/-- `r ∈ s \ {p, q}` is cone-attached to the ordinary pair `(p, q)` in quadrant `(sp, sq)` iff
every `t ∈ s \ {p, q}` has nonnegative oriented inner product on both extreme rays. -/
def IsQuadrantAttached (s : Finset ℝ²) (p q r : ℝ²) (sp sq : Bool) : Prop :=
  r ∈ s ∧ r ≠ p ∧ r ≠ q ∧
    let v := cross3 (lift3 p) (lift3 q)
    ∀ t ∈ s, t ≠ p → t ≠ q →
      0 ≤ dot3 (orientPos (lift3 t) v) (coneRayP p q r sp sq) ∧
      0 ≤ dot3 (orientPos (lift3 t) v) (coneRayQ p q r sp sq)

/-- **Four Attachment Uniqueness Theorem (Kelly–Moser Lemma 1 / Felsner Theorem 5.9):**
For any ordinary pair `(p, q)` of `s` and any fixed quadrant `(sp, sq) ∈ Bool × Bool`,
at most ONE point `r ∈ s` satisfies `IsQuadrantAttached s p q r sp sq`. -/
theorem unique_quadrant_attached {s : Finset ℝ²} {p q r₁ r₂ : ℝ²} (sp sq : Bool)
    (hord : ∀ t ∈ s, t ≠ p → t ≠ q → dot3 (lift3 t) (cross3 (lift3 p) (lift3 q)) ≠ 0)
    (h₁ : IsQuadrantAttached s p q r₁ sp sq)
    (h₂ : IsQuadrantAttached s p q r₂ sp sq) :
    r₁ = r₂ := by
  rcases h₁ with ⟨hr₁s, hr₁p, hr₁q, hatt₁⟩
  rcases h₂ with ⟨hr₂s, hr₂p, hr₂q, hatt₂⟩
  let v := cross3 (lift3 p) (lift3 q)
  let hp := smul3 (sgnR sp) (lift3 p)
  let hq := smul3 (sgnR sq) (lift3 q)
  let u₁ := orientPos (lift3 r₁) v
  let u₂ := orientPos (lift3 r₂) v
  let d₁ := dot3 u₁ v
  let d₂ := dot3 u₂ v
  have hv₁ : 0 < d₁ := dot3_orientPos_pos (hord r₁ hr₁s hr₁p hr₁q)
  have hv₂ : 0 < d₂ := dot3_orientPos_pos (hord r₂ hr₂s hr₂p hr₂q)
  have h12 := hatt₁ r₂ hr₂s hr₂p hr₂q
  have h21 := hatt₂ r₁ hr₁s hr₁p hr₁q
  have hanti_P : dot3 u₂ (coneRayP p q r₁ sp sq) = - dot3 u₁ (coneRayP p q r₂ sp sq) := by
    dsimp [coneRayP, hq, u₁, u₂, v, dot3, cross3, smul3]; ring
  have hanti_Q : dot3 u₂ (coneRayQ p q r₁ sp sq) = - dot3 u₁ (coneRayQ p q r₂ sp sq) := by
    dsimp [coneRayQ, hp, u₁, u₂, v, dot3, cross3, smul3]; ring
  have hzero_P : dot3 u₂ (coneRayP p q r₁ sp sq) = 0 := by linarith [h12.1, h21.1, hanti_P]
  have hzero_Q : dot3 u₂ (coneRayQ p q r₁ sp sq) = 0 := by linarith [h12.2, h21.2, hanti_Q]
  have hcP : dot3 u₂ (cross3 hq u₁) = 0 := by
    have hmul : sgnR (sp == sq) * dot3 u₂ (cross3 hq u₁) = 0 := by
      have heq : dot3 u₂ (coneRayP p q r₁ sp sq) = sgnR (sp == sq) * dot3 u₂ (cross3 hq u₁) := by
        dsimp [coneRayP, hq, u₁, v, dot3, cross3, smul3]; ring
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sgnR_ne_zero _)
  have hcQ : dot3 u₂ (cross3 u₁ hp) = 0 := by
    have hmul : sgnR (sp == sq) * dot3 u₂ (cross3 u₁ hp) = 0 := by
      have heq : dot3 u₂ (coneRayQ p q r₁ sp sq) = sgnR (sp == sq) * dot3 u₂ (cross3 u₁ hp) := by
        dsimp [coneRayQ, hp, u₁, v, dot3, cross3, smul3]; ring
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sgnR_ne_zero _)
  have hsgn_ne : sgnR sp * sgnR sq ≠ 0 := mul_ne_zero (sgnR_ne_zero sp) (sgnR_ne_zero sq)
  have hd1 : dot3 u₁ (cross3 hp hq) = (sgnR sp * sgnR sq) * d₁ := by
    dsimp [d₁, hp, hq, v, dot3, cross3, smul3]; ring
  have hd2 : dot3 u₂ (cross3 hp hq) = (sgnR sp * sgnR sq) * d₂ := by
    dsimp [d₂, hp, hq, v, dot3, cross3, smul3]; ring
  have hprop_x : d₁ * u₂.x = d₂ * u₁.x := by
    have hcr := cramer3_dot hp hq u₁ u₂ ⟨1, 0, 0⟩
    have he2 : dot3 ⟨1, 0, 0⟩ u₂ = u₂.x := by dsimp [dot3]; ring
    have he1 : dot3 ⟨1, 0, 0⟩ u₁ = u₁.x := by dsimp [dot3]; ring
    rw [hcP, hcQ, zero_mul, zero_mul, zero_add, zero_add, hd1, hd2, he2, he1] at hcr
    apply mul_left_cancel₀ hsgn_ne; linear_combination hcr
  have hprop_y : d₁ * u₂.y = d₂ * u₁.y := by
    have hcr := cramer3_dot hp hq u₁ u₂ ⟨0, 1, 0⟩
    have he2 : dot3 ⟨0, 1, 0⟩ u₂ = u₂.y := by dsimp [dot3]; ring
    have he1 : dot3 ⟨0, 1, 0⟩ u₁ = u₁.y := by dsimp [dot3]; ring
    rw [hcP, hcQ, zero_mul, zero_mul, zero_add, zero_add, hd1, hd2, he2, he1] at hcr
    apply mul_left_cancel₀ hsgn_ne; linear_combination hcr
  have hprop_z : d₁ * u₂.z = d₂ * u₁.z := by
    have hcr := cramer3_dot hp hq u₁ u₂ ⟨0, 0, 1⟩
    have he2 : dot3 ⟨0, 0, 1⟩ u₂ = u₂.z := by dsimp [dot3]; ring
    have he1 : dot3 ⟨0, 0, 1⟩ u₁ = u₁.z := by dsimp [dot3]; ring
    rw [hcP, hcQ, zero_mul, zero_mul, zero_add, zero_add, hd1, hd2, he2, he1] at hcr
    apply mul_left_cancel₀ hsgn_ne; linear_combination hcr
  have hu₁_pm : ∃ σ₁ : ℝ, σ₁ ≠ 0 ∧ u₁ = smul3 σ₁ (lift3 r₁) := by
    dsimp [u₁, orientPos]
    split_ifs
    · exact ⟨1, one_ne_zero, by ext <;> simp [smul3]⟩
    · exact ⟨-1, by norm_num, rfl⟩
  have hu₂_pm : ∃ σ₂ : ℝ, σ₂ ≠ 0 ∧ u₂ = smul3 σ₂ (lift3 r₂) := by
    dsimp [u₂, orientPos]
    split_ifs
    · exact ⟨1, one_ne_zero, by ext <;> simp [smul3]⟩
    · exact ⟨-1, by norm_num, rfl⟩
  obtain ⟨σ₁, hσ₁, hu₁_eq⟩ := hu₁_pm
  obtain ⟨σ₂, hσ₂, hu₂_eq⟩ := hu₂_pm
  have hx_smul : (d₂ * σ₁) * (lift3 r₁).x = (d₁ * σ₂) * (lift3 r₂).x := by
    have hux : u₁.x = σ₁ * (lift3 r₁).x := by rw [hu₁_eq]; rfl
    have huy : u₂.x = σ₂ * (lift3 r₂).x := by rw [hu₂_eq]; rfl
    calc (d₂ * σ₁) * (lift3 r₁).x = d₂ * (σ₁ * (lift3 r₁).x) := by ring
      _ = d₂ * u₁.x := by rw [← hux]
      _ = d₁ * u₂.x := hprop_x.symm
      _ = d₁ * (σ₂ * (lift3 r₂).x) := by rw [huy]
      _ = (d₁ * σ₂) * (lift3 r₂).x := by ring
  have hy_smul : (d₂ * σ₁) * (lift3 r₁).y = (d₁ * σ₂) * (lift3 r₂).y := by
    have hux : u₁.y = σ₁ * (lift3 r₁).y := by rw [hu₁_eq]; rfl
    have huy : u₂.y = σ₂ * (lift3 r₂).y := by rw [hu₂_eq]; rfl
    calc (d₂ * σ₁) * (lift3 r₁).y = d₂ * (σ₁ * (lift3 r₁).y) := by ring
      _ = d₂ * u₁.y := by rw [← hux]
      _ = d₁ * u₂.y := hprop_y.symm
      _ = d₁ * (σ₂ * (lift3 r₂).y) := by rw [huy]
      _ = (d₁ * σ₂) * (lift3 r₂).y := by ring
  have hz_smul : (d₂ * σ₁) * (lift3 r₁).z = (d₁ * σ₂) * (lift3 r₂).z := by
    have hux : u₁.z = σ₁ * (lift3 r₁).z := by rw [hu₁_eq]; rfl
    have huy : u₂.z = σ₂ * (lift3 r₂).z := by rw [hu₂_eq]; rfl
    calc (d₂ * σ₁) * (lift3 r₁).z = d₂ * (σ₁ * (lift3 r₁).z) := by ring
      _ = d₂ * u₁.z := by rw [← hux]
      _ = d₁ * u₂.z := hprop_z.symm
      _ = d₁ * (σ₂ * (lift3 r₂).z) := by rw [huy]
      _ = (d₁ * σ₂) * (lift3 r₂).z := by ring
  exact eq_of_smul_lift3 (mul_ne_zero (ne_of_gt hv₂) hσ₁) hx_smul hy_smul hz_smul

/-! ### 3. Barycentric Three Clause Step (Felsner Lemma 5.6 — Zero Distance, Zero Topology) -/

/-- Normalized barycentric height `γ(x) / (α(x) + β(x) + γ(x))` on a 3D cone `{α, β, γ ≥ 0}`. -/
noncomputable def baryHeight (α β γ x : Vec3) : ℝ :=
  dot3 γ x / (dot3 α x + dot3 β x + dot3 γ x)

/-- Linear combination `a • u + b • v` in `Vec3`. -/
def linComb3 (a : ℝ) (u : Vec3) (b : ℝ) (v : Vec3) : Vec3 :=
  ⟨a * u.x + b * v.x, a * u.y + b * v.y, a * u.z + b * v.z⟩

/-- **Barycentric Kelly Descent Lemma (Heart of Felsner Lemma 5.6):**
Let `x` lie strictly inside `{α > 0, β > 0, γ > 0}`, and let `v₁, v₂, v₃` lie on the base segment
`{γ = 0, α ≥ 0, β ≥ 0, α + β > 0}` with `v₂ = (1 - t) • v₁ + t • v₃` (`0 < t < 1`). If a plane
`M` passes through `v₂`, misses `v₁`, and misses `x`, then `M` meets either `(v₁, x)` or `(v₃, x)`
at a point `x'` strictly inside `{γ > 0, α ≥ 0, β ≥ 0}` with strictly smaller `baryHeight`. -/
theorem barycentric_three_clause_descent {α β γ M x v₁ v₂ v₃ : Vec3} {t : ℝ}
    (hαx : 0 ≤ dot3 α x) (hβx : 0 ≤ dot3 β x) (hγx : 0 < dot3 γ x)
    (hα1 : 0 ≤ dot3 α v₁) (hβ1 : 0 ≤ dot3 β v₁) (hγ1 : dot3 γ v₁ = 0) (hab1 : 0 < dot3 α v₁ + dot3 β v₁)
    (hα3 : 0 ≤ dot3 α v₃) (hβ3 : 0 ≤ dot3 β v₃) (hγ3 : dot3 γ v₃ = 0) (hab3 : 0 < dot3 α v₃ + dot3 β v₃)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hv₂ : v₂ = linComb3 (1 - t) v₁ t v₃)
    (hMv₂ : dot3 M v₂ = 0) (hMv₁ : dot3 M v₁ ≠ 0) (hMx : dot3 M x ≠ 0) :
    ∃ x' : Vec3,
      dot3 M x' = 0 ∧
      ((∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x' = linComb3 a v₁ b x) ∨
       (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x' = linComb3 a v₃ b x)) ∧
      0 ≤ dot3 α x' ∧ 0 ≤ dot3 β x' ∧ 0 < dot3 α x' + dot3 β x' ∧ 0 < dot3 γ x' ∧
      baryHeight α β γ x' < baryHeight α β γ x := by
  have hlin_v₂ : dot3 M v₂ = (1 - t) * dot3 M v₁ + t * dot3 M v₃ := by
    rw [hv₂]; dsimp [dot3, linComb3]; ring
  have hopp_13 : dot3 M v₁ * dot3 M v₃ < 0 := by
    have hrel : t * dot3 M v₃ = -(1 - t) * dot3 M v₁ := by linarith
    have hsq : t * (dot3 M v₁ * dot3 M v₃) = -(1 - t) * (dot3 M v₁) ^ 2 := by
      calc t * (dot3 M v₁ * dot3 M v₃) = dot3 M v₁ * (t * dot3 M v₃) := by ring
        _ = dot3 M v₁ * (-(1 - t) * dot3 M v₁) := by rw [hrel]
        _ = -(1 - t) * (dot3 M v₁) ^ 2 := by ring
    have hpos_sq : 0 < (dot3 M v₁) ^ 2 := sq_pos_of_ne_zero hMv₁
    have hrhs_neg : -(1 - t) * (dot3 M v₁) ^ 2 < 0 := by nlinarith
    nlinarith
  have hchoice : dot3 M v₁ * dot3 M x < 0 ∨ dot3 M v₃ * dot3 M x < 0 := by
    rcases lt_trichotomy (dot3 M x) 0 with hx_neg | hx_zero | hx_pos
    · rcases lt_trichotomy (dot3 M v₁) 0 with h1_neg | h1_zero | h1_pos
      · right; have h3_pos : 0 < dot3 M v₃ := by nlinarith
        nlinarith
      · exact (hMv₁ h1_zero).elim
      · left; nlinarith
    · exact (hMx hx_zero).elim
    · rcases lt_trichotomy (dot3 M v₁) 0 with h1_neg | h1_zero | h1_pos
      · left; nlinarith
      · exact (hMv₁ h1_zero).elim
      · right; have h3_neg : dot3 M v₃ < 0 := by nlinarith
        nlinarith
  have hbuild : ∀ (vk : Vec3),
      0 ≤ dot3 α vk → 0 ≤ dot3 β vk → dot3 γ vk = 0 → 0 < dot3 α vk + dot3 β vk →
      dot3 M vk * dot3 M x < 0 →
      ∃ x' : Vec3, dot3 M x' = 0 ∧
        (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x' = linComb3 a vk b x) ∧
        0 ≤ dot3 α x' ∧ 0 ≤ dot3 β x' ∧ 0 < dot3 α x' + dot3 β x' ∧ 0 < dot3 γ x' ∧
        baryHeight α β γ x' < baryHeight α β γ x := by
    intro vk hαk hβk hγk habk hprod_neg
    let a := |dot3 M x|
    let b := |dot3 M vk|
    have ha : 0 < a := abs_pos.mpr hMx
    have hMvk_ne : dot3 M vk ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    have hb : 0 < b := abs_pos.mpr hMvk_ne
    let x' := linComb3 a vk b x
    have hα_lin : dot3 α x' = a * dot3 α vk + b * dot3 α x := by dsimp [dot3, x', linComb3]; ring
    have hβ_lin : dot3 β x' = a * dot3 β vk + b * dot3 β x := by dsimp [dot3, x', linComb3]; ring
    have hγ_lin : dot3 γ x' = b * dot3 γ x := by
      have : dot3 γ x' = a * dot3 γ vk + b * dot3 γ x := by dsimp [dot3, x', linComb3]; ring
      rw [this, hγk]; ring
    have hα_nn : 0 ≤ dot3 α x' := by rw [hα_lin]; positivity
    have hβ_nn : 0 ≤ dot3 β x' := by rw [hβ_lin]; positivity
    have hγ_pos : 0 < dot3 γ x' := by rw [hγ_lin]; positivity
    have hab_pos : 0 < dot3 α x' + dot3 β x' := by rw [hα_lin, hβ_lin]; nlinarith
    refine ⟨x', ?_, ⟨a, b, ha, hb, rfl⟩, hα_nn, hβ_nn, hab_pos, hγ_pos, ?_⟩
    · have hlin : dot3 M x' = a * dot3 M vk + b * dot3 M x := by dsimp [dot3, x', linComb3]; ring
      rw [hlin]; dsimp [a, b]
      rcases lt_trichotomy (dot3 M x) 0 with hxn | hxz | hxp
      · have hvkp : 0 < dot3 M vk := by nlinarith
        rw [abs_of_neg hxn, abs_of_pos hvkp]; ring
      · exact (hMx hxz).elim
      · have hvkn : dot3 M vk < 0 := by nlinarith
        rw [abs_of_pos hxp, abs_of_neg hvkn]; ring
    · unfold baryHeight
      have hden_x : 0 < dot3 α x + dot3 β x + dot3 γ x := by linarith
      have hden_x' : 0 < dot3 α x' + dot3 β x' + dot3 γ x' := by linarith
      rw [div_lt_div_iff₀ hden_x' hden_x, hγ_lin, hα_lin, hβ_lin]
      have hpos3 : 0 < dot3 γ x * (a * (dot3 α vk + dot3 β vk)) := mul_pos hγx (mul_pos ha habk)
      linarith
  rcases hchoice with h1 | h3
  · obtain ⟨x', hM0, hcomb, hα', hβ', hab', hγ', hlt⟩ := hbuild v₁ hα1 hβ1 hγ1 hab1 h1
    exact ⟨x', hM0, Or.inl hcomb, hα', hβ', hab', hγ', hlt⟩
  · obtain ⟨x', hM0, hcomb, hα', hβ', hab', hγ', hlt⟩ := hbuild v₃ hα3 hβ3 hγ3 hab3 h3
    exact ⟨x', hM0, Or.inr hcomb, hα', hβ', hab', hγ', hlt⟩

/-! ### 4. Kelly–Moser Weight Double Counting & Derivation of All 4 `Erdos210` Theorems -/

open scoped Classical in
/-- **Kelly–Moser Double Counting Lemma (Felsner Theorem 5.9):**
Given a finite set `s` of planar points and `O = ordinaryLines s`, if an attachment relation
`Att : ℝ² → AffineSubspace ℝ ℝ² → Prop` satisfies:
1. Every `L ∈ O` contains `2` points of `s` and is attached to at most `4` points of `s`,
2. Every `p ∈ s` has `6 ≤ 3 * #{L ∈ O : p ∈ L} + 2 * #{L ∈ O : Att p L}`,
then `3 * s.card ≤ 7 * (ordinaryLines s).card`. -/
theorem kelly_moser_double_count (s : Finset ℝ²)
    (Att : ℝ² → AffineSubspace ℝ ℝ² → Prop)
    (hcol_att : ∀ L ∈ ordinaryLines s, (s.filter (fun p => Att p L)).card ≤ 4)
    (hrow : ∀ p ∈ s,
      6 ≤ 3 * ((ordinaryLines s).filter (fun L => p ∈ L)).card +
          2 * ((ordinaryLines s).filter (fun L => Att p L)).card) :
    3 * s.card ≤ 7 * (ordinaryLines s).card := by
  let O := ordinaryLines s
  have hcol_inc : ∀ L ∈ O, (s.filter (fun p => p ∈ L)).card = 2 := by
    intro L hL
    dsimp [O, ordinaryLines] at hL
    exact (Finset.mem_filter.mp hL).2
  have hsum_inc : (∑ p ∈ s, (O.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ O, (s.filter (fun p => p ∈ L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_att : (∑ p ∈ s, (O.filter (fun L => Att p L)).card) =
      ∑ L ∈ O, (s.filter (fun p => Att p L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : 6 * s.card ≤
      ∑ p ∈ s, (3 * (O.filter (fun L => p ∈ L)).card + 2 * (O.filter (fun L => Att p L)).card) := by
    calc 6 * s.card = ∑ _p ∈ s, 6 := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ s, (3 * (O.filter (fun L => p ∈ L)).card + 2 * (O.filter (fun L => Att p L)).card) :=
        Finset.sum_le_sum hrow
  have hhigh : (∑ p ∈ s, (3 * (O.filter (fun L => p ∈ L)).card + 2 * (O.filter (fun L => Att p L)).card)) ≤
      14 * O.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_inc, hsum_att]
    have h1 : (∑ L ∈ O, (s.filter (fun p => p ∈ L)).card) = 2 * O.card := by
      calc (∑ L ∈ O, (s.filter (fun p => p ∈ L)).card) = ∑ _L ∈ O, 2 := Finset.sum_congr rfl hcol_inc
        _ = 2 * O.card := by simp [Nat.mul_comm]
    have h2 : (∑ L ∈ O, (s.filter (fun p => Att p L)).card) ≤ 4 * O.card := by
      calc (∑ L ∈ O, (s.filter (fun p => Att p L)).card) ≤ ∑ _L ∈ O, 4 := Finset.sum_le_sum hcol_att
        _ = 4 * O.card := by simp [Nat.mul_comm]
    omega
  have hcomb := hlow.trans hhigh
  dsimp [O] at hcomb
  omega

end

/-! ### Upstream module `Erdos210/DegenerateLines.lean` -/

section

open _root_.EuclideanGeometry

private lemma line_eq_of_two_mem {a b x y : ℝ²}
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) (hxy : x ≠ y) :
    line[ℝ, x, y] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy

private lemma mem_ordinaryLines_of_only_two {s : Finset ℝ²} {x y : ℝ²}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (honly : ∀ z ∈ s, z ∈ line[ℝ, x, y] → z = x ∨ z = y) :
    line[ℝ, x, y] ∈ ordinaryLines s := by
  unfold ordinaryLines
  classical
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  refine ⟨⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩, ?_⟩
  have hfilt : (s.filter fun z => z ∈ line[ℝ, x, y]) = {x, y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun hz => honly z hz.1 hz.2
    · rintro (hzx | hzy)
      · rw [hzx]; exact ⟨hx, left_mem_affineSpan_pair ℝ x y⟩
      · rw [hzy]; exact ⟨hy, right_mem_affineSpan_pair ℝ x y⟩
  rw [hfilt, Finset.card_pair hxy]

/-- **Two-Line Pencil / Near-Pencil Bound (Felsner p. 74 Reduction):**
If `p ∈ s` (`3 ≤ s.card`) and every `z ∈ s \ {p}` lies on one of two distinct lines
`L₁ = line[ℝ, p, u]` or `L₂ = line[ℝ, p, v]` (`L₁ ≠ L₂`, both nonempty on `s \ {p}`),
then `3 * s.card ≤ 7 * (ordinaryLines s).card`. -/
theorem kelly_moser_of_two_lines_through_point {s : Finset ℝ²} {p u v : ℝ²}
    (hn : 3 ≤ s.card) (hps : p ∈ s) (_hpu : p ≠ u) (_hpv : p ≠ v)
    (hne_L : line[ℝ, p, u] ≠ line[ℝ, p, v])
    (hcov : ∀ z ∈ s, z ≠ p → z ∈ line[ℝ, p, u] ∨ z ∈ line[ℝ, p, v])
    [DecidablePred (fun z : ℝ² => z ∈ line[ℝ, p, u])]
    [DecidablePred (fun z : ℝ² => z ∈ line[ℝ, p, v])]
    (hA_ne : ((s.erase p).filter (fun z => z ∈ line[ℝ, p, u])).Nonempty)
    (hB_ne : ((s.erase p).filter (fun z => z ∈ line[ℝ, p, v])).Nonempty) :
    3 * s.card ≤ 7 * (ordinaryLines s).card := by
  classical
  let L₁ := line[ℝ, p, u]
  let L₂ := line[ℝ, p, v]
  let A := (s.erase p).filter (fun z => z ∈ L₁)
  let B := (s.erase p).filter (fun z => z ∈ L₂)
  have hA_pos : 1 ≤ A.card := by simpa [A] using Finset.card_pos.mpr hA_ne
  have hB_pos : 1 ≤ B.card := by simpa [B] using Finset.card_pos.mpr hB_ne
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have hzp : z ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hzA).1).1
    have hz1 : z ∈ L₁ := (Finset.mem_filter.mp hzA).2
    have hz2 : z ∈ L₂ := (Finset.mem_filter.mp hzB).2
    have heq1 : line[ℝ, p, z] = L₁ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p u) hz1 hzp.symm
    have heq2 : line[ℝ, p, z] = L₂ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p v) hz2 hzp.symm
    exact hne_L (heq1.symm.trans heq2)
  have hunion : A ∪ B = s.erase p := by
    ext z
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · rintro ⟨hzp, hzs⟩
      rcases hcov z hzs hzp with h1 | h2
      · exact Or.inl ⟨⟨hzp, hzs⟩, h1⟩
      · exact Or.inr ⟨⟨hzp, hzs⟩, h2⟩
  have hcard_sum : A.card + B.card = s.card - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hps]
  have hx_not_L2 : ∀ x ∈ A, x ∉ L₂ := fun x hx hx2 =>
    Finset.disjoint_left.mp hdisj hx (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hx2⟩)
  have hy_not_L1 : ∀ y ∈ B, y ∉ L₁ := fun y hy hy1 =>
    Finset.disjoint_right.mp hdisj hy (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hy1⟩)
  have hcross_ord : ∀ x ∈ A, ∀ y ∈ B, line[ℝ, x, y] ∈ ordinaryLines s ∧ p ∉ line[ℝ, x, y] := by
    intro x hx y hy
    have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
    have hxs : x ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
    have hx1 : x ∈ L₁ := (Finset.mem_filter.mp hx).2
    have hys : y ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2
    have hy2 : y ∈ L₂ := (Finset.mem_filter.mp hy).2
    have hxy : x ≠ y := fun h => hx_not_L2 x hx (h ▸ hy2)
    have hp_not : p ∉ line[ℝ, x, y] := by
      intro hp_mem
      have heq_xy : line[ℝ, p, x] = line[ℝ, x, y] := line_eq_of_two_mem hp_mem (left_mem_affineSpan_pair ℝ x y) hxp.symm
      have heq_L1 : line[ℝ, p, x] = L₁ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p u) hx1 hxp.symm
      exact hy_not_L1 y hy (heq_L1 ▸ heq_xy ▸ right_mem_affineSpan_pair ℝ x y)
    refine ⟨mem_ordinaryLines_of_only_two hxs hys hxy fun z hzs hz_mem => ?_, hp_not⟩
    by_cases hzp : z = p
    · exact (hp_not (hzp ▸ hz_mem)).elim
    · rcases hcov z hzs hzp with hz1 | hz2
      · left
        by_contra hzx
        have heq_xy : line[ℝ, x, z] = line[ℝ, x, y] := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ x y) hz_mem (Ne.symm hzx)
        have heq_L1 : line[ℝ, x, z] = L₁ := line_eq_of_two_mem hx1 hz1 (Ne.symm hzx)
        exact hy_not_L1 y hy (heq_L1 ▸ heq_xy ▸ right_mem_affineSpan_pair ℝ x y)
      · right
        by_contra hzy
        have heq_xy : line[ℝ, y, z] = line[ℝ, x, y] := line_eq_of_two_mem (right_mem_affineSpan_pair ℝ x y) hz_mem (Ne.symm hzy)
        have heq_L2 : line[ℝ, y, z] = L₂ := line_eq_of_two_mem hy2 hz2 (Ne.symm hzy)
        exact hx_not_L2 x hx (heq_L2 ▸ heq_xy ▸ left_mem_affineSpan_pair ℝ x y)
  let prodAB : Finset (ℝ² × ℝ²) := A ×ˢ B
  let crossImg := prodAB.image (fun q => line[ℝ, q.1, q.2])
  have hcross_sub : crossImg ⊆ ordinaryLines s := by
    intro L hL
    obtain ⟨⟨x, y⟩, hxy_mem, rfl⟩ := Finset.mem_image.mp hL
    rcases Finset.mem_product.mp hxy_mem with ⟨hx, hy⟩
    exact (hcross_ord x hx y hy).1
  have hcross_inj : Set.InjOn (fun q : ℝ² × ℝ² => line[ℝ, q.1, q.2]) (prodAB : Set (ℝ² × ℝ²)) := by
    rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hx₂, hy₂⟩
    dsimp at heq
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      have hx2_in : x₂ ∈ line[ℝ, x₁, y₁] := heq ▸ left_mem_affineSpan_pair ℝ x₂ y₂
      have h1_L1 : line[ℝ, x₁, x₂] = L₁ := line_eq_of_two_mem (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2 hne
      have h1_xy : line[ℝ, x₁, x₂] = line[ℝ, x₁, y₁] := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ x₁ y₁) hx2_in hne
      exact hy_not_L1 y₁ hy₁ (h1_L1 ▸ h1_xy ▸ right_mem_affineSpan_pair ℝ x₁ y₁)
    have hy_eq : y₁ = y₂ := by
      by_contra hne
      have hy2_in : y₂ ∈ line[ℝ, x₁, y₁] := heq ▸ right_mem_affineSpan_pair ℝ x₂ y₂
      have h2_L2 : line[ℝ, y₁, y₂] = L₂ := line_eq_of_two_mem (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2 hne
      have h2_xy : line[ℝ, y₁, y₂] = line[ℝ, x₁, y₁] := line_eq_of_two_mem (right_mem_affineSpan_pair ℝ x₁ y₁) hy2_in hne
      exact hx_not_L2 x₁ hx₁ (h2_L2 ▸ h2_xy ▸ left_mem_affineSpan_pair ℝ x₁ y₁)
    exact Prod.ext hx_eq hy_eq
  have hcross_card : crossImg.card = A.card * B.card := by
    rw [Finset.card_image_of_injOn hcross_inj, Finset.card_product]
  by_cases hA1 : A.card = 1
  · obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hA1
    have hx₀A : x₀ ∈ A := hx₀_eq ▸ Finset.mem_singleton_self x₀
    have hx₀p : x₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₀A).1).1
    have hx₀s : x₀ ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₀A).1).2
    have hx₀1 : x₀ ∈ L₁ := (Finset.mem_filter.mp hx₀A).2
    have hL1_eq : line[ℝ, p, x₀] = L₁ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p u) hx₀1 hx₀p.symm
    have hL1_ord : L₁ ∈ ordinaryLines s := by
      rw [← hL1_eq]
      refine mem_ordinaryLines_of_only_two hps hx₀s hx₀p.symm fun z hzs hz_mem => ?_
      by_cases hzp : z = p
      · exact Or.inl hzp
      · right
        have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzp, hzs⟩, hL1_eq ▸ hz_mem⟩
        rw [hx₀_eq] at hzA
        exact Finset.mem_singleton.mp hzA
    have hL1_not_cross : L₁ ∉ crossImg := by
      intro hmem
      obtain ⟨⟨x, y⟩, hxy_mem, heq⟩ := Finset.mem_image.mp hmem
      rcases Finset.mem_product.mp hxy_mem with ⟨hx, hy⟩
      exact (hcross_ord x hx y hy).2 (heq ▸ left_mem_affineSpan_pair ℝ p u)
    have hins_sub : insert L₁ crossImg ⊆ ordinaryLines s :=
      Finset.insert_subset_iff.mpr ⟨hL1_ord, hcross_sub⟩
    have hcard_ge : s.card - 1 ≤ (ordinaryLines s).card := by
      have := Finset.card_le_card hins_sub
      rw [Finset.card_insert_of_notMem hL1_not_cross, hcross_card, hA1, one_mul] at this
      omega
    omega
  · by_cases hB1 : B.card = 1
    · obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hB1
      have hy₀B : y₀ ∈ B := hy₀_eq ▸ Finset.mem_singleton_self y₀
      have hy₀p : y₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₀B).1).1
      have hy₀s : y₀ ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₀B).1).2
      have hy₀2 : y₀ ∈ L₂ := (Finset.mem_filter.mp hy₀B).2
      have hL2_eq : line[ℝ, p, y₀] = L₂ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p v) hy₀2 hy₀p.symm
      have hL2_ord : L₂ ∈ ordinaryLines s := by
        rw [← hL2_eq]
        refine mem_ordinaryLines_of_only_two hps hy₀s hy₀p.symm fun z hzs hz_mem => ?_
        by_cases hzp : z = p
        · exact Or.inl hzp
        · right
          have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzp, hzs⟩, hL2_eq ▸ hz_mem⟩
          rw [hy₀_eq] at hzB
          exact Finset.mem_singleton.mp hzB
      have hL2_not_cross : L₂ ∉ crossImg := by
        intro hmem
        obtain ⟨⟨x, y⟩, hxy_mem, heq⟩ := Finset.mem_image.mp hmem
        rcases Finset.mem_product.mp hxy_mem with ⟨hx, hy⟩
        exact (hcross_ord x hx y hy).2 (heq ▸ left_mem_affineSpan_pair ℝ p v)
      have hins_sub : insert L₂ crossImg ⊆ ordinaryLines s :=
        Finset.insert_subset_iff.mpr ⟨hL2_ord, hcross_sub⟩
      have hcard_ge : s.card - 1 ≤ (ordinaryLines s).card := by
        have := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem hL2_not_cross, hcross_card, hB1, mul_one] at this
        omega
      omega
    · have hA2 : 2 ≤ A.card := by omega
      have hB2 : 2 ≤ B.card := by omega
      have hZ : 2 * ((A.card : ℤ) + (B.card : ℤ) - 2) ≤ (A.card : ℤ) * (B.card : ℤ) := by
        have haZ : (2 : ℤ) ≤ A.card := by exact_mod_cast hA2
        have hbZ : (2 : ℤ) ≤ B.card := by exact_mod_cast hB2
        nlinarith
      have hprod_ge : 2 * (A.card + B.card - 2) ≤ A.card * B.card := by
        have hsum2 : 2 ≤ A.card + B.card := by omega
        zify [hsum2] at hZ ⊢
        exact hZ
      have hord_ge : A.card * B.card ≤ (ordinaryLines s).card := by
        rw [← hcross_card]; exact Finset.card_le_card hcross_sub
      omega

end

/-! ### Upstream module `Erdos210/ConeGlue.lean` -/

section

open _root_.EuclideanGeometry
lemma orientPos_swap_cross {u a b : Vec3} (h : dot3 u (cross3 a b) ≠ 0) :
    orientPos u (cross3 b a) = smul3 (-1) (orientPos u (cross3 a b)) := by
  have hswap : dot3 u (cross3 b a) = -dot3 u (cross3 a b) := by dsimp [dot3, cross3]; ring
  unfold orientPos
  rw [hswap]
  by_cases hp : 0 < dot3 u (cross3 a b)
  · have hn : ¬ (0 < -dot3 u (cross3 a b)) := by linarith
    simp [hp, hn]
  · have hlt : dot3 u (cross3 a b) < 0 := lt_of_le_of_ne (le_of_not_gt hp) h
    have hpos' : 0 < -dot3 u (cross3 a b) := by linarith
    simp only [hp, hpos', ↓reduceIte]
    ext <;> dsimp [smul3] <;> ring

/-! ### 2. Swap Symmetry `(p, q) ↔ (q, p)` and Line-Level Attachment Bound (`≤ 4`) -/

/-- Swapping `(p, q)` with `(q, p)` maps quadrant `(sp, sq)` to `(!sq, !sp)`. -/
theorem isQuadrantAttached_swap {s : Finset ℝ²} {p q r : ℝ²} {sp sq : Bool}
    (hord : ∀ t ∈ s, t ≠ p → t ≠ q → dot3 (lift3 t) (cross3 (lift3 p) (lift3 q)) ≠ 0)
    (h : IsQuadrantAttached s p q r sp sq) :
    IsQuadrantAttached s q p r (!sq) (!sp) := by
  rcases h with ⟨hrs, hrp, hrq, hatt⟩
  refine ⟨hrs, hrq, hrp, fun t hts htq htp => ?_⟩
  have htr_ord := hord r hrs hrp hrq
  have htt_ord := hord t hts htp htq
  have hor_r := orientPos_swap_cross (u := lift3 r) (a := lift3 p) (b := lift3 q) htr_ord
  have hor_t := orientPos_swap_cross (u := lift3 t) (a := lift3 p) (b := lift3 q) htt_ord
  obtain ⟨hP, hQ⟩ := hatt t hts htp htq
  have hbeq : ((!sq) == (!sp)) = (sp == sq) := by cases sp <;> cases sq <;> rfl
  have hsgn_not : ∀ b : Bool, sgnR (!b) = -sgnR b := fun b => by cases b <;> simp [sgnR]
  constructor
  · have heq : dot3 (orientPos (lift3 t) (cross3 (lift3 q) (lift3 p)))
        (coneRayP q p r (!sq) (!sp)) =
        dot3 (orientPos (lift3 t) (cross3 (lift3 p) (lift3 q)))
        (coneRayQ p q r sp sq) := by
      dsimp [coneRayP, coneRayQ]
      rw [hor_r, hor_t, hbeq, hsgn_not sp]
      dsimp [dot3, cross3, smul3]
      ring
    linarith
  · have heq : dot3 (orientPos (lift3 t) (cross3 (lift3 q) (lift3 p)))
        (coneRayQ q p r (!sq) (!sp)) =
        dot3 (orientPos (lift3 t) (cross3 (lift3 p) (lift3 q)))
        (coneRayP p q r sp sq) := by
      dsimp [coneRayP, coneRayQ]
      rw [hor_r, hor_t, hbeq, hsgn_not sq]
      dsimp [dot3, cross3, smul3]
      ring
    linarith

/-- Endpoint-order-independent attachment relation `Att r L` on affine lines `L`. -/
def IsLineAttached (s : Finset ℝ²) (r : ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ L = line[ℝ, p, q] ∧
    ∃ sp sq : Bool, IsQuadrantAttached s p q r sp sq

/-- **Line-Level Four-Attachment Theorem (Discharging `hcol_att` of `kelly_moser_double_count`):**
Every ordinary line `L ∈ ordinaryLines s` is attached to at most `4` points of `s`. -/
theorem line_attached_le_four (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ ordinaryLines s)
    [DecidablePred (fun r : ℝ² => IsLineAttached s r L)] :
    (s.filter (fun r => IsLineAttached s r L)).card ≤ 4 := by
  classical
  have hL' : L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
      fun L => (s.filter fun p => p ∈ L).card = 2 := by
    simpa [ordinaryLines] using hL
  rcases Finset.mem_filter.mp hL' with ⟨himg, hcard2⟩
  obtain ⟨⟨p₀, q₀⟩, hpq_mem, rfl⟩ := Finset.mem_image.mp himg
  rcases Finset.mem_filter.mp hpq_mem with ⟨hpq_prod, hp₀q₀⟩
  rcases Finset.mem_product.mp hpq_prod with ⟨hp₀s, hq₀s⟩
  dsimp at hp₀q₀ hcard2 ⊢
  have hsub_pair : ({p₀, q₀} : Finset ℝ²) ⊆ s.filter (fun x => x ∈ line[ℝ, p₀, q₀]) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxp | hxq
    · rw [hxp]; exact Finset.mem_filter.mpr ⟨hp₀s, left_mem_affineSpan_pair ℝ p₀ q₀⟩
    · rw [Finset.mem_singleton.mp hxq]
      exact Finset.mem_filter.mpr ⟨hq₀s, right_mem_affineSpan_pair ℝ p₀ q₀⟩
  have hfilt_eq : s.filter (fun x => x ∈ line[ℝ, p₀, q₀]) = {p₀, q₀} :=
    (Finset.eq_of_subset_of_card_le hsub_pair (by rw [hcard2, Finset.card_pair hp₀q₀])).symm
  have hord₀ : ∀ t ∈ s, t ≠ p₀ → t ≠ q₀ →
      dot3 (lift3 t) (cross3 (lift3 p₀) (lift3 q₀)) ≠ 0 := by
    intro t hts htp htq h0
    have ht_mem : t ∈ line[ℝ, p₀, q₀] := (mem_line_iff_dot3_cross3_eq_zero hp₀q₀).mpr h0
    have ht_in : t ∈ ({p₀, q₀} : Finset ℝ²) := hfilt_eq ▸ Finset.mem_filter.mpr ⟨hts, ht_mem⟩
    rcases Finset.mem_insert.mp ht_in with rfl | htq'
    · exact htp rfl
    · exact htq (Finset.mem_singleton.mp htq')
  have hred : ∀ r ∈ s, IsLineAttached s r line[ℝ, p₀, q₀] →
      ∃ sp sq : Bool, IsQuadrantAttached s p₀ q₀ r sp sq := by
    rintro r _ ⟨p, hps, q, hqs, hpq, hLeq, sp, sq, hatt⟩
    have hp_in : p ∈ ({p₀, q₀} : Finset ℝ²) := by
      rw [← hfilt_eq]; exact Finset.mem_filter.mpr ⟨hps, hLeq ▸ left_mem_affineSpan_pair ℝ p q⟩
    have hq_in : q ∈ ({p₀, q₀} : Finset ℝ²) := by
      rw [← hfilt_eq]; exact Finset.mem_filter.mpr ⟨hqs, hLeq ▸ right_mem_affineSpan_pair ℝ p q⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
    have hord_qp : ∀ t ∈ s, t ≠ q₀ → t ≠ p₀ →
        dot3 (lift3 t) (cross3 (lift3 q₀) (lift3 p₀)) ≠ 0 := by
      intro t hts htq htp h0
      apply hord₀ t hts htp htq
      have : dot3 (lift3 t) (cross3 (lift3 q₀) (lift3 p₀)) =
          -dot3 (lift3 t) (cross3 (lift3 p₀) (lift3 q₀)) := by dsimp [dot3, cross3]; ring
      linarith
    rcases hp_in with hp1 | hp2 <;> rcases hq_in with hq1 | hq2
    · exact (hpq (hp1.trans hq1.symm)).elim
    · rw [hp1, hq2] at hatt; exact ⟨sp, sq, hatt⟩
    · rw [hp2, hq1] at hatt; exact ⟨!sq, !sp, isQuadrantAttached_swap hord_qp hatt⟩
    · exact (hpq (hp2.trans hq2.symm)).elim
  let quads : Finset (Bool × Bool) := Finset.univ
  have hcov : s.filter (fun r => IsLineAttached s r line[ℝ, p₀, q₀]) ⊆
      quads.biUnion (fun qd => s.filter (fun r => IsQuadrantAttached s p₀ q₀ r qd.1 qd.2)) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrs, hLa⟩
    obtain ⟨sp, sq, hatt⟩ := hred r hrs hLa
    exact Finset.mem_biUnion.mpr ⟨(sp, sq), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hrs, hatt⟩⟩
  calc (s.filter (fun r => IsLineAttached s r line[ℝ, p₀, q₀])).card
      ≤ (quads.biUnion (fun qd => s.filter (fun r => IsQuadrantAttached s p₀ q₀ r qd.1 qd.2))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ qd ∈ quads, (s.filter (fun r => IsQuadrantAttached s p₀ q₀ r qd.1 qd.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _qd ∈ quads, 1 := by
        refine Finset.sum_le_sum fun qd _ => ?_
        rw [Finset.card_le_one_iff]
        intro r₁ r₂ hr₁ hr₂
        simp only [Finset.mem_filter] at hr₁ hr₂
        exact unique_quadrant_attached qd.1 qd.2 hord₀ hr₁.2 hr₂.2
    _ = 4 := by simp [quads]

/-! ### 3. Pencil Dichotomy (`= 2` Degenerate Pencil vs. `≥ 3` Pencils Around Every `p ∈ s`) -/

/-- Connecting lines from `p` to `s \ {p}`. -/
noncomputable def pencilLines (s : Finset ℝ²) (p : ℝ²) : Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact (s.erase p).image (fun q => line[ℝ, p, q])

/-- Every point `p ∈ s` of a noncollinear set `s` (`3 ≤ s.card`) sends at least `2` distinct
connecting lines to `s \ {p}`. -/
theorem two_le_card_pencilLines {s : Finset ℝ²} {p : ℝ²}
    (hn : 3 ≤ s.card) (hncol : ¬ Collinear ℝ (s : Set ℝ²)) (hps : p ∈ s) :
    2 ≤ (pencilLines s p).card := by
  classical
  have herase_card : 2 ≤ (s.erase p).card := by
    rw [Finset.card_erase_of_mem hps]; omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase p).card)
  have hup : u ≠ p := (Finset.mem_erase.mp hu_mem).1
  have hL_in : line[ℝ, p, u] ∈ pencilLines s p := by
    unfold pencilLines; exact Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩
  by_contra hlt
  have hle1 : (pencilLines s p).card ≤ 1 := by omega
  have heq_sing : pencilLines s p = {line[ℝ, p, u]} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hL_in, fun L hL => ?_⟩
    exact Finset.card_le_one_iff.mp hle1 hL hL_in
  apply hncol
  refine collinear_iff_of_mem (Finset.mem_coe.mpr hps) |>.mpr ⟨u -ᵥ p, fun z hzs => ?_⟩
  by_cases hzp : z = p
  · exact ⟨0, by simp [hzp]⟩
  · have hz_er : z ∈ s.erase p := Finset.mem_erase.mpr ⟨hzp, hzs⟩
    have hzL : line[ℝ, p, z] ∈ pencilLines s p := by
      unfold pencilLines; exact Finset.mem_image.mpr ⟨z, hz_er, rfl⟩
    rw [heq_sing, Finset.mem_singleton] at hzL
    have hz_in : z ∈ line[ℝ, p, u] := hzL ▸ right_mem_affineSpan_pair ℝ p z
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_in
    refine ⟨t, ?_⟩
    simpa [AffineMap.lineMap_apply] using ht.symm

/-- **Pencil Dichotomy Theorem:** For any noncollinear `s : Finset ℝ²` (`3 ≤ s.card`), either
some `p ∈ s` is covered by two distinct lines `line[ℝ, p, u] ≠ line[ℝ, p, v]` with `u, v ∈ s \ {p}`
(the exact input to `Erdos210DegenerateLines.kelly_moser_of_two_lines_through_point`), or every
`p ∈ s` has `3 ≤ (pencilLines s p).card`. -/
theorem pencil_dichotomy {s : Finset ℝ²}
    (hn : 3 ≤ s.card) (hncol : ¬ Collinear ℝ (s : Set ℝ²)) :
    (∃ p ∈ s, ∃ u ∈ s.erase p, ∃ v ∈ s.erase p,
      line[ℝ, p, u] ≠ line[ℝ, p, v] ∧
      ∀ z ∈ s, z ≠ p → z ∈ line[ℝ, p, u] ∨ z ∈ line[ℝ, p, v]) ∨
    (∀ p ∈ s, 3 ≤ (pencilLines s p).card) := by
  classical
  by_cases h3 : ∀ p ∈ s, 3 ≤ (pencilLines s p).card
  · exact Or.inr h3
  · left
    push Not at h3
    obtain ⟨p, hps, hlt3⟩ := h3
    have hge2 := two_le_card_pencilLines hn hncol hps
    have heq2 : (pencilLines s p).card = 2 := by omega
    obtain ⟨L₁, L₂, hL12, hpencil_eq⟩ := Finset.card_eq_two.mp heq2
    have hL1_mem : L₁ ∈ pencilLines s p := hpencil_eq ▸ Finset.mem_insert_self L₁ {L₂}
    have hL2_mem : L₂ ∈ pencilLines s p :=
      hpencil_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self L₂)
    unfold pencilLines at hL1_mem hL2_mem
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hL1_mem
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hL2_mem
    refine ⟨p, hps, u, hu, v, hv, hL12, fun z hzs hzp => ?_⟩
    have hz_in : line[ℝ, p, z] ∈ pencilLines s p := by
      unfold pencilLines; exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzp, hzs⟩, rfl⟩
    rw [hpencil_eq, Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with h1 | h2
    · exact Or.inl (h1 ▸ right_mem_affineSpan_pair ℝ p z)
    · exact Or.inr (h2 ▸ right_mem_affineSpan_pair ℝ p z)

/-! ### 4. Finite Barycentric Minimum Principle (Closing Felsner Lemma 5.6) -/

/-! ### 5. Near-Pencil Construction & Proof of `∀ n ≥ 3, f n ≤ n` -/

noncomputable def pt2 (x y : ℝ) : ℝ² := !₂[x, y]

@[simp] lemma pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl
@[simp] lemma pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

private lemma pt2_axis_injective : Function.Injective (fun k : ℕ => pt2 (k : ℝ) 0) := by
  intro a b h
  have h0 : (a : ℝ) = (b : ℝ) := congrArg (fun v : ℝ² => v 0) h
  exact Nat.cast_injective h0

private lemma apex_not_mem_axis (m : ℕ) :
    pt2 0 1 ∉ (Finset.range m).image (fun k : ℕ => pt2 (k : ℝ) 0) := by
  intro hmem
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  have h1 := congrArg (fun v : ℝ² => v 1) hk
  simp at h1

private lemma nearPencil_not_collinear {n : ℕ} (hn : 3 ≤ n) :
    ¬ Collinear ℝ ((insert (pt2 0 1) ((Finset.range (n - 1)).image (fun k : ℕ => pt2 (k : ℝ) 0)) : Finset ℝ²) : Set ℝ²) := by
  let S : Finset ℝ² := insert (pt2 0 1) ((Finset.range (n - 1)).image (fun k : ℕ => pt2 (k : ℝ) 0))
  have hp0 : pt2 0 0 ∈ S := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)
    simp
  have hp1 : pt2 1 0 ∈ S := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), ?_⟩)
    simp
  have hq : pt2 0 1 ∈ S := Finset.mem_insert_self _ _
  intro hcol
  rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp0)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t1, ht1⟩ := hv (pt2 1 0) (Finset.mem_coe.mpr hp1)
  obtain ⟨tq, htq⟩ := hv (pt2 0 1) (Finset.mem_coe.mpr hq)
  have ht1_0 : t1 * v 0 = 1 := by simpa using congrArg (fun w : ℝ² => w 0) ht1.symm
  have ht1_1 : t1 * v 1 = 0 := by simpa using congrArg (fun w : ℝ² => w 1) ht1
  have htq_0 : tq * v 0 = 0 := by simpa using congrArg (fun w : ℝ² => w 0) htq
  have htq_1 : tq * v 1 = 1 := by simpa using congrArg (fun w : ℝ² => w 1) htq.symm
  have ht1_ne : t1 ≠ 0 := fun h => by rw [h, zero_mul] at ht1_0; norm_num at ht1_0
  have hv1 : v 1 = 0 := (mul_eq_zero.mp ht1_1).resolve_left ht1_ne
  rw [hv1, mul_zero] at htq_1
  norm_num at htq_1

/-- **Near-Pencil Upper Bound (Discharging `hUpper` of `all_four_erdos_210_of_kelly_moser`):**
For every `n ≥ 3`, `f n ≤ n`. -/
theorem near_pencil_upper_bound (n : ℕ) (hn : 3 ≤ n) : f n ≤ n := by
  classical
  let axis : Finset ℝ² := (Finset.range (n - 1)).image (fun k : ℕ => pt2 (k : ℝ) 0)
  let q₀ : ℝ² := pt2 0 1
  let S : Finset ℝ² := insert q₀ axis
  have haxis_card : axis.card = n - 1 := by
    rw [Finset.card_image_of_injective _ pt2_axis_injective, Finset.card_range]
  have hS_card : S.card = n := by
    rw [Finset.card_insert_of_notMem (apex_not_mem_axis (n - 1)), haxis_card]; omega
  have hncol : ¬ Collinear ℝ (S : Set ℝ²) := nearPencil_not_collinear hn
  have hord_le : (ordinaryLines S).card ≤ n := by
    let Laxis : AffineSubspace ℝ ℝ² := line[ℝ, pt2 0 0, pt2 1 0]
    have hmem_Laxis : ∀ x ∈ axis, x ∈ Laxis := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(k : ℝ), ?_⟩
      ext i; fin_cases i <;> simp [AffineMap.lineMap_apply]
    have hsub : ordinaryLines S ⊆ insert Laxis (axis.image (fun x => line[ℝ, q₀, x])) := by
      intro L hL
      have hL' : L ∈ (((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
          fun L => (S.filter fun p => p ∈ L).card = 2 := by
        simpa [ordinaryLines] using hL
      rcases Finset.mem_filter.mp hL' with ⟨himg, _⟩
      obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := Finset.mem_image.mp himg
      rcases Finset.mem_filter.mp hab_mem with ⟨hab_prod, hab_ne⟩
      rcases Finset.mem_product.mp hab_prod with ⟨haS, hbS⟩
      dsimp at hab_ne ⊢
      rcases Finset.mem_insert.mp haS with rfl | ha_ax
      · rcases Finset.mem_insert.mp hbS with rfl | hb_ax
        · exact (hab_ne rfl).elim
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb_ax, rfl⟩)
      · rcases Finset.mem_insert.mp hbS with rfl | hb_ax
        · have hcomm : line[ℝ, a, q₀] = line[ℝ, q₀, a] := by simp [Set.pair_comm]
          rw [hcomm]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha_ax, rfl⟩)
        · have heq : line[ℝ, a, b] = Laxis :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne (hmem_Laxis a ha_ax) (hmem_Laxis b hb_ax) hab_ne
          exact heq ▸ Finset.mem_insert_self _ _
    calc (ordinaryLines S).card
        ≤ (insert Laxis (axis.image (fun x => line[ℝ, q₀, x]))).card := Finset.card_le_card hsub
      _ ≤ (axis.image (fun x => line[ℝ, q₀, x])).card + 1 := Finset.card_insert_le _ _
      _ ≤ axis.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = n := by rw [haxis_card]; omega
  have hmem_f : (ordinaryLines S).card ∈ {m : ℕ | ∃ s : Finset ℝ²,
      s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m} :=
    ⟨S, hS_card, hncol, rfl⟩
  exact (Nat.sInf_le hmem_f).trans hord_le

end

/-! ### Upstream module `Erdos210/ConeBasis.lean` -/

/-!
# Erdős Problem 210: Projective Simplicial Cone Basis, Ray-Sign Attachment & 3-Point Betweenness
-/

section

open _root_.EuclideanGeometry
/-! ### 1. 3D Vector Proportionality & Dual Orthogonality Lemmas -/

lemma smul3_smul3 (a b : ℝ) (u : Vec3) : smul3 a (smul3 b u) = smul3 (a * b) u := by
  ext <;> dsimp [smul3] <;> ring

lemma dot3_smul3_left (c : ℝ) (u v : Vec3) : dot3 (smul3 c u) v = c * dot3 u v := by
  dsimp [dot3, smul3]; ring

lemma dot3_smul3_right (c : ℝ) (u v : Vec3) : dot3 u (smul3 c v) = c * dot3 u v := by
  dsimp [dot3, smul3]; ring

lemma dot3_linComb3_right (M : Vec3) (a : ℝ) (u : Vec3) (b : ℝ) (v : Vec3) :
    dot3 M (linComb3 a u b v) = a * dot3 M u + b * dot3 M v := by
  dsimp [dot3, linComb3]; ring

lemma cross3_smul3_left (c : ℝ) (u v : Vec3) : cross3 (smul3 c u) v = smul3 c (cross3 u v) := by
  ext <;> dsimp [cross3, smul3] <;> ring

lemma cross3_smul3_right (c : ℝ) (u v : Vec3) : cross3 u (smul3 c v) = smul3 c (cross3 u v) := by
  ext <;> dsimp [cross3, smul3] <;> ring

lemma dot3_self_pos {v : Vec3} (hv : v ≠ ⟨0, 0, 0⟩) : 0 < dot3 v v := by
  by_contra hle
  have hx0 : v.x = 0 := by dsimp [dot3] at hle; nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hy0 : v.y = 0 := by dsimp [dot3] at hle; nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hz0 : v.z = 0 := by dsimp [dot3] at hle; nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  apply hv; ext <;> assumption

lemma orientPos_eq_smul3 (u v : Vec3) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ orientPos u v = smul3 σ u := by
  unfold orientPos
  split_ifs
  · exact ⟨1, Or.inl rfl, by ext <;> simp [smul3]⟩
  · exact ⟨-1, Or.inr rfl, rfl⟩

/-- If `cross3 a b = 0` and `b ≠ 0`, then `a` is an explicit scalar multiple of `b`. -/
lemma eq_smul3_of_cross3_eq_zero {a b : Vec3} (h : cross3 a b = ⟨0, 0, 0⟩) (hb : b ≠ ⟨0, 0, 0⟩) :
    a = smul3 (dot3 a b / dot3 b b) b := by
  have hbb : dot3 b b ≠ 0 := ne_of_gt (dot3_self_pos hb)
  have hx := congrArg Vec3.x h
  have hy := congrArg Vec3.y h
  have hz := congrArg Vec3.z h
  dsimp [cross3] at hx hy hz
  ext
  · dsimp [smul3]; rw [div_mul_eq_mul_div, eq_div_iff hbb]; dsimp [dot3]; linear_combination b.y * hz - b.z * hy
  · dsimp [smul3]; rw [div_mul_eq_mul_div, eq_div_iff hbb]; dsimp [dot3]; linear_combination b.z * hx - b.x * hz
  · dsimp [smul3]; rw [div_mul_eq_mul_div, eq_div_iff hbb]; dsimp [dot3]; linear_combination b.x * hy - b.y * hx

/-- Two vectors orthogonal to the same linearly independent pair `(u, v)` have zero cross product. -/
lemma cross3_eq_zero_of_ortho_pair {a b u v : Vec3}
    (hau : dot3 a u = 0) (hav : dot3 a v = 0)
    (hbu : dot3 b u = 0) (hbv : dot3 b v = 0)
    (huv : cross3 u v ≠ ⟨0, 0, 0⟩) :
    cross3 a b = ⟨0, 0, 0⟩ := by
  let n := cross3 u v
  have hnn : dot3 n n ≠ 0 := ne_of_gt (dot3_self_pos huv)
  have han : cross3 a n = ⟨0, 0, 0⟩ := by
    have : cross3 a n = linComb3 (dot3 a v) u (-dot3 a u) v := by
      ext <;> dsimp [n, cross3, dot3, linComb3] <;> ring
    rw [this, hau, hav]; ext <;> simp [linComb3]
  have hbn : cross3 b n = ⟨0, 0, 0⟩ := by
    have : cross3 b n = linComb3 (dot3 b v) u (-dot3 b u) v := by
      ext <;> dsimp [n, cross3, dot3, linComb3] <;> ring
    rw [this, hbu, hbv]; ext <;> simp [linComb3]
  have hnab : dot3 n (cross3 a b) = 0 := by
    have : dot3 n (cross3 a b) = dot3 a u * dot3 b v - dot3 a v * dot3 b u := by
      dsimp [n, dot3, cross3]; ring
    rw [this, hau, hav]; ring
  have hanx := congrArg Vec3.x han; have hany := congrArg Vec3.y han; have hanz := congrArg Vec3.z han
  have hbnx := congrArg Vec3.x hbn; have hbny := congrArg Vec3.y hbn; have hbnz := congrArg Vec3.z hbn
  have hmul_x : dot3 n n * (cross3 a b).x =
      dot3 n (cross3 a b) * n.x - dot3 a n * (cross3 b n).x + dot3 b n * (cross3 a n).x := by
    dsimp [dot3, cross3]; ring
  have hmul_y : dot3 n n * (cross3 a b).y =
      dot3 n (cross3 a b) * n.y - dot3 a n * (cross3 b n).y + dot3 b n * (cross3 a n).y := by
    dsimp [dot3, cross3]; ring
  have hmul_z : dot3 n n * (cross3 a b).z =
      dot3 n (cross3 a b) * n.z - dot3 a n * (cross3 b n).z + dot3 b n * (cross3 a n).z := by
    dsimp [dot3, cross3]; ring
  rw [hnab, hanx, hbnx] at hmul_x
  rw [hnab, hany, hbny] at hmul_y
  rw [hnab, hanz, hbnz] at hmul_z
  ext
  · exact (mul_eq_zero.mp (by linarith : dot3 n n * (cross3 a b).x = 0)).resolve_left hnn
  · exact (mul_eq_zero.mp (by linarith : dot3 n n * (cross3 a b).y = 0)).resolve_left hnn
  · exact (mul_eq_zero.mp (by linarith : dot3 n n * (cross3 a b).z = 0)).resolve_left hnn

/-- If `w ≠ 0` satisfies `dot3 (lift3 a) w = 0` and `dot3 (lift3 b) w = 0` (`a ≠ b`), then `w` is a
nonzero scalar multiple of `cross3 (lift3 a) (lift3 b)`. -/
lemma eq_smul3_cross3_of_ortho {a b : ℝ²} {w : Vec3} (hab : a ≠ b) (hw : w ≠ ⟨0, 0, 0⟩)
    (ha : dot3 (lift3 a) w = 0) (hb : dot3 (lift3 b) w = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ w = smul3 c (cross3 (lift3 a) (lift3 b)) := by
  let v := cross3 (lift3 a) (lift3 b)
  have hv_ne : v ≠ ⟨0, 0, 0⟩ := cross3_lift3_ne_zero hab
  have hcr : cross3 w v = ⟨0, 0, 0⟩ := by
    have : cross3 w v = linComb3 (dot3 (lift3 b) w) (lift3 a) (-dot3 (lift3 a) w) (lift3 b) := by
      ext <;> dsimp [v, cross3, dot3, linComb3] <;> ring
    rw [this, ha, hb]; ext <;> simp [linComb3]
  have heq := eq_smul3_of_cross3_eq_zero hcr hv_ne
  refine ⟨dot3 w v / dot3 v v, ?_, heq⟩
  intro hc0
  rw [hc0] at heq
  apply hw; rw [heq]; ext <;> simp [smul3]

/-- Two points `a, b ∈ ℝ²` whose lifts both vanish on two non-proportional vectors `u, v` are equal. -/
lemma eq_of_lift3_ortho_pair {a b : ℝ²} {u v : Vec3} (huv : cross3 u v ≠ ⟨0, 0, 0⟩)
    (hau : dot3 (lift3 a) u = 0) (hav : dot3 (lift3 a) v = 0)
    (hbu : dot3 (lift3 b) u = 0) (hbv : dot3 (lift3 b) v = 0) :
    a = b := by
  by_contra hab
  exact cross3_lift3_ne_zero hab (cross3_eq_zero_of_ortho_pair hau hav hbu hbv huv)

/-! ### 2. Ray-Sign Criterion for `IsLineAttached` -/

private lemma sgnR_beq_mul_right (su sw : Bool) : sgnR (su == sw) * sgnR sw = sgnR su := by
  cases su <;> cases sw <;> simp [sgnR]

private lemma sgnR_beq_mul_left (su sw : Bool) : sgnR (su == sw) * sgnR su = sgnR sw := by
  cases su <;> cases sw <;> simp [sgnR]

theorem isLineAttached_of_ray_nonneg {s : Finset ℝ²} {u w p : ℝ²}
    (hus : u ∈ s) (hws : w ∈ s) (hps : p ∈ s) (huw : u ≠ w)
    (hpu : p ≠ u) (hpw : p ≠ w)
    (hord : ∀ t ∈ s, t ≠ u → t ≠ w → dot3 (lift3 t) (cross3 (lift3 u) (lift3 w)) ≠ 0)
    {xstar wu ww : Vec3} {sx cu cw : ℝ}
    (hsx : sx ≠ 0) (hxstar : xstar = smul3 sx (cross3 (lift3 u) (lift3 w)))
    (hcu : cu ≠ 0) (hwu : wu = smul3 cu (cross3 (lift3 u) (lift3 p)))
    (hcw : cw ≠ 0) (hww : ww = smul3 cw (cross3 (lift3 w) (lift3 p)))
    (hray : ∀ t ∈ s, t ≠ u → t ≠ w → t ≠ p →
      0 ≤ dot3 (orientPos (lift3 t) xstar) wu ∧
      0 ≤ dot3 (orientPos (lift3 t) xstar) ww) :
    IsLineAttached s p line[ℝ, u, w] := by
  classical
  let v := cross3 (lift3 u) (lift3 w)
  have hpv : dot3 (lift3 p) v ≠ 0 := hord p hps hpu hpw
  obtain ⟨σp, hσp_pm, hp_or⟩ := orientPos_eq_smul3 (lift3 p) v
  have hσp_ne : σp ≠ 0 := by rcases hσp_pm with rfl | rfl <;> norm_num
  let σx : ℝ := if 0 < sx then 1 else -1
  have hσx_ne : σx ≠ 0 := by dsimp [σx]; split_ifs <;> norm_num
  have hor_rel : ∀ t ∈ s, t ≠ u → t ≠ w →
      orientPos (lift3 t) xstar = smul3 σx (orientPos (lift3 t) v) := by
    intro t hts htu htw
    have htv : dot3 (lift3 t) v ≠ 0 := hord t hts htu htw
    have htx_eq : dot3 (lift3 t) xstar = sx * dot3 (lift3 t) v := by
      rw [hxstar, dot3_smul3_right]
    unfold orientPos
    rw [htx_eq]
    by_cases hsxp : 0 < sx
    · have hσ1 : σx = 1 := if_pos hsxp
      rw [hσ1]
      have hiff : (0 < sx * dot3 (lift3 t) v) ↔ (0 < dot3 (lift3 t) v) :=
        mul_pos_iff_of_pos_left hsxp
      by_cases htvp : 0 < dot3 (lift3 t) v
      · have h1 : 0 < sx * dot3 (lift3 t) v := hiff.mpr htvp
        simp only [htvp, h1, ↓reduceIte]; ext <;> simp [smul3]
      · have h1 : ¬ (0 < sx * dot3 (lift3 t) v) := fun hc => htvp (hiff.mp hc)
        simp only [htvp, h1, ↓reduceIte]; ext <;> simp [smul3]
    · have hsxn : sx < 0 := lt_of_le_of_ne (le_of_not_gt hsxp) hsx
      have hσm1 : σx = -1 := if_neg hsxp
      rw [hσm1]
      by_cases htvp : 0 < dot3 (lift3 t) v
      · have h1 : ¬ (0 < sx * dot3 (lift3 t) v) := by nlinarith
        simp only [htvp, h1, ↓reduceIte]
      · have htvn : dot3 (lift3 t) v < 0 := lt_of_le_of_ne (le_of_not_gt htvp) htv
        have h1 : 0 < sx * dot3 (lift3 t) v := by nlinarith
        simp only [htvp, h1, ↓reduceIte]; ext <;> dsimp [smul3] <;> ring
  let su : Bool := decide (0 < σx * cw * σp)
  let sw : Bool := decide (0 < -σx * cu * σp)
  have hsu_pos : 0 < sgnR su * (σx * cw * σp) := by
    have hne : σx * cw * σp ≠ 0 := mul_ne_zero (mul_ne_zero hσx_ne hcw) hσp_ne
    by_cases h : 0 < σx * cw * σp
    · have hsu_t : su = true := decide_eq_true h
      rw [hsu_t]; dsimp [sgnR]; linarith
    · have hsu_f : su = false := decide_eq_false h
      have hlt : σx * cw * σp < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
      rw [hsu_f]; dsimp [sgnR]; linarith
  have hsw_pos : 0 < sgnR sw * (-σx * cu * σp) := by
    have hne : -σx * cu * σp ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσx_ne) hcu) hσp_ne
    by_cases h : 0 < -σx * cu * σp
    · have hsw_t : sw = true := decide_eq_true h
      rw [hsw_t]; dsimp [sgnR]; linarith
    · have hsw_f : sw = false := decide_eq_false h
      have hlt : -σx * cu * σp < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
      rw [hsw_f]; dsimp [sgnR]; linarith
  refine ⟨u, hus, w, hws, huw, rfl, su, sw, hps, hpu, hpw, fun t hts htu htw => ?_⟩
  have hrP : coneRayP u w p su sw = smul3 (sgnR su * σp) (cross3 (lift3 w) (lift3 p)) := by
    unfold coneRayP
    change smul3 (sgnR (su == sw)) (cross3 (smul3 (sgnR sw) (lift3 w)) (orientPos (lift3 p) v)) = _
    rw [hp_or, cross3_smul3_left, cross3_smul3_right, smul3_smul3, smul3_smul3]
    have h1 := sgnR_beq_mul_right su sw
    congr 1; linear_combination σp * h1
  have hrQ : coneRayQ u w p su sw = smul3 (-sgnR sw * σp) (cross3 (lift3 u) (lift3 p)) := by
    unfold coneRayQ
    change smul3 (sgnR (su == sw)) (cross3 (orientPos (lift3 p) v) (smul3 (sgnR su) (lift3 u))) = _
    rw [hp_or, cross3_smul3_left, cross3_smul3_right, smul3_smul3, smul3_smul3]
    have h1 := sgnR_beq_mul_left su sw
    have hanti : cross3 (lift3 p) (lift3 u) = smul3 (-1) (cross3 (lift3 u) (lift3 p)) := by
      ext <;> dsimp [cross3, smul3] <;> ring
    rw [hanti, smul3_smul3]
    congr 1; linear_combination -σp * h1
  by_cases htp : t = p
  · subst htp
    rw [hrP, hrQ, hp_or]
    have h0w : dot3 (lift3 t) (cross3 (lift3 w) (lift3 t)) = 0 := dot3_cross3_self_right _ _
    have h0u : dot3 (lift3 t) (cross3 (lift3 u) (lift3 t)) = 0 := dot3_cross3_self_right _ _
    simp [dot3_smul3_left, dot3_smul3_right, h0w, h0u]
  · obtain ⟨h_wu, h_ww⟩ := hray t hts htu htw htp
    rw [hor_rel t hts htu htw, hwu, dot3_smul3_left, dot3_smul3_right] at h_wu
    rw [hor_rel t hts htu htw, hww, dot3_smul3_left, dot3_smul3_right] at h_ww
    rw [hrP, hrQ, dot3_smul3_right, dot3_smul3_right]
    have hσx_sq : σx * σx = 1 := by dsimp [σx]; split_ifs <;> norm_num
    have hcw_sq : 0 < cw * cw := mul_self_pos.mpr hcw
    have hcu_sq : 0 < cu * cu := mul_self_pos.mpr hcu
    constructor
    · let Dw := dot3 (orientPos (lift3 t) v) (cross3 (lift3 w) (lift3 p))
      change 0 ≤ (sgnR su * σp) * Dw
      change 0 ≤ σx * (cw * Dw) at h_ww
      have hprod : 0 ≤ (sgnR su * (σx * cw * σp)) * (σx * (cw * Dw)) :=
        mul_nonneg (le_of_lt hsu_pos) h_ww
      have hring : (sgnR su * (σx * cw * σp)) * (σx * (cw * Dw)) =
          (σx * σx) * (cw * cw) * ((sgnR su * σp) * Dw) := by ring
      rw [hring, hσx_sq, one_mul] at hprod
      exact nonneg_of_mul_nonneg_right hprod hcw_sq
    · let Du := dot3 (orientPos (lift3 t) v) (cross3 (lift3 u) (lift3 p))
      change 0 ≤ (-sgnR sw * σp) * Du
      change 0 ≤ σx * (cu * Du) at h_wu
      have hprod : 0 ≤ (sgnR sw * (-σx * cu * σp)) * (σx * (cu * Du)) :=
        mul_nonneg (le_of_lt hsw_pos) h_wu
      have hring : (sgnR sw * (-σx * cu * σp)) * (σx * (cu * Du)) =
          (σx * σx) * (cu * cu) * ((-sgnR sw * σp) * Du) := by ring
      rw [hring, hσx_sq, one_mul] at hprod
      exact nonneg_of_mul_nonneg_right hprod hcu_sq

/-! ### 3. Simplicial Cone Extreme Rays & Dual Cramer Basis -/

noncomputable def coneE1 (α β γ : Vec3) : Vec3 := orientPos (cross3 β γ) α
noncomputable def coneE2 (α β γ : Vec3) : Vec3 := orientPos (cross3 γ α) β
noncomputable def coneE3 (α β γ : Vec3) : Vec3 := orientPos (cross3 α β) γ

lemma coneE1_props {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) :
    0 < dot3 α (coneE1 α β γ) ∧ dot3 β (coneE1 α β γ) = 0 ∧ dot3 γ (coneE1 α β γ) = 0 := by
  have h1 : dot3 (cross3 β γ) α ≠ 0 := by
    have : dot3 (cross3 β γ) α = dot3 γ (cross3 α β) := by dsimp [dot3, cross3]; ring
    rwa [this]
  obtain ⟨σ, _, heq⟩ := orientPos_eq_smul3 (cross3 β γ) α
  refine ⟨by rw [dot3_comm]; exact dot3_orientPos_pos h1, ?_, ?_⟩
  · unfold coneE1; rw [heq, dot3_smul3_right, dot3_cross3_self_left, mul_zero]
  · unfold coneE1; rw [heq, dot3_smul3_right, dot3_cross3_self_right, mul_zero]

lemma coneE2_props {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) :
    dot3 α (coneE2 α β γ) = 0 ∧ 0 < dot3 β (coneE2 α β γ) ∧ dot3 γ (coneE2 α β γ) = 0 := by
  have h2 : dot3 (cross3 γ α) β ≠ 0 := by
    have : dot3 (cross3 γ α) β = dot3 γ (cross3 α β) := by dsimp [dot3, cross3]; ring
    rwa [this]
  obtain ⟨σ, _, heq⟩ := orientPos_eq_smul3 (cross3 γ α) β
  refine ⟨?_, by rw [dot3_comm]; exact dot3_orientPos_pos h2, ?_⟩
  · unfold coneE2; rw [heq, dot3_smul3_right, dot3_cross3_self_right, mul_zero]
  · unfold coneE2; rw [heq, dot3_smul3_right, dot3_cross3_self_left, mul_zero]

lemma coneE3_props {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) :
    dot3 α (coneE3 α β γ) = 0 ∧ dot3 β (coneE3 α β γ) = 0 ∧ 0 < dot3 γ (coneE3 α β γ) := by
  have h3 : dot3 (cross3 α β) γ ≠ 0 := by rw [dot3_comm]; exact hdet
  obtain ⟨σ, _, heq⟩ := orientPos_eq_smul3 (cross3 α β) γ
  refine ⟨?_, ?_, by rw [dot3_comm]; exact dot3_orientPos_pos h3⟩
  · unfold coneE3; rw [heq, dot3_smul3_right, dot3_cross3_self_left, mul_zero]
  · unfold coneE3; rw [heq, dot3_smul3_right, dot3_cross3_self_right, mul_zero]

theorem vec3_decomp_cone {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) (x : Vec3) :
    x = linComb3 (dot3 α x / dot3 α (coneE1 α β γ)) (coneE1 α β γ)
          1 (linComb3 (dot3 β x / dot3 β (coneE2 α β γ)) (coneE2 α β γ)
              (dot3 γ x / dot3 γ (coneE3 α β γ)) (coneE3 α β γ)) := by
  obtain ⟨σ1, hσ1, he1⟩ := orientPos_eq_smul3 (cross3 β γ) α
  obtain ⟨σ2, hσ2, he2⟩ := orientPos_eq_smul3 (cross3 γ α) β
  obtain ⟨σ3, hσ3, he3⟩ := orientPos_eq_smul3 (cross3 α β) γ
  have hd1 : dot3 α (coneE1 α β γ) = σ1 * dot3 γ (cross3 α β) := by
    unfold coneE1; rw [he1, dot3_smul3_right]; dsimp [dot3, cross3]; ring
  have hd2 : dot3 β (coneE2 α β γ) = σ2 * dot3 γ (cross3 α β) := by
    unfold coneE2; rw [he2, dot3_smul3_right]; dsimp [dot3, cross3]; ring
  have hd3 : dot3 γ (coneE3 α β γ) = σ3 * dot3 γ (cross3 α β) := by
    unfold coneE3; rw [he3, dot3_smul3_right]
  have hσ1_ne : σ1 ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hσ2_ne : σ2 ≠ 0 := by rcases hσ2 with rfl | rfl <;> norm_num
  have hσ3_ne : σ3 ≠ 0 := by rcases hσ3 with rfl | rfl <;> norm_num
  have hσ1_sq : σ1 * σ1 = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hσ2_sq : σ2 * σ2 = 1 := by rcases hσ2 with rfl | rfl <;> norm_num
  have hσ3_sq : σ3 * σ3 = 1 := by rcases hσ3 with rfl | rfl <;> norm_num
  let D := dot3 γ (cross3 α β)
  have h1D : dot3 α x / (σ1 * D) * σ1 = dot3 α x / D := by
    rw [div_mul_eq_mul_div, mul_comm (dot3 α x) σ1, mul_div_mul_left _ _ hσ1_ne]
  have h2D : dot3 β x / (σ2 * D) * σ2 = dot3 β x / D := by
    rw [div_mul_eq_mul_div, mul_comm (dot3 β x) σ2, mul_div_mul_left _ _ hσ2_ne]
  have h3D : dot3 γ x / (σ3 * D) * σ3 = dot3 γ x / D := by
    rw [div_mul_eq_mul_div, mul_comm (dot3 γ x) σ3, mul_div_mul_left _ _ hσ3_ne]
  unfold coneE1 coneE2 coneE3 at *
  rw [hd1, hd2, hd3, he1, he2, he3]
  ext
  · apply mul_left_cancel₀ hdet
    dsimp [linComb3, smul3]
    have hr : D * (dot3 α x / (σ1 * D) * (σ1 * (cross3 β γ).x) +
        1 * (dot3 β x / (σ2 * D) * (σ2 * (cross3 γ α).x) + dot3 γ x / (σ3 * D) * (σ3 * (cross3 α β).x))) =
        (dot3 α x / (σ1 * D) * σ1 * D) * (cross3 β γ).x +
        (dot3 β x / (σ2 * D) * σ2 * D) * (cross3 γ α).x +
        (dot3 γ x / (σ3 * D) * σ3 * D) * (cross3 α β).x := by ring
    rw [hr, h1D, h2D, h3D, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet]
    dsimp [D, dot3, cross3]; ring
  · apply mul_left_cancel₀ hdet
    dsimp [linComb3, smul3]
    have hr : D * (dot3 α x / (σ1 * D) * (σ1 * (cross3 β γ).y) +
        1 * (dot3 β x / (σ2 * D) * (σ2 * (cross3 γ α).y) + dot3 γ x / (σ3 * D) * (σ3 * (cross3 α β).y))) =
        (dot3 α x / (σ1 * D) * σ1 * D) * (cross3 β γ).y +
        (dot3 β x / (σ2 * D) * σ2 * D) * (cross3 γ α).y +
        (dot3 γ x / (σ3 * D) * σ3 * D) * (cross3 α β).y := by ring
    rw [hr, h1D, h2D, h3D, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet]
    dsimp [D, dot3, cross3]; ring
  · apply mul_left_cancel₀ hdet
    dsimp [linComb3, smul3]
    have hr : D * (dot3 α x / (σ1 * D) * (σ1 * (cross3 β γ).z) +
        1 * (dot3 β x / (σ2 * D) * (σ2 * (cross3 γ α).z) + dot3 γ x / (σ3 * D) * (σ3 * (cross3 α β).z))) =
        (dot3 α x / (σ1 * D) * σ1 * D) * (cross3 β γ).z +
        (dot3 β x / (σ2 * D) * σ2 * D) * (cross3 γ α).z +
        (dot3 γ x / (σ3 * D) * σ3 * D) * (cross3 α β).z := by ring
    rw [hr, h1D, h2D, h3D, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet]
    dsimp [D, dot3, cross3]; ring

lemma dot3_decomp_cone {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) (M x : Vec3) :
    dot3 M x =
      (dot3 α x / dot3 α (coneE1 α β γ)) * dot3 M (coneE1 α β γ) +
      (dot3 β x / dot3 β (coneE2 α β γ)) * dot3 M (coneE2 α β γ) +
      (dot3 γ x / dot3 γ (coneE3 α β γ)) * dot3 M (coneE3 α β γ) := by
  conv_lhs => rw [vec3_decomp_cone hdet x]
  dsimp [dot3, linComb3]; ring

/-! ### 4. Half-Closed Cone `InConeSharp` and 3-Point Base Betweenness -/

def InConeSharp (α β γ v : Vec3) : Prop :=
  0 ≤ dot3 α v ∧ 0 ≤ dot3 β v ∧ 0 < dot3 α v + dot3 β v ∧ 0 < dot3 γ v

theorem three_base_points_middle {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (f : Fin 3 → Vec3)
    (hα : ∀ i, 0 ≤ dot3 α (f i))
    (hβ : ∀ i, 0 ≤ dot3 β (f i))
    (hγ : ∀ i, dot3 γ (f i) = 0)
    (hab : ∀ i, 0 < dot3 α (f i) + dot3 β (f i))
    (hpair : ∀ i j, i ≠ j → cross3 (f i) (f j) ≠ ⟨0, 0, 0⟩) :
    ∃ i₁ i₂ i₃ : Fin 3, i₂ ≠ i₁ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      0 < dot3 α (f i₂) ∧ 0 < dot3 β (f i₂) ∧
      ∃ (c₁ c₃ t : ℝ), 0 < c₁ ∧ 0 < c₃ ∧ 0 < t ∧ t < 1 ∧
        f i₂ = linComb3 (1 - t) (smul3 c₁ (f i₁)) t (smul3 c₃ (f i₃)) := by
  let d1 := dot3 α (coneE1 α β γ)
  let d2 := dot3 β (coneE2 α β γ)
  have hd1 : 0 < d1 := (coneE1_props hdet).1
  have hd2 : 0 < d2 := (coneE2_props hdet).2.1
  let A : Fin 3 → ℝ := fun i => dot3 α (f i) / d1
  let B : Fin 3 → ℝ := fun i => dot3 β (f i) / d2
  have hA_nn : ∀ i, 0 ≤ A i := fun i => div_nonneg (hα i) (le_of_lt hd1)
  have hB_nn : ∀ i, 0 ≤ B i := fun i => div_nonneg (hβ i) (le_of_lt hd2)
  have hS_pos : ∀ i, 0 < A i + B i := by
    intro i
    rcases lt_or_eq_of_le (hα i) with hαp | hα0
    · exact add_pos_of_pos_of_nonneg (div_pos hαp hd1) (hB_nn i)
    · have hβp : 0 < dot3 β (f i) := by have := hab i; linarith
      exact add_pos_of_nonneg_of_pos (hA_nn i) (div_pos hβp hd2)
  have hf_eq : ∀ i, f i = linComb3 (A i) (coneE1 α β γ) (B i) (coneE2 α β γ) := by
    intro i
    have hdec := vec3_decomp_cone hdet (f i)
    rw [hγ i, zero_div] at hdec
    rw [hdec]; ext <;> dsimp [linComb3, A, B, d1, d2] <;> ring
  let lam : Fin 3 → ℝ := fun i => B i / (A i + B i)
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    by_contra hne
    have hsi := ne_of_gt (hS_pos i)
    have hsj := ne_of_gt (hS_pos j)
    have hcross_AB : B i * A j = A i * B j := by
      dsimp [lam] at hij
      rw [div_eq_div_iff hsi hsj] at hij
      linarith
    apply hpair i j hne
    rw [hf_eq i, hf_eq j]
    have hcr_eq : cross3 (linComb3 (A i) (coneE1 α β γ) (B i) (coneE2 α β γ))
        (linComb3 (A j) (coneE1 α β γ) (B j) (coneE2 α β γ)) =
        smul3 (A i * B j - B i * A j) (cross3 (coneE1 α β γ) (coneE2 α β γ)) := by
      ext <;> dsimp [cross3, linComb3, smul3] <;> ring
    rw [hcr_eq, sub_eq_zero.mpr hcross_AB.symm]
    ext <;> simp [smul3]
  let π : Equiv.Perm (Fin 3) := Tuple.sort lam
  have hmono := Tuple.monotone_sort lam
  have h01_ne : π 0 ≠ π 1 := fun h => by have := π.injective h; omega
  have h12_ne : π 1 ≠ π 2 := fun h => by have := π.injective h; omega
  have h02_ne : π 0 ≠ π 2 := fun h => by have := π.injective h; omega
  have hlt01 : lam (π 0) < lam (π 1) :=
    lt_of_le_of_ne (hmono (show (0 : Fin 3) ≤ 1 by decide)) (fun h => h01_ne (hlam_inj h))
  have hlt12 : lam (π 1) < lam (π 2) :=
    lt_of_le_of_ne (hmono (show (1 : Fin 3) ≤ 2 by decide)) (fun h => h12_ne (hlam_inj h))
  have hlam0_nn : 0 ≤ lam (π 0) := div_nonneg (hB_nn _) (le_of_lt (hS_pos _))
  have hlam2_le1 : lam (π 2) ≤ 1 := by
    dsimp [lam]; rw [div_le_one (hS_pos _)]; linarith [hA_nn (π 2)]
  have hlam1_pos : 0 < lam (π 1) := lt_of_le_of_lt hlam0_nn hlt01
  have hlam1_lt1 : lam (π 1) < 1 := lt_of_lt_of_le hlt12 hlam2_le1
  have hB1_pos : 0 < B (π 1) := by
    dsimp [lam] at hlam1_pos
    exact (div_pos_iff_of_pos_right (hS_pos (π 1))).mp hlam1_pos
  have hA1_pos : 0 < A (π 1) := by
    dsimp [lam] at hlam1_lt1
    rw [div_lt_one (hS_pos (π 1))] at hlam1_lt1
    linarith
  have hα1_pos : 0 < dot3 α (f (π 1)) := by
    dsimp [A] at hA1_pos; exact (div_pos_iff_of_pos_right hd1).mp hA1_pos
  have hβ1_pos : 0 < dot3 β (f (π 1)) := by
    dsimp [B] at hB1_pos; exact (div_pos_iff_of_pos_right hd2).mp hB1_pos
  let t : ℝ := (lam (π 1) - lam (π 0)) / (lam (π 2) - lam (π 0))
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let S0 := A (π 0) + B (π 0)
  let S1 := A (π 1) + B (π 1)
  let S2 := A (π 2) + B (π 2)
  have hS0 : S0 ≠ 0 := ne_of_gt (hS_pos (π 0))
  have hS2 : S2 ≠ 0 := ne_of_gt (hS_pos (π 2))
  have hdiff_ne : lam (π 2) - lam (π 0) ≠ 0 := ne_of_gt (by linarith)
  refine ⟨π 0, π 1, π 2, h01_ne.symm, h12_ne, h02_ne, hα1_pos, hβ1_pos,
    S1 / S0, S1 / S2, t, div_pos (hS_pos (π 1)) (hS_pos (π 0)),
    div_pos (hS_pos (π 1)) (hS_pos (π 2)), ht0, ht1, ?_⟩
  rw [hf_eq (π 0), hf_eq (π 1), hf_eq (π 2)]
  have hB0 : S1 / S0 * B (π 0) = S1 * lam (π 0) := by dsimp [lam, S0]; ring
  have hB2 : S1 / S2 * B (π 2) = S1 * lam (π 2) := by dsimp [lam, S2]; ring
  have hB1 : S1 * lam (π 1) = B (π 1) := by
    dsimp [lam, S1]; exact mul_div_cancel₀ (B (π 1)) (ne_of_gt (hS_pos (π 1)))
  have ht_comb : (1 - t) * lam (π 0) + t * lam (π 2) = lam (π 1) := by
    dsimp [t]
    have hmul : (lam (π 1) - lam (π 0)) / (lam (π 2) - lam (π 0)) * (lam (π 2) - lam (π 0)) =
        lam (π 1) - lam (π 0) := div_mul_cancel₀ _ hdiff_ne
    linear_combination hmul
  have hB_eq : (1 - t) * (S1 / S0 * B (π 0)) + t * (S1 / S2 * B (π 2)) = B (π 1) := by
    rw [hB0, hB2]
    calc (1 - t) * (S1 * lam (π 0)) + t * (S1 * lam (π 2))
        = S1 * ((1 - t) * lam (π 0) + t * lam (π 2)) := by ring
      _ = S1 * lam (π 1) := by rw [ht_comb]
      _ = B (π 1) := hB1
  have hA_eq : (1 - t) * (S1 / S0 * A (π 0)) + t * (S1 / S2 * A (π 2)) = A (π 1) := by
    have hAB0 : S1 / S0 * A (π 0) + S1 / S0 * B (π 0) = S1 := by
      calc S1 / S0 * A (π 0) + S1 / S0 * B (π 0) = S1 / S0 * S0 := by dsimp [S0]; ring
        _ = S1 := div_mul_cancel₀ S1 hS0
    have hAB2 : S1 / S2 * A (π 2) + S1 / S2 * B (π 2) = S1 := by
      calc S1 / S2 * A (π 2) + S1 / S2 * B (π 2) = S1 / S2 * S2 := by dsimp [S2]; ring
        _ = S1 := div_mul_cancel₀ S1 hS2
    have hsum : ((1 - t) * (S1 / S0 * A (π 0)) + t * (S1 / S2 * A (π 2))) +
        ((1 - t) * (S1 / S0 * B (π 0)) + t * (S1 / S2 * B (π 2))) = A (π 1) + B (π 1) := by
      calc ((1 - t) * (S1 / S0 * A (π 0)) + t * (S1 / S2 * A (π 2))) +
            ((1 - t) * (S1 / S0 * B (π 0)) + t * (S1 / S2 * B (π 2)))
          = (1 - t) * (S1 / S0 * A (π 0) + S1 / S0 * B (π 0)) +
            t * (S1 / S2 * A (π 2) + S1 / S2 * B (π 2)) := by ring
        _ = (1 - t) * S1 + t * S1 := by rw [hAB0, hAB2]
        _ = S1 := by ring
        _ = A (π 1) + B (π 1) := rfl
    linarith
  have hcomb_eq : linComb3 (1 - t) (smul3 (S1 / S0) (linComb3 (A (π 0)) (coneE1 α β γ) (B (π 0)) (coneE2 α β γ)))
      t (smul3 (S1 / S2) (linComb3 (A (π 2)) (coneE1 α β γ) (B (π 2)) (coneE2 α β γ))) =
      linComb3 ((1 - t) * (S1 / S0 * A (π 0)) + t * (S1 / S2 * A (π 2))) (coneE1 α β γ)
        ((1 - t) * (S1 / S0 * B (π 0)) + t * (S1 / S2 * B (π 2))) (coneE2 α β γ) := by
    ext <;> dsimp [linComb3, smul3] <;> ring
  rw [hcomb_eq, hA_eq, hB_eq]

end

/-! ### Upstream module `Erdos210/ConeSideFree.lean` -/

section

open _root_.EuclideanGeometry
/-! ### 5. Base Intersections, Side-Free Criteria & Universal Cone Nonemptiness -/

lemma exists_base_inter_of_opp {α β γ M : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hopp : dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ) ≤ 0) :
    ∃ w : Vec3, dot3 M w = 0 ∧
      0 ≤ dot3 α w ∧ 0 ≤ dot3 β w ∧ dot3 γ w = 0 ∧ 0 < dot3 α w + dot3 β w := by
  have he1 := coneE1_props hdet
  have he2 := coneE2_props hdet
  by_cases h1 : dot3 M (coneE1 α β γ) = 0
  · refine ⟨coneE1 α β γ, h1, le_of_lt he1.1, le_of_eq he1.2.1.symm, he1.2.2, ?_⟩
    linarith [he1.1, he1.2.1]
  · by_cases h2 : dot3 M (coneE2 α β γ) = 0
    · refine ⟨coneE2 α β γ, h2, le_of_eq he2.1.symm, le_of_lt he2.2.1, he2.2.2, ?_⟩
      linarith [he2.1, he2.2.1]
    · have hlt : dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ) < 0 :=
        lt_of_le_of_ne hopp (mul_ne_zero h1 h2)
      let a := |dot3 M (coneE2 α β γ)|
      let b := |dot3 M (coneE1 α β γ)|
      have ha : 0 < a := abs_pos.mpr h2
      have hb : 0 < b := abs_pos.mpr h1
      let w := linComb3 a (coneE1 α β γ) b (coneE2 α β γ)
      have hαw : dot3 α w = a * dot3 α (coneE1 α β γ) := by
        rw [dot3_linComb3_right, he2.1]; ring
      have hβw : dot3 β w = b * dot3 β (coneE2 α β γ) := by
        rw [dot3_linComb3_right, he1.2.1]; ring
      have hγw : dot3 γ w = 0 := by
        rw [dot3_linComb3_right, he1.2.2, he2.2.2]; ring
      have hMw : dot3 M w = 0 := by
        rw [dot3_linComb3_right]
        dsimp [a, b]
        rcases lt_trichotomy (dot3 M (coneE1 α β γ)) 0 with hn | hz | hp
        · have hp2 : 0 < dot3 M (coneE2 α β γ) := by nlinarith
          rw [abs_of_pos hp2, abs_of_neg hn]; ring
        · exact (h1 hz).elim
        · have hn2 : dot3 M (coneE2 α β γ) < 0 := by nlinarith
          rw [abs_of_neg hn2, abs_of_pos hp]; ring
      refine ⟨w, hMw, ?_, ?_, hγw, ?_⟩
      · rw [hαw]; exact mul_nonneg (le_of_lt ha) (le_of_lt he1.1)
      · rw [hβw]; exact mul_nonneg (le_of_lt hb) (le_of_lt he2.2.1)
      · rw [hαw, hβw]; exact add_pos (mul_pos ha he1.1) (mul_pos hb he2.2.1)

lemma base_opp_of_side23_nonneg {α β γ M x : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hx : InConeSharp α β γ x) (hMx : dot3 M x = 0)
    (hside23 : 0 ≤ dot3 M (coneE2 α β γ) * dot3 M (coneE3 α β γ)) :
    dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ) ≤ 0 := by
  rcases hx with ⟨hαx, hβx, habx, hγx⟩
  have hdec := dot3_decomp_cone hdet M x
  rw [hMx] at hdec
  have hd1 : 0 < dot3 α (coneE1 α β γ) := (coneE1_props hdet).1
  have hd2 : 0 < dot3 β (coneE2 α β γ) := (coneE2_props hdet).2.1
  have hd3 : 0 < dot3 γ (coneE3 α β γ) := (coneE3_props hdet).2.2
  let c1 := dot3 α x / dot3 α (coneE1 α β γ)
  let c2 := dot3 β x / dot3 β (coneE2 α β γ)
  let c3 := dot3 γ x / dot3 γ (coneE3 α β γ)
  have hc1 : 0 ≤ c1 := div_nonneg hαx (le_of_lt hd1)
  have hc2 : 0 ≤ c2 := div_nonneg hβx (le_of_lt hd2)
  have hc3 : 0 < c3 := div_pos hγx hd3
  change 0 = c1 * dot3 M (coneE1 α β γ) + c2 * dot3 M (coneE2 α β γ) + c3 * dot3 M (coneE3 α β γ) at hdec
  by_cases hm2 : dot3 M (coneE2 α β γ) = 0
  · rw [hm2, mul_zero]
  · by_cases hm1 : dot3 M (coneE1 α β γ) = 0
    · rw [hm1, zero_mul]
    · by_cases hc1_0 : c1 = 0
      · have hα0 : dot3 α x = 0 := (div_eq_zero_iff.mp hc1_0).resolve_right (ne_of_gt hd1)
        have hβp : 0 < dot3 β x := by linarith
        have hc2_p : 0 < c2 := div_pos hβp hd2
        rw [hc1_0, zero_mul, zero_add] at hdec
        exfalso
        have hrel : c3 * (dot3 M (coneE2 α β γ) * dot3 M (coneE3 α β γ)) =
            -c2 * (dot3 M (coneE2 α β γ)) ^ 2 := by
          calc c3 * (dot3 M (coneE2 α β γ) * dot3 M (coneE3 α β γ))
              = dot3 M (coneE2 α β γ) * (c3 * dot3 M (coneE3 α β γ)) := by ring
            _ = dot3 M (coneE2 α β γ) * (-c2 * dot3 M (coneE2 α β γ)) := by
              congr 1; linarith
            _ = -c2 * (dot3 M (coneE2 α β γ)) ^ 2 := by ring
        have hsq : 0 < (dot3 M (coneE2 α β γ)) ^ 2 := sq_pos_of_ne_zero hm2
        nlinarith
      · have hc1_p : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm hc1_0)
        have hprod : c1 * (dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ)) =
            -c2 * (dot3 M (coneE2 α β γ)) ^ 2 - c3 * (dot3 M (coneE2 α β γ) * dot3 M (coneE3 α β γ)) := by
          linear_combination dot3 M (coneE2 α β γ) * hdec.symm
        have hsq : 0 ≤ (dot3 M (coneE2 α β γ)) ^ 2 := sq_nonneg _
        nlinarith

private lemma orientPos_neg_left {u v : Vec3} (h : dot3 u v ≠ 0) :
    orientPos (smul3 (-1) u) v = orientPos u v := by
  unfold orientPos
  rw [dot3_smul3_left]
  by_cases hp : 0 < dot3 u v
  · have hn : ¬ (0 < -1 * dot3 u v) := by linarith
    simp only [hp, hn, ↓reduceIte]; ext <;> dsimp [smul3] <;> ring
  · have hlt : dot3 u v < 0 := lt_of_le_of_ne (le_of_not_gt hp) h
    have hp' : 0 < -1 * dot3 u v := by linarith
    simp only [hp, hp', ↓reduceIte]

lemma base_opp_of_side13_nonneg {α β γ M x : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hx : InConeSharp α β γ x) (hMx : dot3 M x = 0)
    (hside13 : 0 ≤ dot3 M (coneE1 α β γ) * dot3 M (coneE3 α β γ)) :
    dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ) ≤ 0 := by
  have hdet' : dot3 γ (cross3 β α) ≠ 0 := by
    intro h0; apply hdet
    have : dot3 γ (cross3 α β) = -dot3 γ (cross3 β α) := by dsimp [dot3, cross3]; ring
    linarith
  have he12 : coneE1 β α γ = coneE2 α β γ := by
    unfold coneE1 coneE2
    have hc : cross3 α γ = smul3 (-1) (cross3 γ α) := by ext <;> dsimp [cross3, smul3] <;> ring
    have h2 : dot3 (cross3 γ α) β ≠ 0 := by
      have : dot3 (cross3 γ α) β = dot3 γ (cross3 α β) := by dsimp [dot3, cross3]; ring
      rwa [this]
    rw [hc, orientPos_neg_left h2]
  have he21 : coneE2 β α γ = coneE1 α β γ := by
    unfold coneE1 coneE2
    have hc : cross3 γ β = smul3 (-1) (cross3 β γ) := by ext <;> dsimp [cross3, smul3] <;> ring
    have h1 : dot3 (cross3 β γ) α ≠ 0 := by
      have : dot3 (cross3 β γ) α = dot3 γ (cross3 α β) := by dsimp [dot3, cross3]; ring
      rwa [this]
    rw [hc, orientPos_neg_left h1]
  have he33 : coneE3 β α γ = coneE3 α β γ := by
    unfold coneE3
    have hc : cross3 β α = smul3 (-1) (cross3 α β) := by ext <;> dsimp [cross3, smul3] <;> ring
    have h3 : dot3 (cross3 α β) γ ≠ 0 := by rw [dot3_comm]; exact hdet
    rw [hc, orientPos_neg_left h3]
  have hx' : InConeSharp β α γ x := by
    rcases hx with ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, by linarith, h4⟩
  have h := base_opp_of_side23_nonneg hdet' hx' hMx (by rw [he21, he33]; exact hside13)
  rw [he12, he21] at h
  linarith

lemma orientPos_of_smul3_pos {v γ w : Vec3} {c : ℝ} (hc : c ≠ 0)
    (hw : w = smul3 c v) (hpos : 0 < dot3 γ w) :
    orientPos v γ = smul3 (1 / |c|) w := by
  have hpos' : 0 < c * dot3 v γ := by
    rw [hw, dot3_smul3_right, dot3_comm] at hpos
    exact hpos
  unfold orientPos
  rw [hw, smul3_smul3]
  by_cases hcp : 0 < c
  · have hvp : 0 < dot3 v γ := by nlinarith
    simp only [hvp, ↓reduceIte, abs_of_pos hcp, one_div_mul_cancel hc]
    ext <;> simp [smul3]
  · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc
    have hvn : ¬ (0 < dot3 v γ) := by nlinarith
    simp only [hvn, ↓reduceIte, abs_of_neg hcn]
    have hc2 : 1 / (-c) * c = -1 := by rw [one_div, inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr hc)]; ring
    rw [hc2]

noncomputable def conePairs (s : Finset ℝ²) (α β γ : Vec3) : Finset (ℝ² × ℝ²) := by
  classical
  exact (s ×ˢ s).filter fun q =>
    q.1 ≠ q.2 ∧
    dot3 γ (cross3 (lift3 q.1) (lift3 q.2)) ≠ 0 ∧
    InConeSharp α β γ (orientPos (cross3 (lift3 q.1) (lift3 q.2)) γ)

theorem conePairs_nonempty_of_open_base {s : Finset ℝ²} {p a b : ℝ²} {sa sb sp : Bool}
    (has : a ∈ s) (hbs : b ∈ s)
    (hdet : dot3 (smul3 (sgnR sp) (lift3 p))
      (cross3 (smul3 (sgnR sa) (lift3 a)) (smul3 (sgnR sb) (lift3 b))) ≠ 0)
    {vz : Vec3} {z₁ z₂ : ℝ²}
    (hz₁s : z₁ ∈ s) (hz₂s : z₂ ∈ s) (hz₁p : z₁ ≠ p) (hz₂p : z₂ ≠ p) (hz12 : z₁ ≠ z₂)
    (hαz : 0 < dot3 (smul3 (sgnR sa) (lift3 a)) vz)
    (hβz : 0 < dot3 (smul3 (sgnR sb) (lift3 b)) vz)
    (hγz : dot3 (smul3 (sgnR sp) (lift3 p)) vz = 0)
    (hvz1 : dot3 (lift3 z₁) vz = 0)
    (hvz2 : dot3 (lift3 z₂) vz = 0) :
    (conePairs s (smul3 (sgnR sa) (lift3 a)) (smul3 (sgnR sb) (lift3 b))
      (smul3 (sgnR sp) (lift3 p))).Nonempty := by
  classical
  let α := smul3 (sgnR sa) (lift3 a)
  let β := smul3 (sgnR sb) (lift3 b)
  let γ := smul3 (sgnR sp) (lift3 p)
  let e1 := coneE1 α β γ
  let e2 := coneE2 α β γ
  let e3 := coneE3 α β γ
  have he1 := coneE1_props hdet
  have he2 := coneE2_props hdet
  have he3 := coneE3_props hdet
  have hvze3 : cross3 vz e3 ≠ ⟨0, 0, 0⟩ := by
    intro hcr
    have he3_ne : e3 ≠ ⟨0, 0, 0⟩ := fun h0 => by
      have : 0 < dot3 γ e3 := he3.2.2; rw [h0] at this; simp [dot3] at this
    have heq := eq_smul3_of_cross3_eq_zero hcr he3_ne
    have h0 : dot3 γ vz = (dot3 vz e3 / dot3 e3 e3) * dot3 γ e3 := by
      conv_lhs => rw [heq]
      rw [dot3_smul3_right]
    rw [hγz] at h0
    rcases mul_eq_zero.mp h0.symm with hdiv | hg0
    · rw [hdiv] at heq
      have hvz0 : vz = ⟨0, 0, 0⟩ := by rw [heq]; ext <;> simp [smul3]
      rw [hvz0] at hαz; simp [dot3] at hαz
    · linarith [he3.2.2]
  have hex_zi : ∃ z ∈ s, z ≠ p ∧ dot3 (lift3 z) vz = 0 ∧ dot3 (lift3 z) e3 ≠ 0 := by
    by_cases h1 : dot3 (lift3 z₁) e3 = 0
    · refine ⟨z₂, hz₂s, hz₂p, hvz2, fun h2 => hz12 ?_⟩
      exact eq_of_lift3_ortho_pair hvze3 hvz1 h1 hvz2 h2
    · exact ⟨z₁, hz₁s, hz₁p, hvz1, h1⟩
  obtain ⟨z, hzs, hzp, hvz, hze3⟩ := hex_zi
  have hvz_dec := dot3_decomp_cone hdet (lift3 z) vz
  rw [hvz, hγz, zero_div, zero_mul, add_zero] at hvz_dec
  have hc1_pos : 0 < dot3 α vz / dot3 α e1 := div_pos hαz he1.1
  have hc2_pos : 0 < dot3 β vz / dot3 β e2 := div_pos hβz he2.2.1
  have hze1_ne : dot3 (lift3 z) e1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hvz_dec
    have hze2_0 : dot3 (lift3 z) e2 = 0 := (mul_eq_zero.mp hvz_dec.symm).resolve_left (ne_of_gt hc2_pos)
    have hp_e1 : dot3 (lift3 p) e1 = 0 := by
      have := he1.2.2; rw [dot3_smul3_left] at this
      exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
    have hp_e2 : dot3 (lift3 p) e2 = 0 := by
      have := he2.2.2; rw [dot3_smul3_left] at this
      exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
    have he12_ne : cross3 e1 e2 ≠ ⟨0, 0, 0⟩ := by
      intro hcr
      have he2_ne : e2 ≠ ⟨0, 0, 0⟩ := fun h => by have : 0 < dot3 β e2 := he2.2.1; rw [h] at this; simp [dot3] at this
      have heq := eq_smul3_of_cross3_eq_zero hcr he2_ne
      have : dot3 α e1 = (dot3 e1 e2 / dot3 e2 e2) * dot3 α e2 := by
        conv_lhs => rw [heq]
        rw [dot3_smul3_right]
      rw [he2.1, mul_zero] at this; linarith [he1.1]
    exact hzp (eq_of_lift3_ortho_pair he12_ne h0 hze2_0 hp_e1 hp_e2)
  have hopp12 : dot3 (lift3 z) e1 * dot3 (lift3 z) e2 < 0 := by
    have hrel : (dot3 β vz / dot3 β e2) * (dot3 (lift3 z) e1 * dot3 (lift3 z) e2) =
        -(dot3 α vz / dot3 α e1) * (dot3 (lift3 z) e1) ^ 2 := by
      linear_combination dot3 (lift3 z) e1 * hvz_dec.symm
    have hsq : 0 < (dot3 (lift3 z) e1) ^ 2 := sq_pos_of_ne_zero hze1_ne
    nlinarith
  have hchoice : dot3 (lift3 z) e1 * dot3 (lift3 z) e3 < 0 ∨
      dot3 (lift3 z) e2 * dot3 (lift3 z) e3 < 0 := by
    rcases lt_trichotomy (dot3 (lift3 z) e3) 0 with h3n | h30 | h3p
    · rcases lt_trichotomy (dot3 (lift3 z) e1) 0 with h1n | h10 | h1p
      · right; have : 0 < dot3 (lift3 z) e2 := by nlinarith
        nlinarith
      · exact (hze1_ne h10).elim
      · left; nlinarith
    · exact (hze3 h30).elim
    · rcases lt_trichotomy (dot3 (lift3 z) e1) 0 with h1n | h10 | h1p
      · left; nlinarith
      · exact (hze1_ne h10).elim
      · right; have : dot3 (lift3 z) e2 < 0 := by nlinarith
        nlinarith
  rcases hchoice with h13 | h23
  · let w := linComb3 |dot3 (lift3 z) e3| e1 |dot3 (lift3 z) e1| e3
    have hzw : dot3 (lift3 z) w = 0 := by
      dsimp [w]; rw [dot3_linComb3_right]
      rcases lt_trichotomy (dot3 (lift3 z) e1) 0 with h1n | h10 | h1p
      · have h3p : 0 < dot3 (lift3 z) e3 := by nlinarith
        rw [abs_of_pos h3p, abs_of_neg h1n]; ring
      · exact (hze1_ne h10).elim
      · have h3n : dot3 (lift3 z) e3 < 0 := by nlinarith
        rw [abs_of_neg h3n, abs_of_pos h1p]; ring
    have hbw : dot3 (lift3 b) w = 0 := by
      have hb1 : dot3 (lift3 b) e1 = 0 := by
        have := he1.2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sb)
      have hb3 : dot3 (lift3 b) e3 = 0 := by
        have := he3.2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sb)
      dsimp [w]; rw [dot3_linComb3_right, hb1, hb3]; ring
    have hαw : 0 < dot3 α w := by
      dsimp [w]; rw [dot3_linComb3_right, he3.1, mul_zero, add_zero]
      exact mul_pos (abs_pos.mpr hze3) he1.1
    have hβw : dot3 β w = 0 := by
      dsimp [w]; rw [dot3_linComb3_right, he1.2.1, he3.2.1]; ring
    have hγw : 0 < dot3 γ w := by
      dsimp [w]; rw [dot3_linComb3_right, he1.2.2, mul_zero, zero_add]
      exact mul_pos (abs_pos.mpr hze1_ne) he3.2.2
    have hbz : b ≠ z := by
      intro hbz_eq; subst hbz_eq
      have hb1 : dot3 (lift3 b) e1 = 0 := by
        have := he1.2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sb)
      exact hze1_ne hb1
    have hw_ne : w ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hγw; simp [dot3] at hγw
    obtain ⟨c, hc_ne, hw_eq⟩ := eq_smul3_cross3_of_ortho hbz hw_ne hbw hzw
    have hγ_cr_ne : dot3 γ (cross3 (lift3 b) (lift3 z)) ≠ 0 := by
      intro h0; rw [hw_eq, dot3_smul3_right, h0, mul_zero] at hγw; exact lt_irrefl 0 hγw
    have hor_eq : orientPos (cross3 (lift3 b) (lift3 z)) γ = smul3 (1 / |c|) w :=
      orientPos_of_smul3_pos hc_ne hw_eq hγw
    refine ⟨(b, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbs, hzs⟩, hbz, hγ_cr_ne, ?_⟩⟩
    rw [hor_eq]
    have hpos_inv : 0 < 1 / |c| := one_div_pos.mpr (abs_pos.mpr hc_ne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hpos_inv) (le_of_lt hαw)
    · rw [dot3_smul3_right, hβw, mul_zero]
    · rw [dot3_smul3_right, dot3_smul3_right, hβw, mul_zero, add_zero]; exact mul_pos hpos_inv hαw
    · rw [dot3_smul3_right]; exact mul_pos hpos_inv hγw
  · let w := linComb3 |dot3 (lift3 z) e3| e2 |dot3 (lift3 z) e2| e3
    have hze2_ne : dot3 (lift3 z) e2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h23; exact lt_irrefl 0 h23
    have hzw : dot3 (lift3 z) w = 0 := by
      dsimp [w]; rw [dot3_linComb3_right]
      rcases lt_trichotomy (dot3 (lift3 z) e2) 0 with h2n | h20 | h2p
      · have h3p : 0 < dot3 (lift3 z) e3 := by nlinarith
        rw [abs_of_pos h3p, abs_of_neg h2n]; ring
      · exact (hze2_ne h20).elim
      · have h3n : dot3 (lift3 z) e3 < 0 := by nlinarith
        rw [abs_of_neg h3n, abs_of_pos h2p]; ring
    have haw : dot3 (lift3 a) w = 0 := by
      have ha2 : dot3 (lift3 a) e2 = 0 := by
        have := he2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sa)
      have ha3 : dot3 (lift3 a) e3 = 0 := by
        have := he3.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sa)
      dsimp [w]; rw [dot3_linComb3_right, ha2, ha3]; ring
    have hαw : dot3 α w = 0 := by
      dsimp [w]; rw [dot3_linComb3_right, he2.1, he3.1]; ring
    have hβw : 0 < dot3 β w := by
      dsimp [w]; rw [dot3_linComb3_right, he3.2.1, mul_zero, add_zero]
      exact mul_pos (abs_pos.mpr hze3) he2.2.1
    have hγw : 0 < dot3 γ w := by
      dsimp [w]; rw [dot3_linComb3_right, he2.2.2, mul_zero, zero_add]
      exact mul_pos (abs_pos.mpr hze2_ne) he3.2.2
    have haz : a ≠ z := by
      intro haz_eq; subst haz_eq
      have ha2 : dot3 (lift3 a) e2 = 0 := by
        have := he2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sa)
      exact hze2_ne ha2
    have hw_ne : w ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hγw; simp [dot3] at hγw
    obtain ⟨c, hc_ne, hw_eq⟩ := eq_smul3_cross3_of_ortho haz hw_ne haw hzw
    have hγ_cr_ne : dot3 γ (cross3 (lift3 a) (lift3 z)) ≠ 0 := by
      intro h0; rw [hw_eq, dot3_smul3_right, h0, mul_zero] at hγw; exact lt_irrefl 0 hγw
    have hor_eq : orientPos (cross3 (lift3 a) (lift3 z)) γ = smul3 (1 / |c|) w :=
      orientPos_of_smul3_pos hc_ne hw_eq hγw
    refine ⟨(a, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨has, hzs⟩, haz, hγ_cr_ne, ?_⟩⟩
    rw [hor_eq]
    have hpos_inv : 0 < 1 / |c| := one_div_pos.mpr (abs_pos.mpr hc_ne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dot3_smul3_right, hαw, mul_zero]
    · rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hpos_inv) (le_of_lt hβw)
    · rw [dot3_smul3_right, dot3_smul3_right, hαw, mul_zero, zero_add]; exact mul_pos hpos_inv hβw
    · rw [dot3_smul3_right]; exact mul_pos hpos_inv hγw

end

/-! ### Upstream module `Erdos210/ConeLemma56.lean` -/

section

open _root_.EuclideanGeometry
/-- **Felsner Lemma 5.6 in Pure 3D Simplicial Cone Form (`lemma_5_6_cone`):**
Let `α, β, γ` (`γ = sp • lift3 p`) satisfy `dot3 γ (cross3 α β) ≠ 0`. Suppose:
1. `(conePairs s α β γ).Nonempty`,
2. Every `c ∈ s \ {p}` whose lift vanishes at a `InConeSharp α β γ` vertex meets `[e₁, e₂]`
   (`dot3 (lift3 c) e₁ * dot3 (lift3 c) e₂ ≤ 0`),
3. No point in the **open** base `{ dot3 α > 0, dot3 β > 0, dot3 γ = 0 }` comes from an ordinary
   line through `p` (`line[ℝ, p, m] ∉ ordinaryLines s`).
Then a `baryHeight`-minimizing pair `(u, w) ∈ conePairs s α β γ` spans an ordinary line
`line[ℝ, u, w] ∈ ordinaryLines s` attached to `p` (`IsLineAttached s p line[ℝ, u, w]`)! -/
theorem lemma_5_6_cone {s : Finset ℝ²} {p : ℝ²} {α β : Vec3} {sp : Bool}
    (hps : p ∈ s)
    (hdet : dot3 (smul3 (sgnR sp) (lift3 p)) (cross3 α β) ≠ 0)
    (hne : (conePairs s α β (smul3 (sgnR sp) (lift3 p))).Nonempty)
    (hbase_meet : ∀ c ∈ s, c ≠ p → ∀ x : Vec3, InConeSharp α β (smul3 (sgnR sp) (lift3 p)) x →
      dot3 (lift3 c) x = 0 →
      dot3 (lift3 c) (coneE1 α β (smul3 (sgnR sp) (lift3 p))) *
        dot3 (lift3 c) (coneE2 α β (smul3 (sgnR sp) (lift3 p))) ≤ 0)
    (hopen_nonord : ∀ m ∈ s, m ≠ p → ∀ vm : Vec3,
      0 < dot3 α vm → 0 < dot3 β vm → dot3 (smul3 (sgnR sp) (lift3 p)) vm = 0 →
      dot3 (lift3 m) vm = 0 → line[ℝ, p, m] ∉ ordinaryLines s) :
    ∃ u ∈ s, ∃ w ∈ s, u ≠ w ∧
      InConeSharp α β (smul3 (sgnR sp) (lift3 p))
        (orientPos (cross3 (lift3 u) (lift3 w)) (smul3 (sgnR sp) (lift3 p))) ∧
      line[ℝ, u, w] ∈ ordinaryLines s ∧
      IsLineAttached s p line[ℝ, u, w] := by
  classical
  let γ := smul3 (sgnR sp) (lift3 p)
  let g : ℝ² × ℝ² → ℝ := fun q => baryHeight α β γ (orientPos (cross3 (lift3 q.1) (lift3 q.2)) γ)
  obtain ⟨⟨u, w⟩, huw_mem, hmin⟩ := Finset.exists_min_image (conePairs s α β γ) g hne
  have huw_mem' : (u, w) ∈ (s ×ˢ s).filter fun q =>
      q.1 ≠ q.2 ∧ dot3 γ (cross3 (lift3 q.1) (lift3 q.2)) ≠ 0 ∧
      InConeSharp α β γ (orientPos (cross3 (lift3 q.1) (lift3 q.2)) γ) := by
    simpa [conePairs, γ] using huw_mem
  rcases Finset.mem_filter.mp huw_mem' with ⟨huw_prod, huw, hγ_uw_ne, hxstar_in⟩
  rcases Finset.mem_product.mp huw_prod with ⟨hus, hws⟩
  dsimp at huw hγ_uw_ne hxstar_in
  let v_uw := cross3 (lift3 u) (lift3 w)
  let xstar := orientPos v_uw γ
  obtain ⟨sx, hsx_pm, hxstar_eq⟩ := orientPos_eq_smul3 v_uw γ
  have hsx_ne : sx ≠ 0 := by rcases hsx_pm with rfl | rfl <;> norm_num
  have hpu : p ≠ u := by
    intro h; subst h
    exact hγ_uw_ne (by dsimp [γ, v_uw]; rw [dot3_smul3_left, dot3_cross3_self_left, mul_zero])
  have hpw : p ≠ w := by
    intro h; subst h
    exact hγ_uw_ne (by dsimp [γ, v_uw]; rw [dot3_smul3_left, dot3_cross3_self_right, mul_zero])
  have huxstar : dot3 (lift3 u) xstar = 0 := by
    dsimp only [xstar]; rw [hxstar_eq, dot3_smul3_right]; exact mul_eq_zero_of_right sx (dot3_cross3_self_left _ _)
  have hwxstar : dot3 (lift3 w) xstar = 0 := by
    dsimp only [xstar]; rw [hxstar_eq, dot3_smul3_right]; exact mul_eq_zero_of_right sx (dot3_cross3_self_right _ _)
  -- Helper: any x' = linComb3 a vk b xstar (a, b > 0) with vk ∈ [e1, e2] and dot3 (lift3 z) x' = 0
  -- and dot3 (lift3 d) x' = 0 (z, d ∈ s, z ≠ d) contradicts minimality of (u, w)!
  have hno_lower : ∀ (z d : ℝ²) (vk : Vec3) (a b : ℝ),
      z ∈ s → d ∈ s → z ≠ d →
      0 ≤ dot3 α vk → 0 ≤ dot3 β vk → dot3 γ vk = 0 → 0 < dot3 α vk + dot3 β vk →
      0 < a → 0 < b →
      dot3 (lift3 z) (linComb3 a vk b xstar) = 0 →
      dot3 (lift3 d) (linComb3 a vk b xstar) = 0 → False := by
    intro z d vk a b hzs hds hzd hαk hβk hγk habk ha hb hz0 hd0
    let x' := linComb3 a vk b xstar
    rcases hxstar_in with ⟨hαx, hβx, _habx, hγx⟩
    have hα' : dot3 α x' = a * dot3 α vk + b * dot3 α xstar := dot3_linComb3_right _ _ _ _ _
    have hβ' : dot3 β x' = a * dot3 β vk + b * dot3 β xstar := dot3_linComb3_right _ _ _ _ _
    have hγ' : dot3 γ x' = b * dot3 γ xstar := by
      rw [dot3_linComb3_right, hγk]; ring
    have hγ'_pos : 0 < dot3 γ x' := by rw [hγ']; positivity
    have hx'_ne : x' ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hγ'_pos; simp [dot3] at hγ'_pos
    obtain ⟨c, hc_ne, hx'_eq⟩ := eq_smul3_cross3_of_ortho hzd hx'_ne hz0 hd0
    have hγ_zd_ne : dot3 γ (cross3 (lift3 z) (lift3 d)) ≠ 0 := by
      intro h0; rw [hx'_eq, dot3_smul3_right, h0, mul_zero] at hγ'_pos; exact lt_irrefl 0 hγ'_pos
    have hor_zd : orientPos (cross3 (lift3 z) (lift3 d)) γ = smul3 (1 / |c|) x' := by
      have hcp_prod : 0 < c * dot3 (cross3 (lift3 z) (lift3 d)) γ := by
        rw [dot3_comm]; rwa [hx'_eq, dot3_smul3_right] at hγ'_pos
      unfold orientPos
      rw [hx'_eq, smul3_smul3]
      by_cases hcp : 0 < c
      · have hvp : 0 < dot3 (cross3 (lift3 z) (lift3 d)) γ := by nlinarith
        simp only [hvp, ↓reduceIte, abs_of_pos hcp, one_div_mul_cancel hc_ne]; ext <;> simp [smul3]
      · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc_ne
        have hvn : ¬ (0 < dot3 (cross3 (lift3 z) (lift3 d)) γ) := by nlinarith
        simp only [hvn, ↓reduceIte, abs_of_neg hcn]; ext <;> dsimp [smul3] <;> field_simp [hc_ne] <;> ring
    have hpos_inv : 0 < 1 / |c| := one_div_pos.mpr (abs_pos.mpr hc_ne)
    have hzd_in : (z, d) ∈ conePairs s α β γ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzs, hds⟩, hzd, hγ_zd_ne, ?_⟩
      rw [hor_zd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [dot3_smul3_right, hα']; positivity
      · rw [dot3_smul3_right, hβ']; positivity
      · rw [dot3_smul3_right, dot3_smul3_right, hα', hβ']
        have : 0 < a * (dot3 α vk + dot3 β vk) := mul_pos ha habk
        have : 0 ≤ b * (dot3 α xstar + dot3 β xstar) := mul_nonneg (le_of_lt hb) (by linarith)
        nlinarith
      · rw [dot3_smul3_right]; exact mul_pos hpos_inv hγ'_pos
    have hbh_eq : baryHeight α β γ (orientPos (cross3 (lift3 z) (lift3 d)) γ) =
        baryHeight α β γ x' := by
      rw [hor_zd]; unfold baryHeight
      rw [dot3_smul3_right, dot3_smul3_right, dot3_smul3_right]
      have hinv_ne : (1 / |c| : ℝ) ≠ 0 := ne_of_gt hpos_inv
      have hden_eq : 1 / |c| * dot3 α x' + 1 / |c| * dot3 β x' + 1 / |c| * dot3 γ x' =
          1 / |c| * (dot3 α x' + dot3 β x' + dot3 γ x') := by ring
      rw [hden_eq, mul_div_mul_left _ _ hinv_ne]
    have hbh_lt : baryHeight α β γ x' < baryHeight α β γ xstar := by
      unfold baryHeight
      have hden_x : 0 < dot3 α xstar + dot3 β xstar + dot3 γ xstar := by linarith
      have hden_x' : 0 < dot3 α x' + dot3 β x' + dot3 γ x' := by rw [hα', hβ', hγ']; nlinarith
      rw [div_lt_div_iff₀ hden_x' hden_x, hγ', hα', hβ']
      have : 0 < dot3 γ xstar * (a * (dot3 α vk + dot3 β vk)) := mul_pos hγx (mul_pos ha habk)
      linarith
    have hle := hmin (z, d) hzd_in
    dsimp [g] at hle
    rw [hbh_eq] at hle
    exact not_lt_of_ge hle hbh_lt
  -- Base intersections wu, ww of lift3 u, lift3 w with [e1, e2]:
  obtain ⟨wu, hwu0, hαwu, hβwu, hγwu, habwu⟩ :=
    exists_base_inter_of_opp hdet (hbase_meet u hus hpu.symm xstar hxstar_in huxstar)
  obtain ⟨ww, hww0, hαww, hβww, hγww, habww⟩ :=
    exists_base_inter_of_opp hdet (hbase_meet w hws hpw.symm xstar hxstar_in hwxstar)
  -- Step 1: Prove (u, w) is ordinary!
  have hord : ∀ t ∈ s, t ≠ u → t ≠ w → dot3 (lift3 t) v_uw ≠ 0 := by
    intro k hks hku hkw hk0
    have hkxstar : dot3 (lift3 k) xstar = 0 := by
      dsimp only [xstar]; rw [hxstar_eq, dot3_smul3_right, hk0, mul_zero]
    exfalso
    have hkp' : k ≠ p := by
      intro h; subst h
      exact hγ_uw_ne (by dsimp [γ]; rw [dot3_smul3_left, hk0, mul_zero])
    obtain ⟨wk, hwk0, hαwk, hβwk, hγwk, habwk⟩ :=
      exists_base_inter_of_opp hdet (hbase_meet k hks hkp' xstar hxstar_in hkxstar)
    let pts : Fin 3 → ℝ² := ![u, w, k]
    let vecs : Fin 3 → Vec3 := ![wu, ww, wk]
    have hpts_s : ∀ i, pts i ∈ s := by intro i; fin_cases i <;> assumption
    have hpts_ne_p : ∀ i, pts i ≠ p := by
      intro i; fin_cases i
      · exact hpu.symm
      · exact hpw.symm
      · exact hkp'
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [pts] at hij <;> try rfl
      · exact (huw hij).elim
      · exact (hku hij.symm).elim
      · exact (huw hij.symm).elim
      · exact (hkw hij.symm).elim
      · exact (hku hij).elim
      · exact (hkw hij).elim
    have hvecs_ortho_pt : ∀ i, dot3 (lift3 (pts i)) (vecs i) = 0 := by
      intro i; fin_cases i <;> assumption
    have hpts_xstar : ∀ i, dot3 (lift3 (pts i)) xstar = 0 := by
      intro i; fin_cases i <;> assumption
    have hvecs_γ : ∀ i, dot3 γ (vecs i) = 0 := by intro i; fin_cases i <;> assumption
    have hvecs_α : ∀ i, 0 ≤ dot3 α (vecs i) := by intro i; fin_cases i <;> assumption
    have hvecs_β : ∀ i, 0 ≤ dot3 β (vecs i) := by intro i; fin_cases i <;> assumption
    have hvecs_ab : ∀ i, 0 < dot3 α (vecs i) + dot3 β (vecs i) := by intro i; fin_cases i <;> assumption
    have hvecs_pair : ∀ i j, i ≠ j → cross3 (vecs i) (vecs j) ≠ ⟨0, 0, 0⟩ := by
      intro i j hij hcr
      have hj_ne : vecs j ≠ ⟨0, 0, 0⟩ := fun h0 => by
        have := hvecs_ab j; rw [h0] at this; simp [dot3] at this
      have heq := eq_smul3_of_cross3_eq_zero hcr hj_ne
      have hc_ne : dot3 (vecs i) (vecs j) / dot3 (vecs j) (vecs j) ≠ 0 := by
        intro hc0; rw [hc0] at heq
        have hi0 : vecs i = ⟨0, 0, 0⟩ := by rw [heq]; ext <;> simp [smul3]
        have := hvecs_ab i; rw [hi0] at this; simp [dot3] at this
      -- Then lift3 (pts j) vanishes at vecs i AND xstar!
      have hj_vi : dot3 (lift3 (pts j)) (vecs i) = 0 := by
        rw [heq, dot3_smul3_right, hvecs_ortho_pt j, mul_zero]
      have hvixstar : cross3 (vecs i) xstar ≠ ⟨0, 0, 0⟩ := by
        intro hcr_x
        have hγ_xstar_pos : 0 < dot3 γ xstar := hxstar_in.2.2.2
        have hx_ne : xstar ≠ ⟨0, 0, 0⟩ := fun h0 => by
          rw [h0] at hγ_xstar_pos; simp [dot3] at hγ_xstar_pos
        have heq_x := eq_smul3_of_cross3_eq_zero hcr_x hx_ne
        have hγ0 : dot3 γ (vecs i) = (dot3 (vecs i) xstar / dot3 xstar xstar) * dot3 γ xstar := by
          conv_lhs => rw [heq_x]
          rw [dot3_smul3_right]
        rw [hvecs_γ i] at hγ0
        rcases mul_eq_zero.mp hγ0.symm with hdiv0 | hγx0
        · rw [hdiv0] at heq_x
          have hi0 : vecs i = ⟨0, 0, 0⟩ := by rw [heq_x]; ext <;> simp [smul3]
          have := hvecs_ab i; rw [hi0] at this; simp [dot3] at this
        · linarith
      exact hij (hpts_inj (eq_of_lift3_ortho_pair hvixstar
        (hvecs_ortho_pt i) (hpts_xstar i) hj_vi (hpts_xstar j)))
    obtain ⟨i₁, i₂, i₃, hi21, hi23, hi13, hα_mid, hβ_mid, c₁, c₃, t, hc₁, hc₃, ht0, ht1, hmid_eq⟩ :=
      three_base_points_middle hdet vecs hvecs_α hvecs_β hvecs_γ hvecs_ab hvecs_pair
    -- pts i₂ gives a non-ordinary line line[ℝ, p, pts i₂]!
    have hnot_ord := hopen_nonord (pts i₂) (hpts_s i₂) (hpts_ne_p i₂) (vecs i₂)
      hα_mid hβ_mid (hvecs_γ i₂) (hvecs_ortho_pt i₂)
    -- Extract a 3rd point z' ∈ s \ {p, pts i₂} on line[ℝ, p, pts i₂]!
    have hex_z' : ∃ z' ∈ s, z' ≠ p ∧ z' ≠ pts i₂ ∧ z' ∈ line[ℝ, p, pts i₂] := by
      by_contra hno
      push Not at hno
      apply hnot_ord
      unfold ordinaryLines
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
      refine ⟨⟨(p, pts i₂), ⟨⟨hps, hpts_s i₂⟩, (hpts_ne_p i₂).symm⟩, rfl⟩, ?_⟩
      have hfilt : (s.filter fun z => z ∈ line[ℝ, p, pts i₂]) = {p, pts i₂} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzs, hz_mem⟩
          by_cases hzp : z = p
          · exact Or.inl hzp
          · by_cases hzm : z = pts i₂
            · exact Or.inr hzm
            · exact (hno z hzs hzp hzm hz_mem).elim
        · rintro (hz1 | hz2)
          · rw [hz1]; exact ⟨hps, left_mem_affineSpan_pair ℝ p (pts i₂)⟩
          · rw [hz2]; exact ⟨hpts_s i₂, right_mem_affineSpan_pair ℝ p (pts i₂)⟩
      rw [hfilt, Finset.card_pair (hpts_ne_p i₂).symm]
    obtain ⟨z', hz's, hz'p, hz'm, hz'_line⟩ := hex_z'
    -- vecs i₂ is proportional to cross3 (lift3 p) (lift3 (pts i₂)), so dot3 (lift3 z') (vecs i₂) = 0!
    have hp_vi2 : dot3 (lift3 p) (vecs i₂) = 0 := by
      have := hvecs_γ i₂; dsimp [γ] at this; rw [dot3_smul3_left] at this
      exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
    have hvi2_ne : vecs i₂ ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hα_mid; simp [dot3] at hα_mid
    obtain ⟨cm, _, hvi2_eq⟩ :=
      eq_smul3_cross3_of_ortho (hpts_ne_p i₂).symm hvi2_ne hp_vi2 (hvecs_ortho_pt i₂)
    have hz'_cr0 : dot3 (lift3 z') (cross3 (lift3 p) (lift3 (pts i₂))) = 0 :=
      (mem_line_iff_dot3_cross3_eq_zero (hpts_ne_p i₂).symm).mp hz'_line
    have hz'_vi2 : dot3 (lift3 z') (vecs i₂) = 0 := by
      rw [hvi2_eq, dot3_smul3_right, hz'_cr0, mul_zero]
    -- Also dot3 (lift3 z') xstar ≠ 0 (else z' = pts i₂!) and dot3 (lift3 z') (smul3 c₁ (vecs i₁)) ≠ 0 (else z' = p!)
    have hz'_xstar : dot3 (lift3 z') xstar ≠ 0 := by
      intro h0
      have hvixstar : cross3 (vecs i₂) xstar ≠ ⟨0, 0, 0⟩ := by
        intro hcr_x
        have hγ_xstar_pos : 0 < dot3 γ xstar := hxstar_in.2.2.2
        have hx_ne : xstar ≠ ⟨0, 0, 0⟩ := fun h => by
          rw [h] at hγ_xstar_pos; simp [dot3] at hγ_xstar_pos
        have heq_x := eq_smul3_of_cross3_eq_zero hcr_x hx_ne
        have hγ0 : dot3 γ (vecs i₂) = (dot3 (vecs i₂) xstar / dot3 xstar xstar) * dot3 γ xstar := by
          conv_lhs => rw [heq_x]
          rw [dot3_smul3_right]
        rw [hvecs_γ i₂] at hγ0
        rcases mul_eq_zero.mp hγ0.symm with hdiv0 | hγx0
        · rw [hdiv0] at heq_x; have : vecs i₂ = ⟨0, 0, 0⟩ := by rw [heq_x]; ext <;> simp [smul3]
          exact hvi2_ne this
        · linarith
      exact hz'm (eq_of_lift3_ortho_pair hvixstar hz'_vi2 h0 (hvecs_ortho_pt i₂) (hpts_xstar i₂))
    let v₁' := smul3 c₁ (vecs i₁)
    let v₃' := smul3 c₃ (vecs i₃)
    have hz'_v1 : dot3 (lift3 z') v₁' ≠ 0 := by
      intro h0
      dsimp [v₁'] at h0; rw [dot3_smul3_right] at h0
      have hz'_1 : dot3 (lift3 z') (vecs i₁) = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hc₁)
      have hp_1 : dot3 (lift3 p) (vecs i₁) = 0 := by
        have := hvecs_γ i₁; dsimp [γ] at this; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
      exact hz'p (eq_of_lift3_ortho_pair (hvecs_pair i₁ i₂ hi21.symm) hz'_1 hz'_vi2 hp_1 hp_vi2)
    obtain ⟨x', hzx'0, hcomb, _hα', _hβ', _hab', _hγ', _hlt⟩ :=
      barycentric_three_clause_descent hxstar_in.1 hxstar_in.2.1 hxstar_in.2.2.2
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₁) (hvecs_α i₁))
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₁) (hvecs_β i₁))
        (by rw [dot3_smul3_right, hvecs_γ i₁, mul_zero])
        (by rw [dot3_smul3_right, dot3_smul3_right]; have := hvecs_ab i₁; nlinarith)
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₃) (hvecs_α i₃))
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₃) (hvecs_β i₃))
        (by rw [dot3_smul3_right, hvecs_γ i₃, mul_zero])
        (by rw [dot3_smul3_right, dot3_smul3_right]; have := hvecs_ab i₃; nlinarith)
        ht0 ht1 hmid_eq hz'_vi2 hz'_v1 hz'_xstar
    rcases hcomb with ⟨a, b, ha, hb, hx'_eq⟩ | ⟨a, b, ha, hb, hx'_eq⟩
    · have hd0 : dot3 (lift3 (pts i₁)) x' = 0 := by
        rw [hx'_eq, dot3_linComb3_right, dot3_smul3_right, hvecs_ortho_pt i₁, hpts_xstar i₁]; ring
      have hzd_ne : z' ≠ pts i₁ := fun h => by
        subst h; dsimp [v₁'] at hz'_v1; rw [dot3_smul3_right, hvecs_ortho_pt i₁, mul_zero] at hz'_v1
        exact hz'_v1 rfl
      exact hno_lower z' (pts i₁) v₁' a b hz's (hpts_s i₁) hzd_ne
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₁) (hvecs_α i₁))
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₁) (hvecs_β i₁))
        (by rw [dot3_smul3_right, hvecs_γ i₁, mul_zero])
        (by rw [dot3_smul3_right, dot3_smul3_right]; have := hvecs_ab i₁; nlinarith)
        ha hb (hx'_eq ▸ hzx'0) (hx'_eq ▸ hd0)
    · have hd0 : dot3 (lift3 (pts i₃)) x' = 0 := by
        rw [hx'_eq, dot3_linComb3_right, dot3_smul3_right, hvecs_ortho_pt i₃, hpts_xstar i₃]; ring
      have hzd_ne : z' ≠ pts i₃ := fun h => by
        subst h
        have hp_3 : dot3 (lift3 p) (vecs i₃) = 0 := by
          have := hvecs_γ i₃; dsimp [γ] at this; rw [dot3_smul3_left] at this
          exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
        exact hz'p (eq_of_lift3_ortho_pair (hvecs_pair i₃ i₂ hi23.symm)
          (hvecs_ortho_pt i₃) hz'_vi2 hp_3 hp_vi2)
      exact hno_lower z' (pts i₃) v₃' a b hz's (hpts_s i₃) hzd_ne
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₃) (hvecs_α i₃))
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₃) (hvecs_β i₃))
        (by rw [dot3_smul3_right, hvecs_γ i₃, mul_zero])
        (by rw [dot3_smul3_right, dot3_smul3_right]; have := hvecs_ab i₃; nlinarith)
        ha hb (hx'_eq ▸ hzx'0) (hx'_eq ▸ hd0)
  -- Step 2: Deduce line[ℝ, u, w] ∈ ordinaryLines s!
  have hline_ord : line[ℝ, u, w] ∈ ordinaryLines s := by
    unfold ordinaryLines
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
    refine ⟨⟨(u, w), ⟨⟨hus, hws⟩, huw⟩, rfl⟩, ?_⟩
    have hfilt : (s.filter fun t => t ∈ line[ℝ, u, w]) = {u, w} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hts, ht_mem⟩
        by_cases htu : t = u
        · exact Or.inl htu
        · by_cases htw : t = w
          · exact Or.inr htw
          · exact (hord t hts htu htw ((mem_line_iff_dot3_cross3_eq_zero huw).mp ht_mem)).elim
      · rintro (ht1 | ht2)
        · rw [ht1]; exact ⟨hus, left_mem_affineSpan_pair ℝ u w⟩
        · rw [ht2]; exact ⟨hws, right_mem_affineSpan_pair ℝ u w⟩
    rw [hfilt, Finset.card_pair huw]
  -- Step 3: Deduce IsLineAttached s p line[ℝ, u, w] via isLineAttached_of_ray_nonneg!
  have hp_wu : dot3 (lift3 p) wu = 0 := by
    rw [dot3_smul3_left] at hγwu
    exact (mul_eq_zero.mp hγwu).resolve_left (sgnR_ne_zero sp)
  have hp_ww : dot3 (lift3 p) ww = 0 := by
    rw [dot3_smul3_left] at hγww
    exact (mul_eq_zero.mp hγww).resolve_left (sgnR_ne_zero sp)
  have hwu_ne : wu ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at habwu; simp [dot3] at habwu
  have hww_ne : ww ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at habww; simp [dot3] at habww
  obtain ⟨cu, hcu_ne, hwu_eq⟩ := eq_smul3_cross3_of_ortho hpu.symm hwu_ne hwu0 hp_wu
  obtain ⟨cw, hcw_ne, hww_eq⟩ := eq_smul3_cross3_of_ortho hpw.symm hww_ne hww0 hp_ww
  refine ⟨u, hus, w, hws, huw, hxstar_in, hline_ord,
    isLineAttached_of_ray_nonneg hus hws hps huw hpu hpw hord
      hsx_ne hxstar_eq hcu_ne hwu_eq hcw_ne hww_eq fun t hts htu htw htp => ?_⟩
  let ut := orientPos (lift3 t) xstar
  have htx_ne : dot3 (lift3 t) xstar ≠ 0 := by
    dsimp only [xstar]; rw [hxstar_eq, dot3_smul3_right]
    exact mul_ne_zero hsx_ne (hord t hts htu htw)
  have hut_xstar : 0 < dot3 ut xstar := dot3_orientPos_pos htx_ne
  obtain ⟨σt, hσt_pm, hut_eq⟩ := orientPos_eq_smul3 (lift3 t) xstar
  have hσt_ne : σt ≠ 0 := by rcases hσt_pm with rfl | rfl <;> norm_num
  constructor
  · by_contra hneg
    have hlt : dot3 ut wu < 0 := lt_of_not_ge hneg
    let a := dot3 ut xstar
    let b := -dot3 ut wu
    have ha : 0 < a := hut_xstar
    have hb : 0 < b := by dsimp [b]; linarith
    have ht_zero : dot3 (lift3 t) (linComb3 a wu b xstar) = 0 := by
      have hut_zero : dot3 ut (linComb3 a wu b xstar) = 0 := by
        rw [dot3_linComb3_right]; dsimp [a, b]; ring
      dsimp only [ut] at hut_zero
      rw [hut_eq, dot3_smul3_left] at hut_zero
      exact (mul_eq_zero.mp hut_zero).resolve_left hσt_ne
    have hu_zero : dot3 (lift3 u) (linComb3 a wu b xstar) = 0 := by
      rw [dot3_linComb3_right, hwu0, huxstar]; ring
    exact hno_lower t u wu a b hts hus htu hαwu hβwu hγwu habwu ha hb ht_zero hu_zero
  · by_contra hneg
    have hlt : dot3 ut ww < 0 := lt_of_not_ge hneg
    let a := dot3 ut xstar
    let b := -dot3 ut ww
    have ha : 0 < a := hut_xstar
    have hb : 0 < b := by dsimp [b]; linarith
    have ht_zero : dot3 (lift3 t) (linComb3 a ww b xstar) = 0 := by
      have hut_zero : dot3 ut (linComb3 a ww b xstar) = 0 := by
        rw [dot3_linComb3_right]; dsimp [a, b]; ring
      dsimp only [ut] at hut_zero
      rw [hut_eq, dot3_smul3_left] at hut_zero
      exact (mul_eq_zero.mp hut_zero).resolve_left hσt_ne
    have hw_zero : dot3 (lift3 w) (linComb3 a ww b xstar) = 0 := by
      rw [dot3_linComb3_right, hww0, hwxstar]; ring
    exact hno_lower t w ww a b hts hws htw hαww hβww hγww habww ha hb ht_zero hw_zero

end

/-! ### Upstream module `Erdos210/ChartW.lean` -/

/-!
# Erdős Problem 210: Generic Affine Chart `Π_W` and First Ordinary Attachment (Felsner Lemma 5.7 Step 1)
-/

section

open _root_.EuclideanGeometry
/-! ### 1. Generic Chart Vector `W` Avoiding Finitely Many Nonzero Dual Vertices -/

theorem exists_generic_W (s : Finset ℝ²) :
    ∃ W : Vec3, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → dot3 W (cross3 (lift3 a) (lift3 b)) ≠ 0 := by
  classical
  let V : Finset Vec3 :=
    ((s ×ˢ s).filter fun q => q.1 ≠ q.2).image fun q => cross3 (lift3 q.1) (lift3 q.2)
  have hV_nz : ∀ v ∈ V, v ≠ ⟨0, 0, 0⟩ := by
    intro v hv
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
    exact cross3_lift3_ne_zero (Finset.mem_filter.mp hab).2
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset (V.image fun v : Vec3 => -v.x / v.y)
  have hstep1 : ∀ v ∈ V, v.x + t₁ * v.y ≠ 0 ∨ (v.x = 0 ∧ v.y = 0 ∧ v.z ≠ 0) := by
    intro v hv
    by_cases hxy : v.x + t₁ * v.y = 0
    · right
      have hvy0 : v.y = 0 := by
        by_contra hvy
        apply ht₁
        refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
        rw [div_eq_iff hvy]; linarith
      have hvx0 : v.x = 0 := by rwa [hvy0, mul_zero, add_zero] at hxy
      have hvz0 : v.z ≠ 0 := fun hz => hV_nz v hv (by ext <;> assumption)
      exact ⟨hvx0, hvy0, hvz0⟩
    · exact Or.inl hxy
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (V.image fun v : Vec3 => -(v.x + t₁ * v.y) / v.z)
  refine ⟨⟨1, t₁, t₂⟩, fun a has b hbs hab hdot0 => ?_⟩
  let v := cross3 (lift3 a) (lift3 b)
  have hvV : v ∈ V := Finset.mem_image.mpr ⟨(a, b),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨has, hbs⟩, hab⟩, rfl⟩
  have hsum0 : (v.x + t₁ * v.y) + t₂ * v.z = 0 := by
    dsimp [dot3] at hdot0; linarith
  by_cases hvz : v.z = 0
  · rw [hvz, mul_zero, add_zero] at hsum0
    rcases hstep1 v hvV with hne | ⟨_, _, hvz_ne⟩
    · exact hne hsum0
    · exact hvz_ne hvz
  · apply ht₂
    refine Finset.mem_image.mpr ⟨v, hvV, ?_⟩
    rw [div_eq_iff hvz]; linarith

/-- Normalized affine chart dual vertex in `Π_W = { dot3 W x = 1 }`. -/
noncomputable def chartPt (W : Vec3) (a b : ℝ²) : Vec3 :=
  smul3 (1 / dot3 W (cross3 (lift3 a) (lift3 b))) (cross3 (lift3 a) (lift3 b))

lemma dot3_W_chartPt {W : Vec3} {a b : ℝ²} (hW : dot3 W (cross3 (lift3 a) (lift3 b)) ≠ 0) :
    dot3 W (chartPt W a b) = 1 := by
  unfold chartPt
  rw [dot3_smul3_right, one_div_mul_cancel hW]

lemma dot3_lift3_left_chartPt (W : Vec3) (a b : ℝ²) :
    dot3 (lift3 a) (chartPt W a b) = 0 := by
  unfold chartPt
  rw [dot3_smul3_right, dot3_cross3_self_left, mul_zero]

lemma dot3_lift3_right_chartPt (W : Vec3) (a b : ℝ²) :
    dot3 (lift3 b) (chartPt W a b) = 0 := by
  unfold chartPt
  rw [dot3_smul3_right, dot3_cross3_self_right, mul_zero]

lemma chartPt_comm (W : Vec3) (a b : ℝ²) : chartPt W b a = chartPt W a b := by
  unfold chartPt
  have hanti : cross3 (lift3 b) (lift3 a) = smul3 (-1) (cross3 (lift3 a) (lift3 b)) := by
    ext <;> dsimp [cross3, smul3] <;> ring
  rw [hanti, dot3_smul3_right, smul3_smul3]
  by_cases hd : dot3 W (cross3 (lift3 a) (lift3 b)) = 0
  · simp [hd, smul3]
  · congr 1
    rw [one_div, one_div, mul_inv_rev]
    ring

lemma eq_chartPt_of_ortho {W : Vec3} {a b : ℝ²} {x : Vec3}
    (hab : a ≠ b) (hW : dot3 W (cross3 (lift3 a) (lift3 b)) ≠ 0)
    (hWx : dot3 W x = 1) (ha : dot3 (lift3 a) x = 0) (hb : dot3 (lift3 b) x = 0) :
    x = chartPt W a b := by
  have hx_ne : x ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hWx; simp [dot3] at hWx
  obtain ⟨c, _, hx_eq⟩ := eq_smul3_cross3_of_ortho hab hx_ne ha hb
  have hc_val : c = 1 / dot3 W (cross3 (lift3 a) (lift3 b)) := by
    have h1 : dot3 W x = c * dot3 W (cross3 (lift3 a) (lift3 b)) := by rw [hx_eq, dot3_smul3_right]
    rw [hWx] at h1
    exact eq_one_div_of_mul_eq_one_left h1.symm
  rw [hx_eq, hc_val]; rfl

/-! ### 2. 1D Affine Ordering Along `{ dot3 W x = 1, dot3 H x = 0 }` -/

theorem affine_mid_on_line_W {W H : Vec3} (hH_ne : H ≠ ⟨0, 0, 0⟩) (f : Fin 3 → Vec3)
    (hW : ∀ i, dot3 W (f i) = 1)
    (hH : ∀ i, dot3 H (f i) = 0)
    (hinj : Function.Injective f) :
    ∃ i₁ i₂ i₃ : Fin 3, i₂ ≠ i₁ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ f i₂ = linComb3 (1 - t) (f i₁) t (f i₃) := by
  let d := cross3 W H
  have hd_ne : d ≠ ⟨0, 0, 0⟩ := by
    intro h0
    have heq := eq_smul3_of_cross3_eq_zero h0 hH_ne
    have h1 : dot3 W (f 0) = (dot3 W H / dot3 H H) * dot3 H (f 0) := by
      (conv_lhs => rw [heq]); rw [dot3_smul3_left]
    rw [hW 0, hH 0, mul_zero] at h1
    norm_num at h1
  have hdd : dot3 d d ≠ 0 := ne_of_gt (dot3_self_pos hd_ne)
  let diff0 : Fin 3 → Vec3 := fun i => linComb3 1 (f i) (-1) (f 0)
  let coord : Fin 3 → ℝ := fun i => dot3 (diff0 i) d / dot3 d d
  have hdiff_eq : ∀ i, f i = linComb3 1 (f 0) (coord i) d := by
    intro i
    have hW0 : dot3 W (diff0 i) = 0 := by
      dsimp [diff0]; rw [dot3_linComb3_right, hW i, hW 0]; ring
    have hH0 : dot3 H (diff0 i) = 0 := by
      dsimp [diff0]; rw [dot3_linComb3_right, hH i, hH 0]; ring
    have hcr : cross3 (diff0 i) d = ⟨0, 0, 0⟩ := by
      have : cross3 (diff0 i) d = linComb3 (dot3 H (diff0 i)) W (-dot3 W (diff0 i)) H := by
        ext <;> dsimp [d, cross3, dot3, linComb3] <;> ring
      rw [this, hW0, hH0]; ext <;> simp [linComb3]
    have heq := eq_smul3_of_cross3_eq_zero hcr hd_ne
    change diff0 i = smul3 (coord i) d at heq
    have hx := congrArg Vec3.x heq; have hy := congrArg Vec3.y heq; have hz := congrArg Vec3.z heq
    dsimp [diff0, linComb3, smul3] at hx hy hz
    ext <;> dsimp [linComb3] <;> linarith
  have hcoord_inj : Function.Injective coord := by
    intro i j hij
    apply hinj
    rw [hdiff_eq i, hdiff_eq j, hij]
  let π : Equiv.Perm (Fin 3) := Tuple.sort coord
  have hmono := Tuple.monotone_sort coord
  have h01 : π 0 ≠ π 1 := fun h => by have := π.injective h; omega
  have h12 : π 1 ≠ π 2 := fun h => by have := π.injective h; omega
  have h02 : π 0 ≠ π 2 := fun h => by have := π.injective h; omega
  have hlt01 : coord (π 0) < coord (π 1) :=
    lt_of_le_of_ne (hmono (show (0 : Fin 3) ≤ 1 by decide)) (fun h => h01 (hcoord_inj h))
  have hlt12 : coord (π 1) < coord (π 2) :=
    lt_of_le_of_ne (hmono (show (1 : Fin 3) ≤ 2 by decide)) (fun h => h12 (hcoord_inj h))
  let t : ℝ := (coord (π 1) - coord (π 0)) / (coord (π 2) - coord (π 0))
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hden_ne : coord (π 2) - coord (π 0) ≠ 0 := ne_of_gt (by linarith)
  have htc : (1 - t) * coord (π 0) + t * coord (π 2) = coord (π 1) := by
    dsimp [t]
    have hmul : (coord (π 1) - coord (π 0)) / (coord (π 2) - coord (π 0)) *
        (coord (π 2) - coord (π 0)) = coord (π 1) - coord (π 0) := div_mul_cancel₀ _ hden_ne
    linear_combination hmul
  refine ⟨π 0, π 1, π 2, h01.symm, h12, h02, t, ht0, ht1, ?_⟩
  rw [hdiff_eq (π 0), hdiff_eq (π 1), hdiff_eq (π 2)]
  have hlin : linComb3 (1 - t) (linComb3 1 (f 0) (coord (π 0)) d)
      t (linComb3 1 (f 0) (coord (π 2)) d) =
      linComb3 1 (f 0) ((1 - t) * coord (π 0) + t * coord (π 2)) d := by
    ext <;> dsimp [linComb3] <;> ring
  rw [hlin, htc]

/-! ### 3. Step 1 of Felsner Lemma 5.7 in `Π_W` (Global Height Minimizer) -/

theorem lemma_5_7_step1_W {s : Finset ℝ²} {p : ℝ²} {W : Vec3}
    (hps : p ∈ s) (hncol : ¬ Collinear ℝ (s : Set ℝ²))
    (hW : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dot3 W (cross3 (lift3 x) (lift3 y)) ≠ 0)
    (hno_ord_p : ∀ q ∈ s, q ≠ p → line[ℝ, p, q] ∉ ordinaryLines s) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ p ≠ a ∧ p ≠ b ∧
      dot3 (lift3 p) (cross3 (lift3 a) (lift3 b)) ≠ 0 ∧
      line[ℝ, a, b] ∈ ordinaryLines s ∧
      IsLineAttached s p line[ℝ, a, b] ∧
      (∀ c ∈ s, c ≠ a → 0 ≤ dot3 (lift3 c) (chartPt W a p) * dot3 (lift3 c) (chartPt W a b)) ∧
      (∀ c ∈ s, c ≠ b → 0 ≤ dot3 (lift3 c) (chartPt W b p) * dot3 (lift3 c) (chartPt W a b)) := by
  classical
  -- Show off-Hp pairs are nonempty because s is not collinear!
  let offPairs : Finset (ℝ² × ℝ²) := (s ×ˢ s).filter fun q =>
    q.1 ≠ q.2 ∧ dot3 (lift3 p) (cross3 (lift3 q.1) (lift3 q.2)) ≠ 0
  have hoff_ne : offPairs.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    -- Pick any u ∈ s \ {p} (exists since noncollinear => card >= 3!)
    have hex_u : ∃ u ∈ s, u ≠ p := by
      by_contra hall
      push Not at hall
      apply hncol
      have hsub : (s : Set ℝ²) ⊆ {p} := fun x hx => Set.mem_singleton_iff.mpr (hall x hx)
      exact (collinear_singleton ℝ p).subset hsub
    obtain ⟨u, hus, hup⟩ := hex_u
    apply hncol
    refine (collinear_iff_of_mem (Finset.mem_coe.mpr hps)).mpr ⟨u -ᵥ p, fun z hzs => ?_⟩
    by_cases hzp : z = p
    · exact ⟨0, by simp [hzp]⟩
    · by_cases hzu : z = u
      · exact ⟨1, by simp [hzu]⟩
      · have hnot : (u, z) ∉ offPairs := by rw [hemp]; exact Finset.notMem_empty _
        have hdet0 : dot3 (lift3 p) (cross3 (lift3 u) (lift3 z)) = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hus, hzs⟩, Ne.symm hzu, hne⟩)
        have hcr_eq : dot3 (lift3 z) (cross3 (lift3 p) (lift3 u)) = 0 := by
          dsimp [dot3, cross3] at hdet0 ⊢; linarith
        have hz_in : z ∈ line[ℝ, p, u] := (mem_line_iff_dot3_cross3_eq_zero hup.symm).mpr hcr_eq
        obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_in
        exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
  let hfun : ℝ² × ℝ² → ℝ := fun q => |dot3 (lift3 p) (chartPt W q.1 q.2)|
  obtain ⟨⟨a, b⟩, hab_mem, hmin⟩ := Finset.exists_min_image offPairs hfun hoff_ne
  rcases Finset.mem_filter.mp hab_mem with ⟨hab_prod, hab, hp_ab_ne⟩
  rcases Finset.mem_product.mp hab_prod with ⟨has, hbs⟩
  dsimp at hab hp_ab_ne
  have hpa : p ≠ a := fun h => by subst h; exact hp_ab_ne (dot3_cross3_self_left _ _)
  have hpb : p ≠ b := fun h => by subst h; exact hp_ab_ne (dot3_cross3_self_right _ _)
  let xhat := chartPt W a b
  let va := chartPt W a p
  let vb := chartPt W b p
  have hW_xhat : dot3 W xhat = 1 := dot3_W_chartPt (hW a has b hbs hab)
  have hW_va : dot3 W va = 1 := dot3_W_chartPt (hW a has p hps hpa.symm)
  have hW_vb : dot3 W vb = 1 := dot3_W_chartPt (hW b hbs p hps hpb.symm)
  have hp_xhat_ne : dot3 (lift3 p) xhat ≠ 0 := by
    dsimp [xhat, chartPt]; rw [dot3_smul3_right]
    exact mul_ne_zero (one_div_ne_zero (hW a has b hbs hab)) hp_ab_ne
  have hp_xhat_pos : 0 < |dot3 (lift3 p) xhat| := abs_pos.mpr hp_xhat_ne
  -- Key minimality lemma: no c ≠ d in s can both vanish on linComb3 (1 - s) vk s xhat (0 < s < 1)
  -- when dot3 W vk = 1 and dot3 (lift3 p) vk = 0!
  have hno_seg : ∀ (c d : ℝ²) (vk : Vec3) (s0 : ℝ),
      c ∈ s → d ∈ s → c ≠ d →
      dot3 W vk = 1 → dot3 (lift3 p) vk = 0 →
      0 < s0 → s0 < 1 →
      dot3 (lift3 c) (linComb3 (1 - s0) vk s0 xhat) = 0 →
      dot3 (lift3 d) (linComb3 (1 - s0) vk s0 xhat) = 0 → False := by
    intro c d vk s0 hcs hds hcd hWvk hpvk hs0 hs1 hc0 hd0
    let x' := linComb3 (1 - s0) vk s0 xhat
    have hWx' : dot3 W x' = 1 := by
      dsimp [x']; rw [dot3_linComb3_right, hWvk, hW_xhat]; ring
    have hpx' : dot3 (lift3 p) x' = s0 * dot3 (lift3 p) xhat := by
      dsimp [x']; rw [dot3_linComb3_right, hpvk]; ring
    have hx'_eq : x' = chartPt W c d := eq_chartPt_of_ortho hcd (hW c hcs d hds hcd) hWx' hc0 hd0
    have hp_cd_ne : dot3 (lift3 p) (cross3 (lift3 c) (lift3 d)) ≠ 0 := by
      intro h0
      have : dot3 (lift3 p) (chartPt W c d) = 0 := by
        unfold chartPt; rw [dot3_smul3_right, h0, mul_zero]
      rw [← hx'_eq, hpx'] at this
      exact mul_ne_zero (ne_of_gt hs0) hp_xhat_ne this
    have hcd_in : (c, d) ∈ offPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcs, hds⟩, hcd, hp_cd_ne⟩
    have hle := hmin (c, d) hcd_in
    dsimp [hfun] at hle
    rw [← hx'_eq, hpx', abs_mul, abs_of_pos hs0] at hle
    nlinarith
  -- Side vertex-freeness of (va, xhat) and (vb, xhat) follows immediately!
  have hside_a : ∀ c ∈ s, c ≠ a → 0 ≤ dot3 (lift3 c) va * dot3 (lift3 c) xhat := by
    intro c hcs hca
    by_contra hneg
    have hlt : dot3 (lift3 c) va * dot3 (lift3 c) xhat < 0 := lt_of_not_ge hneg
    have hc_va_ne : dot3 (lift3 c) va ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlt; exact lt_irrefl 0 hlt
    have hc_xh_ne : dot3 (lift3 c) xhat ≠ 0 := fun h0 => by rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
    let A0 := |dot3 (lift3 c) xhat|
    let B0 := |dot3 (lift3 c) va|
    have hA0 : 0 < A0 := abs_pos.mpr hc_xh_ne
    have hB0 : 0 < B0 := abs_pos.mpr hc_va_ne
    let s0 := B0 / (A0 + B0)
    have hs0 : 0 < s0 := div_pos hB0 (by linarith)
    have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1s0 : 1 - s0 = A0 / (A0 + B0) := by
      dsimp [s0]; have hne : A0 + B0 ≠ 0 := ne_of_gt (by linarith)
      rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
    have hc0 : dot3 (lift3 c) (linComb3 (1 - s0) va s0 xhat) = 0 := by
      rw [dot3_linComb3_right, h1s0]; dsimp [s0, A0, B0]
      rcases lt_trichotomy (dot3 (lift3 c) va) 0 with hn | hz | hp
      · have hp' : 0 < dot3 (lift3 c) xhat := by nlinarith
        rw [abs_of_pos hp', abs_of_neg hn]; ring
      · exact (hc_va_ne hz).elim
      · have hn' : dot3 (lift3 c) xhat < 0 := by nlinarith
        rw [abs_of_neg hn', abs_of_pos hp]; ring
    have ha0 : dot3 (lift3 a) (linComb3 (1 - s0) va s0 xhat) = 0 := by
      rw [dot3_linComb3_right, dot3_lift3_left_chartPt, dot3_lift3_left_chartPt]; ring
    exact hno_seg c a va s0 hcs has hca hW_va (dot3_lift3_right_chartPt W a p) hs0 hs1 hc0 ha0
  have hside_b : ∀ c ∈ s, c ≠ b → 0 ≤ dot3 (lift3 c) vb * dot3 (lift3 c) xhat := by
    intro c hcs hcb
    by_contra hneg
    have hlt : dot3 (lift3 c) vb * dot3 (lift3 c) xhat < 0 := lt_of_not_ge hneg
    have hc_vb_ne : dot3 (lift3 c) vb ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlt; exact lt_irrefl 0 hlt
    have hc_xh_ne : dot3 (lift3 c) xhat ≠ 0 := fun h0 => by rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
    let A0 := |dot3 (lift3 c) xhat|
    let B0 := |dot3 (lift3 c) vb|
    have hA0 : 0 < A0 := abs_pos.mpr hc_xh_ne
    have hB0 : 0 < B0 := abs_pos.mpr hc_vb_ne
    let s0 := B0 / (A0 + B0)
    have hs0 : 0 < s0 := div_pos hB0 (by linarith)
    have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1s0 : 1 - s0 = A0 / (A0 + B0) := by
      dsimp [s0]; have hne : A0 + B0 ≠ 0 := ne_of_gt (by linarith)
      rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
    have hc0 : dot3 (lift3 c) (linComb3 (1 - s0) vb s0 xhat) = 0 := by
      rw [dot3_linComb3_right, h1s0]; dsimp [s0, A0, B0]
      rcases lt_trichotomy (dot3 (lift3 c) vb) 0 with hn | hz | hp
      · have hp' : 0 < dot3 (lift3 c) xhat := by nlinarith
        rw [abs_of_pos hp', abs_of_neg hn]; ring
      · exact (hc_vb_ne hz).elim
      · have hn' : dot3 (lift3 c) xhat < 0 := by nlinarith
        rw [abs_of_neg hn', abs_of_pos hp]; ring
    have hb0 : dot3 (lift3 b) (linComb3 (1 - s0) vb s0 xhat) = 0 := by
      rw [dot3_linComb3_right, dot3_lift3_left_chartPt, dot3_lift3_right_chartPt]; ring
    exact hno_seg c b vb s0 hcs hbs hcb hW_vb (dot3_lift3_right_chartPt W b p) hs0 hs1 hc0 hb0
  -- Prove (a, b) is ordinary!
  have hord : ∀ t ∈ s, t ≠ a → t ≠ b → dot3 (lift3 t) (cross3 (lift3 a) (lift3 b)) ≠ 0 := by
    intro k hks hka hkb hk0
    exfalso
    have hkp : k ≠ p := fun h => by subst h; exact hp_ab_ne hk0
    have hkxhat : dot3 (lift3 k) xhat = 0 := by
      dsimp [xhat, chartPt]; rw [dot3_smul3_right, hk0, mul_zero]
    let vk := chartPt W k p
    let pts : Fin 3 → ℝ² := ![a, b, k]
    let vecs : Fin 3 → Vec3 := ![va, vb, vk]
    have hpts_s : ∀ i, pts i ∈ s := by intro i; fin_cases i <;> assumption
    have hpts_ne_p : ∀ i, pts i ≠ p := by
      intro i; fin_cases i
      · exact hpa.symm
      · exact hpb.symm
      · exact hkp
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [pts] at hij <;> try rfl
      · exact (hab hij).elim
      · exact (hka hij.symm).elim
      · exact (hab hij.symm).elim
      · exact (hkb hij.symm).elim
      · exact (hka hij).elim
      · exact (hkb hij).elim
    have hvecs_W : ∀ i, dot3 W (vecs i) = 1 := by
      intro i; fin_cases i
      · exact hW_va
      · exact hW_vb
      · exact dot3_W_chartPt (hW k hks p hps hkp)
    have hvecs_p : ∀ i, dot3 (lift3 p) (vecs i) = 0 := by
      intro i; fin_cases i <;> exact dot3_lift3_right_chartPt W _ p
    have hvecs_pt : ∀ i, dot3 (lift3 (pts i)) (vecs i) = 0 := by
      intro i; fin_cases i <;> exact dot3_lift3_left_chartPt W _ p
    have hpts_xh : ∀ i, dot3 (lift3 (pts i)) xhat = 0 := by
      intro i; fin_cases i
      · exact dot3_lift3_left_chartPt W a b
      · exact dot3_lift3_right_chartPt W a b
      · exact hkxhat
    have hvecs_inj : Function.Injective vecs := by
      intro i j hij
      have hj_vi : dot3 (lift3 (pts j)) (vecs i) = 0 := by rw [hij]; exact hvecs_pt j
      have hvixh : cross3 (vecs i) xhat ≠ ⟨0, 0, 0⟩ := by
        intro hcr
        have hx_ne : xhat ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hW_xhat; simp [dot3] at hW_xhat
        have heq := eq_smul3_of_cross3_eq_zero hcr hx_ne
        have hp0 : dot3 (lift3 p) (vecs i) =
            (dot3 (vecs i) xhat / dot3 xhat xhat) * dot3 (lift3 p) xhat := by
          (conv_lhs => rw [heq]); rw [dot3_smul3_right]
        rw [hvecs_p i] at hp0
        rcases mul_eq_zero.mp hp0.symm with hdiv0 | hpx0
        · rw [hdiv0] at heq
          have : vecs i = ⟨0, 0, 0⟩ := by rw [heq]; ext <;> simp [smul3]
          have h1 := hvecs_W i; rw [this] at h1; simp [dot3] at h1
        · exact hp_xhat_ne hpx0
      exact hpts_inj (eq_of_lift3_ortho_pair hvixh (hvecs_pt i) (hpts_xh i) hj_vi (hpts_xh j))
    have hp_nz : lift3 p ≠ ⟨0, 0, 0⟩ := fun h0 => by
      have := congrArg Vec3.z h0; simp [lift3] at this
    obtain ⟨i₁, i₂, i₃, hi21, hi23, _hi13, t, ht0, ht1, hmid_eq⟩ :=
      affine_mid_on_line_W hp_nz vecs hvecs_W hvecs_p hvecs_inj
    -- Since line[ℝ, p, pts i₂] ∉ ordinaryLines s, extract z' ∈ s \ {p, pts i₂} on line[ℝ, p, pts i₂]!
    have hex_z' : ∃ z' ∈ s, z' ≠ p ∧ z' ≠ pts i₂ ∧ z' ∈ line[ℝ, p, pts i₂] := by
      by_contra hno
      push Not at hno
      apply hno_ord_p (pts i₂) (hpts_s i₂) (hpts_ne_p i₂)
      unfold ordinaryLines
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
      refine ⟨⟨(p, pts i₂), ⟨⟨hps, hpts_s i₂⟩, (hpts_ne_p i₂).symm⟩, rfl⟩, ?_⟩
      have hfilt : (s.filter fun z => z ∈ line[ℝ, p, pts i₂]) = {p, pts i₂} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzs, hz_mem⟩
          by_cases hzp : z = p
          · exact Or.inl hzp
          · by_cases hzm : z = pts i₂
            · exact Or.inr hzm
            · exact (hno z hzs hzp hzm hz_mem).elim
        · rintro (hz1 | hz2)
          · rw [hz1]; exact ⟨hps, left_mem_affineSpan_pair ℝ p (pts i₂)⟩
          · rw [hz2]; exact ⟨hpts_s i₂, right_mem_affineSpan_pair ℝ p (pts i₂)⟩
      rw [hfilt, Finset.card_pair (hpts_ne_p i₂).symm]
    obtain ⟨z', hz's, hz'p, hz'm, hz'_line⟩ := hex_z'
    have hz'_cr0 : dot3 (lift3 z') (cross3 (lift3 p) (lift3 (pts i₂))) = 0 :=
      (mem_line_iff_dot3_cross3_eq_zero (hpts_ne_p i₂).symm).mp hz'_line
    have hz'_vi2 : dot3 (lift3 z') (vecs i₂) = 0 := by
      have hvi2_eq : vecs i₂ = chartPt W (pts i₂) p := by fin_cases i₂ <;> rfl
      rw [hvi2_eq, chartPt_comm]; unfold chartPt
      rw [dot3_smul3_right, hz'_cr0, mul_zero]
    have hz'_xh : dot3 (lift3 z') xhat ≠ 0 := by
      intro h0
      have hvixh : cross3 (vecs i₂) xhat ≠ ⟨0, 0, 0⟩ := by
        intro hcr
        have hx_ne : xhat ≠ ⟨0, 0, 0⟩ := fun h => by rw [h] at hW_xhat; simp [dot3] at hW_xhat
        have heq := eq_smul3_of_cross3_eq_zero hcr hx_ne
        have hp0 : dot3 (lift3 p) (vecs i₂) =
            (dot3 (vecs i₂) xhat / dot3 xhat xhat) * dot3 (lift3 p) xhat := by
          (conv_lhs => rw [heq]); rw [dot3_smul3_right]
        rw [hvecs_p i₂] at hp0
        rcases mul_eq_zero.mp hp0.symm with hdiv0 | hpx0
        · rw [hdiv0] at heq
          have : vecs i₂ = ⟨0, 0, 0⟩ := by rw [heq]; ext <;> simp [smul3]
          have h1 := hvecs_W i₂; rw [this] at h1; simp [dot3] at h1
        · exact hp_xhat_ne hpx0
      exact hz'm (eq_of_lift3_ortho_pair hvixh hz'_vi2 h0 (hvecs_pt i₂) (hpts_xh i₂))
    have hz'_v1 : dot3 (lift3 z') (vecs i₁) ≠ 0 := by
      intro h0
      have hcr12 : cross3 (vecs i₁) (vecs i₂) ≠ ⟨0, 0, 0⟩ := by
        intro hcr
        have hv2_ne : vecs i₂ ≠ ⟨0, 0, 0⟩ := fun h => by
          have h1 := hvecs_W i₂; rw [h] at h1; simp [dot3] at h1
        have heq := eq_smul3_of_cross3_eq_zero hcr hv2_ne
        have hW1 : dot3 W (vecs i₁) = (dot3 (vecs i₁) (vecs i₂) / dot3 (vecs i₂) (vecs i₂)) * dot3 W (vecs i₂) := by
          (conv_lhs => rw [heq]); rw [dot3_smul3_right]
        rw [hvecs_W i₁, hvecs_W i₂, mul_one] at hW1
        rw [← hW1] at heq
        have : vecs i₁ = vecs i₂ := by rw [heq]; ext <;> simp [smul3]
        exact hi21.symm (hvecs_inj this)
      exact hz'p (eq_of_lift3_ortho_pair hcr12 h0 hz'_vi2 (hvecs_p i₁) (hvecs_p i₂))
    -- Opposite signs of dot3 (lift3 z') on vecs i₁ and vecs i₃:
    have hlin_mid : dot3 (lift3 z') (vecs i₂) =
        (1 - t) * dot3 (lift3 z') (vecs i₁) + t * dot3 (lift3 z') (vecs i₃) := by
      rw [hmid_eq, dot3_linComb3_right]
    have hopp13 : dot3 (lift3 z') (vecs i₁) * dot3 (lift3 z') (vecs i₃) < 0 := by
      rw [hz'_vi2] at hlin_mid
      have hrel : t * (dot3 (lift3 z') (vecs i₁) * dot3 (lift3 z') (vecs i₃)) =
          -(1 - t) * (dot3 (lift3 z') (vecs i₁)) ^ 2 := by
        linear_combination -dot3 (lift3 z') (vecs i₁) * hlin_mid
      have hsq : 0 < (dot3 (lift3 z') (vecs i₁)) ^ 2 := sq_pos_of_ne_zero hz'_v1
      nlinarith
    have hchoice : dot3 (lift3 z') (vecs i₁) * dot3 (lift3 z') xhat < 0 ∨
        dot3 (lift3 z') (vecs i₃) * dot3 (lift3 z') xhat < 0 := by
      rcases lt_trichotomy (dot3 (lift3 z') xhat) 0 with hxn | hxz | hxp
      · rcases lt_trichotomy (dot3 (lift3 z') (vecs i₁)) 0 with h1n | h1z | h1p
        · right; have : 0 < dot3 (lift3 z') (vecs i₃) := by nlinarith
          nlinarith
        · exact (hz'_v1 h1z).elim
        · left; nlinarith
      · exact (hz'_xh hxz).elim
      · rcases lt_trichotomy (dot3 (lift3 z') (vecs i₁)) 0 with h1n | h1z | h1p
        · left; nlinarith
        · exact (hz'_v1 h1z).elim
        · right; have : dot3 (lift3 z') (vecs i₃) < 0 := by nlinarith
          nlinarith
    have hhit : ∀ j : Fin 3, dot3 (lift3 z') (vecs j) * dot3 (lift3 z') xhat < 0 → False := by
      intro j hneg
      have hzj_ne : dot3 (lift3 z') (vecs j) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hneg; exact lt_irrefl 0 hneg
      let A0 := |dot3 (lift3 z') xhat|
      let B0 := |dot3 (lift3 z') (vecs j)|
      have hA0 : 0 < A0 := abs_pos.mpr hz'_xh
      have hB0 : 0 < B0 := abs_pos.mpr hzj_ne
      let s0 := B0 / (A0 + B0)
      have hs0 : 0 < s0 := div_pos hB0 (by linarith)
      have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1s0 : 1 - s0 = A0 / (A0 + B0) := by
        dsimp [s0]; have hne : A0 + B0 ≠ 0 := ne_of_gt (by linarith)
        rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
      have hz0 : dot3 (lift3 z') (linComb3 (1 - s0) (vecs j) s0 xhat) = 0 := by
        rw [dot3_linComb3_right, h1s0]; dsimp [s0, A0, B0]
        rcases lt_trichotomy (dot3 (lift3 z') (vecs j)) 0 with hn | hz | hp
        · have hp' : 0 < dot3 (lift3 z') xhat := by nlinarith
          rw [abs_of_pos hp', abs_of_neg hn]; ring
        · exact (hzj_ne hz).elim
        · have hn' : dot3 (lift3 z') xhat < 0 := by nlinarith
          rw [abs_of_neg hn', abs_of_pos hp]; ring
      have hpt0 : dot3 (lift3 (pts j)) (linComb3 (1 - s0) (vecs j) s0 xhat) = 0 := by
        rw [dot3_linComb3_right, hvecs_pt j, hpts_xh j]; ring
      have hzj_pt : z' ≠ pts j := fun h => by subst h; exact hzj_ne (hvecs_pt j)
      exact hno_seg z' (pts j) (vecs j) s0 hz's (hpts_s j) hzj_pt (hvecs_W j) (hvecs_p j) hs0 hs1 hz0 hpt0
    rcases hchoice with h1 | h3
    · exact hhit i₁ h1
    · exact hhit i₃ h3
  -- Prove line[ℝ, a, b] ∈ ordinaryLines s and IsLineAttached s p line[ℝ, a, b]!
  have hline_ord : line[ℝ, a, b] ∈ ordinaryLines s := by
    unfold ordinaryLines
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
    refine ⟨⟨(a, b), ⟨⟨has, hbs⟩, hab⟩, rfl⟩, ?_⟩
    have hfilt : (s.filter fun t => t ∈ line[ℝ, a, b]) = {a, b} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hts, ht_mem⟩
        by_cases hta : t = a
        · exact Or.inl hta
        · by_cases htb : t = b
          · exact Or.inr htb
          · exact (hord t hts hta htb ((mem_line_iff_dot3_cross3_eq_zero hab).mp ht_mem)).elim
      · rintro (ht1 | ht2)
        · rw [ht1]; exact ⟨has, left_mem_affineSpan_pair ℝ a b⟩
        · rw [ht2]; exact ⟨hbs, right_mem_affineSpan_pair ℝ a b⟩
    rw [hfilt, Finset.card_pair hab]
  have hatt : IsLineAttached s p line[ℝ, a, b] := by
    refine isLineAttached_of_ray_nonneg has hbs hps hab hpa hpb hord
      (one_div_ne_zero (hW a has b hbs hab)) rfl
      (one_div_ne_zero (hW a has p hps hpa.symm)) rfl
      (one_div_ne_zero (hW b hbs p hps hpb.symm)) rfl
      fun t hts hta htb _htp => ?_
    let ut := orientPos (lift3 t) xhat
    have htx_ne : dot3 (lift3 t) xhat ≠ 0 := by
      dsimp [xhat, chartPt]; rw [dot3_smul3_right]
      exact mul_ne_zero (one_div_ne_zero (hW a has b hbs hab)) (hord t hts hta htb)
    have hut_pos : 0 < dot3 ut xhat := dot3_orientPos_pos htx_ne
    obtain ⟨σt, hσt_pm, hut_eq⟩ := orientPos_eq_smul3 (lift3 t) xhat
    have hσt_sq : σt * σt = 1 := by rcases hσt_pm with rfl | rfl <;> norm_num
    constructor
    · have hsa := hside_a t hts hta
      have hmul : 0 ≤ (σt * σt) * (dot3 (lift3 t) va * dot3 (lift3 t) xhat) := by
        rw [hσt_sq, one_mul]; exact hsa
      have heq : (σt * σt) * (dot3 (lift3 t) va * dot3 (lift3 t) xhat) =
          dot3 ut va * dot3 ut xhat := by
        dsimp only [ut]; rw [hut_eq, dot3_smul3_left, dot3_smul3_left]; ring
      rw [heq] at hmul
      exact nonneg_of_mul_nonneg_left hmul hut_pos
    · have hsb := hside_b t hts htb
      have hmul : 0 ≤ (σt * σt) * (dot3 (lift3 t) vb * dot3 (lift3 t) xhat) := by
        rw [hσt_sq, one_mul]; exact hsb
      have heq : (σt * σt) * (dot3 (lift3 t) vb * dot3 (lift3 t) xhat) =
          dot3 ut vb * dot3 ut xhat := by
        dsimp only [ut]; rw [hut_eq, dot3_smul3_left, dot3_smul3_left]; ring
      rw [heq] at hmul
      exact nonneg_of_mul_nonneg_left hmul hut_pos
  exact ⟨a, has, b, hbs, hab, hpa, hpb, hp_ab_ne, hline_ord, hatt, hside_a, hside_b⟩

end

/-! ### Upstream module `Erdos210/Lemma57.lean` -/

/-!
# Erdős Problem 210: Felsner Lemmas 5.7 & 5.8 and Complete Proof of `3n/7`, `parts.i`, `parts.ii`

Completes the projective/cone double-counting proof of Kelly and Moser (`3n/7`, 1958) for all
finite noncollinear configurations `s ⊆ ℝ²`:

1. **`lemma_5_7_row` (`0` ordinary lines through `p`):**
   Produces `3` distinct ordinary lines attached to `p` (`L₀` from `lemma_5_7_step1_W`, plus `L₁`
   and `L₂` from `lemma_5_6_cone` on opposite quadrants `(-M, N, γ)` and `(M, -N, γ)`), giving
   `6 ≤ 3 * 0 + 2 * 3`.
2. **`lemma_5_8_row` (`1` ordinary line through `p`):**
   Finds a vertex-free edge `(pv, rv)` along the unique ordinary dual line `M = H_{q₀}` in `Π_W`,
   splits on whether one or both projective base intervals `I₁, I₂` contain further pencil vertices
   of `H_p`, and applies `lemma_5_6_cone` twice (`(T₁, T₂)` or `(T₁, T₃)`) to obtain `2` distinct
   ordinary lines attached to `p`, giving `6 ≤ 3 * 1 + 2 * 2 = 7`.
3. **`kelly_moser_point_set`, `lower_bound_proof`, `parts_i_proof`, `parts_ii_proof`:**
   Combines `pencil_dichotomy`, `kelly_moser_of_two_lines_through_point`, `line_attached_le_four`,
   and `kelly_moser_double_count` to prove `3 * s.card ≤ 7 * (ordinaryLines s).card` unconditionally
   and derive all three target declarations in `Challenge.lean`.
-/

section

open _root_.EuclideanGeometry _root_.Filter _root_.Asymptotics
open scoped BigOperators Classical

/-! ### 1. Reusable Helpers: Extreme Ray Positive Scaling, Non-Ordinary Pencils & Line Equality -/

/-- If `v` has `0 < dot3 α v`, `dot3 β v = 0`, `dot3 γ v = 0`, then `v` is a positive scalar
multiple of `coneE1 α β γ`. -/
lemma eq_pos_smul_coneE1 {α β γ v : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hα : 0 < dot3 α v) (hβ : dot3 β v = 0) (hγ : dot3 γ v = 0) :
    ∃ c : ℝ, 0 < c ∧ v = smul3 c (coneE1 α β γ) := by
  have hd1 : 0 < dot3 α (coneE1 α β γ) := (coneE1_props hdet).1
  refine ⟨dot3 α v / dot3 α (coneE1 α β γ), div_pos hα hd1, ?_⟩
  have hdec := vec3_decomp_cone hdet v
  rw [hβ, hγ, zero_div, zero_div] at hdec
  conv_lhs => rw [hdec]
  ext <;> dsimp [linComb3, smul3] <;> ring

lemma eq_pos_smul_coneE2 {α β γ v : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hα : dot3 α v = 0) (hβ : 0 < dot3 β v) (hγ : dot3 γ v = 0) :
    ∃ c : ℝ, 0 < c ∧ v = smul3 c (coneE2 α β γ) := by
  have hd2 : 0 < dot3 β (coneE2 α β γ) := (coneE2_props hdet).2.1
  refine ⟨dot3 β v / dot3 β (coneE2 α β γ), div_pos hβ hd2, ?_⟩
  have hdec := vec3_decomp_cone hdet v
  rw [hα, hγ, zero_div, zero_div] at hdec
  conv_lhs => rw [hdec]
  ext <;> dsimp [linComb3, smul3] <;> ring

lemma eq_pos_smul_coneE3 {α β γ v : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hα : dot3 α v = 0) (hβ : dot3 β v = 0) (hγ : 0 < dot3 γ v) :
    ∃ c : ℝ, 0 < c ∧ v = smul3 c (coneE3 α β γ) := by
  have hd3 : 0 < dot3 γ (coneE3 α β γ) := (coneE3_props hdet).2.2
  refine ⟨dot3 γ v / dot3 γ (coneE3 α β γ), div_pos hγ hd3, ?_⟩
  have hdec := vec3_decomp_cone hdet v
  rw [hα, hβ, zero_div, zero_div] at hdec
  conv_lhs => rw [hdec]
  ext <;> dsimp [linComb3, smul3] <;> ring

/-- If `line[ℝ, p, z] ∉ ordinaryLines s` (`p, z ∈ s`, `z ≠ p`), there is a 3rd point `z' ∈ s \ {p, z}`
on `line[ℝ, p, z]`. -/
lemma exists_third_on_nonordinary {s : Finset ℝ²} {p z : ℝ²}
    (hps : p ∈ s) (hzs : z ∈ s) (hzp : z ≠ p)
    (hnot : line[ℝ, p, z] ∉ ordinaryLines s) :
    ∃ z' ∈ s, z' ≠ p ∧ z' ≠ z ∧ dot3 (lift3 z') (cross3 (lift3 p) (lift3 z)) = 0 := by
  classical
  by_contra hno
  push Not at hno
  apply hnot
  unfold ordinaryLines
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  refine ⟨⟨(p, z), ⟨⟨hps, hzs⟩, hzp.symm⟩, rfl⟩, ?_⟩
  have hfilt : (s.filter fun t => t ∈ line[ℝ, p, z]) = {p, z} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hts, ht_mem⟩
      by_cases htp : t = p
      · exact Or.inl htp
      · by_cases htz : t = z
        · exact Or.inr htz
        · exfalso
          exact hno t hts htp htz ((mem_line_iff_dot3_cross3_eq_zero hzp.symm).mp ht_mem)
    · rintro (ht1 | ht2)
      · rw [ht1]; exact ⟨hps, left_mem_affineSpan_pair ℝ p z⟩
      · rw [ht2]; exact ⟨hzs, right_mem_affineSpan_pair ℝ p z⟩
  rw [hfilt, Finset.card_pair hzp.symm]

/-- If `3 ≤ (pencilLines s p).card` and `a, b ∈ s`, there exists `z ∈ s \ {p}` with
`line[ℝ, p, z] ≠ line[ℝ, p, a]` and `line[ℝ, p, z] ≠ line[ℝ, p, b]`. -/
lemma exists_third_pencil_point {s : Finset ℝ²} {p a b : ℝ²}
    (hpencil : 3 ≤ (pencilLines s p).card) :
    ∃ z ∈ s, z ≠ p ∧ line[ℝ, p, z] ≠ line[ℝ, p, a] ∧ line[ℝ, p, z] ≠ line[ℝ, p, b] := by
  classical
  let pairL : Finset (AffineSubspace ℝ ℝ²) := {line[ℝ, p, a], line[ℝ, p, b]}
  have hcard_le : pairL.card ≤ 2 := Finset.card_le_two
  have hlt : pairL.card < (pencilLines s p).card := by omega
  obtain ⟨L, hL_pen, hL_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  unfold pencilLines at hL_pen
  obtain ⟨z, hz_er, rfl⟩ := Finset.mem_image.mp hL_pen
  rcases Finset.mem_erase.mp hz_er with ⟨hzp, hzs⟩
  simp only [pairL, Finset.mem_insert, Finset.mem_singleton, not_or] at hL_not
  exact ⟨z, hzs, hzp, hL_not.1, hL_not.2⟩

/-- If two ordinary lines `line[ℝ, u₁, w₁] = line[ℝ, u₂, w₂]` of `s` coincide (`uᵢ, wᵢ ∈ s`, `uᵢ ≠ wᵢ`),
then `{u₁, w₁} = {u₂, w₂}` and their `γ`-oriented dual vertices are equal! -/
lemma orientPos_eq_of_ordinary_line_eq {s : Finset ℝ²} {u₁ w₁ u₂ w₂ : ℝ²} {γ : Vec3}
    (hu₁ : u₁ ∈ s) (hw₁ : w₁ ∈ s) (huw₁ : u₁ ≠ w₁)
    (hu₂ : u₂ ∈ s) (hw₂ : w₂ ∈ s) (huw₂ : u₂ ≠ w₂)
    (hord₁ : line[ℝ, u₁, w₁] ∈ ordinaryLines s)
    (hγ1 : dot3 γ (cross3 (lift3 u₁) (lift3 w₁)) ≠ 0)
    (heq : line[ℝ, u₁, w₁] = line[ℝ, u₂, w₂]) :
    orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ =
      orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ := by
  classical
  have hL' : line[ℝ, u₁, w₁] ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
      fun L => (s.filter fun p => p ∈ L).card = 2 := by
    simpa [ordinaryLines] using hord₁
  have hcard2 : (s.filter fun p => p ∈ line[ℝ, u₁, w₁]).card = 2 := (Finset.mem_filter.mp hL').2
  have hsub : ({u₁, w₁} : Finset ℝ²) ⊆ s.filter (fun p => p ∈ line[ℝ, u₁, w₁]) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxu | hxw
    · rw [hxu]; exact Finset.mem_filter.mpr ⟨hu₁, left_mem_affineSpan_pair ℝ u₁ w₁⟩
    · rw [Finset.mem_singleton.mp hxw]
      exact Finset.mem_filter.mpr ⟨hw₁, right_mem_affineSpan_pair ℝ u₁ w₁⟩
  have hfilt : s.filter (fun p => p ∈ line[ℝ, u₁, w₁]) = {u₁, w₁} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair huw₁])).symm
  have hu2_in : u₂ ∈ ({u₁, w₁} : Finset ℝ²) := by
    rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hu₂, heq ▸ left_mem_affineSpan_pair ℝ u₂ w₂⟩
  have hw2_in : w₂ ∈ ({u₁, w₁} : Finset ℝ²) := by
    rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hw₂, heq ▸ right_mem_affineSpan_pair ℝ u₂ w₂⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in hw2_in
  rcases hu2_in with h1 | h2 <;> rcases hw2_in with h3 | h4
  · exact (huw₂ (h1.trans h3.symm)).elim
  · rw [h1, h4]
  · rw [h2, h3]
    have hanti : cross3 (lift3 w₁) (lift3 u₁) = smul3 (-1) (cross3 (lift3 u₁) (lift3 w₁)) := by
      ext <;> dsimp [cross3, smul3] <;> ring
    unfold orientPos
    rw [hanti, dot3_smul3_left]
    have hγ1' : dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ ≠ 0 := by rw [dot3_comm]; exact hγ1
    by_cases hp : 0 < dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ
    · have hn : ¬ (0 < -1 * dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ) := by linarith
      simp only [hp, hn, ↓reduceIte]; ext <;> dsimp [smul3] <;> ring
    · have hlt : dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hγ1'
      have hp' : 0 < -1 * dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ := by linarith
      simp only [hp, hp', ↓reduceIte]
  · exact (huw₂ (h2.trans h4.symm)).elim

/-! ### 2. Felsner Lemma 5.7 (`0` Ordinary Lines Through `p` ⇒ `≥ 3` Attached Ordinary Lines) -/

theorem lemma_5_7_row {s : Finset ℝ²} {p : ℝ²}
    (hps : p ∈ s) (hncol : ¬ Collinear ℝ (s : Set ℝ²))
    (hpencil : 3 ≤ (pencilLines s p).card)
    (hinc0 : ((ordinaryLines s).filter (fun L => p ∈ L)).card = 0) :
    3 ≤ ((ordinaryLines s).filter (fun L => IsLineAttached s p L)).card := by
  have hno_ord_p : ∀ q ∈ s, q ≠ p → line[ℝ, p, q] ∉ ordinaryLines s := by
    intro q _ _ hord
    have hmem : line[ℝ, p, q] ∈ (ordinaryLines s).filter (fun L => p ∈ L) :=
      Finset.mem_filter.mpr ⟨hord, left_mem_affineSpan_pair ℝ p q⟩
    have hpos : 0 < ((ordinaryLines s).filter (fun L => p ∈ L)).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  obtain ⟨W, hW⟩ := exists_generic_W s
  obtain ⟨a, has, b, hbs, hab, hpa, hpb, hp_ab_ne, hL0_ord, hL0_att, hside_a, hside_b⟩ :=
    lemma_5_7_step1_W hps hncol hW hno_ord_p
  let xhat := chartPt W a b
  let va := chartPt W a p
  let vb := chartPt W b p
  have hW_xhat : dot3 W xhat = 1 := dot3_W_chartPt (hW a has b hbs hab)
  have hW_va : dot3 W va = 1 := dot3_W_chartPt (hW a has p hps hpa.symm)
  have hW_vb : dot3 W vb = 1 := dot3_W_chartPt (hW b hbs p hps hpb.symm)
  have hp_xhat_ne : dot3 (lift3 p) xhat ≠ 0 := by
    dsimp [xhat, chartPt]; rw [dot3_smul3_right]
    exact mul_ne_zero (one_div_ne_zero (hW a has b hbs hab)) hp_ab_ne
  have ha_vb_ne : dot3 (lift3 a) vb ≠ 0 := by
    dsimp [vb, chartPt]; rw [dot3_smul3_right]
    have : dot3 (lift3 a) (cross3 (lift3 b) (lift3 p)) = dot3 (lift3 p) (cross3 (lift3 a) (lift3 b)) := by
      dsimp [dot3, cross3]; ring
    rw [this]; exact mul_ne_zero (one_div_ne_zero (hW b hbs p hps hpb.symm)) hp_ab_ne
  have hb_va_ne : dot3 (lift3 b) va ≠ 0 := by
    dsimp [va, chartPt]; rw [dot3_smul3_right]
    have : dot3 (lift3 b) (cross3 (lift3 a) (lift3 p)) = -dot3 (lift3 p) (cross3 (lift3 a) (lift3 b)) := by
      dsimp [dot3, cross3]; ring
    rw [this]; exact mul_ne_zero (one_div_ne_zero (hW a has p hps hpa.symm)) (neg_ne_zero.mpr hp_ab_ne)
  let sp : Bool := decide (0 < dot3 (lift3 p) xhat)
  let sa : Bool := decide (0 < dot3 (lift3 a) vb)
  let sb : Bool := decide (0 < dot3 (lift3 b) va)
  let γ := smul3 (sgnR sp) (lift3 p)
  let M := smul3 (sgnR sa) (lift3 a)
  let N := smul3 (sgnR sb) (lift3 b)
  have hγ_xh : 0 < dot3 γ xhat := by
    dsimp [γ, sp]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 p) xhat
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 p) xhat < 0 := lt_of_le_of_ne (le_of_not_gt h) hp_xhat_ne
      linarith
  have hM_vb : 0 < dot3 M vb := by
    dsimp [M, sa]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 a) vb
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 a) vb < 0 := lt_of_le_of_ne (le_of_not_gt h) ha_vb_ne
      linarith
  have hN_va : 0 < dot3 N va := by
    dsimp [N, sb]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 b) va
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 b) va < 0 := lt_of_le_of_ne (le_of_not_gt h) hb_va_ne
      linarith
  -- Pick a 3rd pencil point z₁ ∈ s \ {p} off line(p, a) and line(p, b), and a 2nd point z₂ on line(p, z₁)!
  obtain ⟨z₁, hz₁s, hz₁p, hz₁_not_a, hz₁_not_b⟩ :=
    exists_third_pencil_point (a := a) (b := b) hpencil
  obtain ⟨z₂, hz₂s, hz₂p, hz12_ne, hz₂_cr⟩ :=
    exists_third_on_nonordinary hps hz₁s hz₁p (hno_ord_p z₁ hz₁s hz₁p)
  let vz_raw := chartPt W z₁ p
  have hW_vz : dot3 W vz_raw = 1 := dot3_W_chartPt (hW z₁ hz₁s p hps hz₁p)
  have hp_vz : dot3 (lift3 p) vz_raw = 0 := dot3_lift3_right_chartPt W z₁ p
  have hz₁_vz : dot3 (lift3 z₁) vz_raw = 0 := dot3_lift3_left_chartPt W z₁ p
  have hz₂_vz : dot3 (lift3 z₂) vz_raw = 0 := by
    dsimp [vz_raw]; rw [chartPt_comm]; unfold chartPt; rw [dot3_smul3_right, hz₂_cr, mul_zero]
  have ha_vz_ne : dot3 (lift3 a) vz_raw ≠ 0 := by
    intro h0
    have hcr : dot3 (lift3 a) (cross3 (lift3 p) (lift3 z₁)) = 0 := by
      dsimp [vz_raw] at h0; rw [chartPt_comm] at h0; unfold chartPt at h0
      rw [dot3_smul3_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW p hps z₁ hz₁s hz₁p.symm))
    have ha_on : a ∈ line[ℝ, p, z₁] := (mem_line_iff_dot3_cross3_eq_zero hz₁p.symm).mpr hcr
    exact hz₁_not_a (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ p z₁) ha_on hpa).symm
  have hb_vz_ne : dot3 (lift3 b) vz_raw ≠ 0 := by
    intro h0
    have hcr : dot3 (lift3 b) (cross3 (lift3 p) (lift3 z₁)) = 0 := by
      dsimp [vz_raw] at h0; rw [chartPt_comm] at h0; unfold chartPt at h0
      rw [dot3_smul3_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW p hps z₁ hz₁s hz₁p.symm))
    have hb_on : b ∈ line[ℝ, p, z₁] := (mem_line_iff_dot3_cross3_eq_zero hz₁p.symm).mpr hcr
    exact hz₁_not_b (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ p z₁) hb_on hpb).symm
  -- Prove dot3 M vz_raw * dot3 N vz_raw < 0!
  -- Because in cone (M, N, γ), coneE1 ~ vb (dot3 W = 1) and coneE2 ~ va (dot3 W = 1)!
  have hdet_MN : dot3 γ (cross3 M N) ≠ 0 := by
    dsimp [γ, M, N]; rw [cross3_smul3_left, cross3_smul3_right, smul3_smul3, dot3_smul3_left, dot3_smul3_right]
    exact mul_ne_zero (sgnR_ne_zero sp) (mul_ne_zero (mul_ne_zero (sgnR_ne_zero sa) (sgnR_ne_zero sb)) hp_ab_ne)
  have hMN_opp : dot3 M vz_raw * dot3 N vz_raw < 0 := by
    -- Expand vz_raw along coneE1 M N γ (~ vb) and coneE2 M N γ (~ va), evaluate dot3 W and dot3 (lift3 z₁)!
    obtain ⟨c1, hc1, hvb_e1⟩ := eq_pos_smul_coneE1 hdet_MN hM_vb
      (by dsimp [N, vb]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero])
      (by dsimp [γ, vb]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
    obtain ⟨c2, hc2, hva_e2⟩ := eq_pos_smul_coneE2 hdet_MN
      (by dsimp [M, va]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero]) hN_va
      (by dsimp [γ, va]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
    -- Wait: if dot3 M vz_raw * dot3 N vz_raw ≥ 0, since both ≠ 0, they have the SAME sign!
    -- Orient σ = ±1 so s_vz = σ • vz_raw has dot3 M > 0 and dot3 N > 0!
    -- Wait: why can't lift3 z₁ vanish at a positive combination of va and vb?!
    -- Because z₁ ∉ {a, b} and (a, b) is ordinary so dot3 (lift3 z₁) xhat ≠ 0,
    -- AND by hside_a / hside_b, dot3 (lift3 z₁) va and dot3 (lift3 z₁) vb BOTH have ≥ 0 product with dot3 (lift3 z₁) xhat!!
    -- WAIT A SECOND!! READ THAT 3-LINE PROOF!!
    -- Since dot3 (lift3 z₁) va ≠ 0? Even if = 0, if z₁ = a impossible since ha_vz_ne!
    -- Wait: could dot3 (lift3 z₁) va = 0? If dot3 (lift3 z₁) va = 0, then z₁ ∈ line(p, a), contradicting hz₁_not_a!!
    -- SO dot3 (lift3 z₁) va ≠ 0 AND dot3 (lift3 z₁) vb ≠ 0 AND dot3 (lift3 z₁) xhat ≠ 0!!
    -- AND BY hside_a AND hside_b, BOTH dot3 (lift3 z₁) va AND dot3 (lift3 z₁) vb HAVE THE **EXACT SAME STRICT SIGN** AS dot3 (lift3 z₁) xhat!!
    -- SO NO POSITIVE COMBINATION u1 • vb + u2 • va CAN EVER HAVE dot3 (lift3 z₁) = 0!!
    have hz1_va_ne : dot3 (lift3 z₁) va ≠ 0 := by
      intro h0
      have hcr : dot3 (lift3 z₁) (cross3 (lift3 p) (lift3 a)) = 0 := by
        dsimp [va] at h0; rw [chartPt_comm] at h0; unfold chartPt at h0
        rw [dot3_smul3_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW p hps a has hpa))
      exact hz₁_not_a (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p a) ((mem_line_iff_dot3_cross3_eq_zero hpa).mpr hcr) hz₁p.symm)
    have hz1_vb_ne : dot3 (lift3 z₁) vb ≠ 0 := by
      intro h0
      have hcr : dot3 (lift3 z₁) (cross3 (lift3 p) (lift3 b)) = 0 := by
        dsimp [vb] at h0; rw [chartPt_comm] at h0; unfold chartPt at h0
        rw [dot3_smul3_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW p hps b hbs hpb))
      exact hz₁_not_b (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p b) ((mem_line_iff_dot3_cross3_eq_zero hpb).mpr hcr) hz₁p.symm)
    have hz1_a_ne : z₁ ≠ a := fun h => by subst h; exact hz₁_not_a rfl
    have hz1_b_ne : z₁ ≠ b := fun h => by subst h; exact hz₁_not_b rfl
    have hz1_xh_ne : dot3 (lift3 z₁) xhat ≠ 0 := by
      intro h0
      have hcr0 : dot3 (lift3 z₁) (cross3 (lift3 a) (lift3 b)) = 0 := by
        dsimp [xhat, chartPt] at h0; rw [dot3_smul3_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW a has b hbs hab))
      have hz1_ab : z₁ ∈ line[ℝ, a, b] := (mem_line_iff_dot3_cross3_eq_zero hab).mpr hcr0
      -- Contradicts hL0_ord!
      have hL' : line[ℝ, a, b] ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
          fun L => (s.filter fun p => p ∈ L).card = 2 := by simpa [ordinaryLines] using hL0_ord
      have hcard2 : (s.filter fun p => p ∈ line[ℝ, a, b]).card = 2 := (Finset.mem_filter.mp hL').2
      have hsub3 : ({a, b, z₁} : Finset ℝ²) ⊆ s.filter (fun p => p ∈ line[ℝ, a, b]) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx1 | hx2 | hx3
        · rw [hx1]; exact Finset.mem_filter.mpr ⟨has, left_mem_affineSpan_pair ℝ a b⟩
        · rw [hx2]; exact Finset.mem_filter.mpr ⟨hbs, right_mem_affineSpan_pair ℝ a b⟩
        · rw [hx3]; exact Finset.mem_filter.mpr ⟨hz₁s, hz1_ab⟩
      have hcard3 : ({a, b, z₁} : Finset ℝ²).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hz1_a_ne.symm]),
            Finset.card_pair hz1_b_ne.symm]
      have hle := Finset.card_le_card hsub3
      omega
    have hsa_z1 : 0 < dot3 (lift3 z₁) va * dot3 (lift3 z₁) xhat :=
      lt_of_le_of_ne (hside_a z₁ hz₁s hz1_a_ne) (mul_ne_zero hz1_va_ne hz1_xh_ne).symm
    have hsb_z1 : 0 < dot3 (lift3 z₁) vb * dot3 (lift3 z₁) xhat :=
      lt_of_le_of_ne (hside_b z₁ hz₁s hz1_b_ne) (mul_ne_zero hz1_vb_ne hz1_xh_ne).symm
    have hvavb_same : 0 < dot3 (lift3 z₁) va * dot3 (lift3 z₁) vb := by
      have hsq : 0 < (dot3 (lift3 z₁) xhat) ^ 2 := sq_pos_of_ne_zero hz1_xh_ne
      nlinarith
    have hvz_dec := dot3_decomp_cone hdet_MN (lift3 z₁) vz_raw
    have hγ_vz : dot3 γ vz_raw = 0 := by dsimp [γ]; rw [dot3_smul3_left, hp_vz, mul_zero]
    rw [hz₁_vz, hγ_vz, zero_div, zero_mul, add_zero] at hvz_dec
    have he1_z1 : dot3 (lift3 z₁) (coneE1 M N γ) = (1 / c1) * dot3 (lift3 z₁) vb := by
      rw [hvb_e1, dot3_smul3_right, ← mul_assoc, one_div_mul_cancel (ne_of_gt hc1), one_mul]
    have he2_z1 : dot3 (lift3 z₁) (coneE2 M N γ) = (1 / c2) * dot3 (lift3 z₁) va := by
      rw [hva_e2, dot3_smul3_right, ← mul_assoc, one_div_mul_cancel (ne_of_gt hc2), one_mul]
    rw [he1_z1, he2_z1] at hvz_dec
    have hd1 : 0 < dot3 M (coneE1 M N γ) := (coneE1_props hdet_MN).1
    have hd2 : 0 < dot3 N (coneE2 M N γ) := (coneE2_props hdet_MN).2.1
    have hM_vz_ne : dot3 M vz_raw ≠ 0 := by
      dsimp [M]; rw [dot3_smul3_left]; exact mul_ne_zero (sgnR_ne_zero sa) ha_vz_ne
    have hN_vz_ne : dot3 N vz_raw ≠ 0 := by
      dsimp [N]; rw [dot3_smul3_left]; exact mul_ne_zero (sgnR_ne_zero sb) hb_vz_ne
    by_contra hge
    have hgt : 0 < dot3 M vz_raw * dot3 N vz_raw :=
      lt_of_le_of_ne (le_of_not_gt hge) (mul_ne_zero hM_vz_ne hN_vz_ne).symm
    -- Multiply hvz_dec by dot3 M vz_raw * dot3 (lift3 z₁) vb: both terms become strictly positive!
    have hpos_k1 : 0 < 1 / c1 / dot3 M (coneE1 M N γ) := div_pos (one_div_pos.mpr hc1) hd1
    have hpos_k2 : 0 < 1 / c2 / dot3 N (coneE2 M N γ) := div_pos (one_div_pos.mpr hc2) hd2
    have hcomb : 0 = (1 / c1 / dot3 M (coneE1 M N γ)) * ((dot3 M vz_raw) ^ 2 * (dot3 (lift3 z₁) vb) ^ 2) +
        (1 / c2 / dot3 N (coneE2 M N γ)) * ((dot3 M vz_raw * dot3 N vz_raw) *
          (dot3 (lift3 z₁) va * dot3 (lift3 z₁) vb)) := by
      linear_combination (dot3 M vz_raw * dot3 (lift3 z₁) vb) * hvz_dec
    have hsqM : 0 < (dot3 M vz_raw) ^ 2 := sq_pos_of_ne_zero hM_vz_ne
    have hsqvb : 0 < (dot3 (lift3 z₁) vb) ^ 2 := sq_pos_of_ne_zero hz1_vb_ne
    have ht1_pos : 0 < (1 / c1 / dot3 M (coneE1 M N γ)) * ((dot3 M vz_raw) ^ 2 * (dot3 (lift3 z₁) vb) ^ 2) :=
      mul_pos hpos_k1 (mul_pos hsqM hsqvb)
    have ht2_pos : 0 < (1 / c2 / dot3 N (coneE2 M N γ)) * ((dot3 M vz_raw * dot3 N vz_raw) *
        (dot3 (lift3 z₁) va * dot3 (lift3 z₁) vb)) :=
      mul_pos hpos_k2 (mul_pos hgt hvavb_same)
    linarith
  -- Orient vz₁ for T₁ = (!sa, sb, sp) and vz₂ = smul3 (-1) vz₁ for T₂ = (sa, !sb, sp)!
  let vz₁ : Vec3 := if 0 < dot3 N vz_raw then vz_raw else smul3 (-1) vz_raw
  have hN_vz1 : 0 < dot3 N vz₁ := by
    dsimp [vz₁]
    by_cases h : 0 < dot3 N vz_raw
    · simp [h]
    · have hN_ne : dot3 N vz_raw ≠ 0 := fun h0 => by rw [h0, mul_zero] at hMN_opp; exact lt_irrefl 0 hMN_opp
      have hlt : dot3 N vz_raw < 0 := lt_of_le_of_ne (le_of_not_gt h) hN_ne
      simp only [h, ↓reduceIte, dot3_smul3_right]; linarith
  have hM_vz1 : dot3 M vz₁ < 0 := by
    dsimp [vz₁]
    by_cases h : 0 < dot3 N vz_raw
    · simp only [h, ↓reduceIte]; nlinarith
    · simp only [h, ↓reduceIte, dot3_smul3_right]
      have hN_ne : dot3 N vz_raw ≠ 0 := fun h0 => by rw [h0, mul_zero] at hMN_opp; exact lt_irrefl 0 hMN_opp
      have hlt : dot3 N vz_raw < 0 := lt_of_le_of_ne (le_of_not_gt h) hN_ne
      have : 0 < dot3 M vz_raw := by nlinarith
      linarith
  have hsgn_not : ∀ b0 : Bool, smul3 (sgnR (!b0)) = fun v => smul3 (-1) (smul3 (sgnR b0) v) := by
    intro b0; funext v; cases b0 <;> (ext <;> dsimp [sgnR, smul3] <;> ring)
  let α₁ := smul3 (sgnR (!sa)) (lift3 a)
  let β₁ := smul3 (sgnR sb) (lift3 b)
  have hα₁_eq : α₁ = smul3 (-1) M := by
    dsimp [α₁, M]; cases sa <;> (ext <;> dsimp [sgnR, smul3] <;> ring)
  have hdet_T1 : dot3 γ (cross3 α₁ β₁) ≠ 0 := by
    dsimp [γ, α₁, β₁]; rw [cross3_smul3_left, cross3_smul3_right, smul3_smul3, dot3_smul3_left, dot3_smul3_right]
    exact mul_ne_zero (sgnR_ne_zero sp) (mul_ne_zero (mul_ne_zero (sgnR_ne_zero (!sa)) (sgnR_ne_zero sb)) hp_ab_ne)
  have hα₁_vz1 : 0 < dot3 α₁ vz₁ := by rw [hα₁_eq, dot3_smul3_left]; linarith
  have hγ_vz1 : dot3 γ vz₁ = 0 := by
    dsimp [vz₁, γ]; split_ifs <;> simp [dot3_smul3_left, dot3_smul3_right, hp_vz]
  have hz1_vz1 : dot3 (lift3 z₁) vz₁ = 0 := by
    dsimp [vz₁]; split_ifs <;> simp [dot3_smul3_right, hz₁_vz]
  have hz2_vz1 : dot3 (lift3 z₂) vz₁ = 0 := by
    dsimp [vz₁]; split_ifs <;> simp [dot3_smul3_right, hz₂_vz]
  have hne_T1 : (conePairs s α₁ β₁ γ).Nonempty :=
    conePairs_nonempty_of_open_base has hbs hdet_T1 hz₁s hz₂s hz₁p hz₂p hz12_ne.symm
      hα₁_vz1 hN_vz1 hγ_vz1 hz1_vz1 hz2_vz1
  -- Prove hbase_meet for T₁ via base_opp_of_side23_nonneg (since e2 ~ va and e3 ~ xhat)!
  obtain ⟨c2_T1, hc2_T1, hva_e2_T1⟩ := eq_pos_smul_coneE2 hdet_T1
    (by rw [hα₁_eq, dot3_smul3_left]; dsimp [M, va]; rw [dot3_smul3_left, dot3_lift3_left_chartPt]; ring)
    hN_va (by dsimp [γ, va]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
  obtain ⟨c3_T1, hc3_T1, hxh_e3_T1⟩ := eq_pos_smul_coneE3 hdet_T1
    (by rw [hα₁_eq, dot3_smul3_left]; dsimp [M, xhat]; rw [dot3_smul3_left, dot3_lift3_left_chartPt]; ring)
    (by dsimp [β₁, xhat]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]) hγ_xh
  have hbase_T1 : ∀ c ∈ s, c ≠ p → ∀ x : Vec3, InConeSharp α₁ β₁ γ x → dot3 (lift3 c) x = 0 →
      dot3 (lift3 c) (coneE1 α₁ β₁ γ) * dot3 (lift3 c) (coneE2 α₁ β₁ γ) ≤ 0 := by
    intro c hcs _hcp x hx hcx
    refine base_opp_of_side23_nonneg hdet_T1 hx hcx ?_
    by_cases hca : c = a
    · subst hca
      have ha_e2 : dot3 (lift3 c) (coneE2 α₁ β₁ γ) = 0 := by
        have := (coneE2_props hdet_T1).1; dsimp [α₁] at this; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero (!sa))
      rw [ha_e2, zero_mul]
    · have hsa_c : 0 ≤ dot3 (lift3 c) va * dot3 (lift3 c) xhat := hside_a c hcs hca
      rw [hva_e2_T1, hxh_e3_T1, dot3_smul3_right, dot3_smul3_right] at hsa_c
      have hpos : 0 < c2_T1 * c3_T1 := mul_pos hc2_T1 hc3_T1
      have hring : (c2_T1 * dot3 (lift3 c) (coneE2 α₁ β₁ γ)) * (c3_T1 * dot3 (lift3 c) (coneE3 α₁ β₁ γ)) =
          (c2_T1 * c3_T1) * (dot3 (lift3 c) (coneE2 α₁ β₁ γ) * dot3 (lift3 c) (coneE3 α₁ β₁ γ)) := by ring
      rw [hring] at hsa_c
      exact nonneg_of_mul_nonneg_right hsa_c hpos
  obtain ⟨u₁, hu₁s, w₁, hw₁s, huw₁, hx1_in, hL1_ord, hL1_att⟩ :=
    lemma_5_6_cone hps hdet_T1 hne_T1 hbase_T1 (fun m hms hmp _ _ _ _ _ => hno_ord_p m hms hmp)
  -- Now T₂ = (sa, !sb, sp):
  let α₂ := smul3 (sgnR sa) (lift3 a)
  let β₂ := smul3 (sgnR (!sb)) (lift3 b)
  let vz₂ := smul3 (-1) vz₁
  have hβ₂_eq : β₂ = smul3 (-1) N := by
    dsimp [β₂, N]; cases sb <;> (ext <;> dsimp [sgnR, smul3] <;> ring)
  have hdet_T2 : dot3 γ (cross3 α₂ β₂) ≠ 0 := by
    dsimp [γ, α₂, β₂]; rw [cross3_smul3_left, cross3_smul3_right, smul3_smul3, dot3_smul3_left, dot3_smul3_right]
    exact mul_ne_zero (sgnR_ne_zero sp) (mul_ne_zero (mul_ne_zero (sgnR_ne_zero sa) (sgnR_ne_zero (!sb))) hp_ab_ne)
  have hα₂_vz2 : 0 < dot3 α₂ vz₂ := by dsimp [α₂, vz₂]; change 0 < dot3 M (smul3 (-1) vz₁); rw [dot3_smul3_right]; linarith
  have hβ₂_vz2 : 0 < dot3 β₂ vz₂ := by rw [hβ₂_eq, dot3_smul3_left]; dsimp [vz₂]; rw [dot3_smul3_right]; linarith
  have hγ_vz2 : dot3 γ vz₂ = 0 := by dsimp [vz₂]; rw [dot3_smul3_right, hγ_vz1, mul_zero]
  have hz1_vz2 : dot3 (lift3 z₁) vz₂ = 0 := by dsimp [vz₂]; rw [dot3_smul3_right, hz1_vz1, mul_zero]
  have hz2_vz2 : dot3 (lift3 z₂) vz₂ = 0 := by dsimp [vz₂]; rw [dot3_smul3_right, hz2_vz1, mul_zero]
  have hne_T2 : (conePairs s α₂ β₂ γ).Nonempty :=
    conePairs_nonempty_of_open_base has hbs hdet_T2 hz₁s hz₂s hz₁p hz₂p hz12_ne.symm
      hα₂_vz2 hβ₂_vz2 hγ_vz2 hz1_vz2 hz2_vz2
  obtain ⟨c1_T2, hc1_T2, hvb_e1_T2⟩ := eq_pos_smul_coneE1 hdet_T2 hM_vb
    (by rw [hβ₂_eq, dot3_smul3_left]; dsimp [N, vb]; rw [dot3_smul3_left, dot3_lift3_left_chartPt]; ring)
    (by dsimp [γ, vb]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
  obtain ⟨c3_T2, hc3_T2, hxh_e3_T2⟩ := eq_pos_smul_coneE3 hdet_T2
    (by dsimp [α₂, xhat]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero])
    (by rw [hβ₂_eq, dot3_smul3_left]; dsimp [N, xhat]; rw [dot3_smul3_left, dot3_lift3_right_chartPt]; ring) hγ_xh
  have hbase_T2 : ∀ c ∈ s, c ≠ p → ∀ x : Vec3, InConeSharp α₂ β₂ γ x → dot3 (lift3 c) x = 0 →
      dot3 (lift3 c) (coneE1 α₂ β₂ γ) * dot3 (lift3 c) (coneE2 α₂ β₂ γ) ≤ 0 := by
    intro c hcs _hcp x hx hcx
    refine base_opp_of_side13_nonneg hdet_T2 hx hcx ?_
    by_cases hcb : c = b
    · subst hcb
      have hb_e1 : dot3 (lift3 c) (coneE1 α₂ β₂ γ) = 0 := by
        have := (coneE1_props hdet_T2).2.1; dsimp [β₂] at this; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero (!sb))
      rw [hb_e1, zero_mul]
    · have hsb_c : 0 ≤ dot3 (lift3 c) vb * dot3 (lift3 c) xhat := hside_b c hcs hcb
      rw [hvb_e1_T2, hxh_e3_T2, dot3_smul3_right, dot3_smul3_right] at hsb_c
      have hpos : 0 < c1_T2 * c3_T2 := mul_pos hc1_T2 hc3_T2
      have hring : (c1_T2 * dot3 (lift3 c) (coneE1 α₂ β₂ γ)) * (c3_T2 * dot3 (lift3 c) (coneE3 α₂ β₂ γ)) =
          (c1_T2 * c3_T2) * (dot3 (lift3 c) (coneE1 α₂ β₂ γ) * dot3 (lift3 c) (coneE3 α₂ β₂ γ)) := by ring
      rw [hring] at hsb_c
      exact nonneg_of_mul_nonneg_right hsb_c hpos
  obtain ⟨u₂, hu₂s, w₂, hw₂s, huw₂, hx2_in, hL2_ord, hL2_att⟩ :=
    lemma_5_6_cone hps hdet_T2 hne_T2 hbase_T2 (fun m hms hmp _ _ _ _ _ => hno_ord_p m hms hmp)
  -- Prove {line[ℝ, a, b], line[ℝ, u₁, w₁], line[ℝ, u₂, w₂]} are 3 distinct elements of filter!
  let L0 := line[ℝ, a, b]
  let L1 := line[ℝ, u₁, w₁]
  let L2 := line[ℝ, u₂, w₂]
  have hγ_ab_ne : dot3 γ (cross3 (lift3 a) (lift3 b)) ≠ 0 := by
    dsimp [γ]; rw [dot3_smul3_left]; exact mul_ne_zero (sgnR_ne_zero sp) hp_ab_ne
  have h01_ne : L0 ≠ L1 := by
    intro heq
    have hv := orientPos_eq_of_ordinary_line_eq has hbs hab hu₁s hw₁s huw₁ hL0_ord hγ_ab_ne heq
    let v0 := orientPos (cross3 (lift3 a) (lift3 b)) γ
    obtain ⟨σ0, _, hv0⟩ := orientPos_eq_smul3 (cross3 (lift3 a) (lift3 b)) γ
    have hM0 : dot3 α₁ v0 = 0 := by
      dsimp [v0, α₁]; rw [hv0, dot3_smul3_left, dot3_smul3_right, dot3_cross3_self_left]; ring
    have hN0 : dot3 β₁ v0 = 0 := by
      dsimp [v0, β₁]; rw [hv0, dot3_smul3_left, dot3_smul3_right, dot3_cross3_self_right]; ring
    have hab1 := hx1_in.2.2.1
    change 0 < dot3 α₁ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) +
      dot3 β₁ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hab1
    rw [← hv] at hab1
    change 0 < dot3 α₁ v0 + dot3 β₁ v0 at hab1
    linarith
  have h02_ne : L0 ≠ L2 := by
    intro heq
    have hv := orientPos_eq_of_ordinary_line_eq has hbs hab hu₂s hw₂s huw₂ hL0_ord hγ_ab_ne heq
    let v0 := orientPos (cross3 (lift3 a) (lift3 b)) γ
    obtain ⟨σ0, _, hv0⟩ := orientPos_eq_smul3 (cross3 (lift3 a) (lift3 b)) γ
    have hM0 : dot3 α₂ v0 = 0 := by
      dsimp [v0, α₂]; rw [hv0, dot3_smul3_left, dot3_smul3_right, dot3_cross3_self_left]; ring
    have hN0 : dot3 β₂ v0 = 0 := by
      dsimp [v0, β₂]; rw [hv0, dot3_smul3_left, dot3_smul3_right, dot3_cross3_self_right]; ring
    have hab2 := hx2_in.2.2.1
    change 0 < dot3 α₂ (orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ) +
      dot3 β₂ (orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ) at hab2
    rw [← hv] at hab2
    change 0 < dot3 α₂ v0 + dot3 β₂ v0 at hab2
    linarith
  have h12_ne : L1 ≠ L2 := by
    intro heq
    have hγ1_ne : dot3 γ (cross3 (lift3 u₁) (lift3 w₁)) ≠ 0 := by
      intro h0
      have hpos := hx1_in.2.2.2
      obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 (cross3 (lift3 u₁) (lift3 w₁)) γ
      change 0 < dot3 γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hpos
      rw [hor, dot3_smul3_right, h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hv := orientPos_eq_of_ordinary_line_eq hu₁s hw₁s huw₁ hu₂s hw₂s huw₂ hL1_ord hγ1_ne heq
    let v1 := orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ
    let v2 := orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ
    have h1_α : 0 ≤ dot3 α₁ v1 := hx1_in.1
    have h1_β : 0 ≤ dot3 β₁ v1 := hx1_in.2.1
    have h1_sum : 0 < dot3 α₁ v1 + dot3 β₁ v1 := hx1_in.2.2.1
    have h2_α : 0 ≤ dot3 α₂ v1 := by have := hx2_in.1; dsimp only [γ] at hv ⊢; change 0 ≤ dot3 α₂ (orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (sgnR sp) (lift3 p))) at this; rwa [← hv] at this
    have h2_β : 0 ≤ dot3 β₂ v1 := by have := hx2_in.2.1; dsimp only [γ] at hv ⊢; change 0 ≤ dot3 β₂ (orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (sgnR sp) (lift3 p))) at this; rwa [← hv] at this
    have hanti_α : dot3 α₁ v1 = -dot3 α₂ v1 := by rw [hα₁_eq, dot3_smul3_left]; dsimp [α₂, M]; ring
    have hanti_β : dot3 β₂ v1 = -dot3 β₁ v1 := by rw [hβ₂_eq, dot3_smul3_left]; dsimp [β₁, N]; ring
    linarith
  have hsub : ({L0, L1, L2} : Finset (AffineSubspace ℝ ℝ²)) ⊆
      (ordinaryLines s).filter (fun L => IsLineAttached s p L) := by
    intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with hL0 | hL1 | hL2
    · rw [hL0]; exact Finset.mem_filter.mpr ⟨hL0_ord, hL0_att⟩
    · rw [hL1]; exact Finset.mem_filter.mpr ⟨hL1_ord, hL1_att⟩
    · rw [hL2]; exact Finset.mem_filter.mpr ⟨hL2_ord, hL2_att⟩
  have hcard3 : ({L0, L1, L2} : Finset (AffineSubspace ℝ ℝ²)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01_ne, h02_ne]), Finset.card_pair h12_ne]
  have hle := Finset.card_le_card hsub
  omega

end

/-! ### Upstream module `Erdos210/MainGlue.lean` -/

/-!
# Erdős Problem 210: Felsner Lemma 5.8 & Final Resolution of `lower_bound`, `parts.i`, `parts.ii`
-/

section

open _root_.EuclideanGeometry _root_.Filter _root_.Asymptotics
open scoped BigOperators Classical

/-! ### 1. Distinctness Helper Across Opposite `γ`-Hemispheres `(α, β, γ)` vs `(α, β, -γ)` -/

private lemma line_ne_of_opp_gamma {s : Finset ℝ²} {u₁ w₁ u₂ w₂ : ℝ²} {α β γ : Vec3}
    (hu₁ : u₁ ∈ s) (hw₁ : w₁ ∈ s) (huw₁ : u₁ ≠ w₁)
    (hu₂ : u₂ ∈ s) (hw₂ : w₂ ∈ s) (huw₂ : u₂ ≠ w₂)
    (hord₁ : line[ℝ, u₁, w₁] ∈ ordinaryLines s)
    (hx1 : InConeSharp α β γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ))
    (hx2 : InConeSharp α β (smul3 (-1) γ)
      (orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (-1) γ))) :
    line[ℝ, u₁, w₁] ≠ line[ℝ, u₂, w₂] := by
  intro heq
  have hγ1_ne : dot3 γ (cross3 (lift3 u₁) (lift3 w₁)) ≠ 0 := by
    intro h0
    have hpos := hx1.2.2.2
    obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 (cross3 (lift3 u₁) (lift3 w₁)) γ
    change 0 < dot3 γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hpos
    rw [hor, dot3_smul3_right, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hv := orientPos_eq_of_ordinary_line_eq hu₁ hw₁ huw₁ hu₂ hw₂ huw₂ hord₁ hγ1_ne heq
  -- Note orientPos v (-γ) = smul3 (-1) (orientPos v γ)!
  have hor_neg : orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (-1) γ) =
      smul3 (-1) (orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ) := by
    let v := cross3 (lift3 u₂) (lift3 w₂)
    have hv_ne : dot3 v γ ≠ 0 := by
      intro h0
      have hpos := hx1.2.2.2
      change 0 < dot3 γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hpos
      rw [hv] at hpos
      obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 v γ
      rw [hor, dot3_smul3_right, dot3_comm, h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    unfold orientPos
    rw [dot3_smul3_right]
    change (if 0 < -1 * dot3 v γ then v else smul3 (-1) v) =
      smul3 (-1) (if 0 < dot3 v γ then v else smul3 (-1) v)
    by_cases hp : 0 < dot3 v γ
    · have hn : ¬ (0 < -1 * dot3 v γ) := by linarith
      simp only [hp, hn, ↓reduceIte]
    · have hlt : dot3 v γ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hv_ne
      have hp' : 0 < -1 * dot3 v γ := by linarith
      simp only [hp, hp', ↓reduceIte]; ext <;> dsimp [smul3] <;> ring
  rcases hx2 with ⟨h2α, h2β, h2sum, _⟩
  rw [hor_neg, ← hv, dot3_smul3_right, dot3_smul3_right] at h2sum
  have h1sum := hx1.2.2.1
  linarith

/-! ### 2. Felsner Lemma 5.8 (`1` Ordinary Line Through `p` ⇒ `≥ 2` Attached Ordinary Lines) -/

theorem lemma_5_8_row {s : Finset ℝ²} {p : ℝ²}
    (hn : 3 ≤ s.card) (hps : p ∈ s)
    (hpencil : 3 ≤ (pencilLines s p).card)
    (hinc1 : ((ordinaryLines s).filter (fun L => p ∈ L)).card = 1) :
    2 ≤ ((ordinaryLines s).filter (fun L => IsLineAttached s p L)).card := by
  obtain ⟨L_ord, hL_ord_eq⟩ := Finset.card_eq_one.mp hinc1
  have hL_ord_mem : L_ord ∈ (ordinaryLines s).filter (fun L => p ∈ L) :=
    hL_ord_eq ▸ Finset.mem_singleton_self L_ord
  rcases Finset.mem_filter.mp hL_ord_mem with ⟨hL_ord_in, hp_in_Lord⟩
  -- Extract q₀ ∈ s \ {p} such that L_ord = line[ℝ, p, q₀] and s.filter (· ∈ L_ord) = {p, q₀}!
  have hL_ord' : L_ord ∈ (((s ×ˢ s).filter fun q => q.1 ≠ q.2).image fun q => line[ℝ, q.1, q.2]).filter
      fun L => (s.filter fun q => q ∈ L).card = 2 := by simpa [ordinaryLines] using hL_ord_in
  obtain ⟨⟨a₀, b₀⟩, _, hLab⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hL_ord').1
  have hcard2_Lord : (s.filter fun q => q ∈ L_ord).card = 2 := (Finset.mem_filter.mp hL_ord').2
  obtain ⟨u₀, w₀, huw₀, hfilt_Lord⟩ := Finset.card_eq_two.mp hcard2_Lord
  have hp_filt : p ∈ s.filter (fun q => q ∈ L_ord) := Finset.mem_filter.mpr ⟨hps, hp_in_Lord⟩
  rw [hfilt_Lord] at hp_filt
  have hex_q0 : ∃ q₀ ∈ s, q₀ ≠ p ∧ L_ord = line[ℝ, p, q₀] ∧
      s.filter (fun q => q ∈ line[ℝ, p, q₀]) = {p, q₀} := by
    rcases Finset.mem_insert.mp hp_filt with hp_u | hp_w
    · have hw_mem : w₀ ∈ s.filter (fun q => q ∈ L_ord) :=
        hfilt_Lord ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀)
      rcases Finset.mem_filter.mp hw_mem with ⟨hw₀s, hw₀L⟩
      have hwp : w₀ ≠ p := fun h => huw₀ (hp_u.symm.trans h.symm)
      have hLeq : line[ℝ, p, w₀] = L_ord := by
        rw [← hLab] at hp_in_Lord hw₀L ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp_in_Lord hw₀L hwp.symm
      refine ⟨w₀, hw₀s, hwp, hLeq.symm, ?_⟩
      rw [hLeq, hfilt_Lord, ← hp_u]
    · have hpw : p = w₀ := Finset.mem_singleton.mp hp_w
      have hu_mem : u₀ ∈ s.filter (fun q => q ∈ L_ord) :=
        hfilt_Lord ▸ Finset.mem_insert_self u₀ _
      rcases Finset.mem_filter.mp hu_mem with ⟨hu₀s, hu₀L⟩
      have hup : u₀ ≠ p := fun h => huw₀ (h.trans hpw)
      have hLeq : line[ℝ, p, u₀] = L_ord := by
        rw [← hLab] at hp_in_Lord hu₀L ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp_in_Lord hu₀L hup.symm
      refine ⟨u₀, hu₀s, hup, hLeq.symm, ?_⟩
      rw [hLeq, hfilt_Lord, ← hpw]
      ext x; simp [or_comm]
  obtain ⟨q₀, hq₀s, hq₀p, hLord_def, hfilt_pq0⟩ := hex_q0
  have hLord_ord : line[ℝ, p, q₀] ∈ ordinaryLines s := hLord_def ▸ hL_ord_in
  have hnonord_other : ∀ m ∈ s, m ≠ p → line[ℝ, p, m] ≠ line[ℝ, p, q₀] →
      line[ℝ, p, m] ∉ ordinaryLines s := by
    intro m _ _ hne_L hord_m
    have hm_in : line[ℝ, p, m] ∈ (ordinaryLines s).filter (fun L => p ∈ L) :=
      Finset.mem_filter.mpr ⟨hord_m, left_mem_affineSpan_pair ℝ p m⟩
    rw [hL_ord_eq, Finset.mem_singleton, hLord_def] at hm_in
    exact hne_L hm_in
  have hk_not_pq0 : ∀ k ∈ s, k ≠ p → k ≠ q₀ →
      dot3 (lift3 p) (cross3 (lift3 q₀) (lift3 k)) ≠ 0 := by
    intro k hks hkp hkq0 h0
    have hcr : dot3 (lift3 k) (cross3 (lift3 p) (lift3 q₀)) = 0 := by
      dsimp [dot3, cross3] at h0 ⊢; linarith
    have hk_on : k ∈ line[ℝ, p, q₀] := (mem_line_iff_dot3_cross3_eq_zero hq₀p.symm).mpr hcr
    have hk_in : k ∈ ({p, q₀} : Finset ℝ²) := hfilt_pq0 ▸ Finset.mem_filter.mpr ⟨hks, hk_on⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
    rcases hk_in with hk1 | hk2
    · exact hkp hk1
    · exact hkq0 hk2
  -- Choose generic W and minimize |dot3 (lift3 p) (chartPt W q₀ k)| over k ∈ (s.erase p).erase q₀!
  obtain ⟨W, hW⟩ := exists_generic_W s
  let remK : Finset ℝ² := (s.erase p).erase q₀
  have hrem_ne : remK.Nonempty := by
    apply Finset.card_pos.mp
    have hq0_er : q₀ ∈ s.erase p := Finset.mem_erase.mpr ⟨hq₀p, hq₀s⟩
    rw [Finset.card_erase_of_mem hq0_er, Finset.card_erase_of_mem hps]
    omega
  obtain ⟨k₀, hk₀_mem, hmin_k⟩ :=
    Finset.exists_min_image remK (fun k => |dot3 (lift3 p) (chartPt W q₀ k)|) hrem_ne
  have hk₀q₀ : k₀ ≠ q₀ := (Finset.mem_erase.mp hk₀_mem).1
  have hk₀p : k₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀_mem).2).1
  have hk₀s : k₀ ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀_mem).2).2
  have hp_q0k0_ne : dot3 (lift3 p) (cross3 (lift3 q₀) (lift3 k₀)) ≠ 0 :=
    hk_not_pq0 k₀ hk₀s hk₀p hk₀q₀
  let rv := chartPt W q₀ k₀
  let pv := chartPt W q₀ p
  let qv := chartPt W k₀ p
  have hW_rv : dot3 W rv = 1 := dot3_W_chartPt (hW q₀ hq₀s k₀ hk₀s hk₀q₀.symm)
  have hW_pv : dot3 W pv = 1 := dot3_W_chartPt (hW q₀ hq₀s p hps hq₀p)
  have hW_qv : dot3 W qv = 1 := dot3_W_chartPt (hW k₀ hk₀s p hps hk₀p)
  have hp_rv_ne : dot3 (lift3 p) rv ≠ 0 := by
    dsimp [rv, chartPt]; rw [dot3_smul3_right]
    exact mul_ne_zero (one_div_ne_zero (hW q₀ hq₀s k₀ hk₀s hk₀q₀.symm)) hp_q0k0_ne
  -- Key minimality property of (pv, rv): no c ∈ s \ {p, q₀} vanishes on (1 - s0) pv + s0 rv (0 < s0 < 1)!
  have hno_pv_rv : ∀ (c : ℝ²) (s0 : ℝ), c ∈ s → c ≠ p → c ≠ q₀ →
      0 < s0 → s0 < 1 → dot3 (lift3 c) (linComb3 (1 - s0) pv s0 rv) = 0 → False := by
    intro c s0 hcs hcp hcq0 hs0 hs1 hc0
    let x' := linComb3 (1 - s0) pv s0 rv
    have hWx' : dot3 W x' = 1 := by dsimp [x']; rw [dot3_linComb3_right, hW_pv, hW_rv]; ring
    have hq0_x' : dot3 (lift3 q₀) x' = 0 := by
      dsimp [x']; rw [dot3_linComb3_right, dot3_lift3_left_chartPt, dot3_lift3_left_chartPt]; ring
    have hx'_eq : x' = chartPt W q₀ c :=
      eq_chartPt_of_ortho hcq0.symm (hW q₀ hq₀s c hcs hcq0.symm) hWx' hq0_x' hc0
    have hpx' : dot3 (lift3 p) x' = s0 * dot3 (lift3 p) rv := by
      dsimp [x']; rw [dot3_linComb3_right, dot3_lift3_right_chartPt]; ring
    have hc_mem : c ∈ remK := Finset.mem_erase.mpr ⟨hcq0, Finset.mem_erase.mpr ⟨hcp, hcs⟩⟩
    have hle : |dot3 (lift3 p) rv| ≤ |dot3 (lift3 p) (chartPt W q₀ c)| := hmin_k c hc_mem
    rw [← hx'_eq, hpx', abs_mul, abs_of_pos hs0] at hle
    have hp_pos : 0 < |dot3 (lift3 p) rv| := abs_pos.mpr hp_rv_ne
    nlinarith
  have hside_pv_rv : ∀ c ∈ s, c ≠ q₀ → 0 ≤ dot3 (lift3 c) pv * dot3 (lift3 c) rv := by
    intro c hcs hcq0
    by_cases hcp : c = p
    · subst hcp; rw [dot3_lift3_right_chartPt, zero_mul]
    · by_contra hneg
      have hlt : dot3 (lift3 c) pv * dot3 (lift3 c) rv < 0 := lt_of_not_ge hneg
      have hc_pv : dot3 (lift3 c) pv ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlt; exact lt_irrefl 0 hlt
      have hc_rv : dot3 (lift3 c) rv ≠ 0 := fun h0 => by rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
      let A0 := |dot3 (lift3 c) rv|
      let B0 := |dot3 (lift3 c) pv|
      have hA0 : 0 < A0 := abs_pos.mpr hc_rv
      have hB0 : 0 < B0 := abs_pos.mpr hc_pv
      let s0 := B0 / (A0 + B0)
      have hs0 : 0 < s0 := div_pos hB0 (by linarith)
      have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1s0 : 1 - s0 = A0 / (A0 + B0) := by
        dsimp [s0]; have hne : A0 + B0 ≠ 0 := ne_of_gt (by linarith)
        rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
      have hc0 : dot3 (lift3 c) (linComb3 (1 - s0) pv s0 rv) = 0 := by
        rw [dot3_linComb3_right, h1s0]; dsimp [s0, A0, B0]
        rcases lt_trichotomy (dot3 (lift3 c) pv) 0 with hn | hz | hp
        · have hp' : 0 < dot3 (lift3 c) rv := by nlinarith
          rw [abs_of_pos hp', abs_of_neg hn]; ring
        · exact (hc_pv hz).elim
        · have hn' : dot3 (lift3 c) rv < 0 := by nlinarith
          rw [abs_of_neg hn', abs_of_pos hp]; ring
      exact hno_pv_rv c s0 hcs hcp hcq0 hs0 hs1 hc0
  -- Orient γ, M, N:
  have hq0_qv_ne : dot3 (lift3 q₀) qv ≠ 0 := by
    dsimp [qv, chartPt]; rw [dot3_smul3_right]
    have : dot3 (lift3 q₀) (cross3 (lift3 k₀) (lift3 p)) = dot3 (lift3 p) (cross3 (lift3 q₀) (lift3 k₀)) := by
      dsimp [dot3, cross3]; ring
    rw [this]; exact mul_ne_zero (one_div_ne_zero (hW k₀ hk₀s p hps hk₀p)) hp_q0k0_ne
  have hk0_pv_ne : dot3 (lift3 k₀) pv ≠ 0 := by
    dsimp [pv, chartPt]; rw [dot3_smul3_right]
    have : dot3 (lift3 k₀) (cross3 (lift3 q₀) (lift3 p)) = -dot3 (lift3 p) (cross3 (lift3 q₀) (lift3 k₀)) := by
      dsimp [dot3, cross3]; ring
    rw [this]; exact mul_ne_zero (one_div_ne_zero (hW q₀ hq₀s p hps hq₀p)) (neg_ne_zero.mpr hp_q0k0_ne)
  let sp : Bool := decide (0 < dot3 (lift3 p) rv)
  let sq₀ : Bool := decide (0 < dot3 (lift3 q₀) qv)
  let sk₀ : Bool := decide (0 < dot3 (lift3 k₀) pv)
  let γ := smul3 (sgnR sp) (lift3 p)
  let M := smul3 (sgnR sq₀) (lift3 q₀)
  let N := smul3 (sgnR sk₀) (lift3 k₀)
  have hγ_rv : 0 < dot3 γ rv := by
    dsimp [γ, sp]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 p) rv
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 p) rv < 0 := lt_of_le_of_ne (le_of_not_gt h) hp_rv_ne
      linarith
  have hM_qv : 0 < dot3 M qv := by
    dsimp [M, sq₀]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 q₀) qv
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 q₀) qv < 0 := lt_of_le_of_ne (le_of_not_gt h) hq0_qv_ne
      linarith
  have hN_pv : 0 < dot3 N pv := by
    dsimp [N, sk₀]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 k₀) pv
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 k₀) pv < 0 := lt_of_le_of_ne (le_of_not_gt h) hk0_pv_ne
      linarith
  -- Reusable helper: for any sign sm : Bool, α_m := smul3 (sgnR sm) (lift3 q₀) has open base
  -- free of ordinary lines through p!
  have hopen_nonord_sm : ∀ (sm sp' : Bool) (m : ℝ²) (vm : Vec3),
      m ∈ s → m ≠ p →
      0 < dot3 (smul3 (sgnR sm) (lift3 q₀)) vm →
      0 < dot3 N vm →
      dot3 (smul3 (sgnR sp') (lift3 p)) vm = 0 →
      dot3 (lift3 m) vm = 0 →
      line[ℝ, p, m] ∉ ordinaryLines s := by
    intro sm sp' m vm hms hmp hαm _hβm hγm hmv
    refine hnonord_other m hms hmp ?_
    intro hLeq
    have hm_in : m ∈ ({p, q₀} : Finset ℝ²) :=
      hfilt_pq0 ▸ Finset.mem_filter.mpr ⟨hms, hLeq ▸ right_mem_affineSpan_pair ℝ p m⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
    rcases hm_in with hm1 | hm2
    · exact hmp hm1
    · rw [← hm2, dot3_smul3_left, hmv, mul_zero] at hαm
      exact lt_irrefl 0 hαm
  -- Reusable helper: for sm : Bool, cone (smul3 (sgnR sm) (lift3 q₀), N, γ) satisfies hbase_meet
  -- via base_opp_of_side23_nonneg (since pv and rv span e2 and e3)!
  have hdet_sm : ∀ (sm sp' : Bool),
      dot3 (smul3 (sgnR sp') (lift3 p))
        (cross3 (smul3 (sgnR sm) (lift3 q₀)) N) ≠ 0 := by
    intro sm sp'; dsimp [N]
    rw [cross3_smul3_left, cross3_smul3_right, smul3_smul3, dot3_smul3_left, dot3_smul3_right]
    exact mul_ne_zero (sgnR_ne_zero sp')
      (mul_ne_zero (mul_ne_zero (sgnR_ne_zero sm) (sgnR_ne_zero sk₀)) hp_q0k0_ne)
  have hbase_side23_sm : ∀ (sm : Bool), ∀ c ∈ s, c ≠ p → ∀ x : Vec3,
      InConeSharp (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp) (lift3 p)) x →
      dot3 (lift3 c) x = 0 →
      dot3 (lift3 c) (coneE1 (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp) (lift3 p))) *
        dot3 (lift3 c) (coneE2 (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp) (lift3 p))) ≤ 0 := by
    intro sm c hcs _hcp x hx hcx
    let α_m := smul3 (sgnR sm) (lift3 q₀)
    have hd : dot3 γ (cross3 α_m N) ≠ 0 := hdet_sm sm sp
    obtain ⟨c2, hc2, hpv_e2⟩ := eq_pos_smul_coneE2 hd
      (by dsimp [α_m, pv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero]) hN_pv
      (by dsimp [γ, pv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
    obtain ⟨c3, hc3, hrv_e3⟩ := eq_pos_smul_coneE3 hd
      (by dsimp [α_m, rv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero])
      (by dsimp [N, rv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]) hγ_rv
    refine base_opp_of_side23_nonneg hd hx hcx ?_
    by_cases hcq : c = q₀
    · subst hcq
      have h0 : dot3 (lift3 c) (coneE2 α_m N γ) = 0 := by
        have := (coneE2_props hd).1; dsimp [α_m] at this; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sm)
      rw [h0, zero_mul]
    · have hpvrv : 0 ≤ dot3 (lift3 c) pv * dot3 (lift3 c) rv := hside_pv_rv c hcs hcq
      rw [hpv_e2, hrv_e3, dot3_smul3_right, dot3_smul3_right] at hpvrv
      have hpos : 0 < c2 * c3 := mul_pos hc2 hc3
      have hring : (c2 * dot3 (lift3 c) (coneE2 α_m N γ)) * (c3 * dot3 (lift3 c) (coneE3 α_m N γ)) =
          (c2 * c3) * (dot3 (lift3 c) (coneE2 α_m N γ) * dot3 (lift3 c) (coneE3 α_m N γ)) := by ring
      rw [hring] at hpvrv
      exact nonneg_of_mul_nonneg_right hpvrv hpos
  -- Reusable helper: NO ordinary pair (u, w) can have dot3 (lift3 q₀) v = 0, 0 < dot3 N v, 0 < dot3 γ v!
  have hnot_on_pv_rv : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → line[ℝ, u, w] ∈ ordinaryLines s →
      let v := orientPos (cross3 (lift3 u) (lift3 w)) γ
      dot3 (lift3 q₀) v = 0 → 0 < dot3 N v → 0 < dot3 γ v → False := by
    intro u hus w hws huw hord_uw v hq0_v hN_v hγ_v
    have hd : dot3 γ (cross3 M N) ≠ 0 := hdet_sm sq₀ sp
    obtain ⟨c2, hc2, hpv_e2⟩ := eq_pos_smul_coneE2 hd
      (by dsimp [M, pv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero]) hN_pv
      (by dsimp [γ, pv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
    obtain ⟨c3, hc3, hrv_e3⟩ := eq_pos_smul_coneE3 hd
      (by dsimp [M, rv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero])
      (by dsimp [N, rv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]) hγ_rv
    have hM_v : dot3 M v = 0 := by dsimp [M]; rw [dot3_smul3_left, hq0_v, mul_zero]
    have hv_dec := vec3_decomp_cone hd v
    rw [hM_v, zero_div] at hv_dec
    let a2 := (dot3 N v / dot3 N (coneE2 M N γ)) * (1 / c2)
    let a3 := (dot3 γ v / dot3 γ (coneE3 M N γ)) * (1 / c3)
    have ha2 : 0 < a2 := mul_pos (div_pos hN_v (coneE2_props hd).2.1) (one_div_pos.mpr hc2)
    have ha3 : 0 < a3 := mul_pos (div_pos hγ_v (coneE3_props hd).2.2) (one_div_pos.mpr hc3)
    have hv_lin : v = linComb3 a2 pv a3 rv := by
      have hc2_ne : c2 ≠ 0 := ne_of_gt hc2
      have hc3_ne : c3 ≠ 0 := ne_of_gt hc3
      conv_lhs => rw [hv_dec]
      conv_rhs => rw [hpv_e2, hrv_e3]
      ext <;> dsimp [linComb3, smul3, a2, a3] <;> field_simp [hc2_ne, hc3_ne] <;> ring
    -- Pick endpoint c ∈ {u, w} with c ≠ q₀!
    have hex_c : ∃ c ∈ s, c ≠ q₀ ∧ dot3 (lift3 c) v = 0 := by
      obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 (cross3 (lift3 u) (lift3 w)) γ
      by_cases huq : u = q₀
      · refine ⟨w, hws, fun hwq => huw (huq.trans hwq.symm), ?_⟩
        dsimp [v]; rw [hor, dot3_smul3_right, dot3_cross3_self_right, mul_zero]
      · refine ⟨u, hus, huq, ?_⟩
        dsimp [v]; rw [hor, dot3_smul3_right, dot3_cross3_self_left, mul_zero]
    obtain ⟨c, hcs, hcq0, hcv0⟩ := hex_c
    have hcp : c ≠ p := by
      intro h; subst h
      dsimp [γ] at hγ_v; rw [dot3_smul3_left, hcv0, mul_zero] at hγ_v
      exact lt_irrefl 0 hγ_v
    let s0 := a3 / (a2 + a3)
    have hs0 : 0 < s0 := div_pos ha3 (by linarith)
    have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1s0 : 1 - s0 = a2 / (a2 + a3) := by
      dsimp [s0]; have hne : a2 + a3 ≠ 0 := ne_of_gt (by linarith)
      rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
    have hc_seg : dot3 (lift3 c) (linComb3 (1 - s0) pv s0 rv) = 0 := by
      have hv_sc : linComb3 (1 - s0) pv s0 rv = smul3 (1 / (a2 + a3)) v := by
        rw [hv_lin, h1s0]; dsimp [s0]
        ext <;> dsimp [linComb3, smul3] <;> ring
      rw [hv_sc, dot3_smul3_right, hcv0, mul_zero]
    exact hno_pv_rv c s0 hcs hcp hcq0 hs0 hs1 hc_seg
  -- Check third pencil lines in I1 (dot3 M * dot3 N > 0) vs I2 (dot3 M * dot3 N < 0):
  let P1 : Prop := ∃ z ∈ s, z ≠ p ∧ line[ℝ, p, z] ≠ line[ℝ, p, q₀] ∧
    line[ℝ, p, z] ≠ line[ℝ, p, k₀] ∧ 0 < dot3 M (chartPt W z p) * dot3 N (chartPt W z p)
  let P2 : Prop := ∃ z ∈ s, z ≠ p ∧ line[ℝ, p, z] ≠ line[ℝ, p, q₀] ∧
    line[ℝ, p, z] ≠ line[ℝ, p, k₀] ∧ dot3 M (chartPt W z p) * dot3 N (chartPt W z p) < 0
  have hP1_or_P2 : P1 ∨ P2 := by
    obtain ⟨z, hzs, hzp, hzq0, hzk0⟩ := exists_third_pencil_point (a := q₀) (b := k₀) hpencil
    have hMz_ne : dot3 M (chartPt W z p) ≠ 0 := by
      intro h0; dsimp [M] at h0; rw [dot3_smul3_left] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_left (sgnR_ne_zero sq₀)
      rw [chartPt_comm] at h1; unfold chartPt at h1; rw [dot3_smul3_right] at h1
      have hcr := (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero (hW p hps z hzs hzp.symm))
      exact hzq0 (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p z) ((mem_line_iff_dot3_cross3_eq_zero hzp.symm).mpr hcr) hq₀p.symm).symm
    have hNz_ne : dot3 N (chartPt W z p) ≠ 0 := by
      intro h0; dsimp [N] at h0; rw [dot3_smul3_left] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_left (sgnR_ne_zero sk₀)
      rw [chartPt_comm] at h1; unfold chartPt at h1; rw [dot3_smul3_right] at h1
      have hcr := (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero (hW p hps z hzs hzp.symm))
      exact hzk0 (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p z) ((mem_line_iff_dot3_cross3_eq_zero hzp.symm).mpr hcr) hk₀p.symm).symm
    rcases lt_trichotomy (dot3 M (chartPt W z p) * dot3 N (chartPt W z p)) 0 with hlt | heq0 | hgt
    · exact Or.inr ⟨z, hzs, hzp, hzq0, hzk0, hlt⟩
    · exact (mul_ne_zero hMz_ne hNz_ne heq0).elim
    · exact Or.inl ⟨z, hzs, hzp, hzq0, hzk0, hgt⟩
  -- Helper: given (sm, sp') and z witnessing open base of (smul3 (sgnR sm) (lift3 q₀), N, smul3 (sgnR sp') (lift3 p)),
  -- conePairs is nonempty!
  have hne_from_P : ∀ (sm sp' : Bool) (z : ℝ²),
      z ∈ s → z ≠ p → line[ℝ, p, z] ≠ line[ℝ, p, q₀] →
      0 < dot3 (smul3 (sgnR sm) (lift3 q₀)) (chartPt W z p) * dot3 N (chartPt W z p) →
      (conePairs s (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp') (lift3 p))).Nonempty := by
    intro sm sp' z hzs hzp hzq0 hprod_pos
    obtain ⟨z₂, hz₂s, hz₂p, hz12, hz₂_cr⟩ :=
      exists_third_on_nonordinary hps hzs hzp (hnonord_other z hzs hzp hzq0)
    let vz0 := chartPt W z p
    let vz : Vec3 := if 0 < dot3 N vz0 then vz0 else smul3 (-1) vz0
    have hN_vz : 0 < dot3 N vz := by
      dsimp [vz]
      by_cases h : 0 < dot3 N vz0
      · simp [h]
      · have hN0 : dot3 N vz0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
        have hlt : dot3 N vz0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hN0
        simp only [h, ↓reduceIte, dot3_smul3_right]; linarith
    have hα_vz : 0 < dot3 (smul3 (sgnR sm) (lift3 q₀)) vz := by
      dsimp [vz]
      by_cases h : 0 < dot3 N vz0
      · simp only [h, ↓reduceIte]; nlinarith
      · have hN0 : dot3 N vz0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
        have hlt : dot3 N vz0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hN0
        have hαn : dot3 (smul3 (sgnR sm) (lift3 q₀)) vz0 < 0 := by nlinarith
        simp only [h, ↓reduceIte, dot3_smul3_right]; linarith
    have hγ_vz : dot3 (smul3 (sgnR sp') (lift3 p)) vz = 0 := by
      dsimp [vz, vz0]; split_ifs <;> simp [dot3_smul3_left, dot3_smul3_right, dot3_lift3_right_chartPt]
    have hz1_vz : dot3 (lift3 z) vz = 0 := by
      dsimp [vz, vz0]; split_ifs <;> simp [dot3_smul3_right, dot3_lift3_left_chartPt]
    have hz2_vz : dot3 (lift3 z₂) vz = 0 := by
      have hz2_0 : dot3 (lift3 z₂) vz0 = 0 := by
        dsimp [vz0]; rw [chartPt_comm]; unfold chartPt; rw [dot3_smul3_right, hz₂_cr, mul_zero]
      dsimp [vz]; split_ifs <;> simp [dot3_smul3_right, hz2_0]
    exact conePairs_nonempty_of_open_base hq₀s hk₀s (hdet_sm sm sp') hzs hz₂s hzp hz₂p hz12.symm
      hα_vz hN_vz hγ_vz hz1_vz hz2_vz
  -- Helper: when NO z has dot3 α_m (chartPt W z p) * dot3 N (chartPt W z p) < 0, ANY cone (α_m, N, γ')
  -- automatically satisfies hbase_meet!
  have hbase_from_no_opp : ∀ (sm sp' : Bool),
      (∀ z ∈ s, z ≠ p → line[ℝ, p, z] ≠ line[ℝ, p, q₀] → line[ℝ, p, z] ≠ line[ℝ, p, k₀] →
        0 ≤ dot3 (smul3 (sgnR sm) (lift3 q₀)) (chartPt W z p) * dot3 N (chartPt W z p)) →
      ∀ c ∈ s, c ≠ p → ∀ x : Vec3,
        InConeSharp (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp') (lift3 p)) x →
        dot3 (lift3 c) x = 0 →
        dot3 (lift3 c) (coneE1 (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp') (lift3 p))) *
          dot3 (lift3 c) (coneE2 (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp') (lift3 p))) ≤ 0 := by
    intro sm sp' hno_opp c hcs hcp _x _hx _hcx
    let α_m := smul3 (sgnR sm) (lift3 q₀)
    let γ' := smul3 (sgnR sp') (lift3 p)
    have hd := hdet_sm sm sp'
    by_cases hcq0L : line[ℝ, p, c] = line[ℝ, p, q₀]
    · have hc_in : c ∈ ({p, q₀} : Finset ℝ²) :=
        hfilt_pq0 ▸ Finset.mem_filter.mpr ⟨hcs, hcq0L ▸ right_mem_affineSpan_pair ℝ p c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
      rcases hc_in with hc1 | hc2
      · exact (hcp hc1).elim
      · subst hc2
        have h0 : dot3 (lift3 c) (coneE2 α_m N γ') = 0 := by
          have := (coneE2_props hd).1; rw [dot3_smul3_left] at this
          exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sm)
        rw [h0, mul_zero]
    · by_cases hck0L : line[ℝ, p, c] = line[ℝ, p, k₀]
      · -- c lies on line[ℝ, p, k₀], so dot3 (lift3 c) qv = 0, and e1 is proportional to qv!
        have hc_qv : dot3 (lift3 c) qv = 0 := by
          have hc_on : c ∈ line[ℝ, p, k₀] := hck0L ▸ right_mem_affineSpan_pair ℝ p c
          have hcr := (mem_line_iff_dot3_cross3_eq_zero hk₀p.symm).mp hc_on
          dsimp [qv]; rw [chartPt_comm]; unfold chartPt; rw [dot3_smul3_right, hcr, mul_zero]
        have hqv_N : dot3 N qv = 0 := by
          dsimp [N, qv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero]
        have hqv_g : dot3 γ' qv = 0 := by
          dsimp [γ', qv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]
        have he1_g : dot3 γ' (coneE1 α_m N γ') = 0 := (coneE1_props hd).2.2
        have he1_N : dot3 N (coneE1 α_m N γ') = 0 := (coneE1_props hd).2.1
        have hNG_ne : cross3 N γ' ≠ ⟨0, 0, 0⟩ := by
          intro h0
          have hg_ne : γ' ≠ ⟨0, 0, 0⟩ := fun hg => by
            have := congrArg Vec3.z hg; dsimp [γ', smul3, lift3] at this
            exact sgnR_ne_zero sp' (by linarith)
          have heq := eq_smul3_of_cross3_eq_zero h0 hg_ne
          have hpvN : dot3 N pv = (dot3 N γ' / dot3 γ' γ') * dot3 γ' pv := by
            (conv_lhs => rw [heq]); rw [dot3_smul3_left]
          have hgpv : dot3 γ' pv = 0 := by
            dsimp [γ', pv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]
          rw [hgpv, mul_zero] at hpvN; linarith
        have hcr_eq : cross3 (coneE1 α_m N γ') qv = ⟨0, 0, 0⟩ :=
          cross3_eq_zero_of_ortho_pair (by rw [dot3_comm]; exact he1_N)
            (by rw [dot3_comm]; exact he1_g)
            (by rw [dot3_comm]; exact hqv_N)
            (by rw [dot3_comm]; exact hqv_g) hNG_ne
        have hqv_ne : qv ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hW_qv; simp [dot3] at hW_qv
        have he1_eq := eq_smul3_of_cross3_eq_zero hcr_eq hqv_ne
        rw [he1_eq, dot3_smul3_right, hc_qv, mul_zero, zero_mul]
      · -- Generic pencil line: hno_opp gives 0 ≤ dot3 α_m vc * dot3 N vc!
        have hge := hno_opp c hcs hcp hcq0L hck0L
        let vc := chartPt W c p
        have hc_vc : dot3 (lift3 c) vc = 0 := dot3_lift3_left_chartPt W c p
        have hg_vc : dot3 γ' vc = 0 := by
          dsimp [γ', vc]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]
        have hdec : dot3 (lift3 c) vc =
            (dot3 α_m vc / dot3 α_m (coneE1 α_m N γ')) * dot3 (lift3 c) (coneE1 α_m N γ') +
            (dot3 N vc / dot3 N (coneE2 α_m N γ')) * dot3 (lift3 c) (coneE2 α_m N γ') +
            (dot3 γ' vc / dot3 γ' (coneE3 α_m N γ')) * dot3 (lift3 c) (coneE3 α_m N γ') :=
          dot3_decomp_cone hd (lift3 c) vc
        rw [hc_vc, hg_vc, zero_div, zero_mul, add_zero] at hdec
        have hα_vc_ne : dot3 α_m vc ≠ 0 := by
          intro h0; dsimp [α_m] at h0; rw [dot3_smul3_left] at h0
          have h1 := (mul_eq_zero.mp h0).resolve_left (sgnR_ne_zero sm)
          dsimp [vc] at h1; rw [chartPt_comm] at h1; unfold chartPt at h1; rw [dot3_smul3_right] at h1
          have hcr := (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero (hW p hps c hcs hcp.symm))
          exact hcq0L (affineSpan_pair_eq_of_mem_of_mem_of_ne
            (left_mem_affineSpan_pair ℝ p c) ((mem_line_iff_dot3_cross3_eq_zero hcp.symm).mpr hcr) hq₀p.symm).symm
        have hN_vc_ne : dot3 N vc ≠ 0 := by
          intro h0; dsimp [N] at h0; rw [dot3_smul3_left] at h0
          have h1 := (mul_eq_zero.mp h0).resolve_left (sgnR_ne_zero sk₀)
          dsimp [vc] at h1; rw [chartPt_comm] at h1; unfold chartPt at h1; rw [dot3_smul3_right] at h1
          have hcr := (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero (hW p hps c hcs hcp.symm))
          exact hck0L (affineSpan_pair_eq_of_mem_of_mem_of_ne
            (left_mem_affineSpan_pair ℝ p c) ((mem_line_iff_dot3_cross3_eq_zero hcp.symm).mpr hcr) hk₀p.symm).symm
        have hpos_prod : 0 < dot3 α_m vc * dot3 N vc :=
          lt_of_le_of_ne hge (mul_ne_zero hα_vc_ne hN_vc_ne).symm
        have hd1 : 0 < dot3 α_m (coneE1 α_m N γ') := (coneE1_props hd).1
        have hd2 : 0 < dot3 N (coneE2 α_m N γ') := (coneE2_props hd).2.1
        by_cases hm1 : dot3 (lift3 c) (coneE1 α_m N γ') = 0
        · rw [hm1, zero_mul]
        · have hrel : (dot3 α_m vc * dot3 N vc / dot3 N (coneE2 α_m N γ')) *
              (dot3 (lift3 c) (coneE1 α_m N γ') * dot3 (lift3 c) (coneE2 α_m N γ')) =
              -((dot3 α_m vc) ^ 2 / dot3 α_m (coneE1 α_m N γ')) * (dot3 (lift3 c) (coneE1 α_m N γ')) ^ 2 := by
            linear_combination (dot3 α_m vc * dot3 (lift3 c) (coneE1 α_m N γ')) * hdec.symm
          have hk_pos : 0 < dot3 α_m vc * dot3 N vc / dot3 N (coneE2 α_m N γ') := div_pos hpos_prod hd2
          have hrhs_neg : -((dot3 α_m vc) ^ 2 / dot3 α_m (coneE1 α_m N γ')) *
              (dot3 (lift3 c) (coneE1 α_m N γ')) ^ 2 < 0 := by
            have : 0 < ((dot3 α_m vc) ^ 2 / dot3 α_m (coneE1 α_m N γ')) *
                (dot3 (lift3 c) (coneE1 α_m N γ')) ^ 2 :=
              mul_pos (div_pos (sq_pos_of_ne_zero hα_vc_ne) hd1) (sq_pos_of_ne_zero hm1)
            linarith
          nlinarith
  have hneg_sm : ∀ (b0 : Bool) (v : Vec3),
      smul3 (sgnR (!b0)) v = smul3 (-1) (smul3 (sgnR b0) v) := by
    intro b0 v; cases b0 <;> (ext <;> dsimp [sgnR, smul3] <;> ring)
  -- Split into the 3 cases (P1 ∧ P2), (P1 ∧ ¬P2), (¬P1 ∧ P2)!
  by_cases hP1 : P1
  · obtain ⟨z₁, hz₁s, hz₁p, hz₁q0, _hz₁k0, hz₁_pos⟩ := hP1
    obtain ⟨u₁, hu₁s, w₁, hw₁s, huw₁, hx1_in, hL1_ord, hL1_att⟩ :=
      lemma_5_6_cone hps (hdet_sm sq₀ sp)
        (hne_from_P sq₀ sp z₁ hz₁s hz₁p hz₁q0 hz₁_pos)
        (hbase_side23_sm sq₀)
        (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm sq₀ sp m vm hms hmp h1 h2 h3 h4)
    by_cases hP2 : P2
    · -- Case A: BOTH I1 and I2 contain further pencil lines => T1 = (sq₀, sk₀, sp) & T2 = (!sq₀, sk₀, sp)
      obtain ⟨z₂, hz₂s, hz₂p, hz₂q0, _hz₂k0, hz₂_neg⟩ := hP2
      have hz₂_pos' : 0 < dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) (chartPt W z₂ p) * dot3 N (chartPt W z₂ p) := by
        rw [hneg_sm sq₀, dot3_smul3_left]; dsimp [M] at hz₂_neg; linarith
      obtain ⟨u₂, hu₂s, w₂, hw₂s, huw₂, hx2_in, hL2_ord, hL2_att⟩ :=
        lemma_5_6_cone hps (hdet_sm (!sq₀) sp)
          (hne_from_P (!sq₀) sp z₂ hz₂s hz₂p hz₂q0 hz₂_pos')
          (hbase_side23_sm (!sq₀))
          (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm (!sq₀) sp m vm hms hmp h1 h2 h3 h4)
      have h12_ne : line[ℝ, u₁, w₁] ≠ line[ℝ, u₂, w₂] := by
        intro heq
        have hγ1_ne : dot3 γ (cross3 (lift3 u₁) (lift3 w₁)) ≠ 0 := by
          intro h0; have hpos := hx1_in.2.2.2
          obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 (cross3 (lift3 u₁) (lift3 w₁)) γ
          change 0 < dot3 γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hpos
          rw [hor, dot3_smul3_right, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
        have hv := orientPos_eq_of_ordinary_line_eq hu₁s hw₁s huw₁ hu₂s hw₂s huw₂ hL1_ord hγ1_ne heq
        let v1 := orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ
        have h1_α : 0 ≤ dot3 M v1 := hx1_in.1
        have h2_α : 0 ≤ dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) v1 := by
          have := hx2_in.1; dsimp only [γ, v1] at hv ⊢
          change 0 ≤ dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) (orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (sgnR sp) (lift3 p))) at this
          rwa [← hv] at this
        rw [hneg_sm sq₀, dot3_smul3_left] at h2_α
        have hM_v1_0 : dot3 M v1 = 0 := by dsimp only [M] at h1_α ⊢; linarith
        have hq0_v1_0 : dot3 (lift3 q₀) v1 = 0 := by
          dsimp [M] at hM_v1_0; rw [dot3_smul3_left] at hM_v1_0
          exact (mul_eq_zero.mp hM_v1_0).resolve_left (sgnR_ne_zero sq₀)
        have hN_v1_pos : 0 < dot3 N v1 := by have := hx1_in.2.2.1; change 0 < dot3 M v1 + dot3 N v1 at this; linarith
        exact hnot_on_pv_rv u₁ hu₁s w₁ hw₁s huw₁ hL1_ord hq0_v1_0 hN_v1_pos hx1_in.2.2.2
      have hsub : ({line[ℝ, u₁, w₁], line[ℝ, u₂, w₂]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
          (ordinaryLines s).filter (fun L => IsLineAttached s p L) := by
        intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with hL1 | hL2
        · rw [hL1]; exact Finset.mem_filter.mpr ⟨hL1_ord, hL1_att⟩
        · rw [hL2]; exact Finset.mem_filter.mpr ⟨hL2_ord, hL2_att⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair h12_ne] at hle; exact hle
    · -- Case B: P1 ∧ ¬P2 => T1 = (sq₀, sk₀, sp) & T3 = (sq₀, sk₀, !sp)
      have hno_opp1 : ∀ z ∈ s, z ≠ p → line[ℝ, p, z] ≠ line[ℝ, p, q₀] →
          line[ℝ, p, z] ≠ line[ℝ, p, k₀] → 0 ≤ dot3 M (chartPt W z p) * dot3 N (chartPt W z p) := by
        intro z hzs hzp h1 h2
        by_contra hneg
        exact hP2 ⟨z, hzs, hzp, h1, h2, lt_of_not_ge hneg⟩
      obtain ⟨u₃, hu₃s, w₃, hw₃s, huw₃, hx3_in, hL3_ord, hL3_att⟩ :=
        lemma_5_6_cone hps (hdet_sm sq₀ (!sp))
          (hne_from_P sq₀ (!sp) z₁ hz₁s hz₁p hz₁q0 hz₁_pos)
          (hbase_from_no_opp sq₀ (!sp) hno_opp1)
          (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm sq₀ (!sp) m vm hms hmp h1 h2 h3 h4)
      have hx3_in' : InConeSharp M N (smul3 (-1) γ)
          (orientPos (cross3 (lift3 u₃) (lift3 w₃)) (smul3 (-1) γ)) := by
        have hg_eq : smul3 (sgnR (!sp)) (lift3 p) = smul3 (-1) γ := hneg_sm sp (lift3 p)
        simpa [M, hg_eq] using hx3_in
      have h13_ne : line[ℝ, u₁, w₁] ≠ line[ℝ, u₃, w₃] :=
        line_ne_of_opp_gamma hu₁s hw₁s huw₁ hu₃s hw₃s huw₃ hL1_ord hx1_in hx3_in'
      have hsub : ({line[ℝ, u₁, w₁], line[ℝ, u₃, w₃]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
          (ordinaryLines s).filter (fun L => IsLineAttached s p L) := by
        intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with hL1 | hL3
        · rw [hL1]; exact Finset.mem_filter.mpr ⟨hL1_ord, hL1_att⟩
        · rw [hL3]; exact Finset.mem_filter.mpr ⟨hL3_ord, hL3_att⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair h13_ne] at hle; exact hle
  · -- Case C: ¬P1 ∧ P2 => T2 = (!sq₀, sk₀, sp) & T4 = (!sq₀, sk₀, !sp)
    have hP2 : P2 := hP1_or_P2.resolve_left hP1
    obtain ⟨z₂, hz₂s, hz₂p, hz₂q0, _hz₂k0, hz₂_neg⟩ := hP2
    have hz₂_pos' : 0 < dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) (chartPt W z₂ p) * dot3 N (chartPt W z₂ p) := by
      rw [hneg_sm sq₀, dot3_smul3_left]; dsimp [M] at hz₂_neg; linarith
    have hno_opp2 : ∀ z ∈ s, z ≠ p → line[ℝ, p, z] ≠ line[ℝ, p, q₀] →
        line[ℝ, p, z] ≠ line[ℝ, p, k₀] →
        0 ≤ dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) (chartPt W z p) * dot3 N (chartPt W z p) := by
      intro z hzs hzp h1 h2
      by_contra hneg
      have hlt := lt_of_not_ge hneg
      rw [hneg_sm sq₀, dot3_smul3_left] at hlt
      exact hP1 ⟨z, hzs, hzp, h1, h2, by dsimp [M]; linarith⟩
    obtain ⟨u₂, hu₂s, w₂, hw₂s, huw₂, hx2_in, hL2_ord, hL2_att⟩ :=
      lemma_5_6_cone hps (hdet_sm (!sq₀) sp)
        (hne_from_P (!sq₀) sp z₂ hz₂s hz₂p hz₂q0 hz₂_pos')
        (hbase_side23_sm (!sq₀))
        (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm (!sq₀) sp m vm hms hmp h1 h2 h3 h4)
    obtain ⟨u₄, hu₄s, w₄, hw₄s, huw₄, hx4_in, hL4_ord, hL4_att⟩ :=
      lemma_5_6_cone hps (hdet_sm (!sq₀) (!sp))
        (hne_from_P (!sq₀) (!sp) z₂ hz₂s hz₂p hz₂q0 hz₂_pos')
        (hbase_from_no_opp (!sq₀) (!sp) hno_opp2)
        (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm (!sq₀) (!sp) m vm hms hmp h1 h2 h3 h4)
    have hx4_in' : InConeSharp (smul3 (sgnR (!sq₀)) (lift3 q₀)) N (smul3 (-1) γ)
        (orientPos (cross3 (lift3 u₄) (lift3 w₄)) (smul3 (-1) γ)) := by
      have hg_eq : smul3 (sgnR (!sp)) (lift3 p) = smul3 (-1) γ := hneg_sm sp (lift3 p)
      simpa [hg_eq] using hx4_in
    have h24_ne : line[ℝ, u₂, w₂] ≠ line[ℝ, u₄, w₄] :=
      line_ne_of_opp_gamma hu₂s hw₂s huw₂ hu₄s hw₄s huw₄ hL2_ord hx2_in hx4_in'
    have hsub : ({line[ℝ, u₂, w₂], line[ℝ, u₄, w₄]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
        (ordinaryLines s).filter (fun L => IsLineAttached s p L) := by
      intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with hL2 | hL4
      · rw [hL2]; exact Finset.mem_filter.mpr ⟨hL2_ord, hL2_att⟩
      · rw [hL4]; exact Finset.mem_filter.mpr ⟨hL4_ord, hL4_att⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair h24_ne] at hle; exact hle

/-! ### 3. Unconditional Kelly–Moser `3n/7` Theorem & All Three `Challenge.lean` Targets -/

private lemma card_ge_three_of_not_collinear {s : Finset ℝ²} (hncol : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 ≤ s.card := by
  classical
  by_contra hlt
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0] at hncol
    exact hncol (by simpa using collinear_empty ℝ ℝ²)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact hncol (by simpa using collinear_singleton ℝ a)
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
    exact hncol (by simpa using collinear_pair ℝ a b)

/-- **Kelly and Moser (1958, Theorem 5.9 in Felsner):**
For every finite noncollinear set `s ⊆ ℝ²`, `3 * s.card ≤ 7 * (ordinaryLines s).card`. -/
theorem kelly_moser_point_set (s : Finset ℝ²) (hncol : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 * s.card ≤ 7 * (ordinaryLines s).card := by
  have hn : 3 ≤ s.card := card_ge_three_of_not_collinear hncol
  rcases pencil_dichotomy hn hncol with ⟨p, hps, u, hu_er, v, hv_er, hne_L, hcov⟩ | hpencil3
  · rcases Finset.mem_erase.mp hu_er with ⟨hup, hus⟩
    rcases Finset.mem_erase.mp hv_er with ⟨hvp, hvs⟩
    have hA_ne : ((s.erase p).filter (fun z => z ∈ line[ℝ, p, u])).Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨hu_er, right_mem_affineSpan_pair ℝ p u⟩⟩
    have hB_ne : ((s.erase p).filter (fun z => z ∈ line[ℝ, p, v])).Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨hv_er, right_mem_affineSpan_pair ℝ p v⟩⟩
    exact kelly_moser_of_two_lines_through_point hn hps hup.symm hvp.symm hne_L hcov hA_ne hB_ne
  · refine kelly_moser_double_count s (IsLineAttached s)
      (fun L hL => line_attached_le_four s L hL) (fun p hps => ?_)
    let inc := ((ordinaryLines s).filter (fun L => p ∈ L)).card
    let att := ((ordinaryLines s).filter (fun L => IsLineAttached s p L)).card
    change 6 ≤ 3 * inc + 2 * att
    by_cases hinc0 : inc = 0
    · have hatt3 : 3 ≤ att := lemma_5_7_row hps hncol (hpencil3 p hps) hinc0
      omega
    · by_cases hinc1 : inc = 1
      · have hatt2 : 2 ≤ att := lemma_5_8_row hn hps (hpencil3 p hps) hinc1
        omega
      · omega

private lemma exists_noncollinear_card {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : Finset ℝ², s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) := by
  classical
  let axis : Finset ℝ² := (Finset.range (n - 1)).image (fun k : ℕ => pt2 (k : ℝ) 0)
  let S : Finset ℝ² := insert (pt2 0 1) axis
  have haxis_inj : Function.Injective (fun k : ℕ => pt2 (k : ℝ) 0) := by
    intro a b h; exact Nat.cast_injective (congrArg (fun v : ℝ² => v 0) h)
  have hapex_not : pt2 0 1 ∉ axis := by
    intro hm; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    have h1 := congrArg (fun v : ℝ² => v 1) hk; simp at h1
  have hcard : S.card = n := by
    rw [Finset.card_insert_of_notMem hapex_not, Finset.card_image_of_injective _ haxis_inj,
        Finset.card_range]
    omega
  refine ⟨S, hcard, ?_⟩
  have hp0 : pt2 0 0 ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
  have hp1 : pt2 1 0 ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩)
  have hq : pt2 0 1 ∈ S := Finset.mem_insert_self _ _
  intro hcol
  rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp0)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t1, ht1⟩ := hv (pt2 1 0) (Finset.mem_coe.mpr hp1)
  obtain ⟨tq, htq⟩ := hv (pt2 0 1) (Finset.mem_coe.mpr hq)
  have ht1_0 : t1 * v 0 = 1 := by simpa using congrArg (fun w : ℝ² => w 0) ht1.symm
  have ht1_1 : t1 * v 1 = 0 := by simpa using congrArg (fun w : ℝ² => w 1) ht1.symm
  have htq_1 : tq * v 1 = 1 := by simpa using congrArg (fun w : ℝ² => w 1) htq.symm
  have ht1_ne : t1 ≠ 0 := fun h => by rw [h, zero_mul] at ht1_0; norm_num at ht1_0
  have hv1 : v 1 = 0 := (mul_eq_zero.mp ht1_1).resolve_left ht1_ne
  rw [hv1, mul_zero] at htq_1; norm_num at htq_1

/-- Proof of `erdos_210.lower_bound`: `∀ n ≥ 3, 3 * n ≤ 7 * f n`. -/
theorem lower_bound_proof : ∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n := by
  intro n hn
  obtain ⟨s₀, hs₀_card, hs₀_ncol⟩ := exists_noncollinear_card hn
  have hmem : f n ∈ {m : ℕ | ∃ s : Finset ℝ²,
      s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m} :=
    Nat.sInf_mem ⟨(ordinaryLines s₀).card, s₀, hs₀_card, hs₀_ncol, rfl⟩
  obtain ⟨s, hs_card, hs_ncol, hord_eq⟩ := hmem
  have hkm := kelly_moser_point_set s hs_ncol
  rw [hs_card, hord_eq] at hkm
  exact hkm

/-- Proof of `erdos_210.parts.i`: `Tendsto f atTop atTop`. -/
theorem parts_i_proof : Tendsto f atTop atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [eventually_ge_atTop (max 3 (7 * m))] with n hn
  have hb := lower_bound_proof n ((le_max_left _ _).trans hn)
  have hm := (le_max_right _ _).trans hn
  omega

/-- Proof of `erdos_210.parts.ii`: `(fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ))`. -/
theorem parts_ii_proof : (fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 7 ?_⟩
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hu : (f n : ℝ) ≤ (n : ℝ) := by exact_mod_cast near_pencil_upper_bound n hn
    simpa using hu
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hb := lower_bound_proof n hn
    have hb' : n ≤ 7 * f n := by omega
    have hr : (n : ℝ) ≤ 7 * (f n : ℝ) := by exact_mod_cast hb'
    simpa using hr

/-! ### 4. Sharp Witness `f 7 = 3` (`erdos_210.variants.seven`) -/

end

/-! ### Upstream module `Solution.lean` -/

open scoped Asymptotics in
/-- Erdős Problem 210: the least number `f n` of ordinary lines of `n` non-collinear points tends to
infinity, is at least `3 n / 7` for `n ≥ 3`, and is of order `n`. -/
theorem erdos_210 :
    Filter.Tendsto f Filter.atTop Filter.atTop ∧ (∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n) ∧
      (fun n : ℕ => (f n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ)) :=
  ⟨parts_i_proof, lower_bound_proof,
    parts_ii_proof⟩

#print axioms erdos_210
-- 'Erdos210.erdos_210' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos210
