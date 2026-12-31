import Mathlib

namespace Erdos956

/-
# Erdős Problem 956

If $C,D\subseteq \mathbb{R}^2$ then the distance between $C$ and $D$ is defined by
\[\delta(C,D)=\inf \{ \| c-d\| : c\in C,\ d\in D\}.\]
Let $h(n)$ be the maximal number of unit distances between disjoint convex translates. That is, the
maximal $m$ such that there is a compact convex set $C\subset \mathbb{R}^2$ and a set $X$ of size
$n$ such that all $(C+x)_{x\in X}$ are disjoint and there are $m$ pairs $x_1,x_2\in X$ such that
\[\delta(C+x_1,C+x_2)=1.\]
Prove that there exists a constant $c>0$ such that $h(n)>n^{1+c}$ for all large $n$.

This is **true**. `erdos_956` proves that such a constant $c > 0$ exists, using an explicit
parabolic construction of the kind announced by Valtr and detailed by Chojecki.

Formalised by Linmiao Xu in `linrock/math-proofs` (`erdos-956/Solution.lean`); the 7 modules forming
its import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. Upstream states the final theorem as `True ↔ …`; here `erdos_956` states the right-hand
side directly. No mathematical content is changed.

Declarations that `erdos_956` does not depend on have been removed.
-/
/-! ### Upstream module `Geometry956.lean` -/

/-!
# Signed parabolic cap geometry for Erdős #956

Constructs the centrally symmetric convex polygon `D = conv {±p(t) : t ∈ T}`
from supporting hyperplanes to the parabola `γ(t) = (t, 1 + η - t^2 / 2)` and
proves exact unit point-to-body distance (`D_unit_distance_signed`), coordinate
box containment (`D_abs_box_signed`), compactness, convexity, central symmetry,
and nonempty interior for any finite parameter set `T ⊆ [-W, W]`.
-/

namespace Geometry

open scoped InnerProductSpace
open scoped Pointwise

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

def q (t : ℝ) (z : Plane) : ℝ := t * z 0 + z 1

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := by
  simp [point]

@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := by
  simp [point]

noncomputable def gamma (η t : ℝ) : Plane := point t (1 + η - t ^ 2 / 2)

noncomputable def normal (t : ℝ) : Plane := point (t / Real.sqrt (1 + t ^ 2))
  (1 / Real.sqrt (1 + t ^ 2))

noncomputable def p (η t : ℝ) : Plane := gamma η t - normal t

noncomputable def generators (η : ℝ) (T : Finset ℝ) : Set Plane :=
  (p η '' (T : Set ℝ)) ∪ ((fun s : ℝ => -p η s) '' (T : Set ℝ))

noncomputable def D (η : ℝ) (T : Finset ℝ) : Set Plane := convexHull ℝ (generators η T)

theorem sqrt_rad_sq (t : ℝ) :
    (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem sqrt_rad_nonneg (t : ℝ) :
    0 ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _

theorem sqrt_rad_ge_one (t : ℝ) :
    1 ≤ Real.sqrt (1 + t ^ 2) := by
  have hsq := sqrt_rad_sq t
  have hn := sqrt_rad_nonneg t
  nlinarith [sq_nonneg t]

theorem sqrt_rad_pos (t : ℝ) :
    0 < Real.sqrt (1 + t ^ 2) := lt_of_lt_of_le (by norm_num) (sqrt_rad_ge_one t)

@[simp] theorem gamma_zero (η t : ℝ) : (gamma η t) 0 = t := by simp [gamma]

@[simp] theorem gamma_one (η t : ℝ) : (gamma η t) 1 = 1 + η - t ^ 2 / 2 := by
  simp [gamma]

@[simp] theorem normal_zero (t : ℝ) :
    (normal t) 0 = t / Real.sqrt (1 + t ^ 2) := by simp [normal]

@[simp] theorem normal_one (t : ℝ) :
    (normal t) 1 = 1 / Real.sqrt (1 + t ^ 2) := by simp [normal]

@[simp] theorem p_zero (η t : ℝ) :
    (p η t) 0 = t - t / Real.sqrt (1 + t ^ 2) := by
  simp [p]

@[simp] theorem p_one (η t : ℝ) :
    (p η t) 1 = 1 + η - t ^ 2 / 2 - 1 / Real.sqrt (1 + t ^ 2) := by
  simp [p]

theorem gamma_sub_p (η t : ℝ) : gamma η t - p η t = normal t := by
  simp [p]

theorem normal_dot_self (t : ℝ) : dot (normal t) (normal t) = 1 := by
  have hr := sqrt_rad_sq t
  have hp := sqrt_rad_pos t
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt hp
  simp only [dot, normal_zero, normal_one]
  field_simp
  nlinarith [hr]

theorem sqrt_rad_le_one_add_half_sq (t : ℝ) :
    Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
  have hr := sqrt_rad_sq t
  have hpos := sqrt_rad_nonneg t
  nlinarith [sq_nonneg (t ^ 2 / 2)]

theorem reciprocal_error_identity (t : ℝ) :
    1 - 1 / Real.sqrt (1 + t ^ 2) =
      t ^ 2 / (Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2) + 1)) := by
  have hr := sqrt_rad_sq t
  have hne := ne_of_gt (sqrt_rad_pos t)
  field_simp
  nlinarith [hr]

theorem reciprocal_error_nonneg (t : ℝ) :
    0 ≤ 1 - 1 / Real.sqrt (1 + t ^ 2) := by
  rw [reciprocal_error_identity]
  positivity

theorem reciprocal_error_le_half_sq (t : ℝ) :
    1 - 1 / Real.sqrt (1 + t ^ 2) ≤ t ^ 2 / 2 := by
  let r := Real.sqrt (1 + t ^ 2)
  have hr : 1 ≤ r := sqrt_rad_ge_one t
  have hden : 2 ≤ r * (r + 1) := by nlinarith
  have hdenpos : 0 < r * (r + 1) := by positivity
  rw [reciprocal_error_identity]
  change t ^ 2 / (r * (r + 1)) ≤ t ^ 2 / 2
  apply (div_le_iff₀ hdenpos).2
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hden)]

theorem reciprocal_error_ge_half_sq_sub_quartic (t : ℝ) (ht : t ^ 2 ≤ 1) :
    t ^ 2 / 2 - t ^ 4 / 2 ≤ 1 - 1 / Real.sqrt (1 + t ^ 2) := by
  let r := Real.sqrt (1 + t ^ 2)
  let u := t ^ 2
  have hu0 : 0 ≤ u := sq_nonneg t
  have hu1 : u ≤ 1 := ht
  have hr : r ^ 2 = 1 + u := sqrt_rad_sq t
  have hr1 : 1 ≤ r := sqrt_rad_ge_one t
  have hrmax : r ≤ 1 + u / 2 := sqrt_rad_le_one_add_half_sq t
  have hdenpos : 0 < r * (r + 1) := by positivity
  have haux : (1 - u) * (r - 1 - u / 2) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hden : (1 - u) * (r * (r + 1)) ≤ 2 := by
    nlinarith [sq_nonneg u, haux]
  rw [reciprocal_error_identity]
  have hpow : t ^ 4 = u ^ 2 := by dsimp [u]; ring
  rw [hpow]
  change u / 2 - u ^ 2 / 2 ≤ u / (r * (r + 1))
  apply (le_div_iff₀ hdenpos).2
  nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hden)]

/-- Signed horizontal coordinate bound for `s ∈ [-W, W]`. -/
theorem p_x_signed_bounds (η W s : ℝ) (hW0 : 0 ≤ W)
    (hs_low : -W ≤ s) (hs_high : s ≤ W) :
    -W ^ 3 / 2 ≤ (p η s) 0 ∧ (p η s) 0 ≤ W ^ 3 / 2 := by
  rw [p_zero]
  have hδ0 := reciprocal_error_nonneg s
  have hδ1 := reciprocal_error_le_half_sq s
  have hs2 : s ^ 2 ≤ W ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ W - s) (by linarith : 0 ≤ W + s)]
  have hδW : 1 - 1 / Real.sqrt (1 + s ^ 2) ≤ W ^ 2 / 2 := by linarith
  have hfactor : s - s / Real.sqrt (1 + s ^ 2) =
      s * (1 - 1 / Real.sqrt (1 + s ^ 2)) := by ring
  rw [hfactor]
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ s + W) hδ0,
      mul_nonneg hW0 (sub_nonneg.mpr hδW)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ W - s) hδ0,
      mul_nonneg hW0 (sub_nonneg.mpr hδW)]

theorem mul_p_x_nonneg (η t : ℝ) : 0 ≤ t * (p η t) 0 := by
  rw [p_zero]
  have hδ := reciprocal_error_nonneg t
  have hfactor : t * (t - t / Real.sqrt (1 + t ^ 2)) =
      t ^ 2 * (1 - 1 / Real.sqrt (1 + t ^ 2)) := by ring
  rw [hfactor]
  exact mul_nonneg (sq_nonneg t) hδ

theorem p_y_le_eta (η s : ℝ) : (p η s) 1 ≤ η := by
  rw [p_one]
  have hδ := reciprocal_error_le_half_sq s
  linarith

theorem p_y_ge_eta_sub_quartic (η s : ℝ) (hs : s ^ 2 ≤ 1) :
    η - s ^ 4 / 2 ≤ (p η s) 1 := by
  rw [p_one]
  have hδ := reciprocal_error_ge_half_sq_sub_quartic s hs
  linarith

theorem p_y_ge_half_eta_signed (W s : ℝ) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hs_low : -W ≤ s) (hs_high : s ≤ W) :
    W ^ 4 / 2 ≤ (p (W ^ 4) s) 1 := by
  have hs2 : s ^ 2 ≤ W ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ W - s) (by linarith : 0 ≤ W + s)]
  have hW2 : W ^ 2 ≤ 1 := by nlinarith
  have hs_sq : s ^ 2 ≤ 1 := le_trans hs2 hW2
  have hs4 : s ^ 4 ≤ W ^ 4 := by
    have h2 : (s ^ 2) ^ 2 ≤ (W ^ 2) ^ 2 := by
      nlinarith [sq_nonneg s, sq_nonneg W,
        mul_nonneg (by linarith : 0 ≤ W ^ 2 - s ^ 2) (by positivity : 0 ≤ W ^ 2 + s ^ 2)]
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (W ^ 2) ^ 2 := h2
      _ = W ^ 4 := by ring
  have hp := p_y_ge_eta_sub_quartic (W ^ 4) s hs_sq
  linarith

theorem p_y_nonneg_signed (W s : ℝ) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hs_low : -W ≤ s) (hs_high : s ≤ W) :
    0 ≤ (p (W ^ 4) s) 1 := by
  have h := p_y_ge_half_eta_signed W s hW0 hW1 hs_low hs_high
  have hW4 : 0 ≤ W ^ 4 := by positivity
  linarith

theorem radical_gap_identity (s t : ℝ) :
    (Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) - (1 + s * t)) *
      (Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) + (1 + s * t)) =
      (s - t) ^ 2 := by
  have hs := sqrt_rad_sq s
  have ht := sqrt_rad_sq t
  calc
    _ = (Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2)) ^ 2 -
          (1 + s * t) ^ 2 := by ring
    _ = (1 + s ^ 2) * (1 + t ^ 2) - (1 + s * t) ^ 2 := by
      rw [mul_pow, hs, ht]
    _ = (s - t) ^ 2 := by ring

theorem radical_sum_identity (s t : ℝ) :
    (Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) - (1 - s * t)) *
      (Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) + (1 - s * t)) =
      (s + t) ^ 2 := by
  have hs := sqrt_rad_sq s
  have ht := sqrt_rad_sq t
  calc
    _ = (Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2)) ^ 2 -
          (1 - s * t) ^ 2 := by ring
    _ = (1 + s ^ 2) * (1 + t ^ 2) - (1 - s * t) ^ 2 := by
      rw [mul_pow, hs, ht]
    _ = (s + t) ^ 2 := by ring

/-- For ALL real `s, t` (including opposite signs!), `rs * rt + 1 + s * t ≥ 2`,
which yields `0 ≤ rs * rt - (1 + s * t)` and `2 * (rs * rt - (1 + s * t)) ≤ (s - t)^2`. -/
theorem radical_gap_nonneg_bound_signed (s t : ℝ) :
    0 ≤ Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) - (1 + s * t) ∧
    2 * (Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) - (1 + s * t)) ≤
      (s - t) ^ 2 := by
  let rs := Real.sqrt (1 + s ^ 2)
  let rt := Real.sqrt (1 + t ^ 2)
  let A := rs * rt
  let B := 1 + s * t
  let C := 1 - s * t
  let Δ := (s - t) ^ 2
  have hrs : 1 ≤ rs := sqrt_rad_ge_one s
  have hrt : 1 ≤ rt := sqrt_rad_ge_one t
  have hA : 1 ≤ A := by nlinarith
  have hsum_id : (A - C) * (A + C) = (s + t) ^ 2 := radical_sum_identity s t
  have hAC : 0 ≤ A - C := by nlinarith [sq_nonneg (s + t)]
  have hsum : 2 ≤ A + B := by
    have hBC : B + C = 2 := by dsimp [B, C]; ring
    linarith
  have hΔ : 0 ≤ Δ := sq_nonneg (s - t)
  have hidentity : (A - B) * (A + B) = Δ := radical_gap_identity s t
  have hgap : 0 ≤ A - B := by nlinarith
  constructor
  · exact hgap
  · nlinarith [mul_nonneg hgap (sub_nonneg.mpr hsum)]

theorem q_p_sub_p_nonneg_signed (η s t : ℝ) :
    0 ≤ q t (p η t - p η s) := by
  let rs := Real.sqrt (1 + s ^ 2)
  let rt := Real.sqrt (1 + t ^ 2)
  let A := rs * rt
  let B := 1 + s * t
  let Δ := (s - t) ^ 2
  have hrs : 1 ≤ rs := sqrt_rad_ge_one s
  have hrsp : 0 < rs := sqrt_rad_pos s
  have hrtp : 0 < rt := sqrt_rad_pos t
  have hgap := (radical_gap_nonneg_bound_signed s t).1
  have hbound := (radical_gap_nonneg_bound_signed s t).2
  have hmul : 0 ≤ rs * (Δ - 2 * (A - B)) := by
    exact mul_nonneg (by linarith) (by linarith)
  have hmul2 : 0 ≤ (rs - 1) * (A - B) := by
    exact mul_nonneg (by linarith) (by linarith)
  have hmain : 2 * (A - B) ≤ rs * Δ := by nlinarith
  have hq : q t (p η t - p η s) = Δ / 2 - (A - B) / rs := by
    have hrt_sq : rt ^ 2 = 1 + t ^ 2 := sqrt_rad_sq t
    have hrt_div : (1 + t ^ 2) / rt = rt := by
      apply (div_eq_iff (ne_of_gt hrtp)).2
      nlinarith [hrt_sq]
    have hA_div : A / rs = rt := by
      change (rs * rt) / rs = rt
      field_simp
    calc
      q t (p η t - p η s) = Δ / 2 - (1 + t ^ 2) / rt + B / rs := by
        simp only [q, PiLp.sub_apply, p_zero, p_one]
        dsimp [Δ, B]
        ring
      _ = Δ / 2 - rt + B / rs := by rw [hrt_div]
      _ = Δ / 2 - (A - B) / rs := by rw [sub_div, hA_div]; ring
  rw [hq]
  have hnum : 0 ≤ rs * Δ - 2 * (A - B) := by linarith
  have hrewrite : Δ / 2 - (A - B) / rs =
      (rs * Δ - 2 * (A - B)) / (2 * rs) := by field_simp
  rw [hrewrite]
  exact div_nonneg hnum (by positivity)

@[simp] theorem q_add (t : ℝ) (x y : Plane) : q t (x + y) = q t x + q t y := by
  simp only [q, PiLp.add_apply]
  ring

@[simp] theorem q_sub (t : ℝ) (x y : Plane) : q t (x - y) = q t x - q t y := by
  simp only [q, PiLp.sub_apply]
  ring

@[simp] theorem q_neg (t : ℝ) (x : Plane) : q t (-x) = -q t x := by
  simp only [q, PiLp.neg_apply]
  ring

/-- Signed negative-generator support inequality for `s, t ∈ [-W, W]`. -/
theorem q_p_add_p_nonneg_signed (W s t : ℝ) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hs_low : -W ≤ s) (hs_high : s ≤ W)
    (ht_low : -W ≤ t) (ht_high : t ≤ W) :
    0 ≤ q t (p (W ^ 4) t + p (W ^ 4) s) := by
  have htx : 0 ≤ t * (p (W ^ 4) t) 0 := mul_p_x_nonneg (W ^ 4) t
  have hty : 0 ≤ (p (W ^ 4) t) 1 :=
    p_y_nonneg_signed W t hW0 hW1 ht_low ht_high
  have hsx := p_x_signed_bounds (W ^ 4) W s hW0 hs_low hs_high
  have hsy := p_y_ge_half_eta_signed W s hW0 hW1 hs_low hs_high
  have hts_prod : -W ^ 4 / 2 ≤ t * (p (W ^ 4) s) 0 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ W + t) (by linarith [hsx.1] : 0 ≤ W ^ 3 / 2 + (p (W ^ 4) s) 0),
      mul_nonneg (by linarith : 0 ≤ W - t) (by linarith [hsx.2] : 0 ≤ W ^ 3 / 2 - (p (W ^ 4) s) 0)]
  rw [q_add]
  simp only [q]
  linarith

theorem generators_support_signed (W : ℝ) (T : Finset ℝ)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hT : ∀ s ∈ T, -W ≤ s ∧ s ≤ W) (t : ℝ) (ht : t ∈ T) :
    ∀ g ∈ generators (W ^ 4) T, q t g ≤ q t (p (W ^ 4) t) := by
  rcases hT t ht with ⟨ht_low, ht_high⟩
  intro g hg
  rcases hg with hg | hg
  · rcases hg with ⟨s, _hsT, rfl⟩
    have h := q_p_sub_p_nonneg_signed (W ^ 4) s t
    rw [q_sub] at h
    linarith
  · rcases hg with ⟨s, hsT, rfl⟩
    rcases hT s hsT with ⟨hs_low, hs_high⟩
    have h := q_p_add_p_nonneg_signed W s t hW0 hW1 hs_low hs_high ht_low ht_high
    rw [q_add] at h
    change q t (-p (W ^ 4) s) ≤ q t (p (W ^ 4) t)
    rw [q_neg]
    linarith

theorem inner_eq_dot (u v : Plane) : ⟪u, v⟫_ℝ = dot u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dot, dotProduct, Fin.sum_univ_two, mul_comm]

theorem dot_normal_eq_q_div (t : ℝ) (z : Plane) :
    dot z (normal t) = q t z / Real.sqrt (1 + t ^ 2) := by
  simp only [dot, normal_zero, normal_one, q]
  ring

theorem generators_inner_support_signed (W : ℝ) (T : Finset ℝ)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hT : ∀ s ∈ T, -W ≤ s ∧ s ≤ W) (t : ℝ) (ht : t ∈ T) :
    ∀ g ∈ generators (W ^ 4) T, ⟪normal t, g - p (W ^ 4) t⟫_ℝ ≤ 0 := by
  intro g hg
  have hq := generators_support_signed W T hW0 hW1 hT t ht g hg
  have hqsub : q t (g - p (W ^ 4) t) ≤ 0 := by rw [q_sub]; linarith
  rw [real_inner_comm, inner_eq_dot, dot_normal_eq_q_div]
  exact div_nonpos_of_nonpos_of_nonneg hqsub (le_of_lt (sqrt_rad_pos t))

theorem D_inner_support_signed (W : ℝ) (T : Finset ℝ)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hT : ∀ s ∈ T, -W ≤ s ∧ s ≤ W) (t : ℝ) (ht : t ∈ T) :
    ∀ z ∈ D (W ^ 4) T, ⟪z - p (W ^ 4) t, normal t⟫_ℝ ≤ 0 := by
  have hconv : Convex ℝ {z : Plane | ⟪normal t, z - p (W ^ 4) t⟫_ℝ ≤ 0} := by
    simpa only [Set.preimage, Set.mem_Iic, innerₛₗ_apply_apply,
      inner_sub_right, sub_nonpos] using
      (convex_Iic (𝕜 := ℝ) ⟪normal t, p (W ^ 4) t⟫_ℝ).linear_preimage
        (innerₛₗ ℝ (normal t))
  have hgen : generators (W ^ 4) T ⊆
      {z : Plane | ⟪normal t, z - p (W ^ 4) t⟫_ℝ ≤ 0} := by
    intro g hg
    exact generators_inner_support_signed W T hW0 hW1 hT t ht g hg
  intro z hz
  have hz' := convexHull_min hgen hconv hz
  change ⟪normal t, z - p (W ^ 4) t⟫_ℝ ≤ 0 at hz'
  rwa [real_inner_comm] at hz'

theorem p_mem_D (η : ℝ) (T : Finset ℝ) (t : ℝ) (ht : t ∈ T) :
    p η t ∈ D η T := by
  apply subset_convexHull ℝ (generators η T)
  exact Or.inl ⟨t, ht, rfl⟩

theorem normal_norm_one (t : ℝ) : ‖normal t‖ = 1 := by
  have hs : ‖normal t‖ ^ 2 = dot (normal t) (normal t) := by
    simp [dot, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  rw [normal_dot_self] at hs
  nlinarith [norm_nonneg (normal t)]

theorem generators_finite (η : ℝ) (T : Finset ℝ) :
    (generators η T).Finite := by
  exact ((T.finite_toSet.image (p η)).union
    (T.finite_toSet.image (fun s : ℝ => -p η s)))

theorem D_compact (η : ℝ) (T : Finset ℝ) : IsCompact (D η T) := by
  exact (generators_finite η T).isCompact_convexHull ℝ

theorem D_convex (η : ℝ) (T : Finset ℝ) : Convex ℝ (D η T) :=
  convex_convexHull ℝ (generators η T)

theorem D_nonempty (η : ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    (D η T).Nonempty := by
  obtain ⟨t, ht⟩ := hT
  exact ⟨p η t, p_mem_D η T t ht⟩

/-- Full signed parabolic cap unit-distance theorem: for ANY finite set `T ⊆ [-W, W]`,
every `t ∈ T` has `Metric.infDist (gamma (W^4) t) (D (W^4) T) = 1`. -/
theorem D_unit_distance_signed (W : ℝ) (T : Finset ℝ)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hT : ∀ s ∈ T, -W ≤ s ∧ s ≤ W) (t : ℝ) (ht : t ∈ T) :
    Metric.infDist (gamma (W ^ 4) t) (D (W ^ 4) T) = 1 := by
  let η := W ^ 4
  let γ := gamma η t
  let contact := p η t
  let ν := normal t
  let body := D η T
  have hp : contact ∈ body := p_mem_D η T t ht
  have hγ : γ = contact + ν := by simp [γ, contact, ν, p]
  have hν : ‖ν‖ = 1 := normal_norm_one t
  have hsupport : ∀ z ∈ body, ⟪z - contact, ν⟫_ℝ ≤ 0 :=
    D_inner_support_signed W T hW0 hW1 hT t ht
  have hlow : 1 ≤ Metric.infDist γ body := by
    apply (Metric.le_infDist ⟨contact, hp⟩).2
    intro z hz
    have hinner : 1 ≤ ⟪γ - z, ν⟫_ℝ := by
      rw [hγ, show contact + ν - z = ν - (z - contact) by abel,
        inner_sub_left, real_inner_self_eq_norm_sq, hν]
      nlinarith [hsupport z hz]
    have hcs := real_inner_le_norm (γ - z) ν
    rw [hν, mul_one] at hcs
    rw [dist_eq_norm]
    exact hinner.trans hcs
  have hupp : Metric.infDist γ body ≤ 1 := by
    calc
      Metric.infDist γ body ≤ dist γ contact := Metric.infDist_le_dist_of_mem hp
      _ = 1 := by rw [dist_eq_norm, hγ, add_sub_cancel_left, hν]
  exact le_antisymm hupp hlow

theorem generators_neg_eq (η : ℝ) (T : Finset ℝ) :
    -(generators η T) = generators η T := by
  have hneg : ∀ z ∈ generators η T, -z ∈ generators η T := by
    intro z hz
    change z ∈ p η '' (T : Set ℝ) ∪
      (fun s : ℝ => -p η s) '' (T : Set ℝ) at hz
    rcases hz with hz | hz
    · rcases hz with ⟨s, hs, rfl⟩
      exact Or.inr ⟨s, hs, rfl⟩
    · rcases hz with ⟨s, hs, rfl⟩
      simp only [neg_neg]
      exact Or.inl ⟨s, hs, rfl⟩
  apply Set.Subset.antisymm
  · intro z hz
    have hzn : -z ∈ generators η T := (Set.mem_neg).mp hz
    simpa only [neg_neg] using hneg (-z) hzn
  · intro z hz
    exact (Set.mem_neg).2 (hneg z hz)

theorem D_neg_eq (η : ℝ) (T : Finset ℝ) : -(D η T) = D η T := by
  calc
    -(D η T) = convexHull ℝ (-(generators η T)) :=
      (convexHull_neg (𝕜 := ℝ) (generators η T)).symm
    _ = convexHull ℝ (generators η T) := by rw [generators_neg_eq]
    _ = D η T := rfl

def coordinateBox (W : ℝ) : Set Plane :=
  {z | z 0 ∈ Set.Icc (-W ^ 3 / 2) (W ^ 3 / 2)} ∩
  {z | z 1 ∈ Set.Icc (-(W ^ 4)) (W ^ 4)}

theorem coordinateBox_convex (W : ℝ) : Convex ℝ (coordinateBox W) := by
  have hx : Convex ℝ {z : Plane | z 0 ∈ Set.Icc (-W ^ 3 / 2) (W ^ 3 / 2)} := by
    simpa only [Set.preimage, EuclideanSpace.projₗ, PiLp.projₗ_apply] using
      (convex_Icc (𝕜 := ℝ) (-W ^ 3 / 2) (W ^ 3 / 2)).linear_preimage
        (EuclideanSpace.projₗ (0 : Fin 2))
  have hy : Convex ℝ {z : Plane | z 1 ∈ Set.Icc (-(W ^ 4)) (W ^ 4)} := by
    simpa only [Set.preimage, EuclideanSpace.projₗ, PiLp.projₗ_apply] using
      (convex_Icc (𝕜 := ℝ) (-(W ^ 4)) (W ^ 4)).linear_preimage
        (EuclideanSpace.projₗ (1 : Fin 2))
  exact hx.inter hy

theorem generators_subset_coordinateBox_signed (W : ℝ) (T : Finset ℝ)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hT : ∀ s ∈ T, -W ≤ s ∧ s ≤ W) :
    generators (W ^ 4) T ⊆ coordinateBox W := by
  have hW4 : 0 ≤ W ^ 4 := by positivity
  intro g hg
  rcases hg with hg | hg
  · rcases hg with ⟨s, hs, rfl⟩
    rcases hT s hs with ⟨hs_low, hs_high⟩
    have hx := p_x_signed_bounds (W ^ 4) W s hW0 hs_low hs_high
    have hy0 := p_y_nonneg_signed W s hW0 hW1 hs_low hs_high
    have hy1 := p_y_le_eta (W ^ 4) s
    change (p (W ^ 4) s) 0 ∈ Set.Icc (-W ^ 3 / 2) (W ^ 3 / 2) ∧
      (p (W ^ 4) s) 1 ∈ Set.Icc (-(W ^ 4)) (W ^ 4)
    simp only [Set.mem_Icc]
    exact ⟨⟨hx.1, hx.2⟩, ⟨by linarith, hy1⟩⟩
  · rcases hg with ⟨s, hs, rfl⟩
    rcases hT s hs with ⟨hs_low, hs_high⟩
    have hx := p_x_signed_bounds (W ^ 4) W s hW0 hs_low hs_high
    have hy0 := p_y_nonneg_signed W s hW0 hW1 hs_low hs_high
    have hy1 := p_y_le_eta (W ^ 4) s
    change (-p (W ^ 4) s) 0 ∈ Set.Icc (-W ^ 3 / 2) (W ^ 3 / 2) ∧
      (-p (W ^ 4) s) 1 ∈ Set.Icc (-(W ^ 4)) (W ^ 4)
    simp only [Set.mem_Icc, PiLp.neg_apply]
    exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨by linarith, by linarith⟩⟩

theorem D_subset_coordinateBox_signed (W : ℝ) (T : Finset ℝ)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hT : ∀ s ∈ T, -W ≤ s ∧ s ≤ W) :
    D (W ^ 4) T ⊆ coordinateBox W := by
  exact convexHull_min
    (generators_subset_coordinateBox_signed W T hW0 hW1 hT)
    (coordinateBox_convex W)

theorem D_abs_box_signed (W : ℝ) (T : Finset ℝ)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hT : ∀ s ∈ T, -W ≤ s ∧ s ≤ W) :
    ∀ z ∈ D (W ^ 4) T, |z 0| ≤ W ^ 3 / 2 ∧ |z 1| ≤ W ^ 4 := by
  intro z hz
  have hb := D_subset_coordinateBox_signed W T hW0 hW1 hT hz
  change z 0 ∈ Set.Icc (-W ^ 3 / 2) (W ^ 3 / 2) ∧
    z 1 ∈ Set.Icc (-(W ^ 4)) (W ^ 4) at hb
  have hx := Set.mem_Icc.mp hb.1
  have hx' : -(W ^ 3 / 2) ≤ z 0 ∧ z 0 ≤ W ^ 3 / 2 := by
    constructor
    · linarith [hx.1]
    · exact hx.2
  exact ⟨abs_le.mpr hx', abs_le.mpr (Set.mem_Icc.mp hb.2)⟩

theorem triangle_interior {S : Set Plane} {η x y : ℝ}
    (hη : 0 < η) (hx : 0 < x)
    (hplus : point 0 η ∈ S) (hminus : point 0 (-η) ∈ S)
    (hX : point x y ∈ S) :
    (interior (convexHull ℝ S)).Nonempty := by
  let f : Fin 2 → Plane := ![point x y - point 0 (-η),
    point 0 η - point 0 (-η)]
  have hli : LinearIndependent ℝ f := by
    refine linearIndependent_fin2.mpr ⟨?_, ?_⟩
    · intro h
      have hc := congrArg (fun z : Plane => z 1) h
      simp [f] at hc
      linarith
    · intro a h
      have hc := congrArg (fun z : Plane => z 0) h
      simp [f] at hc
      linarith
  have hf0 : f 0 ∈ vectorSpan ℝ S := by
    simpa [f, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hX hminus
  have hf1 : f 1 ∈ vectorSpan ℝ S := by
    simpa [f, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hplus hminus
  have hsub : Set.range f ⊆ (vectorSpan ℝ S : Set Plane) := by
    rintro v ⟨i, rfl⟩
    fin_cases i
    · exact hf0
    · exact hf1
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hvtop : vectorSpan ℝ S = ⊤ := by
    apply top_unique
    calc
      (⊤ : Submodule ℝ Plane) = Submodule.span ℝ (Set.range f) := hspan.symm
      _ ≤ vectorSpan ℝ S := Submodule.span_le.mpr hsub
  have hstop : affineSpan ℝ S = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ Plane Plane ⟨_, hplus⟩).2 hvtop
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hstop

theorem p_at_zero (η : ℝ) : p η 0 = point 0 η := by
  ext i
  fin_cases i <;> simp [p_zero, p_one, point]

theorem point_coord_repr (z : Plane) : point (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> simp

theorem p_x_pos (η W : ℝ) (hW : 0 < W) : 0 < (p η W) 0 := by
  rw [p_zero]
  have hδ : 0 < 1 - 1 / Real.sqrt (1 + W ^ 2) := by
    rw [reciprocal_error_identity]
    positivity
  have hfactor : W - W / Real.sqrt (1 + W ^ 2) =
      W * (1 - 1 / Real.sqrt (1 + W ^ 2)) := by ring
  rw [hfactor]
  exact mul_pos hW hδ

theorem D_interior_nonempty (W : ℝ) (T : Finset ℝ)
    (hW : 0 < W) (h0 : (0 : ℝ) ∈ T) (hWT : W ∈ T) :
    (interior (D (W ^ 4) T)).Nonempty := by
  let η := W ^ 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hp0 : point 0 η ∈ generators η T := by
    rw [← p_at_zero η]
    exact Or.inl ⟨0, h0, rfl⟩
  have hm0 : point 0 (-η) ∈ generators η T := by
    have hneg : -p η 0 = point 0 (-η) := by
      rw [p_at_zero]
      ext i
      fin_cases i <;> simp [point]
    rw [← hneg]
    exact Or.inr ⟨0, h0, rfl⟩
  have hpW : p η W ∈ generators η T := Or.inl ⟨W, hWT, rfl⟩
  have hX : point ((p η W) 0) ((p η W) 1) ∈ generators η T := by
    rwa [point_coord_repr]
  exact triangle_interior hη (p_x_pos η W hW) hp0 hm0 hX

theorem half_D_interior_nonempty (W : ℝ) (T : Finset ℝ)
    (hW : 0 < W) (h0 : (0 : ℝ) ∈ T) (hWT : W ∈ T) :
    (interior ((1 / 2 : ℝ) • D (W ^ 4) T)).Nonempty := by
  obtain ⟨z, hz⟩ := D_interior_nonempty W T hW h0 hWT
  rw [interior_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact ⟨(1 / 2 : ℝ) • z, Set.smul_mem_smul_set hz⟩

end Geometry
/-! ### Upstream module `Parameters956.lean` -/

/-!
# Rational grid parameters and spacing inequalities for Erdős #956

Defines the scale parameters `W(k) = 1 / (10k)`, `a(k) = W(k) / k`,
`b(k) = a(k)^2 / 2`, and `η(k) = W(k)^4`, and proves the strict separation
bounds `W^3 / 2 < a`, `η < b`, and `k^2 b < 1`.
-/

namespace Parameters

noncomputable def W (k : ℕ) : ℝ := (1 / 10 : ℝ) / k
noncomputable def a (k : ℕ) : ℝ := W k / k
noncomputable def b (k : ℕ) : ℝ := (a k) ^ 2 / 2
noncomputable def eta (k : ℕ) : ℝ := (W k) ^ 4

/-- Signed parameter set `{i * a k : -k ≤ i ≤ k}` for the signed parabolic cap. -/
noncomputable def signedT (k : ℕ) : Finset ℝ :=
  (Finset.Icc (-(k : ℤ)) (k : ℤ)).image (fun i : ℤ => (i : ℝ) * a k)

theorem k_real_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℝ) < k := by
  exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 1) hk)

theorem k_real_ne_zero (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) ≠ 0 :=
  ne_of_gt (k_real_pos k hk)

theorem W_formula (k : ℕ) (_hk : 1 ≤ k) :
    W k = 1 / (10 * (k : ℝ)) := by
  unfold W
  ring

theorem a_formula (k : ℕ) (hk : 1 ≤ k) :
    a k = 1 / (10 * (k : ℝ) ^ 2) := by
  rw [a, W_formula k hk]
  ring

theorem b_formula (k : ℕ) (hk : 1 ≤ k) :
    b k = 1 / (200 * (k : ℝ) ^ 4) := by
  rw [b, a_formula k hk]
  ring

theorem eta_formula (k : ℕ) (hk : 1 ≤ k) :
    eta k = 1 / (10000 * (k : ℝ) ^ 4) := by
  rw [eta, W_formula k hk]
  ring

theorem W_pos (k : ℕ) (hk : 1 ≤ k) : 0 < W k := by
  rw [W_formula k hk]
  positivity

theorem W_le_one (k : ℕ) (hk : 1 ≤ k) : W k ≤ 1 := by
  rw [W_formula k hk]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℝ) < 10 * k := by positivity
  apply (div_le_iff₀ hden).2
  nlinarith

theorem a_pos (k : ℕ) (hk : 1 ≤ k) : 0 < a k := by
  rw [a_formula k hk]
  positivity

theorem b_pos (k : ℕ) (hk : 1 ≤ k) : 0 < b k := by
  rw [b_formula k hk]
  positivity

theorem eta_pos (k : ℕ) (hk : 1 ≤ k) : 0 < eta k := by
  rw [eta_formula k hk]
  positivity

theorem cap_width_lt_a (k : ℕ) (hk : 1 ≤ k) :
    (W k) ^ 3 / 2 < a k := by
  rw [W_formula k hk, a_formula k hk]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := k_real_pos k hk
  have hden : (0 : ℝ) < 2000 * k ^ 3 := by positivity
  have hden2 : (0 : ℝ) < 10 * k ^ 2 := by positivity
  have hleft : (1 / (10 * (k : ℝ))) ^ 3 / 2 =
      1 / (2000 * (k : ℝ) ^ 3) := by
    field_simp [k_real_ne_zero k hk]; ring
  rw [hleft]
  apply (one_div_lt_one_div hden hden2).2
  nlinarith [sq_nonneg (k - 1)]

theorem eta_lt_b (k : ℕ) (hk : 1 ≤ k) : eta k < b k := by
  rw [eta_formula k hk, b_formula k hk]
  have hkp : (0 : ℝ) < k := k_real_pos k hk
  have hden : (0 : ℝ) < 10000 * k ^ 4 := by positivity
  have hden2 : (0 : ℝ) < 200 * k ^ 4 := by positivity
  apply (one_div_lt_one_div hden hden2).2
  nlinarith [pow_pos hkp 4]

theorem grid_height_lt_one (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * b k < 1 := by
  rw [b_formula k hk]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := k_real_pos k hk
  have hrewrite : (k : ℝ) ^ 2 * (1 / (200 * k ^ 4)) =
      1 / (200 * k ^ 2) := by
    field_simp [ne_of_gt hkp]
  rw [hrewrite]
  have hden : (0 : ℝ) < 200 * k ^ 2 := by positivity
  apply (div_lt_iff₀ hden).2
  nlinarith

theorem mem_signedT_range (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ signedT k) :
    -W k ≤ t ∧ t ≤ W k := by
  rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
  rcases Finset.mem_Icc.mp hi with ⟨hlow, hhigh⟩
  have hilow : -(k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlow
  have hihigh : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhigh
  have ha := (a_pos k hk).le
  have hW : (k : ℝ) * a k = W k := by
    rw [a]
    field_simp [k_real_ne_zero k hk]
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hilow ha
    linarith
  · have hmul := mul_le_mul_of_nonneg_right hihigh ha
    linarith

theorem int_step_mem_signedT (k : ℕ) (i : ℤ)
    (hlow : -(k : ℤ) ≤ i) (hhigh : i ≤ (k : ℤ)) :
    (i : ℝ) * a k ∈ signedT k := by
  unfold signedT
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_Icc.mpr ⟨hlow, hhigh⟩, rfl⟩

end Parameters
/-! ### Upstream module `DifferenceBody956.lean` -/

section

/-!
# Minkowski difference-body reduction for Erdős #956

Identifies the double-infimum Euclidean distance between translates of
`C = (1 / 2) • D` with point-to-body distance `Metric.infDist (y - x) D` and
proves that `y - x ∉ D` implies closed-set disjointness of `C + x` and `C + y`.
-/

open scoped Pointwise

/-- The Euclidean minimum distance between two translates of the same set. -/
noncomputable def translateSetDistance {E : Type*} [PseudoMetricSpace E] [AddGroup E]
    (C : Set E) (x y : E) : ℝ :=
  ⨅ c : C, ⨅ d : C, dist (c.1 + x) (d.1 + y)

section Normed

variable {E : Type*} [NormedAddCommGroup E]

theorem difference_nonempty {C : Set E} (hC : C.Nonempty) : (C - C).Nonempty := by
  obtain ⟨c, hc⟩ := hC
  exact ⟨c - c, Set.sub_mem_sub hc hc⟩

theorem dist_sub_eq_dist_translate (c d x y : E) :
    dist (y - x) (c - d) = dist (c + x) (d + y) := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : (y - x) - (c - d) = -((c + x) - (d + y)) := by abel
  rw [h, norm_neg]

theorem translateSetDistance_eq_infDist_sub (C : Set E) (hC : C.Nonempty) (x y : E) :
    translateSetDistance C x y = Metric.infDist (y - x) (C - C) := by
  have : Nonempty C := hC.to_subtype
  have hb_inner (c : C) :
      BddBelow (Set.range (fun d : C => dist (c.1 + x) (d.1 + y))) := by
    refine ⟨0, ?_⟩
    rintro z ⟨d, rfl⟩
    exact dist_nonneg
  have hnonneg_inner (c : C) :
      0 ≤ ⨅ d : C, dist (c.1 + x) (d.1 + y) :=
    le_ciInf fun d => dist_nonneg
  have hb_outer :
      BddBelow (Set.range (fun c : C => ⨅ d : C, dist (c.1 + x) (d.1 + y))) := by
    refine ⟨0, ?_⟩
    rintro z ⟨c, rfl⟩
    exact hnonneg_inner c
  apply le_antisymm
  · apply (Metric.le_infDist (difference_nonempty hC)).2
    intro z hz
    rcases Set.mem_sub.mp hz with ⟨c, hc, d, hd, rfl⟩
    have hle : translateSetDistance C x y ≤ dist (c + x) (d + y) := by
      unfold translateSetDistance
      exact (ciInf_le hb_outer (⟨c, hc⟩ : C)).trans
        (ciInf_le (hb_inner (⟨c, hc⟩ : C)) (⟨d, hd⟩ : C))
    rwa [dist_sub_eq_dist_translate]
  · unfold translateSetDistance
    apply le_ciInf
    intro c
    apply le_ciInf
    intro d
    have hm : (c.1 - d.1) ∈ C - C := Set.sub_mem_sub c.2 d.2
    have hle := Metric.infDist_le_dist_of_mem (x := y - x) hm
    rwa [dist_sub_eq_dist_translate] at hle

theorem translates_disjoint_iff_sub_not_mem (C : Set E) (x y : E) :
    Disjoint ((· + x) '' C) ((· + y) '' C) ↔ y - x ∉ C - C := by
  constructor
  · intro h hz
    rcases Set.mem_sub.mp hz with ⟨c, hc, d, hd, heq⟩
    have hxy : c + x = d + y := by
      apply sub_eq_zero.mp
      calc
        (c + x) - (d + y) = (c - d) - (y - x) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    exact (Set.disjoint_left.mp h) ⟨c, hc, rfl⟩ ⟨d, hd, hxy.symm⟩
  · intro h
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    rcases hz1 with ⟨c, hc, rfl⟩
    rcases hz2 with ⟨d, hd, heq⟩
    apply h
    have hxy : c - d = y - x := by
      apply sub_eq_zero.mp
      calc
        (c - d) - (y - x) = (c + x) - (d + y) := by abel
        _ = 0 := sub_eq_zero.mpr heq.symm
    exact hxy ▸ Set.sub_mem_sub hc hd

end Normed

section HalfBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem half_body_difference_subset (D : Set E) (hconvex : Convex ℝ D)
    (hsymmetric : ∀ z ∈ D, -z ∈ D) :
    ((1 / 2 : ℝ) • D - (1 / 2 : ℝ) • D) ⊆ D := by
  intro z hz
  rcases Set.mem_sub.mp hz with ⟨c, hc, d, hd, rfl⟩
  rcases Set.mem_smul_set.mp hc with ⟨u, hu, rfl⟩
  rcases Set.mem_smul_set.mp hd with ⟨v, hv, rfl⟩
  have hmid : midpoint ℝ u (-v) ∈ D := hconvex.midpoint_mem hu (hsymmetric v hv)
  convert hmid using 1
  simp only [midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add,
    smul_neg, sub_eq_add_neg]

theorem mem_half_body_difference_of_mem (D : Set E) {p : E}
    (hp : p ∈ D) (hneg : -p ∈ D) :
    p ∈ (1 / 2 : ℝ) • D - (1 / 2 : ℝ) • D := by
  have hmem := Set.sub_mem_sub
    (Set.smul_mem_smul_set (a := (1 / 2 : ℝ)) hp)
    (Set.smul_mem_smul_set (a := (1 / 2 : ℝ)) hneg)
  have h : (1 / 2 : ℝ) • p - (1 / 2 : ℝ) • (-p) = p := by
    rw [smul_neg, sub_neg_eq_add, ← add_smul]
    norm_num
  exact h ▸ hmem

theorem half_body_translates_disjoint_of_diff_not_mem
    (D : Set E) (hconvex : Convex ℝ D) (hsymmetric : ∀ z ∈ D, -z ∈ D)
    {x y : E} (hxy : y - x ∉ D) :
    Disjoint ((· + x) '' ((1 / 2 : ℝ) • D))
      ((· + y) '' ((1 / 2 : ℝ) • D)) := by
  apply (translates_disjoint_iff_sub_not_mem ((1 / 2 : ℝ) • D) x y).2
  exact fun h => hxy ((half_body_difference_subset D hconvex hsymmetric) h)

theorem half_body_isCompact (D : Set E) (hD : IsCompact D) :
    IsCompact ((1 / 2 : ℝ) • D) := hD.smul _

theorem half_body_convex (D : Set E) (hD : Convex ℝ D) :
    Convex ℝ ((1 / 2 : ℝ) • D) := hD.smul _

theorem translateSetDistance_one_of_body
    (D : Set E) (hconvex : Convex ℝ D) (hsymmetric : ∀ z ∈ D, -z ∈ D)
    {p γ x y : E} (hp : p ∈ D) (hγ : y - x = γ)
    (hDist : Metric.infDist γ D = 1) (hclose : dist γ p = 1) :
    translateSetDistance ((1 / 2 : ℝ) • D) x y = 1 := by
  let C : Set E := (1 / 2 : ℝ) • D
  have hpC : ((1 / 2 : ℝ) • p) ∈ C := Set.smul_mem_smul_set hp
  have hC : C.Nonempty := ⟨_, hpC⟩
  have hsubset : C - C ⊆ D := half_body_difference_subset D hconvex hsymmetric
  have hpin : p ∈ C - C := mem_half_body_difference_of_mem D hp (hsymmetric p hp)
  have hlow : 1 ≤ Metric.infDist γ (C - C) := by
    rw [← hDist]
    exact Metric.infDist_le_infDist_of_subset hsubset ⟨p, hpin⟩
  have hupp : Metric.infDist γ (C - C) ≤ 1 := by
    exact (Metric.infDist_le_dist_of_mem hpin).trans_eq hclose
  rw [translateSetDistance_eq_infDist_sub C hC, hγ]
  exact le_antisymm hupp hlow

end HalfBody

end
/-! ### Upstream module `Padding956.lean` -/

/-!
# Remote translate padding for Erdős #956

Appends remote translation centers `(10(j + 1), 0)` to reach any prescribed
cardinality `N` while preserving pairwise disjointness and all existing
unit-distance pairs.
-/

namespace Padding

open Erdos956.Geometry

def remote (j : ℕ) : Plane := point (10 * ((j : ℝ) + 1)) 0

noncomputable def remoteCenters (t : ℕ) : Finset Plane :=
  (Finset.range t).image remote

theorem remote_x_ge_ten (j : ℕ) : 10 ≤ (remote j) 0 := by
  simp only [remote, point_zero]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  nlinarith

theorem remote_injective : Function.Injective remote := by
  intro j l h
  have hx : 10 * ((j : ℝ) + 1) = 10 * ((l : ℝ) + 1) := by
    simpa only [remote, point_zero] using congrArg (fun z : Plane => z 0) h
  have hc : (j : ℝ) = (l : ℝ) := by nlinarith
  exact_mod_cast hc

theorem remoteCenters_card (t : ℕ) : (remoteCenters t).card = t := by
  unfold remoteCenters
  rw [Finset.card_image_iff.mpr (fun _ _ _ _ h => remote_injective h)]
  simp

theorem old_remote_disjoint (X : Finset Plane)
    (hX : ∀ x ∈ X, x 0 ≤ 1) (t : ℕ) :
    Disjoint X (remoteCenters t) := by
  apply Finset.disjoint_left.mpr
  intro x hxX hxR
  rcases Finset.mem_image.mp hxR with ⟨j, _, rfl⟩
  have hx := hX (remote j) hxX
  have hr := remote_x_ge_ten j
  linarith

noncomputable def paddedCenters (X : Finset Plane) (t : ℕ) : Finset Plane :=
  X ∪ remoteCenters t

theorem paddedCenters_card (X : Finset Plane)
    (hX : ∀ x ∈ X, x 0 ≤ 1) (t : ℕ) :
    (paddedCenters X t).card = X.card + t := by
  unfold paddedCenters
  rw [Finset.card_union_of_disjoint (old_remote_disjoint X hX t), remoteCenters_card]

theorem paddedCenters_card_exact (X : Finset Plane)
    (hX : ∀ x ∈ X, x 0 ≤ 1) {N : ℕ} (hXN : X.card ≤ N) :
    (paddedCenters X (N - X.card)).card = N := by
  rw [paddedCenters_card X hX]
  omega

theorem remote_gap (j l : ℕ) (hjl : j ≠ l) :
    1 / 2 < |(remote l) 0 - (remote j) 0| := by
  have hlt : j < l ∨ l < j := lt_or_gt_of_ne hjl
  rcases hlt with hlt | hlt
  · have hcast : (j : ℝ) + 1 ≤ l := by exact_mod_cast (by omega : j + 1 ≤ l)
    have hval : 10 ≤ (remote l) 0 - (remote j) 0 := by
      simp only [remote, point_zero]
      nlinarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hcast : (l : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : l + 1 ≤ j)
    have hval : (remote l) 0 - (remote j) 0 ≤ -10 := by
      simp only [remote, point_zero]
      nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem padded_differences_excluded (D : Set Plane) (X : Finset Plane) (t : ℕ)
    (hD : ∀ z ∈ D, |z 0| ≤ 1 / 2)
    (hXlow : ∀ x ∈ X, 0 ≤ x 0)
    (hXhigh : ∀ x ∈ X, x 0 ≤ 1)
    (hold : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → y - x ∉ D) :
    ∀ x ∈ paddedCenters X t, ∀ y ∈ paddedCenters X t,
      x ≠ y → y - x ∉ D := by
  intro x hx y hy hne hz
  have hhalf : |(y - x) 0| ≤ 1 / 2 := hD (y - x) hz
  have hcoord : (y - x) 0 = y 0 - x 0 := by simp
  rw [hcoord] at hhalf
  rcases Finset.mem_union.mp hx with hxX | hxR
  · rcases Finset.mem_union.mp hy with hyX | hyR
    · exact hold x hxX y hyX hne hz
    · rcases Finset.mem_image.mp hyR with ⟨j, _, rfl⟩
      have hxhigh := hXhigh x hxX
      have hyten := remote_x_ge_ten j
      have hgap : 9 ≤ (remote j) 0 - x 0 := by linarith
      have habs : 9 ≤ |(remote j) 0 - x 0| := by
        rw [abs_of_nonneg (by linarith)]
        exact hgap
      linarith
  · rcases Finset.mem_image.mp hxR with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp hy with hyX | hyR
    · have hylow := hXlow y hyX
      have hyhigh := hXhigh y hyX
      have hxten := remote_x_ge_ten j
      have hgap : y 0 - (remote j) 0 ≤ -9 := by linarith
      have habs : 9 ≤ |y 0 - (remote j) 0| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      linarith
    · rcases Finset.mem_image.mp hyR with ⟨l, _, rfl⟩
      have hneIndex : j ≠ l := fun he => hne (he ▸ rfl)
      have hgap := remote_gap j l hneIndex
      linarith

end Padding
/-! ### Upstream module `Extremal956.lean` -/

/-!
# Extremal function `h(n)` and Formal Conjectures bridge for Erdős #956

Defines the `sSup` extremal function `h(n)` and `unitPairs C X` from
`FormalConjectures/ErdosProblems/956.lean` and proves `BddAbove` via `n.choose 2`
so that any verified `Configuration n` bounds `h(n)` from below via `le_csSup`.
-/

namespace Specification

open Erdos956.Geometry

/-- A verified configuration of `N` pairwise-disjoint translates of one compact
convex planar body `C` with a certified list of unordered unit-distance pairs. -/
structure Configuration (N : ℕ) where
  C : Set Plane
  compact : IsCompact C
  convex : Convex ℝ C
  nonempty : C.Nonempty
  interior_nonempty : (interior C).Nonempty
  X : Finset Plane
  cardinality : X.card = N
  disjoint : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    Disjoint ((· + x) '' C) ((· + y) '' C)
  edges : Finset (Finset Plane)
  edges_good : ∀ e ∈ edges, ∃ x y : Plane,
    x ≠ y ∧ e = {x, y} ∧ x ∈ X ∧ y ∈ X ∧
      Erdos956.translateSetDistance C x y = 1

end Specification
namespace Extremal

open scoped Classical
open Erdos956.Geometry

/-- Minimum Euclidean distance between the sets `C + x` and `C + y`
(matching `FormalConjectures.ErdosProblems.956.translateDistance`). -/
noncomputable def translateDistance (C : Set Plane) (x y : Plane) : ℝ :=
  ⨅ c : C, ⨅ d : C, dist (c.1 + x) (d.1 + y)

/-- A family of pairwise disjoint translates of one nonempty compact convex set
(matching `FormalConjectures.ErdosProblems.956.IsConfiguration`). -/
def IsConfiguration (C : Set Plane) (X : Finset Plane) : Prop :=
  C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint ((· + x) '' C) ((· + y) '' C)

/-- The unordered pairs of distinct centers whose translates have set-distance one
(matching `FormalConjectures.ErdosProblems.956.unitPairs`). -/
noncomputable def unitPairs (C : Set Plane) (X : Finset Plane) : Finset (Finset Plane) :=
  (X.powersetCard 2).filter fun e =>
    ∃ x y : Plane, x ≠ y ∧ e = {x, y} ∧ translateDistance C x y = 1

/-- The maximum number of unordered unit-distance pairs among `n` disjoint convex translates
(matching `FormalConjectures.ErdosProblems.956.h`). -/
noncomputable def h (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Set Plane, ∃ X : Finset Plane,
    X.card = n ∧ IsConfiguration C X ∧ (unitPairs C X).card = m}

theorem unitPairs_card_le_choose_two (C : Set Plane) (X : Finset Plane) :
    (unitPairs C X).card ≤ X.card.choose 2 := by
  unfold unitPairs
  calc
    ((X.powersetCard 2).filter _).card ≤ (X.powersetCard 2).card :=
      Finset.card_filter_le _ _
    _ = X.card.choose 2 := Finset.card_powersetCard 2 X

theorem attainable_bddAbove (n : ℕ) :
    BddAbove {m : ℕ | ∃ C : Set Plane, ∃ X : Finset Plane,
      X.card = n ∧ IsConfiguration C X ∧ (unitPairs C X).card = m} := by
  refine ⟨n.choose 2, ?_⟩
  rintro m ⟨C, X, hcard, _, rfl⟩
  rw [← hcard]
  exact unitPairs_card_le_choose_two C X

theorem configuration_isConfiguration {n : ℕ} (config : Specification.Configuration n) :
    IsConfiguration config.C config.X :=
  ⟨config.nonempty, config.compact, config.convex, config.disjoint⟩

theorem configuration_edges_subset_unitPairs {n : ℕ} (config : Specification.Configuration n) :
    config.edges ⊆ unitPairs config.C config.X := by
  intro e he
  obtain ⟨x, y, hne, rfl, hx, hy, hdist⟩ := config.edges_good e he
  unfold unitPairs
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, Finset.card_pair hne⟩, ⟨x, y, hne, rfl, hdist⟩⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hx
  · rw [Finset.mem_singleton.mp hz]
    exact hy

theorem configuration_edges_le_h {n : ℕ} (config : Specification.Configuration n) :
    config.edges.card ≤ h n := by
  have hsub : config.edges.card ≤ (unitPairs config.C config.X).card :=
    Finset.card_le_card (configuration_edges_subset_unitPairs config)
  have hmem : (unitPairs config.C config.X).card ∈
      {m : ℕ | ∃ C : Set Plane, ∃ X : Finset Plane,
        X.card = n ∧ IsConfiguration C X ∧ (unitPairs C X).card = m} :=
    ⟨config.C, config.X, config.cardinality, configuration_isConfiguration config, rfl⟩
  exact hsub.trans (le_csSup (attainable_bddAbove n) hmem)

end Extremal
/-! ### Upstream module `FourLayer956.lean` -/

/-!
# Four-layer signed-grid construction and sharper constants for Erdős #956

Formalizes the four-layer signed parabolic grid (`m = 3q`, `ℓ = 4q^2`, `L = 4`),
proving the exact translate count `N_q = 48q^3 + 16q^2 + 12q + 4` (`N_1 = 80`),
the exact unordered unit-distance edge polynomial
`J_q = 72q^4 + 32q^3 + 24q^2 + 13q + 3` (`J_1 = 144 ≤ h(80)`), the eventual
lower bound `(2 / 5) N^(4 / 3) < h(N)` for `N ≥ 204525328`, and the degree-21
induced-subset tail polynomial certificates.
-/

namespace FourLayer

open scoped Pointwise
open Erdos956.Geometry

/-- Total number of centers in the four-layer signed grid at scale `q`:
`N_q = 4 (3q + 1)(4q^2 + 1) = 48q^3 + 16q^2 + 12q + 4`. -/
def fourLayerSize (q : ℕ) : ℕ := 48 * q ^ 3 + 16 * q ^ 2 + 12 * q + 4

/-- Total number of unordered unit-distance pairs in the four-layer signed grid at scale `q`:
`J_q = 72q^4 + 32q^3 + 24q^2 + 13q + 3`. -/
def fourLayerEdgePoly (q : ℕ) : ℕ := 72 * q ^ 4 + 32 * q ^ 3 + 24 * q ^ 2 + 13 * q + 3

abbrev FourLayerRect (q : ℕ) := Fin (3 * q + 1) × Fin (4 * q ^ 2 + 1)
abbrev FourLayerIndex (q : ℕ) := Fin 4 × FourLayerRect q

theorem fourLayerIndex_card (q : ℕ) :
    Fintype.card (FourLayerIndex q) = fourLayerSize q := by
  simp [FourLayerIndex, FourLayerRect, fourLayerSize, Fintype.card_prod]
  ring

def fourLayerCenter (q : ℕ) (a b η : ℝ) (idx : FourLayerIndex q) : Plane :=
  point (((idx.2.1.val : ℕ) : ℝ) * a)
    (((idx.1.val : ℕ) : ℝ) * (1 + η) + ((idx.2.2.val : ℕ) : ℝ) * b)

@[simp] theorem fourLayerCenter_zero {q : ℕ} (idx : FourLayerIndex q) (a b η : ℝ) :
    (fourLayerCenter q a b η idx) 0 = ((idx.2.1.val : ℕ) : ℝ) * a := by
  simp [fourLayerCenter]

@[simp] theorem fourLayerCenter_one {q : ℕ} (idx : FourLayerIndex q) (a b η : ℝ) :
    (fourLayerCenter q a b η idx) 1 =
      ((idx.1.val : ℕ) : ℝ) * (1 + η) + ((idx.2.2.val : ℕ) : ℝ) * b := by
  simp [fourLayerCenter]

theorem rect_y_le {q : ℕ} (p : FourLayerRect q) :
    ((p.2.val : ℕ) : ℝ) ≤ ((4 * q ^ 2 : ℕ) : ℝ) := by
  have h : p.2.val ≤ 4 * q ^ 2 := by omega
  exact_mod_cast h

theorem rect_x_le {q : ℕ} (p : FourLayerRect q) :
    ((p.1.val : ℕ) : ℝ) ≤ ((3 * q : ℕ) : ℝ) := by
  have h : p.1.val ≤ 3 * q := by omega
  exact_mod_cast h

theorem cross_layer_vertical_gt {q : ℕ} (u v : FourLayerIndex q)
    (huv : u.1.val < v.1.val) (a b η : ℝ) (hb : 0 < b) (hη : 0 ≤ η)
    (hlayer : ((4 * q ^ 2 : ℕ) : ℝ) * b < 1) :
    η < (fourLayerCenter q a b η v) 1 - (fourLayerCenter q a b η u) 1 := by
  have hstep_nat : u.1.val + 1 ≤ v.1.val := by omega
  have hstep_real : ((u.1.val : ℕ) : ℝ) + 1 ≤ ((v.1.val : ℕ) : ℝ) := by
    exact_mod_cast hstep_nat
  have h1η : 0 ≤ 1 + η := by linarith
  have hlayer_mul : (((u.1.val : ℕ) : ℝ) + 1) * (1 + η) ≤
      ((v.1.val : ℕ) : ℝ) * (1 + η) :=
    mul_le_mul_of_nonneg_right hstep_real h1η
  have hub : ((u.2.2.val : ℕ) : ℝ) * b ≤ ((4 * q ^ 2 : ℕ) : ℝ) * b :=
    mul_le_mul_of_nonneg_right (rect_y_le u.2) hb.le
  have hvb : 0 ≤ ((v.2.2.val : ℕ) : ℝ) * b := by positivity
  simp only [fourLayerCenter_one]
  linarith

theorem fourLayerCenter_injective (q : ℕ) (a b η : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (hlayer : ((4 * q ^ 2 : ℕ) : ℝ) * b < 1) :
    Function.Injective (fourLayerCenter q a b η) := by
  intro u v huv
  have hx : ((u.2.1.val : ℕ) : ℝ) * a = ((v.2.1.val : ℕ) : ℝ) * a := by
    simpa [fourLayerCenter] using congrArg (fun z : Plane => z 0) huv
  have hy : (fourLayerCenter q a b η u) 1 = (fourLayerCenter q a b η v) 1 :=
    congrArg (fun z : Plane => z 1) huv
  have hlayer_eq : u.1 = v.1 := by
    by_contra hne
    have hval_ne : u.1.val ≠ v.1.val := fun he => hne (Fin.ext he)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hgap := cross_layer_vertical_gt u v hlt a b η hb hη hlayer
      linarith
    · have hgap := cross_layer_vertical_gt v u hgt a b η hb hη hlayer
      linarith
  have hpx : u.2.1 = v.2.1 := by
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ (ne_of_gt ha) hx)
  have hpy : u.2.2 = v.2.2 := by
    apply Fin.ext
    simp only [fourLayerCenter_one, hlayer_eq] at hy
    have hmul : ((u.2.2.val : ℕ) : ℝ) * b = ((v.2.2.val : ℕ) : ℝ) * b := by linarith
    exact_mod_cast (mul_right_cancel₀ (ne_of_gt hb) hmul)
  exact Prod.ext hlayer_eq (Prod.ext hpx hpy)

noncomputable def fourLayerCenters (q : ℕ) (a b η : ℝ) : Finset Plane :=
  Finset.univ.image (fourLayerCenter q a b η)

theorem fourLayerCenters_card (q : ℕ) (a b η : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (hlayer : ((4 * q ^ 2 : ℕ) : ℝ) * b < 1) :
    (fourLayerCenters q a b η).card = fourLayerSize q := by
  unfold fourLayerCenters
  rw [Finset.card_image_iff.mpr (fun _ _ _ _ h =>
    fourLayerCenter_injective q a b η ha hb hη hlayer h)]
  simpa using fourLayerIndex_card q

theorem fourLayerCenter_x_bounds {q : ℕ} (idx : FourLayerIndex q)
    (a b η : ℝ) (ha : 0 ≤ a) :
    0 ≤ (fourLayerCenter q a b η idx) 0 ∧
      (fourLayerCenter q a b η idx) 0 ≤ ((3 * q : ℕ) : ℝ) * a := by
  simp only [fourLayerCenter_zero]
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (rect_x_le idx.2) ha⟩

theorem cast_mul_gap {u v : ℕ} (huv : u ≠ v) (a : ℝ) (ha : 0 < a) :
    a ≤ |(u : ℝ) * a - (v : ℝ) * a| := by
  rcases lt_or_gt_of_ne huv with huv | huv
  · have hnat : u + 1 ≤ v := by omega
    have hreal : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hreal (le_of_lt ha)
    have hsub : (u : ℝ) * a - (v : ℝ) * a ≤ -a := by nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hnat : v + 1 ≤ u := by omega
    have hreal : (v : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hreal (le_of_lt ha)
    have hsub : a ≤ (u : ℝ) * a - (v : ℝ) * a := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    exact hsub

theorem fourLayer_pair_difference_outside_box {q : ℕ}
    (u v : FourLayerIndex q) (huv : u ≠ v)
    (a b η W : ℝ) (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (hhorizontal : W ^ 3 / 2 < a) (hvertical : η < b)
    (hlayer : ((4 * q ^ 2 : ℕ) : ℝ) * b < 1) :
    W ^ 3 / 2 < |(fourLayerCenter q a b η v - fourLayerCenter q a b η u) 0| ∨
      η < |(fourLayerCenter q a b η v - fourLayerCenter q a b η u) 1| := by
  by_cases hx : u.2.1.val ≠ v.2.1.val
  · left
    simp only [PiLp.sub_apply, fourLayerCenter_zero]
    exact hhorizontal.trans_le (cast_mul_gap hx.symm a ha)
  · have hxsame : u.2.1 = v.2.1 := Fin.ext (not_ne_iff.mp hx)
    right
    by_cases hl : u.1.val ≠ v.1.val
    · rcases lt_or_gt_of_ne hl with hlt | hgt
      · have hgap := cross_layer_vertical_gt u v hlt a b η hb hη hlayer
        simp only [PiLp.sub_apply]
        rw [abs_of_pos (lt_of_le_of_lt hη hgap)]
        exact hgap
      · have hgap := cross_layer_vertical_gt v u hgt a b η hb hη hlayer
        simp only [PiLp.sub_apply]
        have hneg : (fourLayerCenter q a b η v) 1 - (fourLayerCenter q a b η u) 1 =
            -((fourLayerCenter q a b η u) 1 - (fourLayerCenter q a b η v) 1) := by ring
        rw [hneg, abs_neg, abs_of_pos (lt_of_le_of_lt hη hgap)]
        exact hgap
    · have hlsame : u.1 = v.1 := Fin.ext (not_ne_iff.mp hl)
      have hyne : u.2.2.val ≠ v.2.2.val := by
        intro hyeq
        exact huv (Prod.ext hlsame (Prod.ext hxsame (Fin.ext hyeq)))
      simp only [PiLp.sub_apply, fourLayerCenter_one, hlsame]
      have hcancel :
          (((v.1.val : ℕ) : ℝ) * (1 + η) + ((v.2.2.val : ℕ) : ℝ) * b) -
            (((v.1.val : ℕ) : ℝ) * (1 + η) + ((u.2.2.val : ℕ) : ℝ) * b) =
          ((v.2.2.val : ℕ) : ℝ) * b - ((u.2.2.val : ℕ) : ℝ) * b := by ring
      rw [hcancel]
      exact hvertical.trans_le (cast_mul_gap hyne.symm b hb)

theorem fourLayerCenters_diff_not_mem_of_box {q : ℕ}
    (D : Set Plane) (hbox : ∀ z ∈ D, |z 0| ≤ W ^ 3 / 2 ∧ |z 1| ≤ η)
    {x y : Plane} (hx : x ∈ fourLayerCenters q a b η)
    (hy : y ∈ fourLayerCenters q a b η) (hxy : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (hhorizontal : W ^ 3 / 2 < a) (hvertical : η < b)
    (hlayer : ((4 * q ^ 2 : ℕ) : ℝ) * b < 1) :
    y - x ∉ D := by
  intro hmem
  have hbound := hbox (y - x) hmem
  rcases Finset.mem_image.mp hx with ⟨u, -, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨v, -, rfl⟩
  have huv : u ≠ v := fun he => hxy (he ▸ rfl)
  rcases fourLayer_pair_difference_outside_box u v huv a b η W
      ha hb hη hhorizontal hvertical hlayer with h | h
  · exact not_lt_of_ge hbound.1 h
  · exact not_lt_of_ge hbound.2 h

/-- Exact evaluation of the four-layer signed-shift sum:
`3 ((3q + 1)(4q^2 + 1) + 2 ∑_{i=0}^{2q-1} (3q - i)(4q^2 + 1 - (i + 1)^2)) = 72q^4 + 32q^3 + 24q^2 + 13q + 3`. -/
theorem fourLayer_sum_polynomial (q : ℕ) :
    3 * ((3 * q + 1) * (4 * q ^ 2 + 1) +
      2 * (∑ i ∈ Finset.range (2 * q), (3 * q - i) * (4 * q ^ 2 + 1 - (i + 1) ^ 2))) =
      72 * q ^ 4 + 32 * q ^ 3 + 24 * q ^ 2 + 13 * q + 3 := by
  have hind : ∀ (m L : ℤ) (K : ℕ),
      12 * (∑ i ∈ Finset.range K, (m - (i : ℤ)) * (L + 1 - ((i : ℤ) + 1) ^ 2)) =
        12 * m * (L + 1) * (K : ℤ)
        - 2 * m * (K : ℤ) * ((K : ℤ) + 1) * (2 * (K : ℤ) + 1)
        - 6 * (L + 1) * (K : ℤ) * ((K : ℤ) - 1)
        + 3 * (K : ℤ) ^ 2 * ((K : ℤ) + 1) ^ 2
        - 2 * (K : ℤ) * ((K : ℤ) + 1) * (2 * (K : ℤ) + 1) := by
    intro m L K
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
  have hcast_sum :
      ((∑ i ∈ Finset.range (2 * q), (3 * q - i) * (4 * q ^ 2 + 1 - (i + 1) ^ 2) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (2 * q),
          ((3 * (q : ℤ)) - (i : ℤ)) * (4 * (q : ℤ) ^ 2 + 1 - ((i : ℤ) + 1) ^ 2) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i < 2 * q := Finset.mem_range.mp hi
    have h1 : i ≤ 3 * q := by omega
    have h2 : (i + 1) ^ 2 ≤ 4 * q ^ 2 + 1 := by
      have hle : i + 1 ≤ 2 * q := by omega
      nlinarith
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    ring
  have h12 := hind (3 * (q : ℤ)) (4 * (q : ℤ) ^ 2) (2 * q)
  rw [← hcast_sum] at h12
  have hmain_int :
      2 * ((3 * ((3 * q + 1) * (4 * q ^ 2 + 1) +
        2 * (∑ i ∈ Finset.range (2 * q), (3 * q - i) * (4 * q ^ 2 + 1 - (i + 1) ^ 2))) : ℕ) : ℤ) =
      2 * ((72 * q ^ 4 + 32 * q ^ 3 + 24 * q ^ 2 + 13 * q + 3 : ℕ) : ℤ) := by
    push_cast at h12 ⊢
    linarith
  have hmain_nat :
      2 * (3 * ((3 * q + 1) * (4 * q ^ 2 + 1) +
        2 * (∑ i ∈ Finset.range (2 * q), (3 * q - i) * (4 * q ^ 2 + 1 - (i + 1) ^ 2)))) =
      2 * (72 * q ^ 4 + 32 * q ^ 3 + 24 * q ^ 2 + 13 * q + 3) := by
    exact_mod_cast hmain_int
  omega

abbrev ZeroShiftEdge (q : ℕ) :=
  Fin (3 * q + 1) × Fin (4 * q ^ 2 + 1)

abbrev PosShiftEdge (q : ℕ) :=
  Σ i : Fin (2 * q),
    Fin (3 * q - i.val) × Fin (4 * q ^ 2 + 1 - (i.val + 1) ^ 2)

abbrev LayerPairEdge (q : ℕ) :=
  Sum (ZeroShiftEdge q) (Sum (PosShiftEdge q) (PosShiftEdge q))

abbrev FourLayerEdgeIndex (q : ℕ) :=
  Fin 3 × LayerPairEdge q

theorem fourLayerEdgeIndex_card (q : ℕ) :
    Fintype.card (FourLayerEdgeIndex q) = fourLayerEdgePoly q := by
  have hsum :
      (∑ i : Fin (2 * q), (3 * q - i.val) * (4 * q ^ 2 + 1 - (i.val + 1) ^ 2)) =
        ∑ i ∈ Finset.range (2 * q), (3 * q - i) * (4 * q ^ 2 + 1 - (i + 1) ^ 2) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (3 * q - i) * (4 * q ^ 2 + 1 - (i + 1) ^ 2)) (2 * q)
  have hcard : Fintype.card (FourLayerEdgeIndex q) =
      3 * ((3 * q + 1) * (4 * q ^ 2 + 1) +
        2 * (∑ i ∈ Finset.range (2 * q), (3 * q - i) * (4 * q ^ 2 + 1 - (i + 1) ^ 2))) := by
    simp only [FourLayerEdgeIndex, LayerPairEdge, ZeroShiftEdge, PosShiftEdge,
      Fintype.card_prod, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    rw [hsum]
    ring
  rw [hcard, fourLayerEdgePoly]
  exact fourLayer_sum_polynomial q

theorem posShift_x_lt {q : ℕ} (p : PosShiftEdge q) :
    p.2.1.val < 3 * q + 1 ∧ p.2.1.val + (p.1.val + 1) < 3 * q + 1 := by
  have hi : p.1.val < 2 * q := p.1.isLt
  have hr : p.2.1.val < 3 * q - p.1.val := p.2.1.isLt
  omega

theorem posShift_y_lt {q : ℕ} (p : PosShiftEdge q) :
    p.2.2.val < 4 * q ^ 2 + 1 ∧
      p.2.2.val + (p.1.val + 1) ^ 2 < 4 * q ^ 2 + 1 := by
  have hi : p.1.val + 1 ≤ 2 * q := by
    have h := p.1.isLt
    omega
  have hsq : (p.1.val + 1) ^ 2 ≤ 4 * q ^ 2 := by nlinarith
  have hs : p.2.2.val < 4 * q ^ 2 + 1 - (p.1.val + 1) ^ 2 := p.2.2.isLt
  omega

def lowerRect {q : ℕ} : LayerPairEdge q → FourLayerRect q
  | .inl rs => rs
  | .inr (.inl p) =>
      (⟨p.2.1.val, (posShift_x_lt p).1⟩,
       ⟨p.2.2.val + (p.1.val + 1) ^ 2, (posShift_y_lt p).2⟩)
  | .inr (.inr p) =>
      (⟨p.2.1.val + (p.1.val + 1), (posShift_x_lt p).2⟩,
       ⟨p.2.2.val + (p.1.val + 1) ^ 2, (posShift_y_lt p).2⟩)

def upperRect {q : ℕ} : LayerPairEdge q → FourLayerRect q
  | .inl rs => rs
  | .inr (.inl p) =>
      (⟨p.2.1.val + (p.1.val + 1), (posShift_x_lt p).2⟩,
       ⟨p.2.2.val, (posShift_y_lt p).1⟩)
  | .inr (.inr p) =>
      (⟨p.2.1.val, (posShift_x_lt p).1⟩,
       ⟨p.2.2.val, (posShift_y_lt p).1⟩)

def layerPairShift {q : ℕ} : LayerPairEdge q → ℤ
  | .inl _ => 0
  | .inr (.inl p) => ((p.1.val + 1 : ℕ) : ℤ)
  | .inr (.inr p) => -((p.1.val + 1 : ℕ) : ℤ)

theorem layerPairShift_bounds {q : ℕ} (lp : LayerPairEdge q) :
    -(3 * q : ℤ) ≤ layerPairShift lp ∧ layerPairShift lp ≤ (3 * q : ℤ) := by
  rcases lp with rs | (p | p)
  · simp [layerPairShift]
  · dsimp [layerPairShift]
    have hi : p.1.val < 2 * q := p.1.isLt
    omega
  · dsimp [layerPairShift]
    have hi : p.1.val < 2 * q := p.1.isLt
    omega

theorem posShiftEdge_eq_of_coords {q : ℕ} (p p' : PosShiftEdge q)
    (hr : p.2.1.val = p'.2.1.val)
    (hi : p.1.val = p'.1.val)
    (hs : p.2.2.val = p'.2.2.val) : p = p' := by
  rcases p with ⟨i, r, s⟩
  rcases p' with ⟨i', r', s'⟩
  dsimp at hr hi hs
  have hi_eq : i = i' := Fin.ext hi
  subst hi_eq
  exact Sigma.ext rfl (by
    simp only [heq_eq_eq, Prod.mk.injEq]
    exact ⟨Fin.ext hr, Fin.ext hs⟩)

theorem layerPair_rects_injective (q : ℕ) :
    Function.Injective (fun lp : LayerPairEdge q => (lowerRect lp, upperRect lp)) := by
  intro lp1 lp2 h
  have hl : lowerRect lp1 = lowerRect lp2 := congrArg Prod.fst h
  have hu : upperRect lp1 = upperRect lp2 := congrArg Prod.snd h
  have hlx : (lowerRect lp1).1.val = (lowerRect lp2).1.val := congrArg (fun r => r.1.val) hl
  have hux : (upperRect lp1).1.val = (upperRect lp2).1.val := congrArg (fun r => r.1.val) hu
  have huy : (upperRect lp1).2.val = (upperRect lp2).2.val := congrArg (fun r => r.2.val) hu
  rcases lp1 with rs1 | (p1 | p1) <;> rcases lp2 with rs2 | (p2 | p2)
  · exact congrArg Sum.inl hl
  · dsimp [lowerRect, upperRect] at hlx hux; omega
  · dsimp [lowerRect, upperRect] at hlx hux; omega
  · dsimp [lowerRect, upperRect] at hlx hux; omega
  · dsimp [lowerRect, upperRect] at hlx hux huy
    exact congrArg (Sum.inr ∘ Sum.inl)
      (posShiftEdge_eq_of_coords p1 p2 hlx (by omega) huy)
  · dsimp [lowerRect, upperRect] at hlx hux; omega
  · dsimp [lowerRect, upperRect] at hlx hux; omega
  · dsimp [lowerRect, upperRect] at hlx hux; omega
  · dsimp [lowerRect, upperRect] at hlx hux huy
    exact congrArg (Sum.inr ∘ Sum.inr)
      (posShiftEdge_eq_of_coords p1 p2 hux (by omega) huy)

def fourLayerIndexedEdge {q : ℕ} (e : FourLayerEdgeIndex q) :
    FourLayerIndex q × FourLayerIndex q :=
  ((⟨e.1.val, by omega⟩, lowerRect e.2),
   (⟨e.1.val + 1, by omega⟩, upperRect e.2))

theorem fourLayerIndexedEdge_injective (q : ℕ) :
    Function.Injective (@fourLayerIndexedEdge q) := by
  intro e1 e2 h
  have hl : (fourLayerIndexedEdge e1).1 = (fourLayerIndexedEdge e2).1 :=
    congrArg Prod.fst h
  have hu : (fourLayerIndexedEdge e1).2 = (fourLayerIndexedEdge e2).2 :=
    congrArg Prod.snd h
  have hj : e1.1 = e2.1 := by
    apply Fin.ext
    exact congrArg (fun idx : FourLayerIndex q => idx.1.val) hl
  have hlow : lowerRect e1.2 = lowerRect e2.2 := congrArg Prod.snd hl
  have hupp : upperRect e1.2 = upperRect e2.2 := congrArg Prod.snd hu
  have hrects : (lowerRect e1.2, upperRect e1.2) = (lowerRect e2.2, upperRect e2.2) :=
    Prod.ext hlow hupp
  exact Prod.ext hj (layerPair_rects_injective q hrects)

def fourLayerPlaneEdge (q : ℕ) (a b η : ℝ) (e : FourLayerEdgeIndex q) :
    Plane × Plane :=
  (fourLayerCenter q a b η (fourLayerIndexedEdge e).1,
   fourLayerCenter q a b η (fourLayerIndexedEdge e).2)

noncomputable def fourLayerUnorderedEdge (q : ℕ) (a b η : ℝ)
    (e : FourLayerEdgeIndex q) : Finset Plane := by
  classical
  exact {(fourLayerPlaneEdge q a b η e).1, (fourLayerPlaneEdge q a b η e).2}

theorem fourLayerUnorderedEdge_injective (q : ℕ) (a b η : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (hlayer : ((4 * q ^ 2 : ℕ) : ℝ) * b < 1) :
    Function.Injective (fourLayerUnorderedEdge q a b η) := by
  classical
  intro e1 e2 heq
  have hinj := fourLayerCenter_injective q a b η ha hb hη hlayer
  let u1 := (fourLayerIndexedEdge e1).1
  let u2 := (fourLayerIndexedEdge e1).2
  let v1 := (fourLayerIndexedEdge e2).1
  let v2 := (fourLayerIndexedEdge e2).2
  have hmem1 : fourLayerCenter q a b η u1 ∈
      ({fourLayerCenter q a b η v1, fourLayerCenter q a b η v2} : Finset Plane) := by
    change fourLayerCenter q a b η u1 ∈ fourLayerUnorderedEdge q a b η e2
    rw [← heq]
    exact Finset.mem_insert_self _ _
  have hmem2 : fourLayerCenter q a b η u2 ∈
      ({fourLayerCenter q a b η v1, fourLayerCenter q a b η v2} : Finset Plane) := by
    change fourLayerCenter q a b η u2 ∈ fourLayerUnorderedEdge q a b η e2
    rw [← heq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hu1 : u1 = v1 ∨ u1 = v2 := by
    rcases Finset.mem_insert.mp hmem1 with h | h
    · exact Or.inl (hinj h)
    · exact Or.inr (hinj (Finset.mem_singleton.mp h))
  have hu2 : u2 = v1 ∨ u2 = v2 := by
    rcases Finset.mem_insert.mp hmem2 with h | h
    · exact Or.inl (hinj h)
    · exact Or.inr (hinj (Finset.mem_singleton.mp h))
  have hu1_layer : u1.1.val = e1.1.val := rfl
  have hu2_layer : u2.1.val = e1.1.val + 1 := rfl
  have hv1_layer : v1.1.val = e2.1.val := rfl
  have hv2_layer : v2.1.val = e2.1.val + 1 := rfl
  rcases hu1 with h11 | h12 <;> rcases hu2 with h21 | h22
  · have h1 := congrArg (fun idx : FourLayerIndex q => idx.1.val) h11
    have h2 := congrArg (fun idx : FourLayerIndex q => idx.1.val) h21
    omega
  · exact fourLayerIndexedEdge_injective q (Prod.ext h11 h22)
  · have h1 := congrArg (fun idx : FourLayerIndex q => idx.1.val) h12
    have h2 := congrArg (fun idx : FourLayerIndex q => idx.1.val) h21
    omega
  · have h1 := congrArg (fun idx : FourLayerIndex q => idx.1.val) h12
    have h2 := congrArg (fun idx : FourLayerIndex q => idx.1.val) h22
    omega

noncomputable def fourLayerUnorderedEdges (q : ℕ) (a b η : ℝ) :
    Finset (Finset Plane) := by
  classical
  exact Finset.univ.image (fourLayerUnorderedEdge q a b η)

/-- The four-layer signed grid has `J_q = 72q^4 + 32q^3 + 24q^2 + 13q + 3`
distinct unordered edges. -/
theorem fourLayerUnorderedEdges_card (q : ℕ) (a b η : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η)
    (hlayer : ((4 * q ^ 2 : ℕ) : ℝ) * b < 1) :
    (fourLayerUnorderedEdges q a b η).card = fourLayerEdgePoly q := by
  classical
  unfold fourLayerUnorderedEdges
  rw [Finset.card_image_iff.mpr (fun _ _ _ _ h =>
    fourLayerUnorderedEdge_injective q a b η ha hb hη hlayer h)]
  simpa using fourLayerEdgeIndex_card q

theorem fourLayerPlaneEdge_difference {q : ℕ} (e : FourLayerEdgeIndex q)
    (a b η : ℝ) (hb : b = a ^ 2 / 2) :
    (fourLayerPlaneEdge q a b η e).2 - (fourLayerPlaneEdge q a b η e).1 =
      Geometry.gamma η ((layerPairShift e.2 : ℝ) * a) := by
  rcases e with ⟨j, rs | (p | p)⟩ <;>
  ext coord <;>
  fin_cases coord <;>
  simp [PiLp.sub_apply, fourLayerPlaneEdge, fourLayerIndexedEdge,
    hb, lowerRect, upperRect, layerPairShift] <;>
  ring

noncomputable def signedBody (q : ℕ) : Set Plane :=
  Geometry.D (Parameters.eta (3 * q)) (Parameters.signedT (3 * q))

theorem scale3q_pos (q : ℕ) (hq : 1 ≤ q) : 1 ≤ 3 * q := by omega

theorem signedBody_box (q : ℕ) (hq : 1 ≤ q) :
    ∀ z ∈ signedBody q,
      |z 0| ≤ (Parameters.W (3 * q)) ^ 3 / 2 ∧
      |z 1| ≤ Parameters.eta (3 * q) := by
  have hk := scale3q_pos q hq
  have hW0 : 0 ≤ Parameters.W (3 * q) := (Parameters.W_pos (3 * q) hk).le
  have hW1 : Parameters.W (3 * q) ≤ 1 := Parameters.W_le_one (3 * q) hk
  have hT : ∀ t ∈ Parameters.signedT (3 * q),
      -Parameters.W (3 * q) ≤ t ∧ t ≤ Parameters.W (3 * q) :=
    fun _ ht => Parameters.mem_signedT_range (3 * q) hk ht
  exact Geometry.D_abs_box_signed (Parameters.W (3 * q))
    (Parameters.signedT (3 * q)) hW0 hW1 hT

theorem signedBody_symmetric (q : ℕ) :
    ∀ z ∈ signedBody q, -z ∈ signedBody q := by
  intro z hz
  change -z ∈ Geometry.D (Parameters.eta (3 * q)) (Parameters.signedT (3 * q))
  rw [← Geometry.D_neg_eq (Parameters.eta (3 * q)) (Parameters.signedT (3 * q))]
  exact Set.neg_mem_neg.mpr hz

theorem fourLayer_height_lt_one (q : ℕ) (hq : 1 ≤ q) :
    ((4 * q ^ 2 : ℕ) : ℝ) * Parameters.b (3 * q) < 1 := by
  have hk := scale3q_pos q hq
  have hb := Parameters.b_pos (3 * q) hk
  have hgrid := Parameters.grid_height_lt_one (3 * q) hk
  have hle_nat : 4 * q ^ 2 ≤ (3 * q) ^ 2 := by nlinarith
  have hle_real : ((4 * q ^ 2 : ℕ) : ℝ) ≤ ((3 * q : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hle_nat
  have hmul := mul_le_mul_of_nonneg_right hle_real hb.le
  linarith

theorem fourLayer_edge_distance_one (q : ℕ) (hq : 1 ≤ q)
    (e : FourLayerEdgeIndex q) :
    Erdos956.translateSetDistance
      ((1 / 2 : ℝ) • signedBody q)
      (fourLayerPlaneEdge q
        (Parameters.a (3 * q)) (Parameters.b (3 * q))
        (Parameters.eta (3 * q)) e).1
      (fourLayerPlaneEdge q
        (Parameters.a (3 * q)) (Parameters.b (3 * q))
        (Parameters.eta (3 * q)) e).2 = 1 := by
  let k := 3 * q
  let W := Parameters.W k
  let a := Parameters.a k
  let b := Parameters.b k
  let η := Parameters.eta k
  let T := Parameters.signedT k
  let t : ℝ := (layerPairShift e.2 : ℝ) * a
  let edge := fourLayerPlaneEdge q a b η e
  have hk : 1 ≤ k := scale3q_pos q hq
  have hshift := layerPairShift_bounds e.2
  have ht : t ∈ T := Parameters.int_step_mem_signedT k (layerPairShift e.2)
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hW0 : 0 ≤ W := (Parameters.W_pos k hk).le
  have hW1 : W ≤ 1 := Parameters.W_le_one k hk
  have hT : ∀ s ∈ T, -W ≤ s ∧ s ≤ W :=
    fun _ hs => Parameters.mem_signedT_range k hk hs
  have hdiff : edge.2 - edge.1 = Geometry.gamma η t :=
    fourLayerPlaneEdge_difference e a b η rfl
  have hp : Geometry.p η t ∈ signedBody q := Geometry.p_mem_D η T t ht
  have hDist : Metric.infDist (Geometry.gamma η t) (signedBody q) = 1 :=
    Geometry.D_unit_distance_signed W T hW0 hW1 hT t ht
  have hclose : dist (Geometry.gamma η t) (Geometry.p η t) = 1 := by
    rw [dist_eq_norm, Geometry.gamma_sub_p, Geometry.normal_norm_one]
  change translateSetDistance ((1 / 2 : ℝ) • signedBody q) edge.1 edge.2 = 1
  exact translateSetDistance_one_of_body (signedBody q)
    (Geometry.D_convex _ _) (signedBody_symmetric q) hp hdiff hDist hclose

theorem signedHalfBody_interior_nonempty (q : ℕ) (hq : 1 ≤ q) :
    (interior ((1 / 2 : ℝ) • signedBody q)).Nonempty := by
  let k := 3 * q
  let W := Parameters.W k
  let T := Parameters.signedT k
  have hk : 1 ≤ k := scale3q_pos q hq
  have hW : 0 < W := Parameters.W_pos k hk
  have h0 : (0 : ℝ) ∈ T := by
    have h := Parameters.int_step_mem_signedT k 0 (by omega) (by omega)
    simpa [T] using h
  have hWT : W ∈ T := by
    have h := Parameters.int_step_mem_signedT k (k : ℤ) (by omega) (by omega)
    have hka : ((k : ℤ) : ℝ) * Parameters.a k = W := by
      dsimp [W, Parameters.a]
      have hknz : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      push_cast
      field_simp [hknz]
    rwa [hka] at h
  change (interior ((1 / 2 : ℝ) • Geometry.D (W ^ 4) T)).Nonempty
  exact Geometry.half_D_interior_nonempty W T hW h0 hWT

/-- For every scale `q ≥ 1` and every `N ≥ fourLayerSize q`, the padded four-layer
signed-grid construction yields a valid `Specification.Configuration N` with
`fourLayerEdgePoly q = 72q^4 + 32q^3 + 24q^2 + 13q + 3` unordered unit-distance pairs. -/
noncomputable def fourLayerConfiguration (q N : ℕ) (hq : 1 ≤ q)
    (hgrid : fourLayerSize q ≤ N) :
    Specification.Configuration N := by
  classical
  let k := 3 * q
  let a := Parameters.a k
  let b := Parameters.b k
  let η := Parameters.eta k
  let C : Set Plane := (1 / 2 : ℝ) • signedBody q
  let X₀ : Finset Plane := fourLayerCenters q a b η
  let X : Finset Plane := Padding.paddedCenters X₀ (N - X₀.card)
  let E : Finset (Finset Plane) := fourLayerUnorderedEdges q a b η
  have hk : 1 ≤ k := scale3q_pos q hq
  have ha : 0 < a := Parameters.a_pos k hk
  have hb : 0 < b := Parameters.b_pos k hk
  have hη : 0 < η := Parameters.eta_pos k hk
  have hlayer : ((4 * q ^ 2 : ℕ) : ℝ) * b < 1 := fourLayer_height_lt_one q hq
  have hX₀_card : X₀.card = fourLayerSize q :=
    fourLayerCenters_card q a b η ha hb hη.le hlayer
  have hbounds : ∀ x ∈ X₀, 0 ≤ x 0 ∧ x 0 ≤ 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨idx, -, rfl⟩
    have hb0 := fourLayerCenter_x_bounds idx a b η ha.le
    have hka : ((3 * q : ℕ) : ℝ) * a = Parameters.W k := by
      dsimp [a, Parameters.a, k]
      have hknz : (3 * q : ℝ) ≠ 0 := by exact_mod_cast (by omega : 3 * q ≠ 0)
      push_cast
      field_simp [hknz]
    rw [hka] at hb0
    exact ⟨hb0.1, hb0.2.trans (Parameters.W_le_one k hk)⟩
  have hXlow : ∀ x ∈ X₀, 0 ≤ x 0 := fun x hx => (hbounds x hx).1
  have hXhigh : ∀ x ∈ X₀, x 0 ≤ 1 := fun x hx => (hbounds x hx).2
  have hXle : X₀.card ≤ N := by rw [hX₀_card]; exact hgrid
  have hXcard : X.card = N := Padding.paddedCenters_card_exact X₀ hXhigh hXle
  have hDhalf : ∀ z ∈ signedBody q, |z 0| ≤ 1 / 2 := by
    intro z hz
    have hbox := (signedBody_box q hq) z hz
    let W := Parameters.W k
    have hW0 : 0 ≤ W := (Parameters.W_pos k hk).le
    have hW1 : W ≤ 1 := Parameters.W_le_one k hk
    have hW3 : W ^ 3 ≤ 1 := by
      nlinarith [mul_nonneg hW0 (sub_nonneg.mpr hW1),
        mul_nonneg (sq_nonneg W) (sub_nonneg.mpr hW1)]
    dsimp [W, k] at hW3
    linarith [hbox.1]
  have hold_diff : ∀ x ∈ X₀, ∀ y ∈ X₀, x ≠ y → y - x ∉ signedBody q := by
    intro x hx y hy hxy
    exact fourLayerCenters_diff_not_mem_of_box (signedBody q)
      (signedBody_box q hq) hx hy hxy ha hb hη.le
      (Parameters.cap_width_lt_a k hk) (Parameters.eta_lt_b k hk) hlayer
  have hdiff : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → y - x ∉ signedBody q :=
    Padding.padded_differences_excluded (signedBody q) X₀ (N - X₀.card)
      hDhalf hXlow hXhigh hold_diff
  have hCnonempty : C.Nonempty := by
    have h0 : (0 : ℝ) ∈ Parameters.signedT k := by
      have h := Parameters.int_step_mem_signedT k 0 (by omega) (by omega)
      simpa using h
    obtain ⟨z, hz⟩ := Geometry.D_nonempty _ _ ⟨0, h0⟩
    exact ⟨(1 / 2 : ℝ) • z, Set.smul_mem_smul_set hz⟩
  refine {
    C := C
    compact := half_body_isCompact (signedBody q) (Geometry.D_compact _ _)
    convex := half_body_convex (signedBody q) (Geometry.D_convex _ _)
    nonempty := hCnonempty
    interior_nonempty := signedHalfBody_interior_nonempty q hq
    X := X
    cardinality := hXcard
    disjoint := ?_
    edges := E
    edges_good := ?_
  }
  · intro x hx y hy hne
    exact half_body_translates_disjoint_of_diff_not_mem (signedBody q)
      (Geometry.D_convex _ _) (signedBody_symmetric q) (hdiff x hx y hy hne)
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, -, rfl⟩
    let p := fourLayerPlaneEdge q a b η e
    have hx0 : p.1 ∈ X₀ := Finset.mem_image.mpr ⟨(fourLayerIndexedEdge e).1, Finset.mem_univ _, rfl⟩
    have hy0 : p.2 ∈ X₀ := Finset.mem_image.mpr ⟨(fourLayerIndexedEdge e).2, Finset.mem_univ _, rfl⟩
    have hne : p.1 ≠ p.2 := by
      intro heq
      have hidx := fourLayerCenter_injective q a b η ha hb hη.le hlayer heq
      have hl := congrArg (fun idx : FourLayerIndex q => idx.1.val) hidx
      dsimp [fourLayerIndexedEdge] at hl
      omega
    refine ⟨p.1, p.2, hne, rfl, Finset.mem_union_left _ hx0,
      Finset.mem_union_left _ hy0, fourLayer_edge_distance_one q hq e⟩

theorem fourLayerConfiguration_edges_card (q N : ℕ) (hq : 1 ≤ q)
    (hgrid : fourLayerSize q ≤ N) :
    (fourLayerConfiguration q N hq hgrid).edges.card = fourLayerEdgePoly q := by
  have hk := scale3q_pos q hq
  exact fourLayerUnorderedEdges_card q
    (Parameters.a (3 * q)) (Parameters.b (3 * q)) (Parameters.eta (3 * q))
    (Parameters.a_pos (3 * q) hk) (Parameters.b_pos (3 * q) hk)
    (Parameters.eta_pos (3 * q) hk).le (fourLayer_height_lt_one q hq)

theorem scale_lt_fourLayerSize (q : ℕ) : q < fourLayerSize q := by
  unfold fourLayerSize
  omega

def chosenFourLayerScale (N : ℕ) : ℕ :=
  Nat.findGreatest (fun q => fourLayerSize q ≤ N) N

theorem chosenFourLayerScale_bounds {q₀ N : ℕ} (hN : fourLayerSize q₀ ≤ N) :
    q₀ ≤ chosenFourLayerScale N ∧
      fourLayerSize (chosenFourLayerScale N) ≤ N ∧
      N < fourLayerSize (chosenFourLayerScale N + 1) := by
  let q := chosenFourLayerScale N
  have hstart : q₀ ≤ N := by
    have hlt := scale_lt_fourLayerSize q₀
    omega
  have hq₀ : q₀ ≤ q := by
    dsimp [q, chosenFourLayerScale]
    exact Nat.le_findGreatest hstart hN
  have hq : fourLayerSize q ≤ N := by
    change fourLayerSize (Nat.findGreatest (fun t => fourLayerSize t ≤ N) N) ≤ N
    exact Nat.findGreatest_spec (P := fun t => fourLayerSize t ≤ N) hstart hN
  have hlt : q < N := lt_of_lt_of_le (scale_lt_fourLayerSize q) hq
  have hnext : N < fourLayerSize (q + 1) := by
    have hnot : ¬ fourLayerSize (q + 1) ≤ N := by
      change ¬ fourLayerSize (chosenFourLayerScale N + 1) ≤ N
      apply Nat.findGreatest_is_greatest (P := fun t => fourLayerSize t ≤ N)
      · change chosenFourLayerScale N < chosenFourLayerScale N + 1
        omega
      · omega
    omega
  exact ⟨hq₀, hq, hnext⟩

theorem next_fourLayerSize_le_49_cube (q : ℕ) (hq : 162 ≤ q) :
    fourLayerSize (q + 1) ≤ 49 * q ^ 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 162 := ⟨q - 162, by omega⟩
  have hid : 49 * (t + 162) ^ 3 =
      fourLayerSize (t + 162 + 1) + (t ^ 3 + 326 * t ^ 2 + 26704 * t + 21952) := by
    unfold fourLayerSize
    ring
  omega

/-- For every `N ≥ fourLayerSize 162`, `N^(5/4) < h(N)` (answering the highlighted
Erdős–Pach superlinear question with `c = 1/4` directly from the four-layer grid). -/
theorem h_strict_quarter_from_162 (N : ℕ) (hN : fourLayerSize 162 ≤ N) :
    (N : ℝ) ^ ((5 : ℝ) / 4) < (Extremal.h N : ℝ) := by
  obtain ⟨hq162, hgrid, hnext⟩ := chosenFourLayerScale_bounds hN
  let q := chosenFourLayerScale N
  have hq1 : 1 ≤ q := by omega
  let config := fourLayerConfiguration q N hq1 hgrid
  have hE : config.edges.card = fourLayerEdgePoly q :=
    fourLayerConfiguration_edges_card q N hq1 hgrid
  have hle_h : (fourLayerEdgePoly q : ℝ) ≤ (Extremal.h N : ℝ) := by
    rw [← hE]
    exact_mod_cast Extremal.configuration_edges_le_h config
  have hcoarse : N < 49 * q ^ 3 :=
    lt_of_lt_of_le hnext (next_fourLayerSize_le_49_cube q hq162)
  have hpow5 : N ^ 5 < (49 * q ^ 3) ^ 5 := by gcongr
  have hJ : 72 * q ^ 4 < fourLayerEdgePoly q := by
    unfold fourLayerEdgePoly; omega
  have hJ4 : (72 * q ^ 4) ^ 4 < (fourLayerEdgePoly q) ^ 4 := by gcongr
  have hq15 : 0 < q ^ 15 := by positivity
  have hnum : 49 ^ 5 < 72 ^ 4 * q := by omega
  have hmul : 49 ^ 5 * q ^ 15 < 72 ^ 4 * q * q ^ 15 :=
    Nat.mul_lt_mul_of_pos_right hnum hq15
  have hN5 : N ^ 5 < (fourLayerEdgePoly q) ^ 4 := by
    calc
      N ^ 5 < (49 * q ^ 3) ^ 5 := hpow5
      _ = 49 ^ 5 * q ^ 15 := by ring
      _ < 72 ^ 4 * q * q ^ 15 := hmul
      _ = (72 * q ^ 4) ^ 4 := by ring
      _ < (fourLayerEdgePoly q) ^ 4 := hJ4
  have hR : (N : ℝ) ^ 5 < ((fourLayerEdgePoly q : ℝ)) ^ 4 := by
    exact_mod_cast hN5
  have hroot : ((N : ℝ) ^ ((5 : ℝ) / 4)) ^ 4 = (N : ℝ) ^ 5 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N) ((5 : ℝ) / 4) 4]
    norm_num [Real.rpow_natCast]
  have hlt_J : (N : ℝ) ^ ((5 : ℝ) / 4) < (fourLayerEdgePoly q : ℝ) := by
    by_contra hnot
    have hle : (fourLayerEdgePoly q : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 4) :=
      le_of_not_gt hnot
    have hle4 : ((fourLayerEdgePoly q : ℝ)) ^ 4 ≤
        ((N : ℝ) ^ ((5 : ℝ) / 4)) ^ 4 := by gcongr
    rw [hroot] at hle4
    exact (not_le_of_gt hR) hle4
  exact lt_of_lt_of_le hlt_J hle_h

/-- Affirmative proof of the exact `FormalConjectures.ErdosProblems.956` superlinear statement:
there exists `c > 0` (namely `c = 1/4`) such that `n^(1 + c) < h(n)` for all sufficiently
large `n`. -/
theorem erdos_956_superlinear :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + c) < (Extremal.h n : ℝ) := by
  refine ⟨1 / 4, by norm_num, Filter.eventually_atTop.mpr ⟨fourLayerSize 162, ?_⟩⟩
  intro n hn
  have hexp : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
  rw [hexp]
  exact h_strict_quarter_from_162 n hn

end FourLayer
/-! ### Upstream module `Solution.lean` -/

/-!
# Erdős Problem 956: complete proved endpoints

This module proves the five independent targets in `Erdos956.Palomar` together
with the literal `Erdos956.erdos_956` declaration.
-/

namespace Palomar

open _root_.Filter

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Minimum Euclidean distance between the sets $C+x$ and $C+y$. -/
noncomputable def translateDistance (C : Set Plane) (x y : Plane) : ℝ :=
  ⨅ c : C, ⨅ d : C, dist (c.1 + x) (d.1 + y)

/-- A family of pairwise disjoint translates of one nonempty compact convex set. -/
def IsConfiguration (C : Set Plane) (X : Finset Plane) : Prop :=
  C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint ((· + x) '' C) ((· + y) '' C)

open scoped Classical in
/-- The unordered pairs of distinct centers whose translates have set-distance one. -/
noncomputable def unitPairs (C : Set Plane) (X : Finset Plane) : Finset (Finset Plane) :=
  (X.powersetCard 2).filter fun e =>
    ∃ x y : Plane, x ≠ y ∧ e = {x, y} ∧ translateDistance C x y = 1

/-- The maximum number of unordered unit-distance pairs among $n$ disjoint convex translates. -/
noncomputable def h (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Set Plane, ∃ X : Finset Plane,
    X.card = n ∧ IsConfiguration C X ∧ (unitPairs C X).card = m}

/-- Direct affirmative solution to the Erdős–Pach superlinear question:
there exists $c > 0$ such that $n^{1+c} < h(n)$ for all sufficiently large $n$. -/
theorem erdos_956_superlinear :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + c) < (h n : ℝ) :=
  Erdos956.FourLayer.erdos_956_superlinear

/-- Elaborated Formal Conjectures `True ↔` form of Erdős Problem 956. -/
theorem erdos_956 : True ↔
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + c) < (h n : ℝ) :=
  ⟨fun _ => erdos_956_superlinear, fun _ => True.intro⟩

end Palomar
section

open _root_.Filter

/-- Erdős Problem 956: for some `c > 0`, `h(n) > n ^ (1 + c)` for all sufficiently large `n`. -/
theorem erdos_956 :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + c) < (Erdos956.Extremal.h n : ℝ) :=
  Erdos956.Palomar.erdos_956.mp True.intro

end

#print axioms erdos_956
-- 'Erdos956.erdos_956' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos956
