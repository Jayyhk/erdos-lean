import Mathlib

namespace Erdos130

/-
# Erdős Problem 130

Let $A\subset\mathbb{R}^2$ be an infinite set which contains no three points on a line and no four
points on a circle. Consider the graph with vertices the points in $A$, where two vertices are
joined by an edge if and only if they are an integer distance apart. How large can the chromatic
number and clique number of this graph be? In particular, can the chromatic number be infinite?

The chromatic number **can be infinite**. `erdos_130` gives such a set $A$ whose graph has no proper
colouring with finitely many colours. It does not address the clique number.

Formalised by Will Blair in `williamjblair/lean-proofs` (`starfleet/erdos-130/Research/Basic.lean`);
the 9 modules forming its import closure are flattened here in dependency order, with the `module`
and `public` keywords removed. The final theorem is named `erdos_130` (upstream
`erdos130_infinite_chromatic`). Upstream uses Lean 4.31.0; the proof is compiled here with Lean
4.36.0. Two proof steps were adjusted for it. No mathematical content is changed.

Declarations that `erdos_130` does not depend on have been removed.
-/
/-! ### Upstream module `Research/Defs.lean` -/

/-! Definitions faithfully encoding Erdős Problem 130. -/

abbrev Point := ℝ × ℝ

def sqDist (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def Collinear (p q r : Point) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

def Concyclic4 (p q r s : Point) : Prop :=
  ∃ o : Point,
    sqDist o p = sqDist o q ∧
    sqDist o p = sqDist o r ∧
    sqDist o p = sqDist o s

def GeneralPosition (A : Set Point) : Prop :=
  (∀ ⦃p q r⦄, p ∈ A → q ∈ A → r ∈ A →
      p ≠ q → p ≠ r → q ≠ r → ¬ Collinear p q r) ∧
  (∀ ⦃p q r s⦄, p ∈ A → q ∈ A → r ∈ A → s ∈ A →
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      ¬ Concyclic4 p q r s)

def Adjacent (p q : Point) : Prop :=
  p ≠ q ∧ ∃ n : ℕ, 0 < n ∧ sqDist p q = (n : ℝ) ^ 2

def HasKColoring (A : Set Point) (k : ℕ) : Prop :=
  ∃ color : A → Fin k,
    ∀ x y : A, Adjacent x.1 y.1 → color x ≠ color y

/-! ### Upstream module `Research/Circles.lean` -/

/-!
# Circle inversion and coaxial triples

Algebraic infrastructure for the circle-tangency approach to Erdős Problem 130.
-/

/-- A (not necessarily positive-radius) circle datum. -/
structure Circle where
  center : Point
  radius : ℝ

namespace Circle

/-- Constant term of the normalized circle equation
`X²+Y²-2 c₁ X-2 c₂ Y+q=0`. -/
def q (C : Circle) : ℝ := C.center.1 ^ 2 + C.center.2 ^ 2 - C.radius ^ 2

/-- Determinant of three columns of scalar-valued circle data. -/
def detCols (f g h : Circle → ℝ) (A B C : Circle) : ℝ :=
  f A * (g B * h C - g C * h B) -
  g A * (f B * h C - f C * h B) +
  h A * (f B * g C - f C * g B)

/-- Three normalized circle-equation vectors span a projective line.  For
ordinary distinct circles this is the standard algebraic definition of a
coaxial triple. -/
def Coaxial3 (A B C : Circle) : Prop :=
  detCols (fun _ => 1) (fun Z => Z.center.1) (fun Z => Z.center.2) A B C = 0 ∧
  detCols (fun _ => 1) (fun Z => Z.center.1) q A B C = 0 ∧
  detCols (fun _ => 1) (fun Z => Z.center.2) q A B C = 0 ∧
  detCols (fun Z => Z.center.1) (fun Z => Z.center.2) q A B C = 0

/-- Algebraic external tangency: center distance is the square of the sum of
radii.  Positivity/distinctness can be imposed separately when needed. -/
def ExternallyTangent (A B : Circle) : Prop :=
  sqDist A.center B.center = (A.radius + B.radius) ^ 2

/-- Power of an inversion center with respect to a circle. -/
def inversionDenom (O : Point) (C : Circle) : ℝ :=
  sqDist C.center O - C.radius ^ 2

/-- Center of the image circle under unit inversion about `O`, relative to `O`.
The actual image center is obtained by adding `O`; common translation is
irrelevant to collinearity and concyclicity. -/
noncomputable def inverseRelativeCenter (O : Point) (C : Circle) : Point :=
  ((C.center.1 - O.1) / inversionDenom O C,
   (C.center.2 - O.2) / inversionDenom O C)

/-- Oriented area determinant of three points. -/
def orient (p₁ p₂ p₃ : Point) : ℝ :=
  p₁.1 * (p₂.2 - p₃.2) - p₁.2 * (p₂.1 - p₃.1) +
    (p₂.1 * p₃.2 - p₃.1 * p₂.2)

/-- The determinant criterion agrees with the pinned collinearity definition. -/
theorem collinear_iff_orient_eq_zero (p₁ p₂ p₃ : Point) :
    Collinear p₁ p₂ p₃ ↔ orient p₁ p₂ p₃ = 0 := by
  simp only [Collinear, orient]
  constructor <;> intro h <;> nlinarith [h]

/-- Inversion preserves the external-tangency equation with signed transformed
radii.  Depending on denominator signs this is external or internal tangency for
the ordinary positive image radii; in either case the transformed center
distance is rational whenever the input data and inversion center are rational. -/
theorem sqDist_inverseRelativeCenter_of_externallyTangent (O : Point)
    (A B : Circle) (hA : inversionDenom O A ≠ 0)
    (hB : inversionDenom O B ≠ 0) (ht : ExternallyTangent A B) :
    sqDist (inverseRelativeCenter O A) (inverseRelativeCenter O B) =
      (A.radius / inversionDenom O A + B.radius / inversionDenom O B) ^ 2 := by
  simp only [ExternallyTangent, sqDist] at ht ⊢
  simp only [inverseRelativeCenter]
  field_simp [hA, hB]
  have hDA : inversionDenom O A =
      (A.center.1 - O.1)^2 + (A.center.2 - O.2)^2 - A.radius^2 := by
    simp only [inversionDenom, sqDist]
  have hDB : inversionDenom O B =
      (B.center.1 - O.1)^2 + (B.center.2 - O.2)^2 - B.radius^2 := by
    simp only [inversionDenom, sqDist]
  rw [hDA, hDB]
  linear_combination
    (((A.center.1 - O.1)^2 + (A.center.2 - O.2)^2 - A.radius^2) *
      ((B.center.1 - O.1)^2 + (B.center.2 - O.2)^2 - B.radius^2)) * ht

/-- The denominator-cleared determinant testing collinearity of three image
circle centers. -/
def clearedInverseCenterTriple (O : Point) (A B C : Circle) : ℝ :=
  detCols (fun Z => Z.center.1 - O.1)
    (fun Z => Z.center.2 - O.2) (inversionDenom O) A B C

/-- Clearing the three inversion denominators gives exactly the oriented-area
determinant of the three relative image centers. -/
theorem clearedInverseCenterTriple_eq_denom_mul_orient (O : Point)
    (A B C : Circle)
    (hA : inversionDenom O A ≠ 0) (hB : inversionDenom O B ≠ 0)
    (hC : inversionDenom O C ≠ 0) :
    clearedInverseCenterTriple O A B C =
      inversionDenom O A * inversionDenom O B * inversionDenom O C *
        orient (inverseRelativeCenter O A) (inverseRelativeCenter O B)
          (inverseRelativeCenter O C) := by
  simp only [clearedInverseCenterTriple, detCols, inverseRelativeCenter, orient]
  field_simp [hA, hB, hC]

/-- Exact coefficient expansion of the inversion-center collinearity
polynomial. -/
theorem clearedInverseCenterTriple_eq (O : Point) (A B C : Circle) :
    clearedInverseCenterTriple O A B C =
      -detCols (fun _ => 1) (fun Z => Z.center.1) (fun Z => Z.center.2) A B C *
          (O.1 ^ 2 + O.2 ^ 2)
      -detCols (fun _ => 1) (fun Z => Z.center.2) q A B C * O.1
      +detCols (fun _ => 1) (fun Z => Z.center.1) q A B C * O.2
      +detCols (fun Z => Z.center.1) (fun Z => Z.center.2) q A B C := by
  simp only [clearedInverseCenterTriple, detCols, inversionDenom, sqDist, q]
  ring

/-- Determinant of four columns of scalar-valued circle data. -/
def det4Cols (f g h j : Circle → ℝ) (A B C D : Circle) : ℝ :=
  f A * detCols g h j B C D - g A * detCols f h j B C D +
    h A * detCols f g j B C D - j A * detCols f g h B C D

/-- The ordinary determinant criterion for four points to lie on a generalized
circle (an ordinary circle or a line). -/
def cyclicDet (p₁ p₂ p₃ p₄ : Point) : ℝ :=
  let N : Point → ℝ := fun p => p.1^2 + p.2^2
  N p₁ * (p₂.1 * (p₃.2 - p₄.2) - p₂.2 * (p₃.1 - p₄.1) +
      (p₃.1 * p₄.2 - p₄.1 * p₃.2)) -
  p₁.1 * (N p₂ * (p₃.2 - p₄.2) - p₂.2 * (N p₃ - N p₄) +
      (N p₃ * p₄.2 - N p₄ * p₃.2)) +
  p₁.2 * (N p₂ * (p₃.1 - p₄.1) - p₂.1 * (N p₃ - N p₄) +
      (N p₃ * p₄.1 - N p₄ * p₃.1)) -
  (N p₂ * (p₃.1 * p₄.2 - p₄.1 * p₃.2) -
    p₂.1 * (N p₃ * p₄.2 - N p₄ * p₃.2) +
    p₂.2 * (N p₃ * p₄.1 - N p₄ * p₃.1))

/-- Four genuinely concyclic points have zero cyclic determinant. -/
theorem cyclicDet_eq_zero_of_concyclic4 {p₁ p₂ p₃ p₄ : Point}
    (h : Concyclic4 p₁ p₂ p₃ p₄) : cyclicDet p₁ p₂ p₃ p₄ = 0 := by
  rcases h with ⟨o, h12, h13, h14⟩
  simp only [sqDist] at h12 h13 h14
  simp only [cyclicDet, orient]
  linear_combination
    (p₁.1 * (p₃.2 - p₄.2) - p₁.2 * (p₃.1 - p₄.1) +
      (p₃.1 * p₄.2 - p₄.1 * p₃.2)) * h12 -
    (p₁.1 * (p₂.2 - p₄.2) - p₁.2 * (p₂.1 - p₄.1) +
      (p₂.1 * p₄.2 - p₄.1 * p₂.2)) * h13 +
    (p₁.1 * (p₂.2 - p₃.2) - p₁.2 * (p₂.1 - p₃.1) +
      (p₂.1 * p₃.2 - p₃.1 * p₂.2)) * h14

/-- Denominator-cleared cyclic determinant of four inverse-circle centers. -/
def clearedInverseCenterQuad (O : Point) (A B C D : Circle) : ℝ :=
  let X : Circle → ℝ := fun Z => Z.center.1 - O.1
  let Y : Circle → ℝ := fun Z => Z.center.2 - O.2
  let P : Circle → ℝ := inversionDenom O
  det4Cols (fun Z => X Z ^ 2 + Y Z ^ 2)
    (fun Z => X Z * P Z) (fun Z => Y Z * P Z) (fun Z => P Z ^ 2)
    A B C D

/-- A four-cycle of determinant rows changes the sign. -/
theorem det4Cols_rotate (f g h j : Circle → ℝ) (A B C D : Circle) :
    det4Cols f g h j B C D A = -det4Cols f g h j A B C D := by
  simp only [det4Cols, detCols]
  ring

/-- The even row permutation `(A,B,C,D) ↦ (A,C,D,B)` preserves the determinant. -/
theorem det4Cols_cycle_last_three (f g h j : Circle → ℝ) (A B C D : Circle) :
    det4Cols f g h j A C D B = det4Cols f g h j A B C D := by
  simp only [det4Cols, detCols]
  ring

/-- Row-permutation laws for the cleared four-circle determinant. -/
theorem clearedInverseCenterQuad_rotate (O : Point) (A B C D : Circle) :
    clearedInverseCenterQuad O B C D A =
      -clearedInverseCenterQuad O A B C D := by
  simp only [clearedInverseCenterQuad]
  apply det4Cols_rotate

theorem clearedInverseCenterQuad_cycle_last_three (O : Point) (A B C D : Circle) :
    clearedInverseCenterQuad O A C D B =
      clearedInverseCenterQuad O A B C D := by
  simp only [clearedInverseCenterQuad]
  apply det4Cols_cycle_last_three

/-- Laplace expansion when the last row has only its first entry nonzero. -/
theorem det4Cols_last_only (f g h j : Circle → ℝ) (A B C D : Circle)
    (hg : g D = 0) (hh : h D = 0) (hj : j D = 0) :
    det4Cols f g h j A B C D = -f D * detCols g h j A B C := by
  simp only [det4Cols, detCols, hg, hh, hj]
  ring

/-- Factoring one common scalar from each of three determinant rows. -/
theorem detCols_row_factors (f g p : Circle → ℝ) (A B C : Circle) :
    detCols (fun Z => f Z * p Z) (fun Z => g Z * p Z)
      (fun Z => p Z ^ 2) A B C =
      p A * p B * p C * detCols f g p A B C := by
  simp only [detCols]
  ring

/-- On the inversion circle of `D`, the four-circle determinant factors as
the product of the other three denominators and their triple determinant. -/
theorem clearedInverseCenterQuad_on_circle (O : Point) (A B C D : Circle)
    (hD : inversionDenom O D = 0) :
    clearedInverseCenterQuad O A B C D =
      -D.radius ^ 2 * inversionDenom O A * inversionDenom O B *
        inversionDenom O C * clearedInverseCenterTriple O A B C := by
  let X : Circle → ℝ := fun Z => Z.center.1 - O.1
  let Y : Circle → ℝ := fun Z => Z.center.2 - O.2
  let P : Circle → ℝ := inversionDenom O
  change det4Cols (fun Z => X Z ^ 2 + Y Z ^ 2)
      (fun Z => X Z * P Z) (fun Z => Y Z * P Z) (fun Z => P Z ^ 2)
      A B C D = _
  rw [det4Cols_last_only, detCols_row_factors]
  · change -(X D ^ 2 + Y D ^ 2) * (P A * P B * P C *
        detCols X Y P A B C) = _
    have hnorm : X D ^ 2 + Y D ^ 2 = D.radius ^ 2 := by
      dsimp [P, X, Y]
      simp only [inversionDenom, sqDist] at hD
      linarith
    rw [hnorm]
    change -D.radius ^ 2 * (inversionDenom O A * inversionDenom O B *
      inversionDenom O C * clearedInverseCenterTriple O A B C) = _
    ring
  · simp [P, hD]
  · simp [P, hD]
  · simp [P, hD]

/-- Clearing all four inversion denominators gives the actual cyclic determinant
of the relative image centers. -/
theorem clearedInverseCenterQuad_eq_denom_mul_cyclicDet (O : Point)
    (A B C D : Circle)
    (hA : inversionDenom O A ≠ 0) (hB : inversionDenom O B ≠ 0)
    (hC : inversionDenom O C ≠ 0) (hD : inversionDenom O D ≠ 0) :
    clearedInverseCenterQuad O A B C D =
      (inversionDenom O A)^2 * (inversionDenom O B)^2 *
      (inversionDenom O C)^2 * (inversionDenom O D)^2 *
      cyclicDet (inverseRelativeCenter O A) (inverseRelativeCenter O B)
        (inverseRelativeCenter O C) (inverseRelativeCenter O D) := by
  simp only [clearedInverseCenterQuad, det4Cols, detCols,
    inverseRelativeCenter, cyclicDet]
  field_simp [hA, hB, hC, hD]
  <;> ring

/-- Inversive Lorentz bilinear form on normalized circle-equation vectors. -/
def inversiveInner (A B : Circle) : ℝ :=
  q A + q B - 2 * A.center.1 * B.center.1 - 2 * A.center.2 * B.center.2

theorem inversiveInner_comm (A B : Circle) :
    inversiveInner A B = inversiveInner B A := by
  simp only [inversiveInner]
  ring

@[simp] theorem inversiveInner_self (A : Circle) :
    inversiveInner A A = -2 * A.radius ^ 2 := by
  simp only [inversiveInner, q]
  ring

set_option maxHeartbeats 1000000 in
/-- Gram determinant identity for four circle-equation vectors.  The form has
signature `(1,3)`, reflected by the negative constant on the right. -/
theorem inversive_gram_det (A B C D : Circle) :
    det4Cols (fun Z => inversiveInner Z A) (fun Z => inversiveInner Z B)
      (fun Z => inversiveInner Z C) (fun Z => inversiveInner Z D) A B C D =
      -4 * (det4Cols (fun _ => 1) (fun Z => Z.center.1)
        (fun Z => Z.center.2) q A B C D) ^ 2 := by
  simp only [det4Cols, detCols, inversiveInner, q]
  ring

set_option maxHeartbeats 1000000 in
/-- Four positive-radius circle vectors cannot be pairwise orthogonal for the
inversive Lorentz form. -/
theorem not_four_pairwise_inversiveOrthogonal (A B C D : Circle)
    (hA : 0 < A.radius) (hB : 0 < B.radius)
    (hC : 0 < C.radius) (hD : 0 < D.radius)
    (hAB : inversiveInner A B = 0) (hAC : inversiveInner A C = 0)
    (hAD : inversiveInner A D = 0) (hBC : inversiveInner B C = 0)
    (hBD : inversiveInner B D = 0) (hCD : inversiveInner C D = 0) : False := by
  have hBA : inversiveInner B A = 0 := by
    rw [inversiveInner]
    rw [inversiveInner] at hAB
    linarith
  have hCA : inversiveInner C A = 0 := by
    rw [inversiveInner]
    rw [inversiveInner] at hAC
    linarith
  have hDA : inversiveInner D A = 0 := by
    rw [inversiveInner]
    rw [inversiveInner] at hAD
    linarith
  have hCB : inversiveInner C B = 0 := by
    rw [inversiveInner]
    rw [inversiveInner] at hBC
    linarith
  have hDB : inversiveInner D B = 0 := by
    rw [inversiveInner]
    rw [inversiveInner] at hBD
    linarith
  have hDC : inversiveInner D C = 0 := by
    rw [inversiveInner]
    rw [inversiveInner] at hCD
    linarith
  have hgram := inversive_gram_det A B C D
  simp only [det4Cols, detCols] at hgram
  rw [hAB, hAC, hAD, hBA, hBC, hBD, hCA, hCB, hCD, hDA, hDB, hDC] at hgram
  simp only [zero_mul, mul_zero, sub_zero, add_zero,
    inversiveInner_self] at hgram
  have hp : 0 < A.radius ^ 2 * B.radius ^ 2 * C.radius ^ 2 * D.radius ^ 2 := by
    positivity
  nlinarith [sq_nonneg (det4Cols (fun _ => 1) (fun Z => Z.center.1)
    (fun Z => Z.center.2) q A B C D)]

/-- If the inverse-center collinearity locus of `A,B,C` is exactly the circle
`D` (up to a nonzero scalar equation), then `D` is inversively orthogonal to
each of `A,B,C`. -/
theorem orthogonal_of_triple_locus (A B C D : Circle) {μ : ℝ} (hμ : μ ≠ 0)
    (hlocus : ∀ O : Point,
      clearedInverseCenterTriple O A B C = μ * inversionDenom O D) :
    inversiveInner D A = 0 ∧ inversiveInner D B = 0 ∧
      inversiveInner D C = 0 := by
  let m₁ := detCols (fun _ => 1) (fun Z => Z.center.1)
    (fun Z => Z.center.2) A B C
  let m₂ := detCols (fun _ => 1) (fun Z => Z.center.2) q A B C
  let m₃ := detCols (fun _ => 1) (fun Z => Z.center.1) q A B C
  let m₄ := detCols (fun Z => Z.center.1) (fun Z => Z.center.2) q A B C
  have h00 := hlocus (0, 0)
  have h10 := hlocus (1, 0)
  have hm10 := hlocus (-1, 0)
  have h01 := hlocus (0, 1)
  rw [clearedInverseCenterTriple_eq] at h00 h10 hm10 h01
  simp only [inversionDenom, sqDist] at h00 h10 hm10 h01
  have hm1 : m₁ = -μ := by
    dsimp [m₁, m₂, m₃, m₄] at *
    nlinarith [h00, h10, hm10]
  have hm2 : m₂ = 2 * μ * D.center.1 := by
    dsimp [m₁, m₂, m₃, m₄] at *
    nlinarith [h10, hm10]
  have hm3 : m₃ = -2 * μ * D.center.2 := by
    dsimp [m₁, m₂, m₃, m₄] at *
    nlinarith [h00, h01, hm1]
  have hm4 : m₄ = μ * q D := by
    dsimp [m₁, m₂, m₃, m₄]
    simpa [q] using h00
  have hminor (Z : Circle) (hZ : Z = A ∨ Z = B ∨ Z = C) :
      m₄ - Z.center.1 * m₂ + Z.center.2 * m₃ - q Z * m₁ = 0 := by
    rcases hZ with (rfl | rfl | rfl) <;>
      dsimp [m₁, m₂, m₃, m₄] <;> simp only [detCols] <;> ring
  have hprod (Z : Circle) (hZ : Z = A ∨ Z = B ∨ Z = C) :
      μ * inversiveInner D Z = 0 := by
    have hz := hminor Z hZ
    rw [hm1, hm2, hm3, hm4] at hz
    simp only [inversiveInner]
    linear_combination hz
  exact ⟨(mul_eq_zero.mp (hprod A (Or.inl rfl))).resolve_left hμ,
    (mul_eq_zero.mp (hprod B (Or.inr (Or.inl rfl)))).resolve_left hμ,
    (mul_eq_zero.mp (hprod C (Or.inr (Or.inr rfl)))).resolve_left hμ⟩

/-- A triple is coaxial exactly when every inversion leaves its three image
centers collinear (after denominator clearing). -/
theorem coaxial3_iff_cleared_eq_zero (A B C : Circle) :
    Coaxial3 A B C ↔
      ∀ O : Point, clearedInverseCenterTriple O A B C = 0 := by
  rw [Coaxial3]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩ O
    rw [clearedInverseCenterTriple_eq]
    rw [h₁, h₂, h₃, h₄]
    ring
  · intro h
    have h00 := h (0, 0)
    have h10 := h (1, 0)
    have hm10 := h (-1, 0)
    have h01 := h (0, 1)
    rw [clearedInverseCenterTriple_eq] at h00 h10 hm10 h01
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith

end Circle

/-! ### Upstream module `Research/TangencyBooster.lean` -/

/-!
# A Hales--Jewett tangency booster

This file formalizes the exact geometric identities behind the circle-family
chromatic induction.  Generic parameter choices ensuring distinct/nondegenerate
circles are treated separately.
-/

namespace TangencyBooster

open _root_.Combinatorics
open Circle

variable {α ι : Type*} [Fintype ι]

/-- Weighted word evaluation of scalar data on the alphabet. -/
def weighted (γ : ι → ℝ) (f : α → ℝ) (w : ι → α) : ℝ :=
  ∑ i, γ i * f (w i)

/-- Contribution from the fixed coordinates of a combinatorial line. -/
def fixedPart (γ : ι → ℝ) (f : α → ℝ) (l : Line α ι) : ℝ :=
  ∑ i, match l.idxFun i with
    | none => 0
    | some a => γ i * f a

/-- Scale contributed by the active coordinates of a line. -/
def lineScale (γ : ι → ℝ) (l : Line α ι) : ℝ :=
  ∑ i, match l.idxFun i with
    | none => γ i
    | some _ => 0

/-- Every weighted point of a line is its fixed part plus the line scale times
the corresponding alphabet datum. -/
theorem weighted_line (γ : ι → ℝ) (f : α → ℝ) (l : Line α ι) (a : α) :
    weighted γ f (l a) = fixedPart γ f l + lineScale γ l * f a := by
  simp only [weighted, fixedPart, lineScale, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : l.idxFun i with
  | none => simp [Line.coe_apply, h]
  | some b => simp [Line.coe_apply, h]

/-- Weighted center of a word. -/
def wordCenter (γ : ι → ℝ) (F : α → Circle) (w : ι → α) : Point :=
  (weighted γ (fun a => (F a).center.1) w,
   weighted γ (fun a => (F a).center.2) w)

/-- Weighted radius coordinate of a word. -/
def wordRadius (γ : ι → ℝ) (F : α → Circle) (w : ι → α) : ℝ :=
  weighted γ (fun a => (F a).radius) w

/-- Large circle associated with a word. -/
def largeCircle (γ : ι → ℝ) (F : α → Circle) (R : ℝ) (w : ι → α) : Circle where
  center := wordCenter γ F w
  radius := R - wordRadius γ F w

/-- Small circle in the copy attached to a combinatorial line. -/
def smallCircle (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (u : Line α ι → Point) (l : Line α ι) (a : α) : Circle where
  center :=
    let shift := R - fixedPart γ (fun b => (F b).radius) l
    ((wordCenter γ F (l a)).1 + shift * (u l).1,
     (wordCenter γ F (l a)).2 + shift * (u l).2)
  radius := lineScale γ l * (F a).radius

/-- Each large circle on a line is externally tangent to its matched small
circle, provided the chosen direction is a unit vector. -/
theorem matched_externallyTangent (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (u : Line α ι → Point) (hu : ∀ l, (u l).1 ^ 2 + (u l).2 ^ 2 = 1)
    (l : Line α ι) (a : α) :
    ExternallyTangent (largeCircle γ F R (l a)) (smallCircle γ F R u l a) := by
  rw [ExternallyTangent]
  simp only [largeCircle, smallCircle, wordRadius, wordCenter, sqDist]
  rw [weighted_line γ (fun b => (F b).radius) l a]
  have hunit := hu l
  linear_combination
    (R - fixedPart γ (fun b => (F b).radius) l)^2 * hunit

/-- Every old external tangency is reproduced inside each small homothetic copy. -/
theorem small_externallyTangent (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (u : Line α ι → Point) (l : Line α ι) {a b : α}
    (hab : ExternallyTangent (F a) (F b)) :
    ExternallyTangent (smallCircle γ F R u l a) (smallCircle γ F R u l b) := by
  rw [ExternallyTangent] at hab ⊢
  simp only [sqDist] at hab
  simp only [smallCircle, wordCenter, sqDist]
  rw [weighted_line γ (fun z => (F z).center.1) l a,
      weighted_line γ (fun z => (F z).center.1) l b,
      weighted_line γ (fun z => (F z).center.2) l a,
      weighted_line γ (fun z => (F z).center.2) l b]
  linear_combination (lineScale γ l)^2 * hab

/-- An indexed circle family has no proper coloring by `k` colors when tangent
pairs are regarded as edges. -/
def NoKColoring (F : α → Circle) (k : ℕ) : Prop :=
  ∀ color : α → Fin k,
    ∃ a b : α, a ≠ b ∧ ExternallyTangent (F a) (F b) ∧ color a = color b

end TangencyBooster
/-! ### Upstream module `Research/GenericBooster.lean` -/

/-!
# Genericity gates for the Hales--Jewett circle booster

This file develops the finite algebraic selection needed to retain positivity,
distinct centers, absence of internal tangencies, and absence of coaxial triples.
-/

namespace Circle
namespace GenericBooster

open TangencyBooster

/-- The signed squared gap from internal tangency. -/
def internalGap (A B : Circle) : ℝ :=
  sqDist A.center B.center - (A.radius - B.radius) ^ 2

/-- The finite-family genericity package used by the induction. -/
def GoodFamily {α : Type*} (F : α → Circle) : Prop :=
  (∀ a, 0 < (F a).radius) ∧
  Function.Injective (fun a => (F a).center) ∧
  (∀ ⦃a b⦄, a ≠ b → internalGap (F a) (F b) ≠ 0) ∧
  (∀ v : Fin 3 → α, Function.Injective v →
    ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2)))

/-- Two-coordinate Minkowski sum followed by the large-circle radius rule. -/
def cornerCircle (t R : ℝ) (A C : Circle) : Circle where
  center := (t * A.center.1 + C.center.1, t * A.center.2 + C.center.2)
  radius := R - (t * A.radius + C.radius)

/-- Center-area determinant of the three corners `(A+C),(A+D),(B+C)`. -/
theorem corner_center_det (t R : ℝ) (A B C D : Circle) :
    detCols (fun _ => 1) (fun Z => Z.center.1) (fun Z => Z.center.2)
      (cornerCircle t R A C) (cornerCircle t R A D) (cornerCircle t R B C) =
    t * ((D.center.1 - C.center.1) * (B.center.2 - A.center.2) -
      (D.center.2 - C.center.2) * (B.center.1 - A.center.1)) := by
  simp only [detCols, cornerCircle]
  ring

/-- Varying `R` exposes the center/radius cross component in the `1,x,q`
coaxial minor. -/
theorem corner_xq_R_diff (A B C D : Circle) :
    detCols (fun _ => 1) (fun Z => Z.center.1) q
        (cornerCircle 1 1 A C) (cornerCircle 1 1 A D) (cornerCircle 1 1 B C) -
      detCols (fun _ => 1) (fun Z => Z.center.1) q
        (cornerCircle 1 0 A C) (cornerCircle 1 0 A D) (cornerCircle 1 0 B C) =
    2 * ((D.center.1 - C.center.1) * (B.radius - A.radius) -
      (B.center.1 - A.center.1) * (D.radius - C.radius)) := by
  simp only [detCols, cornerCircle, q]
  ring

/-- The analogous `1,y,q` coefficient identity. -/
theorem corner_yq_R_diff (A B C D : Circle) :
    detCols (fun _ => 1) (fun Z => Z.center.2) q
        (cornerCircle 1 1 A C) (cornerCircle 1 1 A D) (cornerCircle 1 1 B C) -
      detCols (fun _ => 1) (fun Z => Z.center.2) q
        (cornerCircle 1 0 A C) (cornerCircle 1 0 A D) (cornerCircle 1 0 B C) =
    2 * ((D.center.2 - C.center.2) * (B.radius - A.radius) -
      (B.center.2 - A.center.2) * (D.radius - C.radius)) := by
  simp only [detCols, cornerCircle, q]
  ring

/-- Exact curvature minor when the two source chords are proportional. -/
theorem corner_xq_of_proportional (t κ : ℝ) (A B C D : Circle)
    (hx : B.center.1 - A.center.1 = κ * (D.center.1 - C.center.1))
    (hy : B.center.2 - A.center.2 = κ * (D.center.2 - C.center.2))
    (hr : B.radius - A.radius = κ * (D.radius - C.radius)) :
    detCols (fun _ => 1) (fun Z => Z.center.1) q
      (cornerCircle t 0 A C) (cornerCircle t 0 A D) (cornerCircle t 0 B C) =
    t * κ * (t * κ - 1) * (D.center.1 - C.center.1) *
      internalGap C D := by
  have bx : B.center.1 = A.center.1 + κ * (D.center.1 - C.center.1) := by linarith
  have hby : B.center.2 = A.center.2 + κ * (D.center.2 - C.center.2) := by linarith
  have br : B.radius = A.radius + κ * (D.radius - C.radius) := by linarith
  simp only [detCols, cornerCircle, q, internalGap, sqDist]
  rw [bx, hby, br]
  ring

theorem corner_yq_of_proportional (t κ : ℝ) (A B C D : Circle)
    (hx : B.center.1 - A.center.1 = κ * (D.center.1 - C.center.1))
    (hy : B.center.2 - A.center.2 = κ * (D.center.2 - C.center.2))
    (hr : B.radius - A.radius = κ * (D.radius - C.radius)) :
    detCols (fun _ => 1) (fun Z => Z.center.2) q
      (cornerCircle t 0 A C) (cornerCircle t 0 A D) (cornerCircle t 0 B C) =
    t * κ * (t * κ - 1) * (D.center.2 - C.center.2) *
      internalGap C D := by
  have bx : B.center.1 = A.center.1 + κ * (D.center.1 - C.center.1) := by linarith
  have hby : B.center.2 = A.center.2 + κ * (D.center.2 - C.center.2) := by linarith
  have br : B.radius = A.radius + κ * (D.radius - C.radius) := by linarith
  simp only [detCols, cornerCircle, q, internalGap, sqDist]
  rw [bx, hby, br]
  ring

/-- The key corner lemma: two nontrivial source chords, one of which is not
Minkowski-null, can be made into a noncoaxial three-corner configuration by
choosing `t,R`. -/
theorem exists_noncoaxial_corner (A B C D : Circle)
    (hAB : A.center ≠ B.center) (hCD : C.center ≠ D.center)
    (hgap : internalGap C D ≠ 0) :
    ∃ t R : ℝ, ¬ Coaxial3 (cornerCircle t R A C)
      (cornerCircle t R A D) (cornerCircle t R B C) := by
  by_contra hn
  push_neg at hn
  have hxy0 := (hn 1 0).1
  rw [corner_center_det] at hxy0
  norm_num at hxy0
  have hxR1 := (hn 1 1).2.1
  have hxR0 := (hn 1 0).2.1
  have hyR1 := (hn 1 1).2.2.1
  have hyR0 := (hn 1 0).2.2.1
  have hxr :
      (D.center.1 - C.center.1) * (B.radius - A.radius) -
        (B.center.1 - A.center.1) * (D.radius - C.radius) = 0 := by
    have hd := corner_xq_R_diff A B C D
    linarith
  have hyr :
      (D.center.2 - C.center.2) * (B.radius - A.radius) -
        (B.center.2 - A.center.2) * (D.radius - C.radius) = 0 := by
    have hd := corner_yq_R_diff A B C D
    linarith
  by_cases hux : D.center.1 - C.center.1 = 0
  · have huy : D.center.2 - C.center.2 ≠ 0 := by
      intro hy
      apply hCD
      apply Prod.ext <;> linarith
    let κ := (B.center.2 - A.center.2) / (D.center.2 - C.center.2)
    have hvy : B.center.2 - A.center.2 = κ * (D.center.2 - C.center.2) := by
      dsimp [κ]
      field_simp
    have hvx : B.center.1 - A.center.1 = κ * (D.center.1 - C.center.1) := by
      rw [hux]
      simp only [mul_zero]
      rw [hux] at hxy0
      simp only [zero_mul, zero_sub] at hxy0
      have hp : (D.center.2 - C.center.2) *
          (B.center.1 - A.center.1) = 0 := by linarith
      exact (mul_eq_zero.mp hp).resolve_left huy
    have hvr : B.radius - A.radius = κ * (D.radius - C.radius) := by
      have hp : (D.center.2 - C.center.2) *
          ((B.radius - A.radius) - κ * (D.radius - C.radius)) = 0 := by
        rw [hvy] at hyr
        linear_combination hyr
      have := (mul_eq_zero.mp hp).resolve_left huy
      linarith
    have hk : κ ≠ 0 := by
      intro hk
      rw [hk] at hvx hvy
      simp only [zero_mul] at hvx hvy
      apply hAB
      apply Prod.ext <;> linarith
    have hy0 := (hn 1 0).2.2.1
    have hy2 := (hn 2 0).2.2.1
    rw [corner_yq_of_proportional 1 κ A B C D hvx hvy hvr] at hy0
    rw [corner_yq_of_proportional 2 κ A B C D hvx hvy hvr] at hy2
    ring_nf at hy0 hy2
    have hz : κ * (D.center.2 - C.center.2) * internalGap C D = 0 := by
      nlinarith [hy0, hy2]
    exact hgap ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hk huy))
  · let κ := (B.center.1 - A.center.1) / (D.center.1 - C.center.1)
    have hvx : B.center.1 - A.center.1 = κ * (D.center.1 - C.center.1) := by
      dsimp [κ]
      field_simp
    have hvy : B.center.2 - A.center.2 = κ * (D.center.2 - C.center.2) := by
      have hp : (D.center.1 - C.center.1) *
          ((B.center.2 - A.center.2) - κ * (D.center.2 - C.center.2)) = 0 := by
        rw [hvx] at hxy0
        linear_combination hxy0
      have := (mul_eq_zero.mp hp).resolve_left hux
      linarith
    have hvr : B.radius - A.radius = κ * (D.radius - C.radius) := by
      have hp : (D.center.1 - C.center.1) *
          ((B.radius - A.radius) - κ * (D.radius - C.radius)) = 0 := by
        rw [hvx] at hxr
        linear_combination hxr
      have := (mul_eq_zero.mp hp).resolve_left hux
      linarith
    have hk : κ ≠ 0 := by
      intro hk
      rw [hk] at hvx hvy
      simp only [zero_mul] at hvx hvy
      apply hAB
      apply Prod.ext <;> linarith
    have hx0 := (hn 1 0).2.1
    have hx2 := (hn 2 0).2.1
    rw [corner_xq_of_proportional 1 κ A B C D hvx hvy hvr] at hx0
    rw [corner_xq_of_proportional 2 κ A B C D hvx hvy hvr] at hx2
    ring_nf at hx0 hx2
    have hz : κ * (D.center.1 - C.center.1) * internalGap C D = 0 := by
      nlinarith [hx0, hx2]
    exact hgap ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hk hux))

/-- A single nonzero coordinate weight recovers the corresponding source circle
up to harmless negation of its radius. -/
theorem largeCircle_single_weight {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : α → Circle) (i : ι) (R : ℝ) (w : ι → α) :
    largeCircle (fun j => if j = i then 1 else 0) F R w =
      { center := (F (w i)).center, radius := R - (F (w i)).radius } := by
  rw [Circle.mk.injEq]
  constructor
  · apply Prod.ext <;> simp [largeCircle, wordCenter, wordRadius, weighted]
  · simp [largeCircle, wordCenter, wordRadius, weighted]

/-- Evaluation of a sum with two distinct supported coordinates. -/
theorem sum_two_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : ι → M) {i j : ι} (hij : i ≠ j) (t : ℝ) :
    (∑ z, if z = i then t • f z else if z = j then f z else 0) =
      t • f i + f j := by
  calc
    _ = ∑ z, ((if i = z then t • f z else 0) + (if j = z then f z else 0)) := by
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hzi : z = i
      · subst z
        simp [hij, Ne.symm hij]
      · have hiz : i ≠ z := Ne.symm hzi
        by_cases hzj : z = j
        · subst z
          simp [hij, Ne.symm hij]
        · have hjz : j ≠ z := Ne.symm hzj
          simp [hzi, hiz, hzj, hjz]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- With two supported weights, a large word circle is exactly a corner circle. -/
theorem largeCircle_two_weights {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : α → Circle) {i j : ι} (hij : i ≠ j) (t R : ℝ) (w : ι → α) :
    largeCircle (fun z => if z = i then t else if z = j then 1 else 0) F R w =
      cornerCircle t R (F (w i)) (F (w j)) := by
  rw [Circle.mk.injEq]
  constructor
  · apply Prod.ext
    · simpa [largeCircle, wordCenter, wordRadius, weighted, cornerCircle,
        smul_eq_mul] using sum_two_support (fun z => (F (w z)).center.1) hij t
    · simpa [largeCircle, wordCenter, wordRadius, weighted, cornerCircle,
        smul_eq_mul] using sum_two_support (fun z => (F (w z)).center.2) hij t
  · simpa [largeCircle, wordCenter, wordRadius, weighted, cornerCircle,
      smul_eq_mul] using sum_two_support (fun z => (F (w z)).radius) hij t

/-- Coaxiality is invariant under the row permutations used below. -/
theorem coaxial3_swap12 (A B C : Circle) : Coaxial3 A B C ↔ Coaxial3 B A C := by
  simp only [Coaxial3, detCols]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h2
    · linear_combination -h3
    · linear_combination -h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h2
    · linear_combination -h3
    · linear_combination -h4

theorem coaxial3_rotate (A B C : Circle) : Coaxial3 A B C ↔ Coaxial3 B C A := by
  simp only [Coaxial3, detCols]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4

/-- Negating a radius does not change the normalized circle equation. -/
def negRadius (A : Circle) : Circle := { center := A.center, radius := -A.radius }

@[simp] theorem q_negRadius (A : Circle) : q (negRadius A) = q A := by
  simp only [q, negRadius]
  ring

theorem coaxial3_negRadius (A B C : Circle) :
    Coaxial3 (negRadius A) (negRadius B) (negRadius C) ↔ Coaxial3 A B C := by
  simp only [Coaxial3, detCols]
  rw [q_negRadius, q_negRadius, q_negRadius]
  rfl

/-- If one coordinate displays three distinct alphabet symbols, a single weight
witnesses noncoaxiality of the corresponding large circles. -/
theorem exists_large_noncoaxial_of_distinct_coordinate {α ι : Type*}
    [Fintype ι] [DecidableEq ι] (F : α → Circle)
    (hnc : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2)))
    (p qword r : ι → α) (i : ι)
    (hpq : p i ≠ qword i) (hpr : p i ≠ r i) (hqr : qword i ≠ r i) :
    ∃ (γ : ι → ℝ) (R : ℝ),
      ¬ Coaxial3 (largeCircle γ F R p) (largeCircle γ F R qword)
        (largeCircle γ F R r) := by
  let v : Fin 3 → α := ![p i, qword i, r i]
  have hvi : Function.Injective v := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [v]
  refine ⟨fun j => if j = i then 1 else 0, 0, ?_⟩
  rw [largeCircle_single_weight F i 0 p,
      largeCircle_single_weight F i 0 qword,
      largeCircle_single_weight F i 0 r]
  simp only [zero_sub]
  change ¬ Coaxial3 (negRadius (F (p i))) (negRadius (F (qword i)))
    (negRadius (F (r i)))
  rw [coaxial3_negRadius]
  simpa [v] using hnc v hvi

/-- Ordered combinatorial case: two words agree at `i`, split at `j`, and the
third word agrees with the first at `j`. -/
theorem exists_large_noncoaxial_of_corner_pattern {α ι : Type*}
    [Fintype ι] [DecidableEq ι] (F : α → Circle)
    (hcent : Function.Injective (fun a => (F a).center))
    (hgap : ∀ ⦃a b⦄, a ≠ b → internalGap (F a) (F b) ≠ 0)
    (p q r : ι → α) {i j : ι} (hpqi : p i = q i) (hpri : p i ≠ r i)
    (hpqj : p j ≠ q j) (hprj : p j = r j) :
    ∃ (γ : ι → ℝ) (R : ℝ),
      ¬ Coaxial3 (largeCircle γ F R p) (largeCircle γ F R q)
        (largeCircle γ F R r) := by
  have hij : i ≠ j := by
    intro h
    subst j
    exact hpqj hpqi
  obtain ⟨t, R, hcorner⟩ := exists_noncoaxial_corner
    (F (p i)) (F (r i)) (F (p j)) (F (q j))
    (fun h => hpri (hcent h)) (fun h => hpqj (hcent h)) (hgap hpqj)
  let γ : ι → ℝ := fun z => if z = i then t else if z = j then 1 else 0
  refine ⟨γ, R, ?_⟩
  rw [show largeCircle γ F R p = cornerCircle t R (F (p i)) (F (p j)) by
        exact largeCircle_two_weights F hij t R p,
      show largeCircle γ F R q = cornerCircle t R (F (q i)) (F (q j)) by
        exact largeCircle_two_weights F hij t R q,
      show largeCircle γ F R r = cornerCircle t R (F (r i)) (F (r j)) by
        exact largeCircle_two_weights F hij t R r]
  rw [← hpqi, ← hprj]
  exact hcorner

/-- If two words agree in one coordinate but are distinct as words, a second
coordinate either gives three distinct symbols or the corner pattern above. -/
theorem exists_large_noncoaxial_of_equal_pair {α ι : Type*}
    [Fintype ι] [DecidableEq ι] (F : α → Circle)
    (hcent : Function.Injective (fun a => (F a).center))
    (hgap : ∀ ⦃a b⦄, a ≠ b → internalGap (F a) (F b) ≠ 0)
    (hnc : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2)))
    (p qword r : ι → α) (hpq : p ≠ qword) (i : ι)
    (hpqi : p i = qword i) (hpri : p i ≠ r i) :
    ∃ (γ : ι → ℝ) (R : ℝ),
      ¬ Coaxial3 (largeCircle γ F R p) (largeCircle γ F R qword)
        (largeCircle γ F R r) := by
  have hex : ∃ j, p j ≠ qword j := by
    by_contra hn
    push_neg at hn
    apply hpq
    funext j
    exact hn j
  obtain ⟨j, hpqj⟩ := hex
  by_cases hprj : p j = r j
  · exact exists_large_noncoaxial_of_corner_pattern F hcent hgap
      p qword r hpqi hpri hpqj hprj
  · by_cases hqrj : qword j = r j
    · obtain ⟨γ, R, h⟩ := exists_large_noncoaxial_of_corner_pattern F hcent hgap
        qword p r hpqi.symm (fun he => hpri (hpqi.trans he))
        (Ne.symm hpqj) hqrj
      exact ⟨γ, R, fun hc => h ((coaxial3_swap12 _ _ _).mp hc)⟩
    · exact exists_large_noncoaxial_of_distinct_coordinate F hnc
        p qword r j hpqj hprj hqrj

/-- Every three distinct words have some weights and `R` for which their large
circles are noncoaxial.  This is the nonidentity lemma needed for simultaneous
algebraic parameter avoidance. -/
theorem exists_large_noncoaxial {α ι : Type*}
    [Fintype ι] [DecidableEq ι] (F : α → Circle)
    (hcent : Function.Injective (fun a => (F a).center))
    (hgap : ∀ ⦃a b⦄, a ≠ b → internalGap (F a) (F b) ≠ 0)
    (hnc : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2)))
    (v : Fin 3 → (ι → α)) (hvi : Function.Injective v) :
    ∃ (γ : ι → ℝ) (R : ℝ),
      ¬ Coaxial3 (largeCircle γ F R (v 0)) (largeCircle γ F R (v 1))
        (largeCircle γ F R (v 2)) := by
  have hw02 : v 0 ≠ v 2 := fun h =>
    (show (0 : Fin 3) ≠ 2 by decide) (hvi h)
  have hex : ∃ i, v 0 i ≠ v 2 i := by
    by_contra hn
    push_neg at hn
    apply hw02
    funext i
    exact hn i
  obtain ⟨i, hi02⟩ := hex
  by_cases hi01 : v 0 i = v 1 i
  · have hw01 : v 0 ≠ v 1 := fun h =>
      (show (0 : Fin 3) ≠ 1 by decide) (hvi h)
    exact exists_large_noncoaxial_of_equal_pair F hcent hgap hnc
      (v 0) (v 1) (v 2) hw01 i hi01 hi02
  · by_cases hi12 : v 1 i = v 2 i
    · have hw12 : v 1 ≠ v 2 := fun h =>
        (show (1 : Fin 3) ≠ 2 by decide) (hvi h)
      obtain ⟨γ, R, h⟩ := exists_large_noncoaxial_of_equal_pair F hcent hgap hnc
        (v 1) (v 2) (v 0) hw12 i hi12 (Ne.symm hi01)
      exact ⟨γ, R, fun hc => h ((coaxial3_rotate _ _ _).mp hc)⟩
    · exact exists_large_noncoaxial_of_distinct_coordinate F hnc
        (v 0) (v 1) (v 2) i hi01 hi02 hi12

open MvPolynomial

noncomputable section

/-- Polynomial parameter indices: `none` is `R`, and `some i` is `γᵢ`. -/
abbrev LargeParam (ι : Type*) := Option ι

def gammaPoly {ι : Type*} (i : ι) : MvPolynomial (LargeParam ι) ℝ := X (some i)
def RPoly {ι : Type*} : MvPolynomial (LargeParam ι) ℝ := X none

variable {α ι : Type*} [Fintype ι]

/-- Polynomial coordinates of a large word circle. -/
def largeXPoly (F : α → Circle) (w : ι → α) : MvPolynomial (LargeParam ι) ℝ :=
  ∑ i, gammaPoly i * C (F (w i)).center.1

def largeYPoly (F : α → Circle) (w : ι → α) : MvPolynomial (LargeParam ι) ℝ :=
  ∑ i, gammaPoly i * C (F (w i)).center.2

def largeRadiusPoly (F : α → Circle) (w : ι → α) : MvPolynomial (LargeParam ι) ℝ :=
  RPoly - ∑ i, gammaPoly i * C (F (w i)).radius

def largeQPoly (F : α → Circle) (w : ι → α) : MvPolynomial (LargeParam ι) ℝ :=
  largeXPoly F w ^ 2 + largeYPoly F w ^ 2 - largeRadiusPoly F w ^ 2

/-- Evaluating the polynomial circle data recovers `largeCircle`. -/
@[simp] theorem eval_largeXPoly (x : LargeParam ι → ℝ) (F : α → Circle)
    (w : ι → α) :
    MvPolynomial.eval x (largeXPoly F w) =
      (largeCircle (fun i => x (some i)) F (x none) w).center.1 := by
  simp [largeXPoly, gammaPoly, largeCircle, wordCenter, weighted]

@[simp] theorem eval_largeYPoly (x : LargeParam ι → ℝ) (F : α → Circle)
    (w : ι → α) :
    MvPolynomial.eval x (largeYPoly F w) =
      (largeCircle (fun i => x (some i)) F (x none) w).center.2 := by
  simp [largeYPoly, gammaPoly, largeCircle, wordCenter, weighted]

@[simp] theorem eval_largeRadiusPoly (x : LargeParam ι → ℝ) (F : α → Circle)
    (w : ι → α) :
    MvPolynomial.eval x (largeRadiusPoly F w) =
      (largeCircle (fun i => x (some i)) F (x none) w).radius := by
  simp [largeRadiusPoly, gammaPoly, RPoly, largeCircle, wordRadius, weighted]

@[simp] theorem eval_largeQPoly (x : LargeParam ι → ℝ) (F : α → Circle)
    (w : ι → α) :
    MvPolynomial.eval x (largeQPoly F w) =
      q (largeCircle (fun i => x (some i)) F (x none) w) := by
  simp only [largeQPoly, map_sub, map_add, map_pow, eval_largeXPoly,
    eval_largeYPoly, eval_largeRadiusPoly, q]

/-- Polynomial detecting coincidence of two large centers. -/
def largeCenterGapPoly (F : α → Circle) (w z : ι → α) :
    MvPolynomial (LargeParam ι) ℝ :=
  (largeXPoly F w - largeXPoly F z) ^ 2 +
    (largeYPoly F w - largeYPoly F z) ^ 2

/-- Polynomial detecting internal tangency of two large circles. -/
def largeInternalGapPoly (F : α → Circle) (w z : ι → α) :
    MvPolynomial (LargeParam ι) ℝ :=
  largeCenterGapPoly F w z - (largeRadiusPoly F w - largeRadiusPoly F z) ^ 2

/-- Sum of squares of the four coaxial minors. -/
def coaxMeasure (A B Cc : Circle) : ℝ :=
  (detCols (fun _ => 1) (fun Z => Z.center.1) (fun Z => Z.center.2) A B Cc)^2 +
  (detCols (fun _ => 1) (fun Z => Z.center.1) q A B Cc)^2 +
  (detCols (fun _ => 1) (fun Z => Z.center.2) q A B Cc)^2 +
  (detCols (fun Z => Z.center.1) (fun Z => Z.center.2) q A B Cc)^2

/-- Polynomial version of `coaxMeasure` for three large words. -/
def largeCoaxPoly (F : α → Circle) (w₀ w₁ w₂ : ι → α) :
    MvPolynomial (LargeParam ι) ℝ :=
  let d (f g h : (ι → α) → MvPolynomial (LargeParam ι) ℝ) :=
    f w₀ * (g w₁ * h w₂ - g w₂ * h w₁) -
    g w₀ * (f w₁ * h w₂ - f w₂ * h w₁) +
    h w₀ * (f w₁ * g w₂ - f w₂ * g w₁)
  (d (fun _ => 1) (largeXPoly F) (largeYPoly F))^2 +
  (d (fun _ => 1) (largeXPoly F) (largeQPoly F))^2 +
  (d (fun _ => 1) (largeYPoly F) (largeQPoly F))^2 +
  (d (largeXPoly F) (largeYPoly F) (largeQPoly F))^2

@[simp] theorem eval_largeCenterGapPoly (x : LargeParam ι → ℝ) (F : α → Circle)
    (w z : ι → α) :
    MvPolynomial.eval x (largeCenterGapPoly F w z) =
      sqDist (largeCircle (fun i => x (some i)) F (x none) w).center
        (largeCircle (fun i => x (some i)) F (x none) z).center := by
  simp only [largeCenterGapPoly, map_sub, map_add, map_pow, eval_largeXPoly,
    eval_largeYPoly, sqDist]

@[simp] theorem eval_largeInternalGapPoly (x : LargeParam ι → ℝ)
    (F : α → Circle) (w z : ι → α) :
    MvPolynomial.eval x (largeInternalGapPoly F w z) =
      internalGap (largeCircle (fun i => x (some i)) F (x none) w)
        (largeCircle (fun i => x (some i)) F (x none) z) := by
  simp only [largeInternalGapPoly, map_sub, map_pow, eval_largeCenterGapPoly,
    eval_largeRadiusPoly, internalGap]

@[simp] theorem eval_largeCoaxPoly (x : LargeParam ι → ℝ) (F : α → Circle)
    (w₀ w₁ w₂ : ι → α) :
    MvPolynomial.eval x (largeCoaxPoly F w₀ w₁ w₂) =
      coaxMeasure (largeCircle (fun i => x (some i)) F (x none) w₀)
        (largeCircle (fun i => x (some i)) F (x none) w₁)
        (largeCircle (fun i => x (some i)) F (x none) w₂) := by
  simp only [largeCoaxPoly, coaxMeasure, map_add, map_sub, map_mul, map_pow,
    map_one, eval_largeXPoly, eval_largeYPoly, eval_largeQPoly, detCols]

/-- Vanishing of the sum-of-squares measure is exactly coaxiality. -/
theorem coaxMeasure_eq_zero_iff (A B Cc : Circle) :
    coaxMeasure A B Cc = 0 ↔ Coaxial3 A B Cc := by
  simp only [coaxMeasure, Coaxial3]
  constructor
  · intro h
    constructor
    · nlinarith [sq_nonneg (detCols (fun _ => 1) (fun Z => Z.center.1)
        (fun Z => Z.center.2) A B Cc)]
    constructor
    · nlinarith [sq_nonneg (detCols (fun _ => 1) (fun Z => Z.center.1) q A B Cc)]
    constructor <;> nlinarith [sq_nonneg (detCols (fun _ => 1)
      (fun Z => Z.center.2) q A B Cc),
      sq_nonneg (detCols (fun Z => Z.center.1) (fun Z => Z.center.2) q A B Cc)]
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    norm_num

private theorem vec2_injective {β : Type*} {w z : β} (h : w ≠ z) :
    Function.Injective (![w, z] : Fin 2 → β) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private theorem vec3_injective {β : Type*} {x y z : β}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (![x, y, z] : Fin 3 → β) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private theorem exists_coord_ne {ι α : Type*} {w z : ι → α} (h : w ≠ z) :
    ∃ i, w i ≠ z i := by
  by_contra hn
  push_neg at hn
  apply h
  funext i
  exact hn i

private theorem sqDist_ne_zero_of_ne {p q : Point} (h : p ≠ q) :
    sqDist p q ≠ 0 := by
  intro hz
  apply h
  apply Prod.ext <;> simp only [sqDist] at hz ⊢ <;> nlinarith

/-- Pair-center and internal-tangency constraint polynomials are genuine for
distinct words. -/
theorem largeCenterGapPoly_ne_zero [DecidableEq ι] (F : α → Circle)
    (hcent : Function.Injective (fun a => (F a).center))
    {w z : ι → α} (hwz : w ≠ z) : largeCenterGapPoly F w z ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coord_ne hwz
  let x : LargeParam ι → ℝ
    | none => 0
    | some j => if j = i then 1 else 0
  intro hp
  have he := congrArg (MvPolynomial.eval x) hp
  rw [eval_largeCenterGapPoly] at he
  simp only [map_zero] at he
  have hw : largeCircle (fun j => x (some j)) F 0 w =
      { center := (F (w i)).center, radius := -(F (w i)).radius } := by
    simpa [x] using largeCircle_single_weight F i 0 w
  have hz : largeCircle (fun j => x (some j)) F 0 z =
      { center := (F (z i)).center, radius := -(F (z i)).radius } := by
    simpa [x] using largeCircle_single_weight F i 0 z
  rw [hw, hz] at he
  apply sqDist_ne_zero_of_ne (fun hc => hi (hcent hc))
  exact he

theorem largeInternalGapPoly_ne_zero [DecidableEq ι] (F : α → Circle)
    (hgap : ∀ ⦃a b⦄, a ≠ b → internalGap (F a) (F b) ≠ 0)
    {w z : ι → α} (hwz : w ≠ z) : largeInternalGapPoly F w z ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coord_ne hwz
  let x : LargeParam ι → ℝ
    | none => 0
    | some j => if j = i then 1 else 0
  intro hp
  have he := congrArg (MvPolynomial.eval x) hp
  rw [eval_largeInternalGapPoly] at he
  simp only [map_zero] at he
  have hw : largeCircle (fun j => x (some j)) F 0 w =
      { center := (F (w i)).center, radius := -(F (w i)).radius } := by
    simpa [x] using largeCircle_single_weight F i 0 w
  have hz : largeCircle (fun j => x (some j)) F 0 z =
      { center := (F (z i)).center, radius := -(F (z i)).radius } := by
    simpa [x] using largeCircle_single_weight F i 0 z
  rw [hw, hz] at he
  apply hgap hi
  simp only [internalGap, sqDist] at he ⊢
  nlinarith

/-- The all-large triple constraint polynomial is genuine. -/
theorem largeCoaxPoly_ne_zero [DecidableEq ι] (F : α → Circle)
    (hcent : Function.Injective (fun a => (F a).center))
    (hgap : ∀ ⦃a b⦄, a ≠ b → internalGap (F a) (F b) ≠ 0)
    (hnc : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2)))
    (v : Fin 3 → (ι → α)) (hvi : Function.Injective v) :
    largeCoaxPoly F (v 0) (v 1) (v 2) ≠ 0 := by
  obtain ⟨γ, R, hgood⟩ := exists_large_noncoaxial F hcent hgap hnc v hvi
  let x : LargeParam ι → ℝ
    | none => R
    | some i => γ i
  intro hp
  have he := congrArg (MvPolynomial.eval x) hp
  rw [eval_largeCoaxPoly] at he
  exact hgood ((coaxMeasure_eq_zero_iff _ _ _).mp he)

variable [Fintype α] [DecidableEq ι]

noncomputable def largePairFactor (F : α → Circle)
    (v : Fin 2 → (ι → α)) : MvPolynomial (LargeParam ι) ℝ := by
  classical
  exact if Function.Injective v then
    largeCenterGapPoly F (v 0) (v 1) * largeInternalGapPoly F (v 0) (v 1)
  else 1

noncomputable def largeTripleFactor (F : α → Circle)
    (v : Fin 3 → (ι → α)) : MvPolynomial (LargeParam ι) ℝ := by
  classical
  exact if Function.Injective v then largeCoaxPoly F (v 0) (v 1) (v 2) else 1

noncomputable def largeExceptionalProduct (F : α → Circle) :
    MvPolynomial (LargeParam ι) ℝ :=
  (∏ v : Fin 2 → (ι → α), largePairFactor F v) *
    (∏ v : Fin 3 → (ι → α), largeTripleFactor F v)

/-- All pair and triple constraints for the large word family form a nonzero
finite product. -/
theorem largeExceptionalProduct_ne_zero (F : α → Circle)
    (hcent : Function.Injective (fun a => (F a).center))
    (hgap : ∀ ⦃a b⦄, a ≠ b → internalGap (F a) (F b) ≠ 0)
    (hnc : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2))) :
    largeExceptionalProduct (ι := ι) F ≠ 0 := by
  classical
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    simp only [largePairFactor]
    split_ifs with hvi
    · apply mul_ne_zero
      · apply largeCenterGapPoly_ne_zero F hcent
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (hvi h)
      · apply largeInternalGapPoly_ne_zero F hgap
        intro h
        exact (show (0 : Fin 2) ≠ 1 by decide) (hvi h)
    · exact one_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    simp only [largeTripleFactor]
    split_ifs with hvi
    · exact largeCoaxPoly_ne_zero F hcent hgap hnc v hvi
    · exact one_ne_zero

/-- Abstract avoidance in a Cartesian box with infinite coordinate sets. -/
theorem exists_eval_ne_zero_in_box {σ : Type*} (P : MvPolynomial σ ℝ)
    (hP : P ≠ 0) (s : σ → Set ℝ) (hs : ∀ i, (s i).Infinite) :
    ∃ x : σ → ℝ, x ∈ Set.pi Set.univ s ∧ MvPolynomial.eval x P ≠ 0 := by
  by_contra hn
  have hall : ∀ x : σ → ℝ, x ∈ Set.pi Set.univ s →
      MvPolynomial.eval x P = 0 := by
    intro x hx
    by_contra hne
    exact hn ⟨x, hx, hne⟩
  apply hP
  apply MvPolynomial.funext_set s hs
  intro x hx
  simpa using hall x hx

/-- Infinite rational set of positive weights at most one. -/
def smallWeightSet : Set ℝ :=
  Set.range (fun n : ℕ => (1 : ℝ) / (n + 1))

private theorem smallWeightSet_infinite : smallWeightSet.Infinite := by
  apply Set.infinite_range_of_injective
  intro m n h
  have hi : ((m + 1 : ℝ))⁻¹ = ((n + 1 : ℝ))⁻¹ := by
    simpa [one_div] using h
  have hc := inv_injective hi
  have hc' : m + 1 = n + 1 := by exact_mod_cast hc
  exact Nat.add_right_cancel hc'

private theorem smallWeightSet_spec {x : ℝ} (hx : x ∈ smallWeightSet) :
    0 < x ∧ x ≤ 1 ∧ ∃ q : ℚ, (q : ℝ) = x := by
  obtain ⟨n, rfl⟩ := hx
  constructor
  · positivity
  constructor
  · apply (div_le_one (by positivity)).2
    norm_num
  · exact ⟨1 / (n + 1), by norm_num⟩

/-- Infinite rational ray starting at the natural number `B`. -/
def largeRSet (B : ℕ) : Set ℝ :=
  Set.range (fun n : ℕ => ((B + n : ℕ) : ℝ))

private theorem largeRSet_infinite (B : ℕ) : (largeRSet B).Infinite := by
  apply Set.infinite_range_of_injective
  intro m n h
  change ((B + m : ℕ) : ℝ) = ((B + n : ℕ) : ℝ) at h
  have hmn : B + m = B + n := by exact_mod_cast h
  exact Nat.add_left_cancel hmn

private theorem largeRSet_spec {B : ℕ} {x : ℝ} (hx : x ∈ largeRSet B) :
    (B : ℝ) ≤ x ∧ ∃ q : ℚ, (q : ℝ) = x := by
  obtain ⟨n, rfl⟩ := hx
  constructor
  · norm_num
  · exact ⟨(B + n : ℕ), by norm_num⟩

/-- Simultaneous rational choice of all large-circle parameters inside a
positivity-friendly box. -/
theorem exists_rational_large_parameters (F : α → Circle)
    (hcent : Function.Injective (fun a => (F a).center))
    (hgap : ∀ ⦃a b⦄, a ≠ b → internalGap (F a) (F b) ≠ 0)
    (hnc : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2))) (B : ℕ) :
    ∃ (γ : ι → ℝ) (R : ℝ),
      (∀ i, 0 < γ i ∧ γ i ≤ 1 ∧ ∃ q : ℚ, (q : ℝ) = γ i) ∧
      ((B : ℝ) ≤ R ∧ ∃ q : ℚ, (q : ℝ) = R) ∧
      Function.Injective (fun w : ι → α => (largeCircle γ F R w).center) ∧
      (∀ ⦃w z : ι → α⦄, w ≠ z →
        internalGap (largeCircle γ F R w) (largeCircle γ F R z) ≠ 0) ∧
      (∀ v : Fin 3 → (ι → α), Function.Injective v →
        ¬ Coaxial3 (largeCircle γ F R (v 0)) (largeCircle γ F R (v 1))
          (largeCircle γ F R (v 2))) := by
  classical
  let s : LargeParam ι → Set ℝ
    | none => largeRSet B
    | some _ => smallWeightSet
  obtain ⟨x, hx, heval⟩ := exists_eval_ne_zero_in_box
    (largeExceptionalProduct (ι := ι) F)
    (largeExceptionalProduct_ne_zero (ι := ι) F hcent hgap hnc) s (by
      intro p
      cases p with
      | none => exact largeRSet_infinite B
      | some i => exact smallWeightSet_infinite)
  let γ : ι → ℝ := fun i => x (some i)
  let R : ℝ := x none
  have hγ (i : ι) := smallWeightSet_spec (hx (some i) (Set.mem_univ _))
  have hR := largeRSet_spec (hx none (Set.mem_univ _))
  have hparts : MvPolynomial.eval x
        (∏ v : Fin 2 → (ι → α), largePairFactor F v) ≠ 0 ∧
      MvPolynomial.eval x
        (∏ v : Fin 3 → (ι → α), largeTripleFactor F v) ≠ 0 := by
    rw [largeExceptionalProduct, map_mul] at heval
    exact mul_ne_zero_iff.mp heval
  have hpairProd := hparts.1
  have htripleProd := hparts.2
  rw [map_prod] at hpairProd htripleProd
  refine ⟨γ, R, hγ, hR, ?_, ?_, ?_⟩
  · intro w z hcenter
    by_contra hwz
    let v : Fin 2 → (ι → α) := ![w, z]
    have hvi : Function.Injective v := vec2_injective hwz
    have hf := (Finset.prod_ne_zero_iff.mp hpairProd) v (Finset.mem_univ v)
    simp only [largePairFactor, if_pos hvi, map_mul] at hf
    have hc := (mul_ne_zero_iff.mp hf).1
    rw [eval_largeCenterGapPoly] at hc
    apply hc
    have hvcenter :
        (largeCircle (fun i => x (some i)) F (x none) (v 0)).center =
          (largeCircle (fun i => x (some i)) F (x none) (v 1)).center := by
      simpa [v] using hcenter
    rw [hvcenter]
    simp [sqDist]
  · intro w z hwz
    let v : Fin 2 → (ι → α) := ![w, z]
    have hvi : Function.Injective v := vec2_injective hwz
    have hf := (Finset.prod_ne_zero_iff.mp hpairProd) v (Finset.mem_univ v)
    simp only [largePairFactor, if_pos hvi, map_mul] at hf
    have hg := (mul_ne_zero_iff.mp hf).2
    simpa [γ, R] using (show MvPolynomial.eval x
      (largeInternalGapPoly F w z) ≠ 0 from hg)
  · intro v hvi
    have hf := (Finset.prod_ne_zero_iff.mp htripleProd) v (Finset.mem_univ v)
    simp only [largeTripleFactor, if_pos hvi] at hf
    rw [eval_largeCoaxPoly] at hf
    intro hc
    apply hf
    exact (coaxMeasure_eq_zero_iff _ _ _).mpr hc

/-- Uniform crude bound for all weighted radius words when `0 < γᵢ ≤ 1`. -/
theorem wordRadius_le_total (F : α → Circle) (hpos : ∀ a, 0 < (F a).radius)
    (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i ∧ γ i ≤ 1) (w : ι → α) :
    wordRadius γ F w ≤ ∑ _i : ι, ∑ a : α, (F a).radius := by
  simp only [wordRadius, weighted]
  apply Finset.sum_le_sum
  intro i hi
  calc
    γ i * (F (w i)).radius ≤ (F (w i)).radius :=
      mul_le_of_le_one_left (le_of_lt (hpos _)) (hγ i).2
    _ ≤ ∑ a : α, (F a).radius := by
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun a : α => (F a).radius)
        (fun a ha => le_of_lt (hpos a)) (Finset.mem_univ (w i))
      simpa using hs

/-- The same bound for the fixed part of any line. -/
theorem fixedPart_radius_le_total (F : α → Circle)
    (hpos : ∀ a, 0 < (F a).radius) (γ : ι → ℝ)
    (hγ : ∀ i, 0 < γ i ∧ γ i ≤ 1) (l : Combinatorics.Line α ι) :
    fixedPart γ (fun a => (F a).radius) l ≤
      ∑ _i : ι, ∑ a : α, (F a).radius := by
  simp only [fixedPart]
  apply Finset.sum_le_sum
  intro i hi
  cases h : l.idxFun i with
  | none =>
      simp only
      exact Finset.sum_nonneg fun a ha => le_of_lt (hpos a)
  | some a =>
      simp only
      calc
        γ i * (F a).radius ≤ (F a).radius :=
          mul_le_of_le_one_left (le_of_lt (hpos _)) (hγ i).2
        _ ≤ ∑ b : α, (F b).radius := by
          have hs := Finset.single_le_sum (s := Finset.univ)
            (f := fun b : α => (F b).radius)
            (fun b hb => le_of_lt (hpos b)) (Finset.mem_univ a)
          simpa using hs

/-- Positive weights give every active line a positive scale. -/
theorem lineScale_pos (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (l : Combinatorics.Line α ι) : 0 < lineScale γ l := by
  simp only [lineScale]
  apply Finset.sum_pos'
  · intro i hi
    cases l.idxFun i <;> simp [le_of_lt (hγ i)]
  · obtain ⟨i, hi⟩ := l.proper
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hi, hγ i]

/-- Strengthened large-parameter selection: all large circles are positive and
good, and every future small-copy scale and translation length is positive. -/
theorem exists_good_rational_large_parameters (F : α → Circle)
    (hgood : GoodFamily F) :
    ∃ (γ : ι → ℝ) (R : ℝ),
      (∀ i, ∃ q : ℚ, (q : ℝ) = γ i) ∧ (∃ q : ℚ, (q : ℝ) = R) ∧
      GoodFamily (fun w : ι → α => largeCircle γ F R w) ∧
      (∀ l : Combinatorics.Line α ι, 0 < lineScale γ l) ∧
      (∀ l : Combinatorics.Line α ι,
        0 < R - fixedPart γ (fun a => (F a).radius) l) := by
  rcases hgood with ⟨hpos, hcent, hgap, hnc⟩
  obtain ⟨B, hB⟩ := exists_nat_gt (∑ _i : ι, ∑ a : α, (F a).radius)
  obtain ⟨γ, R, hγ, hR, hcenterLarge, hgapLarge, hncLarge⟩ :=
    exists_rational_large_parameters (ι := ι) F hcent hgap hnc B
  have hRstrict : (∑ _i : ι, ∑ a : α, (F a).radius) < R :=
    lt_of_lt_of_le hB hR.1
  refine ⟨γ, R, (fun i => (hγ i).2.2), hR.2, ?_,
    (fun l => lineScale_pos γ (fun i => (hγ i).1) l), ?_⟩
  · refine ⟨?_, hcenterLarge, hgapLarge, hncLarge⟩
    intro w
    simp only [largeCircle]
    have hb := wordRadius_le_total F hpos γ (fun i => ⟨(hγ i).1, (hγ i).2.1⟩) w
    linarith
  · intro l
    have hb := fixedPart_radius_le_total F hpos γ
      (fun i => ⟨(hγ i).1, (hγ i).2.1⟩) l
    linarith

open _root_.Polynomial

/-- Rational parametrization of the unit circle. -/
def unitParam (t : ℝ) : Point :=
  ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

@[simp] theorem unitParam_norm (t : ℝ) :
    (unitParam t).1 ^ 2 + (unitParam t).2 ^ 2 = 1 := by
  simp only [unitParam]
  field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
  ring

/-- Polynomial homogeneous coordinates for `base + shift * unitParam t`. -/
def moveDen : ℝ[X] := 1 + Polynomial.X ^ 2
def moveXNum (base : Point) (shift : ℝ) : ℝ[X] :=
  Polynomial.C base.1 * moveDen + Polynomial.C shift * (1 - Polynomial.X ^ 2)
def moveYNum (base : Point) (shift : ℝ) : ℝ[X] :=
  Polynomial.C base.2 * moveDen + Polynomial.C shift * (2 * Polynomial.X)

/-- Cleared center-collision and internal-tangency polynomials against a fixed
circle. -/
def moveCenterGapPoly (base : Point) (shift : ℝ) (G : Circle) : ℝ[X] :=
  (moveXNum base shift - Polynomial.C G.center.1 * moveDen) ^ 2 +
  (moveYNum base shift - Polynomial.C G.center.2 * moveDen) ^ 2

def moveInternalGapPoly (base : Point) (shift smallRadius : ℝ)
    (G : Circle) : ℝ[X] :=
  moveCenterGapPoly base shift G -
    Polynomial.C ((smallRadius - G.radius) ^ 2) * moveDen ^ 2

/-- Cleared center-orientation polynomial for one moving point and two fixed
points. -/
def moveOneOrientPoly (base : Point) (shift : ℝ) (p q : Point) : ℝ[X] :=
  moveXNum base shift * (Polynomial.C p.2 * moveDen - Polynomial.C q.2 * moveDen) -
  moveYNum base shift * (Polynomial.C p.1 * moveDen - Polynomial.C q.1 * moveDen) +
  moveDen * (Polynomial.C p.1 * Polynomial.C q.2 * moveDen -
    Polynomial.C q.1 * Polynomial.C p.2 * moveDen)

/-- Cleared orientation for two points translated together and one fixed point. -/
def moveTwoOrientPoly (base₁ base₂ : Point) (shift : ℝ) (p : Point) : ℝ[X] :=
  moveXNum base₁ shift * (moveYNum base₂ shift - Polynomial.C p.2 * moveDen) -
  moveYNum base₁ shift * (moveXNum base₂ shift - Polynomial.C p.1 * moveDen) +
  moveDen * (moveXNum base₂ shift * Polynomial.C p.2 -
    Polynomial.C p.1 * moveYNum base₂ shift)

/-- Three sample directions certify that a moving center cannot coincide with a
fixed center for every parameter. -/
theorem moveCenterGapPoly_ne_zero (base : Point) {shift : ℝ} (hs : shift ≠ 0)
    (G : Circle) : moveCenterGapPoly base shift G ≠ 0 := by
  intro hp
  have h0 := congrArg (Polynomial.eval 0) hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  simp only [moveCenterGapPoly, moveXNum, moveYNum, moveDen, map_sub,
    map_add, map_mul, map_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero] at h0 h1 hm1
  norm_num at h0 h1 hm1
  have hdyprod : shift * (base.2 - G.center.2) = 0 := by
    linear_combination (h1 - hm1) / 16
  have hdy : base.2 = G.center.2 := by
    have := (mul_eq_zero.mp hdyprod).resolve_left hs
    linarith
  apply hs
  rw [hdy] at h1
  nlinarith [sq_nonneg (base.1 - G.center.1)]

/-- The internal-gap polynomial is genuine if the only possible concentric
fixed circle has nonzero internal gap. -/
theorem moveInternalGapPoly_ne_zero (base : Point) {shift smallRadius : ℝ}
    (hs : shift ≠ 0) (G : Circle)
    (hconcentric : base = G.center → shift ^ 2 - (smallRadius - G.radius) ^ 2 ≠ 0) :
    moveInternalGapPoly base shift smallRadius G ≠ 0 := by
  intro hp
  have h0 := congrArg (Polynomial.eval 0) hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  simp only [moveInternalGapPoly, moveCenterGapPoly, moveXNum, moveYNum,
    moveDen, map_sub, map_add, map_mul, map_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at h0 h1 hm1
  norm_num at h0 h1 hm1
  have hdyprod : shift * (base.2 - G.center.2) = 0 := by
    linear_combination (h1 - hm1) / 16
  have hdy : base.2 = G.center.2 := by
    have := (mul_eq_zero.mp hdyprod).resolve_left hs
    linarith
  have hdxprod : shift * (base.1 - G.center.1) = 0 := by
    rw [hdy] at h0 h1
    linear_combination (h0 - h1 / 4) / 2
  have hdx : base.1 = G.center.1 := by
    have := (mul_eq_zero.mp hdxprod).resolve_left hs
    linarith
  have hbase : base = G.center := Prod.ext hdx hdy
  apply hconcentric hbase
  rw [hdx, hdy] at h0
  nlinarith

/-- Mixed center-collinearity constraints are genuine. -/
theorem moveOneOrientPoly_ne_zero (base : Point) {shift : ℝ} (hs : shift ≠ 0)
    {p q : Point} (hpq : p ≠ q) : moveOneOrientPoly base shift p q ≠ 0 := by
  intro hp
  have h0 := congrArg (Polynomial.eval 0) hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  simp only [moveOneOrientPoly, moveXNum, moveYNum, moveDen, map_sub,
    map_add, map_mul, map_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero] at h0 h1 hm1
  norm_num at h0 h1 hm1
  have hxprod : shift * (p.1 - q.1) = 0 := by
    linear_combination -(h1 - hm1) / 8
  have hx : p.1 = q.1 := by
    have := (mul_eq_zero.mp hxprod).resolve_left hs
    linarith
  have hyprod : shift * (p.2 - q.2) = 0 := by
    rw [hx] at h0 h1
    linear_combination h0 - h1 / 4
  have hy : p.2 = q.2 := by
    have := (mul_eq_zero.mp hyprod).resolve_left hs
    linarith
  exact hpq (Prod.ext hx hy)

theorem moveTwoOrientPoly_ne_zero {base₁ base₂ : Point} (hb : base₁ ≠ base₂)
    {shift : ℝ} (hs : shift ≠ 0) (p : Point) :
    moveTwoOrientPoly base₁ base₂ shift p ≠ 0 := by
  intro hp
  have h0 := congrArg (Polynomial.eval 0) hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  simp only [moveTwoOrientPoly, moveXNum, moveYNum, moveDen, map_sub,
    map_add, map_mul, map_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero] at h0 h1 hm1
  norm_num at h0 h1 hm1
  have hxprod : shift * (base₁.1 - base₂.1) = 0 := by
    linear_combination (h1 - hm1) / 8
  have hx : base₁.1 = base₂.1 := by
    have := (mul_eq_zero.mp hxprod).resolve_left hs
    linarith
  have hyprod : shift * (base₂.2 - base₁.2) = 0 := by
    rw [hx] at h0 h1
    linear_combination h0 - h1 / 4
  have hy : base₁.2 = base₂.2 := by
    have := (mul_eq_zero.mp hyprod).resolve_left hs
    linarith
  exact hb (Prod.ext hx hy)

/-- A circle translated along the rationally parametrized unit circle. -/
def movingCircle (base : Point) (radius shift t : ℝ) : Circle where
  center := (base.1 + shift * (unitParam t).1,
    base.2 + shift * (unitParam t).2)
  radius := radius

private theorem move_denom_ne (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity

@[simp] theorem eval_moveCenterGapPoly (base : Point) (shift t : ℝ) (G : Circle) :
    Polynomial.eval t (moveCenterGapPoly base shift G) =
      (1 + t ^ 2) ^ 2 * sqDist (movingCircle base 0 shift t).center G.center := by
  simp [moveCenterGapPoly, moveXNum, moveYNum, moveDen, movingCircle,
    unitParam, sqDist, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow] <;>
    field_simp [move_denom_ne t] <;> ring

@[simp] theorem eval_moveInternalGapPoly (base : Point) (shift radius t : ℝ)
    (G : Circle) :
    Polynomial.eval t (moveInternalGapPoly base shift radius G) =
      (1 + t ^ 2) ^ 2 * internalGap (movingCircle base radius shift t) G := by
  rw [moveInternalGapPoly, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, eval_moveCenterGapPoly, Polynomial.eval_C]
  have hd : Polynomial.eval t moveDen = 1 + t ^ 2 := by simp [moveDen]
  rw [hd]
  simp only [internalGap, movingCircle]
  ring

@[simp] theorem eval_moveOneOrientPoly (base : Point) (shift t : ℝ)
    (p q : Point) :
    Polynomial.eval t (moveOneOrientPoly base shift p q) =
      (1 + t ^ 2) ^ 2 * orient (movingCircle base 0 shift t).center p q := by
  simp [moveOneOrientPoly, moveXNum, moveYNum, moveDen, movingCircle,
    unitParam, orient, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow] <;>
    field_simp [move_denom_ne t] <;> ring

@[simp] theorem eval_moveTwoOrientPoly (base₁ base₂ : Point) (shift t : ℝ)
    (p : Point) :
    Polynomial.eval t (moveTwoOrientPoly base₁ base₂ shift p) =
      (1 + t ^ 2) ^ 2 * orient (movingCircle base₁ 0 shift t).center
        (movingCircle base₂ 0 shift t).center p := by
  simp [moveTwoOrientPoly, moveXNum, moveYNum, moveDen, movingCircle,
    unitParam, orient, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow] <;>
    field_simp [move_denom_ne t] <;> ring

/-- Common translation and positive scaling preserve all four coaxial minors. -/
def similarityCircle (scale : ℝ) (trans : Point) (A : Circle) : Circle where
  center := (scale * A.center.1 + trans.1, scale * A.center.2 + trans.2)
  radius := scale * A.radius

set_option maxHeartbeats 500000 in
theorem coaxial3_similarity {scale : ℝ} (hs : scale ≠ 0) (trans : Point)
    (A B Cc : Circle) :
    Coaxial3 (similarityCircle scale trans A) (similarityCircle scale trans B)
      (similarityCircle scale trans Cc) ↔ Coaxial3 A B Cc := by
  simp only [Coaxial3, detCols, similarityCircle, q]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hp : scale ^ 2 *
          detCols (fun _ => 1) (fun Z => Z.center.1) (fun Z => Z.center.2) A B Cc = 0 := by
        simp only [detCols, q] at h1 ⊢
        linear_combination h1
      exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hs)
    · have hp : scale ^ 3 * detCols (fun _ => 1) (fun Z => Z.center.1) q A B Cc = 0 := by
        simp only [detCols, q] at h1 h2 ⊢
        linear_combination h2 - (2 * trans.2) * h1
      exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 3 hs)
    · have hp : scale ^ 3 * detCols (fun _ => 1) (fun Z => Z.center.2) q A B Cc = 0 := by
        simp only [detCols, q] at h1 h3 ⊢
        linear_combination h3 + (2 * trans.1) * h1
      exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 3 hs)
    · have hp : scale ^ 4 * detCols (fun Z => Z.center.1)
          (fun Z => Z.center.2) q A B Cc = 0 := by
        simp only [detCols, q] at h1 h2 h3 h4 ⊢
        linear_combination h4 - trans.1 * h3 + trans.2 * h2 -
          (trans.1^2 + trans.2^2) * h1
      exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 4 hs)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination scale^2 * h1
    · linear_combination scale^3 * h2 + 2 * trans.2 * scale^2 * h1
    · linear_combination scale^3 * h3 - 2 * trans.1 * scale^2 * h1
    · linear_combination scale^4 * h4 - trans.2 * scale^3 * h2 +
        trans.1 * scale^3 * h3 - scale^2 * (trans.1^2 + trans.2^2) * h1

variable {β : Type*} [Fintype β]

noncomputable def mixedPairProduct (H : α → Circle) (G : β → Circle)
    (shift : ℝ) : ℝ[X] :=
  ∏ a : α, ∏ b : β,
    moveCenterGapPoly (H a).center shift (G b) *
      moveInternalGapPoly (H a).center shift (H a).radius (G b)

noncomputable def mixedOneTripleFactor (H : α → Circle) (G : β → Circle)
    (shift : ℝ) (a : α) (v : Fin 2 → β) : ℝ[X] := by
  classical
  exact if Function.Injective v then
    moveOneOrientPoly (H a).center shift (G (v 0)).center (G (v 1)).center else 1

noncomputable def mixedOneTripleProduct (H : α → Circle) (G : β → Circle)
    (shift : ℝ) : ℝ[X] :=
  ∏ a : α, ∏ v : Fin 2 → β, mixedOneTripleFactor H G shift a v

noncomputable def mixedTwoTripleFactor (H : α → Circle) (G : β → Circle)
    (shift : ℝ) (v : Fin 2 → α) (b : β) : ℝ[X] := by
  classical
  exact if Function.Injective v then
    moveTwoOrientPoly (H (v 0)).center (H (v 1)).center shift (G b).center else 1

noncomputable def mixedTwoTripleProduct (H : α → Circle) (G : β → Circle)
    (shift : ℝ) : ℝ[X] :=
  ∏ v : Fin 2 → α, ∏ b : β, mixedTwoTripleFactor H G shift v b

noncomputable def mixedExceptionalProduct (H : α → Circle) (G : β → Circle)
    (shift : ℝ) : ℝ[X] :=
  mixedPairProduct H G shift * mixedOneTripleProduct H G shift *
    mixedTwoTripleProduct H G shift

/-- Every mixed constraint polynomial is nonzero under the stated concentric
exception condition. -/
theorem mixedExceptionalProduct_ne_zero (H : α → Circle) (G : β → Circle)
    {shift : ℝ} (hs : shift ≠ 0)
    (hHcent : Function.Injective (fun a => (H a).center))
    (hGcent : Function.Injective (fun b => (G b).center))
    (hconcentric : ∀ a b, (H a).center = (G b).center →
      shift ^ 2 - ((H a).radius - (G b).radius) ^ 2 ≠ 0) :
    mixedExceptionalProduct H G shift ≠ 0 := by
  classical
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro a ha
      apply Finset.prod_ne_zero_iff.mpr
      intro b hb
      apply mul_ne_zero
      · exact moveCenterGapPoly_ne_zero (H a).center hs (G b)
      · exact moveInternalGapPoly_ne_zero (H a).center hs (G b)
          (hconcentric a b)
    · apply Finset.prod_ne_zero_iff.mpr
      intro a ha
      apply Finset.prod_ne_zero_iff.mpr
      intro v hv
      simp only [mixedOneTripleFactor]
      split_ifs with hvi
      · exact moveOneOrientPoly_ne_zero (H a).center hs
          (fun h => (show (0 : Fin 2) ≠ 1 by decide) (hvi (hGcent h)))
      · exact one_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    simp only [mixedTwoTripleFactor]
    split_ifs with hvi
    · exact moveTwoOrientPoly_ne_zero
        (fun h => (show (0 : Fin 2) ≠ 1 by decide) (hvi (hHcent h))) hs _
    · exact one_ne_zero

private theorem rationalRange_infinite :
    (Set.range (fun q : ℚ => (q : ℝ))).Infinite :=
  Set.infinite_range_of_injective Rat.cast_injective

/-- A nonzero real univariate polynomial is nonzero at a rational argument. -/
theorem exists_rational_polynomial_eval_ne_zero (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ q : ℚ, Polynomial.eval (q : ℝ) P ≠ 0 := by
  by_contra hn
  push_neg at hn
  apply hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply rationalRange_infinite.mono
  intro x hx
  obtain ⟨q, rfl⟩ := hx
  exact hn q

/-- A rational parameter simultaneously avoids all mixed constraints. -/
theorem exists_rational_mixed_parameter (H : α → Circle) (G : β → Circle)
    {shift : ℝ} (hs : shift ≠ 0)
    (hHcent : Function.Injective (fun a => (H a).center))
    (hGcent : Function.Injective (fun b => (G b).center))
    (hconcentric : ∀ a b, (H a).center = (G b).center →
      shift ^ 2 - ((H a).radius - (G b).radius) ^ 2 ≠ 0) :
    ∃ q : ℚ,
      Polynomial.eval (q : ℝ) (mixedPairProduct H G shift) ≠ 0 ∧
      Polynomial.eval (q : ℝ) (mixedOneTripleProduct H G shift) ≠ 0 ∧
      Polynomial.eval (q : ℝ) (mixedTwoTripleProduct H G shift) ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_rational_polynomial_eval_ne_zero
    (mixedExceptionalProduct H G shift)
    (mixedExceptionalProduct_ne_zero H G hs hHcent hGcent hconcentric)
  refine ⟨q, ?_⟩
  have hh := hq
  simp only [mixedExceptionalProduct, Polynomial.eval_mul, mul_ne_zero_iff] at hh
  exact ⟨hh.1.1, hh.1.2, hh.2⟩

/-- Adjoin one translated moving copy to an existing family. -/
def adjoinMoving (H : α → Circle) (G : β → Circle) (shift t : ℝ) :
    Sum β α → Circle
  | .inl b => G b
  | .inr a => movingCircle (H a).center (H a).radius shift t

theorem internalGap_comm (A B : Circle) : internalGap A B = internalGap B A := by
  simp only [internalGap, sqDist]
  ring

set_option maxHeartbeats 1000000 in
/-- The sequential generic-adjoining lemma. -/
theorem exists_good_rational_adjoinMoving (H : α → Circle) (G : β → Circle)
    {shift : ℝ} (hs : shift ≠ 0) (hH : GoodFamily H) (hG : GoodFamily G)
    (hconcentric : ∀ a b, (H a).center = (G b).center →
      shift ^ 2 - ((H a).radius - (G b).radius) ^ 2 ≠ 0) :
    ∃ q : ℚ, GoodFamily (adjoinMoving H G shift (q : ℝ)) := by
  classical
  rcases hH with ⟨hHpos, hHcent, hHgap, hHnc⟩
  rcases hG with ⟨hGpos, hGcent, hGgap, hGnc⟩
  obtain ⟨q, hpairs, hones, htwos⟩ := exists_rational_mixed_parameter
    H G hs hHcent hGcent hconcentric
  let t : ℝ := (q : ℝ)
  have hpairFactors : ∀ a b,
      Polynomial.eval t (moveCenterGapPoly (H a).center shift (G b)) ≠ 0 ∧
      Polynomial.eval t (moveInternalGapPoly (H a).center shift (H a).radius (G b)) ≠ 0 := by
    simp only [mixedPairProduct, Polynomial.eval_prod] at hpairs
    intro a b
    have ha := (Finset.prod_ne_zero_iff.mp hpairs) a (Finset.mem_univ a)
    have hb := (Finset.prod_ne_zero_iff.mp ha) b (Finset.mem_univ b)
    simpa only [Polynomial.eval_mul, mul_ne_zero_iff] using hb
  have honeFactors : ∀ a (v : Fin 2 → β), Function.Injective v →
      Polynomial.eval t (moveOneOrientPoly (H a).center shift
        (G (v 0)).center (G (v 1)).center) ≠ 0 := by
    simp only [mixedOneTripleProduct, Polynomial.eval_prod] at hones
    intro a v hvi
    have ha := (Finset.prod_ne_zero_iff.mp hones) a (Finset.mem_univ a)
    have hv := (Finset.prod_ne_zero_iff.mp ha) v (Finset.mem_univ v)
    simpa only [mixedOneTripleFactor, if_pos hvi] using hv
  have htwoFactors : ∀ (v : Fin 2 → α) b, Function.Injective v →
      Polynomial.eval t (moveTwoOrientPoly (H (v 0)).center (H (v 1)).center
        shift (G b).center) ≠ 0 := by
    simp only [mixedTwoTripleProduct, Polynomial.eval_prod] at htwos
    intro v b hvi
    have hv := (Finset.prod_ne_zero_iff.mp htwos) v (Finset.mem_univ v)
    have hb := (Finset.prod_ne_zero_iff.mp hv) b (Finset.mem_univ b)
    simpa only [mixedTwoTripleFactor, if_pos hvi] using hb
  have hmixedCenter (a : α) (b : β) :
      (movingCircle (H a).center (H a).radius shift t).center ≠ (G b).center := by
    intro heq
    apply (hpairFactors a b).1
    rw [eval_moveCenterGapPoly]
    have heq' : (movingCircle (H a).center 0 shift t).center = (G b).center := heq
    rw [heq']
    simp [sqDist]
  have hmixedGap (a : α) (b : β) :
      internalGap (movingCircle (H a).center (H a).radius shift t) (G b) ≠ 0 := by
    intro hz
    apply (hpairFactors a b).2
    rw [eval_moveInternalGapPoly, hz, mul_zero]
  have hOne (a : α) (b c : β) (hbc : b ≠ c) :
      ¬ Coaxial3 (movingCircle (H a).center (H a).radius shift t) (G b) (G c) := by
    let v : Fin 2 → β := ![b, c]
    have hvi : Function.Injective v := vec2_injective hbc
    intro hc
    apply honeFactors a v hvi
    rw [eval_moveOneOrientPoly]
    have ho : orient (movingCircle (H a).center 0 shift t).center
        (G b).center (G c).center = 0 := by
      have hd := hc.1
      simp only [detCols, orient, movingCircle] at hd ⊢
      linear_combination hd
    have hov : orient (movingCircle (H a).center 0 shift t).center
        (G (v 0)).center (G (v 1)).center = 0 := by simpa [v] using ho
    rw [hov, mul_zero]
  have hTwo (a c : α) (b : β) (hac : a ≠ c) :
      ¬ Coaxial3 (movingCircle (H a).center (H a).radius shift t)
        (movingCircle (H c).center (H c).radius shift t) (G b) := by
    let v : Fin 2 → α := ![a, c]
    have hvi : Function.Injective v := vec2_injective hac
    intro hc
    apply htwoFactors v b hvi
    rw [eval_moveTwoOrientPoly]
    have ho : orient (movingCircle (H a).center 0 shift t).center
        (movingCircle (H c).center 0 shift t).center (G b).center = 0 := by
      have hd := hc.1
      simp only [detCols, orient, movingCircle] at hd ⊢
      linear_combination hd
    have hov : orient (movingCircle (H (v 0)).center 0 shift t).center
        (movingCircle (H (v 1)).center 0 shift t).center (G b).center = 0 := by
      simpa [v] using ho
    rw [hov, mul_zero]
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | inl b => exact hGpos b
    | inr a => exact hHpos a
  · intro x y hxy
    cases x with
    | inl b =>
      cases y with
      | inl c => exact congrArg Sum.inl (hGcent hxy)
      | inr a => exact False.elim (hmixedCenter a b hxy.symm)
    | inr a =>
      cases y with
      | inl b => exact False.elim (hmixedCenter a b hxy)
      | inr c =>
        apply congrArg Sum.inr
        apply hHcent
        have hx := congrArg Prod.fst hxy
        have hy := congrArg Prod.snd hxy
        simp only [adjoinMoving, movingCircle] at hx hy
        apply Prod.ext <;> linarith
  · intro x y hxy
    cases x with
    | inl b =>
      cases y with
      | inl c => exact hGgap (fun h => hxy (congrArg Sum.inl h))
      | inr a =>
        rw [internalGap_comm]
        exact hmixedGap a b
    | inr a =>
      cases y with
      | inl b => exact hmixedGap a b
      | inr c =>
        have hac : a ≠ c := fun h => hxy (congrArg Sum.inr h)
        intro hz
        apply hHgap hac
        simp only [adjoinMoving, internalGap, movingCircle, sqDist] at hz ⊢
        linear_combination hz
  · intro v hvi
    have h01 : v 0 ≠ v 1 := fun h =>
      (show (0 : Fin 3) ≠ 1 by decide) (hvi h)
    have h02 : v 0 ≠ v 2 := fun h =>
      (show (0 : Fin 3) ≠ 2 by decide) (hvi h)
    have h12 : v 1 ≠ v 2 := fun h =>
      (show (1 : Fin 3) ≠ 2 by decide) (hvi h)
    cases h0 : v 0 with
    | inl b0 =>
      cases h1 : v 1 with
      | inl b1 =>
        cases h2 : v 2 with
        | inl b2 =>
          have hb01 : b0 ≠ b1 := by intro h; apply h01; rw [h0, h1, h]
          have hb02 : b0 ≠ b2 := by intro h; apply h02; rw [h0, h2, h]
          have hb12 : b1 ≠ b2 := by intro h; apply h12; rw [h1, h2, h]
          let w : Fin 3 → β := ![b0, b1, b2]
          have hwi : Function.Injective w := vec3_injective hb01 hb02 hb12
          simpa [adjoinMoving, w] using hGnc w hwi
        | inr a2 =>
          have hb01 : b0 ≠ b1 := by intro h; apply h01; rw [h0, h1, h]
          intro hc
          apply hOne a2 b0 b1 hb01
          exact ((coaxial3_rotate _ _ _).mp ((coaxial3_rotate _ _ _).mp hc))
      | inr a1 =>
        cases h2 : v 2 with
        | inl b2 =>
          have hb02 : b0 ≠ b2 := by intro h; apply h02; rw [h0, h2, h]
          intro hc
          apply hOne a1 b0 b2 hb02
          exact (coaxial3_swap12 _ _ _).mp hc
        | inr a2 =>
          have ha12 : a1 ≠ a2 := by intro h; apply h12; rw [h1, h2, h]
          intro hc
          apply hTwo a1 a2 b0 ha12
          exact (coaxial3_rotate _ _ _).mp hc
    | inr a0 =>
      cases h1 : v 1 with
      | inl b1 =>
        cases h2 : v 2 with
        | inl b2 =>
          have hb12 : b1 ≠ b2 := by intro h; apply h12; rw [h1, h2, h]
          exact hOne a0 b1 b2 hb12
        | inr a2 =>
          have ha02 : a0 ≠ a2 := by intro h; apply h02; rw [h0, h2, h]
          intro hc
          apply hTwo a2 a0 b1 (Ne.symm ha02)
          exact ((coaxial3_rotate _ _ _).mp ((coaxial3_rotate _ _ _).mp hc))
      | inr a1 =>
        cases h2 : v 2 with
        | inl b2 =>
          have ha01 : a0 ≠ a1 := by intro h; apply h01; rw [h0, h1, h]
          exact hTwo a0 a1 b2 ha01
        | inr a2 =>
          have ha01 : a0 ≠ a1 := by intro h; apply h01; rw [h0, h1, h]
          have ha02 : a0 ≠ a2 := by intro h; apply h02; rw [h0, h2, h]
          have ha12 : a1 ≠ a2 := by intro h; apply h12; rw [h1, h2, h]
          let w : Fin 3 → α := ![a0, a1, a2]
          have hwi : Function.Injective w := vec3_injective ha01 ha02 ha12
          intro hc
          apply hHnc w hwi
          have hsimp : ∀ a, movingCircle (H a).center (H a).radius shift t =
              similarityCircle 1 (shift * (unitParam t).1, shift * (unitParam t).2) (H a) := by
            intro a
            rw [Circle.mk.injEq]
            constructor
            · apply Prod.ext <;> simp [movingCircle, similarityCircle]
            · simp [movingCircle, similarityCircle]
          simp only [adjoinMoving] at hc
          rw [hsimp a0, hsimp a1, hsimp a2] at hc
          simpa [w] using (coaxial3_similarity one_ne_zero _ _ _ _).mp hc

/-! ## Folding the generic adjoining lemma over all combinatorial lines -/

/-- The untranslated homothetic copy associated with one combinatorial line. -/
def lineBaseCircle {α ι : Type*} [Fintype ι] (γ : ι → ℝ) (F : α → Circle)
    (l : Combinatorics.Line α ι) (a : α) : Circle where
  center := wordCenter γ F (l a)
  radius := lineScale γ l * (F a).radius

/-- Translation vector of the line-base similarity. -/
def lineFixedCenter {α ι : Type*} [Fintype ι] (γ : ι → ℝ)
    (F : α → Circle) (l : Combinatorics.Line α ι) : Point :=
  (fixedPart γ (fun a => (F a).center.1) l,
    fixedPart γ (fun a => (F a).center.2) l)

/-- Translation length used to attach the small copy. -/
def lineShift {α ι : Type*} [Fintype ι] (γ : ι → ℝ) (F : α → Circle)
    (R : ℝ) (l : Combinatorics.Line α ι) : ℝ :=
  R - fixedPart γ (fun a => (F a).radius) l

@[simp] theorem lineBaseCircle_eq_similarity {α ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (l : Combinatorics.Line α ι) (a : α) :
    lineBaseCircle γ F l a =
      similarityCircle (lineScale γ l) (lineFixedCenter γ F l) (F a) := by
  rw [Circle.mk.injEq]
  constructor
  · apply Prod.ext
    · simp only [lineBaseCircle, similarityCircle, lineFixedCenter, wordCenter]
      rw [weighted_line]
      ring
    · simp only [lineBaseCircle, similarityCircle, lineFixedCenter, wordCenter]
      rw [weighted_line]
      ring
  · simp only [lineBaseCircle, similarityCircle]

/-- A nonzero similarity preserves the complete `GoodFamily` package. -/
theorem goodFamily_similarity {α : Type*} (F : α → Circle) {scale : ℝ}
    (hscale : 0 < scale) (trans : Point) (hF : GoodFamily F) :
    GoodFamily (fun a => similarityCircle scale trans (F a)) := by
  rcases hF with ⟨hpos, hcent, hgap, hnc⟩
  have hs : scale ≠ 0 := ne_of_gt hscale
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    simp only [similarityCircle]
    exact mul_pos hscale (hpos a)
  · intro a b hab
    apply hcent
    have hx := congrArg Prod.fst hab
    have hy := congrArg Prod.snd hab
    simp only [similarityCircle] at hx hy
    apply Prod.ext
    · apply (mul_left_cancel₀ hs)
      linarith
    · apply (mul_left_cancel₀ hs)
      linarith
  · intro a b hab
    intro hz
    apply hgap hab
    simp only [internalGap, similarityCircle, sqDist] at hz ⊢
    have hs2 : scale ^ 2 ≠ 0 := pow_ne_zero 2 hs
    apply (mul_left_cancel₀ hs2)
    linear_combination hz
  · intro v hvi hc
    apply hnc v hvi
    exact (coaxial3_similarity hs trans _ _ _).mp hc

/-- Every positive line scale gives a good untranslated line copy. -/
theorem goodFamily_lineBaseCircle {α ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (l : Combinatorics.Line α ι)
    (hscale : 0 < lineScale γ l) (hF : GoodFamily F) :
    GoodFamily (lineBaseCircle γ F l) := by
  have heq : lineBaseCircle γ F l = fun a =>
      similarityCircle (lineScale γ l) (lineFixedCenter γ F l) (F a) := by
    funext a
    exact lineBaseCircle_eq_similarity γ F l a
  rw [heq]
  exact goodFamily_similarity F hscale (lineFixedCenter γ F l) hF

@[simp] theorem lineBase_center_eq_large_center {α ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (l : Combinatorics.Line α ι) (a : α) :
    (lineBaseCircle γ F l a).center = (largeCircle γ F R (l a)).center := rfl

/-- The line shift is the sum of the matched base and large radii. -/
theorem lineShift_eq_radius_add {α ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (l : Combinatorics.Line α ι) (a : α) :
    lineShift γ F R l = (lineBaseCircle γ F l a).radius +
      (largeCircle γ F R (l a)).radius := by
  simp only [lineShift, lineBaseCircle, largeCircle, wordRadius]
  rw [weighted_line]
  ring

/-- Moving the line base in direction `unitParam t` is exactly the small circle
with that constant direction assignment. -/
theorem moving_lineBase_eq_smallCircle {α ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R t : ℝ)
    (l : Combinatorics.Line α ι) (a : α) :
    movingCircle (lineBaseCircle γ F l a).center (lineBaseCircle γ F l a).radius
        (lineShift γ F R l) t =
      smallCircle γ F R (fun _ => unitParam t) l a := by
  rfl

/-- Recursive index type: all large words, followed by one alphabet copy for
successive lines in a list.  The final construction only needs finite types in
universe zero. -/
def BuiltIndex (W α L : Type) : List L → Type
  | [] => W
  | _ :: ls => Sum (BuiltIndex W α L ls) α

instance builtIndexFintype {W α L : Type} [Fintype W] [Fintype α]
    (ls : List L) : Fintype (BuiltIndex W α L ls) := by
  induction ls with
  | nil => simpa [BuiltIndex]
  | cons l ls ih => simpa [BuiltIndex] using (inferInstance : Fintype (Sum (BuiltIndex W α L ls) α))

/-- One rational direction parameter for every line in the recursive list. -/
def BuildParams (L : Type) : List L → Type
  | [] => Unit
  | _ :: ls => ℚ × BuildParams L ls

/-- Circle family obtained by recursively adjoining the listed line copies. -/
def builtCircle {α ι : Type} [Fintype ι] (γ : ι → ℝ) (F : α → Circle)
    (R : ℝ) : (ls : List (Combinatorics.Line α ι)) → BuildParams _ ls →
      BuiltIndex (ι → α) α (Combinatorics.Line α ι) ls → Circle
  | [], _, w => largeCircle γ F R w
  | l :: ls, ⟨q, ps⟩, x =>
      adjoinMoving (lineBaseCircle γ F l) (builtCircle γ F R ls ps)
        (lineShift γ F R l) (q : ℝ) x

/-- Embedding of the large-word indices into every recursive stage. -/
def largeEmbed {W α L : Type} : (ls : List L) → W → BuiltIndex W α L ls
  | [], w => w
  | _ :: ls, w => Sum.inl (largeEmbed ls w)

/-- Embedding of the alphabet copy at the `j`th listed line. -/
def smallEmbed {W α L : Type} : (ls : List L) → Fin ls.length → α → BuiltIndex W α L ls
  | [], j, _ => Fin.elim0 j
  | _ :: ls, j, a => Fin.cases (Sum.inr a)
      (fun j' => Sum.inl (smallEmbed ls j' a)) j

/-- Rational direction parameter at a listed line. -/
def directionAt {L : Type} : (ls : List L) → BuildParams L ls → Fin ls.length → ℚ
  | [], _, j => Fin.elim0 j
  | _ :: ls, ⟨q, ps⟩, j => Fin.cases q (directionAt ls ps) j

@[simp] theorem builtCircle_largeEmbed {α ι : Type} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (ls : List (Combinatorics.Line α ι)) (ps : BuildParams _ ls) (w : ι → α) :
    builtCircle γ F R ls ps (largeEmbed (α := α) ls w) = largeCircle γ F R w := by
  induction ls with
  | nil =>
      rcases ps with ⟨⟩
      simp [builtCircle, largeEmbed]
  | cons l ls ih =>
      rcases ps with ⟨q, ps⟩
      simp only [builtCircle, largeEmbed, adjoinMoving]
      exact ih ps

@[simp] theorem builtCircle_smallEmbed {α ι : Type} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (ls : List (Combinatorics.Line α ι)) (ps : BuildParams _ ls)
    (j : Fin ls.length) (a : α) :
    builtCircle γ F R ls ps (smallEmbed ls j a) =
      movingCircle (lineBaseCircle γ F (ls.get j) a).center
        (lineBaseCircle γ F (ls.get j) a).radius
        (lineShift γ F R (ls.get j)) (directionAt ls ps j : ℝ) := by
  induction ls with
  | nil => exact Fin.elim0 j
  | cons l ls ih =>
      rcases ps with ⟨q, ps⟩
      refine Fin.cases ?_ (fun j' => ?_) j
      · first | rfl | (simp [builtCircle, smallEmbed, adjoinMoving, directionAt]; rfl)
      · simp only [builtCircle, adjoinMoving, directionAt]
        exact ih ps j'

/-- Large and small recursive indices are definitionally separated. -/
theorem largeEmbed_ne_smallEmbed {W α L : Type} (ls : List L)
    (w : W) (j : Fin ls.length) (a : α) :
    largeEmbed (α := α) ls w ≠ smallEmbed ls j a := by
  induction ls with
  | nil => exact Fin.elim0 j
  | cons l ls ih =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact Sum.inl_ne_inr
      · intro h
        apply ih j'
        change (Sum.inl (largeEmbed ls w) : Sum (BuiltIndex W α L ls) α) =
          Sum.inl (smallEmbed ls j' a) at h
        exact Sum.inl.inj h

/-- Each listed small-copy embedding is injective in the alphabet. -/
theorem smallEmbed_injective {W α L : Type} (ls : List L) (j : Fin ls.length) :
    Function.Injective (smallEmbed (W := W) (α := α) ls j) := by
  induction ls with
  | nil => exact Fin.elim0 j
  | cons l ls ih =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · intro a b h
        exact Sum.inr.inj h
      · intro a b h
        exact ih j' (Sum.inl.inj h)

set_option maxHeartbeats 1000000 in
/-- Sequential rational direction choices make all listed small copies and all
large circles into one good family. -/
theorem exists_good_builtCircle {α ι : Type} [Fintype α] [Fintype ι]
    [DecidableEq ι] (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (hF : GoodFamily F)
    (hLarge : GoodFamily (fun w : ι → α => largeCircle γ F R w))
    (hscale : ∀ l : Combinatorics.Line α ι, 0 < lineScale γ l)
    (hshift : ∀ l : Combinatorics.Line α ι, 0 < lineShift γ F R l)
    (ls : List (Combinatorics.Line α ι)) :
    ∃ ps : BuildParams _ ls, GoodFamily (builtCircle γ F R ls ps) := by
  induction ls with
  | nil =>
      exact ⟨(), hLarge⟩
  | cons l ls ih =>
      obtain ⟨ps, hG⟩ := ih
      let H : α → Circle := lineBaseCircle γ F l
      let G := builtCircle γ F R ls ps
      have hH : GoodFamily H := by
        exact goodFamily_lineBaseCircle γ F l (hscale l) hF
      have hs : lineShift γ F R l ≠ 0 := ne_of_gt (hshift l)
      have hconcentric : ∀ a b, (H a).center = (G b).center →
          lineShift γ F R l ^ 2 - ((H a).radius - (G b).radius) ^ 2 ≠ 0 := by
        intro a b hc
        have hmatch : G (largeEmbed (α := α) ls (l a)) =
            largeCircle γ F R (l a) := builtCircle_largeEmbed γ F R ls ps (l a)
        have hcentMatch : (G (largeEmbed (α := α) ls (l a))).center =
            (H a).center := by
          rw [hmatch]
          exact (lineBase_center_eq_large_center γ F R l a).symm
        have hib : largeEmbed (α := α) ls (l a) = b := hG.2.1 (hcentMatch.trans hc)
        have hr : (G b).radius = (largeCircle γ F R (l a)).radius := by
          rw [← hib, hmatch]
        have hsum := lineShift_eq_radius_add γ F R l a
        change lineShift γ F R l = (H a).radius +
          (largeCircle γ F R (l a)).radius at hsum
        rw [← hr] at hsum
        have hpH : 0 < (H a).radius := hH.1 a
        have hpG : 0 < (G b).radius := hG.1 b
        have hp := mul_pos hpH hpG
        nlinarith
      obtain ⟨q, hnew⟩ := exists_good_rational_adjoinMoving H G hs hH hG hconcentric
      refine ⟨(q, ps), ?_⟩
      change GoodFamily (adjoinMoving (lineBaseCircle γ F l)
        (builtCircle γ F R ls ps) (lineShift γ F R l) (q : ℝ))
      exact hnew

/-- The recursively represented matched pair is externally tangent. -/
theorem built_matched_externallyTangent {α ι : Type} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (ls : List (Combinatorics.Line α ι)) (ps : BuildParams _ ls)
    (j : Fin ls.length) (a : α) :
    ExternallyTangent
      (builtCircle γ F R ls ps
        (largeEmbed (α := α) ls ((ls.get j) a)))
      (builtCircle γ F R ls ps (smallEmbed ls j a)) := by
  rw [builtCircle_largeEmbed, builtCircle_smallEmbed,
    moving_lineBase_eq_smallCircle]
  apply matched_externallyTangent
  intro l
  exact unitParam_norm _

/-- Every old tangency is reproduced in each recursively represented small copy. -/
theorem built_small_externallyTangent {α ι : Type} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (ls : List (Combinatorics.Line α ι)) (ps : BuildParams _ ls)
    (j : Fin ls.length) {a b : α} (hab : ExternallyTangent (F a) (F b)) :
    ExternallyTangent
      (builtCircle γ F R ls ps (smallEmbed ls j a))
      (builtCircle γ F R ls ps (smallEmbed ls j b)) := by
  rw [builtCircle_smallEmbed, builtCircle_smallEmbed,
    moving_lineBase_eq_smallCircle, moving_lineBase_eq_smallCircle]
  exact small_externallyTangent γ F R
    (fun _ => unitParam (directionAt ls ps j : ℝ)) (ls.get j) hab

/-- The Hales--Jewett coloring argument only needs every line to occur in the
recursive list; its geometric parameters may be chosen independently. -/
theorem built_noKColoring {α ι : Type} [Fintype ι] {k : ℕ}
    (F : α → Circle) (hF : NoKColoring F k)
    (hHJ : ∀ color : (ι → α) → Fin (k + 1),
      ∃ (l : Combinatorics.Line α ι) (c : Fin (k + 1)), ∀ a, color (l a) = c)
    (γ : ι → ℝ) (R : ℝ) (ls : List (Combinatorics.Line α ι))
    (hcomplete : ∀ l : Combinatorics.Line α ι, l ∈ ls)
    (ps : BuildParams _ ls) :
    NoKColoring (builtCircle γ F R ls ps) (k + 1) := by
  intro color
  let largeColor : (ι → α) → Fin (k + 1) := fun w =>
    color (largeEmbed (α := α) ls w)
  obtain ⟨l, c, hmono⟩ := hHJ largeColor
  obtain ⟨j, hj⟩ := List.get_of_mem (hcomplete l)
  subst l
  by_cases hex : ∃ a : α, color (smallEmbed ls j a) = c
  · obtain ⟨a, ha⟩ := hex
    refine ⟨largeEmbed (α := α) ls ((ls.get j) a), smallEmbed ls j a,
      largeEmbed_ne_smallEmbed ls _ j a,
      built_matched_externallyTangent γ F R ls ps j a, ?_⟩
    exact (hmono a).trans ha.symm
  · have hne (a : α) : color (smallEmbed ls j a) ≠ c := by
      intro h
      exact hex ⟨a, h⟩
    let smallColor : α → Fin k := fun a =>
      (finSuccAboveEquiv c).symm ⟨color (smallEmbed ls j a), hne a⟩
    obtain ⟨a, b, hab, ht, hc⟩ := hF smallColor
    have hc' : color (smallEmbed ls j a) = color (smallEmbed ls j b) := by
      have hs : (⟨color (smallEmbed ls j a), hne a⟩ :
          {x : Fin (k + 1) // x ≠ c}) =
          ⟨color (smallEmbed ls j b), hne b⟩ := by
        apply (finSuccAboveEquiv c).symm.injective
        exact hc
      exact congrArg Subtype.val hs
    exact ⟨smallEmbed ls j a, smallEmbed ls j b,
      fun h => hab (smallEmbed_injective ls j h),
      built_small_externallyTangent γ F R ls ps j ht, hc'⟩

/-! ## Rationality of the complete boosted family -/

/-- A real number lying in the canonical copy of the rationals. -/
def IsRationalReal (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

/-- A circle with rational center coordinates and rational radius. -/
def RationalCircle (A : Circle) : Prop :=
  IsRationalReal A.center.1 ∧ IsRationalReal A.center.2 ∧ IsRationalReal A.radius

/-- Pointwise rationality of an indexed circle family. -/
def RationalFamily {α : Type*} (F : α → Circle) : Prop := ∀ a, RationalCircle (F a)

@[simp] theorem rationalReal_zero : IsRationalReal 0 := ⟨0, by norm_num⟩
theorem rationalReal_add {x y : ℝ} (hx : IsRationalReal x) (hy : IsRationalReal y) :
    IsRationalReal (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by norm_num⟩

theorem rationalReal_sub {x y : ℝ} (hx : IsRationalReal x) (hy : IsRationalReal y) :
    IsRationalReal (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by norm_num⟩

theorem rationalReal_mul {x y : ℝ} (hx : IsRationalReal x) (hy : IsRationalReal y) :
    IsRationalReal (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by norm_num⟩

theorem rationalReal_sum {σ : Type*} (s : Finset σ) (f : σ → ℝ)
    (hf : ∀ i ∈ s, IsRationalReal (f i)) : IsRationalReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact rationalReal_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Rational parameters give a rational point on the unit circle. -/
theorem rational_unitParam (q : ℚ) :
    IsRationalReal (unitParam (q : ℝ)).1 ∧
      IsRationalReal (unitParam (q : ℝ)).2 := by
  constructor
  · refine ⟨(1 - q ^ 2) / (1 + q ^ 2), ?_⟩
    norm_num [unitParam]
  · refine ⟨2 * q / (1 + q ^ 2), ?_⟩
    norm_num [unitParam]

/-- Rational source data and rational weights produce rational large circles. -/
theorem rational_largeCircle {α ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (hγ : ∀ i, IsRationalReal (γ i)) (hF : RationalFamily F)
    (hR : IsRationalReal R) (w : ι → α) :
    RationalCircle (largeCircle γ F R w) := by
  have hx : IsRationalReal (weighted γ (fun a => (F a).center.1) w) := by
    apply rationalReal_sum Finset.univ (fun i => γ i * (F (w i)).center.1)
    intro i hi
    exact rationalReal_mul (hγ i) (hF (w i)).1
  have hy : IsRationalReal (weighted γ (fun a => (F a).center.2) w) := by
    apply rationalReal_sum Finset.univ (fun i => γ i * (F (w i)).center.2)
    intro i hi
    exact rationalReal_mul (hγ i) (hF (w i)).2.1
  have hr : IsRationalReal (wordRadius γ F w) := by
    apply rationalReal_sum Finset.univ (fun i => γ i * (F (w i)).radius)
    intro i hi
    exact rationalReal_mul (hγ i) (hF (w i)).2.2
  exact ⟨hx, hy, rationalReal_sub hR hr⟩

/-- Rational source data give rational untranslated line copies. -/
theorem rational_lineBaseCircle {α ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle)
    (hγ : ∀ i, IsRationalReal (γ i)) (hF : RationalFamily F)
    (l : Combinatorics.Line α ι) (a : α) :
    RationalCircle (lineBaseCircle γ F l a) := by
  have hx : IsRationalReal (weighted γ (fun z => (F z).center.1) (l a)) := by
    apply rationalReal_sum Finset.univ (fun i => γ i * (F (l a i)).center.1)
    intro i hi
    exact rationalReal_mul (hγ i) (hF _).1
  have hy : IsRationalReal (weighted γ (fun z => (F z).center.2) (l a)) := by
    apply rationalReal_sum Finset.univ (fun i => γ i * (F (l a i)).center.2)
    intro i hi
    exact rationalReal_mul (hγ i) (hF _).2.1
  have hs : IsRationalReal (lineScale γ l) := by
    apply rationalReal_sum Finset.univ (fun i =>
      match l.idxFun i with | none => γ i | some _ => 0)
    intro i hi
    cases l.idxFun i <;> simp [hγ i]
  exact ⟨hx, hy, rationalReal_mul hs (hF a).2.2⟩

/-- Every line translation length is rational. -/
theorem rational_lineShift {α ι : Type*} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (hγ : ∀ i, IsRationalReal (γ i)) (hF : RationalFamily F)
    (hR : IsRationalReal R) (l : Combinatorics.Line α ι) :
    IsRationalReal (lineShift γ F R l) := by
  apply rationalReal_sub hR
  apply rationalReal_sum Finset.univ (fun i =>
    match l.idxFun i with | none => 0 | some a => γ i * (F a).radius)
  intro i hi
  cases h : l.idxFun i with
  | none => simp
  | some a =>
      simp only
      exact rationalReal_mul (hγ i) (hF a).2.2

/-- Rational translation along a rational unit direction preserves circle
rationality. -/
theorem rational_movingCircle (A : Circle) (hA : RationalCircle A)
    {shift : ℝ} (hshift : IsRationalReal shift) (q : ℚ) :
    RationalCircle (movingCircle A.center A.radius shift (q : ℝ)) := by
  obtain ⟨hu, hv⟩ := rational_unitParam q
  exact ⟨rationalReal_add hA.1 (rationalReal_mul hshift hu),
    rationalReal_add hA.2.1 (rationalReal_mul hshift hv), hA.2.2⟩

/-- All circles produced by the recursive rational-direction fold are rational. -/
theorem rational_builtCircle {α ι : Type} [Fintype ι]
    (γ : ι → ℝ) (F : α → Circle) (R : ℝ)
    (hγ : ∀ i, IsRationalReal (γ i)) (hF : RationalFamily F)
    (hR : IsRationalReal R) (ls : List (Combinatorics.Line α ι))
    (ps : BuildParams _ ls) : RationalFamily (builtCircle γ F R ls ps) := by
  induction ls with
  | nil =>
      intro w
      exact rational_largeCircle γ F R hγ hF hR w
  | cons l ls ih =>
      rcases ps with ⟨q, ps⟩
      intro x
      cases x with
      | inl b => exact ih ps b
      | inr a =>
          exact rational_movingCircle (lineBaseCircle γ F l a)
            (rational_lineBaseCircle γ F hγ hF l a)
            (rational_lineShift γ F R hγ hF hR l) q

instance builtIndexNonempty {W α L : Type} [Nonempty W]
    (ls : List L) : Nonempty (BuiltIndex W α L ls) := by
  induction ls with
  | nil => simpa [BuiltIndex] using (inferInstance : Nonempty W)
  | cons l ls ih =>
      exact ⟨Sum.inl (Classical.choice ih)⟩

/-- Fully geometric Hales--Jewett successor: positivity, center injectivity,
absence of internal tangencies and coaxial triples all survive while the
required number of colors rises by one. -/
theorem exists_good_rational_noKColoring_succ {α : Type} [Fintype α] [Nonempty α]
    {k : ℕ} (F : α → Circle) (hgood : GoodFamily F)
    (hrat : RationalFamily F) (hno : NoKColoring F k) :
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β),
      ∃ G : β → Circle,
        GoodFamily G ∧ RationalFamily G ∧ NoKColoring G (k + 1) := by
  classical
  obtain ⟨ι, ιfin, hHJ⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension α (Fin (k + 1))
  letI : Fintype ι := ιfin
  letI : Finite (Combinatorics.Line α ι) := Finite.of_injective
    (fun l : Combinatorics.Line α ι => l.idxFun) (by
      rintro ⟨l, hl⟩ ⟨m, hm⟩ h
      simp only at h
      subst m
      rfl)
  letI : Fintype (Combinatorics.Line α ι) := Fintype.ofFinite _
  obtain ⟨γ, R, hγrat, hRrat, hLarge, hscale, hshift0⟩ :=
    exists_good_rational_large_parameters (ι := ι) F hgood
  have hshift : ∀ l : Combinatorics.Line α ι, 0 < lineShift γ F R l := by
    intro l
    exact hshift0 l
  let ls : List (Combinatorics.Line α ι) := Finset.univ.toList
  obtain ⟨ps, hbuilt⟩ :=
    exists_good_builtCircle γ F R hgood hLarge hscale hshift ls
  let β := BuiltIndex (ι → α) α (Combinatorics.Line α ι) ls
  let G : β → Circle := builtCircle γ F R ls ps
  have hbuiltRat : RationalFamily G :=
    rational_builtCircle γ F R (fun i => hγrat i) hrat hRrat ls ps
  refine ⟨β, inferInstance, inferInstance, G, hbuilt, hbuiltRat, ?_⟩
  apply built_noKColoring F hno hHJ γ R ls
  intro l
  simp [ls]

/-- Starting from one positive circle and iterating the geometric successor
produces finite good rational-parameter circle data of arbitrary chromatic
number.  Rationality of the resulting circle coordinates is packaged below. -/
theorem exists_finite_good_rational_noKColoring (k : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α),
      ∃ F : α → Circle,
        GoodFamily F ∧ RationalFamily F ∧ NoKColoring F k := by
  induction k with
  | zero =>
      let F : Unit → Circle := fun _ => ⟨(0, 0), 1⟩
      have hgood : GoodFamily F := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a
          norm_num [F]
        · intro a b h
          exact Subsingleton.elim a b
        · intro a b hab
          exact (hab (Subsingleton.elim a b)).elim
        · intro v hvi hc
          have hv : v 0 = v 1 := Subsingleton.elim _ _
          exact (show (0 : Fin 3) ≠ 1 by decide) (hvi hv)
      have hrat : RationalFamily F := by
        intro a
        refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> norm_num [F]
      have hno : NoKColoring F 0 := by
        intro color
        exact Fin.elim0 (color ())
      exact ⟨Unit, inferInstance, inferInstance, F, hgood, hrat, hno⟩
  | succ k ih =>
      obtain ⟨α, αfin, αne, F, hgood, hrat, hno⟩ := ih
      letI : Fintype α := αfin
      letI : Nonempty α := αne
      exact exists_good_rational_noKColoring_succ F hgood hrat hno

end

end GenericBooster
end Circle
/-! ### Upstream module `Research/QuadGeneric.lean` -/

/-!
# The four-circle inversion genericity lemma

A rational parametrization of a circle reduces the exceptional four-circle
identity to a product in `ℝ[X]`.  This file supplies the algebraic step needed
to show that the identity cannot hold for four distinct positive circles with
no coaxial triple.
-/

namespace Circle
namespace QuadGeneric

open _root_.Polynomial

noncomputable section

/-- Coefficients of a generalized circle equation
`a(x²+y²)+b x+c y+d`. -/
structure GenCircle where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Evaluation of a generalized circle equation. -/
def GenCircle.eval (G : GenCircle) (p : Point) : ℝ :=
  G.a * (p.1 ^ 2 + p.2 ^ 2) + G.b * p.1 + G.c * p.2 + G.d

/-- The generalized-circle equation of an actual circle. -/
def circleEquation (Z : Circle) : GenCircle where
  a := 1
  b := -2 * Z.center.1
  c := -2 * Z.center.2
  d := q Z

@[simp] theorem circleEquation_eval (Z : Circle) (O : Point) :
    (circleEquation Z).eval O = inversionDenom O Z := by
  simp only [GenCircle.eval, circleEquation, inversionDenom, sqDist, q]
  ring

/-- Denominator and coordinate numerators for the standard rational
parametrization of the circumference of `D`. -/
def denPoly : ℝ[X] := 1 + X ^ 2

def xNumPoly (D : Circle) : ℝ[X] :=
  C (D.center.1 + D.radius) + C (D.center.1 - D.radius) * X ^ 2

def yNumPoly (D : Circle) : ℝ[X] :=
  C D.center.2 * denPoly + C (2 * D.radius) * X

/-- Homogeneous pullback of a generalized circle equation along that rational
parametrization. -/
def pullbackPoly (G : GenCircle) (D : Circle) : ℝ[X] :=
  C G.a * (xNumPoly D ^ 2 + yNumPoly D ^ 2) +
    C G.b * xNumPoly D * denPoly + C G.c * yNumPoly D * denPoly +
    C G.d * denPoly ^ 2

/-- The corresponding parametrized point. -/
def circleParam (D : Circle) (t : ℝ) : Point :=
  let den := 1 + t ^ 2
  ((D.center.1 + D.radius + (D.center.1 - D.radius) * t ^ 2) / den,
   (D.center.2 * den + 2 * D.radius * t) / den)

private theorem den_ne_zero (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity

/-- Evaluation of the polynomial pullback is the denominator-squared
geometric evaluation. -/
theorem eval_pullbackPoly (G : GenCircle) (D : Circle) (t : ℝ) :
    Polynomial.eval t (pullbackPoly G D) =
      (1 + t ^ 2) ^ 2 * G.eval (circleParam D t) := by
  simp only [pullbackPoly, xNumPoly, yNumPoly, denPoly, circleParam,
    GenCircle.eval, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  field_simp [den_ne_zero t]
  <;> ring

/-- The parametrized point lies on `D`. -/
theorem circleParam_on (D : Circle) (t : ℝ) :
    inversionDenom (circleParam D t) D = 0 := by
  simp only [circleParam, inversionDenom, sqDist]
  field_simp [den_ne_zero t]
  <;> ring

/-- A generalized circle whose pullback vanishes identically is proportional
to the equation of the parametrized positive-radius circle. -/
theorem proportional_of_pullback_eq_zero (G : GenCircle) (D : Circle)
    (hr : D.radius ≠ 0) (hpoly : pullbackPoly G D = 0) :
    ∃ μ : ℝ, G.a = μ ∧ G.b = -2 * μ * D.center.1 ∧
      G.c = -2 * μ * D.center.2 ∧ G.d = μ * q D := by
  have h0 : G.eval (circleParam D 0) = 0 := by
    have he := congrArg (Polynomial.eval 0) hpoly
    rw [eval_pullbackPoly] at he
    norm_num at he ⊢
    exact he
  have h1 : G.eval (circleParam D 1) = 0 := by
    have he := congrArg (Polynomial.eval 1) hpoly
    rw [eval_pullbackPoly] at he
    norm_num at he
    exact he
  have hm1 : G.eval (circleParam D (-1)) = 0 := by
    have he := congrArg (Polynomial.eval (-1)) hpoly
    rw [eval_pullbackPoly] at he
    norm_num at he
    exact he
  simp only [circleParam, GenCircle.eval] at h0 h1 hm1
  norm_num at h0 h1 hm1
  have hcprod : D.radius * (G.c + 2 * G.a * D.center.2) = 0 := by
    linear_combination (h1 - hm1) / 2
  have hc : G.c = -2 * G.a * D.center.2 := by
    have := (mul_eq_zero.mp hcprod).resolve_left hr
    linarith
  have hbprod : D.radius * (G.b + 2 * G.a * D.center.1) = 0 := by
    linear_combination h0 - (h1 + hm1) / 2
  have hb : G.b = -2 * G.a * D.center.1 := by
    have := (mul_eq_zero.mp hbprod).resolve_left hr
    linarith
  refine ⟨G.a, rfl, hb, hc, ?_⟩
  simp only [q]
  rw [hb, hc] at h0
  linear_combination h0

/-- Distinct positive-radius circles give nonzero pullback polynomials on each
other's rational parametrizations. -/
theorem pullback_circle_ne_zero (Z D : Circle) (hZ : 0 < Z.radius)
    (hD : 0 < D.radius) (hne : Z ≠ D) :
    pullbackPoly (circleEquation Z) D ≠ 0 := by
  intro hp
  obtain ⟨μ, ha, hb, hc, hd⟩ :=
    proportional_of_pullback_eq_zero (circleEquation Z) D (ne_of_gt hD) hp
  simp only [circleEquation] at ha hb hc hd
  have hμ : μ = 1 := by linarith
  subst μ
  have hx : Z.center.1 = D.center.1 := by linarith
  have hy : Z.center.2 = D.center.2 := by linarith
  have hr2 : Z.radius ^ 2 = D.radius ^ 2 := by
    simp only [q] at hd
    rw [hx, hy] at hd
    nlinarith
  have hr : Z.radius = D.radius := by nlinarith
  apply hne
  cases Z with
  | mk z rz =>
      cases D with
      | mk d rd =>
          simp only [Circle.mk.injEq]
          exact ⟨Prod.ext hx hy, hr⟩

/-- Generalized-circle coefficients of the inverse-center collinearity locus
of three circles. -/
def tripleEquation (A B C : Circle) : GenCircle where
  a := -detCols (fun _ => 1) (fun Z => Z.center.1)
    (fun Z => Z.center.2) A B C
  b := -detCols (fun _ => 1) (fun Z => Z.center.2) q A B C
  c := detCols (fun _ => 1) (fun Z => Z.center.1) q A B C
  d := detCols (fun Z => Z.center.1) (fun Z => Z.center.2) q A B C

@[simp] theorem tripleEquation_eval (A B C : Circle) (O : Point) :
    (tripleEquation A B C).eval O = clearedInverseCenterTriple O A B C := by
  rw [clearedInverseCenterTriple_eq]
  simp only [tripleEquation, GenCircle.eval]
  ring

/-- If the four-circle cleared determinant vanishes for every inversion center,
then the triple locus of any three is a scalar multiple of the fourth circle,
provided the fourth circle is distinct from them. -/
theorem triple_locus_of_universal_quad (A B C D : Circle)
    (hA : 0 < A.radius) (hB : 0 < B.radius) (hC : 0 < C.radius)
    (hD : 0 < D.radius) (hAD : A ≠ D) (hBD : B ≠ D) (hCD : C ≠ D)
    (hall : ∀ O : Point, clearedInverseCenterQuad O A B C D = 0) :
    ∃ μ : ℝ, ∀ O : Point,
      clearedInverseCenterTriple O A B C = μ * inversionDenom O D := by
  let PA := pullbackPoly (circleEquation A) D
  let PB := pullbackPoly (circleEquation B) D
  let PC := pullbackPoly (circleEquation C) D
  let PT := pullbackPoly (tripleEquation A B C) D
  have hgeom (t : ℝ) :
      inversionDenom (circleParam D t) A *
        inversionDenom (circleParam D t) B *
        inversionDenom (circleParam D t) C *
        clearedInverseCenterTriple (circleParam D t) A B C = 0 := by
    have hq := hall (circleParam D t)
    rw [clearedInverseCenterQuad_on_circle _ A B C D (circleParam_on D t)] at hq
    have hr2 : 0 < D.radius ^ 2 := sq_pos_of_pos hD
    nlinarith
  have hpoly : PA * PB * PC * PT = 0 := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul, eval_zero]
    dsimp [PA, PB, PC, PT]
    rw [eval_pullbackPoly, eval_pullbackPoly, eval_pullbackPoly,
      eval_pullbackPoly]
    simp only [circleEquation_eval, tripleEquation_eval]
    linear_combination ((1 + t ^ 2) ^ 8) * hgeom t
  have hPA : PA ≠ 0 := by
    dsimp [PA]
    exact pullback_circle_ne_zero A D hA hD hAD
  have hPB : PB ≠ 0 := by
    dsimp [PB]
    exact pullback_circle_ne_zero B D hB hD hBD
  have hPC : PC ≠ 0 := by
    dsimp [PC]
    exact pullback_circle_ne_zero C D hC hD hCD
  have hPT : PT = 0 := by
    rcases mul_eq_zero.mp hpoly with hpabc | hpT
    · rcases mul_eq_zero.mp hpabc with hpab | hpC
      · rcases mul_eq_zero.mp hpab with hpA | hpB
        · exact False.elim (hPA hpA)
        · exact False.elim (hPB hpB)
      · exact False.elim (hPC hpC)
    · exact hpT
  obtain ⟨μ, ha, hb, hc, hd⟩ := proportional_of_pullback_eq_zero
    (tripleEquation A B C) D (ne_of_gt hD) hPT
  refine ⟨μ, fun O => ?_⟩
  rw [← tripleEquation_eval]
  simp only [GenCircle.eval]
  rw [ha, hb, hc, hd]
  rw [← circleEquation_eval D O]
  simp only [circleEquation, GenCircle.eval]
  ring

/-- Under the additional noncoaxiality hypothesis, the scalar in the preceding
locus identity is nonzero. -/
theorem nonzero_triple_locus_of_universal_quad (A B C D : Circle)
    (hA : 0 < A.radius) (hB : 0 < B.radius) (hC : 0 < C.radius)
    (hD : 0 < D.radius) (hAD : A ≠ D) (hBD : B ≠ D) (hCD : C ≠ D)
    (hnc : ¬ Coaxial3 A B C)
    (hall : ∀ O : Point, clearedInverseCenterQuad O A B C D = 0) :
    ∃ μ : ℝ, μ ≠ 0 ∧ ∀ O : Point,
      clearedInverseCenterTriple O A B C = μ * inversionDenom O D := by
  obtain ⟨μ, hμ⟩ := triple_locus_of_universal_quad A B C D
    hA hB hC hD hAD hBD hCD hall
  refine ⟨μ, ?_, hμ⟩
  intro hz
  subst μ
  apply hnc
  rw [coaxial3_iff_cleared_eq_zero]
  intro O
  simpa using hμ O

/-- Four distinct positive circles with no coaxial triple cannot have an
identically vanishing inverse-center cyclic determinant.  Three row orderings
are stated explicitly so the theorem can be applied without relying on hidden
permutation conventions. -/
theorem not_universal_inverse_cyclic_quad (A B C D : Circle)
    (hA : 0 < A.radius) (hB : 0 < B.radius)
    (hC : 0 < C.radius) (hD : 0 < D.radius)
    (hABne : A ≠ B) (hACne : A ≠ C) (hADne : A ≠ D)
    (hBCne : B ≠ C) (hBDne : B ≠ D) (hCDne : C ≠ D)
    (hncABC : ¬ Coaxial3 A B C) (hncBCD : ¬ Coaxial3 B C D)
    (hncACD : ¬ Coaxial3 A C D)
    (h₁ : ∀ O : Point, clearedInverseCenterQuad O A B C D = 0)
    (h₂ : ∀ O : Point, clearedInverseCenterQuad O B C D A = 0)
    (h₃ : ∀ O : Point, clearedInverseCenterQuad O A C D B = 0) : False := by
  obtain ⟨μ₁, hμ₁, hl₁⟩ := nonzero_triple_locus_of_universal_quad A B C D
    hA hB hC hD hADne hBDne hCDne hncABC h₁
  obtain ⟨hDA, hDB, hDC⟩ := orthogonal_of_triple_locus A B C D hμ₁ hl₁
  obtain ⟨μ₂, hμ₂, hl₂⟩ := nonzero_triple_locus_of_universal_quad B C D A
    hB hC hD hA hABne.symm hACne.symm hADne.symm hncBCD h₂
  obtain ⟨hAB, hAC, hAD⟩ := orthogonal_of_triple_locus B C D A hμ₂ hl₂
  obtain ⟨μ₃, hμ₃, hl₃⟩ := nonzero_triple_locus_of_universal_quad A C D B
    hA hC hD hB hABne hBCne.symm hBDne.symm hncACD h₃
  obtain ⟨hBA, hBC, hBD⟩ := orthogonal_of_triple_locus A C D B hμ₃ hl₃
  apply not_four_pairwise_inversiveOrthogonal A B C D hA hB hC hD
    hAB hAC hAD hBC hBD
  rw [inversiveInner_comm]
  exact hDC

/-- Clean nondegeneracy form: for four distinct positive circles with the three
relevant triples noncoaxial, the cleared cyclic determinant is nonzero for some
inversion center. -/
theorem exists_center_clearedInverseCenterQuad_ne_zero (A B C D : Circle)
    (hA : 0 < A.radius) (hB : 0 < B.radius)
    (hC : 0 < C.radius) (hD : 0 < D.radius)
    (hABne : A ≠ B) (hACne : A ≠ C) (hADne : A ≠ D)
    (hBCne : B ≠ C) (hBDne : B ≠ D) (hCDne : C ≠ D)
    (hncABC : ¬ Coaxial3 A B C) (hncBCD : ¬ Coaxial3 B C D)
    (hncACD : ¬ Coaxial3 A C D) :
    ∃ O : Point, clearedInverseCenterQuad O A B C D ≠ 0 := by
  by_contra hex
  push_neg at hex
  apply not_universal_inverse_cyclic_quad A B C D hA hB hC hD
    hABne hACne hADne hBCne hBDne hCDne hncABC hncBCD hncACD hex
  · intro O
    rw [clearedInverseCenterQuad_rotate]
    simp [hex O]
  · intro O
    rw [clearedInverseCenterQuad_cycle_last_three]
    exact hex O

end

end QuadGeneric
end Circle
/-! ### Upstream module `Research/RationalInversion.lean` -/

/-!
# Simultaneous rational choice of an inversion center

The exceptional denominator, collinearity, and concyclicity conditions are
represented as bivariate polynomials.  A nonzero finite product cannot vanish
on every rational point, by multivariate polynomial extensionality on the
infinite rational grid.
-/

namespace Circle
namespace RationalInversion

open MvPolynomial

noncomputable section

abbrev Var := Fin 2

/-- Coordinate variables for an inversion center. -/
def U : MvPolynomial Var ℝ := X 0
def V : MvPolynomial Var ℝ := X 1

/-- Relative coordinate and power polynomials. -/
def xPoly (Z : Circle) : MvPolynomial Var ℝ := C Z.center.1 - U
def yPoly (Z : Circle) : MvPolynomial Var ℝ := C Z.center.2 - V
def denomPoly (Z : Circle) : MvPolynomial Var ℝ :=
  xPoly Z ^ 2 + yPoly Z ^ 2 - C (Z.radius ^ 2)

/-- Three-by-three determinant over an arbitrary commutative ring. -/
def det3R {R : Type*} [CommRing R] (f g h : Circle → R)
    (A B Cc : Circle) : R :=
  f A * (g B * h Cc - g Cc * h B) -
  g A * (f B * h Cc - f Cc * h B) +
  h A * (f B * g Cc - f Cc * g B)

/-- Four-by-four determinant over an arbitrary commutative ring. -/
def det4R {R : Type*} [CommRing R] (f g h j : Circle → R)
    (A B Cc D : Circle) : R :=
  f A * det3R g h j B Cc D - g A * det3R f h j B Cc D +
    h A * det3R f g j B Cc D - j A * det3R f g h B Cc D

/-- Polynomial for inverse-center collinearity of a triple. -/
def triplePoly (A B Cc : Circle) : MvPolynomial Var ℝ :=
  det3R xPoly yPoly denomPoly A B Cc

/-- Polynomial for inverse-center generalized concyclicity of a quadruple. -/
def quadPoly (A B Cc D : Circle) : MvPolynomial Var ℝ :=
  det4R (fun Z => xPoly Z ^ 2 + yPoly Z ^ 2)
    (fun Z => xPoly Z * denomPoly Z)
    (fun Z => yPoly Z * denomPoly Z)
    (fun Z => denomPoly Z ^ 2) A B Cc D

/-- Evaluating the denominator polynomial recovers circle power. -/
@[simp] theorem eval_denomPoly (O : Var → ℝ) (Z : Circle) :
    MvPolynomial.eval O (denomPoly Z) = inversionDenom (O 0, O 1) Z := by
  simp only [denomPoly, xPoly, yPoly, U, V, map_sub, map_add, map_pow,
    eval_C, eval_X, inversionDenom, sqDist]

/-- Evaluating the triple polynomial recovers the cleared triple determinant. -/
@[simp] theorem eval_triplePoly (O : Var → ℝ) (A B Cc : Circle) :
    MvPolynomial.eval O (triplePoly A B Cc) =
      clearedInverseCenterTriple (O 0, O 1) A B Cc := by
  simp only [triplePoly, det3R, xPoly, yPoly, denomPoly, U, V,
    map_sub, map_add, map_mul, map_pow, eval_C, eval_X,
    clearedInverseCenterTriple, detCols, inversionDenom, sqDist]

/-- Evaluating the quadruple polynomial recovers the cleared cyclic determinant. -/
@[simp] theorem eval_quadPoly (O : Var → ℝ) (A B Cc D : Circle) :
    MvPolynomial.eval O (quadPoly A B Cc D) =
      clearedInverseCenterQuad (O 0, O 1) A B Cc D := by
  simp only [quadPoly, det4R, det3R, xPoly, yPoly, denomPoly, U, V,
    map_sub, map_add, map_mul, map_pow, eval_C, eval_X,
    clearedInverseCenterQuad, det4Cols, detCols, inversionDenom, sqDist]

/-- Positive-radius denominator polynomials are nonzero. -/
theorem denomPoly_ne_zero (Z : Circle) (hr : 0 < Z.radius) :
    denomPoly Z ≠ 0 := by
  intro hp
  -- Use the center itself, with its two coordinates assigned separately.
  let o : Var → ℝ := fun i => if i = 0 then Z.center.1 else Z.center.2
  have he := congrArg (MvPolynomial.eval o) hp
  rw [eval_denomPoly] at he
  norm_num [o, inversionDenom, sqDist] at he
  nlinarith

/-- A noncoaxial triple has a genuinely nonzero exceptional polynomial. -/
theorem triplePoly_ne_zero (A B Cc : Circle) (hnc : ¬ Coaxial3 A B Cc) :
    triplePoly A B Cc ≠ 0 := by
  intro hp
  apply hnc
  rw [coaxial3_iff_cleared_eq_zero]
  intro O
  let x : Var → ℝ := fun i => if i = 0 then O.1 else O.2
  have he := congrArg (MvPolynomial.eval x) hp
  rw [eval_triplePoly] at he
  simpa [x] using he

/-- F-013 implies that every eligible quadruple polynomial is nonzero. -/
theorem quadPoly_ne_zero (A B Cc D : Circle)
    (hA : 0 < A.radius) (hB : 0 < B.radius)
    (hC : 0 < Cc.radius) (hD : 0 < D.radius)
    (hABne : A ≠ B) (hACne : A ≠ Cc) (hADne : A ≠ D)
    (hBCne : B ≠ Cc) (hBDne : B ≠ D) (hCDne : Cc ≠ D)
    (hncABC : ¬ Coaxial3 A B Cc) (hncBCD : ¬ Coaxial3 B Cc D)
    (hncACD : ¬ Coaxial3 A Cc D) :
    quadPoly A B Cc D ≠ 0 := by
  obtain ⟨O, hO⟩ := QuadGeneric.exists_center_clearedInverseCenterQuad_ne_zero
    A B Cc D hA hB hC hD hABne hACne hADne hBCne hBDne hCDne
    hncABC hncBCD hncACD
  intro hp
  let x : Var → ℝ := fun i => if i = 0 then O.1 else O.2
  have he := congrArg (MvPolynomial.eval x) hp
  rw [eval_quadPoly] at he
  exact hO (by simpa [x] using he)

variable {α : Type*} [Fintype α]

/-- Product of all denominator constraints for a finite family. -/
def denomProduct (F : α → Circle) : MvPolynomial Var ℝ :=
  ∏ i : α, denomPoly (F i)

/-- A triple contributes its exceptional polynomial only when its index map is
injective; repeated-index tuples contribute `1`. -/
noncomputable def tripleFactor (F : α → Circle) (v : Fin 3 → α) : MvPolynomial Var ℝ := by
  classical
  exact if Function.Injective v then triplePoly (F (v 0)) (F (v 1)) (F (v 2)) else 1

def tripleProduct (F : α → Circle) : MvPolynomial Var ℝ :=
  ∏ v : Fin 3 → α, tripleFactor F v

/-- Analogous factor and product over ordered quadruples. -/
noncomputable def quadFactor (F : α → Circle) (v : Fin 4 → α) : MvPolynomial Var ℝ := by
  classical
  exact if Function.Injective v then
    quadPoly (F (v 0)) (F (v 1)) (F (v 2)) (F (v 3)) else 1

def quadProduct (F : α → Circle) : MvPolynomial Var ℝ :=
  ∏ v : Fin 4 → α, quadFactor F v

def exceptionalProduct (F : α → Circle) : MvPolynomial Var ℝ :=
  denomProduct F * tripleProduct F * quadProduct F

/-- The finite exceptional product is nonzero for a positive injective family
with no coaxial triple. -/
theorem exceptionalProduct_ne_zero (F : α → Circle)
    (hpos : ∀ i, 0 < (F i).radius) (hinj : Function.Injective F)
    (hnc : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2))) :
    exceptionalProduct F ≠ 0 := by
  classical
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact denomPoly_ne_zero (F i) (hpos i)
    · apply Finset.prod_ne_zero_iff.mpr
      intro v hv
      simp only [tripleFactor]
      split_ifs with hvi
      · exact triplePoly_ne_zero _ _ _ (hnc v hvi)
      · exact one_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    simp only [quadFactor]
    split_ifs with hvi
    · have h01 : v 0 ≠ v 1 := fun h =>
        (show (0 : Fin 4) ≠ 1 by decide) (hvi h)
      have h02 : v 0 ≠ v 2 := fun h =>
        (show (0 : Fin 4) ≠ 2 by decide) (hvi h)
      have h03 : v 0 ≠ v 3 := fun h =>
        (show (0 : Fin 4) ≠ 3 by decide) (hvi h)
      have h12 : v 1 ≠ v 2 := fun h =>
        (show (1 : Fin 4) ≠ 2 by decide) (hvi h)
      have h13 : v 1 ≠ v 3 := fun h =>
        (show (1 : Fin 4) ≠ 3 by decide) (hvi h)
      have h23 : v 2 ≠ v 3 := fun h =>
        (show (2 : Fin 4) ≠ 3 by decide) (hvi h)
      let t012 : Fin 3 → α := ![v 0, v 1, v 2]
      let t123 : Fin 3 → α := ![v 1, v 2, v 3]
      let t023 : Fin 3 → α := ![v 0, v 2, v 3]
      have hi012 : Function.Injective t012 := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [t012]
      have hi123 : Function.Injective t123 := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [t123]
      have hi023 : Function.Injective t023 := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [t023]
      apply quadPoly_ne_zero
      · exact hpos (v 0)
      · exact hpos (v 1)
      · exact hpos (v 2)
      · exact hpos (v 3)
      · exact fun h => h01 (hinj h)
      · exact fun h => h02 (hinj h)
      · exact fun h => h03 (hinj h)
      · exact fun h => h12 (hinj h)
      · exact fun h => h13 (hinj h)
      · exact fun h => h23 (hinj h)
      · simpa [t012] using hnc t012 hi012
      · simpa [t123] using hnc t123 hi123
      · simpa [t023] using hnc t023 hi023
    · exact one_ne_zero

/-- The real casts of rational numbers form an infinite coordinate set. -/
def ratRange : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))

private theorem ratRange_infinite : ratRange.Infinite :=
  Set.infinite_range_of_injective Rat.cast_injective

/-- A nonzero bivariate real polynomial is nonzero at some rational point. -/
theorem exists_rational_eval_ne_zero (P : MvPolynomial Var ℝ) (hP : P ≠ 0) :
    ∃ (o : ℚ × ℚ),
      MvPolynomial.eval (fun i => if i = 0 then (o.1 : ℝ) else (o.2 : ℝ)) P ≠ 0 := by
  have hex : ∃ x : Var → ℝ,
      x ∈ Set.pi Set.univ (fun _ => ratRange) ∧ MvPolynomial.eval x P ≠ 0 := by
    by_contra hn
    have hall : ∀ x : Var → ℝ, x ∈ Set.pi Set.univ (fun _ => ratRange) →
        MvPolynomial.eval x P = 0 := by
      intro x hx
      by_contra hne
      exact hn ⟨x, hx, hne⟩
    apply hP
    apply MvPolynomial.funext_set (fun _ : Var => ratRange)
      (fun _ => ratRange_infinite)
    intro x hx
    simpa using hall x hx
  obtain ⟨x, hx, heval⟩ := hex
  obtain ⟨u, hu⟩ := hx 0 (Set.mem_univ 0)
  obtain ⟨v, hv⟩ := hx 1 (Set.mem_univ 1)
  refine ⟨(u, v), ?_⟩
  have hfun : x = fun i => if i = 0 then (u : ℝ) else (v : ℝ) := by
    funext i
    fin_cases i
    · simpa using hu.symm
    · simpa using hv.symm
  simpa [hfun] using heval

/-- Simultaneous rational avoidance of every denominator, triple, and quadruple
exception for a finite good circle family. -/
theorem exists_rational_good_inversion_center (F : α → Circle)
    (hpos : ∀ i, 0 < (F i).radius) (hinj : Function.Injective F)
    (hnc : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Coaxial3 (F (v 0)) (F (v 1)) (F (v 2))) :
    ∃ (o : ℚ × ℚ),
      (∀ i, inversionDenom ((o.1 : ℝ), (o.2 : ℝ)) (F i) ≠ 0) ∧
      (∀ v : Fin 3 → α, Function.Injective v →
        clearedInverseCenterTriple ((o.1 : ℝ), (o.2 : ℝ))
          (F (v 0)) (F (v 1)) (F (v 2)) ≠ 0) ∧
      (∀ v : Fin 4 → α, Function.Injective v →
        clearedInverseCenterQuad ((o.1 : ℝ), (o.2 : ℝ))
          (F (v 0)) (F (v 1)) (F (v 2)) (F (v 3)) ≠ 0) := by
  classical
  obtain ⟨o, ho⟩ := exists_rational_eval_ne_zero (exceptionalProduct F)
    (exceptionalProduct_ne_zero F hpos hinj hnc)
  let x : Var → ℝ := fun i => if i = 0 then (o.1 : ℝ) else (o.2 : ℝ)
  have hdenProd : MvPolynomial.eval x (denomProduct F) ≠ 0 := by
    intro hz
    apply ho
    simp [exceptionalProduct, x, hz]
  have htriProd : MvPolynomial.eval x (tripleProduct F) ≠ 0 := by
    intro hz
    apply ho
    simp [exceptionalProduct, x, hz]
  have hquadProd : MvPolynomial.eval x (quadProduct F) ≠ 0 := by
    intro hz
    apply ho
    simp [exceptionalProduct, x, hz]
  have hdenFactors : ∀ i, MvPolynomial.eval x (denomPoly (F i)) ≠ 0 := by
    rw [denomProduct, map_prod] at hdenProd
    exact fun i => (Finset.prod_ne_zero_iff.mp hdenProd) i (Finset.mem_univ i)
  have htriFactors : ∀ v, MvPolynomial.eval x (tripleFactor F v) ≠ 0 := by
    rw [tripleProduct, map_prod] at htriProd
    exact fun v => (Finset.prod_ne_zero_iff.mp htriProd) v (Finset.mem_univ v)
  have hquadFactors : ∀ v, MvPolynomial.eval x (quadFactor F v) ≠ 0 := by
    rw [quadProduct, map_prod] at hquadProd
    exact fun v => (Finset.prod_ne_zero_iff.mp hquadProd) v (Finset.mem_univ v)
  refine ⟨o, ?_, ?_, ?_⟩
  · intro i
    simpa [x] using hdenFactors i
  · intro v hvi
    have hv := htriFactors v
    simp only [tripleFactor, if_pos hvi] at hv
    simpa [x] using hv
  · intro v hvi
    have hv := hquadFactors v
    simp only [quadFactor, if_pos hvi] at hv
    simpa [x] using hv

end

end RationalInversion
end Circle
/-! ### Upstream module `Research/FiniteWitness.lean` -/

/-!
# Finite general-position integer-distance witnesses

This file combines the rational generic circle booster with a generic rational
circle inversion and one common integer scale.
-/

namespace FiniteWitness

open Circle
open Circle.GenericBooster
open Circle.RationalInversion
open TangencyBooster

noncomputable section

/-- Uniform scaling about the origin. -/
def scalePoint (s : ℝ) (p : Point) : Point := (s * p.1, s * p.2)

@[simp] theorem sqDist_scalePoint (s : ℝ) (p q : Point) :
    sqDist (scalePoint s p) (scalePoint s q) = s ^ 2 * sqDist p q := by
  simp only [scalePoint, sqDist]
  ring

@[simp] theorem orient_scalePoint (s : ℝ) (p q r : Point) :
    orient (scalePoint s p) (scalePoint s q) (scalePoint s r) =
      s ^ 2 * orient p q r := by
  simp only [orient, scalePoint]
  ring

set_option maxHeartbeats 500000 in
@[simp] theorem cyclicDet_scalePoint (s : ℝ) (p q r t : Point) :
    cyclicDet (scalePoint s p) (scalePoint s q) (scalePoint s r)
      (scalePoint s t) = s ^ 4 * cyclicDet p q r t := by
  simp only [cyclicDet, scalePoint]
  ring

/-- A nonzero uniform scale reflects collinearity. -/
theorem collinear_of_scalePoint {s : ℝ} (hs : s ≠ 0) {p q r : Point}
    (h : Collinear (scalePoint s p) (scalePoint s q) (scalePoint s r)) :
    Collinear p q r := by
  simp only [Collinear, scalePoint] at h ⊢
  have hz : s ^ 2 *
      ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) = 0 := by
    linear_combination h
  have ht := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hs)
  linarith

/-- Distance from a scaled point to an arbitrary center, expressed after
unscaling that center. -/
theorem sqDist_scalePoint_center {s : ℝ} (hs : s ≠ 0) (o p : Point) :
    sqDist o (scalePoint s p) =
      s ^ 2 * sqDist (o.1 / s, o.2 / s) p := by
  simp only [sqDist, scalePoint]
  field_simp [hs]

/-- A nonzero uniform scale reflects four-point concyclicity. -/
theorem concyclic4_of_scalePoint {s : ℝ} (hs : s ≠ 0) {p q r t : Point}
    (h : Concyclic4 (scalePoint s p) (scalePoint s q)
      (scalePoint s r) (scalePoint s t)) : Concyclic4 p q r t := by
  rcases h with ⟨o, hpq, hpr, hpt⟩
  refine ⟨(o.1 / s, o.2 / s), ?_, ?_, ?_⟩
  · rw [sqDist_scalePoint_center hs o p, sqDist_scalePoint_center hs o q] at hpq
    exact (mul_left_cancel₀ (pow_ne_zero 2 hs)) hpq
  · rw [sqDist_scalePoint_center hs o p, sqDist_scalePoint_center hs o r] at hpr
    exact (mul_left_cancel₀ (pow_ne_zero 2 hs)) hpr
  · rw [sqDist_scalePoint_center hs o p, sqDist_scalePoint_center hs o t] at hpt
    exact (mul_left_cancel₀ (pow_ne_zero 2 hs)) hpt

/-- Rational reals are closed under division. -/
theorem rationalReal_div {x y : ℝ} (hx : IsRationalReal x)
    (hy : IsRationalReal y) : IsRationalReal (x / y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a / b, by norm_num⟩

/-- Powers and circle powers of rational data remain rational. -/
theorem rationalReal_sq {x : ℝ} (hx : IsRationalReal x) : IsRationalReal (x ^ 2) := by
  simpa [pow_two] using rationalReal_mul hx hx

theorem rational_inversionDenom (O : Point) (A : Circle)
    (hO : IsRationalReal O.1 ∧ IsRationalReal O.2)
    (hA : RationalCircle A) : IsRationalReal (inversionDenom O A) := by
  simp only [inversionDenom, sqDist]
  exact rationalReal_sub
    (rationalReal_add (rationalReal_sq (rationalReal_sub hA.1 hO.1))
      (rationalReal_sq (rationalReal_sub hA.2.1 hO.2)))
    (rationalReal_sq hA.2.2)

/-- Inverse-circle centers are rational for rational source data and inversion
center. -/
theorem rational_inverseRelativeCenter (O : Point) (A : Circle)
    (hO : IsRationalReal O.1 ∧ IsRationalReal O.2)
    (hA : RationalCircle A) :
    IsRationalReal (inverseRelativeCenter O A).1 ∧
      IsRationalReal (inverseRelativeCenter O A).2 := by
  exact ⟨rationalReal_div (rationalReal_sub hA.1 hO.1)
      (rational_inversionDenom O A hO hA),
    rationalReal_div (rationalReal_sub hA.2.1 hO.2)
      (rational_inversionDenom O A hO hA)⟩

/-- A single rational real has a positive natural denominator multiplier. -/
theorem exists_nat_multiplier {x : ℝ} (hx : IsRationalReal x) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ℤ, (N : ℝ) * x = (z : ℝ) := by
  obtain ⟨q, rfl⟩ := hx
  refine ⟨q.den, q.den_pos, q.num, ?_⟩
  exact_mod_cast Rat.den_mul_eq_num q

/-- Finitely many rational reals have one common positive natural multiplier
which makes every one integral. -/
theorem exists_common_nat_multiplier {α : Type*} [Fintype α]
    (x : α → ℝ) (hx : ∀ i, IsRationalReal (x i)) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℝ) * x i = (z : ℝ) := by
  classical
  have aux : ∀ s : Finset α, ∃ N : ℕ, 0 < N ∧
      ∀ i ∈ s, ∃ z : ℤ, (N : ℝ) * x i = (z : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a s ha ih =>
        obtain ⟨N, hN, hNs⟩ := ih
        obtain ⟨D, hD, z, hz⟩ := exists_nat_multiplier (hx a)
        refine ⟨N * D, Nat.mul_pos hN hD, ?_⟩
        intro i hi
        simp only [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · refine ⟨(N : ℤ) * z, ?_⟩
          calc
            ((N * D : ℕ) : ℝ) * x i = (N : ℝ) * ((D : ℝ) * x i) := by
              norm_num
              ring
            _ = (N : ℝ) * (z : ℝ) := by rw [hz]
            _ = (((N : ℤ) * z : ℤ) : ℝ) := by norm_num
        · obtain ⟨y, hy⟩ := hNs i hi
          refine ⟨(D : ℤ) * y, ?_⟩
          calc
            ((N * D : ℕ) : ℝ) * x i = (D : ℝ) * ((N : ℝ) * x i) := by
              norm_num
              ring
            _ = (D : ℝ) * (y : ℝ) := by rw [hy]
            _ = (((D : ℤ) * y : ℤ) : ℝ) := by norm_num
  obtain ⟨N, hN, h⟩ := aux Finset.univ
  exact ⟨N, hN, fun i => h i (Finset.mem_univ i)⟩

/-- If a tangency graph cannot be colored with at least two colors, then any
two distinct indices have a third index different from both. -/
theorem exists_third_of_noKColoring {α : Type*} {F : α → Circle} {m : ℕ}
    (hm : 2 ≤ m) (hno : NoKColoring F m) {a b : α} (hab : a ≠ b) :
    ∃ c : α, c ≠ a ∧ c ≠ b := by
  classical
  by_contra hn
  have hall (c : α) : c = a ∨ c = b := by
    by_cases hca : c = a
    · exact Or.inl hca
    · right
      by_contra hcb
      exact hn ⟨c, hca, hcb⟩
  let color : α → Fin m := fun c =>
    if c = a then ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hm⟩ else ⟨1, hm⟩
  obtain ⟨x, y, hxy, ht, hc⟩ := hno color
  by_cases hxa : x = a
  · have hya : y ≠ a := by intro h; exact hxy (hxa.trans h.symm)
    simp [color, hxa, hya] at hc
  · by_cases hya : y = a
    · simp [color, hxa, hya] at hc
    · have hxb : x = b := (hall x).resolve_left hxa
      have hyb : y = b := (hall y).resolve_left hya
      exact hxy (hxb.trans hyb.symm)

/-- A nonzero squared distance characterizes distinct points. -/
theorem sqDist_ne_zero_of_ne {p q : Point} (h : p ≠ q) : sqDist p q ≠ 0 := by
  intro hz
  apply h
  apply Prod.ext <;> simp only [sqDist] at hz ⊢ <;> nlinarith

/-- Indexed finite point families with no `Fin k` coloring via positive integer
edges. -/
def NoKPointColoring {α : Type*} (P : α → Point) (k : ℕ) : Prop :=
  ∀ color : α → Fin k,
    ∃ a b : α, a ≠ b ∧ Adjacent (P a) (P b) ∧ color a = color b

/-- Strong determinant form of indexed incidence general position. -/
def StrongIndexedGeneralPosition {α : Type*} (P : α → Point) : Prop :=
  Function.Injective P ∧
  (∀ v : Fin 3 → α, Function.Injective v →
    orient (P (v 0)) (P (v 1)) (P (v 2)) ≠ 0) ∧
  (∀ v : Fin 4 → α, Function.Injective v →
    cyclicDet (P (v 0)) (P (v 1)) (P (v 2)) (P (v 3)) ≠ 0)

/-- Indexed form of incidence general position. -/
def IndexedGeneralPosition {α : Type*} (P : α → Point) : Prop :=
  Function.Injective P ∧
  (∀ v : Fin 3 → α, Function.Injective v →
    ¬ Collinear (P (v 0)) (P (v 1)) (P (v 2))) ∧
  (∀ v : Fin 4 → α, Function.Injective v →
    ¬ Concyclic4 (P (v 0)) (P (v 1)) (P (v 2)) (P (v 3)))

/-- The determinant package implies the geometric package used by the problem. -/
theorem StrongIndexedGeneralPosition.indexed {α : Type*} {P : α → Point}
    (h : StrongIndexedGeneralPosition P) : IndexedGeneralPosition P := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v hvi hc
    exact h.2.1 v hvi ((collinear_iff_orient_eq_zero _ _ _).mp hc)
  · intro v hvi hc
    exact h.2.2 v hvi (cyclicDet_eq_zero_of_concyclic4 hc)

/-- The finite synthesis theorem: for every number of colors there is a finite
rational point family in incidence general position whose positive-integer-
distance graph has no such coloring. -/
theorem exists_finite_rational_generalPosition_noKPointColoring (k : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α), ∃ P : α → Point,
      StrongIndexedGeneralPosition P ∧ IndexedGeneralPosition P ∧
      (∀ i, IsRationalReal (P i).1 ∧ IsRationalReal (P i).2) ∧
      NoKPointColoring P k := by
  classical
  obtain ⟨α, αfin, αne, F, hgood, hFrat, hno⟩ :=
    exists_finite_good_rational_noKColoring (k + 3)
  letI : Fintype α := αfin
  letI : Nonempty α := αne
  have hFinj : Function.Injective F := by
    intro a b h
    exact hgood.2.1 (congrArg Circle.center h)
  obtain ⟨o, hden, htriClear, hquadClear⟩ :=
    exists_rational_good_inversion_center F hgood.1 hFinj hgood.2.2.2
  let O : Point := ((o.1 : ℝ), (o.2 : ℝ))
  let P : α → Point := fun i => inverseRelativeCenter O (F i)
  have hOrat : IsRationalReal O.1 ∧ IsRationalReal O.2 := by
    exact ⟨⟨o.1, rfl⟩, ⟨o.2, rfl⟩⟩
  have hPrat (i : α) : IsRationalReal (P i).1 ∧ IsRationalReal (P i).2 :=
    rational_inverseRelativeCenter O (F i) hOrat (hFrat i)
  have hPorient : ∀ v : Fin 3 → α, Function.Injective v →
      orient (P (v 0)) (P (v 1)) (P (v 2)) ≠ 0 := by
    intro v hvi hz
    apply htriClear v hvi
    rw [clearedInverseCenterTriple_eq_denom_mul_orient _ _ _ _
      (hden (v 0)) (hden (v 1)) (hden (v 2))]
    change _ * orient (P (v 0)) (P (v 1)) (P (v 2)) = 0
    rw [hz, mul_zero]
  have hPcyclic : ∀ v : Fin 4 → α, Function.Injective v →
      cyclicDet (P (v 0)) (P (v 1)) (P (v 2)) (P (v 3)) ≠ 0 := by
    intro v hvi hz
    apply hquadClear v hvi
    rw [clearedInverseCenterQuad_eq_denom_mul_cyclicDet _ _ _ _ _
      (hden (v 0)) (hden (v 1)) (hden (v 2)) (hden (v 3))]
    change _ * cyclicDet (P (v 0)) (P (v 1)) (P (v 2)) (P (v 3)) = 0
    rw [hz, mul_zero]
  have htri : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Collinear (P (v 0)) (P (v 1)) (P (v 2)) := by
    intro v hvi hc
    exact hPorient v hvi ((collinear_iff_orient_eq_zero _ _ _).mp hc)
  have hquad : ∀ v : Fin 4 → α, Function.Injective v →
      ¬ Concyclic4 (P (v 0)) (P (v 1)) (P (v 2)) (P (v 3)) := by
    intro v hvi hc
    exact hPcyclic v hvi (cyclicDet_eq_zero_of_concyclic4 hc)
  have hm : 2 ≤ k + 3 := by omega
  have hPinj : Function.Injective P := by
    intro a b hp
    by_contra hab
    obtain ⟨c, hca, hcb⟩ := exists_third_of_noKColoring hm hno hab
    let v : Fin 3 → α := ![a, b, c]
    have hvi : Function.Injective v := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [v]
    apply htri v hvi
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Collinear]
    rw [hp]
    ring
  let signedRadius : α → ℝ := fun i => (F i).radius / inversionDenom O (F i)
  have hsrat (i : α) : IsRationalReal (signedRadius i) :=
    rationalReal_div (hFrat i).2.2
      (rational_inversionDenom O (F i) hOrat (hFrat i))
  obtain ⟨N, hN, hInt⟩ := exists_common_nat_multiplier signedRadius hsrat
  have hNreal : (N : ℝ) ≠ 0 := by positivity
  let Q : α → Point := fun i => scalePoint (N : ℝ) (P i)
  have hQinj : Function.Injective Q := by
    intro a b h
    apply hPinj
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [Q, scalePoint] at hx hy
    apply Prod.ext
    · exact (mul_left_cancel₀ hNreal) hx
    · exact (mul_left_cancel₀ hNreal) hy
  have hQtri : ∀ v : Fin 3 → α, Function.Injective v →
      ¬ Collinear (Q (v 0)) (Q (v 1)) (Q (v 2)) := by
    intro v hvi hc
    apply htri v hvi
    apply collinear_of_scalePoint hNreal
    simpa only [Q] using hc
  have hQquad : ∀ v : Fin 4 → α, Function.Injective v →
      ¬ Concyclic4 (Q (v 0)) (Q (v 1)) (Q (v 2)) (Q (v 3)) := by
    intro v hvi hc
    apply hquad v hvi
    apply concyclic4_of_scalePoint hNreal
    simpa only [Q] using hc
  have hQorient : ∀ v : Fin 3 → α, Function.Injective v →
      orient (Q (v 0)) (Q (v 1)) (Q (v 2)) ≠ 0 := by
    intro v hvi
    change orient (scalePoint (N : ℝ) (P (v 0)))
      (scalePoint (N : ℝ) (P (v 1))) (scalePoint (N : ℝ) (P (v 2))) ≠ 0
    rw [orient_scalePoint]
    exact mul_ne_zero (pow_ne_zero 2 hNreal) (hPorient v hvi)
  have hQcyclic : ∀ v : Fin 4 → α, Function.Injective v →
      cyclicDet (Q (v 0)) (Q (v 1)) (Q (v 2)) (Q (v 3)) ≠ 0 := by
    intro v hvi
    change cyclicDet (scalePoint (N : ℝ) (P (v 0)))
      (scalePoint (N : ℝ) (P (v 1))) (scalePoint (N : ℝ) (P (v 2)))
      (scalePoint (N : ℝ) (P (v 3))) ≠ 0
    rw [cyclicDet_scalePoint]
    exact mul_ne_zero (pow_ne_zero 4 hNreal) (hPcyclic v hvi)
  have hQstrong : StrongIndexedGeneralPosition Q := ⟨hQinj, hQorient, hQcyclic⟩
  have hQrat (i : α) : IsRationalReal (Q i).1 ∧ IsRationalReal (Q i).2 := by
    have hNr : IsRationalReal (N : ℝ) := ⟨N, by norm_num⟩
    exact ⟨rationalReal_mul hNr (hPrat i).1,
      rationalReal_mul hNr (hPrat i).2⟩
  refine ⟨α, inferInstance, inferInstance, Q,
    hQstrong, hQstrong.indexed, hQrat, ?_⟩
  intro color
  let largeColor : α → Fin (k + 3) := fun i => (Fin.castAddEmb 3) (color i)
  obtain ⟨a, b, hab, ht, hc⟩ := hno largeColor
  have hc' : color a = color b := (Fin.castAddEmb 3).injective hc
  obtain ⟨za, hza⟩ := hInt a
  obtain ⟨zb, hzb⟩ := hInt b
  let z : ℤ := za + zb
  have hsum : (N : ℝ) * (signedRadius a + signedRadius b) = (z : ℝ) := by
    simp only [mul_add, z, Int.cast_add]
    rw [hza, hzb]
  have hdistP : sqDist (P a) (P b) =
      (signedRadius a + signedRadius b) ^ 2 := by
    simpa only [P, signedRadius] using
      sqDist_inverseRelativeCenter_of_externallyTangent O (F a) (F b)
        (hden a) (hden b) ht
  have hdistQ : sqDist (Q a) (Q b) = (z : ℝ) ^ 2 := by
    change sqDist (scalePoint (N : ℝ) (P a)) (scalePoint (N : ℝ) (P b)) = _
    rw [sqDist_scalePoint, hdistP]
    calc
      (N : ℝ) ^ 2 * (signedRadius a + signedRadius b) ^ 2 =
          ((N : ℝ) * (signedRadius a + signedRadius b)) ^ 2 := by ring
      _ = (z : ℝ) ^ 2 := by rw [hsum]
  have hz : z ≠ 0 := by
    intro hz
    apply sqDist_ne_zero_of_ne (fun h => hab (hQinj h))
    rw [hdistQ, hz]
    norm_num
  have hnatSq : (((z.natAbs : ℕ) : ℝ) ^ 2) = (z : ℝ) ^ 2 := by
    have h := congrArg (fun n : ℤ => (n : ℝ)) (Int.natAbs_sq z)
    simpa using h
  refine ⟨a, b, hab, ?_, hc'⟩
  exact ⟨(fun h => hab (hQinj h)), z.natAbs, Int.natAbs_pos.mpr hz,
    hdistQ.trans hnatSq.symm⟩

end
end FiniteWitness
/-! ### Upstream module `Research/InfiniteAssembly.lean` -/

/-!
# Generic translation and infinite assembly

Finite witnesses are translated, one block at a time, along the polynomial
curve `(t,t^3)`.  Explicit exceptional polynomials enforce global determinant
general position without changing any within-block distance.
-/

namespace InfiniteAssembly

open Circle
open FiniteWitness
open _root_.Polynomial

noncomputable section

/-- Translation of a point along the cubic parameter curve. -/
def curveTranslate (t : ℝ) (p : Point) : Point :=
  (p.1 + t, p.2 + t ^ 3)

/-- Constant and moving polynomial point coordinates. -/
def constX (p : Point) : ℝ[X] := C p.1
def constY (p : Point) : ℝ[X] := C p.2
def moveX (p : Point) : ℝ[X] := C p.1 + X
def moveY (p : Point) : ℝ[X] := C p.2 + X ^ 3

/-- Oriented-area determinant over polynomial coordinates. -/
def orientPoly (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ[X]) : ℝ[X] :=
  x₁ * (y₂ - y₃) - y₁ * (x₂ - x₃) + (x₂ * y₃ - x₃ * y₂)

/-- Four-point cyclic determinant over polynomial coordinates. -/
def cyclicPoly (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℝ[X]) : ℝ[X] :=
  let N₁ := x₁ ^ 2 + y₁ ^ 2
  let N₂ := x₂ ^ 2 + y₂ ^ 2
  let N₃ := x₃ ^ 2 + y₃ ^ 2
  let N₄ := x₄ ^ 2 + y₄ ^ 2
  N₁ * (x₂ * (y₃ - y₄) - y₂ * (x₃ - x₄) + (x₃ * y₄ - x₄ * y₃)) -
  x₁ * (N₂ * (y₃ - y₄) - y₂ * (N₃ - N₄) + (N₃ * y₄ - N₄ * y₃)) +
  y₁ * (N₂ * (x₃ - x₄) - x₂ * (N₃ - N₄) + (N₃ * x₄ - N₄ * x₃)) -
  (N₂ * (x₃ * y₄ - x₄ * y₃) - x₂ * (N₃ * y₄ - N₄ * y₃) +
    y₂ * (N₃ * x₄ - N₄ * x₃))

/-- Pair collision, mixed orientation, and mixed cyclicity polynomials in their
canonical orders. -/
def pairExceptional (A B : Point) : ℝ[X] :=
  (moveX A - constX B) ^ 2 + (moveY A - constY B) ^ 2

def oneOrientExceptional (A B Cc : Point) : ℝ[X] :=
  orientPoly (moveX A) (moveY A) (constX B) (constY B) (constX Cc) (constY Cc)

def twoOrientExceptional (A B Cc : Point) : ℝ[X] :=
  orientPoly (moveX A) (moveY A) (moveX B) (moveY B) (constX Cc) (constY Cc)

def oneCyclicExceptional (A B Cc D : Point) : ℝ[X] :=
  cyclicPoly (moveX A) (moveY A) (constX B) (constY B)
    (constX Cc) (constY Cc) (constX D) (constY D)

def twoCyclicExceptional (A B Cc D : Point) : ℝ[X] :=
  cyclicPoly (moveX A) (moveY A) (moveX B) (moveY B)
    (constX Cc) (constY Cc) (constX D) (constY D)

def threeCyclicExceptional (A B Cc D : Point) : ℝ[X] :=
  cyclicPoly (moveX A) (moveY A) (moveX B) (moveY B)
    (moveX Cc) (moveY Cc) (constX D) (constY D)

@[simp] theorem eval_pairExceptional (t : ℝ) (A B : Point) :
    Polynomial.eval t (pairExceptional A B) = sqDist (curveTranslate t A) B := by
  simp [pairExceptional, moveX, moveY, constX, constY, curveTranslate, sqDist]

@[simp] theorem eval_oneOrientExceptional (t : ℝ) (A B Cc : Point) :
    Polynomial.eval t (oneOrientExceptional A B Cc) =
      orient (curveTranslate t A) B Cc := by
  simp [oneOrientExceptional, orientPoly, moveX, moveY, constX, constY,
    curveTranslate, orient]

@[simp] theorem eval_twoOrientExceptional (t : ℝ) (A B Cc : Point) :
    Polynomial.eval t (twoOrientExceptional A B Cc) =
      orient (curveTranslate t A) (curveTranslate t B) Cc := by
  simp [twoOrientExceptional, orientPoly, moveX, moveY, constX, constY,
    curveTranslate, orient]

@[simp] theorem eval_oneCyclicExceptional (t : ℝ) (A B Cc D : Point) :
    Polynomial.eval t (oneCyclicExceptional A B Cc D) =
      cyclicDet (curveTranslate t A) B Cc D := by
  simp [oneCyclicExceptional, cyclicPoly, moveX, moveY, constX, constY,
    curveTranslate, cyclicDet]

@[simp] theorem eval_twoCyclicExceptional (t : ℝ) (A B Cc D : Point) :
    Polynomial.eval t (twoCyclicExceptional A B Cc D) =
      cyclicDet (curveTranslate t A) (curveTranslate t B) Cc D := by
  simp [twoCyclicExceptional, cyclicPoly, moveX, moveY, constX, constY,
    curveTranslate, cyclicDet]

@[simp] theorem eval_threeCyclicExceptional (t : ℝ) (A B Cc D : Point) :
    Polynomial.eval t (threeCyclicExceptional A B Cc D) =
      cyclicDet (curveTranslate t A) (curveTranslate t B)
        (curveTranslate t Cc) D := by
  simp [threeCyclicExceptional, cyclicPoly, moveX, moveY, constX, constY,
    curveTranslate, cyclicDet]

/-- The sixth even coefficient of any degree-six polynomial is isolated by
these seven symmetric sample values.  We use the identity only through exact
`linear_combination` calculations below. -/
private theorem pairExceptional_ne_zero (A B : Point) :
    pairExceptional A B ≠ 0 := by
  intro hp
  have h0 := congrArg (Polynomial.eval 0) hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  have h2 := congrArg (Polynomial.eval 2) hp
  have hm2 := congrArg (Polynomial.eval (-2)) hp
  have h3 := congrArg (Polynomial.eval 3) hp
  have hm3 := congrArg (Polynomial.eval (-3)) hp
  simp only [eval_pairExceptional, Polynomial.eval_zero] at h0 h1 hm1 h2 hm2 h3 hm3
  norm_num at h0 h1 hm1 h2 hm2 h3 hm3
  have hone : (1 : ℝ) = 0 := by
    simp only [curveTranslate, sqDist] at h0 h1 hm1 h2 hm2 h3 hm3
    linear_combination (h1 + hm1 - 2 * h0) / 48 -
      (h2 + hm2 - 2 * h0) / 120 + (h3 + hm3 - 2 * h0) / 720
  norm_num at hone

/-- One moving point and two distinct fixed points never give the zero
orientation polynomial. -/
theorem oneOrientExceptional_ne_zero (A : Point) {B Cc : Point} (hBC : B ≠ Cc) :
    oneOrientExceptional A B Cc ≠ 0 := by
  intro hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  have h2 := congrArg (Polynomial.eval 2) hp
  have hm2 := congrArg (Polynomial.eval (-2)) hp
  simp only [eval_oneOrientExceptional, Polynomial.eval_zero, curveTranslate, orient] at h1 hm1 h2 hm2
  norm_num at h1 hm1 h2 hm2
  have hx : Cc.1 - B.1 = 0 := by
    linear_combination (h2 - hm2) / 12 - (h1 - hm1) / 6
  have hy : B.2 - Cc.2 = 0 := by
    linear_combination (h1 - hm1) / 2 - hx
  apply hBC
  apply Prod.ext <;> linarith

/-- Two jointly moving distinct points and one fixed point never give the zero
orientation polynomial. -/
theorem twoOrientExceptional_ne_zero {A B : Point} (hAB : A ≠ B) (Cc : Point) :
    twoOrientExceptional A B Cc ≠ 0 := by
  intro hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  have h2 := congrArg (Polynomial.eval 2) hp
  have hm2 := congrArg (Polynomial.eval (-2)) hp
  simp only [eval_twoOrientExceptional, Polynomial.eval_zero, curveTranslate, orient] at h1 hm1 h2 hm2
  norm_num at h1 hm1 h2 hm2
  have hx : A.1 - B.1 = 0 := by
    linear_combination (h2 - hm2) / 12 - (h1 - hm1) / 6
  have hy : B.2 - A.2 = 0 := by
    linear_combination (h1 - hm1) / 2 - hx
  apply hAB
  apply Prod.ext <;> linarith

set_option maxHeartbeats 1000000 in
/-- One moving point and a fixed determinant-nondegenerate triple give a
nonzero cyclicity polynomial. -/
theorem oneCyclicExceptional_ne_zero (A : Point) {B Cc D : Point}
    (hBCD : orient B Cc D ≠ 0) : oneCyclicExceptional A B Cc D ≠ 0 := by
  intro hp
  have h0 := congrArg (Polynomial.eval 0) hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  have h2 := congrArg (Polynomial.eval 2) hp
  have hm2 := congrArg (Polynomial.eval (-2)) hp
  have h3 := congrArg (Polynomial.eval 3) hp
  have hm3 := congrArg (Polynomial.eval (-3)) hp
  simp only [eval_oneCyclicExceptional, Polynomial.eval_zero, curveTranslate,
    cyclicDet] at h0 h1 hm1 h2 hm2 h3 hm3
  norm_num at h0 h1 hm1 h2 hm2 h3 hm3
  apply hBCD
  simp only [orient]
  linear_combination (h1 + hm1 - 2 * h0) / 48 -
    (h2 + hm2 - 2 * h0) / 120 + (h3 + hm3 - 2 * h0) / 720

set_option maxHeartbeats 1000000 in
/-- Three jointly moving determinant-nondegenerate points and one fixed point
give a nonzero cyclicity polynomial. -/
theorem threeCyclicExceptional_ne_zero {A B Cc : Point}
    (hABC : orient A B Cc ≠ 0) (D : Point) :
    threeCyclicExceptional A B Cc D ≠ 0 := by
  intro hp
  have h0 := congrArg (Polynomial.eval 0) hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  have h2 := congrArg (Polynomial.eval 2) hp
  have hm2 := congrArg (Polynomial.eval (-2)) hp
  have h3 := congrArg (Polynomial.eval 3) hp
  have hm3 := congrArg (Polynomial.eval (-3)) hp
  simp only [eval_threeCyclicExceptional, Polynomial.eval_zero, curveTranslate,
    cyclicDet] at h0 h1 hm1 h2 hm2 h3 hm3
  norm_num at h0 h1 hm1 h2 hm2 h3 hm3
  apply hABC
  simp only [orient]
  linear_combination -((h1 + hm1 - 2 * h0) / 48 -
    (h2 + hm2 - 2 * h0) / 120 + (h3 + hm3 - 2 * h0) / 720)

/-- Degree-six and degree-four coefficients of the two-moving/two-fixed
cyclic determinant. -/
def twoCyclicK6 (A B Cc D : Point) : ℝ :=
  -(A.1 - B.1) * (Cc.2 - D.2) - (A.2 - B.2) * (Cc.1 - D.1)

def twoCyclicK4 (A B Cc D : Point) : ℝ :=
  -2 * ((A.1 - B.1) * (Cc.1 - D.1) -
    (A.2 - B.2) * (Cc.2 - D.2))

set_option maxHeartbeats 1000000 in
/-- Symmetrizing in `t` removes every odd term and exposes only the two
coefficients needed below. -/
theorem twoCyclic_even_identity (t : ℝ) (A B Cc D : Point) :
    cyclicDet (curveTranslate t A) (curveTranslate t B) Cc D +
      cyclicDet (curveTranslate (-t) A) (curveTranslate (-t) B) Cc D -
      2 * cyclicDet (curveTranslate 0 A) (curveTranslate 0 B) Cc D =
    2 * twoCyclicK6 A B Cc D * (t ^ 6 - t ^ 2) +
      2 * twoCyclicK4 A B Cc D * t ^ 4 := by
  simp only [cyclicDet, curveTranslate, twoCyclicK6, twoCyclicK4]
  ring

/-- Two distinct jointly moving points and two distinct fixed points give a
nonzero cyclicity polynomial.  Its degree-six and degree-four coefficients are
the real and imaginary parts of the product of the two nonzero displacement
vectors. -/
theorem twoCyclicExceptional_ne_zero {A B Cc D : Point}
    (hAB : A ≠ B) (hCD : Cc ≠ D) : twoCyclicExceptional A B Cc D ≠ 0 := by
  intro hp
  have h0 := congrArg (Polynomial.eval 0) hp
  have h1 := congrArg (Polynomial.eval 1) hp
  have hm1 := congrArg (Polynomial.eval (-1)) hp
  have h2 := congrArg (Polynomial.eval 2) hp
  have hm2 := congrArg (Polynomial.eval (-2)) hp
  simp only [eval_twoCyclicExceptional, Polynomial.eval_zero] at h0 h1 hm1 h2 hm2
  have he1 := twoCyclic_even_identity 1 A B Cc D
  have he2 := twoCyclic_even_identity 2 A B Cc D
  rw [h1, hm1, h0] at he1
  rw [h2, hm2, h0] at he2
  norm_num at he1 he2
  have h4 : twoCyclicK4 A B Cc D = 0 := by linarith
  have h6 : twoCyclicK6 A B Cc D = 0 := by linarith
  have hsum : (A.1 - B.1) * (Cc.2 - D.2) +
      (A.2 - B.2) * (Cc.1 - D.1) = 0 := by
    simp only [twoCyclicK6] at h6
    linarith
  have hdiff : (A.1 - B.1) * (Cc.1 - D.1) -
      (A.2 - B.2) * (Cc.2 - D.2) = 0 := by
    simp only [twoCyclicK4] at h4
    linarith
  have hprod :
      ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) *
        ((Cc.1 - D.1) ^ 2 + (Cc.2 - D.2) ^ 2) = 0 := by
    calc
      _ = ((A.1 - B.1) * (Cc.2 - D.2) +
            (A.2 - B.2) * (Cc.1 - D.1)) ^ 2 +
          ((A.1 - B.1) * (Cc.1 - D.1) -
            (A.2 - B.2) * (Cc.2 - D.2)) ^ 2 := by ring
      _ = 0 := by rw [hsum, hdiff]; norm_num
  rcases mul_eq_zero.mp hprod with hnorm | hnorm
  · have hpairs := (add_eq_zero_iff_of_nonneg (sq_nonneg (A.1 - B.1))
        (sq_nonneg (A.2 - B.2))).mp hnorm
    apply hAB
    apply Prod.ext
    · linarith [sq_eq_zero_iff.mp hpairs.1]
    · linarith [sq_eq_zero_iff.mp hpairs.2]
  · have hpairs := (add_eq_zero_iff_of_nonneg (sq_nonneg (Cc.1 - D.1))
        (sq_nonneg (Cc.2 - D.2))).mp hnorm
    apply hCD
    apply Prod.ext
    · linarith [sq_eq_zero_iff.mp hpairs.1]
    · linarith [sq_eq_zero_iff.mp hpairs.2]

/-! ## One generic adjoining step -/

/-- Old points stay fixed and new points follow the cubic translation. -/
def adjoinPoint {α β : Type*} (P : β → Point) (Q : α → Point) (t : ℝ) :
    Sum β α → Point
  | .inl b => P b
  | .inr a => curveTranslate t (Q a)

/-- Polynomial coordinates of a prospective joined point. -/
def joinedXPoly {α β : Type*} (P : β → Point) (Q : α → Point) :
    Sum β α → ℝ[X]
  | .inl b => constX (P b)
  | .inr a => moveX (Q a)

def joinedYPoly {α β : Type*} (P : β → Point) (Q : α → Point) :
    Sum β α → ℝ[X]
  | .inl b => constY (P b)
  | .inr a => moveY (Q a)

def joinedOrientPoly {α β : Type*} (P : β → Point) (Q : α → Point)
    (v : Fin 3 → Sum β α) : ℝ[X] :=
  orientPoly (joinedXPoly P Q (v 0)) (joinedYPoly P Q (v 0))
    (joinedXPoly P Q (v 1)) (joinedYPoly P Q (v 1))
    (joinedXPoly P Q (v 2)) (joinedYPoly P Q (v 2))

def joinedCyclicPoly {α β : Type*} (P : β → Point) (Q : α → Point)
    (v : Fin 4 → Sum β α) : ℝ[X] :=
  cyclicPoly (joinedXPoly P Q (v 0)) (joinedYPoly P Q (v 0))
    (joinedXPoly P Q (v 1)) (joinedYPoly P Q (v 1))
    (joinedXPoly P Q (v 2)) (joinedYPoly P Q (v 2))
    (joinedXPoly P Q (v 3)) (joinedYPoly P Q (v 3))

@[simp] theorem eval_joinedXPoly {α β : Type*} (P : β → Point) (Q : α → Point)
    (t : ℝ) (x : Sum β α) :
    Polynomial.eval t (joinedXPoly P Q x) = (adjoinPoint P Q t x).1 := by
  cases x <;> simp [joinedXPoly, adjoinPoint, constX, moveX, curveTranslate]

@[simp] theorem eval_joinedYPoly {α β : Type*} (P : β → Point) (Q : α → Point)
    (t : ℝ) (x : Sum β α) :
    Polynomial.eval t (joinedYPoly P Q x) = (adjoinPoint P Q t x).2 := by
  cases x <;> simp [joinedYPoly, adjoinPoint, constY, moveY, curveTranslate]

@[simp] theorem eval_joinedOrientPoly {α β : Type*} (P : β → Point)
    (Q : α → Point) (t : ℝ) (v : Fin 3 → Sum β α) :
    Polynomial.eval t (joinedOrientPoly P Q v) =
      orient (adjoinPoint P Q t (v 0)) (adjoinPoint P Q t (v 1))
        (adjoinPoint P Q t (v 2)) := by
  simp [joinedOrientPoly, orientPoly, orient]

@[simp] theorem eval_joinedCyclicPoly {α β : Type*} (P : β → Point)
    (Q : α → Point) (t : ℝ) (v : Fin 4 → Sum β α) :
    Polynomial.eval t (joinedCyclicPoly P Q v) =
      cyclicDet (adjoinPoint P Q t (v 0)) (adjoinPoint P Q t (v 1))
        (adjoinPoint P Q t (v 2)) (adjoinPoint P Q t (v 3)) := by
  simp [joinedCyclicPoly, cyclicPoly, cyclicDet]

private theorem vec3_ne {σ : Type*} {v : Fin 3 → σ} (hvi : Function.Injective v) :
    v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2 := by
  exact ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (hvi h),
    fun h => (by decide : (0 : Fin 3) ≠ 2) (hvi h),
    fun h => (by decide : (1 : Fin 3) ≠ 2) (hvi h)⟩

set_option maxHeartbeats 1000000 in
/-- Every injective joined triple has a genuine orientation polynomial. -/
theorem joinedOrientPoly_ne_zero {α β : Type*} (P : β → Point) (Q : α → Point)
    (hP : StrongIndexedGeneralPosition P) (hQ : StrongIndexedGeneralPosition Q)
    (v : Fin 3 → Sum β α) (hvi : Function.Injective v) :
    joinedOrientPoly P Q v ≠ 0 := by
  obtain ⟨h01, h02, h12⟩ := vec3_ne hvi
  cases h0 : v 0 with
  | inl b0 =>
    cases h1 : v 1 with
    | inl b1 =>
      cases h2 : v 2 with
      | inl b2 =>
        intro hp
        have he := congrArg (Polynomial.eval 0) hp
        simp only [eval_joinedOrientPoly, Polynomial.eval_zero] at he
        let w : Fin 3 → β := ![b0, b1, b2]
        have hb01 : b0 ≠ b1 := by intro h; apply h01; rw [h0, h1, h]
        have hb02 : b0 ≠ b2 := by intro h; apply h02; rw [h0, h2, h]
        have hb12 : b1 ≠ b2 := by intro h; apply h12; rw [h1, h2, h]
        have hwi : Function.Injective w := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [w]
        apply hP.2.1 w hwi
        simpa [adjoinPoint, h0, h1, h2, w, curveTranslate] using he
      | inr a2 =>
        have hb01 : P b0 ≠ P b1 := fun h => h01 (by
          rw [h0, h1, hP.1 h])
        intro hp
        apply oneOrientExceptional_ne_zero (Q a2) hb01
        calc
          oneOrientExceptional (Q a2) (P b0) (P b1) =
              joinedOrientPoly P Q v := by
                simp [oneOrientExceptional, joinedOrientPoly, joinedXPoly,
                  joinedYPoly, h0, h1, h2, orientPoly]
                ring
          _ = 0 := by assumption
    | inr a1 =>
      cases h2 : v 2 with
      | inl b2 =>
        have hb02 : P b0 ≠ P b2 := fun h => h02 (by
          rw [h0, h2, hP.1 h])
        intro hp
        apply oneOrientExceptional_ne_zero (Q a1) hb02
        calc
          oneOrientExceptional (Q a1) (P b0) (P b2) =
              -joinedOrientPoly P Q v := by
                simp [oneOrientExceptional, joinedOrientPoly, joinedXPoly,
                  joinedYPoly, h0, h1, h2, orientPoly]
                ring
          _ = 0 := by rw [show joinedOrientPoly P Q v = 0 by assumption]; simp
      | inr a2 =>
        have ha12 : Q a1 ≠ Q a2 := fun h => h12 (by
          rw [h1, h2, hQ.1 h])
        intro hp
        apply twoOrientExceptional_ne_zero ha12 (P b0)
        calc
          twoOrientExceptional (Q a1) (Q a2) (P b0) =
              joinedOrientPoly P Q v := by
                simp [twoOrientExceptional, joinedOrientPoly, joinedXPoly,
                  joinedYPoly, h0, h1, h2, orientPoly]
                ring
          _ = 0 := by assumption
  | inr a0 =>
    cases h1 : v 1 with
    | inl b1 =>
      cases h2 : v 2 with
      | inl b2 =>
        have hb12 : P b1 ≠ P b2 := fun h => h12 (by
          rw [h1, h2, hP.1 h])
        intro hp
        apply oneOrientExceptional_ne_zero (Q a0) hb12
        calc
          oneOrientExceptional (Q a0) (P b1) (P b2) =
              joinedOrientPoly P Q v := by
                simp [oneOrientExceptional, joinedOrientPoly, joinedXPoly,
                  joinedYPoly, h0, h1, h2, orientPoly]
          _ = 0 := hp
      | inr a2 =>
        have ha02 : Q a0 ≠ Q a2 := fun h => h02 (by
          rw [h0, h2, hQ.1 h])
        intro hp
        apply twoOrientExceptional_ne_zero ha02 (P b1)
        calc
          twoOrientExceptional (Q a0) (Q a2) (P b1) =
              -joinedOrientPoly P Q v := by
                simp [twoOrientExceptional, joinedOrientPoly, joinedXPoly,
                  joinedYPoly, h0, h1, h2, orientPoly]
                ring
          _ = 0 := by rw [show joinedOrientPoly P Q v = 0 by assumption]; simp
    | inr a1 =>
      cases h2 : v 2 with
      | inl b2 =>
        have ha01 : Q a0 ≠ Q a1 := fun h => h01 (by
          rw [h0, h1, hQ.1 h])
        intro hp
        apply twoOrientExceptional_ne_zero ha01 (P b2)
        calc
          twoOrientExceptional (Q a0) (Q a1) (P b2) =
              joinedOrientPoly P Q v := by
                simp [twoOrientExceptional, joinedOrientPoly, joinedXPoly,
                  joinedYPoly, h0, h1, h2, orientPoly]
          _ = 0 := hp
      | inr a2 =>
        intro hp
        have he := congrArg (Polynomial.eval 0) hp
        simp only [eval_joinedOrientPoly, Polynomial.eval_zero] at he
        let w : Fin 3 → α := ![a0, a1, a2]
        have ha01 : a0 ≠ a1 := by intro h; apply h01; rw [h0, h1, h]
        have ha02 : a0 ≠ a2 := by intro h; apply h02; rw [h0, h2, h]
        have ha12 : a1 ≠ a2 := by intro h; apply h12; rw [h1, h2, h]
        have hwi : Function.Injective w := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [w]
        apply hQ.2.1 w hwi
        simpa [adjoinPoint, h0, h1, h2, w, curveTranslate] using he

private theorem vec4_injective {σ : Type*} {a b c d : σ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a, b, c, d] : Fin 4 → σ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem strong_orient3 {σ : Type*} {P : σ → Point}
    (hP : StrongIndexedGeneralPosition P) {a b c : σ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient (P a) (P b) (P c) ≠ 0 := by
  let w : Fin 3 → σ := ![a, b, c]
  have hwi : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [w]
  simpa [w] using hP.2.1 w hwi

set_option maxHeartbeats 3000000 in
/-- Every injective joined quadruple has a genuine cyclic-determinant
polynomial. -/
theorem joinedCyclicPoly_ne_zero {α β : Type*} (P : β → Point) (Q : α → Point)
    (hP : StrongIndexedGeneralPosition P) (hQ : StrongIndexedGeneralPosition Q)
    (v : Fin 4 → Sum β α) (hvi : Function.Injective v) :
    joinedCyclicPoly P Q v ≠ 0 := by
  have h01 : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hvi h)
  have h02 : v 0 ≠ v 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (hvi h)
  have h03 : v 0 ≠ v 3 := fun h => (by decide : (0 : Fin 4) ≠ 3) (hvi h)
  have h12 : v 1 ≠ v 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (hvi h)
  have h13 : v 1 ≠ v 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (hvi h)
  have h23 : v 2 ≠ v 3 := fun h => (by decide : (2 : Fin 4) ≠ 3) (hvi h)
  cases h0 : v 0 with
  | inl b0 =>
    cases h1 : v 1 with
    | inl b1 =>
      cases h2 : v 2 with
      | inl b2 =>
        cases h3 : v 3 with
        | inl b3 =>
          intro hp
          have he := congrArg (Polynomial.eval 0) hp
          simp only [eval_joinedCyclicPoly, Polynomial.eval_zero] at he
          have hb01 : b0 ≠ b1 := by intro h; apply h01; rw [h0, h1, h]
          have hb02 : b0 ≠ b2 := by intro h; apply h02; rw [h0, h2, h]
          have hb03 : b0 ≠ b3 := by intro h; apply h03; rw [h0, h3, h]
          have hb12 : b1 ≠ b2 := by intro h; apply h12; rw [h1, h2, h]
          have hb13 : b1 ≠ b3 := by intro h; apply h13; rw [h1, h3, h]
          have hb23 : b2 ≠ b3 := by intro h; apply h23; rw [h2, h3, h]
          let w : Fin 4 → β := ![b0, b1, b2, b3]
          apply hP.2.2 w (vec4_injective hb01 hb02 hb03 hb12 hb13 hb23)
          simpa [adjoinPoint, h0, h1, h2, h3, w, curveTranslate] using he
        | inr a3 =>
          have hb01 : b0 ≠ b1 := by intro h; apply h01; rw [h0, h1, h]
          have hb02 : b0 ≠ b2 := by intro h; apply h02; rw [h0, h2, h]
          have hb12 : b1 ≠ b2 := by intro h; apply h12; rw [h1, h2, h]
          intro hp
          apply oneCyclicExceptional_ne_zero (Q a3)
            (strong_orient3 hP hb01 hb02 hb12)
          calc
            oneCyclicExceptional (Q a3) (P b0) (P b1) (P b2) =
                -joinedCyclicPoly P Q v := by
              simp [oneCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := by rw [hp]; simp
      | inr a2 =>
        cases h3 : v 3 with
        | inl b3 =>
          have hb01 : b0 ≠ b1 := by intro h; apply h01; rw [h0, h1, h]
          have hb03 : b0 ≠ b3 := by intro h; apply h03; rw [h0, h3, h]
          have hb13 : b1 ≠ b3 := by intro h; apply h13; rw [h1, h3, h]
          intro hp
          apply oneCyclicExceptional_ne_zero (Q a2)
            (strong_orient3 hP hb01 hb03 hb13)
          calc
            oneCyclicExceptional (Q a2) (P b0) (P b1) (P b3) =
                joinedCyclicPoly P Q v := by
              simp [oneCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := hp
        | inr a3 =>
          have ha23 : Q a2 ≠ Q a3 := fun h => h23 (by rw [h2, h3, hQ.1 h])
          have hb01 : P b0 ≠ P b1 := fun h => h01 (by rw [h0, h1, hP.1 h])
          intro hp
          apply twoCyclicExceptional_ne_zero ha23 hb01
          calc
            twoCyclicExceptional (Q a2) (Q a3) (P b0) (P b1) =
                joinedCyclicPoly P Q v := by
              simp [twoCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := hp
    | inr a1 =>
      cases h2 : v 2 with
      | inl b2 =>
        cases h3 : v 3 with
        | inl b3 =>
          have hb02 : b0 ≠ b2 := by intro h; apply h02; rw [h0, h2, h]
          have hb03 : b0 ≠ b3 := by intro h; apply h03; rw [h0, h3, h]
          have hb23 : b2 ≠ b3 := by intro h; apply h23; rw [h2, h3, h]
          intro hp
          apply oneCyclicExceptional_ne_zero (Q a1)
            (strong_orient3 hP hb02 hb03 hb23)
          calc
            oneCyclicExceptional (Q a1) (P b0) (P b2) (P b3) =
                -joinedCyclicPoly P Q v := by
              simp [oneCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := by rw [hp]; simp
        | inr a3 =>
          have ha13 : Q a1 ≠ Q a3 := fun h => h13 (by rw [h1, h3, hQ.1 h])
          have hb02 : P b0 ≠ P b2 := fun h => h02 (by rw [h0, h2, hP.1 h])
          intro hp
          apply twoCyclicExceptional_ne_zero ha13 hb02
          calc
            twoCyclicExceptional (Q a1) (Q a3) (P b0) (P b2) =
                -joinedCyclicPoly P Q v := by
              simp [twoCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := by rw [hp]; simp
      | inr a2 =>
        cases h3 : v 3 with
        | inl b3 =>
          have ha12 : Q a1 ≠ Q a2 := fun h => h12 (by rw [h1, h2, hQ.1 h])
          have hb03 : P b0 ≠ P b3 := fun h => h03 (by rw [h0, h3, hP.1 h])
          intro hp
          apply twoCyclicExceptional_ne_zero ha12 hb03
          calc
            twoCyclicExceptional (Q a1) (Q a2) (P b0) (P b3) =
                joinedCyclicPoly P Q v := by
              simp [twoCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := hp
        | inr a3 =>
          have ha12 : a1 ≠ a2 := by intro h; apply h12; rw [h1, h2, h]
          have ha13 : a1 ≠ a3 := by intro h; apply h13; rw [h1, h3, h]
          have ha23 : a2 ≠ a3 := by intro h; apply h23; rw [h2, h3, h]
          intro hp
          apply threeCyclicExceptional_ne_zero
            (strong_orient3 hQ ha12 ha13 ha23) (P b0)
          calc
            threeCyclicExceptional (Q a1) (Q a2) (Q a3) (P b0) =
                -joinedCyclicPoly P Q v := by
              simp [threeCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := by rw [hp]; simp
  | inr a0 =>
    cases h1 : v 1 with
    | inl b1 =>
      cases h2 : v 2 with
      | inl b2 =>
        cases h3 : v 3 with
        | inl b3 =>
          have hb12 : b1 ≠ b2 := by intro h; apply h12; rw [h1, h2, h]
          have hb13 : b1 ≠ b3 := by intro h; apply h13; rw [h1, h3, h]
          have hb23 : b2 ≠ b3 := by intro h; apply h23; rw [h2, h3, h]
          intro hp
          apply oneCyclicExceptional_ne_zero (Q a0)
            (strong_orient3 hP hb12 hb13 hb23)
          calc
            oneCyclicExceptional (Q a0) (P b1) (P b2) (P b3) =
                joinedCyclicPoly P Q v := by
              simp [oneCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
            _ = 0 := hp
        | inr a3 =>
          have ha03 : Q a0 ≠ Q a3 := fun h => h03 (by rw [h0, h3, hQ.1 h])
          have hb12 : P b1 ≠ P b2 := fun h => h12 (by rw [h1, h2, hP.1 h])
          intro hp
          apply twoCyclicExceptional_ne_zero ha03 hb12
          calc
            twoCyclicExceptional (Q a0) (Q a3) (P b1) (P b2) =
                joinedCyclicPoly P Q v := by
              simp [twoCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := hp
      | inr a2 =>
        cases h3 : v 3 with
        | inl b3 =>
          have ha02 : Q a0 ≠ Q a2 := fun h => h02 (by rw [h0, h2, hQ.1 h])
          have hb13 : P b1 ≠ P b3 := fun h => h13 (by rw [h1, h3, hP.1 h])
          intro hp
          apply twoCyclicExceptional_ne_zero ha02 hb13
          calc
            twoCyclicExceptional (Q a0) (Q a2) (P b1) (P b3) =
                -joinedCyclicPoly P Q v := by
              simp [twoCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := by rw [hp]; simp
        | inr a3 =>
          have ha02 : a0 ≠ a2 := by intro h; apply h02; rw [h0, h2, h]
          have ha03 : a0 ≠ a3 := by intro h; apply h03; rw [h0, h3, h]
          have ha23 : a2 ≠ a3 := by intro h; apply h23; rw [h2, h3, h]
          intro hp
          apply threeCyclicExceptional_ne_zero
            (strong_orient3 hQ ha02 ha03 ha23) (P b1)
          calc
            threeCyclicExceptional (Q a0) (Q a2) (Q a3) (P b1) =
                joinedCyclicPoly P Q v := by
              simp [threeCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := hp
    | inr a1 =>
      cases h2 : v 2 with
      | inl b2 =>
        cases h3 : v 3 with
        | inl b3 =>
          have ha01 : Q a0 ≠ Q a1 := fun h => h01 (by rw [h0, h1, hQ.1 h])
          have hb23 : P b2 ≠ P b3 := fun h => h23 (by rw [h2, h3, hP.1 h])
          intro hp
          apply twoCyclicExceptional_ne_zero ha01 hb23
          calc
            twoCyclicExceptional (Q a0) (Q a1) (P b2) (P b3) =
                joinedCyclicPoly P Q v := by
              simp [twoCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
            _ = 0 := hp
        | inr a3 =>
          have ha01 : a0 ≠ a1 := by intro h; apply h01; rw [h0, h1, h]
          have ha03 : a0 ≠ a3 := by intro h; apply h03; rw [h0, h3, h]
          have ha13 : a1 ≠ a3 := by intro h; apply h13; rw [h1, h3, h]
          intro hp
          apply threeCyclicExceptional_ne_zero
            (strong_orient3 hQ ha01 ha03 ha13) (P b2)
          calc
            threeCyclicExceptional (Q a0) (Q a1) (Q a3) (P b2) =
                -joinedCyclicPoly P Q v := by
              simp [threeCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
              ring
            _ = 0 := by rw [hp]; simp
      | inr a2 =>
        cases h3 : v 3 with
        | inl b3 =>
          have ha01 : a0 ≠ a1 := by intro h; apply h01; rw [h0, h1, h]
          have ha02 : a0 ≠ a2 := by intro h; apply h02; rw [h0, h2, h]
          have ha12 : a1 ≠ a2 := by intro h; apply h12; rw [h1, h2, h]
          intro hp
          apply threeCyclicExceptional_ne_zero
            (strong_orient3 hQ ha01 ha02 ha12) (P b3)
          calc
            threeCyclicExceptional (Q a0) (Q a1) (Q a2) (P b3) =
                joinedCyclicPoly P Q v := by
              simp [threeCyclicExceptional, joinedCyclicPoly, joinedXPoly,
                joinedYPoly, h0, h1, h2, h3, cyclicPoly]
            _ = 0 := hp
        | inr a3 =>
          intro hp
          have he := congrArg (Polynomial.eval 0) hp
          simp only [eval_joinedCyclicPoly, Polynomial.eval_zero] at he
          have ha01 : a0 ≠ a1 := by intro h; apply h01; rw [h0, h1, h]
          have ha02 : a0 ≠ a2 := by intro h; apply h02; rw [h0, h2, h]
          have ha03 : a0 ≠ a3 := by intro h; apply h03; rw [h0, h3, h]
          have ha12 : a1 ≠ a2 := by intro h; apply h12; rw [h1, h2, h]
          have ha13 : a1 ≠ a3 := by intro h; apply h13; rw [h1, h3, h]
          have ha23 : a2 ≠ a3 := by intro h; apply h23; rw [h2, h3, h]
          let w : Fin 4 → α := ![a0, a1, a2, a3]
          apply hQ.2.2 w (vec4_injective ha01 ha02 ha03 ha12 ha13 ha23)
          simpa [adjoinPoint, h0, h1, h2, h3, w, curveTranslate] using he

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def joinedPairProduct (P : β → Point) (Q : α → Point) : ℝ[X] :=
  ∏ a : α, ∏ b : β, pairExceptional (Q a) (P b)

noncomputable def joinedTripleFactor (P : β → Point) (Q : α → Point)
    (v : Fin 3 → Sum β α) : ℝ[X] := by
  classical
  exact if Function.Injective v then joinedOrientPoly P Q v else 1

noncomputable def joinedTripleProduct (P : β → Point) (Q : α → Point) : ℝ[X] :=
  ∏ v : Fin 3 → Sum β α, joinedTripleFactor P Q v

noncomputable def joinedQuadFactor (P : β → Point) (Q : α → Point)
    (v : Fin 4 → Sum β α) : ℝ[X] := by
  classical
  exact if Function.Injective v then joinedCyclicPoly P Q v else 1

noncomputable def joinedQuadProduct (P : β → Point) (Q : α → Point) : ℝ[X] :=
  ∏ v : Fin 4 → Sum β α, joinedQuadFactor P Q v

noncomputable def joinedExceptionalProduct (P : β → Point) (Q : α → Point) : ℝ[X] :=
  joinedPairProduct P Q * joinedTripleProduct P Q * joinedQuadProduct P Q

/-- The complete finite product of mixed point-incidence constraints is
nonzero. -/
theorem joinedExceptionalProduct_ne_zero (P : β → Point) (Q : α → Point)
    (hP : StrongIndexedGeneralPosition P) (hQ : StrongIndexedGeneralPosition Q) :
    joinedExceptionalProduct P Q ≠ 0 := by
  classical
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro a ha
      apply Finset.prod_ne_zero_iff.mpr
      intro b hb
      exact pairExceptional_ne_zero (Q a) (P b)
    · apply Finset.prod_ne_zero_iff.mpr
      intro v hv
      simp only [joinedTripleFactor]
      split_ifs with hvi
      · exact joinedOrientPoly_ne_zero P Q hP hQ v hvi
      · exact one_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    simp only [joinedQuadFactor]
    split_ifs with hvi
    · exact joinedCyclicPoly_ne_zero P Q hP hQ v hvi
    · exact one_ne_zero

/-- A rational cubic-translation parameter simultaneously avoids every mixed
collision, collinearity and cyclicity constraint. -/
theorem exists_rational_good_translation_parameter (P : β → Point) (Q : α → Point)
    (hP : StrongIndexedGeneralPosition P) (hQ : StrongIndexedGeneralPosition Q) :
    ∃ q : ℚ,
      Polynomial.eval (q : ℝ) (joinedPairProduct P Q) ≠ 0 ∧
      Polynomial.eval (q : ℝ) (joinedTripleProduct P Q) ≠ 0 ∧
      Polynomial.eval (q : ℝ) (joinedQuadProduct P Q) ≠ 0 := by
  obtain ⟨q, hq⟩ := Circle.GenericBooster.exists_rational_polynomial_eval_ne_zero
    (joinedExceptionalProduct P Q) (joinedExceptionalProduct_ne_zero P Q hP hQ)
  simp only [joinedExceptionalProduct, Polynomial.eval_mul, mul_ne_zero_iff] at hq
  exact ⟨q, hq.1.1, hq.1.2, hq.2⟩

/-- One rational translation adjoins a finite strong-GP block to a finite
strong-GP family. -/
theorem exists_rational_strongGP_adjoin (P : β → Point) (Q : α → Point)
    (hP : StrongIndexedGeneralPosition P) (hQ : StrongIndexedGeneralPosition Q) :
    ∃ q : ℚ, StrongIndexedGeneralPosition (adjoinPoint P Q (q : ℝ)) := by
  classical
  obtain ⟨q, hpairs, htriples, hquads⟩ :=
    exists_rational_good_translation_parameter P Q hP hQ
  have hpair (a : α) (b : β) :
      sqDist (curveTranslate (q : ℝ) (Q a)) (P b) ≠ 0 := by
    simp only [joinedPairProduct, Polynomial.eval_prod] at hpairs
    have ha := (Finset.prod_ne_zero_iff.mp hpairs) a (Finset.mem_univ a)
    have hb := (Finset.prod_ne_zero_iff.mp ha) b (Finset.mem_univ b)
    simpa using hb
  have htriple (v : Fin 3 → Sum β α) (hvi : Function.Injective v) :
      orient (adjoinPoint P Q (q : ℝ) (v 0))
        (adjoinPoint P Q (q : ℝ) (v 1))
        (adjoinPoint P Q (q : ℝ) (v 2)) ≠ 0 := by
    simp only [joinedTripleProduct, Polynomial.eval_prod] at htriples
    have hv := (Finset.prod_ne_zero_iff.mp htriples) v (Finset.mem_univ v)
    simp only [joinedTripleFactor, if_pos hvi] at hv
    simpa using hv
  have hquad (v : Fin 4 → Sum β α) (hvi : Function.Injective v) :
      cyclicDet (adjoinPoint P Q (q : ℝ) (v 0))
        (adjoinPoint P Q (q : ℝ) (v 1))
        (adjoinPoint P Q (q : ℝ) (v 2))
        (adjoinPoint P Q (q : ℝ) (v 3)) ≠ 0 := by
    simp only [joinedQuadProduct, Polynomial.eval_prod] at hquads
    have hv := (Finset.prod_ne_zero_iff.mp hquads) v (Finset.mem_univ v)
    simp only [joinedQuadFactor, if_pos hvi] at hv
    simpa using hv
  refine ⟨q, ?_, htriple, hquad⟩
  intro x y hxy
  cases x with
  | inl b =>
    cases y with
    | inl c => exact congrArg Sum.inl (hP.1 hxy)
    | inr a =>
      exfalso
      apply hpair a b
      simp only [adjoinPoint] at hxy
      rw [← hxy]
      simp [sqDist]
  | inr a =>
    cases y with
    | inl b =>
      exfalso
      apply hpair a b
      simp only [adjoinPoint] at hxy
      rw [hxy]
      simp [sqDist]
    | inr c =>
      apply congrArg Sum.inr
      apply hQ.1
      have hx := congrArg Prod.fst hxy
      have hy := congrArg Prod.snd hxy
      simp only [adjoinPoint, curveTranslate] at hx hy
      apply Prod.ext <;> linarith

/-! ## Countably many recursively translated finite witnesses -/

/-- One finite witness block, packaged with its finite/nonempty index type. -/
structure BlockData (k : ℕ) where
  Carrier : Type
  fintypeCarrier : Fintype Carrier
  nonemptyCarrier : Nonempty Carrier
  point : Carrier → Point
  strong : StrongIndexedGeneralPosition point
  noColor : NoKPointColoring point k

private theorem exists_blockData (k : ℕ) : Nonempty (BlockData k) := by
  obtain ⟨α, αfin, αne, P, hstrong, hindexed, hrat, hno⟩ :=
    exists_finite_rational_generalPosition_noKPointColoring k
  exact ⟨⟨α, αfin, αne, P, hstrong, hno⟩⟩

/-- A fixed finite witness for each color count. -/
noncomputable def blockData (k : ℕ) : BlockData k :=
  Classical.choice (exists_blockData k)

noncomputable instance blockFintype (k : ℕ) : Fintype (blockData k).Carrier :=
  (blockData k).fintypeCarrier

noncomputable instance blockNonempty (k : ℕ) : Nonempty (blockData k).Carrier :=
  (blockData k).nonemptyCarrier

abbrev BlockCarrier (k : ℕ) := (blockData k).Carrier

/-- Indices of the first `n` heterogeneous blocks. -/
abbrev PrefixIndex (n : ℕ) := Σ i : Fin n, BlockCarrier i.val

/-- Adding the last sigma fiber is equivalent to adjoining one new block. -/
noncomputable def prefixSuccEquiv (n : ℕ) :
    Sum (PrefixIndex n) (BlockCarrier n) ≃ PrefixIndex (n + 1) where
  toFun
    | .inl ⟨i, a⟩ => ⟨i.castSucc, a⟩
    | .inr a => ⟨Fin.last n, a⟩
  invFun z := Fin.lastCases
    (motive := fun i => BlockCarrier i.val → Sum (PrefixIndex n) (BlockCarrier n))
    (fun a => Sum.inr a) (fun i a => Sum.inl ⟨i, a⟩) z.1 z.2
  left_inv x := by
    cases x with
    | inl z => rcases z with ⟨i, a⟩; simp
    | inr a => simp
  right_inv z := by
    rcases z with ⟨i, a⟩
    revert a
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro a; simp only [Fin.lastCases_last]
    · intro a; simp only [Fin.lastCases_castSucc]

/-- Determinant general position is invariant under an equivalence of indices. -/
theorem strong_reindex {γ δ : Type*} (e : γ ≃ δ) {P : γ → Point}
    (hP : StrongIndexedGeneralPosition P) :
    StrongIndexedGeneralPosition (fun d => P (e.symm d)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hP.1.comp e.symm.injective
  · intro v hvi
    let w : Fin 3 → γ := fun i => e.symm (v i)
    exact hP.2.1 w (e.symm.injective.comp hvi)
  · intro v hvi
    let w : Fin 4 → γ := fun i => e.symm (v i)
    exact hP.2.2 w (e.symm.injective.comp hvi)

/-- One rational parameter per block in a finite prefix. -/
abbrev PrefixParams (n : ℕ) := Fin n → ℚ

/-- Point family represented by a finite parameter prefix. -/
def prefixPoint (n : ℕ) (ps : PrefixParams n) : PrefixIndex n → Point
  | ⟨i, a⟩ => curveTranslate (ps i : ℝ) ((blockData i.val).point a)

/-- Extend a parameter prefix by one final parameter. -/
def extendParams {n : ℕ} (ps : PrefixParams n) (q : ℚ) : PrefixParams (n + 1) :=
  Fin.lastCases q ps

@[simp] theorem prefixPoint_succ_old {n : ℕ} (ps : PrefixParams n) (q : ℚ)
    (z : PrefixIndex n) :
    prefixPoint (n + 1) (extendParams ps q) (prefixSuccEquiv n (Sum.inl z)) =
      prefixPoint n ps z := by
  rcases z with ⟨i, a⟩
  simp [prefixPoint, extendParams, prefixSuccEquiv]

@[simp] theorem prefixPoint_succ_new {n : ℕ} (ps : PrefixParams n) (q : ℚ)
    (a : BlockCarrier n) :
    prefixPoint (n + 1) (extendParams ps q) (prefixSuccEquiv n (Sum.inr a)) =
      curveTranslate (q : ℝ) ((blockData n).point a) := by
  simp [prefixPoint, extendParams, prefixSuccEquiv]

/-- A prefix state stores both its translation parameters and their verified
strong-GP invariant. -/
structure PrefixState (n : ℕ) where
  params : PrefixParams n
  strong : StrongIndexedGeneralPosition (prefixPoint n params)

noncomputable def initialState : PrefixState 0 where
  params := Fin.elim0
  strong := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact Fin.elim0 x.1
    · intro v
      exact Fin.elim0 (v 0).1
    · intro v
      exact Fin.elim0 (v 0).1

/-- Extend a verified prefix by the next finite witness, using the generic
adjoining theorem. -/
noncomputable def nextState {n : ℕ} (s : PrefixState n) : PrefixState (n + 1) := by
  let hex := exists_rational_strongGP_adjoin
    (prefixPoint n s.params) (blockData n).point s.strong (blockData n).strong
  let q : ℚ := Classical.choose hex
  have hjoined := Classical.choose_spec hex
  refine ⟨extendParams s.params q, ?_⟩
  have hre := strong_reindex (prefixSuccEquiv n) hjoined
  have heq : (fun d => adjoinPoint (prefixPoint n s.params) (blockData n).point
      (q : ℝ) ((prefixSuccEquiv n).symm d)) =
      prefixPoint (n + 1) (extendParams s.params q) := by
    funext d
    let x := (prefixSuccEquiv n).symm d
    calc
      adjoinPoint (prefixPoint n s.params) (blockData n).point (q : ℝ)
          ((prefixSuccEquiv n).symm d) =
          adjoinPoint (prefixPoint n s.params) (blockData n).point (q : ℝ) x := rfl
      _ = prefixPoint (n + 1) (extendParams s.params q) (prefixSuccEquiv n x) := by
        cases x with
        | inl z => exact (prefixPoint_succ_old s.params q z).symm
        | inr a => exact (prefixPoint_succ_new s.params q a).symm
      _ = prefixPoint (n + 1) (extendParams s.params q) d := by
        rw [(prefixSuccEquiv n).apply_symm_apply]
  rw [← heq]
  exact hre

/-- The compatible recursively chosen prefix states. -/
noncomputable def chosenState : (n : ℕ) → PrefixState n
  | 0 => initialState
  | n + 1 => nextState (chosenState n)

@[simp] theorem chosenState_succ_castSucc (n : ℕ) (i : Fin n) :
    (chosenState (n + 1)).params i.castSucc = (chosenState n).params i := by
  simp [chosenState, nextState, extendParams]

/-- Parameters already chosen in a prefix remain unchanged in every later
prefix. -/
theorem chosenState_params_stable {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    (chosenState n).params (Fin.castLE h i) = (chosenState m).params i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | @succ n h ih =>
      have hfin : Fin.castLE (Nat.le.step h) i = (Fin.castLE h i).castSucc := by
        apply Fin.ext
        rfl
      rw [hfin, chosenState_succ_castSucc, ih]

/-- Index type and point family of the countable union. -/
abbrev InfiniteIndex := Σ n : ℕ, BlockCarrier n

/-- Translation parameter permanently assigned to block `n`. -/
noncomputable def blockParam (n : ℕ) : ℚ :=
  (chosenState (n + 1)).params (Fin.last n)

/-- The final countable point family. -/
noncomputable def infinitePoint : InfiniteIndex → Point
  | ⟨n, a⟩ => curveTranslate (blockParam n : ℝ) ((blockData n).point a)

/-- Forget the bound on a prefix index. -/
def prefixForget {n : ℕ} : PrefixIndex n → InfiniteIndex
  | ⟨i, a⟩ => ⟨i.val, a⟩

/-- A point from block `i<n` has the same coordinates in prefix `n` and in the
final family. -/
theorem prefixPoint_eq_infinitePoint {n i : ℕ} (hi : i < n)
    (a : BlockCarrier i) :
    prefixPoint n (chosenState n).params ⟨⟨i, hi⟩, a⟩ =
      infinitePoint ⟨i, a⟩ := by
  have hle : i + 1 ≤ n := Nat.succ_le_iff.mpr hi
  have hs := chosenState_params_stable hle (Fin.last i)
  have hfin : Fin.castLE hle (Fin.last i) = (⟨i, hi⟩ : Fin n) := by
    apply Fin.ext
    rfl
  rw [hfin] at hs
  simp only [prefixPoint, infinitePoint, blockParam]
  rw [hs]

/-- Any finite tuple of final indices is represented, injectively when the
original tuple is, in one verified prefix. -/
theorem exists_prefix_representation {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → InfiniteIndex) :
    ∃ (n : ℕ) (w : κ → PrefixIndex n),
      (Function.Injective v → Function.Injective w) ∧
      (∀ j, prefixForget (w j) = v j) ∧
      ∀ j, prefixPoint n (chosenState n).params (w j) = infinitePoint (v j) := by
  classical
  let total : ℕ := ∑ j : κ, (v j).1
  let n : ℕ := total + 1
  have hlt (j : κ) : (v j).1 < n := by
    apply Nat.lt_succ_of_le
    exact Finset.single_le_sum (s := Finset.univ) (f := fun x : κ => (v x).1)
      (fun x hx => Nat.zero_le _) (Finset.mem_univ j)
  let w : κ → PrefixIndex n := fun j => ⟨⟨(v j).1, hlt j⟩, (v j).2⟩
  refine ⟨n, w, ?_, ?_, ?_⟩
  · intro hvi x y hxy
    apply hvi
    have hf := congrArg prefixForget hxy
    simpa [w, prefixForget] using hf
  · intro j
    simp [w, prefixForget]
  · intro j
    simpa [w] using prefixPoint_eq_infinitePoint (hlt j) (v j).2

/-- The countable assembled family satisfies the determinant form of global
general position. -/
theorem infinitePoint_strongGP : StrongIndexedGeneralPosition infinitePoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    let v : Fin 2 → InfiniteIndex := ![x, y]
    obtain ⟨n, w, hwi, hforget, hw⟩ := exists_prefix_representation v
    have hp : prefixPoint n (chosenState n).params (w 0) =
        prefixPoint n (chosenState n).params (w 1) := by
      rw [hw 0, hw 1]
      simpa [v] using hxy
    have hi := (chosenState n).strong.1 hp
    calc
      x = v 0 := by simp [v]
      _ = prefixForget (w 0) := (hforget 0).symm
      _ = prefixForget (w 1) := congrArg prefixForget hi
      _ = v 1 := hforget 1
      _ = y := by simp [v]
  · intro v hvi
    obtain ⟨n, w, hwi, hforget, hw⟩ := exists_prefix_representation v
    have hn := (chosenState n).strong.2.1 w (hwi hvi)
    simpa only [hw] using hn
  · intro v hvi
    obtain ⟨n, w, hwi, hforget, hw⟩ := exists_prefix_representation v
    have hn := (chosenState n).strong.2.2 w (hwi hvi)
    simpa only [hw] using hn

@[simp] theorem sqDist_curveTranslate (t : ℝ) (p q : Point) :
    sqDist (curveTranslate t p) (curveTranslate t q) = sqDist p q := by
  simp only [sqDist, curveTranslate]
  ring

/-- Common translation preserves the exact positive-integer adjacency
predicate. -/
theorem adjacent_curveTranslate (t : ℝ) {p q : Point} (h : Adjacent p q) :
    Adjacent (curveTranslate t p) (curveTranslate t q) := by
  rcases h with ⟨hpq, n, hn, hd⟩
  refine ⟨?_, n, hn, ?_⟩
  · intro he
    apply hpq
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [curveTranslate] at hx hy
    apply Prod.ext <;> linarith
  · rw [sqDist_curveTranslate, hd]

/-- Every finite number of colors fails already on its corresponding translated
block of the final indexed family. -/
theorem infinitePoint_noKColoring (k : ℕ) :
    NoKPointColoring infinitePoint k := by
  intro color
  let blockColor : BlockCarrier k → Fin k := fun a => color ⟨k, a⟩
  obtain ⟨a, b, hab, hadj, hc⟩ := (blockData k).noColor blockColor
  refine ⟨⟨k, a⟩, ⟨k, b⟩, ?_, ?_, hc⟩
  · intro h
    apply hab
    cases h
    rfl
  · exact adjacent_curveTranslate (blockParam k : ℝ) hadj

/-- A canonical index in every nonempty block. -/
noncomputable def natBlockIndex (n : ℕ) : InfiniteIndex :=
  ⟨n, Classical.choice (blockNonempty n)⟩

private theorem natBlockIndex_injective : Function.Injective natBlockIndex := by
  intro m n h
  exact congrArg Sigma.fst h

noncomputable instance infiniteIndexInfinite : Infinite InfiniteIndex :=
  Infinite.of_injective natBlockIndex natBlockIndex_injective

/-- Indexed general position passes to the range set. -/
theorem generalPosition_range_of_indexed {σ : Type*} {P : σ → Point}
    (hP : IndexedGeneralPosition P) : GeneralPosition (Set.range P) := by
  constructor
  · rintro p q r ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hab hac hbc
    let v : Fin 3 → σ := ![a, b, c]
    have hab' : a ≠ b := fun h => hab (congrArg P h)
    have hac' : a ≠ c := fun h => hac (congrArg P h)
    have hbc' : b ≠ c := fun h => hbc (congrArg P h)
    have hvi : Function.Injective v := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [v]
    simpa [v] using hP.2.1 v hvi
  · rintro p q r s ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩
      hab hac had hbc hbd hcd
    let v : Fin 4 → σ := ![a, b, c, d]
    have hab' : a ≠ b := fun h => hab (congrArg P h)
    have hac' : a ≠ c := fun h => hac (congrArg P h)
    have had' : a ≠ d := fun h => had (congrArg P h)
    have hbc' : b ≠ c := fun h => hbc (congrArg P h)
    have hbd' : b ≠ d := fun h => hbd (congrArg P h)
    have hcd' : c ≠ d := fun h => hcd (congrArg P h)
    have hvi : Function.Injective v :=
      vec4_injective hab' hac' had' hbc' hbd' hcd'
    simpa [v] using hP.2.2 v hvi

/-- The final range has no proper coloring by any finite color type. -/
theorem infinitePoint_range_no_finite_coloring (k : ℕ) :
    ¬ HasKColoring (Set.range infinitePoint) k := by
  rintro ⟨color, hproper⟩
  let indexColor : InfiniteIndex → Fin k := fun i =>
    color ⟨infinitePoint i, ⟨i, rfl⟩⟩
  obtain ⟨i, j, hij, hadj, hc⟩ := infinitePoint_noKColoring k indexColor
  have hne := hproper ⟨infinitePoint i, ⟨i, rfl⟩⟩
    ⟨infinitePoint j, ⟨j, rfl⟩⟩ hadj
  exact hne hc

/-- Complete solution theorem in the exact language of the pinned verifier. -/
theorem erdos130_infinite_chromatic_solution :
    ∃ A : Set Point,
      A.Infinite ∧ GeneralPosition A ∧ ∀ k : ℕ, ¬ HasKColoring A k := by
  let A : Set Point := Set.range infinitePoint
  refine ⟨A, ?_, ?_, ?_⟩
  · exact Set.infinite_range_of_injective infinitePoint_strongGP.1
  · exact generalPosition_range_of_indexed infinitePoint_strongGP.indexed
  · exact infinitePoint_range_no_finite_coloring

end
end InfiniteAssembly
/-! ### Upstream module `Research/Basic.lean` -/

/-!
# Erdős Problem 130 — formal target and solution

This file discharges the exact statement pinned by the verifier using the
independently developed finite circle, inversion, and infinite-assembly chain.
-/

/-- Central target of Erdős Problem 130: an infinite general-position set whose
integer-distance graph has no proper coloring by any finite number of colors. -/
theorem erdos_130 :
    ∃ A : Set Point,
      A.Infinite ∧ GeneralPosition A ∧ ∀ k : ℕ, ¬ HasKColoring A k := by
  exact InfiniteAssembly.erdos130_infinite_chromatic_solution

#print axioms erdos_130
-- 'Erdos130.erdos_130' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos130
