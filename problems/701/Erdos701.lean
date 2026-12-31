import Mathlib

namespace Erdos701

/-
# Erdős Problem 701

Let $\mathcal{F}$ be a family of sets closed under taking subsets (i.e. if $B\subseteq
A\in\mathcal{F}$ then $B\in \mathcal{F}$). There exists some element $x$ such that whenever
$\mathcal{F}'\subseteq \mathcal{F}$ is an intersecting subfamily we have
\[\lvert \mathcal{F}'\rvert \leq \lvert \{ A\in \mathcal{F} : x\in A\}\rvert.\]

This is **true**, as Chang, Liu and Liu proved. `erdos_701` states it for families of subsets of a
finite nonempty set.

Formalised by Boon Suan Ho in `boonsuan/chvatal` (`Solution.lean`); the 17 modules forming its
import closure are flattened here in dependency order, with the `module` and `public` keywords
removed. Upstream's `ChvatalSubmission.chvatal` picks the point after the intersecting subfamily;
the final theorem `erdos_701`, added here, applies it to a largest intersecting subfamily to get one
point for all of them, as in the problem. No mathematical content is changed.

Declarations that `erdos_701` does not depend on have been removed.
-/
/-! ### Upstream module `Chvatal/Fourier.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvatal formalization contributors
-/

/-!
# Fourier–Walsh analysis on the finite Boolean cube

This file develops the normalized Fourier–Walsh conventions used in Section 2 of
arXiv:2609.19123. A point of the cube is its set of coordinates equal to one.
-/

open scoped BigOperators symmDiff

noncomputable section

namespace Chvatal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform expectation on the Boolean cube, as in the preliminaries of the paper. -/
def cubeMean (f : Finset ι → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (Finset ι)

/-- The Walsh character indexed by `S`, denoted `χ_S` in the paper. -/
def walsh (S x : Finset ι) : ℝ := (-1 : ℝ) ^ (S ∩ x).card

/-- The normalized Fourier coefficient `f̂(S)` of Section 2. -/
def fourier (f : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  cubeMean (fun x => f x * walsh S x)

/-- Covariance with respect to uniform measure, as used in the main theorem. -/
def covariance (f g : Finset ι → ℝ) : ℝ :=
  cubeMean (fun x => f x * g x) - cubeMean f * cubeMean g

/-- The dual Boolean function `f*(x) = 1 - f(1-x)` in the paper. -/
def dual (f : Finset ι → ℝ) (x : Finset ι) : ℝ := 1 - f xᶜ

omit [DecidableEq ι] in
/-- The cube has positive cardinality, including when its coordinate set is empty. -/
theorem cube_card_pos : (0 : ℝ) < Fintype.card (Finset ι) := by
  exact_mod_cast Fintype.card_pos

omit [DecidableEq ι] in
/-- Uniform expectation preserves constants; this fixes the normalization in Section 2. -/
@[simp] theorem cubeMean_const (c : ℝ) : cubeMean (fun _ : Finset ι => c) = c := by
  simp [cubeMean]

omit [DecidableEq ι] in
/-- Additivity of the expectation used throughout the Fourier calculations. -/
theorem cubeMean_add (f g : Finset ι → ℝ) :
    cubeMean (fun x => f x + g x) = cubeMean f + cubeMean g := by
  simp [cubeMean, Finset.sum_add_distrib, add_div]

omit [DecidableEq ι] in
/-- Subtractivity of the expectation used throughout the Fourier calculations. -/
theorem cubeMean_sub (f g : Finset ι → ℝ) :
    cubeMean (fun x => f x - g x) = cubeMean f - cubeMean g := by
  simp [cubeMean, Finset.sum_sub_distrib, sub_div]

omit [DecidableEq ι] in
/-- Scalar linearity of expectation, used for the Fourier identities in Section 2. -/
theorem cubeMean_mul_left (c : ℝ) (f : Finset ι → ℝ) :
    cubeMean (fun x => c * f x) = c * cubeMean f := by
  simp [cubeMean, ← Finset.mul_sum, mul_div_assoc]

omit [DecidableEq ι] in
/-- Right scalar linearity of expectation, a companion to `cubeMean_mul_left`. -/
theorem cubeMean_mul_right (f : Finset ι → ℝ) (c : ℝ) :
    cubeMean (fun x => f x * c) = cubeMean f * c := by
  simpa [mul_comm] using cubeMean_mul_left c f

omit [DecidableEq ι] in
/-- Negation commutes with expectation, as used in Fourier coefficient calculations. -/
@[simp] theorem cubeMean_neg (f : Finset ι → ℝ) :
    cubeMean (fun x => -f x) = -cubeMean f := by
  simpa using cubeMean_mul_left (-1) f

omit [DecidableEq ι] in
/-- Expectation commutes with finite sums; this is used in Fourier inversion. -/
theorem cubeMean_sum {κ : Type*} (s : Finset κ) (f : κ → Finset ι → ℝ) :
    cubeMean (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, cubeMean (f k) := by
  simp only [cubeMean, Finset.sum_div]
  exact Finset.sum_comm

/-- The uniform cube distribution is invariant under translation by symmetric difference. -/
theorem cubeMean_symmDiff (f : Finset ι → ℝ) (S : Finset ι) :
    cubeMean (fun x => f (x ∆ S)) = cubeMean f := by
  unfold cubeMean
  congr 1
  apply Function.Bijective.sum_comp
  exact (show Function.Involutive (fun x : Finset ι => x ∆ S) from
    fun x => symmDiff_symmDiff_cancel_right S x).bijective

/-- Complementation preserves uniform expectation; used in the duality identities. -/
theorem cubeMean_compl (f : Finset ι → ℝ) :
    cubeMean (fun x => f xᶜ) = cubeMean f := by
  unfold cubeMean
  congr 1
  exact (show Function.Involutive (fun x : Finset ι => xᶜ) from compl_compl).bijective.sum_comp f

/-- The mean of the dual function, recorded in the paper's preliminaries. -/
@[simp] theorem cubeMean_dual (f : Finset ι → ℝ) :
    cubeMean (dual f) = 1 - cubeMean f := by
  unfold dual
  rw [cubeMean_sub, cubeMean_const, cubeMean_compl]

omit [Fintype ι] in
/-- The empty Walsh character is the constant one function (Section 2). -/
@[simp] theorem walsh_empty (x : Finset ι) : walsh ∅ x = 1 := by simp [walsh]

omit [Fintype ι] in
/-- The symmetry of the Walsh kernel allows inversion to use the same transform. -/
theorem walsh_comm (S x : Finset ι) : walsh S x = walsh x S := by
  simp [walsh, Finset.inter_comm]

/-- The empty Fourier coefficient is the uniform mean, in the convention of Section 2. -/
@[simp] theorem fourier_empty (f : Finset ι → ℝ) : fourier f ∅ = cubeMean f := by
  simp [fourier]

omit [Fintype ι] in
/-- Inserting a coordinate multiplies a Walsh character by that coordinate's sign. -/
theorem walsh_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (x : Finset ι) :
    walsh (insert i S) x = (if i ∈ x then -1 else 1) * walsh S x := by
  by_cases hx : i ∈ x
  · simp [walsh, Finset.insert_inter_of_mem hx, Finset.card_insert_of_notMem,
      hi, hx, pow_succ, mul_comm]
  · simp [walsh, Finset.insert_inter_of_notMem hx, hx]

omit [Fintype ι] in
/-- The character multiplication law in the cube variable, used in Section 2. -/
theorem walsh_symmDiff_right (S x y : Finset ι) :
    walsh S (x ∆ y) = walsh S x * walsh S y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [walsh_insert hi, walsh_insert hi, walsh_insert hi, ih]
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;>
      simp [Finset.mem_symmDiff, hx, hy]

omit [Fintype ι] in
/-- The product of characters is indexed by symmetric difference, as in Section 2. -/
theorem walsh_symmDiff_left (S T x : Finset ι) :
    walsh (S ∆ T) x = walsh S x * walsh T x := by
  simpa only [walsh_comm] using walsh_symmDiff_right x S T

omit [Fintype ι] in
/-- Every Walsh character has square one, as needed for Parseval's identity. -/
@[simp] theorem walsh_sq (S x : Finset ι) : walsh S x ^ 2 = 1 := by
  rw [pow_two, ← walsh_symmDiff_left]
  simp

omit [Fintype ι] in
/-- A singleton character is the sign of its single cube coordinate. -/
theorem walsh_singleton (i : ι) (x : Finset ι) :
    walsh {i} x = if i ∈ x then -1 else 1 := by
  simpa using walsh_insert (S := ∅) (by simp) x

omit [Fintype ι] in
/-- Toggling a coordinate in a character's support reverses its sign. -/
theorem walsh_toggle {S : Finset ι} {i : ι} (hi : i ∈ S) (x : Finset ι) :
    walsh S (x ∆ {i}) = -walsh S x := by
  rw [walsh_symmDiff_right, walsh_comm S {i}, walsh_singleton]
  simp [hi]

/-- Every nonconstant Walsh character has mean zero, the orthogonality input of Section 2. -/
theorem cubeMean_walsh_of_nonempty {S : Finset ι} (hS : S.Nonempty) :
    cubeMean (walsh S) = 0 := by
  obtain ⟨i, hi⟩ := hS
  have h := cubeMean_symmDiff (walsh S) {i}
  simp only [walsh_toggle hi, cubeMean_neg] at h
  linarith

/-- The uniform mean of a Walsh character is the Kronecker delta at the empty set. -/
theorem cubeMean_walsh (S : Finset ι) :
    cubeMean (walsh S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst S; simp [cubeMean, walsh]
  · simp [hS, cubeMean_walsh_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hS)]

/-- Orthogonality of the Walsh basis, stated in the paper's normalized inner product. -/
theorem walsh_orthogonality (S T : Finset ι) :
    cubeMean (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  simp_rw [← walsh_symmDiff_left]
  rw [cubeMean_walsh]
  have h : S ∆ T = ∅ ↔ S = T := symmDiff_eq_bot
  simp only [h]

/-- Multiplying by a character shifts the Fourier index, as used in Lemma 2.2. -/
theorem fourier_mul_walsh (f : Finset ι → ℝ) (S T : Finset ι) :
    fourier (fun x => f x * walsh T x) S = fourier f (S ∆ T) := by
  unfold fourier
  congr 1
  funext x
  rw [walsh_symmDiff_left]
  ring

/-- A function independent of coordinate `i` has no Fourier coefficient containing `i`.
This is the support argument for the monomials in Lemma 2.2. -/
theorem fourier_eq_zero_of_invariant (f : Finset ι → ℝ) {S : Finset ι} {i : ι}
    (hi : i ∈ S) (hf : ∀ x, f (x ∆ {i}) = f x) : fourier f S = 0 := by
  have h := cubeMean_symmDiff (fun x => f x * walsh S x) {i}
  simp only [hf, walsh_toggle hi, mul_neg, cubeMean_neg] at h
  unfold fourier
  linarith

/-- Summing the Walsh kernel gives a scaled Kronecker delta, the inversion kernel. -/
theorem sum_walsh_kernel (x y : Finset ι) :
    (∑ S, walsh S x * walsh S y) =
      if x = y then (Fintype.card (Finset ι) : ℝ) else 0 := by
  have h := walsh_orthogonality x y
  unfold cubeMean at h
  rw [div_eq_iff (ne_of_gt (cube_card_pos (ι := ι)))] at h
  simpa only [walsh_comm, ite_mul, one_mul, zero_mul] using h

/-- Fourier inversion on the Boolean cube, the expansion used throughout Section 2. -/
theorem fourier_inversion (f : Finset ι → ℝ) (x : Finset ι) :
    (∑ S, fourier f S * walsh S x) = f x := by
  calc
    (∑ S, fourier f S * walsh S x) =
        (∑ y, f y * ∑ S, walsh S y * walsh S x) /
          Fintype.card (Finset ι) := by
      simp only [fourier, cubeMean, div_mul_eq_mul_div, Finset.sum_div,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro S hS
      ring
    _ = f x := by
      simp_rw [sum_walsh_kernel]
      simp [mul_ite]

/-- Parseval's identity for two real cube functions, as recalled in Section 2. -/
theorem parseval_inner (f g : Finset ι → ℝ) :
    cubeMean (fun x => f x * g x) = ∑ S, fourier f S * fourier g S := by
  calc
    cubeMean (fun x => f x * g x) =
        cubeMean (fun x => ∑ S, fourier g S * (f x * walsh S x)) := by
      congr 1
      funext x
      rw [← fourier_inversion g x, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      ring
    _ = ∑ S, fourier f S * fourier g S := by
      rw [cubeMean_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [cubeMean_mul_left]
      exact mul_comm (fourier g S) (fourier f S)

/-- The sum-of-squares form of Parseval's identity in Section 2. -/
theorem parseval (f : Finset ι → ℝ) :
    cubeMean (fun x => f x ^ 2) = ∑ S, fourier f S ^ 2 := by
  simpa only [pow_two] using parseval_inner f f

/-- The transform preserves addition, used in the constant-coefficient adjustment. -/
theorem fourier_add (f g : Finset ι → ℝ) (S : Finset ι) :
    fourier (fun x => f x + g x) S = fourier f S + fourier g S := by
  simp only [fourier, add_mul, cubeMean_add]

/-- The transform preserves subtraction, used in the constant-coefficient adjustment. -/
theorem fourier_sub (f g : Finset ι → ℝ) (S : Finset ι) :
    fourier (fun x => f x - g x) S = fourier f S - fourier g S := by
  simp only [fourier, sub_mul, cubeMean_sub]

/-- A constant has only its empty Fourier coefficient, as in the Section 2 convention. -/
theorem fourier_const (c : ℝ) (S : Finset ι) :
    fourier (fun _ : Finset ι => c) S = if S = ∅ then c else 0 := by
  rw [fourier, cubeMean_mul_left, cubeMean_walsh]
  split_ifs <;> simp

/-- Covariance is the sum of the products of the nonconstant Fourier coefficients. -/
theorem covariance_fourier (f g : Finset ι → ℝ) :
    covariance f g = ∑ S ∈ Finset.univ.erase ∅, fourier f S * fourier g S := by
  rw [covariance, parseval_inner]
  have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Finset ι)))
    (fun S => fourier f S * fourier g S) (by simp : (∅ : Finset ι) ∈ Finset.univ)
  simp only [fourier_empty] at h
  linarith

omit [DecidableEq ι] in
/-- Pointwise nonnegativity implies nonnegative uniform expectation. -/
theorem cubeMean_nonneg {f : Finset ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cubeMean f := by
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x)
    (le_of_lt (cube_card_pos (ι := ι)))

omit [DecidableEq ι] in
/-- Pointwise comparison implies comparison of uniform expectations. -/
theorem cubeMean_mono {f g : Finset ι → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeMean f ≤ cubeMean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x)
    (le_of_lt (cube_card_pos (ι := ι)))

/-- Translating a cube function multiplies each Fourier coefficient by the character
of the translation vector; this is the spectral step in equation (10). -/
theorem fourier_symmDiff (f : Finset ι → ℝ) (S T : Finset ι) :
    fourier (fun x => f (x ∆ T)) S = walsh S T * fourier f S := by
  have h := cubeMean_symmDiff (fun x => f x * walsh S (x ∆ T)) T
  simp only [symmDiff_symmDiff_cancel_right] at h
  unfold fourier
  rw [h]
  simp_rw [walsh_symmDiff_right, ← mul_assoc]
  rw [cubeMean_mul_right]
  ring

/-- Equation (10), first equality: the energy of a simultaneous coordinate flip
is the Fourier energy weighted by the squared character difference. -/
theorem flip_energy_fourier (f : Finset ι → ℝ) (T : Finset ι) :
    cubeMean (fun x => (f x - f (x ∆ T)) ^ 2) =
      ∑ S, (1 - walsh S T) ^ 2 * fourier f S ^ 2 := by
  rw [parseval]
  apply Finset.sum_congr rfl
  intro S hS
  rw [fourier_sub, fourier_symmDiff]
  ring

omit [Fintype ι] in
/-- The elementary parity computation behind equation (10). -/
theorem walsh_flip_factor (S T : Finset ι) :
    (1 - walsh S T) ^ 2 = if Odd (S ∩ T).card then 4 else 0 := by
  unfold walsh
  by_cases h : Odd (S ∩ T).card
  · norm_num [h, h.neg_one_pow]
  · have he : Even (S ∩ T).card := Nat.not_odd_iff_even.mp h
    simp [h, he.neg_one_pow]

/-- Equation (10), second equality: only Fourier sets meeting the flipped set
in an odd number of coordinates contribute to the flip energy. -/
theorem flip_energy_odd (f : Finset ι → ℝ) (T : Finset ι) :
    cubeMean (fun x => (f x - f (x ∆ T)) ^ 2) =
      4 * ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Odd (S ∩ T).card),
        fourier f S ^ 2 := by
  rw [flip_energy_fourier, Finset.mul_sum]
  simp_rw [walsh_flip_factor, Finset.sum_filter, ite_mul, zero_mul]

/-- The change of variables `y = x ∆ T` in equation (11), before specializing
`f` to an indicator. Both sides retain the paper's factor of one half. -/
theorem weighted_flip_energy (f g : Finset ι → ℝ) :
    (1 / 2 : ℝ) * ∑ T, fourier g T ^ 2 *
      cubeMean (fun x => (f x - f (x ∆ T)) ^ 2) =
    (1 / 2 : ℝ) * cubeMean (fun x =>
      ∑ y, (f x - f y) ^ 2 * fourier g (x ∆ y) ^ 2) := by
  congr 1
  simp_rw [← cubeMean_mul_left]
  rw [← cubeMean_sum]
  congr 1
  funext x
  calc
    (∑ T, fourier g T ^ 2 * (f x - f (x ∆ T)) ^ 2) =
        ∑ T, (f x - f (x ∆ T)) ^ 2 * fourier g (x ∆ (x ∆ T)) ^ 2 := by
      simp only [symmDiff_symmDiff_cancel_left, mul_comm]
    _ = ∑ y, (f x - f y) ^ 2 * fourier g (x ∆ y) ^ 2 := by
      exact (show Function.Involutive (fun y : Finset ι => x ∆ y) from
        fun y => symmDiff_symmDiff_cancel_left x y).bijective.sum_comp
        (fun y => (f x - f y) ^ 2 * fourier g (x ∆ y) ^ 2)

end Chvatal

end
end

/-! ### Upstream module `Chvatal/Boolean.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvatal formalization contributors
-/

/-!
# Boolean functions and coordinate influences

This file formalizes the influence convention in Section 2, equation (6), and the
influence comparison of Lemma 3.3 of Chang–Liu–Liu, arXiv:2609.19123v1.
Boolean functions are real-valued functions with an explicit `IsBoolean` hypothesis;
this makes their Fourier transforms ordinary real-valued transforms. Increasing
functions use mathlib's `Monotone` predicate on finite subsets ordered by inclusion.
-/

open scoped BigOperators symmDiff

noncomputable section

namespace Chvatal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Section 2: a real-valued cube function is Boolean when every value is zero or one. -/
def IsBoolean (f : Finset ι → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

/-- The sign `2xᵢ - 1` used in the influence identity (6). -/
def coordinateSign (i : ι) (x : Finset ι) : ℝ := if i ∈ x then 1 else -1

/-- Section 2: influence, written as mean squared change under a single-coordinate flip.
For Boolean functions this is the probability that the value changes; see
`influence_eq_mean_indicator`. -/
def influence (f : Finset ι → ℝ) (i : ι) : ℝ :=
  cubeMean (fun x => (f x - f (x ∆ {i})) ^ 2)

/-- The Boolean duality operation of Section 2 preserves Boolean values. -/
theorem IsBoolean.dual {f : Finset ι → ℝ} (hf : IsBoolean f) : IsBoolean (dual f) := by
  intro x
  rcases hf xᶜ with h | h
  · right; simp [Chvatal.dual, h]
  · left; simp [Chvatal.dual, h]

/-- The duality operation of Section 2 preserves monotonicity. -/
theorem monotone_dual {f : Finset ι → ℝ} (hf : Monotone f) : Monotone (dual f) := by
  intro x y hxy
  exact sub_le_sub_left (hf (compl_le_compl hxy)) 1

omit [Fintype ι] [DecidableEq ι] in
/-- Squaring a Boolean value leaves it unchanged, as used in Parseval's variance formula. -/
theorem IsBoolean.sq {f : Finset ι → ℝ} (hf : IsBoolean f) (x : Finset ι) :
    f x ^ 2 = f x := by rcases hf x with h | h <;> simp [h]

omit [Fintype ι] in
/-- Flipping a set containing `i` reverses `2xᵢ - 1`, as in the proof of Lemma 3.3. -/
theorem coordinateSign_symmDiff {T : Finset ι} {i : ι} (hi : i ∈ T) (x : Finset ι) :
    coordinateSign i (x ∆ T) = -coordinateSign i x := by
  by_cases hx : i ∈ x <;> simp [coordinateSign, Finset.mem_symmDiff, hi, hx]

/-- The change of variables in the proof of Lemma 3.3 negates the signed mean. -/
theorem signed_mean_flip {T : Finset ι} {i : ι} (hi : i ∈ T) (f : Finset ι → ℝ) :
    cubeMean (fun x => coordinateSign i x * f (x ∆ T)) =
      -cubeMean (fun x => coordinateSign i x * f x) := by
  calc
    _ = cubeMean (fun x => coordinateSign i (x ∆ T) * f ((x ∆ T) ∆ T)) :=
      (cubeMean_symmDiff (fun x => coordinateSign i x * f (x ∆ T)) T).symm
    _ = -cubeMean (fun x => coordinateSign i x * f x) := by
      simp_rw [coordinateSign_symmDiff hi, symmDiff_symmDiff_cancel_right, neg_mul]
      exact cubeMean_neg _

/-- The signed difference formula in the proof of Lemma 3.3, before using Boolean values. -/
theorem signed_mean_difference {T : Finset ι} {i : ι} (hi : i ∈ T)
    (f : Finset ι → ℝ) :
    cubeMean (fun x => coordinateSign i x * (f x - f (x ∆ T))) =
      2 * cubeMean (fun x => coordinateSign i x * f x) := by
  simp_rw [mul_sub]
  rw [cubeMean_sub, signed_mean_flip hi]
  ring

omit [Fintype ι] in
/-- Equation (6), pointwise form: monotonicity fixes the sign of a single-coordinate change. -/
theorem flip_sq_eq_signed_difference {f : Finset ι → ℝ} (hf : IsBoolean f)
    (hm : Monotone f) (i : ι) (x : Finset ι) :
    (f x - f (x ∆ {i})) ^ 2 = coordinateSign i x * (f x - f (x ∆ {i})) := by
  by_cases hi : i ∈ x
  · have hs : x ∆ {i} ⊆ x := by
      intro j hj
      simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hj
      rcases hj with h | h
      · exact h.1
      · exact h.1 ▸ hi
    have hle := hm hs
    rcases hf x with h | h <;> rcases hf (x ∆ {i}) with k | k <;>
      simp_all [coordinateSign]
    linarith
  · have hs : x ⊆ x ∆ {i} := by
      intro j hj
      simp only [Finset.mem_symmDiff, Finset.mem_singleton]
      exact Or.inl ⟨hj, fun h => hi (h ▸ hj)⟩
    have hle := hm hs
    rcases hf x with h | h <;> rcases hf (x ∆ {i}) with k | k <;>
      simp_all [coordinateSign]
    linarith

/-- Equation (6): influence of an increasing Boolean function equals twice its signed mean. -/
theorem influence_eq_signed_mean {f : Finset ι → ℝ} (hf : IsBoolean f)
    (hm : Monotone f) (i : ι) :
    influence f i = 2 * cubeMean (fun x => coordinateSign i x * f x) := by
  unfold influence
  simp_rw [flip_sq_eq_signed_difference hf hm]
  exact signed_mean_difference (Finset.mem_singleton_self i) f

omit [Fintype ι] in
/-- The pointwise Boolean estimate in Lemma 3.3: a signed change is at most its square. -/
theorem signed_difference_le_sq {f : Finset ι → ℝ} (hf : IsBoolean f)
    (i : ι) (x y : Finset ι) :
    coordinateSign i x * (f x - f y) ≤ (f x - f y) ^ 2 := by
  rcases hf x with h | h <;> rcases hf y with k | k <;>
    by_cases hi : i ∈ x <;> simp [coordinateSign, h, k, hi]

/-- Lemma 3.3, inequality in (15), for each coordinate in the flipped set.
Taking the maximum over these coordinates gives exactly the paper's formulation. -/
theorem influence_le_flip_energy {f : Finset ι → ℝ} (hf : IsBoolean f)
    (hm : Monotone f) {T : Finset ι} {i : ι} (hi : i ∈ T) :
    influence f i ≤ cubeMean (fun x => (f x - f (x ∆ T)) ^ 2) := by
  rw [influence_eq_signed_mean hf hm, ← signed_mean_difference hi]
  exact cubeMean_mono fun x => signed_difference_le_sq hf i x _

/-- Corollary 1.3: an antipodal Boolean function has mean one half. -/
theorem mean_eq_half_of_antipodal {g : Finset ι → ℝ} (hg : dual g = g) :
    cubeMean g = 1 / 2 := by
  have h := cubeMean_dual g
  rw [hg] at h
  linarith

/-- Corollary 1.3: an antipodal Boolean function has variance one quarter. -/
theorem variance_eq_quarter_of_antipodal {g : Finset ι → ℝ} (hb : IsBoolean g)
    (hg : dual g = g) : covariance g g = 1 / 4 := by
  have hs : (fun x => g x * g x) = g := by
    funext x
    simpa [pow_two] using hb.sq x
  rw [covariance, hs, mean_eq_half_of_antipodal hg]
  norm_num

end Chvatal

end
end

/-! ### Upstream module `Chvatal/Family.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Codex
-/

/-!
# Finite set families and maximal intersection

This file formalizes the set-family language used in Sections 1 and 4 of
*A proof of Chvátal's conjecture via a sharp correlation inequality*.
In particular, `Family.isMaximalIntersecting_iff` and
`Family.IsMaximalIntersecting.card_eq` give Proposition 4.1. We use mathlib's
`Set.Intersecting`, `IsUpperSet`, and `IsLowerSet`, so intersection includes a
member paired with itself: the empty set cannot belong to an intersecting family.

The dimension-zero exception is explicit. The empty family is maximal
intersecting on an empty ground type, but is not antipodal. Accordingly,
Proposition 4.1 is stated for a nonempty ground type.
-/

namespace Chvatal

/-- A family of subsets of a finite ground type, representing `𝒜 ⊆ 2^[n]`
throughout the paper. -/
abbrev Family (ι : Type*) := Finset (Finset ι)

namespace Family

variable {ι : Type*} [DecidableEq ι]

/-- The hereditary (decreasing) families of Section 1: taking a subset preserves
membership. This is mathlib's lower-set predicate. -/
abbrev IsHereditary (D : Family ι) : Prop := IsLowerSet (D : Set (Finset ι))

/-- The increasing families of Sections 1–4: taking a superset preserves
membership. This is mathlib's upper-set predicate. -/
abbrev IsIncreasing (B : Family ι) : Prop := IsUpperSet (B : Set (Finset ι))

/-- The intersecting families of Sections 1 and 4: any two members, including a
member with itself, have nonempty intersection. -/
abbrev IsIntersecting (B : Family ι) : Prop := (B : Set (Finset ι)).Intersecting

/-- A maximal intersecting family as defined immediately before Proposition 4.1.
Maximality is taken among all families on the given ground type. -/
def IsMaximalIntersecting (B : Family ι) : Prop :=
  B.IsIntersecting ∧ ∀ C : Family ι, C.IsIntersecting → B ⊆ C → B = C

/-- The star `D_i = {S ∈ D : i ∈ S}` appearing in Chvátal's conjecture
(Theorem 1.1 and Section 4). -/
def star (D : Family ι) (i : ι) : Family ι := D.filter (i ∈ ·)

/-- Membership in the star from Theorem 1.1. -/
@[simp] theorem mem_star {D : Family ι} {i : ι} {S : Finset ι} :
    S ∈ D.star i ↔ S ∈ D ∧ i ∈ S := by
  simp [star]

/-- Every intersecting family has a maximal intersecting extension, as used at
the end of Section 4 and in the proof of Proposition 5.3. This also holds in dimension
zero. -/
theorem IsIntersecting.exists_maximal_extension [Finite ι] {B : Family ι}
    (hB : B.IsIntersecting) : ∃ C : Family ι, B ⊆ C ∧ C.IsMaximalIntersecting := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C, hBC, hC, hmax⟩ := Finite.exists_le_maximal (p := IsIntersecting) hB
  exact ⟨C, hBC, hC, fun D hD hCD => Finset.Subset.antisymm hCD (hmax hD hCD)⟩

/-- The first assertion in the proof of Proposition 4.1: adjoining supersets
preserves intersection, so every maximal intersecting family is increasing. -/
theorem IsMaximalIntersecting.isIncreasing {B : Family ι}
    (hB : B.IsMaximalIntersecting) : B.IsIncreasing :=
  hB.1.isUpperSet' hB.2

variable [Fintype ι]

/-- The dual family `B* = {S : Sᶜ ∉ B}` from Section 3.1. -/
def dual (B : Family ι) : Family ι := Finset.univ.filter (fun S => Sᶜ ∉ B)

/-- Membership in the dual family, matching the convention in Section 3.1. -/
@[simp] theorem mem_dual {B : Family ι} {S : Finset ι} :
    S ∈ B.dual ↔ Sᶜ ∉ B := by
  simp [dual]

/-- A family is antipodal when exactly one of each complementary pair belongs to
it, as defined immediately before Proposition 4.1. -/
def IsAntipodal (B : Family ι) : Prop := ∀ S : Finset ι, S ∈ B ↔ Sᶜ ∉ B

/-- The antipodality conclusion of Proposition 4.1, obtained by counting the
disjoint family and its image under complementation. -/
theorem IsMaximalIntersecting.isAntipodal [Nonempty ι] {B : Family ι}
    (hB : B.IsMaximalIntersecting) : B.IsAntipodal := by
  let C := B.map ⟨compl, compl_injective⟩
  have hdisj : Disjoint B C := hB.1.disjoint_map_compl
  have hunion : B ∪ C = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← Nat.two_mul]
    exact hB.1.is_max_iff_card_eq.mp hB.2
  intro S
  constructor
  · exact hB.1.compl_notMem
  · intro hSc
    have hmem : S ∈ B ∪ C := by rw [hunion]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with hS | hS
    · exact hS
    · obtain ⟨T, hT, hTS⟩ := Finset.mem_map.mp hS
      apply False.elim (hSc _)
      simpa only [← hTS, Function.Embedding.coeFn_mk, compl_compl] using hT

omit [Fintype ι] in
/-- The last reduction in Section 4: to prove the star bound inside `D`, it
suffices to bound `D ∩ B` for each maximal intersecting family `B`. This lemma
isolates the purely combinatorial reduction from the correlation inequality. -/
theorem exists_star_bound_of_maximal [Finite ι] {D : Family ι}
    (hmax : ∀ B : Family ι, B.IsMaximalIntersecting →
      ∃ i : ι, (D ∩ B).card ≤ (D.star i).card)
    {A : Family ι} (hAD : A ⊆ D) (hA : A.IsIntersecting) :
    ∃ i : ι, A.card ≤ (D.star i).card := by
  obtain ⟨B, hAB, hB⟩ := hA.exists_maximal_extension
  obtain ⟨i, hi⟩ := hmax B hB
  exact ⟨i, (Finset.card_le_card (Finset.subset_inter hAD hAB)).trans hi⟩

end Family
end Chvatal

end

/-! ### Upstream module `Chvatal/Counting.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Codex
-/

/-!
# The counting reduction in Section 4

The indicator-function identities in this file translate between set families
and the cube's uniform probability measure. They are the elementary counting
steps in Section 4 of arXiv:2609.19123.
-/

noncomputable section

namespace Chvatal
namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real-valued indicator `𝟙_B` of a family, used in Section 4. -/
def indicator (B : Family ι) (x : Finset ι) : ℝ := if x ∈ B then 1 else 0

/-- The expectation of a family indicator is its density in the Boolean cube,
the normalization used in both counting formulas in Section 4. -/
theorem cubeMean_indicator (B : Family ι) :
    cubeMean B.indicator = B.card / (Fintype.card (Finset ι) : ℝ) := by
  simp [cubeMean, indicator]

omit [Fintype ι] in
/-- The pointwise product of two family indicators counts their intersection,
as used in the covariance calculation in Section 4. -/
theorem indicator_inter (D B : Family ι) :
    (D ∩ B).indicator = fun x => D.indicator x * B.indicator x := by
  funext x
  by_cases hD : x ∈ D <;> by_cases hB : x ∈ B <;> simp [indicator, hD, hB]

omit [Fintype ι] in
/-- An increasing family has an increasing indicator, as used for `g = 𝟙_B`
in Section 4. -/
theorem IsIncreasing.monotone_indicator {B : Family ι} (hB : B.IsIncreasing) :
    Monotone B.indicator := by
  intro x y hxy
  by_cases hx : x ∈ B
  · have hy : y ∈ B := hB hxy hx
    simp [indicator, hx, hy]
  · simp only [indicator, if_neg hx]
    split_ifs <;> norm_num

omit [Fintype ι] in
/-- For a hereditary family, the function `f = 1 - 𝟙_D` in Section 4 is
increasing. -/
theorem IsHereditary.monotone_one_sub_indicator {D : Family ι}
    (hD : D.IsHereditary) : Monotone (fun x => 1 - D.indicator x) := by
  intro x y hxy
  by_cases hy : y ∈ D
  · have hx : x ∈ D := hD hxy hy
    simp [indicator, hx, hy]
  · by_cases hx : x ∈ D <;> simp [indicator, hx, hy]

/-- The indicator of an antipodal family is self-dual, giving the antipodality
hypothesis for `g` in the application of Corollary 1.3. -/
theorem IsAntipodal.dual_indicator {B : Family ι} (hB : B.IsAntipodal) :
    Chvatal.dual B.indicator = B.indicator := by
  funext x
  by_cases hx : x ∈ B
  · simp [Chvatal.dual, indicator, hx, (hB x).mp hx]
  · have hxc : xᶜ ∈ B := by
      by_contra hxc
      exact hx ((hB x).mpr hxc)
    simp [Chvatal.dual, indicator, hx, hxc]

/-- Family duality and Boolean-function duality agree under indicators, as
used when translating the families in Sections 3 and 4. -/
theorem indicator_dual (B : Family ι) :
    B.dual.indicator = Chvatal.dual B.indicator := by
  funext x
  by_cases hx : xᶜ ∈ B <;> simp [indicator, Chvatal.dual, hx]

/-- An antipodal family has uniform density one half, the input to Section 4's
covariance calculation. -/
theorem IsAntipodal.cubeMean_indicator {B : Family ι} (hB : B.IsAntipodal) :
    cubeMean B.indicator = 1 / 2 := by
  have hmean := cubeMean_dual B.indicator
  rw [hB.dual_indicator] at hmean
  linarith

/-- The first counting identity in Section 4: for `f = 1 - 𝟙_D` and
`g = 𝟙_B`, with `B` antipodal, covariance is
`(|D| / 2 - |D ∩ B|) / 2^n`. Heredity is unnecessary for this identity. -/
theorem covariance_one_sub_indicator {D B : Family ι} (hB : B.IsAntipodal) :
    covariance (fun x => 1 - D.indicator x) B.indicator =
      ((D.card : ℝ) / 2 - (D ∩ B).card) / Fintype.card (Finset ι) := by
  have hprod : (fun x => (1 - D.indicator x) * B.indicator x) =
      fun x => B.indicator x - (D ∩ B).indicator x := by
    rw [indicator_inter]
    funext x
    ring
  rw [covariance, hprod, cubeMean_sub, cubeMean_sub, cubeMean_const,
    hB.cubeMean_indicator, cubeMean_indicator, cubeMean_indicator]
  ring

/-- The support of the value one, used in Section 4 to pass from increasing
Boolean functions back to set families. -/
def oneSupport (f : Finset ι → ℝ) : Family ι := by
  classical
  exact Finset.univ.filter (fun x => f x = 1)

omit [DecidableEq ι] in
/-- Membership in the support used in Section 4's converse implication. -/
@[simp] theorem mem_oneSupport {f : Finset ι → ℝ} {x : Finset ι} :
    x ∈ oneSupport f ↔ f x = 1 := by
  classical
  simp [oneSupport]

/-- Taking the indicator of a Boolean function's support recovers the function,
as required in Section 4's converse construction. -/
theorem indicator_oneSupport {f : Finset ι → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) : (oneSupport f).indicator = f := by
  funext x
  rcases hf x with hx | hx <;> simp [indicator, hx]

omit [DecidableEq ι] in
/-- The support of an increasing Boolean function is an increasing family,
the first family construction in Section 4's converse. -/
theorem isIncreasing_oneSupport {f : Finset ι → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hm : Monotone f) :
    (oneSupport f).IsIncreasing := by
  intro x y hxy hx
  have hx' : f x = 1 := mem_oneSupport.mp hx
  rcases hf y with hy | hy
  · have := hm hxy
    rw [hx', hy] at this
    norm_num at this
  · exact mem_oneSupport.mpr hy

omit [Fintype ι] in
/-- A family indicator is Boolean-valued, as required when invoking
Corollary 1.3 in Section 4. -/
theorem isBoolean_indicator (B : Family ι) : IsBoolean B.indicator := by
  intro x
  by_cases hx : x ∈ B <;> simp [indicator, hx]

omit [Fintype ι] in
/-- The complement indicator `1 - 𝟙_D` used in Section 4 is Boolean-valued. -/
theorem isBoolean_one_sub_indicator (D : Family ι) :
    IsBoolean (fun x => 1 - D.indicator x) := by
  intro x
  by_cases hx : x ∈ D <;> simp [indicator, hx]

/-- Each coordinate sign has uniform mean zero, the cancellation used to count
influences in Section 4. -/
theorem cubeMean_coordinateSign (i : ι) : cubeMean (coordinateSign i) = 0 := by
  have heq : coordinateSign i = fun x => -walsh {i} x := by
    funext x
    rw [walsh_singleton]
    by_cases hx : i ∈ x <;> simp [coordinateSign, hx]
  rw [heq, cubeMean_neg, cubeMean_walsh_of_nonempty (Finset.singleton_nonempty i), neg_zero]

/-- The second counting identity in Section 4: the influence of `1 - 𝟙_D`
is twice the number of boundary edges in coordinate `i`, divided by `2^n`.
The numerator is `|D| - 2 |D_i|`. -/
theorem influence_one_sub_indicator {D : Family ι} (hD : D.IsHereditary) (i : ι) :
    influence (fun x => 1 - D.indicator x) i =
      2 * ((D.card : ℝ) - 2 * (D.star i).card) / Fintype.card (Finset ι) := by
  rw [influence_eq_signed_mean (isBoolean_one_sub_indicator D)
    hD.monotone_one_sub_indicator]
  have heq : (fun x => coordinateSign i x * (1 - D.indicator x)) =
      fun x => coordinateSign i x - (2 * (D.star i).indicator x - D.indicator x) := by
    funext x
    by_cases hmem : x ∈ D <;> by_cases hi : i ∈ x <;>
      norm_num [coordinateSign, indicator, mem_star, hmem, hi]
  rw [heq, cubeMean_sub, cubeMean_coordinateSign, cubeMean_sub,
    cubeMean_mul_left, cubeMean_indicator, cubeMean_indicator]
  ring

/-- The coordinatewise form of equation (17) in Section 4. Taking the minimum
influence and the maximum star size yields the displayed equation in the paper. -/
theorem covariance_sub_quarter_influence {D B : Family ι}
    (hD : D.IsHereditary) (hB : B.IsAntipodal) (i : ι) :
    covariance (fun x => 1 - D.indicator x) B.indicator -
      influence (fun x => 1 - D.indicator x) i / 4 =
      ((D.star i).card - (D ∩ B).card : ℝ) / Fintype.card (Finset ι) := by
  rw [covariance_one_sub_indicator hB, influence_one_sub_indicator hD]
  ring

/-- Equation (17) turns a coordinate's influence bound into the corresponding
star bound, in either direction. -/
theorem influence_le_four_covariance_iff {D B : Family ι}
    (hD : D.IsHereditary) (hB : B.IsAntipodal) (i : ι) :
    influence (fun x => 1 - D.indicator x) i ≤
        4 * covariance (fun x => 1 - D.indicator x) B.indicator ↔
      (D ∩ B).card ≤ (D.star i).card := by
  have heq := covariance_sub_quarter_influence hD hB i
  constructor
  · intro h
    have hdiv : 0 ≤ ((D.star i).card - (D ∩ B).card : ℝ) /
        Fintype.card (Finset ι) := by rw [← heq]; linarith
    have hnum := (le_div_iff₀ (cube_card_pos (ι := ι))).mp hdiv
    simp only [zero_mul] at hnum
    exact_mod_cast sub_nonneg.mp hnum
  · intro h
    have hreal : ((D ∩ B).card : ℝ) ≤ (D.star i).card := by exact_mod_cast h
    have hdiv := div_nonneg (sub_nonneg.mpr hreal) (le_of_lt (cube_card_pos (ι := ι)))
    rw [← heq] at hdiv
    linarith

omit [Fintype ι] in
/-- The star property asserted for each hereditary family in Theorem 1.1:
every intersecting subfamily is no larger than some star. -/
def HasStarProperty (D : Family ι) : Prop :=
  ∀ A : Family ι, A ⊆ D → A.IsIntersecting → ∃ i : ι, A.card ≤ (D.star i).card

end Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The antipodal correlation assertion of Corollary 1.3, expressed with a
coordinate attaining a bound instead of a finite minimum. On a nonempty ground
type this is exactly `Cov(f,g) ≥ (1/4) min_i Inf_i[f]`. This is a proposition,
not an assumption introduced into the logical environment. -/
def AntipodalCorrelationBound (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ f g : Finset ι → ℝ, IsBoolean f → Monotone f → IsBoolean g → Monotone g →
    dual g = g → ∃ i : ι, influence f i ≤ 4 * covariance f g

/-- Theorem 1.1 deduced from Corollary 1.3, exactly as in Section 4. The analytic
correlation theorem is an explicit hypothesis: this declaration does not claim
to prove that analytic assertion. -/
theorem chvatal_of_antipodal_correlation [Nonempty ι]
    (hcorr : AntipodalCorrelationBound ι) {D : Family ι} (hD : D.IsHereditary) :
    D.HasStarProperty := by
  intro A hAD hA
  apply Family.exists_star_bound_of_maximal (D := D) (A := A) ?_ hAD hA
  intro B hB
  obtain ⟨i, hi⟩ := hcorr (fun x => 1 - D.indicator x) B.indicator
    (Family.isBoolean_one_sub_indicator D) hD.monotone_one_sub_indicator
    (Family.isBoolean_indicator B) hB.isIncreasing.monotone_indicator
    hB.isAntipodal.dual_indicator
  exact ⟨i, (Family.influence_le_four_covariance_iff hD hB.isAntipodal i).mp hi⟩

end Chvatal

end
end

/-! ### Upstream module `Chvatal/Bessel.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvátal formalization contributors
-/

/-!
# Normalized finite-dimensional Hilbert spaces

Theorem 2.1 uses the uniform probability inner product, rather than the counting
inner product on Euclidean space. This file transfers mathlib's Bessel inequality
and Gram–Schmidt theorem through the explicit normalization by `√|Ω|`.
-/

namespace Chvatal

noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- The uniform probability inner product in Section 2, generalized to any nonempty
finite sample space. -/
def uniformInner (f g : Ω → ℝ) : ℝ := (∑ x, f x * g x) / Fintype.card Ω

/-- The normalization which identifies the paper's probability inner product with
mathlib's Euclidean inner product. -/
noncomputable def uniformEuclidean : (Ω → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ Ω :=
  (LinearEquiv.smulOfNeZero ℝ (Ω → ℝ) (Real.sqrt (Fintype.card Ω))⁻¹
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast Fintype.card_pos)))).trans
      (WithLp.linearEquiv 2 ℝ (Ω → ℝ)).symm

/-- Coordinate formula for the normalization used in Theorem 2.1. -/
@[simp] theorem uniformEuclidean_apply (f : Ω → ℝ) (x : Ω) :
    uniformEuclidean f x = (Real.sqrt (Fintype.card Ω))⁻¹ * f x := rfl

/-- The normalization preserves exactly the probability inner product of Section 2. -/
theorem inner_uniformEuclidean (f g : Ω → ℝ) :
    inner ℝ (uniformEuclidean f) (uniformEuclidean g) = uniformInner f g := by
  rw [PiLp.inner_apply, uniformInner, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Real.inner_apply, uniformEuclidean_apply]
  have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hs := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (Fintype.card Ω) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  field_simp
  rw [hs]
  ring

/-- Orthonormality with respect to uniform probability, as in Theorem 2.1 and
Corollary 3.2. The index type may be empty. -/
def UniformOrthonormal {κ : Type*} (u : κ → Ω → ℝ) : Prop := by
  classical
  exact ∀ i j, uniformInner (u i) (u j) = if i = j then 1 else 0

/-- Uniform orthonormality is ordinary orthonormality after normalization. -/
theorem uniformOrthonormal_iff {κ : Type*} (u : κ → Ω → ℝ) :
    UniformOrthonormal u ↔ Orthonormal ℝ (fun i => uniformEuclidean (u i)) := by
  classical
  rw [orthonormal_iff_ite]
  simp only [UniformOrthonormal, inner_uniformEuclidean]

/-- Theorem 2.1 (Bessel's inequality), with the paper's normalized inner product. -/
theorem bessel_inequality {κ : Type*} [Fintype κ] (u : κ → Ω → ℝ)
    (hu : UniformOrthonormal u) (h : Ω → ℝ) :
    ∑ i, (uniformInner (u i) h) ^ 2 ≤ uniformInner h h := by
  classical
  have hB := ((uniformOrthonormal_iff u).mp hu).sum_inner_products_le
    (s := Finset.univ) (uniformEuclidean h)
  simpa only [inner_uniformEuclidean, ← real_inner_self_eq_norm_sq,
    inner_uniformEuclidean, Real.norm_eq_abs, sq_abs] using hB

/-- The linear algebra step in Corollary 3.2: a finite independent family contained
in a subspace can be orthonormalized inside that same subspace. Thus simultaneous
physical and Fourier support restrictions, which define subspaces, are preserved. -/
theorem exists_uniformOrthonormal_in_submodule {κ : Type*} [Finite κ]
    (W : Submodule ℝ (Ω → ℝ)) (f : κ → Ω → ℝ)
    (hli : LinearIndependent ℝ f) (hf : ∀ i, f i ∈ W) :
    ∃ u : κ → Ω → ℝ, UniformOrthonormal u ∧ ∀ i, u i ∈ W := by
  classical
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let v : Fin (Fintype.card κ) → EuclideanSpace ℝ Ω :=
    fun i => uniformEuclidean (f (e.symm i))
  have hv : LinearIndependent ℝ v :=
    (hli.comp e.symm e.symm.injective).map'
      uniformEuclidean.toLinearMap (LinearMap.ker_eq_bot.mpr uniformEuclidean.injective)
  let w := InnerProductSpace.gramSchmidtNormed ℝ v
  have hw : Orthonormal ℝ w := InnerProductSpace.gramSchmidtNormed_orthonormal hv
  let L := W.map uniformEuclidean.toLinearMap
  have hspan : Submodule.span ℝ (Set.range v) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_map.mpr ⟨f (e.symm i), hf _, rfl⟩
  have hwmem (i) : w i ∈ L := by
    apply hspan
    rw [← InnerProductSpace.span_gramSchmidt ℝ v,
      ← InnerProductSpace.span_gramSchmidtNormed_range]
    exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨fun i => uniformEuclidean.symm (w (e i)), ?_, ?_⟩
  · rw [uniformOrthonormal_iff]
    simpa only [LinearEquiv.apply_symm_apply, Function.comp_def] using hw.comp e e.injective
  · intro i
    obtain ⟨g, hg, hgeq⟩ := Submodule.mem_map.mp (hwmem (e i))
    change uniformEuclidean.symm (w (e i)) ∈ W
    rw [← hgeq]
    simpa using hg

end

end Chvatal

end

/-! ### Upstream module `Chvatal/Auxiliary.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvátal formalization contributors
-/

/-!
# Auxiliary monomials

The Boolean monomials in Section 3.1 of the paper are represented as indicators
of principal upper sets. This file proves their exact Fourier expansion (9),
all four assertions of Lemma 3.1, and the orthonormal auxiliary families of
Corollary 3.2. The independence proof uses subset induction and needs no
arbitrary ordering of the monomials.
-/

namespace Chvatal

open scoped symmDiff

variable {ι : Type*} [DecidableEq ι]

/-- The Boolean monomial `M_S` of Section 3.1, equal to `1` exactly on supersets of `S`. -/
def monomial (S x : Finset ι) : ℝ := if S ⊆ x then 1 else 0

/-- Each monomial is one at its own index, the diagonal entry in the triangular
independence argument of Lemma 3.1(iii). -/
@[simp] theorem monomial_self (S : Finset ι) : monomial S S = 1 := by
  simp [monomial]

variable [Fintype ι]

/-- Evaluating a zero linear combination at successive subsets forces every
coefficient to vanish. This is the triangular argument in Lemma 3.1(iii). -/
theorem monomial_coefficients_eq_zero (c : Finset ι → ℝ)
    (h : ∑ S, c S • monomial S = 0) : ∀ S, c S = 0 := by
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  have heval := congrFun h S
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsum : ∑ T : Finset ι, c T * monomial T S = c S := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hTS
        by_cases hsub : T ⊆ S
        · rw [ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTS⟩)]
          simp
        · simp [monomial, hsub]
      · simp
  exact hsum.symm.trans heval

omit [Fintype ι] in
/-- Lemma 3.1(iii): the entire Boolean monomial family is linearly independent.
Consequently every family obtained by restricting the index set is independent. -/
theorem linearIndependent_monomial [Finite ι] :
    LinearIndependent ℝ (monomial (ι := ι)) := by
  let _ := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  exact monomial_coefficients_eq_zero

omit [Fintype ι] in
/-- A monomial is unchanged when a coordinate outside its index is toggled.
This gives its Fourier support in the discussion preceding Lemma 3.1. -/
theorem monomial_toggle {S : Finset ι} {i : ι} (hi : i ∉ S) (x : Finset ι) :
    monomial S (x ∆ {i}) = monomial S x := by
  have hsub : S ⊆ x ∆ {i} ↔ S ⊆ x := by
    constructor <;> intro h j hj
    · have hji : j ≠ i := fun heq => hi (heq ▸ hj)
      simpa [Finset.mem_symmDiff, hji] using h hj
    · have hji : j ≠ i := fun heq => hi (heq ▸ hj)
      simpa [Finset.mem_symmDiff, hji] using h hj
  simp [monomial, hsub]

/-- The Fourier support inclusion for monomials preceding Lemma 3.1:
only subsets of the monomial's index can have a nonzero coefficient. -/
theorem fourier_monomial_eq_zero {S T : Finset ι} (hTS : ¬T ⊆ S) :
    fourier (monomial S) T = 0 := by
  obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hTS
  exact fourier_eq_zero_of_invariant _ hiT (monomial_toggle hiS)

/-- Multiplication by the full Walsh character, used to construct the second
auxiliary family in Lemma 3.1. It is a linear involution. -/
noncomputable def fullWalshMultiplier : (Finset ι → ℝ) ≃ₗ[ℝ] (Finset ι → ℝ) where
  toFun f x := f x * walsh Finset.univ x
  invFun f x := f x * walsh Finset.univ x
  left_inv f := by
    funext x
    change (f x * walsh Finset.univ x) * walsh Finset.univ x = f x
    rw [mul_assoc, ← pow_two, walsh_sq, mul_one]
  right_inv f := by
    funext x
    change (f x * walsh Finset.univ x) * walsh Finset.univ x = f x
    rw [mul_assoc, ← pow_two, walsh_sq, mul_one]
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The functions `χ_[n] M_S` in the second auxiliary family of Lemma 3.1. -/
noncomputable def twistedMonomial (S : Finset ι) : Finset ι → ℝ :=
  fullWalshMultiplier (monomial S)

/-- Coordinate description of the twisted monomials of Lemma 3.1. -/
@[simp] theorem twistedMonomial_apply (S x : Finset ι) :
    twistedMonomial S x = monomial S x * walsh Finset.univ x := rfl

/-- Lemma 3.1(iii) for the second family: the full character is an invertible
multiplier, so independence of the monomials is preserved. -/
theorem linearIndependent_twistedMonomial :
    LinearIndependent ℝ (twistedMonomial (ι := ι)) :=
  linearIndependent_monomial.map' fullWalshMultiplier.toLinearMap
    (LinearMap.ker_eq_bot.mpr fullWalshMultiplier.injective)

/-- Fourier support of the second family in Lemma 3.1: a nonzero coefficient
must contain the complement of the monomial's index. -/
theorem fourier_twistedMonomial_eq_zero {S T : Finset ι} (hST : ¬Sᶜ ⊆ T) :
    fourier (twistedMonomial S) T = 0 := by
  have hTS : ¬Tᶜ ⊆ S := by
    intro h
    exact hST (by simpa using compl_le_compl h)
  change fourier (fun x => monomial S x * walsh Finset.univ x) T = 0
  rw [fourier_mul_walsh]
  have hcomp : T ∆ Finset.univ = Tᶜ := by
    ext i
    simp [Finset.mem_symmDiff]
  rw [hcomp]
  exact fourier_monomial_eq_zero hTS

omit [Fintype ι] in
/-- Lemma 3.1(i), physical support: increasing families contain the entire
support of every monomial indexed by one of their members. -/
theorem monomial_eq_zero_of_not_mem {F : Family ι} (hF : F.IsIncreasing)
    {S : Finset ι} (hS : S ∈ F) {x : Finset ι} (hx : x ∉ F) :
    monomial S x = 0 := by
  have hsub : ¬S ⊆ x := fun h => hx (hF h hS)
  simp [monomial, hsub]

/-- Lemma 3.1(i), Fourier support: a monomial whose index lies outside an
increasing family has zero Fourier coefficients on that family. -/
theorem fourier_monomial_eq_zero_of_mem {G : Family ι} (hG : G.IsIncreasing)
    {S T : Finset ι} (hS : S ∉ G) (hT : T ∈ G) :
    fourier (monomial S) T = 0 :=
  fourier_monomial_eq_zero (fun hTS => hS (hG hTS hT))

/-- Lemma 3.1(ii), physical support of the twisted monomials. -/
theorem twistedMonomial_eq_zero_of_not_mem {F : Family ι} (hF : F.IsIncreasing)
    {S : Finset ι} (hS : S ∈ F) {x : Finset ι} (hx : x ∉ F) :
    twistedMonomial S x = 0 := by
  simp [monomial_eq_zero_of_not_mem hF hS hx]

/-- Lemma 3.1(ii), Fourier support of the twisted monomials: when the complement
of the index belongs to an increasing family, all coefficients outside it vanish. -/
theorem fourier_twistedMonomial_eq_zero_of_not_mem {G : Family ι}
    (hG : G.IsIncreasing) {S T : Finset ι} (hS : Sᶜ ∈ G) (hT : T ∉ G) :
    fourier (twistedMonomial S) T = 0 :=
  fourier_twistedMonomial_eq_zero (fun hST => hT (hG hST hS))

/-- Scalar linearity of the Fourier transform, used when preserving support
under the Gram–Schmidt process in Corollary 3.2. -/
theorem fourier_smul_function (c : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :
    fourier (c • f) S = c * fourier f S := by
  simp only [fourier, Pi.smul_apply, smul_eq_mul, mul_assoc, cubeMean_mul_left]

/-- The functions satisfying both support restrictions of Corollary 3.2 form a
linear subspace: physical support lies in `F`, and Fourier support lies in `K`. -/
def supportSubspace (F K : Family ι) : Submodule ℝ (Finset ι → ℝ) where
  carrier := {f | (∀ x, x ∉ F → f x = 0) ∧ (∀ S, S ∉ K → fourier f S = 0)}
  zero_mem' := by
    constructor
    · intro x _; rfl
    · intro S _; simp [fourier, cubeMean]
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x hx; simp [hf.1 x hx, hg.1 x hx]
    · intro S hS
      change fourier (fun x => f x + g x) S = 0
      rw [fourier_add, hf.2 S hS, hg.2 S hS, add_zero]
  smul_mem' := by
    intro c f hf
    constructor
    · intro x hx; simp [hf.1 x hx]
    · intro S hS; rw [fourier_smul_function, hf.2 S hS, mul_zero]

omit [DecidableEq ι] in
/-- The probability inner product of Theorem 2.1 is the cube expectation used in
all Fourier identities in Section 2. -/
theorem uniformInner_eq_cubeMean (f g : Finset ι → ℝ) :
    uniformInner f g = cubeMean (fun x => f x * g x) := rfl

/-- Lemma 3.1(iv): disjoint Fourier supports imply orthogonality by Parseval. -/
theorem uniformInner_eq_zero_of_fourier_support (G : Family ι)
    {f g : Finset ι → ℝ} (hf : ∀ S, S ∈ G → fourier f S = 0)
    (hg : ∀ S, S ∉ G → fourier g S = 0) : uniformInner f g = 0 := by
  rw [uniformInner_eq_cubeMean, parseval_inner]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hS : S ∈ G
  · rw [hf S hS, zero_mul]
  · rw [hg S hS, mul_zero]

omit [DecidableEq ι] in
/-- Symmetry of the real probability inner product, used for the two mixed
orders in the combined orthonormal family of Corollary 3.2. -/
theorem uniformInner_comm (f g : Finset ι → ℝ) : uniformInner f g = uniformInner g f := by
  simp only [uniformInner, mul_comm]

/-- Corollary 3.2: orthonormal auxiliary families with the paper's exact index
sets and both required support conditions. The sum type joins the two families
into a single orthonormal system, including when either index set is empty. -/
theorem auxiliary_orthonormal_system (F G : Family ι)
    (hF : F.IsIncreasing) (hG : G.IsIncreasing) :
    ∃ (u : ↥(F \ G) → Finset ι → ℝ) (v : ↥(F \ G.dual) → Finset ι → ℝ),
      UniformOrthonormal (Sum.elim u v) ∧
      (∀ i, u i ∈ supportSubspace F Gᶜ) ∧
      (∀ i, v i ∈ supportSubspace F G) := by
  classical
  have hmono : ∀ i : ↥(F \ G), monomial i.1 ∈ supportSubspace F Gᶜ := by
    intro i
    constructor
    · intro x hx
      exact monomial_eq_zero_of_not_mem hF (Finset.mem_sdiff.mp i.2).1 hx
    · intro S hS
      exact fourier_monomial_eq_zero_of_mem hG (Finset.mem_sdiff.mp i.2).2
        (by simpa using hS)
  have htwist : ∀ i : ↥(F \ G.dual), twistedMonomial i.1 ∈ supportSubspace F G := by
    intro i
    constructor
    · intro x hx
      exact twistedMonomial_eq_zero_of_not_mem hF (Finset.mem_sdiff.mp i.2).1 hx
    · intro S hS
      apply fourier_twistedMonomial_eq_zero_of_not_mem hG _ hS
      simpa only [Family.mem_dual, not_not] using (Finset.mem_sdiff.mp i.2).2
  obtain ⟨u, hu, humem⟩ := exists_uniformOrthonormal_in_submodule
    (supportSubspace F Gᶜ) (fun i : ↥(F \ G) => monomial i.1)
      (linearIndependent_monomial.comp Subtype.val Subtype.val_injective) hmono
  obtain ⟨v, hv, hvmem⟩ := exists_uniformOrthonormal_in_submodule
    (supportSubspace F G) (fun i : ↥(F \ G.dual) => twistedMonomial i.1)
      (linearIndependent_twistedMonomial.comp Subtype.val Subtype.val_injective) htwist
  have huv (i j) : uniformInner (u i) (v j) = 0 := by
    apply uniformInner_eq_zero_of_fourier_support G
    · intro S hS
      exact (humem i).2 S (by simpa using hS)
    · exact (hvmem j).2
  refine ⟨u, v, ?_, humem, hvmem⟩
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases hij : i = j <;> simpa [hij] using hu i j
    | inr j => simpa using huv i j
  | inr i =>
    cases j with
    | inl j => simpa [uniformInner_comm] using huv j i
    | inr j =>
      by_cases hij : i = j <;> simpa [hij] using hv i j

end Chvatal

end

/-! ### Upstream module `Chvatal/Kernel.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvátal formalization contributors
-/

/-!
# The auxiliary kernel and Bessel lower bound

This file proves the kernel calculation (8) and the lower bound (14) in the proof
of Theorem 1.4. All sums are finite and the normalization is made explicit.
-/

open scoped BigOperators symmDiff

noncomputable section

namespace Chvatal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The function `H_y` from Section 3.1, with a general spectral multiplier `q`.
The paper takes `q = g - t`. -/
def auxiliaryKernel (F : Family ι) (q : Finset ι → ℝ) (y x : Finset ι) : ℝ :=
  if x ∈ F then (Fintype.card (Finset ι) : ℝ) * fourier q (x ∆ y) else 0

/-- The convolution calculation preceding equation (8), before imposing the
physical support condition on the auxiliary function. -/
theorem sum_mul_fourier_translate (h q : Finset ι → ℝ) (y : Finset ι) :
    (∑ x, h x * fourier q (x ∆ y)) =
      ∑ S, q S * fourier h S * walsh S y := by
  simp only [fourier, cubeMean, mul_div_assoc, Finset.mul_sum, Finset.sum_div,
    Finset.sum_mul, walsh_symmDiff_left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro x _
  rw [walsh_comm x S, walsh_comm y S]
  ring

/-- The physical support restriction cancels the indicator and the normalization
in the inner product with `H_y`, as in the first line preceding equation (8). -/
theorem auxiliaryKernel_inner_sum (F : Family ι) (q h : Finset ι → ℝ)
    (y : Finset ι) (hh : ∀ x, x ∉ F → h x = 0) :
    uniformInner h (auxiliaryKernel F q y) = ∑ x, h x * fourier q (x ∆ y) := by
  have heq (x : Finset ι) :
      h x * auxiliaryKernel F q y x =
        (Fintype.card (Finset ι) : ℝ) * (h x * fourier q (x ∆ y)) := by
    by_cases hx : x ∈ F
    · simp only [auxiliaryKernel, if_pos hx]; ring
    · simp [auxiliaryKernel, hx, hh x hx]
  simp only [uniformInner, heq, ← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ (ne_of_gt (cube_card_pos (ι := ι)))

/-- The spectral form of the inner product calculation in Section 3.1. -/
theorem auxiliaryKernel_inner_fourier (F : Family ι) (q h : Finset ι → ℝ)
    (y : Finset ι) (hh : ∀ x, x ∉ F → h x = 0) :
    uniformInner h (auxiliaryKernel F q y) =
      ∑ S, q S * fourier h S * walsh S y := by
  rw [auxiliaryKernel_inner_sum F q h y hh, sum_mul_fourier_translate]

/-- Equation (8) in its general form: a constant spectral multiplier on the
Fourier support of `h` makes `h` an eigenfunction of the kernel. -/
theorem auxiliaryKernel_inner_eigenvalue (F : Family ι) (q h : Finset ι → ℝ)
    (y : Finset ι) (hh : ∀ x, x ∉ F → h x = 0) (c : ℝ)
    (hc : ∀ S, q S * fourier h S = c * fourier h S) :
    uniformInner h (auxiliaryKernel F q y) = c * h y := by
  rw [auxiliaryKernel_inner_fourier F q h y hh]
  simp_rw [hc, mul_assoc]
  rw [← Finset.mul_sum, fourier_inversion]

/-- Equation (8), first case: Fourier support outside `G` gives eigenvalue `-t`. -/
theorem auxiliaryKernel_inner_outside (F G : Family ι) (h : Finset ι → ℝ)
    (y : Finset ι) (t : ℝ) (hh : h ∈ supportSubspace F Gᶜ) :
    uniformInner h (auxiliaryKernel F (fun S => G.indicator S - t) y) = -t * h y := by
  apply auxiliaryKernel_inner_eigenvalue F _ h y hh.1 (-t)
  intro S
  by_cases hS : S ∈ G
  · rw [hh.2 S (by simpa using hS), mul_zero, mul_zero]
  · simp [Family.indicator, hS]

/-- Equation (8), second case: Fourier support inside `G` gives eigenvalue `1-t`. -/
theorem auxiliaryKernel_inner_inside (F G : Family ι) (h : Finset ι → ℝ)
    (y : Finset ι) (t : ℝ) (hh : h ∈ supportSubspace F G) :
    uniformInner h (auxiliaryKernel F (fun S => G.indicator S - t) y) =
      (1 - t) * h y := by
  apply auxiliaryKernel_inner_eigenvalue F _ h y hh.1 (1 - t)
  intro S
  by_cases hS : S ∈ G
  · simp [Family.indicator, hS]
  · rw [hh.2 S hS, mul_zero, mul_zero]

/-- Equation (7), pointwise norm calculation for the auxiliary kernel. -/
theorem auxiliaryKernel_norm_sq (F : Family ι) (q : Finset ι → ℝ) (y : Finset ι) :
    uniformInner (auxiliaryKernel F q y) (auxiliaryKernel F q y) =
      (Fintype.card (Finset ι) : ℝ) * ∑ x ∈ F, (fourier q (x ∆ y)) ^ 2 := by
  have heq (x : Finset ι) :
      auxiliaryKernel F q y x * auxiliaryKernel F q y x =
        (Fintype.card (Finset ι) : ℝ) ^ 2 *
          (if x ∈ F then (fourier q (x ∆ y)) ^ 2 else 0) := by
    by_cases hx : x ∈ F <;> simp [auxiliaryKernel, hx]
    ring
  simp only [uniformInner, heq, ← Finset.mul_sum]
  simp only [Finset.sum_ite_mem, Finset.univ_inter]
  rw [pow_two, mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt (cube_card_pos (ι := ι)))]

omit [DecidableEq ι] in
/-- A probability-unit function supported on `F` has unnormalized squared sum
`2^n` on `F`, as used immediately before equation (14). -/
theorem sum_sq_of_supported_unit (F : Family ι) (h : Finset ι → ℝ)
    (hh : ∀ x, x ∉ F → h x = 0) (hunit : uniformInner h h = 1) :
    ∑ x ∈ F, h x ^ 2 = (Fintype.card (Finset ι) : ℝ) := by
  have hsum : (∑ x ∈ F, h x ^ 2) = ∑ x, h x ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ F)
    intro x _ hx
    simp [hh x hx]
  rw [hsum]
  simp only [uniformInner, ← pow_two] at hunit
  exact (div_eq_one_iff_eq (ne_of_gt (cube_card_pos (ι := ι)))).mp hunit

/-- Equation (14): Bessel's inequality applied to the two auxiliary families
gives the sharp lower bound on the squared Fourier kernel restricted to `F × F`.
No positivity assumptions on `t` or nonemptiness assumptions on the families
are needed. -/
theorem auxiliaryKernel_bessel_bound (F G : Family ι)
    (hF : F.IsIncreasing) (hG : G.IsIncreasing) (t : ℝ) :
    t ^ 2 * (F \ G).card + (1 - t) ^ 2 * (F \ G.dual).card ≤
      ∑ x ∈ F, ∑ y ∈ F, (fourier (fun S => G.indicator S - t) (x ∆ y)) ^ 2 := by
  classical
  obtain ⟨u, v, huv, humem, hvmem⟩ := auxiliary_orthonormal_system F G hF hG
  have huunit (i) : uniformInner (u i) (u i) = 1 := by
    simpa using huv (Sum.inl i) (Sum.inl i)
  have hvunit (j) : uniformInner (v j) (v j) = 1 := by
    simpa using huv (Sum.inr j) (Sum.inr j)
  have hu_sq (i) : ∑ y ∈ F, u i y ^ 2 = (Fintype.card (Finset ι) : ℝ) :=
    sum_sq_of_supported_unit F _ (humem i).1 (huunit i)
  have hv_sq (j) : ∑ y ∈ F, v j y ^ 2 = (Fintype.card (Finset ι) : ℝ) :=
    sum_sq_of_supported_unit F _ (hvmem j).1 (hvunit j)
  have hpoint (y : Finset ι) :
      t ^ 2 * (∑ i, u i y ^ 2) + (1 - t) ^ 2 * (∑ j, v j y ^ 2) ≤
        (Fintype.card (Finset ι) : ℝ) *
          ∑ x ∈ F, (fourier (fun S => G.indicator S - t) (x ∆ y)) ^ 2 := by
    have hb := bessel_inequality (Sum.elim u v) huv
      (auxiliaryKernel F (fun S => G.indicator S - t) y)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      auxiliaryKernel_inner_outside F G _ y t (humem _),
      auxiliaryKernel_inner_inside F G _ y t (hvmem _),
      mul_pow, neg_sq, ← Finset.mul_sum, auxiliaryKernel_norm_sq] at hb
    exact hb
  have hsum := Finset.sum_le_sum (fun y (_hy : y ∈ F) => hpoint y)
  have hleft :
      (∑ y ∈ F, (t ^ 2 * (∑ i, u i y ^ 2) + (1 - t) ^ 2 * (∑ j, v j y ^ 2))) =
        (Fintype.card (Finset ι) : ℝ) *
          (t ^ 2 * (F \ G).card + (1 - t) ^ 2 * (F \ G.dual).card) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := F), Finset.sum_comm (s := F)]
    simp only [hu_sq, hv_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    ring
  rw [hleft, ← Finset.mul_sum, Finset.sum_comm (s := F)] at hsum
  exact le_of_mul_le_mul_left hsum (cube_card_pos (ι := ι))

end Chvatal

end
end

/-! ### Upstream module `Chvatal/Correlation.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvátal formalization contributors
-/

/-!
# The quadratic correlation inequality

This file follows Section 3.2 of arXiv:2609.19123: spectral flip energy is written
as a boundary sum, a constant is subtracted from the second function, and the
auxiliary orthonormal system bounds the resulting interior sum.
-/

open scoped BigOperators symmDiff

noncomputable section

namespace Chvatal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summing against a family indicator restricts a sum to that family, as in (11). -/
theorem sum_indicator_mul (F : Family ι) (h : Finset ι → ℝ) :
    (∑ x, F.indicator x * h x) = ∑ x ∈ F, h x := by
  simp [Family.indicator, ite_mul]

/-- Summing a symmetric kernel against the squared change of an indicator counts
each boundary pair twice. This is the Boolean step in equation (11). -/
theorem indicator_boundary_sum (F : Family ι) (k : Finset ι → Finset ι → ℝ)
    (hk : ∀ x y, k x y = k y x) :
    (∑ x, ∑ y, (F.indicator x - F.indicator y) ^ 2 * k x y) =
      2 * ∑ x ∈ F, ∑ y ∈ Fᶜ, k x y := by
  have hpoint (x y : Finset ι) :
      (F.indicator x - F.indicator y) ^ 2 * k x y =
        F.indicator x * Fᶜ.indicator y * k x y +
          F.indicator y * Fᶜ.indicator x * k y x := by
    rw [hk y x]
    by_cases hx : x ∈ F <;> by_cases hy : y ∈ F <;>
      simp [Family.indicator, hx, hy]
  have hcross : (∑ x, ∑ y, F.indicator x * Fᶜ.indicator y * k x y) =
      ∑ x ∈ F, ∑ y ∈ Fᶜ, k x y := by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_indicator_mul]
  have hcross' : (∑ x, ∑ y, F.indicator y * Fᶜ.indicator x * k y x) =
      ∑ x ∈ F, ∑ y ∈ Fᶜ, k x y := by
    rw [Finset.sum_comm]
    exact hcross
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [hcross, hcross']
  ring

/-- Equation (11), its first equality: the odd-intersection spectral sum is one
half of the Fourier-weighted flip energy. -/
theorem two_spectral_eq_weighted_flip (f g : Finset ι → ℝ) :
    2 * (∑ T, ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Odd (S ∩ T).card),
      fourier f S ^ 2 * fourier g T ^ 2) =
      (1 / 2 : ℝ) * ∑ T, fourier g T ^ 2 *
        cubeMean (fun x => (f x - f (x ∆ T)) ^ 2) := by
  simp_rw [flip_energy_odd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr rfl
  intro S hS
  ring

/-- Equation (11), the boundary formula for a family indicator. -/
theorem two_spectral_eq_boundary (F : Family ι) (g : Finset ι → ℝ) :
    2 * (∑ T, ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Odd (S ∩ T).card),
      fourier F.indicator S ^ 2 * fourier g T ^ 2) =
      (∑ x ∈ F, ∑ y ∈ Fᶜ, fourier g (x ∆ y) ^ 2) /
        Fintype.card (Finset ι) := by
  rw [two_spectral_eq_weighted_flip, weighted_flip_energy, cubeMean,
    indicator_boundary_sum F (fun x y => fourier g (x ∆ y) ^ 2)
      (fun x y => by rw [symmDiff_comm])]
  ring

/-- Equation (12): the Fourier kernel across a family boundary is unchanged
when a constant is subtracted from the function. -/
theorem boundary_sub_const (F : Family ι) (g : Finset ι → ℝ) (t : ℝ) :
    (∑ x ∈ F, ∑ y ∈ Fᶜ, fourier g (x ∆ y) ^ 2) =
      ∑ x ∈ F, ∑ y ∈ Fᶜ, fourier (fun z => g z - t) (x ∆ y) ^ 2 := by
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  have hne : x ∆ y ≠ ∅ := by
    intro h
    have hxy : x = y := (show x ∆ y = ∅ ↔ x = y from symmDiff_eq_bot).mp h
    subst y
    exact (Finset.mem_compl.mp hy) hx
  rw [fourier_sub, fourier_const, if_neg hne, sub_zero]

/-- Reindexing the squared Fourier kernel gives the Parseval norm, the first
step in equation (13). -/
theorem sum_fourier_kernel_sq (g : Finset ι → ℝ) (x : Finset ι) :
    (∑ y, fourier g (x ∆ y) ^ 2) = cubeMean (fun z => g z ^ 2) := by
  rw [parseval]
  exact (show Function.Involutive (fun y : Finset ι => x ∆ y) from
    fun y => symmDiff_symmDiff_cancel_left x y).bijective.sum_comp
      (fun y => fourier g y ^ 2)

/-- Equation (13): boundary energy equals total energy minus interior energy. -/
theorem boundary_eq_total_sub_interior (F : Family ι) (g : Finset ι → ℝ) :
    (∑ x ∈ F, ∑ y ∈ Fᶜ, fourier g (x ∆ y) ^ 2) =
      F.card * cubeMean (fun z => g z ^ 2) -
        ∑ x ∈ F, ∑ y ∈ F, fourier g (x ∆ y) ^ 2 := by
  have hsplit (x : Finset ι) :
      (∑ y ∈ Fᶜ, fourier g (x ∆ y) ^ 2) +
        (∑ y ∈ F, fourier g (x ∆ y) ^ 2) = cubeMean (fun z => g z ^ 2) := by
    rw [Finset.sum_compl_add_sum, sum_fourier_kernel_sq]
  have h := congrArg (fun h : Finset ι → ℝ => ∑ x ∈ F, h x) (funext hsplit)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
  linarith

omit [DecidableEq ι] in
/-- A shifted Boolean function's squared norm, used after equation (14). -/
theorem boolean_sub_const_norm {g : Finset ι → ℝ} (hg : IsBoolean g) (t : ℝ) :
    cubeMean (fun z => (g z - t) ^ 2) =
      (1 - t) ^ 2 * cubeMean g + t ^ 2 * (1 - cubeMean g) := by
  have hp (z : Finset ι) : (g z - t) ^ 2 =
      (1 - t) ^ 2 * g z + t ^ 2 * (1 - g z) := by
    rcases hg z with hz | hz <;> rw [hz] <;> ring
  simp_rw [hp]
  rw [cubeMean_add, cubeMean_mul_left, cubeMean_mul_left, cubeMean_sub, cubeMean_const]

/-- The density of a family difference is the difference of the corresponding
indicator means, used to convert equation (14) into covariance. -/
theorem card_sdiff_div_cube (F G : Family ι) :
    ((F \ G).card : ℝ) / Fintype.card (Finset ι) =
      cubeMean F.indicator - cubeMean (fun x => F.indicator x * G.indicator x) := by
  rw [← Family.indicator_inter, Family.cubeMean_indicator, Family.cubeMean_indicator,
    ← sub_div]
  congr 1
  have h : ((F \ G).card : ℝ) + (F ∩ G).card = F.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter F G
  linarith

/-- The final algebra in Section 3.2: the total shifted norm minus the two
auxiliary-family dimensions equals a quadratic combination of covariances. -/
theorem shifted_dimension_covariance (F G : Family ι) (t : ℝ) :
    (F.card * cubeMean (fun z => (G.indicator z - t) ^ 2) -
      (t ^ 2 * (F \ G).card + (1 - t) ^ 2 * (F \ G.dual).card)) /
        Fintype.card (Finset ι) =
      t ^ 2 * covariance F.indicator G.indicator +
        (1 - t) ^ 2 * covariance F.indicator (dual G.indicator) := by
  rw [boolean_sub_const_norm (Family.isBoolean_indicator G)]
  simp only [sub_div, add_div]
  simp_rw [mul_div_assoc]
  rw [card_sdiff_div_cube, card_sdiff_div_cube, Family.indicator_dual]
  have he (a : ℝ) : (F.card : ℝ) * (a / Fintype.card (Finset ι)) =
      cubeMean F.indicator * a := by
    rw [Family.cubeMean_indicator]
    ring
  rw [he]
  unfold covariance
  rw [cubeMean_dual]
  ring

/-- The last step of Section 3.2, isolating how the interior-kernel estimate (14)
combines with the boundary identities (11)–(13). -/
theorem two_spectral_le_of_interior_bound (F G : Family ι) (t : ℝ)
    (hinterior : t ^ 2 * (F \ G).card + (1 - t) ^ 2 * (F \ G.dual).card ≤
      ∑ x ∈ F, ∑ y ∈ F, fourier (fun z => G.indicator z - t) (x ∆ y) ^ 2) :
    2 * (∑ T, ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Odd (S ∩ T).card),
      fourier F.indicator S ^ 2 * fourier G.indicator T ^ 2) ≤
      t ^ 2 * covariance F.indicator G.indicator +
        (1 - t) ^ 2 * covariance F.indicator (dual G.indicator) := by
  rw [two_spectral_eq_boundary, boundary_sub_const F G.indicator t,
    boundary_eq_total_sub_interior, ← shifted_dimension_covariance]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinterior _)
    (le_of_lt (cube_card_pos (ι := ι)))

/-- Theorem 1.4, equation (3): for every real `t`, twice the odd-intersection
Fourier energy is bounded by the indicated quadratic combination of covariances.
The proof includes empty supports and an empty coordinate type. -/
theorem two_spectral_le_quadratic_covariance {f g : Finset ι → ℝ}
    (hf : IsBoolean f) (hmf : Monotone f) (hg : IsBoolean g) (hmg : Monotone g)
    (t : ℝ) :
    2 * (∑ T, ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Odd (S ∩ T).card),
      fourier f S ^ 2 * fourier g T ^ 2) ≤
      t ^ 2 * covariance f g + (1 - t) ^ 2 * covariance f (dual g) := by
  have h := two_spectral_le_of_interior_bound (Family.oneSupport f) (Family.oneSupport g) t
    (auxiliaryKernel_bessel_bound (Family.oneSupport f) (Family.oneSupport g)
      (Family.isIncreasing_oneSupport hf hmf) (Family.isIncreasing_oneSupport hg hmg) t)
  simpa only [Family.indicator_oneSupport hf, Family.indicator_oneSupport hg] using h

end Chvatal

end
end

/-! ### Upstream module `Chvatal/Optimization.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvatal formalization contributors
-/

/-!
# The one-variable optimization in Section 3.3

These elementary real inequalities isolate the optimization used to deduce Theorem 1.2
from Theorem 1.4 of Chang–Liu–Liu, arXiv:2609.19123v1. Real division in Lean assigns
`0 / 0 = 0`, agreeing with the convention in the footnote to Theorem 1.2.
-/

namespace Chvatal

/-- Section 3.3: completing the square in the parameter of Theorem 1.4. -/
theorem quadratic_covariance_identity (a b t : ℝ) (hab : a + b ≠ 0) :
    t ^ 2 * a + (1 - t) ^ 2 * b =
      a * b / (a + b) + (a + b) * (t - b / (a + b)) ^ 2 := by
  field_simp
  ring

/-- Section 3.3: the optimal parameter is `b / (a + b)` when the denominator is nonzero. -/
theorem quadratic_covariance_minimizer (a b : ℝ) (hab : a + b ≠ 0) :
    (b / (a + b)) ^ 2 * a + (1 - b / (a + b)) ^ 2 * b = a * b / (a + b) := by
  rw [quadratic_covariance_identity a b _ hab]
  ring

/-- Section 3.3: optimize the bound for every parameter, including the zero-denominator case.

In the application, `a` and `b` are the two covariances and `c` is twice the sum over
pairs of Fourier indices with odd intersection in Theorem 1.4. -/
theorem le_harmonic_half_of_quadratic_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, c ≤ t ^ 2 * a + (1 - t) ^ 2 * b) :
    c ≤ a * b / (a + b) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simpa [ha0, hb0] using h 0
  · simpa [quadratic_covariance_minimizer a b hab] using h (b / (a + b))

/-- The algebraic last step of Theorem 1.2: combine (16) with the optimized Theorem 1.4. -/
theorem le_harmonic_of_spectral_bound {a b c w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : w ≤ 2 * c) (h : ∀ t : ℝ, c ≤ t ^ 2 * a + (1 - t) ^ 2 * b) :
    w ≤ 2 * a * b / (a + b) := by
  have hc := le_harmonic_half_of_quadratic_bound ha hb h
  calc
    w ≤ 2 * c := hw
    _ ≤ 2 * (a * b / (a + b)) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = 2 * a * b / (a + b) := by ring

/-- Corollary 1.3: the harmonic mean of two equal nonnegative covariances is that covariance. -/
theorem harmonic_self (a : ℝ) : 2 * a * a / (a + a) = a := by
  by_cases ha : a = 0
  · simp [ha]
  · field_simp
    ring

end Chvatal

end

/-! ### Upstream module `Chvatal/Spectral.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvatal formalization contributors
-/

/-!
# Ordered influence weights in the sharp correlation inequality

This file defines the left-hand side `𝒲(f,g)` of Theorem 1.2 and proves the
comparison (16) from Lemma 3.3. It also records the variance argument in
Corollary 1.3. The parameter optimization is in `Chvatal.Optimization`.
-/

open scoped BigOperators symmDiff

noncomputable section

namespace Chvatal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest influence over a Fourier index, as in Theorem 1.2.
The empty index is assigned zero so that sums can run over the entire cube. -/
def maxInfluence (f : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  if h : S.Nonempty then S.sup' h (influence f) else 0

/-- The empty Fourier index makes no contribution to Theorem 1.2. -/
@[simp] theorem maxInfluence_empty (f : Finset ι → ℝ) : maxInfluence f ∅ = 0 := by
  simp [maxInfluence]

/-- On a nonempty index, the influence weight is the ordinary finite maximum. -/
theorem maxInfluence_of_nonempty (f : Finset ι → ℝ) {S : Finset ι} (hS : S.Nonempty) :
    maxInfluence f S = S.sup' hS (influence f) := by simp [maxInfluence, hS]

/-- Every coordinate in an index is bounded by its maximum influence. -/
theorem influence_le_maxInfluence (f : Finset ι → ℝ) {S : Finset ι} {i : ι}
    (hi : i ∈ S) : influence f i ≤ maxInfluence f S := by
  rw [maxInfluence_of_nonempty f ⟨i, hi⟩]
  exact Finset.le_sup' (influence f) hi

/-- Lemma 3.3 in its stated maximum-over-coordinates form. -/
theorem maxInfluence_le_flip_energy {f : Finset ι → ℝ} (hf : IsBoolean f)
    (hm : Monotone f) (T : Finset ι) :
    maxInfluence f T ≤ cubeMean (fun x => (f x - f (x ∆ T)) ^ 2) := by
  by_cases hT : T.Nonempty
  · rw [maxInfluence_of_nonempty f hT, Finset.sup'_le_iff]
    intro i hi
    exact influence_le_flip_energy hf hm hi
  · rw [maxInfluence, dif_neg hT]
    exact cubeMean_nonneg fun _ => sq_nonneg _

/-- Lemma 3.3, equation (15): maximum influence is bounded by the odd-intersection
Fourier energy. The formula also holds for the empty index under our zero convention. -/
theorem maxInfluence_le_odd_spectral {f : Finset ι → ℝ} (hf : IsBoolean f)
    (hm : Monotone f) (T : Finset ι) :
    maxInfluence f T ≤ 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Odd (S ∩ T).card),
      fourier f S ^ 2 := by
  rw [← flip_energy_odd]
  exact maxInfluence_le_flip_energy hf hm T

/-- The spectral expression `𝒲(f,g)` in Theorem 1.2 and Section 5.
Its empty-index term vanishes by `maxInfluence_empty`. -/
def spectralWeight (f g : Finset ι → ℝ) : ℝ :=
  ∑ S, fourier g S ^ 2 * maxInfluence f S

/-- The expression `spectralWeight` agrees with the paper's sum over nonempty indices. -/
theorem spectralWeight_eq_sum_nonempty (f g : Finset ι → ℝ) :
    spectralWeight f g = ∑ S ∈ Finset.univ.erase (∅ : Finset ι),
      fourier g S ^ 2 * maxInfluence f S := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Finset ι))
    (fun S => fourier g S ^ 2 * maxInfluence f S) (Finset.mem_univ (∅ : Finset ι))
  simp only [maxInfluence_empty, mul_zero, add_zero] at h
  exact h.symm

/-- Equation (16): multiply Lemma 3.3 by the squared Fourier coefficient and sum. -/
theorem spectralWeight_le_four_spectral {f : Finset ι → ℝ} (hf : IsBoolean f)
    (hm : Monotone f) (g : Finset ι → ℝ) :
    spectralWeight f g ≤ 4 * ∑ T,
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Odd (S ∩ T).card),
        fourier f S ^ 2 * fourier g T ^ 2 := by
  unfold spectralWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  calc
    fourier g T ^ 2 * maxInfluence f T ≤
        fourier g T ^ 2 * (4 * ∑ S ∈ Finset.univ.filter
          (fun S : Finset ι => Odd (S ∩ T).card), fourier f S ^ 2) :=
      mul_le_mul_of_nonneg_left (maxInfluence_le_odd_spectral hf hm T) (sq_nonneg _)
    _ = 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Odd (S ∩ T).card),
        fourier f S ^ 2 * fourier g T ^ 2 := by
      rw [← Finset.sum_mul]
      ring

/-- The Parseval computation in Corollary 1.3: nonconstant Fourier coefficients
of an antipodal Boolean function have total squared mass one quarter. -/
theorem fourier_mass_of_antipodal {g : Finset ι → ℝ} (hb : IsBoolean g)
    (hg : dual g = g) :
    (∑ S ∈ Finset.univ.erase (∅ : Finset ι), fourier g S ^ 2) = 1 / 4 := by
  simpa [covariance_fourier, pow_two] using variance_eq_quarter_of_antipodal hb hg

/-- The lower bound on `𝒲(f,g)` used in Corollary 1.3. Any common lower bound
on the coordinate influences is weighted by the variance `1/4`. -/
theorem quarter_le_spectralWeight {f g : Finset ι → ℝ} {m : ℝ}
    (hb : IsBoolean g) (hg : dual g = g) (hm : ∀ i, m ≤ influence f i) :
    m / 4 ≤ spectralWeight f g := by
  calc
    m / 4 = (∑ S ∈ Finset.univ.erase (∅ : Finset ι), fourier g S ^ 2) * m := by
      rw [fourier_mass_of_antipodal hb hg]
      ring
    _ = ∑ S ∈ Finset.univ.erase (∅ : Finset ι), fourier g S ^ 2 * m :=
      Finset.sum_mul _ _ _
    _ ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset ι),
        fourier g S ^ 2 * maxInfluence f S := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
      exact mul_le_mul_of_nonneg_left ((hm i).trans (influence_le_maxInfluence f hi))
        (sq_nonneg _)
    _ = spectralWeight f g := (spectralWeight_eq_sum_nonempty f g).symm

end Chvatal

end
end

/-! ### Upstream module `Chvatal/Main.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvatal formalization contributors
-/

/-!
# Chvátal's conjecture and the sharp correlation inequality

The main results of Chang–Liu–Liu, arXiv:2609.19123v1:

* `sharp_correlation`: Theorem 1.2, the sharp harmonic-mean bound.
* `antipodal_correlation`: Corollary 1.3, the minimum-influence bound.
* `chvatal`: Theorem 1.1, the star bound for hereditary families.

Theorem 1.4 is `two_spectral_le_quadratic_covariance` in `Chvatal.Correlation`.
The analytic statements allow an empty coordinate type. Statements involving a
minimum coordinate or a star center explicitly require a nonempty coordinate type.
-/

noncomputable section

namespace Chvatal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Nonnegativity of covariance for increasing Boolean functions, recalled after
Theorem 1.2. Here it follows directly by setting `t = 1` in Theorem 1.4. -/
theorem covariance_nonneg {f g : Finset ι → ℝ} (hf : IsBoolean f) (hmf : Monotone f)
    (hg : IsBoolean g) (hmg : Monotone g) : 0 ≤ covariance f g := by
  classical
  have hs : 0 ≤ 2 * (∑ T, ∑ S ∈ Finset.univ.filter
      (fun S : Finset ι => Odd (S ∩ T).card), fourier f S ^ 2 * fourier g T ^ 2) := by
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun T _ =>
      Finset.sum_nonneg fun S _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h := two_spectral_le_quadratic_covariance hf hmf hg hmg 1
  norm_num at h
  exact hs.trans h

/-- Theorem 1.2, equation (1): the sharp correlation inequality.
The denominator-zero convention in the paper agrees with Lean's real division. -/
theorem sharp_correlation {f g : Finset ι → ℝ} (hf : IsBoolean f) (hmf : Monotone f)
    (hg : IsBoolean g) (hmg : Monotone g) :
    spectralWeight f g ≤
      2 * covariance f g * covariance f (dual g) /
        (covariance f g + covariance f (dual g)) := by
  apply le_harmonic_of_spectral_bound
    (covariance_nonneg hf hmf hg hmg)
    (covariance_nonneg hf hmf hg.dual (monotone_dual hmg))
    (c := 2 * ∑ T, ∑ S ∈ Finset.univ.filter
      (fun S : Finset ι => Odd (S ∩ T).card), fourier f S ^ 2 * fourier g T ^ 2)
  · have h := spectralWeight_le_four_spectral hf hmf g
    linarith
  · exact two_spectral_le_quadratic_covariance hf hmf hg hmg

/-- The antipodal specialization of Theorem 1.2 used in Corollary 1.3 and Proposition 5.3. -/
theorem antipodal_spectral_bound {f g : Finset ι → ℝ} (hf : IsBoolean f)
    (hmf : Monotone f) (hg : IsBoolean g) (hmg : Monotone g) (hdual : dual g = g) :
    spectralWeight f g ≤ covariance f g := by
  have h := sharp_correlation hf hmf hg hmg
  rwa [hdual, harmonic_self] at h

/-- Corollary 1.3 in the existential coordinate form used by the Section 4 counting reduction. -/
theorem antipodal_correlation_bound [Nonempty ι] : AntipodalCorrelationBound ι := by
  intro f g hf hmf hg hmg hdual
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (influence f) Finset.univ_nonempty
  have h := (quarter_le_spectralWeight hg hdual (fun j => hi j (Finset.mem_univ j))).trans
    (antipodal_spectral_bound hf hmf hg hmg hdual)
  exact ⟨i, by linarith⟩

omit [Fintype ι] in
/-- Theorem 1.1: every intersecting subfamily of a hereditary family is bounded
in cardinality by a star of that hereditary family. -/
theorem chvatal [Finite ι] [Nonempty ι] {D A : Family ι} (hD : D.IsHereditary)
    (hAD : A ⊆ D) (hA : A.IsIntersecting) :
    ∃ i : ι, A.card ≤ (D.star i).card := by
  let : Fintype ι := Fintype.ofFinite ι
  exact chvatal_of_antipodal_correlation antipodal_correlation_bound hD A hAD hA

end Chvatal

end
end

/-! ### Upstream module `Chvatal/Sharpness.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvátal formalization contributors
-/

/-!
# Sharpness and the two-coordinate counterexample

This file formalizes Proposition 5.1 and Remark 5.2 of arXiv:2609.19123.
The AND function is the indicator of the top cube point; OR is its dual.
-/

end

/-! ### Upstream module `Chvatal/LayerCake.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvátal formalization contributors
-/

/-!
# Finite layer-cake decomposition

Section 5 lifts inequalities for hereditary families to inequalities for
nonnegative decreasing weights by layer cake. On a finite space, integration can
be replaced by repeatedly subtracting the smallest positive weight from its
support. The support is a lower set, and each step strictly shrinks it.
-/

end

/-! ### Upstream module `Chvatal/Weighted.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvatal formalization contributors
-/

/-!
# The spectral coefficients in the weighted star inequality

This file formalizes Proposition 5.3 of arXiv:2609.19123. The paper assigns each
nonempty Fourier set to its largest coordinate in a fixed total order. The
arguments below allow any fixed selector belonging to that set, a slightly
stronger formulation which includes the paper's choice.
-/

end

/-! ### Upstream module `Chvatal/Signed.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvátal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvátal formalization contributors
-/

/-!
# The signed Boolean formulation

The final paragraph of Section 5 of arXiv:2609.19123 changes conventions from
`{0,1}`-valued functions to `{-1,1}`-valued functions by `h = 2g - 1`.
This file verifies that conversion, the positive-part and Fourier identities,
and the resulting signed version of the weighted star inequality.
-/

end

/-! ### Upstream module `Chvatal.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Chvatal formalization contributors
-/

/-!
# A proof of Chvátal's conjecture via a sharp correlation inequality

Public entry point for the formalization of Chang–Liu–Liu, arXiv:2609.19123v1.
See `docs/PaperMap.md` for every numbered result and equation, and
`scripts/Audit.lean` for independent statement and transitive axiom checks.
-/

end

/-! ### Upstream module `Solution.lean` -/

section
set_option autoImplicit false
/-
Copyright (c) 2026 Chvatal formalization contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: GPT-6 (formalization); Boon Suan Ho (prompting and maintenance)
-/

/-!
# Proofs of the independent Palomar statements

The mathematics and proof are those of Fan Chang, Hong Liu, and Miao Liu,
arXiv:2609.19123v1. GPT-6 generated this formalization at Boon Suan Ho's request;
Ho claims no mathematical contribution. The principal analytic, sharpness, and
weighted declarations selected in `comparator.json` are provided by `Chvatal`.
The theorem below is the expanded finite-set interface for Theorem 1.1.

This module never imports `Challenge` or its deliberate theorem holes.
-/

namespace ChvatalSubmission

/-- Theorem 1.1 of Chang–Liu–Liu: the proof of the independently stated star bound. -/
theorem chvatal {ι : Type*} [Finite ι] [DecidableEq ι] [Nonempty ι]
    (D A : Finset (Finset ι))
    (hD : ∀ s ∈ D, ∀ t, t ⊆ s → t ∈ D)
    (hAD : A ⊆ D)
    (hA : ∀ s ∈ A, ∀ t ∈ A, (s ∩ t).Nonempty) :
    ∃ i : ι, A.card ≤ (D.filter (fun s => i ∈ s)).card := by
  apply Chvatal.chvatal (D := D) (A := A) ?_ hAD ?_
  · intro t s hts hs
    exact hD t hs s hts
  · intro s hs t ht
    exact (hA s hs t ht).not_disjoint

end ChvatalSubmission

end


/-- Erdős Problem 701 (Chvátal's conjecture): a finite family `D` closed under subsets has a point `i`
such that every intersecting subfamily of `D` has at most as many members as `D` has sets containing
`i`. The point is chosen before the subfamily: apply `chvatal` to a largest intersecting one. -/
theorem erdos_701 {ι : Type*} [Finite ι] [DecidableEq ι] [Nonempty ι] (D : Finset (Finset ι))
    (hD : ∀ s ∈ D, ∀ t, t ⊆ s → t ∈ D) :
    ∃ i : ι, ∀ A : Finset (Finset ι), A ⊆ D → (∀ s ∈ A, ∀ t ∈ A, (s ∩ t).Nonempty) →
      A.card ≤ (D.filter (fun s => i ∈ s)).card := by
  classical
  obtain ⟨M, hM, hmax⟩ := (D.powerset.filter
    (fun A => ∀ s ∈ A, ∀ t ∈ A, (s ∩ t).Nonempty)).exists_max_image Finset.card ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  obtain ⟨i, hi⟩ := ChvatalSubmission.chvatal D M hD hM.1 hM.2
  exact ⟨i, fun A hAD hA =>
    (hmax A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAD, hA⟩)).trans hi⟩

#print axioms erdos_701
-- 'Erdos701.erdos_701' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos701
