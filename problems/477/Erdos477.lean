import Mathlib

namespace Erdos477

/-
# Erdős Problem 477

Is there a polynomial $f:\mathbb{Z}\to \mathbb{Z}$ of degree at least $2$ and a set $A\subset
\mathbb{Z}$ such that for any $n\in \mathbb{Z}$ there is exactly one $a\in A$ and $b\in \{ f(k) :
k\in\mathbb{Z}\}$ such that $n=a+b$?

The answer is **yes**, contrary to the expectation of Erdős and Graham: `erdos_477` gives such a set
$A$ for $f(x) = x^6$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos477.lean`); the 155 modules forming
its import closure are flattened here in dependency order, with the upstream trust-base print lines
and trailing `alias` removed. No mathematical content is changed.

Declarations that `erdos_477` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/ResultantDegree.lean` -/

namespace Geometry

open scoped BigOperators _root_.Polynomial

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Row and column degree weights give a degree bound for a polynomial determinant. -/
lemma natDegree_det_le_of_weights (M : Matrix ι ι K[X]) (a b : ι → ℕ) (N : ℕ)
    (hsum : (∑ i, a i) ≤ N + ∑ j, b j)
    (hentry : ∀ i j, M i j ≠ 0 → (M i j).natDegree + b j ≤ a i) :
    M.det.natDegree ≤ N := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e _
  by_cases hzero : (∏ i, M (e i) i) = 0
  · rw [hzero, smul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hne (i) : M (e i) i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hzero) i (Finset.mem_univ i)
  have hsum' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hentry (e i) i (hne i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp] at hsum'
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  omega

/-- Total degree bounds `d` and `e` give resultant degree at most `d*e`,
even when the degrees in the eliminated variable are smaller. -/
theorem natDegree_resultant_le_total (f g : K[X][X]) (m n d e : ℕ)
    (hm : m ≤ d) (hn : n ≤ e)
    (hf : ∀ j, f.coeff j ≠ 0 → (f.coeff j).natDegree + j ≤ d)
    (hg : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ e) :
    (f.resultant g m n).natDegree ≤ d * e := by
  let a : Fin (m + n) → ℕ := fun i =>
    Fin.addCases (fun j : Fin m => e + j.val) (fun j : Fin n => d + j.val) i
  let b : Fin (m + n) → ℕ := fun j => j.val
  have hcross : m * e + n * d ≤ d * e + m * n := by
    rw [← Nat.sub_add_cancel hm, ← Nat.sub_add_cancel hn]
    nlinarith
  have hsum : (∑ i, a i) ≤ d * e + ∑ j, b j := by
    simp only [a, b, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    nlinarith only [hcross]
  rw [Polynomial.resultant, ← Matrix.det_transpose]
  apply natDegree_det_le_of_weights _ a b (d * e) hsum
  intro i j hne
  induction i using Fin.addCases with
  | left i =>
      simp only [Polynomial.sylvester, Matrix.transpose_apply, Matrix.of_apply,
        Fin.addCases_left] at hne ⊢
      split_ifs with hij
      · have hcoeff : g.coeff (j.val - i.val) ≠ 0 := by simpa only [if_pos hij] using hne
        have hd := hg _ hcoeff
        have hlow := hij.1
        simp only [a, b, Fin.addCases_left]
        omega
      · exact (hne (if_neg hij)).elim
  | right i =>
      simp only [Polynomial.sylvester, Matrix.transpose_apply, Matrix.of_apply,
        Fin.addCases_right] at hne ⊢
      split_ifs with hij
      · have hcoeff : f.coeff (j.val - i.val) ≠ 0 := by simpa only [if_pos hij] using hne
        have hd := hf _ hcoeff
        have hlow := hij.1
        simp only [a, b, Fin.addCases_right]
        omega
      · exact (hne (if_neg hij)).elim

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/ResultantNonzero.lean` -/

namespace Geometry

open scoped _root_.Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]

theorem resultant_ne_zero_of_irreducible_not_dvd (f g : R[X])
    (hf : Irreducible f) (hfg : ¬ f ∣ g) : f.resultant g ≠ 0 := by
  by_cases hdegree : f.natDegree = 0
  · have hfc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegree
    have hc : f.coeff 0 ≠ 0 := by
      intro h
      rw [h, Polynomial.C_0] at hfc
      exact hf.ne_zero hfc
    rw [hdegree, hfc, Polynomial.resultant_C_zero_left]
    exact pow_ne_zero _ hc
  · let L := FractionRing R
    let φ : R →+* L := algebraMap R L
    have hinj : Function.Injective φ := IsFractionRing.injective _ _
    have hprimitive := hf.isPrimitive hdegree
    have hmapirr : Irreducible (f.map φ) :=
      hprimitive.irreducible_iff_irreducible_map_fraction_map.mp hf
    have hnot : ¬ f.map φ ∣ g.map φ :=
      fun h => hfg (hprimitive.dvd_of_fraction_map_dvd_fraction_map h)
    have hcop : IsCoprime (f.map φ) (g.map φ) :=
      (hmapirr.isRelPrime_iff_not_dvd.mpr hnot).isCoprime
    have hres := Polynomial.resultant_ne_zero (f.map φ) (g.map φ) hcop
    intro h
    apply hres
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map, h, map_zero]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PlaneProjection.lean` -/

namespace Geometry

open scoped _root_.Polynomial

noncomputable def bivariateEval {K : Type*} [CommRing K] (x y : K) : K[X][X] →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom x) y

variable {K : Type*} [Field K]

lemma outer_natDegree_le (f : K[X][X]) (m : ℕ)
    (hf : ∀ j, f.coeff j ≠ 0 → (f.coeff j).natDegree + j ≤ m) : f.natDegree ≤ m := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra h
  have hbound := hf j h
  omega

lemma resultant_eval_eq_zero_of_common_zero (f g : K[X][X]) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hpos : m ≠ 0 ∨ n ≠ 0)
    (x y : K) (hfx : bivariateEval x y f = 0) (hgx : bivariateEval x y g = 0) :
    (f.resultant g m n).eval x = 0 := by
  obtain ⟨P, Q, _, _, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg hpos
  have h' := congrArg (bivariateEval x y) h
  simp only [map_add, map_mul, hfx, hgx, zero_mul, add_zero] at h'
  simpa [bivariateEval] using h'.symm

lemma no_common_zero_of_constant_outer (f g : K[X][X])
    (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (hfd : f.natDegree = 0) (hgd : g.natDegree = 0) (x y : K) :
    ¬ (bivariateEval x y f = 0 ∧ bivariateEval x y g = 0) := by
  have hfc := Polynomial.eq_C_of_natDegree_eq_zero hfd
  have hgc := Polynomial.eq_C_of_natDegree_eq_zero hgd
  have hfi : Irreducible (f.coeff 0) := by
    have h := hf
    rw [hfc] at h
    exact Irreducible.of_map (f := Polynomial.C) h
  have hnot : ¬ f.coeff 0 ∣ g.coeff 0 := by
    intro h
    apply hfg
    rw [hfc, hgc]
    exact map_dvd Polynomial.C h
  obtain ⟨u, v, huv⟩ := hfi.coprime_iff_not_dvd.mpr hnot
  rintro ⟨hfx, hgx⟩
  rw [hfc] at hfx
  rw [hgc] at hgx
  have hfx' : (f.coeff 0).eval x = 0 := by simpa [bivariateEval] using hfx
  have hgx' : (g.coeff 0).eval x = 0 := by simpa [bivariateEval] using hgx
  have h := congrArg (Polynomial.evalRingHom x) huv
  simp only [map_add, map_mul, map_one, Polynomial.coe_evalRingHom, hfx', hgx',
    mul_zero, add_zero] at h
  exact zero_ne_one h

/-- The remaining hypotheses here concern only the chosen projection;
irreducibility and nondivisibility supply resultant nonvanishing. -/
theorem card_common_zeroes_le_of_irreducible_projection (f g : K[X][X]) (d e : ℕ)
    (hf : ∀ j, f.coeff j ≠ 0 → (f.coeff j).natDegree + j ≤ d)
    (hg : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + j ≤ e)
    (hirr : Irreducible f) (hfg : ¬ f ∣ g)
    (S : Finset (K × K)) (hS : ∀ z ∈ S, bivariateEval z.1 z.2 f = 0 ∧
      bivariateEval z.1 z.2 g = 0)
    (hinj : Set.InjOn Prod.fst (S : Set (K × K))) : S.card ≤ d * e := by
  classical
  by_cases hpos : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0
  · have hres := resultant_ne_zero_of_irreducible_not_dvd f g hirr hfg
    have hroots (z : ↥S) : (f.resultant g).eval z.val.1 = 0 :=
      resultant_eval_eq_zero_of_common_zero f g f.natDegree g.natDegree le_rfl le_rfl hpos
        z.val.1 z.val.2 (hS z.val z.property).1 (hS z.val z.property).2
    have hcard : S.card ≤ (f.resultant g).natDegree := by
      by_contra h
      apply hres
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (ι := ↥S) _
        (fun a b hab => Subtype.ext (hinj a.property b.property hab)) hroots
      simpa only [Fintype.card_coe] using Nat.lt_of_not_ge h
    exact hcard.trans (natDegree_resultant_le_total f g f.natDegree g.natDegree d e
      (outer_natDegree_le f d hf) (outer_natDegree_le g e hg) hf hg)
  · push Not at hpos
    have hnil : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z hz =>
      no_common_zero_of_constant_outer f g hirr hfg hpos.1 hpos.2 z.1 z.2 (hS z hz))
    simp only [hnil, Finset.card_empty, zero_le]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/BivariateEquiv.lean` -/

namespace Geometry

open scoped _root_.Polynomial

variable {R : Type*} [CommSemiring R]

lemma natDegree_uniqueAlgEquiv_le (P : MvPolynomial (Fin 1) R) :
    (MvPolynomial.uniqueAlgEquiv R (Fin 1) P).natDegree ≤ P.totalDegree := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra h
  have hm := MvPolynomial.mem_support_iff.mpr h
  have hd := MvPolynomial.le_totalDegree hm
  simp only [Finsupp.sum_single_index] at hd
  omega

/-- The first variable becomes the outer variable; the second becomes the inner one. -/
noncomputable def bivariateEquiv (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X] :=
  (MvPolynomial.finSuccEquiv R 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)))

lemma bivariateEquiv_C (c : R) :
    bivariateEquiv R (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  exact (bivariateEquiv R).commutes c

lemma bivariateEquiv_X_zero :
    bivariateEquiv R (MvPolynomial.X 0) = Polynomial.X := by
  simp only [bivariateEquiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero,
    Polynomial.coe_mapAlgEquiv, Polynomial.map_X]

lemma bivariateEquiv_X_one :
    bivariateEquiv R (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  rw [bivariateEquiv, AlgEquiv.trans_apply,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
  simp [Polynomial.coe_mapAlgEquiv, MvPolynomial.uniqueAlgEquiv_apply]

lemma bivariateEquiv_coeff (P : MvPolynomial (Fin 2) R) (j : ℕ) :
    (bivariateEquiv R P).coeff j =
      MvPolynomial.uniqueAlgEquiv R (Fin 1) ((MvPolynomial.finSuccEquiv R 1 P).coeff j) := by
  simp only [bivariateEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  rfl

lemma bivariateEquiv_coeff_degree (P : MvPolynomial (Fin 2) R) (j : ℕ)
    (hj : (bivariateEquiv R P).coeff j ≠ 0) :
    ((bivariateEquiv R P).coeff j).natDegree + j ≤ P.totalDegree := by
  have hcoeff : (MvPolynomial.finSuccEquiv R 1 P).coeff j ≠ 0 := by
    intro h
    rw [bivariateEquiv_coeff, h, map_zero] at hj
    exact hj rfl
  rw [bivariateEquiv_coeff]
  exact (Nat.add_le_add_right (natDegree_uniqueAlgEquiv_le _) j).trans
    (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P j hcoeff)

lemma bivariateEquiv_eval {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) (x y : K) :
    bivariateEval x y (bivariateEquiv K P) = MvPolynomial.eval ![y, x] P := by
  have hhom : (bivariateEval x y).comp (bivariateEquiv K).toRingEquiv.toRingHom =
      MvPolynomial.eval ![y, x] := by
    ext i : 2
    · simp [RingHom.comp_apply, bivariateEquiv_C, bivariateEval]
    · fin_cases i
      · simp [RingHom.comp_apply, bivariateEquiv_X_zero, bivariateEval]
      · simp [RingHom.comp_apply, bivariateEquiv_X_one, bivariateEval]
  exact congrArg (fun φ : MvPolynomial (Fin 2) K →+* K => φ P) hhom

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticSixthReduction.lean` -/

namespace Geometry

variable {R : Type*} [CommRing R]

def quadraticSixthLinear (b c : R) : R := -b * (b ^ 2 - c) * (b ^ 2 - 3 * c)

def quadraticSixthConstant (b c : R) : R := -b ^ 4 * c + 3 * b ^ 2 * c ^ 2 - c ^ 3

def quadraticSixthQuotient (b c y : R) : R :=
  y ^ 4 - b * y ^ 3 + (b ^ 2 - c) * y ^ 2 + (-b ^ 3 + 2 * b * c) * y +
    (b ^ 4 - 3 * b ^ 2 * c + c ^ 2)

theorem quadratic_sixth_identity (b c y : R) :
    y ^ 6 = (y ^ 2 + b * y + c) * quadraticSixthQuotient b c y +
      quadraticSixthLinear b c * y + quadraticSixthConstant b c := by
  dsimp only [quadraticSixthQuotient, quadraticSixthLinear, quadraticSixthConstant]
  ring

theorem sixth_eq_quadratic_remainder (b c y : R) (hy : y ^ 2 + b * y + c = 0) :
    y ^ 6 = quadraticSixthLinear b c * y + quadraticSixthConstant b c := by
  rw [quadratic_sixth_identity b c y, hy, zero_mul, zero_add]

lemma quadraticSixthLinear_eq_zero_iff [NoZeroDivisors R] (b c : R) :
    quadraticSixthLinear b c = 0 ↔ b = 0 ∨ b ^ 2 = c ∨ b ^ 2 = 3 * c := by
  simp only [quadraticSixthLinear, mul_eq_zero, neg_eq_zero, sub_eq_zero]
  tauto

open _root_.Polynomial

lemma quadratic_dvd_sixth_sub_remainder (b c : R) :
    X ^ 2 + C b * X + C c ∣
      X ^ 6 - (C (quadraticSixthLinear b c) * X + C (quadraticSixthConstant b c)) := by
  refine ⟨quadraticSixthQuotient (C b) (C c) X, ?_⟩
  have h := quadratic_sixth_identity (C b) (C c) (X : R[X])
  have hA : quadraticSixthLinear (C b) (C c) = C (quadraticSixthLinear b c) := by
    simp [quadraticSixthLinear, Polynomial.C_ofNat]
  have hB : quadraticSixthConstant (C b) (C c) = C (quadraticSixthConstant b c) := by
    simp [quadraticSixthConstant, Polynomial.C_ofNat]
  rw [hA, hB] at h
  linear_combination h

lemma quadraticSixthConstant_zero (c : R) : quadraticSixthConstant 0 c = -c ^ 3 := by
  simp [quadraticSixthConstant]

def quadraticSixthHomogeneousQuotient (b c n d : R) : R :=
  n ^ 4 - b * n ^ 3 * d + (b ^ 2 - c) * n ^ 2 * d ^ 2 +
    (-b ^ 3 + 2 * b * c) * n * d ^ 3 + (b ^ 4 - 3 * b ^ 2 * c + c ^ 2) * d ^ 4

theorem quadratic_sixth_homogeneous_identity (b c n d : R) :
    n ^ 6 = (n ^ 2 + b * n * d + c * d ^ 2) * quadraticSixthHomogeneousQuotient b c n d +
      quadraticSixthLinear b c * n * d ^ 5 + quadraticSixthConstant b c * d ^ 6 := by
  dsimp only [quadraticSixthHomogeneousQuotient, quadraticSixthLinear, quadraticSixthConstant]
  ring

theorem quadratic_remainder_certificate (b c n d t x k : R)
    (hd : d = quadraticSixthLinear b c)
    (hn : n + quadraticSixthConstant b c + t ^ 6 - x ^ 6 - k = 0) :
    n ^ 6 + (t * d) ^ 6 - x ^ 6 * d ^ 6 - k * d ^ 6 =
      (n ^ 2 + b * n * d + c * d ^ 2) * quadraticSixthHomogeneousQuotient b c n d := by
  have h := quadratic_sixth_homogeneous_identity b c n d
  rw [← hd] at h
  linear_combination h + d ^ 6 * hn

-- [propext, Quot.sound]

-- [propext, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SecondPolynomial.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def secondPolynomial : K[X] →+* MvPolynomial (Fin 2) K :=
  eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

@[simp] lemma secondPolynomial_C (a : K) :
    secondPolynomial (C a) = MvPolynomial.C a := by
  simp [secondPolynomial]

@[simp] lemma secondPolynomial_X :
    secondPolynomial (X : K[X]) = MvPolynomial.X 1 := by
  simp [secondPolynomial]

lemma eval_secondPolynomial (p : K[X]) (z : Fin 2 → K) :
    MvPolynomial.eval z (secondPolynomial p) = p.eval (z 1) := by
  have h : (MvPolynomial.eval z).comp secondPolynomial = evalRingHom (z 1) := by
    ext a <;> simp
  exact congrArg (fun f : K[X] →+* K => f p) h

lemma bivariateEquiv_secondPolynomial (p : K[X]) :
    bivariateEquiv K (secondPolynomial p) = C p := by
  have h : (bivariateEquiv K).toRingEquiv.toRingHom.comp secondPolynomial = C := by
    ext a <;> simp [bivariateEquiv_C, bivariateEquiv_X_one]
  exact congrArg (fun f : K[X] →+* K[X][X] => f p) h

lemma totalDegree_secondPolynomial (p : K[X]) :
    (secondPolynomial p).totalDegree ≤ p.natDegree := by
  classical
  change (p.eval₂ MvPolynomial.C (MvPolynomial.X 1)).totalDegree ≤ _
  rw [eval₂_eq_sum, Polynomial.sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add] using
    le_natDegree_of_mem_supp n hn

lemma secondPolynomial_quadraticSixthLinear (b c : K[X]) :
    secondPolynomial (quadraticSixthLinear b c) =
      quadraticSixthLinear (secondPolynomial b) (secondPolynomial c) := by
  simp only [quadraticSixthLinear, map_neg, map_mul, map_sub, map_pow, map_ofNat]

lemma secondPolynomial_quadraticSixthConstant (b c : K[X]) :
    secondPolynomial (quadraticSixthConstant b c) =
      quadraticSixthConstant (secondPolynomial b) (secondPolynomial c) := by
  simp only [quadraticSixthConstant, map_neg, map_add, map_mul, map_sub, map_pow, map_ofNat]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/WronskianThree.lean` -/

namespace Geometry

open _root_.Polynomial
variable {K : Type*} [Field K]

noncomputable def eulerStrip (D : ℕ) (p : K[X]) : K[X] :=
  X * derivative p - C (D : K) * p

lemma coeff_eulerStrip (D k : ℕ) (p : K[X]) :
    (eulerStrip D p).coeff k = ((k : K) - D) * p.coeff k := by
  cases k with
  | zero => simp [eulerStrip]
  | succ k =>
      simp only [eulerStrip, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
      push_cast
      ring

lemma natDegree_eulerStrip_le (D : ℕ) (p : K[X]) (hp : p.natDegree ≤ D) :
    (eulerStrip D p).natDegree ≤ D - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_eulerStrip]
  by_cases hkD : k = D
  · subst k
    simp
  · have hDk : D < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hDk), mul_zero]

noncomputable def wronskianThree (f : Fin 3 → K[X]) : K[X] :=
  Matrix.det (Matrix.of
    ![f, (fun j => derivative (f j)), (fun j => derivative (derivative (f j)))])

lemma wronskianThree_cycle (p q r : K[X]) :
    wronskianThree ![q, r, p] = wronskianThree ![p, q, r] := by
  simp [wronskianThree, Matrix.det_fin_three]
  ring

lemma wronskianThree_swap (p q r : K[X]) :
    wronskianThree ![q, p, r] = -wronskianThree ![p, q, r] := by
  simp [wronskianThree, Matrix.det_fin_three]
  ring

lemma wronskianThree_neg_sum (p q r : K[X]) :
    wronskianThree ![q, r, -(p + q + r)] = -wronskianThree ![p, q, r] := by
  simp [wronskianThree, Matrix.det_fin_three]
  ring

lemma eulerStrip_wronskian_identity (D : ℕ) (f : Fin 3 → K[X]) :
    Matrix.det (Matrix.of ![f, (fun j => eulerStrip D (f j)),
      (fun j => eulerStrip (D - 1) (eulerStrip D (f j)))]) = X ^ 3 * wronskianThree f := by
  simp [wronskianThree, Matrix.det_fin_three, eulerStrip]
  ring

/-- Three polynomial columns of degree at most `D` have Wronskian degree at
most `3D-6`. The six-degree loss includes cancellation of the top coefficients. -/
theorem natDegree_wronskianThree_le (D : ℕ) (hD : 2 ≤ D) (f : Fin 3 → K[X])
    (hf : ∀ j, (f j).natDegree ≤ D) : (wronskianThree f).natDegree ≤ 3 * D - 6 := by
  let M : Matrix (Fin 3) (Fin 3) K[X] :=
    Matrix.of ![f, (fun j => eulerStrip D (f j)),
      (fun j => eulerStrip (D - 1) (eulerStrip D (f j)))]
  have hdet : M.det.natDegree ≤ 3 * D - 3 := by
    apply natDegree_det_le_of_weights M ![D, D - 1, D - 2] 0 (3 * D - 3)
    · simp only [Fin.sum_univ_three]
      change D + (D - 1) + (D - 2) ≤ 3 * D - 3 + (0 + 0 + 0)
      omega
    · intro i j _
      fin_cases i
      · simpa [M] using hf j
      · simpa [M] using natDegree_eulerStrip_le D (f j) (hf j)
      · simpa [M, Nat.sub_sub] using natDegree_eulerStrip_le (D - 1) (eulerStrip D (f j))
          (natDegree_eulerStrip_le D (f j) (hf j))
  rw [show M.det = X ^ 3 * wronskianThree f from
    eulerStrip_wronskian_identity D f] at hdet
  by_cases hzero : wronskianThree f = 0
  · simp [hzero]
  · rw [natDegree_mul (pow_ne_zero 3 X_ne_zero) hzero, natDegree_X_pow] at hdet
    omega

lemma prod_dvd_det_of_dvd_column {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (a : ι → R) (h : ∀ i j, a j ∣ M i j) : (∏ j, a j) ∣ M.det := by
  choose Q hQ using h
  have hM : M = Matrix.of (fun i j => a j * Q i j) := by ext i j; exact hQ i j
  rw [hM]
  change (∏ j, a j) ∣ (Matrix.of (fun i j => a j * (Matrix.of Q) i j)).det
  rw [Matrix.det_mul_row a (Matrix.of Q)]
  exact dvd_mul_right _ _

/-- Each column contributes its undifferentiated factor to the Wronskian,
after at most two derivatives. -/
theorem prod_pow_dvd_wronskianThree (f : Fin 3 → K[X]) (n : ℕ) :
    (∏ j, f j ^ (n - 2)) ∣ wronskianThree (fun j => f j ^ n) := by
  apply prod_dvd_det_of_dvd_column
  intro i j
  have hder (m : ℕ) (hm : m ≤ 2) : f j ^ (n - 2) ∣ derivative^[m] (f j ^ n) :=
    (pow_dvd_pow (f j) (Nat.sub_le_sub_left hm n)).trans
      (pow_sub_dvd_iterate_derivative_pow (f j) n m)
  fin_cases i
  · simpa using hder 0 (by decide)
  · simpa using hder 1 (by decide)
  · simpa using hder 2 (by decide)

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PolynomialBezout.lean` -/

namespace Geometry

open _root_.Polynomial
variable {ι K : Type*} [Fintype ι] [Field K] [IsAlgClosed K]

theorem exists_bezout_of_no_common_root (f : ι → K[X])
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0) :
    ∃ a : ι → K[X], ∑ i, a i * f i = 1 := by
  let I : Ideal K[X] := Ideal.span (Set.range f)
  have hI : I = ⊤ := by
    by_contra hne
    let g := Submodule.IsPrincipal.generator I
    have hnonunit : ¬ IsUnit g := by
      intro hg
      exact hne (I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) hg)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g
      (fun hd => hnonunit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd))
    obtain ⟨i, hi⟩ := hroot x
    apply hi
    have hdiv : g ∣ f i := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
      (Ideal.subset_span (Set.mem_range_self i))
    exact eval_eq_zero_of_dvd_of_eval_eq_zero hdiv hx
  apply Ideal.mem_span_range_iff_exists_fun.mp
  change (1 : K[X]) ∈ I
  rw [hI]
  trivial

lemma prod_dvd_of_except_dvd {R : Type*} [CommRing R] [DecidableEq ι]
    (f a : ι → R) (ha : ∑ i, a i * f i = 1) (g : R)
    (hdiv : ∀ i, (∏ j ∈ Finset.univ.erase i, f j) ∣ g) : (∏ i, f i) ∣ g := by
  rw [← mul_one g, ← ha, Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨q, hq⟩ := hdiv i
  refine ⟨a i * q, ?_⟩
  rw [hq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  ring

/-- If the factors have no common root, divisibility by every product omitting
one factor implies divisibility by the full product, including multiplicities. -/
theorem polynomial_prod_dvd_of_except_dvd [DecidableEq ι] (f : ι → K[X])
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0) (g : K[X])
    (hdiv : ∀ i, (∏ j ∈ Finset.univ.erase i, f j) ∣ g) : (∏ i, f i) ∣ g := by
  obtain ⟨a, ha⟩ := exists_bezout_of_no_common_root f hroot
  exact prod_dvd_of_except_dvd f a ha g hdiv

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticWronskian.lean` -/

namespace Geometry

open _root_.Polynomial
lemma prod_univ_erase_fin {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin (n + 1) → R)
    (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, f j) = ∏ j : Fin n, f (i.succAbove j) := by
  have herase : Finset.univ.erase i = Finset.univ.map i.succAboveEmb := by
    conv_lhs => rw [Fin.univ_succAbove n i]
    exact Finset.erase_cons _
  rw [herase, Finset.prod_map]
  rfl

variable {K : Type*} [Field K] [IsAlgClosed K]

lemma four_sixth_wronskian_divisibility (f : Fin 4 → K[X])
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0)
    (hsum : f 0 ^ 6 + f 1 ^ 6 + f 2 ^ 6 + f 3 ^ 6 = 0) :
    (∏ i, f i ^ 4) ∣ wronskianThree ![f 0 ^ 6, f 1 ^ 6, f 2 ^ 6] := by
  have hlast : f 3 ^ 6 = -(f 0 ^ 6 + f 1 ^ 6 + f 2 ^ 6) := by
    linear_combination hsum
  apply polynomial_prod_dvd_of_except_dvd (fun i => f i ^ 4)
  · intro x
    obtain ⟨i, hi⟩ := hroot x
    exact ⟨i, by simpa only [eval_pow] using pow_ne_zero 4 hi⟩
  intro i
  rw [prod_univ_erase_fin, Fin.prod_univ_three]
  fin_cases i
  · have h := prod_pow_dvd_wronskianThree ![f 1, f 2, f 3] 6
    have heq : (fun j => ![f 1, f 2, f 3] j ^ 6) = ![f 1 ^ 6, f 2 ^ 6, f 3 ^ 6] := by
      ext j; fin_cases j <;> rfl
    rw [heq, hlast, wronskianThree_neg_sum, dvd_neg] at h
    simpa [Fin.prod_univ_three, Fin.succAbove] using h
  · have h := prod_pow_dvd_wronskianThree ![f 0, f 2, f 3] 6
    have heq : (fun j => ![f 0, f 2, f 3] j ^ 6) = ![f 0 ^ 6, f 2 ^ 6, f 3 ^ 6] := by
      ext j; fin_cases j <;> rfl
    have hlast' : f 3 ^ 6 = -(f 1 ^ 6 + f 0 ^ 6 + f 2 ^ 6) := by rw [hlast]; ring
    rw [heq, hlast', wronskianThree_neg_sum, wronskianThree_swap, neg_neg] at h
    simpa [Fin.prod_univ_three, Fin.succAbove] using h
  · have h := prod_pow_dvd_wronskianThree ![f 0, f 1, f 3] 6
    have heq : (fun j => ![f 0, f 1, f 3] j ^ 6) = ![f 0 ^ 6, f 1 ^ 6, f 3 ^ 6] := by
      ext j; fin_cases j <;> rfl
    have hlast' : f 3 ^ 6 = -(f 2 ^ 6 + f 0 ^ 6 + f 1 ^ 6) := by rw [hlast]; ring
    rw [heq, hlast', wronskianThree_neg_sum, ← wronskianThree_cycle,
      dvd_neg] at h
    simpa [Fin.prod_univ_three, Fin.succAbove] using h
  · have h := prod_pow_dvd_wronskianThree ![f 0, f 1, f 2] 6
    have heq : (fun j => ![f 0, f 1, f 2] j ^ 6) = ![f 0 ^ 6, f 1 ^ 6, f 2 ^ 6] := by
      ext j; fin_cases j <;> rfl
    rw [heq] at h
    simpa [Fin.prod_univ_three, Fin.succAbove] using h

/-- Four degree-two polynomials without a common root whose sixth powers
sum to zero have vanishing three-column Wronskian: its degree is at most 30,
but a nonzero one would have a divisor of degree 32. -/
theorem quadratic_sixth_wronskian_eq_zero (f : Fin 4 → K[X])
    (hf : ∀ i, (f i).natDegree = 2)
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0)
    (hsum : f 0 ^ 6 + f 1 ^ 6 + f 2 ^ 6 + f 3 ^ 6 = 0) :
    wronskianThree ![f 0 ^ 6, f 1 ^ 6, f 2 ^ 6] = 0 := by
  have hf0 (i) : f i ≠ 0 := by
    intro hi
    have h := hf i
    rw [hi, natDegree_zero] at h
    omega
  have hdegree : (∏ i, f i ^ 4).natDegree = 32 := by
    rw [natDegree_prod _ _ (fun i _ => pow_ne_zero 4 (hf0 i))]
    simp only [natDegree_pow, hf, Fin.sum_univ_four]
  have hbound : (wronskianThree ![f 0 ^ 6, f 1 ^ 6, f 2 ^ 6]).natDegree ≤ 30 := by
    apply natDegree_wronskianThree_le 12 (by decide)
    intro j
    fin_cases j <;> simp [natDegree_pow, hf]
  by_contra hne
  have hdiv := natDegree_le_of_dvd (four_sixth_wronskian_divisibility f hroot hsum) hne
  rw [hdegree] at hdiv
  omega

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/WronskianDependence.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma wronskian_common_factor (d p q : K[X]) :
    wronskian (d * p) (d * q) = d ^ 2 * wronskian p q := by
  simp [wronskian, derivative_mul]
  ring

theorem exists_constant_mul_of_wronskian_eq_zero (p q : K[X]) (hp : p ≠ 0)
    (hW : wronskian p q = 0) : ∃ k : K, q = C k * p := by
  classical
  let d := gcd p q
  let u := p / d
  let v := q / d
  have hd : d ≠ 0 := gcd_ne_zero_of_left hp
  have hpu : d * u = p := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have hqv : d * v = q := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  have hu : u ≠ 0 := by intro h; rw [h, mul_zero] at hpu; exact hp hpu.symm
  have hcop : IsCoprime u v := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hd
  have hWuv : wronskian u v = 0 := by
    have h := wronskian_common_factor d u v
    rw [hpu, hqv, hW] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hd)
  obtain ⟨hdu, hdv⟩ := hcop.wronskian_eq_zero_iff.mp hWuv
  have huC := eq_C_of_derivative_eq_zero hdu
  have hvC := eq_C_of_derivative_eq_zero hdv
  have hu0 : u.coeff 0 ≠ 0 := by
    intro h
    exact hu (by rw [huC, h, C_0])
  have hvu : v = C (v.coeff 0 / u.coeff 0) * u := by
    rw [huC, coeff_C_zero, ← C_mul, div_mul_cancel₀ _ hu0]
    exact hvC
  refine ⟨v.coeff 0 / u.coeff 0, ?_⟩
  calc
    q = d * v := hqv.symm
    _ = d * (C (v.coeff 0 / u.coeff 0) * u) := congrArg (d * ·) hvu
    _ = C (v.coeff 0 / u.coeff 0) * (d * u) := by ring
    _ = _ := by rw [hpu]

omit [CharZero K] in
lemma wronskian_pair_identity (p q r : K[X]) :
    wronskian (wronskian p q) (wronskian p r) = p * wronskianThree ![p, q, r] := by
  simp [wronskian, wronskianThree, Matrix.det_fin_three]
  ring

/-- No analytic or differential-field result is assumed: polynomial gcds
and the two-column Wronskian criterion give the constant relation. -/
theorem exists_relation_of_wronskianThree_eq_zero (p q r : K[X])
    (hW : wronskianThree ![p, q, r] = 0) :
    ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ C a * p + C b * q + C c * r = 0 := by
  by_cases hp : p = 0
  · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hp]⟩
  by_cases hpq : wronskian p q = 0
  · obtain ⟨k, hk⟩ := exists_constant_mul_of_wronskian_eq_zero p q hp hpq
    refine ⟨-k, 1, 0, Or.inr (Or.inl one_ne_zero), ?_⟩
    simp [hk]
  have hpair : wronskian (wronskian p q) (wronskian p r) = 0 := by
    rw [wronskian_pair_identity, hW, mul_zero]
  obtain ⟨k, hk⟩ := exists_constant_mul_of_wronskian_eq_zero _ _ hpq hpair
  have hWr : wronskian p (r - C k * q) = 0 := by
    have hid : wronskian p (r - C k * q) = wronskian p r - C k * wronskian p q := by
      simp [wronskian]
      ring
    rw [hid, hk, sub_self]
  obtain ⟨l, hl⟩ := exists_constant_mul_of_wronskian_eq_zero p (r - C k * q) hp hWr
  refine ⟨l, k, -1, Or.inr (Or.inr (neg_ne_zero.mpr one_ne_zero)), ?_⟩
  simp only [map_neg, map_one, neg_mul, one_mul]
  linear_combination -hl

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SixthRelations.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

omit [CharZero K] in
lemma isCoprime_of_no_common_root (p q : K[X])
    (h : ∀ x, p.eval x = 0 → q.eval x = 0 → False) : IsCoprime p q := by
  obtain ⟨a, ha⟩ := exists_bezout_of_no_common_root ![p, q] (by
    intro x
    by_cases hp : p.eval x = 0
    · exact ⟨1, h x hp⟩
    · exact ⟨0, hp⟩)
  exact ⟨a 0, a 1, by simpa [Fin.sum_univ_two] using ha⟩

/-- With no common zero, a second relation involving three nonzero
coefficients forces the first polynomial to be constant. -/
theorem weighted_triple_sixth_degree_zero (p q r s : K[X])
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hroot : ∀ x, p.eval x = 0 → q.eval x = 0 → r.eval x = 0 → s.eval x = 0 → False)
    (hsum : p ^ 6 + q ^ 6 + r ^ 6 + s ^ 6 = 0)
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hrel : C a * p ^ 6 + C b * q ^ 6 + C c * r ^ 6 = 0) : p.natDegree = 0 := by
  have hcop : IsCoprime p q := isCoprime_of_no_common_root p q (by
    intro x hpx hqx
    have heval := congrArg (Polynomial.eval x) hrel
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_zero, hpx, hqx,
      zero_pow (by decide : 6 ≠ 0), mul_zero, zero_add] at heval
    have hrx : r.eval x = 0 := (pow_eq_zero_iff (by decide)).mp
      ((mul_eq_zero.mp heval).resolve_left hc)
    have hseval := congrArg (Polynomial.eval x) hsum
    simp only [eval_add, eval_pow, eval_zero, hpx, hqx, hrx,
      zero_pow (by decide : 6 ≠ 0), zero_add] at hseval
    exact hroot x hpx hqx hrx ((pow_eq_zero_iff (by decide)).mp hseval))
  exact (Polynomial.flt_catalan (by decide : 6 ≠ 0) (by decide : 6 ≠ 0)
    (by decide : 6 ≠ 0) (by decide) (by norm_num : (6 : K) ≠ 0)
    (by norm_num : (6 : K) ≠ 0) (by norm_num : (6 : K) ≠ 0)
    hp hq hr hcop ha hb hc hrel).1

/-- In a nonconstant base-point-free four-term identity, a proportional pair
of sixth powers must cancel, rather than contributing a nonzero third term. -/
theorem pair_sixth_relation_cancels (p q r s : K[X])
    (hpdeg : 0 < p.natDegree) (hr : r ≠ 0) (hs : s ≠ 0)
    (hroot : ∀ x, p.eval x = 0 → q.eval x = 0 → r.eval x = 0 → s.eval x = 0 → False)
    (hsum : p ^ 6 + q ^ 6 + r ^ 6 + s ^ 6 = 0)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hrel : C a * p ^ 6 + C b * q ^ 6 = 0) : p ^ 6 + q ^ 6 = 0 := by
  have hp : p ≠ 0 := by intro h; simp [h] at hpdeg
  have hab : b - a = 0 := by
    by_contra hne
    have hrel' : C (b - a) * p ^ 6 + C b * r ^ 6 + C b * s ^ 6 = 0 := by
      simp only [map_sub]
      linear_combination C b * hsum - hrel
    have hroot' : ∀ x, p.eval x = 0 → r.eval x = 0 → s.eval x = 0 → q.eval x = 0 → False :=
      fun x hp hr hs hq => hroot x hp hq hr hs
    have hsum' : p ^ 6 + r ^ 6 + s ^ 6 + q ^ 6 = 0 := by linear_combination hsum
    have hdeg := weighted_triple_sixth_degree_zero p r s q hp hr hs hroot'
      hsum' (b - a) b b hne hb hb hrel'
    omega
  have hab' : b = a := sub_eq_zero.mp hab
  rw [hab', ← mul_add] at hrel
  exact (mul_eq_zero.mp hrel).resolve_left (C_ne_zero.mpr ha)

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticCancellation.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- A base-point-free identity between four sixth powers of degree-two
polynomials has a cancelling pair among its first three coordinates. -/
theorem quadratic_sixth_pair_cancellation (f : Fin 4 → K[X])
    (hf : ∀ i, (f i).natDegree = 2)
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0)
    (hsum : f 0 ^ 6 + f 1 ^ 6 + f 2 ^ 6 + f 3 ^ 6 = 0) :
    f 0 ^ 6 + f 1 ^ 6 = 0 ∨ f 0 ^ 6 + f 2 ^ 6 = 0 ∨ f 1 ^ 6 + f 2 ^ 6 = 0 := by
  have hf0 (i) : f i ≠ 0 := by intro h; have hi := hf i; simp [h] at hi
  have hfpos (i) : 0 < (f i).natDegree := by rw [hf]; decide
  have hnone (x) (h0 : (f 0).eval x = 0) (h1 : (f 1).eval x = 0)
      (h2 : (f 2).eval x = 0) (h3 : (f 3).eval x = 0) : False := by
    obtain ⟨i, hi⟩ := hroot x
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2
    · exact hi h3
  obtain ⟨a, b, c, hnonzero, hrel⟩ := exists_relation_of_wronskianThree_eq_zero
    (f 0 ^ 6) (f 1 ^ 6) (f 2 ^ 6) (quadratic_sixth_wronskian_eq_zero f hf hroot hsum)
  have hsingle (i : Fin 4) (a : K) (ha : a ≠ 0) : C a * f i ^ 6 ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 6 (hf0 i))
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      have hc : c ≠ 0 := by simpa [ha, hb] using hnonzero
      exact hsingle 2 c hc (by simpa [ha, hb] using hrel)
    have hc : c ≠ 0 := by
      intro hc
      exact hsingle 1 b hb (by simpa [ha, hc] using hrel)
    have hrel' : C b * f 1 ^ 6 + C c * f 2 ^ 6 = 0 := by simpa [ha] using hrel
    have hsum' : f 1 ^ 6 + f 2 ^ 6 + f 0 ^ 6 + f 3 ^ 6 = 0 := by linear_combination hsum
    exact Or.inr (Or.inr (pair_sixth_relation_cancels (f 1) (f 2) (f 0) (f 3)
      (hfpos 1) (hf0 0) (hf0 3)
      (fun x h1 h2 h0 h3 => hnone x h0 h1 h2 h3) hsum' b c hb hc hrel'))
  by_cases hb : b = 0
  · have hc : c ≠ 0 := by
      intro hc
      exact hsingle 0 a ha (by simpa [hb, hc] using hrel)
    have hrel' : C a * f 0 ^ 6 + C c * f 2 ^ 6 = 0 := by simpa [hb] using hrel
    have hsum' : f 0 ^ 6 + f 2 ^ 6 + f 1 ^ 6 + f 3 ^ 6 = 0 := by linear_combination hsum
    exact Or.inr (Or.inl (pair_sixth_relation_cancels (f 0) (f 2) (f 1) (f 3)
      (hfpos 0) (hf0 1) (hf0 3)
      (fun x h0 h2 h1 h3 => hnone x h0 h1 h2 h3) hsum' a c ha hc hrel'))
  by_cases hc : c = 0
  · have hrel' : C a * f 0 ^ 6 + C b * f 1 ^ 6 = 0 := by simpa [hc] using hrel
    exact Or.inl (pair_sixth_relation_cancels (f 0) (f 1) (f 2) (f 3)
      (hfpos 0) (hf0 2) (hf0 3) hnone hsum a b ha hb hrel')
  have hconstant := weighted_triple_sixth_degree_zero (f 0) (f 1) (f 2) (f 3)
    (hf0 0) (hf0 1) (hf0 2) hnone hsum a b c ha hb hc hrel
  rw [hf 0] at hconstant
  exact (by omega : False).elim

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticNormalization.lean` -/

namespace Geometry

open _root_.Polynomial
variable {K : Type*} [Field K]

lemma reflect_pow_of_natDegree_le (D n : ℕ) (p : K[X]) (hp : p.natDegree ≤ D) :
    reflect (D * n) (p ^ n) = (reflect D p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ, pow_succ,
        reflect_mul (p ^ n) p (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right n hp) hp,
        ih, pow_succ]

variable [IsAlgClosed K] [CharZero K]

/-- The degree-two cancellation argument is unchanged if some nonzero
coordinates have smaller affine degree, provided there is no common zero
at the parameter's point at infinity. -/
theorem quadratic_sixth_pair_cancellation_of_le (f : Fin 4 → K[X])
    (hf : ∀ i, (f i).natDegree ≤ 2) (hf0 : ∀ i, f i ≠ 0)
    (hinfty : ∃ i, (f i).natDegree = 2)
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0)
    (hsum : f 0 ^ 6 + f 1 ^ 6 + f 2 ^ 6 + f 3 ^ 6 = 0) :
    f 0 ^ 6 + f 1 ^ 6 = 0 ∨ f 0 ^ 6 + f 2 ^ 6 = 0 ∨ f 1 ^ 6 + f 2 ^ 6 = 0 := by
  classical
  have hprod : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hf0 i)
  obtain ⟨a, ha⟩ : ∃ a : K, (∏ i, f i).eval a ≠ 0 := by
    by_contra h
    push Not at h
    apply hprod
    apply Polynomial.funext
    intro a
    simpa using h a
  have hfa (i) : (f i).eval a ≠ 0 := by
    rw [eval_prod] at ha
    exact Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ i)
  let F : Fin 4 → K[X] := fun i => reflect 2 (taylor a (f i))
  have htdeg (i) : (taylor a (f i)).natDegree ≤ 2 := by rw [natDegree_taylor]; exact hf i
  have hFdeg (i) : (F i).natDegree = 2 := by
    have hupper : (F i).natDegree ≤ 2 :=
      natDegree_reflect_le.trans (max_le le_rfl (htdeg i))
    have hcoeff : (F i).coeff 2 ≠ 0 := by
      change (reflect 2 (taylor a (f i))).coeff 2 ≠ 0
      rw [coeff_reflect, show revAt 2 2 = 0 from rfl, taylor_coeff_zero]
      exact hfa i
    exact hupper.antisymm (le_natDegree_of_ne_zero hcoeff)
  have hFroot (x : K) : ∃ i, (F i).eval x ≠ 0 := by
    by_cases hx : x = 0
    · obtain ⟨i, hi⟩ := hinfty
      refine ⟨i, ?_⟩
      have hcoeff : (F i).eval 0 = (f i).leadingCoeff := by
        change (reflect 2 (taylor a (f i))).eval 0 = _
        rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero, ← hi, coeff_taylor_natDegree]
      rw [hx, hcoeff]
      exact leadingCoeff_ne_zero.mpr (hf0 i)
    · obtain ⟨i, hi⟩ := hroot (x⁻¹ + a)
      refine ⟨i, ?_⟩
      let : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero hx)
      have heq := eval₂_reflect_eq_zero_iff (RingHom.id K) (x⁻¹) 2 (taylor a (f i)) (htdeg i)
      simp only [invOf_eq_inv, inv_inv, eval₂_id, taylor_eval] at heq
      exact heq.not.mpr hi
  have hpow (i) : reflect 12 ((taylor a (f i)) ^ 6) = (F i) ^ 6 :=
    reflect_pow_of_natDegree_le 2 6 _ (htdeg i)
  have hFsum : F 0 ^ 6 + F 1 ^ 6 + F 2 ^ 6 + F 3 ^ 6 = 0 := by
    have h := congrArg (fun p : K[X] => reflect 12 (taylor a p)) hsum
    simpa only [map_add, taylor_pow, map_zero, reflect_add, hpow, reflect_zero] using h
  have hback (i j : Fin 4) (h : F i ^ 6 + F j ^ 6 = 0) : f i ^ 6 + f j ^ 6 = 0 := by
    apply (taylor_eq_zero a _).mp
    apply (reflect_eq_zero_iff (N := 12)).mp
    simpa only [map_add, taylor_pow, reflect_add, hpow] using h
  rcases quadratic_sixth_pair_cancellation F hFdeg hFroot hFsum with h | h | h
  · exact Or.inl (hback 0 1 h)
  · exact Or.inr (Or.inl (hback 0 2 h))
  · exact Or.inr (Or.inr (hback 1 2 h))

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/WeightedQuadratics.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

theorem weighted_quadratic_sixth_pair_cancellation (a : Fin 4 → K)
    (ha : ∀ i, a i ≠ 0) (f : Fin 4 → K[X])
    (hf : ∀ i, (f i).natDegree ≤ 2) (hf0 : ∀ i, f i ≠ 0)
    (hinfty : ∃ i, (f i).natDegree = 2)
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0)
    (hsum : C (a 0) * f 0 ^ 6 + C (a 1) * f 1 ^ 6 +
      C (a 2) * f 2 ^ 6 + C (a 3) * f 3 ^ 6 = 0) :
    C (a 0) * f 0 ^ 6 + C (a 1) * f 1 ^ 6 = 0 ∨
      C (a 0) * f 0 ^ 6 + C (a 2) * f 2 ^ 6 = 0 ∨
      C (a 1) * f 1 ^ 6 + C (a 2) * f 2 ^ 6 = 0 := by
  choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (a i) (by decide : 0 < 6)
  have hb0 (i) : b i ≠ 0 := by
    intro hi
    have h := hb i
    rw [hi, zero_pow (by decide)] at h
    exact ha i h.symm
  let g : Fin 4 → K[X] := fun i => C (b i) * f i
  have hgdeg (i) : (g i).natDegree = (f i).natDegree :=
    natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (hb0 i)) (f i)
  have hgp (i) : g i ^ 6 = C (a i) * f i ^ 6 := by
    dsimp only [g]
    rw [mul_pow, ← map_pow, hb]
  have hg0 (i) : g i ≠ 0 := mul_ne_zero (C_ne_zero.mpr (hb0 i)) (hf0 i)
  have hginfty : ∃ i, (g i).natDegree = 2 := by
    obtain ⟨i, hi⟩ := hinfty
    exact ⟨i, (hgdeg i).trans hi⟩
  have hgroot (x) : ∃ i, (g i).eval x ≠ 0 := by
    obtain ⟨i, hi⟩ := hroot x
    exact ⟨i, by simpa only [g, eval_mul, eval_C] using mul_ne_zero (hb0 i) hi⟩
  have hgsum : g 0 ^ 6 + g 1 ^ 6 + g 2 ^ 6 + g 3 ^ 6 = 0 := by
    simpa only [hgp] using hsum
  have h := quadratic_sixth_pair_cancellation_of_le g (fun i => (hgdeg i).trans_le (hf i))
    hg0 hginfty hgroot hgsum
  simpa only [hgp] using h

/-- In the sign pattern of the original sextic, every such quadratic
parametrization forces one of the three affine coordinate cancellations. -/
theorem diagonal_quadratic_sixth_pair_cancellation (c : K) (hc : c ≠ 0)
    (f : Fin 4 → K[X]) (hf : ∀ i, (f i).natDegree ≤ 2) (hf0 : ∀ i, f i ≠ 0)
    (hinfty : ∃ i, (f i).natDegree = 2)
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0)
    (hsum : f 0 ^ 6 + f 1 ^ 6 - f 2 ^ 6 - C c * f 3 ^ 6 = 0) :
    f 0 ^ 6 + f 1 ^ 6 = 0 ∨ f 0 ^ 6 - f 2 ^ 6 = 0 ∨ f 1 ^ 6 - f 2 ^ 6 = 0 := by
  have ha : ∀ i : Fin 4, ![(1 : K), 1, -1, -c] i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hc]
  have hsum' : C (1 : K) * f 0 ^ 6 + C 1 * f 1 ^ 6 +
      C (-1) * f 2 ^ 6 + C (-c) * f 3 ^ 6 = 0 := by
    simpa only [map_one, map_neg, one_mul, neg_mul, sub_eq_add_neg] using hsum
  have h := weighted_quadratic_sixth_pair_cancellation ![(1 : K), 1, -1, -c]
    ha f hf hf0 hinfty hroot hsum'
  simpa [sub_eq_add_neg] using h

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/PowerValues.lean` -/

/-- Nonnegative integral `d`th powers, regarded as a set of integers. -/
def PowerValues (d : ℕ) : Set ℤ := Set.range (fun n : ℕ => (n : ℤ) ^ d)

lemma even_power_range (d : ℕ) (hd : Even d) :
    Set.range (fun n : ℤ => n ^ d) = PowerValues d := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n.natAbs, by simp only [Int.natCast_natAbs, hd.pow_abs]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), rfl⟩

lemma sixth_power_value_range :
    Set.range (fun n : ℤ => (Polynomial.X ^ 6 : Polynomial ℤ).eval n) =
      PowerValues 6 := by
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    even_power_range 6 (by decide)

lemma sixth_power_natDegree : (Polynomial.X ^ 6 : Polynomial ℤ).natDegree = 6 := by
  simp

/-- The last gap below a positive `d + 1`st power is at least its `d`th power. -/
lemma power_gap_lower_bound (u v d : ℕ) (hvu : v < u) :
    u ^ d + v ^ (d + 1) ≤ u ^ (d + 1) := by
  have hp : v ^ d ≤ u ^ d := Nat.pow_le_pow_left hvu.le d
  calc
    u ^ d + v ^ (d + 1) = u ^ d + v * v ^ d := by ring
    _ ≤ u ^ d + v * u ^ d := Nat.add_le_add_left (Nat.mul_le_mul_left v hp) _
    _ = (v + 1) * u ^ d := by ring
    _ ≤ u * u ^ d := Nat.mul_le_mul_right _ hvu
    _ = u ^ (d + 1) := by ring

/-- In particular, unequal sixth powers have a fifth-power lower bound on
their separation. This bounds the witnesses in a bad-shift equation. -/
lemma sixth_power_separation (u v : ℕ) (hne : u ≠ v) :
    ((max u v : ℕ) : ℤ) ^ 5 ≤ |(u : ℤ) ^ 6 - (v : ℤ) ^ 6| := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have h : (v : ℤ) ^ 5 + (u : ℤ) ^ 6 ≤ (v : ℤ) ^ 6 := by
      exact_mod_cast power_gap_lower_bound v u 5 huv
    rw [max_eq_right huv.le]
    have hsign : (u : ℤ) ^ 6 - (v : ℤ) ^ 6 ≤ 0 := by
      have : 0 ≤ (v : ℤ) ^ 5 := by positivity
      omega
    rw [abs_of_nonpos hsign]
    omega
  · have h : (u : ℤ) ^ 5 + (v : ℤ) ^ 6 ≤ (u : ℤ) ^ 6 := by
      exact_mod_cast power_gap_lower_bound u v 5 hvu
    rw [max_eq_left hvu.le]
    have hsign : 0 ≤ (u : ℤ) ^ 6 - (v : ℤ) ^ 6 := by
      have : 0 ≤ (u : ℤ) ^ 5 := by positivity
      omega
    rw [abs_of_nonneg hsign]
    omega

/-! ### Upstream module `ErdosProblems/Erdos477/Tiling.lean` -/

/-- Uniqueness refers to the pair of summand values, not polynomial inputs. -/
def IsTiling (A B : Set ℤ) : Prop :=
  ∀ n : ℤ, ∃! p : ℤ × ℤ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n

/-- The translates of `B` with centers in `A` do not overlap. -/
def IsPacking (A B : Set ℤ) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a + b = a' + b' → a = a'

/-- The integer `n` lies in one of the translates. -/
def Covers (A B : Set ℤ) (n : ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, a + b = n

/-- The difference set of the set of values. -/
def DifferenceSet (B : Set ℤ) : Set ℤ :=
  {z | ∃ u ∈ B, ∃ v ∈ B, z = u - v}

lemma isTiling_iff (A B : Set ℤ) :
    IsTiling A B ↔ IsPacking A B ∧ ∀ n, Covers A B n := by
  constructor
  · intro h
    constructor
    · intro a ha a' ha' b hb b' hb' heq
      obtain ⟨p, _, hp⟩ := h (a + b)
      have h₁ := hp (a, b) ⟨ha, hb, rfl⟩
      have h₂ := hp (a', b') ⟨ha', hb', heq.symm⟩
      exact congrArg Prod.fst (h₁.trans h₂.symm)
    · intro n
      obtain ⟨⟨a, b⟩, ⟨ha, hb, heq⟩, _⟩ := h n
      exact ⟨a, ha, b, hb, heq⟩
  · rintro ⟨hp, hc⟩ n
    obtain ⟨a, ha, b, hb, heq⟩ := hc n
    refine ⟨(a, b), ⟨ha, hb, heq⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨ha', hb', heq'⟩
    have haa := hp a' ha' a ha b' hb' b hb (heq'.trans heq.symm)
    apply Prod.ext haa
    dsimp at haa heq' ⊢
    omega

lemma Covers.mono {A A' B : Set ℤ} {n : ℤ} (h : Covers A B n) (hsub : A ⊆ A') :
    Covers A' B n := by
  obtain ⟨a, ha, b, hb, heq⟩ := h
  exact ⟨a, hsub ha, b, hb, heq⟩

/-- The finite avoidance condition in the greedy criterion. -/
def FiniteAvoidance (B : Set ℤ) : Prop :=
  ∀ C : Finset ℤ, (∀ c ∈ C, c ∉ B) →
    ∃ b ∈ B, ∀ c ∈ C, c - b ∉ DifferenceSet B

lemma extend_finite_packing {B : Set ℤ} (hB : FiniteAvoidance B)
    (A : Finset ℤ) (hA : IsPacking (A : Set ℤ) B) (n : ℤ) :
    ∃ A' : Finset ℤ, A ⊆ A' ∧ IsPacking (A' : Set ℤ) B ∧ Covers (A' : Set ℤ) B n := by
  classical
  by_cases hc : Covers (A : Set ℤ) B n
  · exact ⟨A, Finset.Subset.refl A, hA, hc⟩
  let C := A.image (fun a => n - a)
  have hC : ∀ c ∈ C, c ∉ B := by
    intro c hcC hcB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hcC
    exact hc ⟨a, ha, n - a, hcB, by omega⟩
  obtain ⟨b, hb, havoid⟩ := hB C hC
  have hnew : ∀ a ∈ A, n - b - a ∉ DifferenceSet B := by
    intro a ha
    have h := havoid (n - a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    rwa [show n - b - a = n - a - b by ring]
  refine ⟨insert (n - b) A, Finset.subset_insert _ _, ?_, ?_⟩
  · intro a ha a' ha' u hu v hv heq
    simp only [Finset.mem_coe, Finset.mem_insert] at ha ha'
    rcases ha with rfl | ha <;> rcases ha' with rfl | ha'
    · rfl
    · exact False.elim (hnew a' ha' ⟨v, hv, u, hu, by omega⟩)
    · exact False.elim (hnew a ha ⟨u, hu, v, hv, by omega⟩)
    · exact hA a ha a' ha' u hu v hv heq
  · exact ⟨n - b, Finset.mem_insert_self _ _, b, hb, by omega⟩

/-- A countable increasing sequence of finite packings covers every integer.
This is the general greedy criterion; its hypothesis still has to be established
for any particular proposed tile. -/
theorem exists_tiling_of_finiteAvoidance {B : Set ℤ} (hB : FiniteAvoidance B) :
    ∃ A : Set ℤ, IsTiling A B := by
  classical
  let State := {A : Finset ℤ // IsPacking (A : Set ℤ) B}
  have step : ∀ A : State, ∀ n : ℤ,
      ∃ A' : State, A.val ⊆ A'.val ∧ Covers (A'.val : Set ℤ) B n := by
    intro A n
    obtain ⟨A', hsub, hpack, hcover⟩ := extend_finite_packing hB A.val A.property n
    exact ⟨⟨A', hpack⟩, hsub, hcover⟩
  choose next hnext using step
  let initial : State := ⟨∅, by simp [IsPacking]⟩
  let s : ℕ → State := fun k =>
    Nat.rec initial (fun k A => next A (Equiv.intEquivNat.symm k)) k
  have hs (k : ℕ) : (s k).val ⊆ (s (k + 1)).val ∧
      Covers ((s (k + 1)).val : Set ℤ) B (Equiv.intEquivNat.symm k) :=
    hnext (s k) (Equiv.intEquivNat.symm k)
  have hmono : Monotone (fun k => (s k).val) :=
    monotone_nat_of_le_succ (fun k => (hs k).1)
  let A : Set ℤ := {a | ∃ k, a ∈ (s k).val}
  refine ⟨A, (isTiling_iff A B).mpr ⟨?_, ?_⟩⟩
  · rintro a ⟨i, hi⟩ a' ⟨j, hj⟩ b hb b' hb' heq
    exact (s (max i j)).property a (hmono (le_max_left i j) hi)
      a' (hmono (le_max_right i j) hj) b hb b' hb' heq
  · intro n
    obtain ⟨k, rfl⟩ := Equiv.intEquivNat.symm.surjective n
    exact (hs k).2.mono (fun a ha => ⟨k + 1, ha⟩)

-- [propext, Classical.choice, Quot.sound]

/-! ### Upstream module `ErdosProblems/Erdos477/BadShifts.lean` -/

/-- The shifted sixth power is a difference of two nonnegative sixth powers. -/
def IsBadShift (c : ℤ) (t : ℕ) : Prop :=
  ∃ u v : ℕ, (t : ℤ) ^ 6 - c = (u : ℤ) ^ 6 - (v : ℤ) ^ 6

lemma mem_difference_iff_isBadShift (c : ℤ) (t : ℕ) :
    c - (t : ℤ) ^ 6 ∈ DifferenceSet (PowerValues 6) ↔ IsBadShift c t := by
  constructor
  · rintro ⟨x, ⟨u, rfl⟩, y, ⟨v, rfl⟩, heq⟩
    exact ⟨v, u, by dsimp at heq; omega⟩
  · rintro ⟨u, v, heq⟩
    exact ⟨(v : ℤ) ^ 6, ⟨v, rfl⟩, (u : ℤ) ^ 6, ⟨u, rfl⟩, by omega⟩

/-- The fifth power of either witness is bounded in terms of the shift.
This controls the range in which a counting argument must work. -/
lemma badShift_witness_bound {c : ℤ} {t : ℕ} (hc : c ∉ PowerValues 6)
    (hbad : IsBadShift c t) :
    ∃ u v : ℕ, (t : ℤ) ^ 6 - c = (u : ℤ) ^ 6 - (v : ℤ) ^ 6 ∧
      ((max u v : ℕ) : ℤ) ^ 5 ≤ (t : ℤ) ^ 6 + |c| := by
  obtain ⟨u, v, heq⟩ := hbad
  have hne : u ≠ v := by
    intro huv
    subst v
    apply hc
    exact ⟨t, by dsimp; omega⟩
  have hsep := sixth_power_separation u v hne
  rw [← heq] at hsep
  refine ⟨u, v, heq, hsep.trans ?_⟩
  calc
    |(t : ℤ) ^ 6 - c| ≤ |(t : ℤ) ^ 6| + |c| := abs_sub _ _
    _ = (t : ℤ) ^ 6 + |c| := by rw [abs_of_nonneg (by positivity)]

/-! ### Upstream module `ErdosProblems/Erdos477/Diagonal.lean` -/

/-- The affine diagonal equation associated with a bad shift. -/
def DiagonalPoint (c : ℤ) (u x y : ℕ) : Prop :=
  (u : ℤ) ^ 6 + (y : ℤ) ^ 6 - (x : ℤ) ^ 6 - c = 0

/-- None of the six individual pair-cancellation equations can hold at a
selected point. These are exactly the equations examined on page 3. -/
theorem diagonalPoint_no_cancellation {c : ℤ} {u x y : ℕ}
    (hc : c ∉ PowerValues 6) (hu : 1 ≤ u) (hp : DiagonalPoint c u x y) :
    (u : ℤ) ^ 6 + (y : ℤ) ^ 6 ≠ 0 ∧
    (u : ℤ) ^ 6 - (x : ℤ) ^ 6 ≠ 0 ∧
    (u : ℤ) ^ 6 - c ≠ 0 ∧
    (y : ℤ) ^ 6 - (x : ℤ) ^ 6 ≠ 0 ∧
    (y : ℤ) ^ 6 - c ≠ 0 ∧
    -(x : ℤ) ^ 6 - c ≠ 0 := by
  have hu0 : 0 < (u : ℤ) ^ 6 := by positivity
  have hy0 : 0 ≤ (y : ℤ) ^ 6 := by positivity
  have huc : (u : ℤ) ^ 6 ≠ c := fun h => hc ⟨u, h⟩
  have hyc : (y : ℤ) ^ 6 ≠ c := fun h => hc ⟨y, h⟩
  unfold DiagonalPoint at hp
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticPoints.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

lemma three_weighted_sixth_degrees_zero (p q r : K[X])
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hroot : ∀ x, p.eval x = 0 → q.eval x = 0 → r.eval x = 0 → False)
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : C a * p ^ 6 + C b * q ^ 6 + C c * r ^ 6 = 0) :
    p.natDegree = 0 ∧ q.natDegree = 0 ∧ r.natDegree = 0 := by
  have hcop : IsCoprime p q := isCoprime_of_no_common_root p q (by
    intro x hpx hqx
    have heval := congrArg (Polynomial.eval x) hsum
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_zero, hpx, hqx,
      zero_pow (by decide : 6 ≠ 0), mul_zero, zero_add] at heval
    exact hroot x hpx hqx ((pow_eq_zero_iff (by decide)).mp
      ((mul_eq_zero.mp heval).resolve_left hc)))
  exact Polynomial.flt_catalan (by decide : 6 ≠ 0) (by decide : 6 ≠ 0)
    (by decide : 6 ≠ 0) (by decide) (by norm_num : (6 : K) ≠ 0)
    (by norm_num : (6 : K) ≠ 0) (by norm_num : (6 : K) ≠ 0)
    hp hq hr hcop ha hb hc hsum

/-- Coordinates one and two may vanish identically. The first and last
coordinates suffice to rule out constant parametrizations and handle these cases. -/
theorem diagonal_quadratic_cancellation_of_outer_ne_zero (c : K) (hc : c ≠ 0)
    (f : Fin 4 → K[X]) (hf : ∀ i, (f i).natDegree ≤ 2)
    (hf0 : f 0 ≠ 0) (hf3 : f 3 ≠ 0) (hinfty : ∃ i, (f i).natDegree = 2)
    (hroot : ∀ x : K, ∃ i, (f i).eval x ≠ 0)
    (hsum : f 0 ^ 6 + f 1 ^ 6 - f 2 ^ 6 - C c * f 3 ^ 6 = 0) :
    f 0 ^ 6 + f 1 ^ 6 = 0 ∨ f 0 ^ 6 - f 2 ^ 6 = 0 ∨ f 1 ^ 6 - f 2 ^ 6 = 0 := by
  have hnone (x) (h0 : (f 0).eval x = 0) (h1 : (f 1).eval x = 0)
      (h2 : (f 2).eval x = 0) (h3 : (f 3).eval x = 0) : False := by
    obtain ⟨i, hi⟩ := hroot x
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2
    · exact hi h3
  have hnonconstant : ¬ (∀ i, (f i).natDegree = 0) := by
    intro h
    obtain ⟨i, hi⟩ := hinfty
    rw [h i] at hi
    omega
  by_cases hf1 : f 1 = 0
  · by_cases hf2 : f 2 = 0
    · exact Or.inr (Or.inr (by simp [hf1, hf2]))
    · have hsum' : C (1 : K) * f 0 ^ 6 + C (-1) * f 2 ^ 6 + C (-c) * f 3 ^ 6 = 0 := by
        simpa [hf1, sub_eq_add_neg] using hsum
      have hd := three_weighted_sixth_degrees_zero (f 0) (f 2) (f 3) hf0 hf2 hf3
        (fun x h0 h2 h3 => hnone x h0 (by simp [hf1]) h2 h3)
        1 (-1) (-c) one_ne_zero (by norm_num) (neg_ne_zero.mpr hc) hsum'
      exact (hnonconstant (by intro i; fin_cases i <;> simp [hf1, hd.1, hd.2.1, hd.2.2])).elim
  by_cases hf2 : f 2 = 0
  · have hsum' : C (1 : K) * f 0 ^ 6 + C 1 * f 1 ^ 6 + C (-c) * f 3 ^ 6 = 0 := by
      simpa [hf2, sub_eq_add_neg] using hsum
    have hd := three_weighted_sixth_degrees_zero (f 0) (f 1) (f 3) hf0 hf1 hf3
      (fun x h0 h1 h3 => hnone x h0 h1 (by simp [hf2]) h3)
      1 1 (-c) one_ne_zero one_ne_zero (neg_ne_zero.mpr hc) hsum'
    exact (hnonconstant (by intro i; fin_cases i <;> simp [hf2, hd.1, hd.2.1, hd.2.2])).elim
  apply diagonal_quadratic_sixth_pair_cancellation c hc f hf _ hinfty hroot hsum
  intro i
  fin_cases i
  · exact hf0
  · exact hf1
  · exact hf2
  · exact hf3

/-- The integer points selected in the bad-shift argument cannot occur on a
base-point-free quadratic parametrization of the projective sextic. -/
theorem no_selected_point_on_quadratic_parametrization (c : ℤ) (hc : c ∉ PowerValues 6)
    (u x y : ℕ) (hu : 1 ≤ u) (hpoint : DiagonalPoint c u x y)
    (f : Fin 4 → K[X]) (hf : ∀ i, (f i).natDegree ≤ 2)
    (hinfty : ∃ i, (f i).natDegree = 2)
    (hroot : ∀ z : K, ∃ i, (f i).eval z ≠ 0)
    (hsum : f 0 ^ 6 + f 1 ^ 6 - f 2 ^ 6 - C (c : K) * f 3 ^ 6 = 0)
    (t d : K) (hd : d ≠ 0)
    (hval : (f 0).eval t = d * u ∧ (f 1).eval t = d * y ∧
      (f 2).eval t = d * x ∧ (f 3).eval t = d) : False := by
  have hc0 : c ≠ 0 := by
    intro h
    apply hc
    exact ⟨0, by simp [h]⟩
  have hf0 : f 0 ≠ 0 := by
    intro h
    have heq := hval.1
    rw [h, eval_zero] at heq
    have huK : (u : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hd huK heq.symm
  have hf3 : f 3 ≠ 0 := by
    intro h
    have heq := hval.2.2.2
    rw [h, eval_zero] at heq
    exact hd heq.symm
  have hcancel := diagonal_quadratic_cancellation_of_outer_ne_zero (c : K)
    (by exact_mod_cast hc0) f hf hf0 hf3 hinfty hroot hsum
  have hno := diagonalPoint_no_cancellation hc hu hpoint
  rcases hcancel with h | h | h
  · have heq := congrArg (Polynomial.eval t) h
    simp only [eval_add, eval_pow, eval_zero, hval.1, hval.2.1, mul_pow, ← mul_add] at heq
    have hK := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 6 hd)
    apply hno.1
    exact_mod_cast hK
  · have heq := congrArg (Polynomial.eval t) h
    simp only [eval_sub, eval_pow, eval_zero, hval.1, hval.2.2.1, mul_pow, ← mul_sub] at heq
    have hK := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 6 hd)
    apply hno.2.1
    exact_mod_cast hK
  · have heq := congrArg (Polynomial.eval t) h
    simp only [eval_sub, eval_pow, eval_zero, hval.2.1, hval.2.2.1, mul_pow, ← mul_sub] at heq
    have hK := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 6 hd)
    apply hno.2.2.2.1
    exact_mod_cast hK

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SmallParametrizations.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- A linear parametrization can be composed with a quadratic parameter
change, preserving the selected point and absence of common coordinate zeroes. -/
theorem no_selected_point_on_small_parametrization (c : ℤ) (hc : c ∉ PowerValues 6)
    (u x y : ℕ) (hu : 1 ≤ u) (hpoint : DiagonalPoint c u x y)
    (f : Fin 4 → K[X]) (hf : ∀ i, (f i).natDegree ≤ 2)
    (hnonconstant : ∃ i, 0 < (f i).natDegree)
    (hroot : ∀ z : K, ∃ i, (f i).eval z ≠ 0)
    (hsum : f 0 ^ 6 + f 1 ^ 6 - f 2 ^ 6 - C (c : K) * f 3 ^ 6 = 0)
    (t d : K) (hd : d ≠ 0)
    (hval : (f 0).eval t = d * u ∧ (f 1).eval t = d * y ∧
      (f 2).eval t = d * x ∧ (f 3).eval t = d) : False := by
  by_cases htwo : ∃ i, (f i).natDegree = 2
  · exact no_selected_point_on_quadratic_parametrization c hc u x y hu hpoint f hf htwo
      hroot hsum t d hd hval
  have hlinear (i) : (f i).natDegree ≤ 1 := by
    have hbound := hf i
    have hne : (f i).natDegree ≠ 2 := fun h => htwo ⟨i, h⟩
    omega
  obtain ⟨j, hj⟩ := hnonconstant
  have hj1 : (f j).natDegree = 1 := by have h := hlinear j; omega
  let q : K[X] := X ^ 2 + C t
  let g := fun i => (f i).comp q
  have hq : q.natDegree = 2 := natDegree_X_pow_add_C
  have hg (i) : (g i).natDegree ≤ 2 := by
    rw [show (g i).natDegree = (f i).natDegree * q.natDegree from natDegree_comp, hq]
    have h := hlinear i
    omega
  have hgj : (g j).natDegree = 2 := by
    rw [show (g j).natDegree = (f j).natDegree * q.natDegree from natDegree_comp, hj1, hq]
  have hgroot (z : K) : ∃ i, (g i).eval z ≠ 0 := by
    obtain ⟨i, hi⟩ := hroot (q.eval z)
    exact ⟨i, by simpa only [g, eval_comp] using hi⟩
  have hgsum : g 0 ^ 6 + g 1 ^ 6 - g 2 ^ 6 - C (c : K) * g 3 ^ 6 = 0 := by
    have h := congrArg (compRingHom q) hsum
    simpa only [map_sub, map_add, map_mul, map_pow, map_zero,
      coe_compRingHom_apply, C_comp, g] using h
  have hgval : (g 0).eval 0 = d * u ∧ (g 1).eval 0 = d * y ∧
      (g 2).eval 0 = d * x ∧ (g 3).eval 0 = d := by
    simpa [g, q] using hval
  exact no_selected_point_on_quadratic_parametrization c hc u x y hu hpoint g hg ⟨j, hgj⟩
    hgroot hgsum 0 d hd hgval

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/ProperSexticProjection.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

theorem natDegree_sextic_lift_le (a c : K) (ha : 1 + a ^ 6 ≠ 0)
    (u t x w : K[X]) (D : ℕ)
    (ht : t.natDegree ≤ D) (hx : x.natDegree ≤ D) (hw : w.natDegree ≤ D)
    (heq : u ^ 6 + (t - C a * u) ^ 6 - x ^ 6 = C c * w ^ 6) :
    u.natDegree ≤ D := by
  by_contra h
  have hn : D < u.natDegree := Nat.lt_of_not_ge h
  have hu : u ≠ 0 := by intro hzero; rw [hzero, natDegree_zero] at hn; omega
  have htn := ht.trans_lt hn
  have hxn := hx.trans_lt hn
  have hwn := hw.trans_lt hn
  have hyv : (t - C a * u).natDegree ≤ u.natDegree :=
    (natDegree_sub_le _ _).trans (max_le htn.le (natDegree_C_mul_le _ _))
  have htop := congrArg (fun p : K[X] => p.coeff (6 * u.natDegree)) heq
  rw [coeff_sub, coeff_add, coeff_C_mul,
    coeff_pow_of_natDegree_le (le_refl u.natDegree),
    coeff_pow_of_natDegree_le hyv,
    coeff_pow_of_natDegree_le hxn.le,
    coeff_pow_of_natDegree_le hwn.le,
    coeff_eq_zero_of_natDegree_lt hxn, coeff_eq_zero_of_natDegree_lt hwn,
    coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt htn] at htop
  have hmul : u.leadingCoeff ^ 6 * (1 + a ^ 6) = 0 := by
    calc
      _ = u.coeff u.natDegree ^ 6 + (0 - a * u.coeff u.natDegree) ^ 6 -
          0 ^ 6 - c * 0 ^ 6 := by rw [coeff_natDegree]; ring
      _ = 0 := sub_eq_zero.mpr htop
  exact (mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hu)) ha) hmul

lemma proper_nat_slope [CharZero K] (a : ℕ) : 1 + (a : K) ^ 6 ≠ 0 := by
  have h : (1 : ℕ) + a ^ 6 ≠ 0 := by omega
  exact_mod_cast h

/-- Once a rational lift has been shown polynomial, its degree cannot
exceed that of the projected homogeneous coordinates. -/
theorem quadratic_sextic_lift_degree (a : ℕ) (c : K)
    [CharZero K] (u t x w : K[X])
    (ht : t.natDegree ≤ 2) (hx : x.natDegree ≤ 2) (hw : w.natDegree ≤ 2)
    (heq : u ^ 6 + (t - C (a : K) * u) ^ 6 - x ^ 6 = C c * w ^ 6) :
    u.natDegree ≤ 2 ∧ (t - C (a : K) * u).natDegree ≤ 2 := by
  have hu := natDegree_sextic_lift_le (a : K) c (proper_nat_slope a) u t x w 2 ht hx hw heq
  exact ⟨hu, (natDegree_sub_le _ _).trans (max_le ht ((natDegree_C_mul_le _ _).trans hu))⟩

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/RationalSexticLift.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def sexticProjectionEquation (a c : K) (t x w : K[X]) : K[X][X] :=
  X ^ 6 + (C t - C (C a) * X) ^ 6 - C (x ^ 6 + C c * w ^ 6)

lemma natDegree_sexticProjectionEquation (a c : K) (t x w : K[X]) :
    (sexticProjectionEquation a c t x w).natDegree ≤ 6 := by
  have hlin : (C t - C (C a) * X : K[X][X]).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (by simpa using natDegree_pow_le_of_le 6 hlin)
  · simp only [natDegree_C]
    omega

lemma coeff_sexticProjectionEquation_six (a c : K) (t x w : K[X]) :
    (sexticProjectionEquation a c t x w).coeff 6 = C (1 + a ^ 6) := by
  have hlin : (C t - C (C a) * X : K[X][X]).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have hpow := coeff_pow_of_natDegree_le (m := 6) hlin
  norm_num only [mul_one, coeff_sub, coeff_C, coeff_C_mul, coeff_X, if_false,
    zero_sub, one_mul, mul_one] at hpow
  simp only [sexticProjectionEquation, coeff_sub, coeff_add, coeff_X_pow, coeff_C]
  norm_num only [if_true, if_false]
  rw [hpow]
  norm_num [neg_pow]

lemma monic_normalized_sexticProjectionEquation (a c : K) (ha : 1 + a ^ 6 ≠ 0)
    (t x w : K[X]) :
    (C (C ((1 + a ^ 6)⁻¹)) * sexticProjectionEquation a c t x w).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 6
  · exact (natDegree_C_mul_le _ _).trans (natDegree_sexticProjectionEquation a c t x w)
  · rw [coeff_C_mul, coeff_sexticProjectionEquation_six, ← map_mul, inv_mul_cancel₀ ha, map_one]

/-- A proper projection has a monic equation for the missing coordinate.
Since `K[T]` is integrally closed, a rational solution has no finite poles. -/
theorem exists_polynomial_sextic_lift (a c : K) (ha : 1 + a ^ 6 ≠ 0)
    (t x w : K[X]) (r : RatFunc K)
    (heq : r ^ 6 + (algebraMap K[X] (RatFunc K) t -
        algebraMap K[X] (RatFunc K) (C a) * r) ^ 6 -
        algebraMap K[X] (RatFunc K) x ^ 6 =
      algebraMap K[X] (RatFunc K) (C c) * algebraMap K[X] (RatFunc K) w ^ 6) :
    ∃ u : K[X], algebraMap K[X] (RatFunc K) u = r ∧
      u ^ 6 + (t - C a * u) ^ 6 - x ^ 6 = C c * w ^ 6 := by
  let F := C (C ((1 + a ^ 6)⁻¹)) * sexticProjectionEquation a c t x w
  have hint : IsIntegral K[X] r := by
    refine ⟨F, monic_normalized_sexticProjectionEquation a c ha t x w, ?_⟩
    change aeval r F = 0
    simp only [F, sexticProjectionEquation, map_mul, map_sub, map_add, map_pow,
      aeval_C, aeval_X]
    have heq' : r ^ 6 + (algebraMap K[X] (RatFunc K) t -
        algebraMap K[X] (RatFunc K) (C a) * r) ^ 6 -
        (algebraMap K[X] (RatFunc K) x ^ 6 +
          algebraMap K[X] (RatFunc K) (C c) * algebraMap K[X] (RatFunc K) w ^ 6) = 0 := by
      linear_combination heq
    rw [heq', mul_zero]
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨u, hu, ?_⟩
  apply (IsFractionRing.injective K[X] (RatFunc K))
  simpa only [map_sub, map_add, map_mul, map_pow, hu] using heq

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PlaneQuadratic.lean` -/

namespace Geometry

noncomputable def planeExponent (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] lemma planeExponent_zero (a b : ℕ) : planeExponent a b 0 = a := by
  simp [planeExponent]

@[simp] lemma planeExponent_one (a b : ℕ) : planeExponent a b 1 = b := by
  simp [planeExponent]

noncomputable def quadraticExponent (i : Fin 6) : Fin 2 →₀ ℕ :=
  ![planeExponent 2 0, planeExponent 1 1, planeExponent 0 2,
    planeExponent 1 0, planeExponent 0 1, planeExponent 0 0] i

lemma quadraticExponent_injective : Function.Injective quadraticExponent := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [quadraticExponent, Finsupp.ext_iff, Fin.forall_fin_two]

lemma exists_quadraticExponent (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 ≤ 2) :
    ∃ i : Fin 6, quadraticExponent i = m := by
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  simp only [quadraticExponent, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finsupp.ext_iff, Fin.forall_fin_two, planeExponent_zero, planeExponent_one]
  omega

variable {R : Type*} [CommRing R]

noncomputable def planeQuadratic (a : Fin 6 → R) : MvPolynomial (Fin 2) R :=
  ∑ i, MvPolynomial.monomial (quadraticExponent i) (a i)

lemma coeff_planeQuadratic (a : Fin 6 → R) (i : Fin 6) :
    (planeQuadratic a).coeff (quadraticExponent i) = a i := by
  classical
  simp [planeQuadratic, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    quadraticExponent_injective.eq_iff]

lemma totalDegree_planeQuadratic (a : Fin 6 → R) : (planeQuadratic a).totalDegree ≤ 2 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  change (quadraticExponent i).sum (fun _ n => n) ≤ 2
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> norm_num [quadraticExponent]

theorem eq_planeQuadratic_of_totalDegree_le (P : MvPolynomial (Fin 2) R)
    (hP : P.totalDegree ≤ 2) :
    P = planeQuadratic (fun i => P.coeff (quadraticExponent i)) := by
  classical
  ext m
  by_cases hm : m 0 + m 1 ≤ 2
  · obtain ⟨i, rfl⟩ := exists_quadraticExponent m hm
    exact (coeff_planeQuadratic (fun j => P.coeff (quadraticExponent j)) i).symm
  · have hzero (Q : MvPolynomial (Fin 2) R) (hQ : Q.totalDegree ≤ 2) : Q.coeff m = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      change Q.totalDegree < m.sum (fun _ n => n)
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      omega
    rw [hzero P hP, hzero _ (totalDegree_planeQuadratic _)]

lemma planeQuadratic_eq (a : Fin 6 → R) :
    planeQuadratic a = MvPolynomial.C (a 0) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (a 1) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (a 2) * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (a 3) * MvPolynomial.X 0 +
      MvPolynomial.C (a 4) * MvPolynomial.X 1 + MvPolynomial.C (a 5) := by
  simp only [planeQuadratic, MvPolynomial.monomial_eq]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [Fin.sum_univ_succ, quadraticExponent, mul_assoc, add_assoc]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/ConicParametrization.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def conicNumerator (d e : K) : K[X] := -(C d + C e * X)

noncomputable def conicDenominator (a b c : K) : K[X] := C a + C b * X + C c * X ^ 2

noncomputable def conicCoordinates (a b c d e : K) : Fin 3 → K[X] :=
  ![conicNumerator d e, X * conicNumerator d e, conicDenominator a b c]

lemma degree_conicNumerator (d e : K) : (conicNumerator d e).natDegree ≤ 1 := by
  rw [conicNumerator, natDegree_neg]
  exact (natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

lemma degree_conicDenominator (a b c : K) : (conicDenominator a b c).natDegree ≤ 2 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  · exact (natDegree_C_mul_le _ _).trans (by simp)

lemma degree_conicCoordinates (a b c d e : K) (i : Fin 3) :
    (conicCoordinates a b c d e i).natDegree ≤ 2 := by
  fin_cases i
  · exact (degree_conicNumerator d e).trans (by decide)
  · exact (natDegree_mul_le.trans (Nat.add_le_add (by simp) (degree_conicNumerator d e)))
  · exact degree_conicDenominator a b c

lemma conicCoordinates_identity (a b c d e : K) :
    C a * (conicCoordinates a b c d e 0) ^ 2 +
      C b * conicCoordinates a b c d e 0 * conicCoordinates a b c d e 1 +
      C c * (conicCoordinates a b c d e 1) ^ 2 +
      C d * conicCoordinates a b c d e 0 * conicCoordinates a b c d e 2 +
      C e * conicCoordinates a b c d e 1 * conicCoordinates a b c d e 2 = 0 := by
  change C a * conicNumerator d e ^ 2 + C b * conicNumerator d e * (X * conicNumerator d e) +
    C c * (X * conicNumerator d e) ^ 2 +
    C d * conicNumerator d e * conicDenominator a b c +
    C e * (X * conicNumerator d e) * conicDenominator a b c = 0
  dsimp only [conicNumerator, conicDenominator]
  ring

lemma conicCoordinates_no_common_root (a b c d e : K)
    (h : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0) (r : K) :
    ¬ ∀ i, (conicCoordinates a b c d e i).eval r = 0 := by
  intro hr
  have h0 := hr 0
  have h2 := hr 2
  simp [conicCoordinates, conicNumerator, conicDenominator] at h0 h2
  apply h
  linear_combination e ^ 2 * h2 + (b * e + c * (e * r - d)) * h0

lemma conicCoordinates_degree_two (a b c d e : K) (he : e ≠ 0) :
    (conicCoordinates a b c d e 1).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (degree_conicCoordinates a b c d e 1)
  have hcoeff : (conicCoordinates a b c d e 1).coeff 2 = -e := by
    change (X * -(C d + C e * X) : K[X]).coeff 2 = -e
    have hexpand : (X * -(C d + C e * X) : K[X]) = -(C d * X) - C e * X ^ 2 := by ring
    rw [hexpand, coeff_sub, coeff_neg]
    norm_num [coeff_C_mul_X, coeff_C_mul_X_pow]
  rw [hcoeff]
  exact neg_ne_zero.mpr he

lemma conicCoordinates_at_base (a b c d e : K) (he : e ≠ 0)
    (h : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0) :
    ∃ v : K, v ≠ 0 ∧
      (conicCoordinates a b c d e 0).eval (-d / e) = 0 ∧
      (conicCoordinates a b c d e 1).eval (-d / e) = 0 ∧
      (conicCoordinates a b c d e 2).eval (-d / e) = v := by
  have hnum : (conicNumerator d e).eval (-d / e) = 0 := by
    simp only [conicNumerator, eval_neg, eval_add, eval_C, eval_mul, eval_X]
    field_simp
    ring
  refine ⟨(conicDenominator a b c).eval (-d / e), ?_, hnum, ?_, rfl⟩
  · intro hden
    apply conicCoordinates_no_common_root a b c d e h (-d / e)
    intro i
    fin_cases i
    · exact hnum
    · change (X * conicNumerator d e).eval (-d / e) = 0
      rw [eval_mul, hnum, mul_zero]
    · exact hden
  · change (X * conicNumerator d e).eval (-d / e) = 0
    rw [eval_mul, hnum, mul_zero]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/ConicIrreducible.lean` -/

namespace Geometry

variable {K : Type*} [Field K]

theorem irreducible_quadratic_no_radial_line (a b c d e s : K)
    (hP : Irreducible (planeQuadratic ![a, b, c, d, e, 0]))
    (hdegree : (planeQuadratic ![a, b, c, d, e, 0]).totalDegree = 2)
    (hlinear : d + e * s = 0) : a + b * s + c * s ^ 2 ≠ 0 := by
  intro hquadratic
  let L : MvPolynomial (Fin 2) K := MvPolynomial.X 1 - MvPolynomial.C s * MvPolynomial.X 0
  let G : MvPolynomial (Fin 2) K := MvPolynomial.C c * MvPolynomial.X 1 +
    MvPolynomial.C (b + c * s) * MvPolynomial.X 0 + MvPolynomial.C e
  have ha : a = -b * s - c * s ^ 2 := by linear_combination hquadratic
  have hd : d = -e * s := by linear_combination hlinear
  have hfactor : planeQuadratic ![a, b, c, d, e, 0] = L * G := by
    rw [planeQuadratic_eq]
    change MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c * MvPolynomial.X 1 ^ 2 + MvPolynomial.C d * MvPolynomial.X 0 +
      MvPolynomial.C e * MvPolynomial.X 1 + MvPolynomial.C 0 = L * G
    rw [ha, hd]
    simp only [MvPolynomial.C_0, map_sub, map_mul, map_pow, map_neg, L, G, map_add]
    ring
  have hLunit : ¬ IsUnit L := by
    intro h
    have hmap := h.map (MvPolynomial.eval (fun _ : Fin 2 => (0 : K)))
    simp [L] at hmap
  have hGunit : IsUnit G := (hP.isUnit_or_isUnit hfactor).resolve_left hLunit
  have hGdegree : G.totalDegree = 0 :=
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hGunit).2
  have hLdegree : L.totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · simp
    · simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using
        MvPolynomial.totalDegree_mul (MvPolynomial.C s) (MvPolynomial.X (0 : Fin 2))
  have hupper := MvPolynomial.totalDegree_mul L G
  rw [← hfactor, hdegree, hGdegree, add_zero] at hupper
  omega

theorem irreducible_quadratic_parameter_discriminant (a b c d e : K) (he : e ≠ 0)
    (hP : Irreducible (planeQuadratic ![a, b, c, d, e, 0]))
    (hdegree : (planeQuadratic ![a, b, c, d, e, 0]).totalDegree = 2) :
    a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := by
  intro hdisc
  let s := -d / e
  have hlinear : d + e * s = 0 := by dsimp only [s]; field_simp; ring
  have hidentity : e ^ 2 * (a + b * s + c * s ^ 2) =
      a * e ^ 2 - b * d * e + c * d ^ 2 +
        (b * e + c * (e * s - d)) * (d + e * s) := by ring
  rw [hdisc, hlinear, mul_zero, add_zero] at hidentity
  have hquadratic := (mul_eq_zero.mp hidentity).resolve_left (pow_ne_zero _ he)
  exact irreducible_quadratic_no_radial_line a b c d e s hP hdegree hlinear hquadratic

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/LinearSubstitution.lean` -/

namespace Geometry

variable {σ τ R : Type*} [CommSemiring R]

lemma totalDegree_linear_substitution (g : σ → MvPolynomial τ R)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (MvPolynomial.eval₂Hom MvPolynomial.C g P).totalDegree ≤ P.totalDegree := by
  classical
  let φ := MvPolynomial.eval₂Hom MvPolynomial.C g
  have hmap : φ P = ∑ m ∈ P.support, φ (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  change (φ P).totalDegree ≤ P.totalDegree
  rw [hmap]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  simp only [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  have hprod : (m.prod (fun i e => g i ^ e)).totalDegree ≤ m.sum (fun _ e => e) := by
    dsimp only [Finsupp.prod, Finsupp.sum]
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (MvPolynomial.totalDegree_pow _ _).trans
    simpa only [mul_one] using Nat.mul_le_mul_left (m i) (hg i)
  have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff m))
    (m.prod (fun i e => g i ^ e))
  simp only [MvPolynomial.totalDegree_C, zero_add] at hmul
  exact hmul.trans (hprod.trans (MvPolynomial.le_totalDegree hm))

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PlaneTranslation.lean` -/

namespace Geometry

variable {K : Type*} [Field K]

noncomputable def planeTranslate (b : Fin 2 → K) :
    MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (b i))

@[simp] lemma planeTranslate_C (b : Fin 2 → K) (c : K) :
    planeTranslate b (MvPolynomial.C c) = MvPolynomial.C c := by simp [planeTranslate]

@[simp] lemma planeTranslate_X (b : Fin 2 → K) (i : Fin 2) :
    planeTranslate b (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (b i) := by
  simp [planeTranslate]

lemma planeTranslate_comp_neg (b : Fin 2 → K) :
    (planeTranslate b).comp (planeTranslate (-b)) = RingHom.id _ := by
  ext i : 2
  · simp
  · simp

noncomputable def planeTranslateEquiv (b : Fin 2 → K) :
    MvPolynomial (Fin 2) K ≃+* MvPolynomial (Fin 2) K :=
  { toFun := fun P => planeTranslate b P
    invFun := fun P => planeTranslate (-b) P
    left_inv := fun P => by
      have h := congrArg (fun f : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K => f P)
        (planeTranslate_comp_neg (-b))
      simpa only [neg_neg, RingHom.comp_apply, RingHom.id_apply] using h
    right_inv := fun P => congrArg
      (fun f : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K => f P)
      (planeTranslate_comp_neg b)
    map_mul' := (planeTranslate b).map_mul
    map_add' := (planeTranslate b).map_add }

lemma totalDegree_planeTranslate_le (b : Fin 2 → K) (P : MvPolynomial (Fin 2) K) :
    (planeTranslate b P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_linear_substitution
  intro i
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp)

lemma totalDegree_planeTranslate (b : Fin 2 → K) (P : MvPolynomial (Fin 2) K) :
    (planeTranslate b P).totalDegree = P.totalDegree := by
  apply (totalDegree_planeTranslate_le b P).antisymm
  have h := totalDegree_planeTranslate_le (-b) (planeTranslate b P)
  have hinv := (planeTranslateEquiv b).left_inv P
  change planeTranslate (-b) (planeTranslate b P) = P at hinv
  rwa [hinv] at h

lemma eval_planeTranslate (b z : Fin 2 → K) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval z (planeTranslate b P) = MvPolynomial.eval (z + b) P := by
  have hhom : (MvPolynomial.eval z).comp (planeTranslate b) = MvPolynomial.eval (z + b) := by
    ext i : 2
    · simp
    · simp
  exact congrArg (fun f : MvPolynomial (Fin 2) K →+* K => f P) hhom

lemma irreducible_planeTranslate (b : Fin 2 → K) (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) : Irreducible (planeTranslate b P) :=
  (MulEquiv.irreducible_iff (planeTranslateEquiv b)).mpr hP

lemma pderiv_planeTranslate (b : Fin 2 → K) (P : MvPolynomial (Fin 2) K) (i : Fin 2) :
    MvPolynomial.pderiv i (planeTranslate b P) = planeTranslate b (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
      by_cases h : i = j
      · subst j
        simp [hp, mul_comm, add_comm]
      · simp [hp, h, mul_comm]

lemma coeff_zero_planeTranslate (b : Fin 2 → K) (P : MvPolynomial (Fin 2) K) :
    (planeTranslate b P).coeff 0 = MvPolynomial.eval b P := by
  have h := eval_planeTranslate b 0 P
  simpa only [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, zero_add] using h

lemma coeff_linear_planeTranslate (b : Fin 2 → K) (P : MvPolynomial (Fin 2) K) (i : Fin 2) :
    (planeTranslate b P).coeff (Finsupp.single i 1) =
      MvPolynomial.eval b (MvPolynomial.pderiv i P) := by
  have h := coeff_zero_planeTranslate b (MvPolynomial.pderiv i P)
  rw [← pderiv_planeTranslate, MvPolynomial.coeff_pderiv] at h
  simpa only [zero_add, Finsupp.zero_apply, Nat.cast_zero, Nat.cast_one, mul_one] using h

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/CenteredConic.lean` -/

namespace Geometry

variable {K : Type*} [Field K]

theorem exists_centered_conic_coefficients (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hdegree : P.totalDegree = 2)
    (z : Fin 2 → K) (hroot : MvPolynomial.eval z P = 0)
    (hgradient : MvPolynomial.eval z (MvPolynomial.pderiv 1 P) ≠ 0) :
    ∃ a b c d e : K, e ≠ 0 ∧ a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 ∧
      planeTranslate z P = planeQuadratic ![a, b, c, d, e, 0] := by
  let Q := planeTranslate z P
  let v : Fin 6 → K := fun i => Q.coeff (quadraticExponent i)
  have hQdegree : Q.totalDegree = 2 := (totalDegree_planeTranslate z P).trans hdegree
  have hQ : Q = planeQuadratic v := eq_planeQuadratic_of_totalDegree_le Q hQdegree.le
  have hconstant : v 5 = 0 := by
    have h := coeff_zero_planeTranslate z P
    rw [hroot] at h
    simpa [v, quadraticExponent, planeExponent, Q] using h
  have hlinear : v 4 ≠ 0 := by
    have h := coeff_linear_planeTranslate z P 1
    have heq : v 4 = MvPolynomial.eval z (MvPolynomial.pderiv 1 P) := by
      simpa [v, quadraticExponent, planeExponent, Q] using h
    rwa [heq]
  have hvec : v = ![v 0, v 1, v 2, v 3, v 4, 0] := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hconstant
  have hQ' : Q = planeQuadratic ![v 0, v 1, v 2, v 3, v 4, 0] := by
    conv_lhs => rw [hQ]
    exact congrArg planeQuadratic hvec
  have hirr : Irreducible (planeQuadratic ![v 0, v 1, v 2, v 3, v 4, 0]) := by
    rw [← hQ']
    exact irreducible_planeTranslate z P hP
  have hdeg : (planeQuadratic ![v 0, v 1, v 2, v 3, v 4, 0]).totalDegree = 2 := by
    rw [← hQ']
    exact hQdegree
  exact ⟨v 0, v 1, v 2, v 3, v 4, hlinear,
    irreducible_quadratic_parameter_discriminant _ _ _ _ _ hlinear hirr hdeg, hQ'⟩

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/RationalConic.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

lemma eval₂_planeTranslate {R : Type*} [CommRing R] (φ : K →+* R)
    (b : Fin 2 → K) (z : Fin 2 → R) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval₂Hom φ z (planeTranslate b P) =
      MvPolynomial.eval₂Hom φ (fun i => z i + φ (b i)) P := by
  have hhom : (MvPolynomial.eval₂Hom φ z).comp (planeTranslate b) =
      MvPolynomial.eval₂Hom φ (fun i => z i + φ (b i)) := by
    ext i : 2
    · simp
    · simp
  exact congrArg (fun f : MvPolynomial (Fin 2) K →+* R => f P) hhom

lemma eval₂_planeQuadratic {R : Type*} [CommRing R] (φ : K →+* R)
    (a : Fin 6 → K) (x y : R) :
    MvPolynomial.eval₂Hom φ ![x, y] (planeQuadratic a) =
      φ (a 0) * x ^ 2 + φ (a 1) * x * y + φ (a 2) * y ^ 2 +
        φ (a 3) * x + φ (a 4) * y + φ (a 5) := by
  simp [planeQuadratic_eq]

lemma conicDenominator_ne_zero (a b c d e : K) (he : e ≠ 0)
    (h : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0) : conicDenominator a b c ≠ 0 := by
  obtain ⟨v, hv, _, _, hbase⟩ := conicCoordinates_at_base a b c d e he h
  intro hzero
  change (conicDenominator a b c).eval (-d / e) = v at hbase
  rw [hzero, eval_zero] at hbase
  exact hv hbase.symm

noncomputable def conicRationalCoordinates (a b c d e : K) : Fin 2 → RatFunc K :=
  ![algebraMap K[X] (RatFunc K) (conicNumerator d e) /
      algebraMap K[X] (RatFunc K) (conicDenominator a b c),
    algebraMap K[X] (RatFunc K) (X * conicNumerator d e) /
      algebraMap K[X] (RatFunc K) (conicDenominator a b c)]

theorem conicRationalCoordinates_root (a b c d e : K) (he : e ≠ 0)
    (h : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0) :
    MvPolynomial.eval₂Hom RatFunc.C (conicRationalCoordinates a b c d e)
      (planeQuadratic ![a, b, c, d, e, 0]) = 0 := by
  have hW : algebraMap K[X] (RatFunc K) (conicDenominator a b c) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
      (conicDenominator_ne_zero a b c d e he h)
  have hidentity := congrArg (algebraMap K[X] (RatFunc K)) (conicCoordinates_identity a b c d e)
  simp only [map_add, map_mul, map_pow, map_zero, RatFunc.algebraMap_C] at hidentity
  change RatFunc.C a *
      algebraMap K[X] (RatFunc K) (conicNumerator d e) ^ 2 +
    RatFunc.C b * algebraMap K[X] (RatFunc K) (conicNumerator d e) *
      algebraMap K[X] (RatFunc K) (X * conicNumerator d e) +
    RatFunc.C c * algebraMap K[X] (RatFunc K) (X * conicNumerator d e) ^ 2 +
    RatFunc.C d * algebraMap K[X] (RatFunc K) (conicNumerator d e) *
      algebraMap K[X] (RatFunc K) (conicDenominator a b c) +
    RatFunc.C e * algebraMap K[X] (RatFunc K) (X * conicNumerator d e) *
      algebraMap K[X] (RatFunc K) (conicDenominator a b c) = 0 at hidentity
  rw [conicRationalCoordinates, eval₂_planeQuadratic]
  change RatFunc.C a *
      (algebraMap K[X] (RatFunc K) (conicNumerator d e) /
        algebraMap K[X] (RatFunc K) (conicDenominator a b c)) ^ 2 +
    RatFunc.C b *
      (algebraMap K[X] (RatFunc K) (conicNumerator d e) /
        algebraMap K[X] (RatFunc K) (conicDenominator a b c)) *
      (algebraMap K[X] (RatFunc K) (X * conicNumerator d e) /
        algebraMap K[X] (RatFunc K) (conicDenominator a b c)) +
    RatFunc.C c *
      (algebraMap K[X] (RatFunc K) (X * conicNumerator d e) /
        algebraMap K[X] (RatFunc K) (conicDenominator a b c)) ^ 2 +
    RatFunc.C d *
      (algebraMap K[X] (RatFunc K) (conicNumerator d e) /
        algebraMap K[X] (RatFunc K) (conicDenominator a b c)) +
    RatFunc.C e *
      (algebraMap K[X] (RatFunc K) (X * conicNumerator d e) /
        algebraMap K[X] (RatFunc K) (conicDenominator a b c)) + RatFunc.C 0 = 0
  rw [map_zero, add_zero]
  field_simp
  linear_combination hidentity

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/ProjectivePlaneTranslation.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def homogeneousPlaneTranslate (b : Fin 2 → K) (f : Fin 3 → K[X]) :
    Fin 3 → K[X] := ![f 0 + C (b 0) * f 2, f 1 + C (b 1) * f 2, f 2]

lemma degree_homogeneousPlaneTranslate (b : Fin 2 → K) (f : Fin 3 → K[X]) (D : ℕ)
    (hf : ∀ i, (f i).natDegree ≤ D) : ∀ i, (homogeneousPlaneTranslate b f i).natDegree ≤ D := by
  intro i
  fin_cases i
  · exact (natDegree_add_le _ _).trans (max_le (hf 0) ((natDegree_C_mul_le _ _).trans (hf 2)))
  · exact (natDegree_add_le _ _).trans (max_le (hf 1) ((natDegree_C_mul_le _ _).trans (hf 2)))
  · exact hf 2

lemma homogeneousPlaneTranslate_inverse (b : Fin 2 → K) (f : Fin 3 → K[X]) :
    homogeneousPlaneTranslate (-b) (homogeneousPlaneTranslate b f) = f := by
  funext i
  fin_cases i
  · change (f 0 + C (b 0) * f 2) + C (-(b 0)) * f 2 = f 0
    rw [map_neg]
    ring
  · change (f 1 + C (b 1) * f 2) + C (-(b 1)) * f 2 = f 1
    rw [map_neg]
    ring
  · rfl

lemma homogeneousPlaneTranslate_no_common_root (b : Fin 2 → K) (f : Fin 3 → K[X])
    (hf : ∀ z : K, ¬ ∀ i, (f i).eval z = 0) :
    ∀ z : K, ¬ ∀ i, (homogeneousPlaneTranslate b f i).eval z = 0 := by
  intro z hz
  have h2 : (f 2).eval z = 0 := hz 2
  apply hf z
  intro i
  fin_cases i
  · change (f 0).eval z = 0
    have h := hz 0
    change (f 0 + C (b 0) * f 2).eval z = 0 at h
    simpa only [eval_add, eval_mul, h2, mul_zero, add_zero] using h
  · change (f 1).eval z = 0
    have h := hz 1
    change (f 1 + C (b 1) * f 2).eval z = 0 at h
    simpa only [eval_add, eval_mul, h2, mul_zero, add_zero] using h
  · exact h2

lemma homogeneousPlaneTranslate_has_degree_two (b : Fin 2 → K) (f : Fin 3 → K[X])
    (hf : ∀ i, (f i).natDegree ≤ 2) (htwo : ∃ i, (f i).natDegree = 2) :
    ∃ i, (homogeneousPlaneTranslate b f i).natDegree = 2 := by
  by_contra! h
  have hlinear (i) : (homogeneousPlaneTranslate b f i).natDegree ≤ 1 := by
    have hbound := degree_homogeneousPlaneTranslate b f 2 hf i
    have hne := h i
    omega
  have hinverse := degree_homogeneousPlaneTranslate (-b) (homogeneousPlaneTranslate b f) 1 hlinear
  rw [homogeneousPlaneTranslate_inverse] at hinverse
  obtain ⟨i, hi⟩ := htwo
  have hbound := hinverse i
  omega

noncomputable def rationalPlaneCoordinates (f : Fin 3 → K[X]) : Fin 2 → RatFunc K :=
  ![algebraMap K[X] (RatFunc K) (f 0) / algebraMap K[X] (RatFunc K) (f 2),
    algebraMap K[X] (RatFunc K) (f 1) / algebraMap K[X] (RatFunc K) (f 2)]

lemma rationalPlaneCoordinates_translate (b : Fin 2 → K) (f : Fin 3 → K[X]) (hW : f 2 ≠ 0) :
    rationalPlaneCoordinates (homogeneousPlaneTranslate b f) =
      fun i => rationalPlaneCoordinates f i + RatFunc.C (b i) := by
  have hden : algebraMap K[X] (RatFunc K) (f 2) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hW
  ext i
  fin_cases i
  · change algebraMap K[X] (RatFunc K) (f 0 + C (b 0) * f 2) /
        algebraMap K[X] (RatFunc K) (f 2) =
      algebraMap K[X] (RatFunc K) (f 0) / algebraMap K[X] (RatFunc K) (f 2) + RatFunc.C (b 0)
    simp only [map_add, map_mul, RatFunc.algebraMap_C, add_div, mul_div_cancel_right₀ _ hden]
  · change algebraMap K[X] (RatFunc K) (f 1 + C (b 1) * f 2) /
        algebraMap K[X] (RatFunc K) (f 2) =
      algebraMap K[X] (RatFunc K) (f 1) / algebraMap K[X] (RatFunc K) (f 2) + RatFunc.C (b 1)
    simp only [map_add, map_mul, RatFunc.algebraMap_C, add_div, mul_div_cancel_right₀ _ hden]

lemma eval₂_homogeneousPlaneTranslate (b : Fin 2 → K) (f : Fin 3 → K[X]) (hW : f 2 ≠ 0)
    (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval₂Hom RatFunc.C (rationalPlaneCoordinates (homogeneousPlaneTranslate b f)) P =
      MvPolynomial.eval₂Hom RatFunc.C (rationalPlaneCoordinates f) (planeTranslate b P) := by
  rw [rationalPlaneCoordinates_translate b f hW, eval₂_planeTranslate]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/RationalEvaluation.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

/-- A denominator certificate for a rational function's value. -/
def EvaluatesAt (t : K) (r : RatFunc K) (v : K) : Prop :=
  ∃ p q : K[X], q.eval t ≠ 0 ∧
    algebraMap K[X] (RatFunc K) q * r = algebraMap K[X] (RatFunc K) p ∧
    p.eval t = v * q.eval t

theorem evaluatesAt_polynomial (t : K) (p : K[X]) :
    EvaluatesAt t (algebraMap K[X] (RatFunc K) p) (p.eval t) := by
  exact ⟨p, 1, by simp, by simp, by simp⟩

theorem evaluatesAt_constant (t c : K) : EvaluatesAt t (RatFunc.C c) c := by
  simpa only [RatFunc.algebraMap_C, eval_C] using evaluatesAt_polynomial t (C c)

theorem EvaluatesAt.unique {t : K} {r : RatFunc K} {v w : K}
    (hv : EvaluatesAt t r v) (hw : EvaluatesAt t r w) : v = w := by
  obtain ⟨p, q, hq, hp, hv⟩ := hv
  obtain ⟨p', q', hq', hp', hw⟩ := hw
  have hcross : p * q' = p' * q := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simp only [map_mul]
    rw [← hp, ← hp']
    ring
  have heval := congrArg (Polynomial.eval t) hcross
  simp only [eval_mul, hv, hw] at heval
  apply mul_right_cancel₀ (mul_ne_zero hq hq')
  linear_combination heval

theorem EvaluatesAt.ne_zero {t : K} {r : RatFunc K} {v : K}
    (h : EvaluatesAt t r v) (hv : v ≠ 0) : r ≠ 0 := by
  intro hr
  have hz : EvaluatesAt t (0 : RatFunc K) 0 := by
    simpa only [map_zero] using evaluatesAt_constant t 0
  exact hv (h.unique (hr ▸ hz))

theorem EvaluatesAt.add {t : K} {r s : RatFunc K} {v w : K}
    (hr : EvaluatesAt t r v) (hs : EvaluatesAt t s w) : EvaluatesAt t (r + s) (v + w) := by
  obtain ⟨p, q, hq, hp, hv⟩ := hr
  obtain ⟨p', q', hq', hp', hw⟩ := hs
  refine ⟨p * q' + p' * q, q * q', ?_, ?_, ?_⟩
  · simpa only [eval_mul] using mul_ne_zero hq hq'
  · simp only [map_mul, map_add]
    linear_combination algebraMap K[X] (RatFunc K) q' * hp +
      algebraMap K[X] (RatFunc K) q * hp'
  · simp only [eval_add, eval_mul, hv, hw]
    ring

theorem EvaluatesAt.mul {t : K} {r s : RatFunc K} {v w : K}
    (hr : EvaluatesAt t r v) (hs : EvaluatesAt t s w) : EvaluatesAt t (r * s) (v * w) := by
  obtain ⟨p, q, hq, hp, hv⟩ := hr
  obtain ⟨p', q', hq', hp', hw⟩ := hs
  refine ⟨p * p', q * q', ?_, ?_, ?_⟩
  · simpa only [eval_mul] using mul_ne_zero hq hq'
  · simp only [map_mul]
    calc
      _ = (algebraMap K[X] (RatFunc K) q * r) *
          (algebraMap K[X] (RatFunc K) q' * s) := by ring
      _ = _ := by rw [hp, hp']
  · simp only [eval_mul, hv, hw]
    ring

theorem EvaluatesAt.inv {t : K} {r : RatFunc K} {v : K}
    (hr : EvaluatesAt t r v) (hv : v ≠ 0) : EvaluatesAt t r⁻¹ v⁻¹ := by
  have hr0 := hr.ne_zero hv
  obtain ⟨p, q, hq, hp, hpval⟩ := hr
  refine ⟨q, p, ?_, ?_, ?_⟩
  · rw [hpval]
    exact mul_ne_zero hv hq
  · rw [← hp, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
  · rw [hpval, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]

theorem EvaluatesAt.div {t : K} {r s : RatFunc K} {v w : K}
    (hr : EvaluatesAt t r v) (hs : EvaluatesAt t s w) (hw : w ≠ 0) :
    EvaluatesAt t (r / s) (v / w) := by
  simpa only [div_eq_mul_inv] using hr.mul (hs.inv hw)

theorem evaluatesAt_mvPolynomial {σ : Type*} (t : K) (x : σ → RatFunc K) (v : σ → K)
    (hx : ∀ i, EvaluatesAt t (x i) (v i)) (P : MvPolynomial σ K) :
    EvaluatesAt t (MvPolynomial.eval₂Hom RatFunc.C x P) (MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using evaluatesAt_constant t a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
      simpa using hp.mul (hx i)

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SmallRationalLifts.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

lemma homogenize_sextic_identity (u t x w a c : K) (hw : w ≠ 0)
    (h : u ^ 6 + (t / w - a * u) ^ 6 - (x / w) ^ 6 = c) :
    (w * u) ^ 6 + (t - a * (w * u)) ^ 6 - x ^ 6 = c * w ^ 6 := by
  field_simp at h
  linear_combination h

variable [IsAlgClosed K] [CharZero K]

/-- A rational inverse regular at the selected point cannot lift a
nonconstant projected parametrization of degree at most two to the sextic. -/
theorem no_selected_point_on_small_rational_lift (c : ℤ) (hc : c ∉ PowerValues 6)
    (u x y : ℕ) (hu : 1 ≤ u) (hpoint : DiagonalPoint c u x y) (a : ℕ)
    (f : Fin 3 → K[X]) (hf : ∀ i, (f i).natDegree ≤ 2)
    (hnonconstant : ∃ i, 0 < (f i).natDegree)
    (hroot : ∀ z : K, ∃ i, (f i).eval z ≠ 0)
    (s v : K) (hv : v ≠ 0)
    (hval : (f 0).eval s = v * ((y : K) + (a : K) * (u : K)) ∧
      (f 1).eval s = v * x ∧ (f 2).eval s = v)
    (r : RatFunc K) (hr : EvaluatesAt s r (u : K))
    (heq : r ^ 6 + (rationalPlaneCoordinates f 0 - RatFunc.C (a : K) * r) ^ 6 -
      (rationalPlaneCoordinates f 1) ^ 6 = RatFunc.C (c : K)) : False := by
  have hW : f 2 ≠ 0 := by
    intro hzero
    have h := hval.2.2
    rw [hzero, eval_zero] at h
    exact hv h.symm
  have hWmap : algebraMap K[X] (RatFunc K) (f 2) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hW
  have hhom := homogenize_sextic_identity r
    (algebraMap K[X] (RatFunc K) (f 0)) (algebraMap K[X] (RatFunc K) (f 1))
    (algebraMap K[X] (RatFunc K) (f 2)) (RatFunc.C (a : K)) (RatFunc.C (c : K)) hWmap heq
  obtain ⟨U, hU, hpoly⟩ := exists_polynomial_sextic_lift (a : K) (c : K) (proper_nat_slope a)
    (f 0) (f 1) (f 2) (algebraMap K[X] (RatFunc K) (f 2) * r)
    (by simpa only [RatFunc.algebraMap_C] using hhom)
  have hdegrees := quadratic_sextic_lift_degree a (c : K) U (f 0) (f 1) (f 2)
    (hf 0) (hf 1) (hf 2) hpoly
  let g : Fin 4 → K[X] := ![U, f 0 - C (a : K) * U, f 1, f 2]
  have hg (i) : (g i).natDegree ≤ 2 := by
    fin_cases i
    · exact hdegrees.1
    · exact hdegrees.2
    · exact hf 1
    · exact hf 2
  have hgnonconstant : ∃ i, 0 < (g i).natDegree := by
    by_contra! h
    have hzero (i) : (g i).natDegree = 0 := Nat.eq_zero_of_le_zero (h i)
    have hUdegree : U.natDegree ≤ 0 := (hzero 0).le
    have hYdegree : (f 0 - C (a : K) * U).natDegree ≤ 0 := (hzero 1).le
    have hTdegree : (f 0).natDegree ≤ 0 := by
      have hid : f 0 = (f 0 - C (a : K) * U) + C (a : K) * U := by ring
      conv_lhs => rw [hid]
      exact (natDegree_add_le _ _).trans
        (max_le hYdegree ((natDegree_C_mul_le _ _).trans hUdegree))
    obtain ⟨i, hi⟩ := hnonconstant
    fin_cases i
    · exact (Nat.not_lt_of_ge hTdegree) hi
    · have h := hzero 2
      change (f 1).natDegree = 0 at h
      change 0 < (f 1).natDegree at hi
      omega
    · have h := hzero 3
      change (f 2).natDegree = 0 at h
      change 0 < (f 2).natDegree at hi
      omega
  have hgroot (z : K) : ∃ i, (g i).eval z ≠ 0 := by
    by_contra! h
    have h0 : U.eval z = 0 := h 0
    have h1 : (f 0 - C (a : K) * U).eval z = 0 := h 1
    have hT : (f 0).eval z = 0 := by
      simpa only [eval_sub, eval_mul, h0, mul_zero, sub_zero] using h1
    obtain ⟨i, hi⟩ := hroot z
    fin_cases i
    · exact hi hT
    · exact hi (h 2)
    · exact hi (h 3)
  have hgsum : g 0 ^ 6 + g 1 ^ 6 - g 2 ^ 6 - C (c : K) * g 3 ^ 6 = 0 :=
    sub_eq_zero.mpr hpoly
  have hWvalue : EvaluatesAt s (algebraMap K[X] (RatFunc K) (f 2)) v := by
    simpa only [hval.2.2] using evaluatesAt_polynomial s (f 2)
  have hUvalue : U.eval s = v * (u : K) := by
    have h := hWvalue.mul hr
    rw [← hU] at h
    exact (evaluatesAt_polynomial s U).unique h
  have hYvalue : (f 0 - C (a : K) * U).eval s = v * (y : K) := by
    rw [eval_sub, eval_mul, eval_C, hval.1, hUvalue]
    ring
  exact no_selected_point_on_small_parametrization c hc u x y hu hpoint g hg hgnonconstant
    hgroot hgsum s v hv ⟨hUvalue, hYvalue, hval.2.1, hval.2.2⟩

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/ConicAtPoint.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

/-- The parametrization is defined over the coefficient field, has no common
finite coordinate zero, and reaches the specified point at a finite parameter. -/
theorem exists_conic_parametrization_at_point (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hdegree : P.totalDegree = 2)
    (z : Fin 2 → K) (hroot : MvPolynomial.eval z P = 0)
    (hgradient : MvPolynomial.eval z (MvPolynomial.pderiv 1 P) ≠ 0) :
    ∃ f : Fin 3 → K[X], ∃ s v : K,
      (∀ i, (f i).natDegree ≤ 2) ∧ (∃ i, (f i).natDegree = 2) ∧
      (∀ r : K, ¬ ∀ i, (f i).eval r = 0) ∧ f 2 ≠ 0 ∧ v ≠ 0 ∧
      (f 0).eval s = v * z 0 ∧ (f 1).eval s = v * z 1 ∧ (f 2).eval s = v ∧
      MvPolynomial.eval₂Hom RatFunc.C (rationalPlaneCoordinates f) P = 0 := by
  obtain ⟨a, b, c, d, e, he, hdisc, hcenter⟩ :=
    exists_centered_conic_coefficients P hP hdegree z hroot hgradient
  let f := conicCoordinates a b c d e
  let g := homogeneousPlaneTranslate z f
  have hfdegree : ∀ i, (f i).natDegree ≤ 2 := degree_conicCoordinates a b c d e
  have hf2 : f 2 ≠ 0 := conicDenominator_ne_zero a b c d e he hdisc
  have hfroot : ∀ r : K, ¬ ∀ i, (f i).eval r = 0 :=
    conicCoordinates_no_common_root a b c d e hdisc
  obtain ⟨v, hv, h0, h1, h2⟩ := conicCoordinates_at_base a b c d e he hdisc
  have hgdegree : ∀ i, (g i).natDegree ≤ 2 := degree_homogeneousPlaneTranslate z f 2 hfdegree
  have hgtwo : ∃ i, (g i).natDegree = 2 := homogeneousPlaneTranslate_has_degree_two z f hfdegree
    ⟨1, conicCoordinates_degree_two a b c d e he⟩
  have hgroot : ∀ r : K, ¬ ∀ i, (g i).eval r = 0 :=
    homogeneousPlaneTranslate_no_common_root z f hfroot
  refine ⟨g, -d / e, v, hgdegree, hgtwo, hgroot, hf2, hv, ?_, ?_, h2, ?_⟩
  · change (f 0 + C (z 0) * f 2).eval (-d / e) = v * z 0
    change (f 0).eval (-d / e) = 0 at h0
    change (f 2).eval (-d / e) = v at h2
    rw [eval_add, eval_mul, eval_C, h0, h2, zero_add, mul_comm]
  · change (f 1 + C (z 1) * f 2).eval (-d / e) = v * z 1
    change (f 1).eval (-d / e) = 0 at h1
    change (f 2).eval (-d / e) = v at h2
    rw [eval_add, eval_mul, eval_C, h1, h2, zero_add, mul_comm]
  · change MvPolynomial.eval₂Hom RatFunc.C
      (rationalPlaneCoordinates (homogeneousPlaneTranslate z f)) P = 0
    rw [eval₂_homogeneousPlaneTranslate z f hf2, hcenter]
    exact conicRationalCoordinates_root a b c d e he hdisc

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SmallPlaneParametrization.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

structure SmallPlaneParametrization (P : MvPolynomial (Fin 2) K) (z : Fin 2 → K) where
  coordinate : Fin 3 → K[X]
  parameter : K
  scale : K
  degree_le : ∀ i, (coordinate i).natDegree ≤ 2
  nonconstant : ∃ i, 0 < (coordinate i).natDegree
  no_common_root : ∀ r : K, ∃ i, (coordinate i).eval r ≠ 0
  denominator_ne_zero : coordinate 2 ≠ 0
  scale_ne_zero : scale ≠ 0
  eval_first : (coordinate 0).eval parameter = scale * z 0
  eval_second : (coordinate 1).eval parameter = scale * z 1
  eval_denominator : (coordinate 2).eval parameter = scale
  equation : MvPolynomial.eval₂Hom RatFunc.C (rationalPlaneCoordinates coordinate) P = 0

theorem exists_small_conic_parametrization_second_chart (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hdegree : P.totalDegree = 2)
    (z : Fin 2 → K) (hroot : MvPolynomial.eval z P = 0)
    (hgradient : MvPolynomial.eval z (MvPolynomial.pderiv 1 P) ≠ 0) :
    Nonempty (SmallPlaneParametrization P z) := by
  obtain ⟨f, s, v, hf, htwo, hroot, hden, hv, h0, h1, h2, heq⟩ :=
    exists_conic_parametrization_at_point P hP hdegree z hroot hgradient
  refine ⟨{
    coordinate := f
    parameter := s
    scale := v
    degree_le := hf
    nonconstant := ?_
    no_common_root := ?_
    denominator_ne_zero := hden
    scale_ne_zero := hv
    eval_first := h0
    eval_second := h1
    eval_denominator := h2
    equation := heq }⟩
  · obtain ⟨i, hi⟩ := htwo
    exact ⟨i, by rw [hi]; decide⟩
  · intro r
    by_contra! h
    exact hroot r h

theorem SmallPlaneParametrization.evaluatesAt {P : MvPolynomial (Fin 2) K} {z : Fin 2 → K}
    (h : SmallPlaneParametrization P z) (i : Fin 2) :
    EvaluatesAt h.parameter (rationalPlaneCoordinates h.coordinate i) (z i) := by
  have hden : EvaluatesAt h.parameter
      (algebraMap K[X] (RatFunc K) (h.coordinate 2)) h.scale := by
    simpa only [h.eval_denominator] using evaluatesAt_polynomial h.parameter (h.coordinate 2)
  fin_cases i
  · have hnum : EvaluatesAt h.parameter
        (algebraMap K[X] (RatFunc K) (h.coordinate 0)) (h.scale * z 0) := by
      simpa only [h.eval_first] using evaluatesAt_polynomial h.parameter (h.coordinate 0)
    have hv := hnum.div hden h.scale_ne_zero
    change EvaluatesAt h.parameter
      (algebraMap K[X] (RatFunc K) (h.coordinate 0) /
        algebraMap K[X] (RatFunc K) (h.coordinate 2)) (z 0)
    simpa only [mul_div_cancel_left₀ _ h.scale_ne_zero] using hv
  · have hnum : EvaluatesAt h.parameter
        (algebraMap K[X] (RatFunc K) (h.coordinate 1)) (h.scale * z 1) := by
      simpa only [h.eval_second] using evaluatesAt_polynomial h.parameter (h.coordinate 1)
    have hv := hnum.div hden h.scale_ne_zero
    change EvaluatesAt h.parameter
      (algebraMap K[X] (RatFunc K) (h.coordinate 1) /
        algebraMap K[X] (RatFunc K) (h.coordinate 2)) (z 1)
    simpa only [mul_div_cancel_left₀ _ h.scale_ne_zero] using hv

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/ConicCharts.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

def planeSwap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

def swappedPoint (z : Fin 2 → K) : Fin 2 → K := z ∘ planeSwap

omit [Field K] in
lemma swappedPoint_comp_swap (z : Fin 2 → K) : swappedPoint z ∘ planeSwap = z := by
  funext i
  simp [swappedPoint, planeSwap]

noncomputable def SmallPlaneParametrization.swap {P : MvPolynomial (Fin 2) K} {z : Fin 2 → K}
    (h : SmallPlaneParametrization (MvPolynomial.rename planeSwap P) (swappedPoint z)) :
    SmallPlaneParametrization P z := by
  let f := h.coordinate
  let g : Fin 3 → K[X] := ![f 1, f 0, f 2]
  refine {
    coordinate := g
    parameter := h.parameter
    scale := h.scale
    degree_le := ?_
    nonconstant := ?_
    no_common_root := ?_
    denominator_ne_zero := h.denominator_ne_zero
    scale_ne_zero := h.scale_ne_zero
    eval_first := ?_
    eval_second := ?_
    eval_denominator := h.eval_denominator
    equation := ?_ }
  · intro i
    fin_cases i
    · exact h.degree_le 1
    · exact h.degree_le 0
    · exact h.degree_le 2
  · obtain ⟨i, hi⟩ := h.nonconstant
    fin_cases i
    · exact ⟨1, hi⟩
    · exact ⟨0, hi⟩
    · exact ⟨2, hi⟩
  · intro r
    obtain ⟨i, hi⟩ := h.no_common_root r
    fin_cases i
    · exact ⟨1, hi⟩
    · exact ⟨0, hi⟩
    · exact ⟨2, hi⟩
  · change (h.coordinate 1).eval h.parameter = h.scale * z 0
    exact h.eval_second
  · change (h.coordinate 0).eval h.parameter = h.scale * z 1
    exact h.eval_first
  · have hcoords : rationalPlaneCoordinates g = rationalPlaneCoordinates f ∘ planeSwap := by
      funext i
      fin_cases i <;> rfl
    rw [hcoords]
    simpa only [MvPolynomial.eval₂Hom_rename] using h.equation

theorem exists_small_conic_parametrization (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hdegree : P.totalDegree = 2)
    (z : Fin 2 → K) (hroot : MvPolynomial.eval z P = 0)
    (hgradient : ∃ i, MvPolynomial.eval z (MvPolynomial.pderiv i P) ≠ 0) :
    Nonempty (SmallPlaneParametrization P z) := by
  obtain ⟨i, hi⟩ := hgradient
  fin_cases i
  · have hQ : Irreducible (MvPolynomial.rename planeSwap P) :=
      (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K planeSwap)).mpr hP
    have hQdegree : (MvPolynomial.rename planeSwap P).totalDegree = 2 :=
      (MvPolynomial.totalDegree_renameEquiv planeSwap P).trans hdegree
    have hQroot : MvPolynomial.eval (swappedPoint z) (MvPolynomial.rename planeSwap P) = 0 := by
      rw [MvPolynomial.eval_rename, swappedPoint_comp_swap]
      exact hroot
    have hderiv : MvPolynomial.pderiv 1 (MvPolynomial.rename planeSwap P) =
        MvPolynomial.rename planeSwap (MvPolynomial.pderiv 0 P) := by
      simpa only [planeSwap, Equiv.swap_apply_left] using
        MvPolynomial.pderiv_rename planeSwap.injective 0 P
    have hQgradient : MvPolynomial.eval (swappedPoint z)
        (MvPolynomial.pderiv 1 (MvPolynomial.rename planeSwap P)) ≠ 0 := by
      rw [hderiv, MvPolynomial.eval_rename, swappedPoint_comp_swap]
      exact hi
    obtain ⟨h⟩ := exists_small_conic_parametrization_second_chart _ hQ hQdegree _ hQroot hQgradient
    exact ⟨h.swap⟩
  · exact exists_small_conic_parametrization_second_chart P hP hdegree z hroot hi

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/LineAtPoint.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def planeLinear (a b c : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c

theorem exists_planeLinear_of_totalDegree_le (P : MvPolynomial (Fin 2) K)
    (hP : P.totalDegree ≤ 1) : ∃ a b c : K, P = planeLinear a b c := by
  have hhigh (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2) : P.coeff m = 0 := by
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    change P.totalDegree < m.sum (fun _ n => n)
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, hm]
    omega
  have h0 := hhigh (quadraticExponent 0) (by norm_num [quadraticExponent])
  have h1 := hhigh (quadraticExponent 1) (by norm_num [quadraticExponent])
  have h2 := hhigh (quadraticExponent 2) (by
    change planeExponent 0 2 0 + planeExponent 0 2 1 = 2
    simp)
  let a := P.coeff (quadraticExponent 3)
  let b := P.coeff (quadraticExponent 4)
  let c := P.coeff (quadraticExponent 5)
  have hvec : (fun i => P.coeff (quadraticExponent i)) = ![0, 0, 0, a, b, c] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · rfl
    · rfl
    · rfl
  refine ⟨a, b, c, ?_⟩
  rw [eq_planeQuadratic_of_totalDegree_le P (hP.trans (by decide)), hvec, planeQuadratic_eq]
  simp [planeLinear]

theorem exists_small_line_parametrization_second_chart (P : MvPolynomial (Fin 2) K)
    (hdegree : P.totalDegree ≤ 1) (z : Fin 2 → K) (hroot : MvPolynomial.eval z P = 0)
    (hgradient : MvPolynomial.eval z (MvPolynomial.pderiv 1 P) ≠ 0) :
    Nonempty (SmallPlaneParametrization P z) := by
  obtain ⟨a, b, c, hP⟩ := exists_planeLinear_of_totalDegree_le P hdegree
  have hb : b ≠ 0 := by simpa [hP, planeLinear] using hgradient
  have hpoint : a * z 0 + b * z 1 + c = 0 := by simpa [hP, planeLinear] using hroot
  let f : Fin 3 → K[X] := ![C b * X + C (z 0), C (-a) * X + C (z 1), 1]
  refine ⟨{
    coordinate := f
    parameter := 0
    scale := 1
    degree_le := ?_
    nonconstant := ?_
    no_common_root := ?_
    denominator_ne_zero := one_ne_zero
    scale_ne_zero := one_ne_zero
    eval_first := ?_
    eval_second := ?_
    eval_denominator := by simp [f]
    equation := ?_ }⟩
  · intro i
    fin_cases i
    · exact natDegree_linear_le.trans (by decide)
    · exact natDegree_linear_le.trans (by decide)
    · simp [f]
  · refine ⟨0, ?_⟩
    change 0 < (C b * X + C (z 0) : K[X]).natDegree
    rw [natDegree_linear hb]
    decide
  · intro r
    exact ⟨2, by simp [f]⟩
  · simp [f]
  · simp [f]
  · rw [hP]
    simp [planeLinear, rationalPlaneCoordinates, f]
    have h := congrArg RatFunc.C hpoint
    simp only [map_add, map_mul, map_zero] at h
    linear_combination h

theorem exists_small_line_parametrization (P : MvPolynomial (Fin 2) K)
    (hdegree : P.totalDegree ≤ 1) (z : Fin 2 → K) (hroot : MvPolynomial.eval z P = 0)
    (hgradient : ∃ i, MvPolynomial.eval z (MvPolynomial.pderiv i P) ≠ 0) :
    Nonempty (SmallPlaneParametrization P z) := by
  obtain ⟨i, hi⟩ := hgradient
  fin_cases i
  · have hQdegree : (MvPolynomial.rename planeSwap P).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_renameEquiv planeSwap P).le.trans hdegree
    have hQroot : MvPolynomial.eval (swappedPoint z) (MvPolynomial.rename planeSwap P) = 0 := by
      rw [MvPolynomial.eval_rename, swappedPoint_comp_swap]
      exact hroot
    have hderiv : MvPolynomial.pderiv 1 (MvPolynomial.rename planeSwap P) =
        MvPolynomial.rename planeSwap (MvPolynomial.pderiv 0 P) := by
      simpa only [planeSwap, Equiv.swap_apply_left] using
        MvPolynomial.pderiv_rename planeSwap.injective 0 P
    have hQgradient : MvPolynomial.eval (swappedPoint z)
        (MvPolynomial.pderiv 1 (MvPolynomial.rename planeSwap P)) ≠ 0 := by
      rw [hderiv, MvPolynomial.eval_rename, swappedPoint_comp_swap]
      exact hi
    obtain ⟨h⟩ := exists_small_line_parametrization_second_chart _ hQdegree _ hQroot hQgradient
    exact ⟨h.swap⟩
  · exact exists_small_line_parametrization_second_chart P hdegree z hroot hi

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/RationalLiftCertificate.lean` -/

namespace Geometry

variable {K : Type*} [Field K]

noncomputable def sexticRationalCertificate (a c : K)
    (N D : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  N ^ 6 + (MvPolynomial.X 0 * D - MvPolynomial.C a * N) ^ 6 -
    MvPolynomial.X 1 ^ 6 * D ^ 6 - MvPolynomial.C c * D ^ 6

variable [IsAlgClosed K] [CharZero K]

theorem no_smooth_selected_point_of_rational_certificate
    (c : ℤ) (hc : c ∉ PowerValues 6) (u x y : ℕ) (hu : 1 ≤ u)
    (hpoint : DiagonalPoint c u x y) (a : ℕ)
    (P N D : MvPolynomial (Fin 2) K) (hP : Irreducible P) (hdegree : P.totalDegree ≤ 2)
    (hdiv : P ∣ sexticRationalCertificate (a : K) (c : K) N D)
    (hroot : MvPolynomial.eval ![(y : K) + (a : K) * u, (x : K)] P = 0)
    (hgradient : ∃ i, MvPolynomial.eval ![(y : K) + (a : K) * u, (x : K)]
      (MvPolynomial.pderiv i P) ≠ 0)
    (hden : MvPolynomial.eval ![(y : K) + (a : K) * u, (x : K)] D ≠ 0)
    (hinverse : MvPolynomial.eval ![(y : K) + (a : K) * u, (x : K)] N =
      (u : K) * MvPolynomial.eval ![(y : K) + (a : K) * u, (x : K)] D) : False := by
  let z : Fin 2 → K := ![(y : K) + (a : K) * u, (x : K)]
  have hparam : Nonempty (SmallPlaneParametrization P z) := by
    by_cases hsmall : P.totalDegree ≤ 1
    · exact exists_small_line_parametrization P hsmall z hroot hgradient
    · exact exists_small_conic_parametrization P hP (by omega) z hroot hgradient
  obtain ⟨p⟩ := hparam
  let φ := MvPolynomial.eval₂Hom RatFunc.C (rationalPlaneCoordinates p.coordinate)
  let n := φ N
  let d := φ D
  have hnval : EvaluatesAt p.parameter n (MvPolynomial.eval z N) :=
    evaluatesAt_mvPolynomial p.parameter _ z p.evaluatesAt N
  have hdval : EvaluatesAt p.parameter d (MvPolynomial.eval z D) :=
    evaluatesAt_mvPolynomial p.parameter _ z p.evaluatesAt D
  have hd : d ≠ 0 := hdval.ne_zero hden
  have hr : EvaluatesAt p.parameter (n / d) (u : K) := by
    have h := hnval.div hdval hden
    rw [hinverse, mul_div_cancel_right₀ _ hden] at h
    exact h
  have hcert : φ (sexticRationalCertificate (a : K) (c : K) N D) = 0 := by
    obtain ⟨G, hG⟩ := hdiv
    rw [hG, map_mul, show φ P = 0 from p.equation, zero_mul]
  simp only [sexticRationalCertificate, map_sub, map_add, map_pow, map_mul,
    φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C] at hcert
  change n ^ 6 + (rationalPlaneCoordinates p.coordinate 0 * d - RatFunc.C (a : K) * n) ^ 6 -
    (rationalPlaneCoordinates p.coordinate 1) ^ 6 * d ^ 6 - RatFunc.C (c : K) * d ^ 6 = 0 at hcert
  have hsextic : (n / d) ^ 6 +
      (rationalPlaneCoordinates p.coordinate 0 - RatFunc.C (a : K) * (n / d)) ^ 6 -
      (rationalPlaneCoordinates p.coordinate 1) ^ 6 = RatFunc.C (c : K) := by
    field_simp
    linear_combination hcert
  exact no_selected_point_on_small_rational_lift c hc u x y hu hpoint a p.coordinate p.degree_le
    p.nonconstant p.no_common_root p.parameter p.scale p.scale_ne_zero
    ⟨p.eval_first, p.eval_second, p.eval_denominator⟩ (n / d) hr hsextic

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/RationalGraphEquation.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def rationalGraphEquation (k : K) (n d : K[X]) :
    MvPolynomial (Fin 2) K :=
  sexticRationalCertificate 0 k (secondPolynomial n) (secondPolynomial d)

lemma rationalGraphEquation_ne_zero (k : K) (n d : K[X]) (hd : d ≠ 0) :
    rationalGraphEquation k n d ≠ 0 := by
  have heq : bivariateEquiv K (rationalGraphEquation k n d) =
      C (d ^ 6) * X ^ 6 + C (n ^ 6 - X ^ 6 * d ^ 6 - C k * d ^ 6) := by
    simp only [rationalGraphEquation, sexticRationalCertificate, map_add, map_sub,
      map_mul, map_pow, map_zero, zero_mul, sub_zero, bivariateEquiv_secondPolynomial,
      bivariateEquiv_X_zero, bivariateEquiv_X_one, bivariateEquiv_C]
    ring
  intro h
  have hc := congrArg (fun p : K[X][X] => p.coeff 6) heq
  rw [h, map_zero] at hc
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at hc
  have hpow : d ^ 6 = 0 := by simpa using hc.symm
  exact pow_ne_zero 6 hd hpow

lemma totalDegree_rationalGraphEquation (k : K) (n d : K[X])
    (hn : n.natDegree ≤ 2) (hd : d.natDegree ≤ 1) :
    (rationalGraphEquation k n d).totalDegree ≤ 12 := by
  have hN := (totalDegree_secondPolynomial n).trans hn
  have hD := (totalDegree_secondPolynomial d).trans hd
  have hN6 := (MvPolynomial.totalDegree_pow (secondPolynomial n) 6).trans
    (Nat.mul_le_mul_left 6 hN)
  have hD6 := (MvPolynomial.totalDegree_pow (secondPolynomial d) 6).trans
    (Nat.mul_le_mul_left 6 hD)
  have hTD : (MvPolynomial.X 0 * secondPolynomial d).totalDegree ≤ 2 := by
    simpa only [MvPolynomial.totalDegree_X] using
      (MvPolynomial.totalDegree_mul (MvPolynomial.X 0) (secondPolynomial d)).trans
        (Nat.add_le_add le_rfl hD)
  unfold rationalGraphEquation sexticRationalCertificate
  simp only [map_zero, zero_mul, sub_zero]
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_add _ _).trans
      exact max_le hN6 ((MvPolynomial.totalDegree_pow _ 6).trans (Nat.mul_le_mul_left 6 hTD))
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_X_pow]
      omega
  · exact ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (MvPolynomial.totalDegree_C k).le hD6)).trans (by decide)

lemma eval_rationalGraphEquation (k t x y : K) (n d : K[X])
    (hinverse : n.eval x = y * d.eval x) (hsextic : t ^ 6 + y ^ 6 - x ^ 6 = k) :
    MvPolynomial.eval ![t, x] (rationalGraphEquation k n d) = 0 := by
  simp only [rationalGraphEquation, sexticRationalCertificate, map_zero, zero_mul, sub_zero,
    map_add, map_mul, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    eval_secondPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero, hinverse]
  linear_combination (d.eval x) ^ 6 * hsextic

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SquareCylinderEquation.lean` -/

namespace Geometry

open _root_.Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

lemma linear_sixth_divisor_identity (n d H : R) (hd : d ≠ 0)
    (hdiv : C d * X - C n ∣ X ^ 6 - C H) : n ^ 6 = H * d ^ 6 := by
  have hpow := sub_dvd_pow_sub_pow (C d * X) (C n : R[X]) 6
  have hmul := dvd_mul_of_dvd_right hdiv (C (d ^ 6))
  have hsub := dvd_sub hmul hpow
  have hid : C (d ^ 6) * (X ^ 6 - C H) - ((C d * X) ^ 6 - C n ^ 6) =
      C (n ^ 6 - H * d ^ 6) := by simp only [map_sub, map_mul, map_pow]; ring
  rw [hid] at hsub
  have hdegree : (C d * X - C n : R[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, ← map_neg]
    exact natDegree_linear hd
  have hz := eq_zero_of_dvd_of_natDegree_lt hsub (by rw [hdegree, natDegree_C]; decide)
  exact sub_eq_zero.mp (C_eq_zero.mp hz)

variable {K : Type*} [Field K]

noncomputable def squareCylinderEquation (g : K[X]) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 2 - secondPolynomial g

noncomputable def zeroTraceEquation (k : K) (g : K[X]) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 6 - secondPolynomial (X ^ 6 + C k - g ^ 3)

lemma bivariateEquiv_squareCylinderEquation (g : K[X]) :
    bivariateEquiv K (squareCylinderEquation g) = X ^ 2 - C g := by
  simp only [squareCylinderEquation, map_sub, map_pow, bivariateEquiv_X_zero,
    bivariateEquiv_secondPolynomial]

lemma squareCylinderEquation_ne_zero (g : K[X]) : squareCylinderEquation g ≠ 0 := by
  intro hz
  have h := congrArg (bivariateEquiv K) hz
  rw [bivariateEquiv_squareCylinderEquation, map_zero] at h
  exact X_pow_sub_C_ne_zero (by decide : 0 < 2) g h

lemma totalDegree_squareCylinderEquation (g : K[X]) (hg : g.natDegree ≤ 2) :
    (squareCylinderEquation g).totalDegree ≤ 2 := by
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (by simp) ((totalDegree_secondPolynomial g).trans hg))

lemma bivariateEquiv_zeroTraceEquation (k : K) (g : K[X]) :
    bivariateEquiv K (zeroTraceEquation k g) = X ^ 6 - C (X ^ 6 + C k - g ^ 3) := by
  simp only [zeroTraceEquation, map_sub, map_pow, bivariateEquiv_X_zero,
    bivariateEquiv_secondPolynomial]

lemma zeroTraceEquation_ne_zero (k : K) (g : K[X]) : zeroTraceEquation k g ≠ 0 := by
  intro hz
  have h := congrArg (bivariateEquiv K) hz
  rw [bivariateEquiv_zeroTraceEquation, map_zero] at h
  exact X_pow_sub_C_ne_zero (by decide : 0 < 6) _ h

lemma totalDegree_zeroTraceEquation (k : K) (g : K[X]) (hg : g.natDegree ≤ 2) :
    (zeroTraceEquation k g).totalDegree ≤ 6 := by
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le (by simp)
  apply (totalDegree_secondPolynomial _).trans
  apply (natDegree_sub_le _ _).trans
  exact max_le (by simp) (natDegree_pow_le_of_le 3 hg)

lemma eval_zeroTraceEquation (k u y x : K) (g : K[X])
    (hy : y ^ 2 = g.eval x) (heq : u ^ 6 + y ^ 6 - x ^ 6 = k) :
    MvPolynomial.eval ![u, x] (zeroTraceEquation k g) = 0 := by
  simp only [zeroTraceEquation, map_sub, map_pow, MvPolynomial.eval_X,
    eval_secondPolynomial, eval_add, eval_pow, eval_X, eval_C,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← hy]
  linear_combination heq

lemma squareCylinderEquation_dvd_rationalGraphEquation (k : K) (g n d : K[X])
    (hd : d ≠ 0) (hdiv : C d * X - C n ∣ X ^ 6 - C (X ^ 6 + C k - g ^ 3)) :
    squareCylinderEquation g ∣ rationalGraphEquation k n d := by
  have hid := linear_sixth_divisor_identity n d (X ^ 6 + C k - g ^ 3) hd hdiv
  have heq : secondPolynomial n ^ 6 =
      (MvPolynomial.X 1 ^ 6 + MvPolynomial.C k - secondPolynomial g ^ 3) *
        secondPolynomial d ^ 6 := by
    simpa only [map_pow, map_mul, map_add, map_sub, secondPolynomial_X, secondPolynomial_C] using
      congrArg secondPolynomial hid
  refine ⟨(MvPolynomial.X 0 ^ 4 + MvPolynomial.X 0 ^ 2 * secondPolynomial g +
    secondPolynomial g ^ 2) * secondPolynomial d ^ 6, ?_⟩
  dsimp only [rationalGraphEquation, sexticRationalCertificate, squareCylinderEquation]
  rw [map_zero, zero_mul, sub_zero]
  linear_combination heq

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Decidable.lean` -/

lemma difference_witness_bound {m : ℤ} {u v : ℕ} (hm : m ≠ 0)
    (heq : (u : ℤ) ^ 6 - (v : ℤ) ^ 6 = m) :
    u ≤ m.natAbs ∧ v ≤ m.natAbs := by
  have hne : u ≠ v := by intro h; subst v; simp_all
  have hsep := sixth_power_separation u v hne
  rw [heq, ← Int.natCast_natAbs] at hsep
  have hnat : max u v ^ 5 ≤ m.natAbs := by exact_mod_cast hsep
  have hmax : max u v ≤ m.natAbs :=
    (Nat.le_self_pow (by decide : (5 : ℕ) ≠ 0) (max u v)).trans hnat
  exact ⟨(le_max_left u v).trans hmax, (le_max_right u v).trans hmax⟩

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/IntegerBox.lean` -/

namespace Counting

noncomputable def sexticBox (c : ℤ) (B : ℝ) : Finset (Fin 3 → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(⌈B⌉₊ : ℤ)) ⌈B⌉₊)).filter
    (fun z => z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c ∧ ∀ k, |(z k : ℝ)| ≤ B)

lemma mem_sexticBox (c : ℤ) (B : ℝ) (z : Fin 3 → ℤ) :
    z ∈ sexticBox c B ↔
      z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c ∧ ∀ k, |(z k : ℝ)| ≤ B := by
  classical
  rw [sexticBox, Finset.mem_filter]
  constructor
  · exact And.right
  · intro hz
    refine ⟨Fintype.mem_piFinset.mpr (fun k => ?_), hz⟩
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    have h := (hz.2 k).trans (Nat.le_ceil B)
    exact_mod_cast h

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/IntegerDiagonal.lean` -/

def IntegerDiagonalPoint (c : ℤ) (z : Fin 3 → ℤ) : Prop :=
  1 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c

lemma IntegerDiagonalPoint.nonnegative {c : ℤ} {z : Fin 3 → ℤ}
    (h : IntegerDiagonalPoint c z) (i : Fin 3) : 0 ≤ z i := by
  fin_cases i
  · exact (by decide : (0 : ℤ) ≤ 1).trans h.1
  · exact h.2.1
  · exact h.2.2.1

lemma IntegerDiagonalPoint.cast_toNat {c : ℤ} {z : Fin 3 → ℤ}
    (h : IntegerDiagonalPoint c z) (i : Fin 3) : ((z i).toNat : ℤ) = z i := by
  have hi := h.nonnegative i
  omega

lemma IntegerDiagonalPoint.toNat {c : ℤ} {z : Fin 3 → ℤ}
    (h : IntegerDiagonalPoint c z) :
    DiagonalPoint c (z 0).toNat (z 2).toNat (z 1).toNat := by
  unfold DiagonalPoint
  rw [h.cast_toNat 0, h.cast_toNat 1, h.cast_toNat 2]
  exact sub_eq_zero.mpr h.2.2.2

lemma IntegerDiagonalPoint.first_positive {c : ℤ} {z : Fin 3 → ℤ}
    (h : IntegerDiagonalPoint c z) : 1 ≤ (z 0).toNat := by
  have hi := h.1
  omega

def swapPositiveCoordinates (z : Fin 3 → ℤ) : Fin 3 → ℤ := ![z 1, z 0, z 2]

lemma swapPositiveCoordinates_involutive : Function.Involutive swapPositiveCoordinates := by
  intro z
  funext i
  fin_cases i <;> rfl

lemma swapPositiveCoordinates_injective : Function.Injective swapPositiveCoordinates :=
  swapPositiveCoordinates_involutive.injective

lemma IntegerDiagonalPoint.swap {c : ℤ} {z : Fin 3 → ℤ}
    (h : IntegerDiagonalPoint c z) (hpositive : 1 ≤ z 1) :
    IntegerDiagonalPoint c (swapPositiveCoordinates z) := by
  change 1 ≤ z 1 ∧ 0 ≤ z 0 ∧ 0 ≤ z 2 ∧ z 1 ^ 6 + z 0 ^ 6 - z 2 ^ 6 = c
  exact ⟨hpositive, h.nonnegative 0, h.2.2.1, by rw [add_comm]; exact h.2.2.2⟩

lemma height_swapPositiveCoordinates (z : Fin 3 → ℤ) (B : ℝ)
    (hz : ∀ i, |(z i : ℝ)| ≤ B) : ∀ i, |(swapPositiveCoordinates z i : ℝ)| ≤ B := by
  intro i
  fin_cases i
  · exact hz 1
  · exact hz 0
  · exact hz 2

lemma IntegerDiagonalPoint.zero_middle_bound {c : ℤ} {z : Fin 3 → ℤ}
    (hc : c ≠ 0) (h : IntegerDiagonalPoint c z) (hz : z 1 = 0) :
    ∀ i, |(z i : ℝ)| ≤ (c.natAbs : ℝ) := by
  have heq : (((z 0).toNat : ℤ) ^ 6 - ((z 2).toNat : ℤ) ^ 6) = c := by
    rw [h.cast_toNat 0, h.cast_toNat 2]
    have hp := h.2.2.2
    simpa only [hz, zero_pow (by decide : 6 ≠ 0), add_zero] using hp
  obtain ⟨hu, hx⟩ := difference_witness_bound hc heq
  have h0 : ((z 0).toNat : ℝ) = (z 0 : ℝ) := by exact_mod_cast h.cast_toNat 0
  have h2 : ((z 2).toNat : ℝ) = (z 2 : ℝ) := by exact_mod_cast h.cast_toNat 2
  intro i
  fin_cases i
  · change |(z 0 : ℝ)| ≤ _
    rw [← h0, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hu
  · change |(z 1 : ℝ)| ≤ _
    rw [hz, Int.cast_zero, abs_zero]
    exact Nat.cast_nonneg _
  · change |(z 2 : ℝ)| ≤ _
    rw [← h2, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hx

theorem card_zero_middle_points_le (c : ℤ) (hc : c ≠ 0) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ z ∈ S, IntegerDiagonalPoint c z ∧ z 1 = 0) :
    S.card ≤ (Counting.sexticBox c (c.natAbs : ℝ)).card := by
  apply Finset.card_le_card
  intro z hz
  exact (Counting.mem_sexticBox c (c.natAbs : ℝ) z).mpr
    ⟨(hS z hz).1.2.2.2, (hS z hz).1.zero_middle_bound hc (hS z hz).2⟩

-- [propext, Classical.choice, Quot.sound]

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/NewtonApproximation.lean` -/

namespace Counting

open _root_.Polynomial

variable {R : Type*} [CommRing R]

/-- One fixed-derivative Newton step improves the congruence by one order.
Only an inverse modulo the parameter is needed; no completeness is assumed. -/
theorem pow_dvd_newton_error (p : R[X]) (q y z v : R) (N : ℕ) (hN : 1 ≤ N)
    (hroot : p.eval y = 0) (hder : q ∣ v * p.derivative.eval y - 1)
    (herr : q ^ N ∣ y - z) : q ^ (N + 1) ∣ y - (z - v * p.eval z) := by
  obtain ⟨r, hr⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add y (z - y)
  have hz : p.eval z = r * (z - y) ^ 2 + p.derivative.eval y * (z - y) := by
    simpa only [hroot, add_zero, add_sub_cancel] using hr.symm
  have hdiff : q ^ N ∣ z - y := by simpa only [neg_sub] using dvd_neg.mpr herr
  have hlinear : q ^ (N + 1) ∣ (z - y) * (v * p.derivative.eval y - 1) := by
    rw [pow_succ]
    exact mul_dvd_mul hdiff hder
  have hsq : q ^ (2 * N) ∣ (z - y) ^ 2 := by
    simpa only [← pow_mul, Nat.mul_comm N 2] using pow_dvd_pow_of_dvd hdiff 2
  have hquadratic : q ^ (N + 1) ∣ v * r * (z - y) ^ 2 :=
    dvd_mul_of_dvd_right ((pow_dvd_pow q (by omega : N + 1 ≤ 2 * N)).trans hsq) _
  convert dvd_add hlinear hquadratic using 1
  rw [hz]
  ring

noncomputable def newtonApproximation (p : R[X]) (v b : R) : ℕ → R
  | 0 => b
  | n + 1 => newtonApproximation p v b n - v * p.eval (newtonApproximation p v b n)

lemma map_newtonApproximation {S : Type*} [CommRing S] (φ : R →+* S)
    (p : R[X]) (v b : R) (N : ℕ) :
    φ (newtonApproximation p v b N) = newtonApproximation (p.map φ) (φ v) (φ b) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [newtonApproximation, map_sub, map_mul, ← Polynomial.eval_map_apply, ih]

lemma newtonApproximation_eq_of_root (p : R[X]) (v b : R) (hb : p.eval b = 0) (N : ℕ) :
    newtonApproximation p v b N = b := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [newtonApproximation, ih, hb, mul_zero, sub_zero]

/-- The finite iteration approximates every root in the specified residue
class to any prescribed order. -/
theorem pow_dvd_newtonApproximation_error (p : R[X]) (q y v b : R)
    (hroot : p.eval y = 0) (hder : q ∣ v * p.derivative.eval y - 1)
    (hbase : q ∣ y - b) (N : ℕ) : q ^ (N + 1) ∣ y - newtonApproximation p v b N := by
  induction N with
  | zero => simpa only [newtonApproximation, Nat.zero_add, pow_one] using hbase
  | succ N ih =>
      exact pow_dvd_newton_error p q y (newtonApproximation p v b N) v (N + 1)
        (Nat.le_add_left 1 N) hroot hder ih

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/Determinant.lean` -/

namespace Counting

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {R : Type*} [CommRing R]

/-- Expand each row independently before taking its determinant. -/
lemma det_row_sum (g : ι → κ → ι → R) :
    Matrix.det (Matrix.of fun i j => ∑ k, g i k j) =
      ∑ f : ι → κ, Matrix.det (Matrix.of fun i j => g i (f i) j) := by
  calc
    _ = Matrix.det (Matrix.of fun i => ∑ k, g i k) := by
      congr 1
      ext i j
      simp only [Matrix.of_apply, Finset.sum_apply]
    _ = _ :=
      (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap.map_sum g

/-- A weighted row expansion forces the corresponding power to divide the
determinant. The condition on `L` is purely a finite combinatorial condition. -/
theorem pow_dvd_det_weighted_sum (p : R) (w : κ → ℕ) (C : ι → κ → R)
    (W : κ → ι → R) (L : ℕ)
    (hL : ∀ f : ι → κ, Function.Injective f → L ≤ ∑ i, w (f i)) :
    p ^ L ∣ Matrix.det (Matrix.of fun i j => ∑ k, (C i k * p ^ w k) * W k j) := by
  classical
  rw [det_row_sum]
  apply Finset.dvd_sum
  intro f _
  have hd := Matrix.det_mul_column (fun i => C i (f i) * p ^ w (f i))
    (Matrix.of fun i j => W (f i) j)
  simp only [Matrix.of_apply] at hd
  rw [hd]
  by_cases hf : Function.Injective f
  · have hp : p ^ L ∣ p ^ (∑ i, w (f i)) := pow_dvd_pow p (hL f hf)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _
  · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hf
    have hzero : Matrix.det (Matrix.of fun i j => W (f i) j) = 0 :=
      Matrix.det_zero_of_row_eq hne (by change W (f i) = W (f j); rw [heq])
    rw [hzero, mul_zero]
    exact dvd_zero _

/-- Entrywise congruences imply the corresponding determinant congruence. -/
lemma dvd_det_sub_det (q : R) (A B : Matrix ι ι R)
    (h : ∀ i j, q ∣ A i j - B i j) : q ∣ A.det - B.det := by
  let I : Ideal R := Ideal.span {q}
  let φ := Ideal.Quotient.mk I
  have heq : A.map φ = B.map φ := by
    ext i j
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr (h i j)
  have hdet : φ A.det = φ B.det :=
    (φ.map_det A).trans ((congrArg Matrix.det heq).trans (φ.map_det B).symm)
  have hz : φ (A.det - B.det) = 0 := by rw [map_sub, hdet, sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

/-- Divisibility survives an entrywise approximation to sufficiently high
order. This permits truncated local expansions in place of exact ones. -/
lemma pow_dvd_det_of_approximation (p : R) (L N : ℕ) (hLN : L ≤ N)
    (A B : Matrix ι ι R) (happrox : ∀ i j, p ^ N ∣ A i j - B i j)
    (hB : p ^ L ∣ B.det) : p ^ L ∣ A.det := by
  have hdiff : p ^ L ∣ A.det - B.det :=
    (pow_dvd_pow p hLN).trans (dvd_det_sub_det (p ^ N) A B happrox)
  simpa only [sub_add_cancel] using dvd_add hdiff hB

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/UnivariateDeterminant.lean` -/

namespace Counting

open scoped BigOperators _root_.Polynomial

lemma choose_card_two_le_sum (S : Finset ℕ) : S.card.choose 2 ≤ ∑ k ∈ S, k := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
      have ha : a ∉ S := fun h => (hmax a h).false
      have hcard : S.card ≤ a := by
        have hsub : S ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hmax x hx)
        simpa using Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right,
        Finset.sum_insert ha]
      exact Nat.add_le_add hcard ih

lemma choose_card_two_le_sum_injective {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hf : Function.Injective f) : (Fintype.card ι).choose 2 ≤ ∑ i, f i := by
  classical
  have h := choose_card_two_le_sum (Finset.univ.image f)
  simpa only [Finset.card_image_of_injective _ hf, Finset.card_univ,
    Finset.sum_image (fun i _ j _ h => hf h)] using h

variable {R : Type*} [CommRing R]

/-- Evaluation on a one-variable residue class yields the exact divisor
`p^(s choose 2)`. The ring and the polynomials are arbitrary. -/
theorem pow_dvd_univariate_eval_det {s : ℕ} (p : R) (F : Fin s → R[X]) (x : Fin s → R) :
    p ^ s.choose 2 ∣ Matrix.det (Matrix.of fun i j => (F i).eval (p * x j)) := by
  classical
  let S : Finset ℕ := Finset.univ.biUnion (fun i => (F i).support)
  have heval (i j : Fin s) :
      (F i).eval (p * x j) = ∑ k : S, ((F i).coeff k * p ^ (k : ℕ)) * x j ^ (k : ℕ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
    calc
      _ = ∑ k ∈ S, (F i).coeff k * (p * x j) ^ k := by
        apply Finset.sum_subset
        · intro k hk
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hk⟩
        · intro k _ hk
          have hk0 : (F i).coeff k = 0 := Polynomial.notMem_support_iff.mp hk
          rw [hk0, zero_mul]
      _ = ∑ k : S, (F i).coeff k * (p * x j) ^ (k : ℕ) :=
        (Finset.sum_coe_sort S _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_pow]
        ring
  simp_rw [heval]
  apply pow_dvd_det_weighted_sum p (fun k : S => (k : ℕ))
    (fun i k => (F i).coeff k) (fun k j => x j ^ (k : ℕ))
  intro f hf
  simpa only [Fintype.card_fin] using choose_card_two_le_sum_injective
    (fun i => (f i : ℕ)) (Subtype.val_injective.comp hf)

theorem pow_dvd_univariate_eval_det_translate {s : ℕ} (p a : R)
    (F : Fin s → R[X]) (x : Fin s → R) :
    p ^ s.choose 2 ∣ Matrix.det (Matrix.of fun i j => (F i).eval (a + p * x j)) := by
  simpa only [Polynomial.taylor_eval, add_comm a] using
    pow_dvd_univariate_eval_det p (fun i => Polynomial.taylor a (F i)) x

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveLocalDeterminant.lean` -/

namespace Counting

open _root_.Polynomial

variable {R : Type*} [CommRing R]

lemma bivariate_eval_commute (P : R[X][X]) (x y : R) :
    (P.map (evalRingHom x)).eval y = (P.eval (C y)).eval x := by
  simpa only [Polynomial.coe_evalRingHom, eval_C] using
    Polynomial.eval_map_apply (evalRingHom x) (C y) (p := P)

lemma dvd_bivariate_eval_sub (P : R[X][X]) (q x y a b : R)
    (hx : q ∣ x - a) (hy : q ∣ y - b) :
    q ∣ (P.map (evalRingHom x)).eval y - (P.map (evalRingHom a)).eval b := by
  have hfirst := hx.trans (Polynomial.sub_dvd_eval_sub x a (P.eval (C y)))
  rw [← bivariate_eval_commute, ← bivariate_eval_commute] at hfirst
  have hsecond := hy.trans (Polynomial.sub_dvd_eval_sub y b (P.map (evalRingHom a)))
  simpa only [sub_add_sub_cancel] using dvd_add hfirst hsecond

/-- The inner variable is free and the outer variable is solved by finite
Newton iteration. Evaluation commutes with every iteration. -/
lemma eval_newton_graph (P : R[X][X]) (v b x : R) (N : ℕ) :
    (newtonApproximation P (C v) (C b) N).eval x =
      newtonApproximation (P.map (evalRingHom x)) v b N := by
  simpa only [Polynomial.coe_evalRingHom, eval_C] using
    map_newtonApproximation (evalRingHom x) P (C v) (C b) N

lemma pow_dvd_newton_graph_error (P : R[X][X]) (q v b x y : R) (N : ℕ)
    (hroot : (P.map (evalRingHom x)).eval y = 0)
    (hder : q ∣ v * (P.map (evalRingHom x)).derivative.eval y - 1)
    (hbase : q ∣ y - b) :
    q ^ (N + 1) ∣ y - (newtonApproximation P (C v) (C b) N).eval x := by
  rw [eval_newton_graph]
  exact pow_dvd_newtonApproximation_error _ q y v b hroot hder hbase N

/-- Every polynomial restricted to the curve is congruent to a polynomial
in the free variable, to arbitrary finite order. -/
lemma pow_dvd_curve_polynomial_graph_error (P F : R[X][X]) (q v b x y : R) (N : ℕ)
    (hroot : (P.map (evalRingHom x)).eval y = 0)
    (hder : q ∣ v * (P.map (evalRingHom x)).derivative.eval y - 1)
    (hbase : q ∣ y - b) :
    q ^ (N + 1) ∣ (F.map (evalRingHom x)).eval y -
      (F.eval (newtonApproximation P (C v) (C b) N)).eval x := by
  have h := (pow_dvd_newton_graph_error P q v b x y N hroot hder hbase).trans
    (Polynomial.sub_dvd_eval_sub y ((newtonApproximation P (C v) (C b) N).eval x)
      (F.map (evalRingHom x)))
  have heq : (F.map (evalRingHom x)).eval
      ((newtonApproximation P (C v) (C b) N).eval x) =
      (F.eval (newtonApproximation P (C v) (C b) N)).eval x :=
    Polynomial.eval_map_apply (evalRingHom x) _
  rwa [heq] at h

/-- A common inverse derivative modulo `q` yields the optimal one-dimensional
local divisor for all evaluation determinants on the plane curve. -/
theorem pow_dvd_plane_curve_eval_det {s : ℕ} (P : R[X][X]) (F : Fin s → R[X][X])
    (q v a b : R) (x y : Fin s → R)
    (hroot : ∀ j, (P.map (evalRingHom (a + q * x j))).eval (y j) = 0)
    (hder : ∀ j, q ∣ v * (P.map (evalRingHom (a + q * x j))).derivative.eval (y j) - 1)
    (hbase : ∀ j, q ∣ y j - b) :
    q ^ s.choose 2 ∣ Matrix.det (Matrix.of fun i j =>
      ((F i).map (evalRingHom (a + q * x j))).eval (y j)) := by
  let N := s.choose 2
  let G : Fin s → R[X] := fun i => (F i).eval (newtonApproximation P (C v) (C b) N)
  apply pow_dvd_det_of_approximation q N (N + 1) (Nat.le_succ N) _
    (Matrix.of fun i j => (G i).eval (a + q * x j))
  · intro i j
    exact pow_dvd_curve_polynomial_graph_error P (F i) q v b (a + q * x j) (y j) N
      (hroot j) (hder j) (hbase j)
  · exact pow_dvd_univariate_eval_det_translate q a G x

/-- The usual smooth-residue-class hypothesis supplies the inverse derivative
and hence the determinant divisor. This works over the integers directly. -/
theorem pow_dvd_plane_curve_eval_det_of_congruence {s : ℕ}
    (P : R[X][X]) (F : Fin s → R[X][X]) (q a b : R) (x y : Fin s → R)
    (hcop : IsCoprime q ((P.map (evalRingHom a)).derivative.eval b))
    (hroot : ∀ j, (P.map (evalRingHom (x j))).eval (y j) = 0)
    (hx : ∀ j, q ∣ x j - a) (hy : ∀ j, q ∣ y j - b) :
    q ^ s.choose 2 ∣ Matrix.det (Matrix.of fun i j =>
      ((F i).map (evalRingHom (x j))).eval (y j)) := by
  obtain ⟨v, w, hvw⟩ := hcop.symm
  have hv : q ∣ v * (P.map (evalRingHom a)).derivative.eval b - 1 := by
    refine ⟨-w, ?_⟩
    linear_combination hvw
  choose z hz using hx
  have hcoord (j) : x j = a + q * z j := by linear_combination hz j
  have hder (j) : q ∣ v * (P.map (evalRingHom (x j))).derivative.eval (y j) - 1 := by
    have hdiff := dvd_bivariate_eval_sub P.derivative q (x j) (y j) a b ⟨z j, hz j⟩ (hy j)
    simp only [← Polynomial.derivative_map] at hdiff
    have h := dvd_add (dvd_mul_of_dvd_right hdiff v) hv
    convert h using 1
    ring
  have h := pow_dvd_plane_curve_eval_det P F q v a b z y
    (fun j => by rw [← hcoord]; exact hroot j)
    (fun j => by rw [← hcoord]; exact hder j) hy
  simpa only [← hcoord] using h

-- [propext, Classical.choice, Quot.sound]
-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveCoordinates.lean` -/

namespace Counting

open _root_.Polynomial
open Erdos477.Geometry

variable {R : Type*} [CommRing R]

lemma bivariateEquiv_pderiv_zero (P : MvPolynomial (Fin 2) R) :
    bivariateEquiv R (MvPolynomial.pderiv 0 P) = (bivariateEquiv R P).derivative := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [bivariateEquiv_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      fin_cases i
      · simp [hp, bivariateEquiv_X_zero, mul_comm]
      · simp [hp, bivariateEquiv_X_one, mul_comm]

lemma eval_bivariateEquiv_map (P : MvPolynomial (Fin 2) R) (x y : R) :
    ((bivariateEquiv R P).map (evalRingHom x)).eval y = MvPolynomial.eval ![y, x] P := by
  rw [eval_map]
  exact bivariateEquiv_eval P x y

lemma eval_derivative_bivariateEquiv_map (P : MvPolynomial (Fin 2) R) (x y : R) :
    ((bivariateEquiv R P).map (evalRingHom x)).derivative.eval y =
      MvPolynomial.eval ![y, x] (MvPolynomial.pderiv 0 P) := by
  rw [derivative_map, ← bivariateEquiv_pderiv_zero, eval_bivariateEquiv_map]

/-- The local determinant estimate expressed in the same coordinates as
the plane curve and its partial derivative. -/
theorem pow_dvd_curve_mv_eval_det_of_congruence {s : ℕ}
    (P : MvPolynomial (Fin 2) R) (F : Fin s → MvPolynomial (Fin 2) R)
    (q : R) (a : Fin 2 → R) (z : Fin s → Fin 2 → R)
    (hcop : IsCoprime q (MvPolynomial.eval a (MvPolynomial.pderiv 0 P)))
    (hroot : ∀ j, MvPolynomial.eval (z j) P = 0)
    (hclass : ∀ j k, q ∣ z j k - a k) :
    q ^ s.choose 2 ∣ Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) := by
  have ha : ![a 0, a 1] = a := by ext k; fin_cases k <;> rfl
  have hz (j) : ![z j 0, z j 1] = z j := by ext k; fin_cases k <;> rfl
  have h := pow_dvd_plane_curve_eval_det_of_congruence (bivariateEquiv R P)
    (fun i => bivariateEquiv R (F i)) q (a 1) (a 0) (fun j => z j 1) (fun j => z j 0)
    (by simpa only [eval_derivative_bivariateEquiv_map, ha] using hcop)
    (fun j => by simpa only [eval_bivariateEquiv_map, hz] using hroot j)
    (fun j => hclass j 1) (fun j => hclass j 0)
  simpa only [eval_bivariateEquiv_map, hz] using h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SeparatingProjection.lean` -/

namespace Geometry

variable {K : Type*} [Field K] [Infinite K]

/-- A shear can separate any finite set of plane points while avoiding any
prescribed finite set of slopes. -/
theorem exists_separating_slope (S : Finset (K × K)) (T : Finset K) :
    ∃ a : K, a ∉ T ∧ Set.InjOn (fun z : K × K => z.1 + a * z.2) (S : Set (K × K)) := by
  classical
  let pairs := (S ×ˢ S).filter (fun z => z.1.2 ≠ z.2.2)
  let bad := pairs.image (fun z => (z.2.1 - z.1.1) / (z.1.2 - z.2.2))
  obtain ⟨a, ha⟩ := (T ∪ bad).exists_notMem
  have hT : a ∉ T := fun h => ha (Finset.mem_union_left _ h)
  have hbad : a ∉ bad := fun h => ha (Finset.mem_union_right _ h)
  refine ⟨a, hT, ?_⟩
  intro z hz w hw heq
  change z.1 + a * z.2 = w.1 + a * w.2 at heq
  by_cases hy : z.2 = w.2
  · apply Prod.ext
    · rw [hy] at heq
      exact add_right_cancel heq
    · exact hy
  · have hslope : a = (w.1 - z.1) / (z.2 - w.2) := by
      apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
      linear_combination heq
    apply (hbad ?_).elim
    exact Finset.mem_image.mpr ⟨(z, w),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hy⟩, hslope.symm⟩

theorem exists_separating_second_slope (S : Finset (K × K)) :
    ∃ a : K, Set.InjOn (fun z : K × K => z.2 + a * z.1) (S : Set (K × K)) := by
  classical
  obtain ⟨a, _, ha⟩ := exists_separating_slope (S.image Prod.swap) ∅
  refine ⟨a, ?_⟩
  intro z hz w hw hzw
  have h := ha (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    (Finset.mem_image.mpr ⟨w, hw, rfl⟩) hzw
  exact Prod.swap_injective h

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/Shear.lean` -/

namespace Geometry

variable {K : Type*} [Field K]

noncomputable def shear (a : K) : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0]

@[simp] lemma shear_C (a b : K) : shear a (MvPolynomial.C b) = MvPolynomial.C b := by
  simp [shear]

@[simp] lemma shear_X_zero (a : K) : shear a (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [shear]

@[simp] lemma shear_X_one (a : K) : shear a (MvPolynomial.X 1) =
    MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0 := by
  simp [shear]

lemma shear_comp_neg (a : K) : (shear a).comp (shear (-a)) = RingHom.id _ := by
  ext i : 2
  · simp
  · fin_cases i
    · simp
    · simp

noncomputable def shearEquiv (a : K) : MvPolynomial (Fin 2) K ≃+* MvPolynomial (Fin 2) K :=
  { toFun := fun P => shear a P
    invFun := fun P => shear (-a) P
    left_inv := fun P => by
      have h := congrArg (fun φ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K => φ P)
        (shear_comp_neg (-a))
      simpa only [neg_neg, RingHom.comp_apply, RingHom.id_apply] using h
    right_inv := fun P => congrArg
      (fun φ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K => φ P) (shear_comp_neg a)
    map_mul' := (shear a).map_mul
    map_add' := (shear a).map_add }

lemma totalDegree_shear_le (a : K) (P : MvPolynomial (Fin 2) K) :
    (shear a P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_linear_substitution
  intro i
  fin_cases i
  · simp
  · change (MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 1
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · simp
    · have h := MvPolynomial.totalDegree_mul (MvPolynomial.C a) (MvPolynomial.X (0 : Fin 2))
      simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using h

lemma totalDegree_shear (a : K) (P : MvPolynomial (Fin 2) K) :
    (shear a P).totalDegree = P.totalDegree := by
  apply (totalDegree_shear_le a P).antisymm
  have h := totalDegree_shear_le (-a) (shear a P)
  have hinv := (shearEquiv a).left_inv P
  change shear (-a) (shear a P) = P at hinv
  rwa [hinv] at h

lemma eval_shear (a x y : K) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval ![x, y + a * x] (shear a P) = MvPolynomial.eval ![x, y] P := by
  have hhom : (MvPolynomial.eval ![x, y + a * x]).comp (shear a) =
      MvPolynomial.eval ![x, y] := by
    ext i : 2
    · simp
    · fin_cases i
      · simp
      · simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) K →+* K => φ P) hhom

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PlaneBezout.lean` -/

namespace Geometry

variable {K : Type*} [Field K] [Infinite K]

/-- An irreducible plane polynomial of degree `d` and a polynomial of degree
`e` not divisible by it have at most `d*e` distinct common affine zeroes. -/
theorem card_common_zeroes_le (P Q : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hPQ : ¬ P ∣ Q) (S : Finset (K × K))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![z.1, z.2] P = 0 ∧
      MvPolynomial.eval ![z.1, z.2] Q = 0) :
    S.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  obtain ⟨a, ha⟩ := exists_separating_second_slope S
  let τ : K × K → K × K := fun z => (z.2 + a * z.1, z.1)
  let T := S.image τ
  let e := (shearEquiv a).trans (bivariateEquiv K).toRingEquiv
  let f := e P
  let g := e Q
  have hτ : Function.Injective τ := by
    intro z w h
    have hfst := congrArg Prod.fst h
    have hsnd : z.1 = w.1 := congrArg Prod.snd h
    apply Prod.ext hsnd
    change z.2 + a * z.1 = w.2 + a * w.1 at hfst
    rw [hsnd] at hfst
    exact add_right_cancel hfst
  have hcard : T.card = S.card := Finset.card_image_of_injective S hτ
  have hf : Irreducible f := (MulEquiv.irreducible_iff e).mpr hP
  have hfg : ¬ f ∣ g := by
    intro h
    apply hPQ
    simpa only [f, g, RingEquiv.symm_apply_apply] using map_dvd e.symm h
  have hfdegree (j) (hj : f.coeff j ≠ 0) :
      (f.coeff j).natDegree + j ≤ P.totalDegree := by
    have h := bivariateEquiv_coeff_degree (shear a P) j hj
    rwa [totalDegree_shear] at h
  have hgdegree (j) (hj : g.coeff j ≠ 0) :
      (g.coeff j).natDegree + j ≤ Q.totalDegree := by
    have h := bivariateEquiv_coeff_degree (shear a Q) j hj
    rwa [totalDegree_shear] at h
  have hT (z) (hz : z ∈ T) : bivariateEval z.1 z.2 f = 0 ∧
      bivariateEval z.1 z.2 g = 0 := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    change bivariateEval (w.2 + a * w.1) w.1 (bivariateEquiv K (shear a P)) = 0 ∧
      bivariateEval (w.2 + a * w.1) w.1 (bivariateEquiv K (shear a Q)) = 0
    rw [bivariateEquiv_eval, bivariateEquiv_eval, eval_shear, eval_shear]
    exact hS w hw
  have hproj : Set.InjOn Prod.fst (T : Set (K × K)) := by
    intro z hz w hw hzw
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    exact congrArg τ (ha hz' hw' hzw)
  rw [← hcard]
  exact card_common_zeroes_le_of_irreducible_projection f g P.totalDegree Q.totalDegree
    hfdegree hgdegree hf hfg T hT hproj

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SurfaceIrreducible.lean` -/

namespace Geometry

variable {σ K : Type*} [Field K]

lemma eval_pderiv_eq_zero_of_mem_ker_sq (x : σ → K) (i : σ)
    (P : MvPolynomial σ K) (hP : P ∈ RingHom.ker (MvPolynomial.eval x) ^ 2) :
    MvPolynomial.eval x (MvPolynomial.pderiv i P) = 0 := by
  rw [pow_two] at hP
  refine Submodule.mul_induction_on hP ?_ ?_
  · intro a ha b hb
    have ha0 := RingHom.mem_ker.mp ha
    have hb0 := RingHom.mem_ker.mp hb
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, ha0, hb0, mul_zero, zero_mul,
      add_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb, add_zero]

/-- A simple zero of the coefficient polynomial supplies an Eisenstein ideal. -/
theorem irreducible_X_pow_sub_of_simple_zero (g : MvPolynomial σ K)
    (x : σ → K) (hg : MvPolynomial.eval x g = 0) (i : σ)
    (hderiv : MvPolynomial.eval x (MvPolynomial.pderiv i g) ≠ 0)
    (n : ℕ) (hn : 0 < n) : Irreducible (Polynomial.X ^ n - Polynomial.C g) := by
  let I := RingHom.ker (MvPolynomial.eval x)
  have hprime : I.IsPrime := RingHom.ker_isPrime _
  have hmonic := Polynomial.monic_X_pow_sub_C g hn.ne'
  have hdegree : (Polynomial.X ^ n - Polynomial.C g).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C
  have hmem : ∀ j < (Polynomial.X ^ n - Polynomial.C g).natDegree,
      (Polynomial.X ^ n - Polynomial.C g).coeff j ∈ I := by
    intro j hj
    rw [hdegree] at hj
    by_cases hj0 : j = 0
    · subst j
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hn.ne, if_false,
        Polynomial.coeff_C_zero, zero_sub]
      exact I.neg_mem (RingHom.mem_ker.mpr hg)
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ne_of_lt hj, if_false,
        Polynomial.coeff_C, hj0, sub_zero]
      exact I.zero_mem
  have hnot : (Polynomial.X ^ n - Polynomial.C g).coeff 0 ∉ I ^ 2 := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hn.ne, if_false,
      Polynomial.coeff_C_zero, zero_sub]
    intro h
    have hgI : g ∈ I ^ 2 := (Ideal.neg_mem_iff _).mp h
    exact hderiv (eval_pderiv_eq_zero_of_mem_ker_sq x i g hgI)
  exact (hmonic.isEisensteinAt_of_mem_of_notMem hprime.ne_top
    (fun hj => hmem _ hj) hnot).irreducible hprime hmonic.isPrimitive (by rw [hdegree]; exact hn)

noncomputable def sexticSurface (c : K) : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 - MvPolynomial.X 2 ^ 6 - MvPolynomial.C c

lemma finSuccEquiv_sexticSurface (c : K) :
    MvPolynomial.finSuccEquiv K 2 (sexticSurface c) =
      Polynomial.X ^ 6 - Polynomial.C
        (MvPolynomial.C c - MvPolynomial.X (0 : Fin 2) ^ 6 + MvPolynomial.X 1 ^ 6) := by
  simp only [Nat.reduceAdd, sexticSurface, Fin.isValue, MvPolynomial.finSuccEquiv_apply,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Fin.cases_zero, MvPolynomial.eval₂_C,
    RingHom.coe_comp, Function.comp_apply, map_add, map_sub, map_pow]
  change Polynomial.X ^ 6 + Polynomial.C (MvPolynomial.X (0 : Fin 2)) ^ 6 -
    Polynomial.C (MvPolynomial.X (1 : Fin 2)) ^ 6 - Polynomial.C (MvPolynomial.C c) = _
  ring

lemma totalDegree_sexticSurface_le (c : K) : (sexticSurface c).totalDegree ≤ 6 := by
  apply (MvPolynomial.totalDegree_sub_C_le _ c).trans
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  · simp

/-- Irreducibility is proved over every algebraically closed field of
characteristic zero, so it includes the required geometric irreducibility. -/
theorem irreducible_sexticSurface [CharZero K] [IsAlgClosed K]
    (c : K) (hc : c ≠ 0) : Irreducible (sexticSurface c) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 6)
  have ha0 : a ≠ 0 := by
    intro h
    simp only [h, zero_pow (by decide : 6 ≠ 0)] at ha
    exact hc ha.symm
  let g : MvPolynomial (Fin 2) K :=
    MvPolynomial.C c - MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6
  have hg : MvPolynomial.eval ![a, 0] g = 0 := by simp [g, ha]
  have hderiv : MvPolynomial.eval ![a, 0] (MvPolynomial.pderiv 0 g) ≠ 0 := by
    have h6 : (6 : K) ≠ 0 := by norm_num
    simpa [g, MvPolynomial.pderiv_pow] using neg_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 5 ha0))
  have hirr := irreducible_X_pow_sub_of_simple_zero g ![a, 0] hg 0 hderiv 6 (by decide)
  have heq : MvPolynomial.finSuccEquiv K 2 (sexticSurface c) =
      Polynomial.X ^ 6 - Polynomial.C g := finSuccEquiv_sexticSurface c
  rw [← heq] at hirr
  exact (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv K 2)).mp hirr

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/Monomials.lean` -/

namespace Counting

/-- The exponent pairs of monomials of total degree less than `m`. -/
def monomialsBelow (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).biUnion Finset.HasAntidiagonal.antidiagonal

@[simp] lemma mem_monomialsBelow {m : ℕ} {e : ℕ × ℕ} :
    e ∈ monomialsBelow m ↔ e.1 + e.2 < m := by
  simp only [monomialsBelow, Finset.mem_biUnion, Finset.mem_range,
    Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨k, hk, he⟩
    omega
  · intro h
    exact ⟨e.1 + e.2, h, rfl⟩

lemma monomialsBelow_succ (m : ℕ) :
    monomialsBelow (m + 1) = monomialsBelow m ∪ Finset.HasAntidiagonal.antidiagonal m := by
  ext e
  simp only [mem_monomialsBelow, Finset.mem_union, Finset.HasAntidiagonal.mem_antidiagonal]
  omega

lemma monomialsBelow_disjoint (m : ℕ) :
    Disjoint (monomialsBelow m) (Finset.HasAntidiagonal.antidiagonal m) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have hlt := mem_monomialsBelow.mp he
  have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp he'
  omega

lemma two_mul_card_monomialsBelow (m : ℕ) :
    2 * (monomialsBelow m).card = m * (m + 1) := by
  induction m with
  | zero => simp [monomialsBelow]
  | succ m ih =>
    rw [monomialsBelow_succ, Finset.card_union_of_disjoint (monomialsBelow_disjoint m),
      Finset.Nat.card_antidiagonal]
    nlinarith

/-- Total deficit below a threshold; this governs the smallest possible sum
of the weights of distinct monomials. -/
def monomialDeficit (m : ℕ) : ℕ :=
  ∑ e ∈ monomialsBelow m, (m - (e.1 + e.2))

lemma monomialDeficit_succ (m : ℕ) :
    monomialDeficit (m + 1) =
      monomialDeficit m + (monomialsBelow m).card + (m + 1) := by
  unfold monomialDeficit
  rw [monomialsBelow_succ, Finset.sum_union (monomialsBelow_disjoint m)]
  have hold : (∑ e ∈ monomialsBelow m, (m + 1 - (e.1 + e.2))) =
      (∑ e ∈ monomialsBelow m, (m - (e.1 + e.2))) + (monomialsBelow m).card := by
    rw [show (monomialsBelow m).card = ∑ _e ∈ monomialsBelow m, 1 by simp,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have := mem_monomialsBelow.mp he
    omega
  have hnew : (∑ e ∈ Finset.HasAntidiagonal.antidiagonal m, (m + 1 - (e.1 + e.2))) = m + 1 := by
    calc
      _ = ∑ _e ∈ Finset.HasAntidiagonal.antidiagonal m, 1 := by
        apply Finset.sum_congr rfl
        intro e he
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp he
        omega
      _ = m + 1 := by simp
  rw [hold, hnew]

lemma six_mul_monomialDeficit (m : ℕ) :
    6 * monomialDeficit m = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => simp [monomialDeficit, monomialsBelow]
  | succ m ih =>
    rw [monomialDeficit_succ]
    have hc := two_mul_card_monomialsBelow m
    nlinarith

lemma monomialDeficit_eq (m : ℕ) :
    monomialDeficit m = m * (m + 1) * (m + 2) / 6 := by
  have := six_mul_monomialDeficit m
  omega

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SexticMonomials.lean` -/

namespace Counting

/-- Sum of the total degrees of two-variable monomials below a threshold. -/
def monomialWeight (m : ℕ) : ℕ := ∑ e ∈ monomialsBelow m, (e.1 + e.2)

lemma monomialWeight_add_deficit (m : ℕ) :
    monomialWeight m + monomialDeficit m = m * (monomialsBelow m).card := by
  rw [monomialWeight, monomialDeficit, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _e ∈ monomialsBelow m, m := by
      apply Finset.sum_congr rfl
      intro e he
      have h := (mem_monomialsBelow.mp he).le
      omega
    _ = _ := by simp [mul_comm]

lemma three_mul_monomialWeight (m : ℕ) :
    3 * monomialWeight m + m * (m + 1) = m ^ 2 * (m + 1) := by
  have hw := monomialWeight_add_deficit m
  have hd := six_mul_monomialDeficit m
  have hc := congrArg (fun n : ℕ => m * n) (two_mul_card_monomialsBelow m)
  nlinarith

/-- The last exponent is below six; the other two exponents fill a triangle.
The indexing parameter `n` gives total degree at most `n+5`. -/
abbrev SexticMonomial (n : ℕ) :=
  Σ k : Fin 6, ↥(monomialsBelow (n + k.val + 1))

def sexticDegree {n : ℕ} (a : SexticMonomial n) : ℕ :=
  a.2.val.1 + a.2.val.2 + (5 - a.1.val)

lemma sexticDegree_le {n : ℕ} (a : SexticMonomial n) : sexticDegree a ≤ n + 5 := by
  have h := mem_monomialsBelow.mp a.2.property
  have hk := a.1.isLt
  unfold sexticDegree
  omega

lemma card_sexticMonomial (n : ℕ) :
    Fintype.card (SexticMonomial n) = 3 * n ^ 2 + 24 * n + 56 := by
  have h : 2 * Fintype.card (SexticMonomial n) = 2 * (3 * n ^ 2 + 24 * n + 56) := by
    rw [Fintype.card_sigma, Finset.mul_sum]
    simp only [Fintype.card_coe, two_mul_card_monomialsBelow]
    simp only [Fin.sum_univ_six]
    norm_num
    ring
  omega

lemma weighted_slice (m k : ℕ) :
    6 * (monomialWeight m + k * (monomialsBelow m).card) + 2 * m * (m + 1) =
      2 * m ^ 2 * (m + 1) + 3 * k * m * (m + 1) := by
  have hw := three_mul_monomialWeight m
  have hc := congrArg (fun n : ℕ => k * n) (two_mul_card_monomialsBelow m)
  nlinarith

lemma sum_sexticDegree (n : ℕ) :
    2 * (∑ a : SexticMonomial n, sexticDegree a) =
      4 * n ^ 3 + 57 * n ^ 2 + 263 * n + 420 := by
  let w : Fin 6 → ℕ := fun k =>
    monomialWeight (n + k.val + 1) +
      (5 - k.val) * (monomialsBelow (n + k.val + 1)).card
  have hsum : (∑ a : SexticMonomial n, sexticDegree a) = ∑ k : Fin 6, w k := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [sexticDegree, w]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    rw [mul_comm]
    congr 1
    exact Finset.sum_coe_sort (monomialsBelow (n + k.val + 1))
      (fun e : ℕ × ℕ => e.1 + e.2)
  rw [hsum]
  have h0 := weighted_slice (n + 1) 5
  have h1 := weighted_slice (n + 2) 4
  have h2 := weighted_slice (n + 3) 3
  have h3 := weighted_slice (n + 4) 2
  have h4 := weighted_slice (n + 5) 1
  have h5 := weighted_slice (n + 6) 0
  simp only [Fin.sum_univ_six, w]
  norm_num
  nlinarith

-- [propext, Classical.choice, Quot.sound]
-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SexticPolynomials.lean` -/

namespace Counting

noncomputable def sexticExponent {n : ℕ} (a : SexticMonomial n) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a.2.val.1, a.2.val.2, 5 - a.1.val]

@[simp] lemma sexticExponent_zero {n : ℕ} (a : SexticMonomial n) :
    sexticExponent a 0 = a.2.val.1 := rfl

@[simp] lemma sexticExponent_one {n : ℕ} (a : SexticMonomial n) :
    sexticExponent a 1 = a.2.val.2 := rfl

@[simp] lemma sexticExponent_two {n : ℕ} (a : SexticMonomial n) :
    sexticExponent a 2 = 5 - a.1.val := rfl

lemma sexticExponent_injective {n : ℕ} :
    Function.Injective (sexticExponent (n := n)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  have hij : i = j := by
    have h := congrArg (fun e : Fin 3 →₀ ℕ => e 2) hab
    simp only [sexticExponent_two] at h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  subst j
  apply congrArg (Sigma.mk i)
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun e : Fin 3 →₀ ℕ => e 0) hab
  · exact congrArg (fun e : Fin 3 →₀ ℕ => e 1) hab

lemma sum_sexticExponent {n : ℕ} (a : SexticMonomial n) :
    (sexticExponent a).sum (fun _ k => k) = sexticDegree a := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_three, sexticExponent_zero, sexticExponent_one,
    sexticExponent_two, sexticDegree]

noncomputable def sexticPolynomial {n : ℕ} (a : SexticMonomial n) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.monomial (sexticExponent a) 1

noncomputable def sexticCombination {n : ℕ} (v : SexticMonomial n → ℤ) :
    MvPolynomial (Fin 3) ℤ :=
  ∑ a, MvPolynomial.monomial (sexticExponent a) (v a)

lemma coeff_sexticCombination {n : ℕ} (v : SexticMonomial n → ℤ) (a : SexticMonomial n) :
    (sexticCombination v).coeff (sexticExponent a) = v a := by
  classical
  simp [sexticCombination, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    sexticExponent_injective.eq_iff]

lemma sexticCombination_ne_zero {n : ℕ} (v : SexticMonomial n → ℤ) (hv : ∃ a, v a ≠ 0) :
    sexticCombination v ≠ 0 := by
  obtain ⟨a, ha⟩ := hv
  intro h
  have hcoeff := congrArg (MvPolynomial.coeff (sexticExponent a)) h
  rw [coeff_sexticCombination, MvPolynomial.coeff_zero] at hcoeff
  exact ha hcoeff

lemma degreeOf_sexticCombination {n : ℕ} (v : SexticMonomial n → ℤ) :
    (sexticCombination v).degreeOf 2 ≤ 5 := by
  classical
  apply (MvPolynomial.degreeOf_sum_le 2 _ _).trans
  apply Finset.sup_le
  intro a _
  by_cases ha : v a = 0
  · simp [ha]
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ ha, sexticExponent_two]
    exact Nat.sub_le _ _

lemma totalDegree_sexticCombination {n : ℕ} (v : SexticMonomial n → ℤ) :
    (sexticCombination v).totalDegree ≤ n + 5 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans
    ((sum_sexticExponent a).le.trans (sexticDegree_le a))

lemma eval_sexticPolynomial {n : ℕ} (a : SexticMonomial n) (z : Fin 3 → ℤ) :
    MvPolynomial.eval z (sexticPolynomial a) =
      z 0 ^ a.2.val.1 * z 1 ^ a.2.val.2 * z 2 ^ (5 - a.1.val) := by
  rw [sexticPolynomial, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_three, sexticExponent_zero, sexticExponent_one, sexticExponent_two]

lemma eval_sexticCombination {n : ℕ} (v : SexticMonomial n → ℤ) (z : Fin 3 → ℤ) :
    MvPolynomial.eval z (sexticCombination v) =
      ∑ a, v a * MvPolynomial.eval z (sexticPolynomial a) := by
  simp [sexticCombination, sexticPolynomial, MvPolynomial.eval_monomial]

lemma abs_eval_sexticPolynomial_le {n : ℕ} (a : SexticMonomial n) (z : Fin 3 → ℤ)
    (B : ℝ) (hB : 0 ≤ B) (hz : ∀ k, |(z k : ℝ)| ≤ B) :
    |(MvPolynomial.eval z (sexticPolynomial a) : ℝ)| ≤ B ^ sexticDegree a := by
  rw [eval_sexticPolynomial]
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  calc
    _ ≤ B ^ a.2.val.1 * B ^ a.2.val.2 * B ^ (5 - a.1.val) := by
      gcongr
      · exact hz 0
      · exact hz 1
      · exact hz 2
    _ = _ := by rw [sexticDegree, pow_add, pow_add]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SurfacePolynomial.lean` -/

namespace Counting

noncomputable def sexticSurface (c : ℤ) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 - MvPolynomial.X 2 ^ 6 - MvPolynomial.C c

lemma eval_sexticSurface (c : ℤ) (z : Fin 3 → ℤ) :
    MvPolynomial.eval z (sexticSurface c) = z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 - c := by
  simp [sexticSurface]

lemma degreeOf_sexticSurface (c : ℤ) : (sexticSurface c).degreeOf 2 = 6 := by
  let Q : MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 - MvPolynomial.C c
  have h0 : (MvPolynomial.X 0 ^ 6 : MvPolynomial (Fin 3) ℤ).degreeOf 2 = 0 :=
    MvPolynomial.degreeOf_X_pow_of_ne 6 (by decide)
  have h1 : (MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 3) ℤ).degreeOf 2 = 0 :=
    MvPolynomial.degreeOf_X_pow_of_ne 6 (by decide)
  have hQ : Q.degreeOf 2 = 0 := by
    have ha := MvPolynomial.degreeOf_add_le 2
      (MvPolynomial.X 0 ^ 6 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1 ^ 6)
    have hb := MvPolynomial.degreeOf_sub_le 2
      (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 : MvPolynomial (Fin 3) ℤ)
      (MvPolynomial.C c)
    simp only [h0, h1, MvPolynomial.degreeOf_C, max_self] at ha hb
    dsimp only [Q]
    omega
  have htop : (-MvPolynomial.X 2 ^ 6 : MvPolynomial (Fin 3) ℤ).degreeOf 2 = 6 := by
    rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X_self_pow]
  have heq : sexticSurface c = -MvPolynomial.X 2 ^ 6 + Q := by
    dsimp only [sexticSurface, Q]
    ring
  rw [heq, MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (by rw [hQ, htop]; decide), htop]

lemma sexticSurface_ne_zero (c : ℤ) : sexticSurface c ≠ 0 :=
  MvPolynomial.ne_zero_of_degreeOf_ne_zero (by rw [degreeOf_sexticSurface]; decide)

/-- A nonzero linear combination of the chosen monomials cannot contain the
surface equation as a factor: its degree in the last variable is at most five. -/
theorem sexticSurface_not_dvd_combination {n : ℕ} (c : ℤ)
    (v : SexticMonomial n → ℤ) (hv : ∃ a, v a ≠ 0) :
    ¬ sexticSurface c ∣ sexticCombination v := by
  intro hdiv
  obtain ⟨Q, hQ⟩ := hdiv
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hQ
    exact sexticCombination_ne_zero v hv hQ
  have hdegree := degreeOf_sexticCombination v
  rw [hQ, MvPolynomial.degreeOf_mul_eq (sexticSurface_ne_zero c) hQ0,
    degreeOf_sexticSurface] at hdegree
  omega

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/FieldExtension.lean` -/

namespace Geometry

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma degreeOf_map_of_injective (f : R →+* S) (hf : Function.Injective f)
    (P : MvPolynomial σ R) (i : σ) : (MvPolynomial.map f P).degreeOf i = P.degreeOf i := by
  classical
  simp only [MvPolynomial.degreeOf, MvPolynomial.degrees_map_of_injective P hf]

lemma totalDegree_map_of_injective (f : R →+* S) (hf : Function.Injective f)
    (P : MvPolynomial σ R) : (MvPolynomial.map f P).totalDegree = P.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective P hf]

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma map_integer_sexticSurface (c : ℤ) :
    MvPolynomial.map (Int.castRingHom K) (Counting.sexticSurface c) =
      sexticSurface (c : K) := by
  simp [Counting.sexticSurface, sexticSurface]

lemma degreeOf_integer_sexticSurface (c : ℤ) :
    (sexticSurface (c : K)).degreeOf 2 = 6 := by
  rw [← map_integer_sexticSurface, degreeOf_map_of_injective _ Int.cast_injective,
    Counting.degreeOf_sexticSurface]

/-- The auxiliary is still nonzero and independent of the surface after
extending coefficients; its degrees are unchanged. -/
theorem integer_auxiliary_field_extension (c : ℤ) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P ≠ 0) (hdegree : P.degreeOf 2 ≤ 5) :
    let Q := MvPolynomial.map (Int.castRingHom K) P
    Q ≠ 0 ∧ Q.degreeOf 2 ≤ 5 ∧ Q.totalDegree = P.totalDegree ∧
      ¬ sexticSurface (c : K) ∣ Q := by
  intro Q
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 3) (Int.castRingHom K)) :=
    MvPolynomial.map_injective _ Int.cast_injective
  have hQ : Q ≠ 0 := by
    intro h
    apply hP
    exact hinj (h.trans (map_zero _).symm)
  have hQdegree : Q.degreeOf 2 ≤ 5 := by
    rw [degreeOf_map_of_injective _ Int.cast_injective]
    exact hdegree
  refine ⟨hQ, hQdegree, totalDegree_map_of_injective _ Int.cast_injective P, ?_⟩
  rintro ⟨G, hG⟩
  have hG0 : G ≠ 0 := by intro h; rw [h, mul_zero] at hG; exact hQ hG
  have hF0 : sexticSurface (c : K) ≠ 0 :=
    MvPolynomial.ne_zero_of_degreeOf_ne_zero (by rw [degreeOf_integer_sexticSurface]; decide)
  rw [hG, MvPolynomial.degreeOf_mul_eq hF0 hG0, degreeOf_integer_sexticSurface] at hQdegree
  omega

omit [CharZero K] in
lemma eval_integer_polynomial_map (P : MvPolynomial σ ℤ) (z : σ → ℤ) :
    MvPolynomial.eval (fun i => (z i : K)) (MvPolynomial.map (Int.castRingHom K) P) =
      (MvPolynomial.eval z P : K) := by
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂ (Int.castRingHom K) ((Int.castRingHom K) ∘ z) P = _
  rw [← MvPolynomial.eval₂_comp]
  rfl

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/IntegerPlaneBezout.lean` -/

namespace Geometry

variable {K : Type*} [Field K] [CharZero K]

theorem card_integer_plane_common_zeroes_le (P Q : MvPolynomial (Fin 2) ℤ)
    (hP : Irreducible (MvPolynomial.map (Int.castRingHom K) P))
    (hdiv : ¬ MvPolynomial.map (Int.castRingHom K) P ∣ MvPolynomial.map (Int.castRingHom K) Q)
    (S : Finset (Fin 2 → ℤ))
    (hS : ∀ z ∈ S, MvPolynomial.eval z P = 0 ∧ MvPolynomial.eval z Q = 0) :
    S.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  let π : (Fin 2 → ℤ) → K × K := fun z => (z 0, z 1)
  have hinj : Function.Injective π := by
    intro z w h
    have h0 : z 0 = w 0 := Int.cast_injective (congrArg Prod.fst h)
    have h1 : z 1 = w 1 := Int.cast_injective (congrArg Prod.snd h)
    ext k
    fin_cases k
    · exact h0
    · exact h1
  have h := card_common_zeroes_le (MvPolynomial.map (Int.castRingHom K) P)
    (MvPolynomial.map (Int.castRingHom K) Q) hP hdiv (S.image π) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      have hvec : ![(π z).1, (π z).2] = fun k => (z k : K) := by ext k; fin_cases k <;> rfl
      rw [hvec, eval_integer_polynomial_map, eval_integer_polynomial_map,
        (hS z hz).1, (hS z hz).2, Int.cast_zero]
      exact ⟨rfl, rfl⟩)
  rw [Finset.card_image_of_injective _ hinj,
    totalDegree_map_of_injective _ Int.cast_injective,
    totalDegree_map_of_injective _ Int.cast_injective] at h
  exact h

theorem card_integer_plane_common_zeroes_le_of_degreeOf (d : ℕ) (hd : 0 < d)
    (P Q : MvPolynomial (Fin 2) ℤ)
    (hP : Irreducible (MvPolynomial.map (Int.castRingHom K) P))
    (hPdegree : P.degreeOf 0 = d) (hQ : Q ≠ 0) (hQdegree : Q.degreeOf 0 ≤ d - 1)
    (S : Finset (Fin 2 → ℤ))
    (hS : ∀ z ∈ S, MvPolynomial.eval z P = 0 ∧ MvPolynomial.eval z Q = 0) :
    S.card ≤ P.totalDegree * Q.totalDegree := by
  have hQmap : MvPolynomial.map (Int.castRingHom K) Q ≠ 0 := by
    intro h
    exact hQ ((MvPolynomial.map_injective _ Int.cast_injective) (h.trans (map_zero _).symm))
  apply card_integer_plane_common_zeroes_le (K := K) P Q hP _ S hS
  rintro ⟨G, hG⟩
  have hG0 : G ≠ 0 := by intro h; rw [h, mul_zero] at hG; exact hQmap hG
  have hdeg : (MvPolynomial.map (Int.castRingHom K) Q).degreeOf 0 ≤ d - 1 := by
    rw [degreeOf_map_of_injective _ Int.cast_injective]
    exact hQdegree
  rw [hG, MvPolynomial.degreeOf_mul_eq hP.ne_zero hG0,
    degreeOf_map_of_injective _ Int.cast_injective, hPdegree] at hdeg
  omega

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/CurveCriticalPoints.lean` -/

namespace Geometry

variable {σ R : Type*} [CommSemiring R]

lemma totalDegree_pderiv_le (P : MvPolynomial σ R) (i : σ) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  apply Finset.sup_le
  intro m hm
  have hcoeff := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hmP : m + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have hdeg := MvPolynomial.le_totalDegree hmP
  rw [Finsupp.sum_add_index (by simp) (by intros; simp), Finsupp.sum_single_index (by simp)] at hdeg
  omega

lemma bivariateEquiv_natDegree (P : MvPolynomial (Fin 2) R) :
    (bivariateEquiv R P).natDegree = P.degreeOf 0 := by
  rw [bivariateEquiv, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv R (Fin 1)).injective,
    MvPolynomial.natDegree_finSuccEquiv]

variable {K : Type*} [Field K] [CharZero K]

lemma pderiv_zero_ne_zero (P : MvPolynomial (Fin 2) K) (hP : 0 < P.degreeOf 0) :
    MvPolynomial.pderiv 0 P ≠ 0 := by
  intro hzero
  have h := Counting.bivariateEquiv_pderiv_zero P
  rw [hzero, map_zero] at h
  have hdegree := Polynomial.derivative_eq_zero.mp h.symm
  rw [bivariateEquiv_natDegree] at hdegree
  omega

/-- At most `degree(P)*(degree(P)-1)` integer points on the curve have
vanishing first partial derivative. -/
theorem card_integer_curve_critical_points_le (P : MvPolynomial (Fin 2) ℤ)
    (hP : Irreducible (MvPolynomial.map (Int.castRingHom K) P))
    (hdegree : 0 < P.degreeOf 0) (S : Finset (Fin 2 → ℤ))
    (hS : ∀ z ∈ S, MvPolynomial.eval z P = 0 ∧
      MvPolynomial.eval z (MvPolynomial.pderiv 0 P) = 0) :
    S.card ≤ P.totalDegree * (P.totalDegree - 1) := by
  have hQ0 : MvPolynomial.map (Int.castRingHom K) (MvPolynomial.pderiv 0 P) ≠ 0 := by
    rw [← MvPolynomial.pderiv_map]
    apply pderiv_zero_ne_zero
    rwa [degreeOf_map_of_injective _ Int.cast_injective]
  have hdiv : ¬ MvPolynomial.map (Int.castRingHom K) P ∣
      MvPolynomial.map (Int.castRingHom K) (MvPolynomial.pderiv 0 P) := by
    intro h
    have hdeg := MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hQ0
    rw [totalDegree_map_of_injective _ Int.cast_injective,
      totalDegree_map_of_injective _ Int.cast_injective] at hdeg
    have hupper := totalDegree_pderiv_le P 0
    have hpos := (MvPolynomial.degreeOf_le_totalDegree P 0).trans_lt'
      hdegree
    omega
  exact (card_integer_plane_common_zeroes_le (K := K) P (MvPolynomial.pderiv 0 P)
    hP hdiv S hS).trans (Nat.mul_le_mul_left _ (totalDegree_pderiv_le P 0))

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/CurveSingularPoints.lean` -/

namespace Geometry

variable {K : Type*} [Field K] [CharZero K]

lemma pderiv_ne_zero_of_degreeOf_pos {σ : Type*} (P : MvPolynomial σ K) (i : σ)
    (hdegree : 0 < P.degreeOf i) : MvPolynomial.pderiv i P ≠ 0 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup] at hdegree
  obtain ⟨m, hm, hmi⟩ := Finset.lt_sup_iff.mp hdegree
  let l := m - Finsupp.single i 1
  have heq : l + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.succ_le_of_lt hmi))
  apply MvPolynomial.ne_zero_iff.mpr
  refine ⟨l, ?_⟩
  rw [MvPolynomial.coeff_pderiv, heq]
  have hcast : (l i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l i)
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast

omit [CharZero K] in
lemma exists_positive_plane_degreeOf (P : MvPolynomial (Fin 2) K) (hP : 0 < P.totalDegree) :
    ∃ i, 0 < P.degreeOf i := by
  by_contra! h
  have hzero : P.totalDegree ≤ 0 := by
    apply Finset.sup_le
    intro m hm
    have h0 := (MvPolynomial.le_degreeOf_of_mem_support 0 hm).trans (h 0)
    have h1 := (MvPolynomial.le_degreeOf_of_mem_support 1 hm).trans (h 1)
    change m.sum (fun _ n => n) ≤ 0
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    omega
  omega

theorem card_integer_plane_intersection_le (P Q : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hdiv : ¬ P ∣ Q) (S : Finset (Fin 2 → ℤ))
    (hS : ∀ z ∈ S, MvPolynomial.eval (fun i => (z i : K)) P = 0 ∧
      MvPolynomial.eval (fun i => (z i : K)) Q = 0) :
    S.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  let π : (Fin 2 → ℤ) → K × K := fun z => (z 0, z 1)
  have hinj : Function.Injective π := by
    intro z w h
    have h0 : z 0 = w 0 := Int.cast_injective (congrArg Prod.fst h)
    have h1 : z 1 = w 1 := Int.cast_injective (congrArg Prod.snd h)
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have h := card_common_zeroes_le P Q hP hdiv (S.image π) (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have hvec : ![(π z).1, (π z).2] = fun i => (z i : K) := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
    exact hS z hz)
  rwa [Finset.card_image_of_injective _ hinj] at h

theorem card_integer_curve_singular_points_le (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hdegree : 0 < P.totalDegree) (S : Finset (Fin 2 → ℤ))
    (hroot : ∀ z ∈ S, MvPolynomial.eval (fun i => (z i : K)) P = 0)
    (hsingular : ∀ z ∈ S, ∀ i, MvPolynomial.eval (fun j => (z j : K))
      (MvPolynomial.pderiv i P) = 0) :
    S.card ≤ P.totalDegree * (P.totalDegree - 1) := by
  obtain ⟨i, hi⟩ := exists_positive_plane_degreeOf P hdegree
  have hQ : MvPolynomial.pderiv i P ≠ 0 := pderiv_ne_zero_of_degreeOf_pos P i hi
  have hdiv : ¬ P ∣ MvPolynomial.pderiv i P := by
    intro h
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hQ
    have hlt := totalDegree_pderiv_le P i
    omega
  exact (card_integer_plane_intersection_le P (MvPolynomial.pderiv i P) hP hdiv S
    (fun z hz => ⟨hroot z hz, hsingular z hz i⟩)).trans
      (Nat.mul_le_mul_left _ (totalDegree_pderiv_le P i))

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PlaneFactors.lean` -/

namespace Geometry

variable {σ K : Type*} [Field K]

lemma totalDegree_pos_of_irreducible (P : MvPolynomial σ K) (hP : Irreducible P) :
    0 < P.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hdegree
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegree
  have hc : P.coeff 0 ≠ 0 := by
    intro h
    rw [h, MvPolynomial.C_0] at hC
    exact hP.ne_zero hC
  apply hP.not_isUnit
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

lemma totalDegree_finset_prod_eq (S : Finset (MvPolynomial σ K))
    (hS : ∀ P ∈ S, P ≠ 0) :
    (∏ P ∈ S, P).totalDegree = ∑ P ∈ S, P.totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hPS ih =>
      have hP : P ≠ 0 := hS P (Finset.mem_insert_self _ _)
      have hS' : ∀ Q ∈ S, Q ≠ 0 := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
      have hprod : (∏ Q ∈ S, Q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS'
      rw [Finset.prod_insert hPS, Finset.sum_insert hPS,
        MvPolynomial.totalDegree_mul_of_isDomain hP hprod, ih hS']

lemma sum_degrees_le_of_pairwise_dvd (S : Finset (MvPolynomial σ K))
    (hS : ∀ Q ∈ S, Q ≠ 0) (hpair : (↑S : Set (MvPolynomial σ K)).Pairwise IsRelPrime)
    (P : MvPolynomial σ K) (hP : P ≠ 0) (hdiv : ∀ Q ∈ S, Q ∣ P) :
    (∑ Q ∈ S, Q.totalDegree) ≤ P.totalDegree := by
  rw [← totalDegree_finset_prod_eq S hS]
  exact MvPolynomial.totalDegree_le_of_dvd_of_isDomain
    (Finset.prod_dvd_of_isRelPrime hpair hdiv) hP

/-- Repeated and associated factors can be removed. The resulting pairwise
relatively prime family still covers all zeroes and has bounded degree sum. -/
theorem exists_distinct_factor_cover (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ S : Finset (MvPolynomial σ K),
      (∀ Q ∈ S, Irreducible Q ∧ Q ∣ P) ∧
      (↑S : Set (MvPolynomial σ K)).Pairwise IsRelPrime ∧
      (∑ Q ∈ S, Q.totalDegree) ≤ P.totalDegree ∧ S.card ≤ P.totalDegree ∧
      ∀ z : σ → K, MvPolynomial.eval z P = 0 →
        ∃ Q ∈ S, MvPolynomial.eval z Q = 0 := by
  classical
  let : NormalizedGCDMonoid (MvPolynomial σ K) := Nonempty.some inferInstance
  let F := UniqueFactorizationMonoid.normalizedFactors P
  let S := F.toFinset
  have hmem (Q) : Q ∈ S ↔ Q ∈ F := Multiset.mem_toFinset
  have hirr (Q) (hQ : Q ∈ S) : Irreducible Q :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor Q ((hmem Q).mp hQ)
  have hdiv (Q) (hQ : Q ∈ S) : Q ∣ P :=
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors ((hmem Q).mp hQ)
  have hpair : (↑S : Set (MvPolynomial σ K)).Pairwise IsRelPrime := by
    intro Q hQ R hR hne
    apply (hirr Q hQ).isRelPrime_iff_not_dvd.mpr
    intro hQR
    have hassoc := (hirr Q hQ).associated_of_dvd (hirr R hR) hQR
    have hnorm := normalize_eq_normalize_iff.mpr ⟨hassoc.dvd, hassoc.symm.dvd⟩
    rw [UniqueFactorizationMonoid.normalize_normalized_factor Q ((hmem Q).mp hQ),
      UniqueFactorizationMonoid.normalize_normalized_factor R ((hmem R).mp hR)] at hnorm
    exact hne hnorm
  have hsum := sum_degrees_le_of_pairwise_dvd S (fun Q hQ => (hirr Q hQ).ne_zero)
    hpair P hP hdiv
  have hcard : S.card ≤ ∑ Q ∈ S, Q.totalDegree := by
    calc
      _ = ∑ _Q ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun Q hQ => totalDegree_pos_of_irreducible Q (hirr Q hQ))
  refine ⟨S, fun Q hQ => ⟨hirr Q hQ, hdiv Q hQ⟩, hpair, hsum, hcard.trans hsum, ?_⟩
  intro z hz
  have hzero : MvPolynomial.eval z F.prod = 0 := by
    have h := map_dvd (MvPolynomial.eval z)
      (UniqueFactorizationMonoid.prod_normalizedFactors hP).symm.dvd
    rw [hz, zero_dvd_iff] at h
    exact h
  rw [map_multiset_prod] at hzero
  obtain ⟨Q, hQ, heval⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hzero)
  exact ⟨Q, (hmem Q).mpr hQ, heval⟩

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/IntegerLiftCertificate.lean` -/

namespace Geometry

def projectedIntegerPoint (a : ℕ) (z : Fin 3 → ℤ) : Fin 2 → ℤ := ![z 1 + a * z 0, z 2]

variable {K : Type*} [Field K] [CharZero K]

def projectedFieldPoint (a : ℕ) (z : Fin 3 → ℤ) : Fin 2 → K :=
  fun i => (projectedIntegerPoint a z i : K)

lemma projectedIntegerPoint_injOn_of_inverse (a : ℕ) (N D : MvPolynomial (Fin 2) K)
    (S : Finset (Fin 3 → ℤ))
    (hden : ∀ z ∈ S, MvPolynomial.eval (projectedFieldPoint a z) D ≠ 0)
    (hinverse : ∀ z ∈ S, MvPolynomial.eval (projectedFieldPoint a z) N =
      (z 0 : K) * MvPolynomial.eval (projectedFieldPoint a z) D) :
    Set.InjOn (projectedIntegerPoint a) S := by
  intro z hz w hw heq
  have hfield : projectedFieldPoint (K := K) a z = projectedFieldPoint a w := by
    funext i
    exact congrArg (Int.cast : ℤ → K) (congrFun heq i)
  have hN := hinverse z hz
  rw [hfield] at hN
  have h0 : z 0 = w 0 := Int.cast_injective
    (mul_right_cancel₀ (hden w hw) (hN.symm.trans (hinverse w hw)))
  have h1 : z 1 + a * z 0 = w 1 + a * w 0 := congrFun heq 0
  have h2 : z 2 = w 2 := congrFun heq 1
  rw [h0] at h1
  funext i
  fin_cases i
  · exact h0
  · exact add_right_cancel h1
  · exact h2

lemma height_projectedIntegerPoint (a : ℕ) (ha : a ≤ 1) (z : Fin 3 → ℤ)
    (B : ℝ) (hB : 0 ≤ B) (hz : ∀ i, |(z i : ℝ)| ≤ B) :
    ∀ i, |(projectedIntegerPoint a z i : ℝ)| ≤ 2 * B := by
  intro i
  fin_cases i
  · change |((z 1 + (a : ℤ) * z 0 : ℤ) : ℝ)| ≤ _
    push_cast
    calc
      _ ≤ |(z 1 : ℝ)| + |(a : ℝ) * (z 0 : ℝ)| := abs_add_le _ _
      _ = |(z 1 : ℝ)| + (a : ℝ) * |(z 0 : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
      _ ≤ B + 1 * B := by gcongr <;> first | exact hz _ | exact_mod_cast ha
      _ = _ := by ring
  · change |(z 2 : ℝ)| ≤ _
    exact (hz 2).trans (by linarith)

variable [IsAlgClosed K]

theorem no_smooth_selected_integer_point_of_rational_certificate
    (c : ℤ) (hc : c ∉ PowerValues 6) (z : Fin 3 → ℤ) (hz : IntegerDiagonalPoint c z) (a : ℕ)
    (P N D : MvPolynomial (Fin 2) K) (hP : Irreducible P) (hdegree : P.totalDegree ≤ 2)
    (hdiv : P ∣ sexticRationalCertificate (a : K) (c : K) N D)
    (hroot : MvPolynomial.eval (projectedFieldPoint a z) P = 0)
    (hgradient : ∃ i, MvPolynomial.eval (projectedFieldPoint a z) (MvPolynomial.pderiv i P) ≠ 0)
    (hden : MvPolynomial.eval (projectedFieldPoint a z) D ≠ 0)
    (hinverse : MvPolynomial.eval (projectedFieldPoint a z) N =
      (z 0 : K) * MvPolynomial.eval (projectedFieldPoint a z) D) : False := by
  have hcast (i : Fin 3) : ((z i).toNat : K) = (z i : K) := by exact_mod_cast hz.cast_toNat i
  have hproj : ![((z 1).toNat : K) + (a : K) * (z 0).toNat, ((z 2).toNat : K)] =
      projectedFieldPoint a z := by
    funext i
    fin_cases i <;> simp [projectedFieldPoint, projectedIntegerPoint, hcast]
  apply no_smooth_selected_point_of_rational_certificate c hc
    (z 0).toNat (z 2).toNat (z 1).toNat hz.first_positive hz.toNat a P N D hP hdegree hdiv
  · rwa [hproj]
  · rwa [hproj]
  · rwa [hproj]
  · rwa [hproj, hcast 0]

theorem card_low_degree_certificate_points_le
    (c : ℤ) (hc : c ∉ PowerValues 6) (a : ℕ) (P N D : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (hdegree : P.totalDegree ≤ 2)
    (hdiv : P ∣ sexticRationalCertificate (a : K) (c : K) N D)
    (S : Finset (Fin 3 → ℤ)) (hS : ∀ z ∈ S, IntegerDiagonalPoint c z)
    (hroot : ∀ z ∈ S, MvPolynomial.eval (projectedFieldPoint a z) P = 0)
    (hden : ∀ z ∈ S, MvPolynomial.eval (projectedFieldPoint a z) D ≠ 0)
    (hinverse : ∀ z ∈ S, MvPolynomial.eval (projectedFieldPoint a z) N =
      (z 0 : K) * MvPolynomial.eval (projectedFieldPoint a z) D) : S.card ≤ 4 := by
  classical
  have hsingular (z) (hz : z ∈ S) (i) :
      MvPolynomial.eval (projectedFieldPoint a z) (MvPolynomial.pderiv i P) = 0 := by
    by_contra h
    exact no_smooth_selected_integer_point_of_rational_certificate c hc z (hS z hz) a P N D
      hP hdegree hdiv (hroot z hz) ⟨i, h⟩ (hden z hz) (hinverse z hz)
  let T := S.image (projectedIntegerPoint a)
  have h := card_integer_curve_singular_points_le P hP (totalDegree_pos_of_irreducible P hP) T
    (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact hroot z hz) (by
      intro w hw i
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact hsingular z hz i)
  rw [show T.card = S.card from Finset.card_image_of_injOn
    (projectedIntegerPoint_injOn_of_inverse a N D S hden hinverse)] at h
  exact h.trans (Nat.mul_le_mul hdegree ((Nat.sub_le _ _).trans hdegree))

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/DeterminantKernel.lean` -/

namespace Counting

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Finite κ] [Field K]

lemma span_ne_top_of_det_eq_zero (V : κ → ι → K)
    (hdet : ∀ f : ι → κ, (Matrix.of fun i j => V (f i) j).det = 0) :
    Submodule.span K (Set.range V) ≠ ⊤ := by
  classical
  let := Fintype.ofFinite κ
  intro hspan
  have hrep (i : ι) : ∃ c : κ → K, ∑ k, c k • V k = Pi.single i 1 := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hspan]
    trivial
  choose c hc using hrep
  have hid : (Matrix.of fun i j => ∑ k, c i k * V k j) = (1 : Matrix ι ι K) := by
    ext i j
    have h := congrFun (hc i) j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.of_apply, Matrix.one_apply, eq_comm] using h
  have hzero : (Matrix.of fun i j => ∑ k, c i k * V k j).det = 0 := by
    rw [det_row_sum]
    apply Finset.sum_eq_zero
    intro f _
    have hmul := Matrix.det_mul_column (fun i => c i (f i))
      (Matrix.of fun i j => V (f i) j)
    simpa only [Matrix.of_apply, hdet f, mul_zero] using hmul
  rw [hid, Matrix.det_one] at hzero
  exact one_ne_zero hzero

/-- A finite family whose square evaluation determinants all vanish admits
a nonzero linear relation valid on every member of the family. -/
theorem exists_kernel_of_det_eq_zero (V : κ → ι → K)
    (hdet : ∀ f : ι → κ, (Matrix.of fun i j => V (f i) j).det = 0) :
    ∃ v : ι → K, (∃ i, v i ≠ 0) ∧ ∀ k, ∑ i, v i * V k i = 0 := by
  classical
  obtain ⟨f, hf, hker⟩ := (Submodule.span K (Set.range V)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr (span_ne_top_of_det_eq_zero V hdet))
  let v : ι → K := fun i => f (Pi.single i 1)
  have hformula (x : ι → K) : f x = ∑ i, v i * x i := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have heq : Pi.single i (x i) = x i • Pi.single i (1 : K) := by
      ext j
      simp [Pi.single_apply]
    rw [heq, map_smul]
    exact mul_comm _ _
  refine ⟨v, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hf
    ext x
    simp [hformula, h]
  · intro k
    rw [← hformula]
    exact hker (Submodule.subset_span (Set.mem_range_self k))

/-- Clear a common denominator to obtain an integral annihilator. -/
theorem exists_integer_kernel_of_det_eq_zero (V : κ → ι → ℤ)
    (hdet : ∀ f : ι → κ, (Matrix.of fun i j => V (f i) j).det = 0) :
    ∃ v : ι → ℤ, (∃ i, v i ≠ 0) ∧ ∀ k, ∑ i, v i * V k i = 0 := by
  classical
  have hrat (f : ι → κ) : (Matrix.of fun i j => (V (f i) j : ℚ)).det = 0 := by
    have hmap := (Int.castRingHom ℚ).map_det (Matrix.of fun i j => V (f i) j)
    rw [hdet f, map_zero] at hmap
    exact hmap.symm
  obtain ⟨v, ⟨i, hi⟩, hv⟩ := exists_kernel_of_det_eq_zero
    (fun k j => (V k j : ℚ)) hrat
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose w hw using hb
  have hw' (j : ι) : (w j : ℚ) = (b : ℤ) * v j := by
    simpa [Algebra.smul_def] using hw j
  have hb0 : (b : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  have hbq : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hb0
  refine ⟨w, ⟨i, ?_⟩, ?_⟩
  · intro hwi
    have h := hw' i
    rw [hwi, Int.cast_zero] at h
    exact (mul_ne_zero hbq hi) h.symm
  · intro k
    have hq : ((∑ j, w j * V k j : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [hw', mul_assoc]
      rw [← Finset.mul_sum, hv k, mul_zero]
    exact_mod_cast hq

-- [propext, Classical.choice, Quot.sound]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/BoundedKernel.lean` -/

namespace Counting

attribute [local instance] Matrix.seminormedAddCommGroup

/-- The bound depends only on the number of columns and the entry bound,
not on the number of rows. -/
theorem exists_bounded_integer_kernel {ι : Type*} [Finite ι] (m : ℕ) (hm : 0 < m)
    (V : ι → Fin m → ℤ) (A : ℝ) (hA : 1 ≤ A)
    (hentry : ∀ i j, |(V i j : ℝ)| ≤ A)
    (hdet : ∀ f : Fin m → ι, (Matrix.of fun i j => V (f i) j).det = 0) :
    ∃ v : Fin m → ℤ, (∃ j, v j ≠ 0) ∧
      (∀ i, ∑ j, v j * V i j = 0) ∧ ∀ j, |(v j : ℝ)| ≤ ((m : ℝ) * A) ^ m := by
  classical
  let Vq : ι → Fin m → ℚ := fun i j => (V i j : ℚ)
  let W := Submodule.span ℚ (Set.range Vq)
  have hdetq (f : Fin m → ι) : (Matrix.of fun i j => Vq (f i) j).det = 0 := by
    have h := (Int.castRingHom ℚ).map_det (Matrix.of fun i j => V (f i) j)
    rw [hdet f, map_zero] at h
    exact h.symm
  have hW : W ≠ ⊤ := span_ne_top_of_det_eq_zero Vq hdetq
  let r := Module.finrank ℚ W
  have hrm : r < m := by
    have h := Submodule.finrank_lt hW
    simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] using h
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbase : 1 ≤ (m : ℝ) * A := one_le_mul_of_one_le_of_one_le hmR hA
  by_cases hr : r = 0
  · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    have hVzero (i) : Vq i = 0 := by
      have hmem := Submodule.subset_span (R := ℚ)
        (Set.mem_range_self i : Vq i ∈ Set.range Vq)
      rw [show Submodule.span ℚ (Set.range Vq) = ⊥ from hWbot] at hmem
      exact hmem
    refine ⟨fun _ => 1, ⟨⟨0, hm⟩, one_ne_zero⟩, ?_, ?_⟩
    · intro i
      apply Finset.sum_eq_zero
      intro j _
      have hq : (V i j : ℚ) = 0 := congrFun (hVzero i) j
      have hz : V i j = 0 := by exact_mod_cast hq
      simp [hz]
    · intro j
      simpa only [Int.cast_one, abs_one] using one_le_pow₀ hbase
  have hr0 : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range Vq)
  choose row hrow using hf
  have hsp : Submodule.span ℚ (Set.range (fun i : Fin r => Vq (row i))) = W := by
    have hfun : (fun i : Fin r => Vq (row i)) = f := funext hrow
    rw [hfun]
    exact hspan
  let M : Matrix (Fin r) (Fin m) ℤ := Matrix.of fun i j => V (row i) j
  obtain ⟨v, hv, hMv, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M
    (by simpa only [Fintype.card_fin] using hrm) (by simpa only [Fintype.card_fin] using hr0)
  have hMnorm : ‖M‖ ≤ A := (Matrix.norm_le_iff (by linarith : 0 ≤ A)).mpr (by
    intro i j
    simpa only [M, Matrix.of_apply, Int.norm_eq_abs] using hentry (row i) j)
  have hmax : max 1 ‖M‖ ≤ A := max_le hA hMnorm
  have hexp0 : 0 ≤ (r : ℝ) / ((m : ℝ) - r) := by
    have hmr : (r : ℝ) < m := by exact_mod_cast hrm
    positivity
  have hexp : (r : ℝ) / ((m : ℝ) - r) ≤ m := by
    have hden : (1 : ℝ) ≤ (m : ℝ) - r := by
      have h : (r : ℝ) + 1 ≤ m := by exact_mod_cast hrm
      linarith
    apply (div_le_iff₀ (by linarith : 0 < (m : ℝ) - r)).mpr
    have hmul := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    nlinarith [show (r : ℝ) ≤ m by exact_mod_cast hrm.le]
  have hnorm' : ‖v‖ ≤ ((m : ℝ) * A) ^ m := by
    simp only [Fintype.card_fin] at hnorm
    calc
      ‖v‖ ≤ ((m : ℝ) * max 1 ‖M‖) ^ ((r : ℝ) / ((m : ℝ) - r)) := hnorm
      _ ≤ ((m : ℝ) * A) ^ ((r : ℝ) / ((m : ℝ) - r)) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _)) hexp0
      _ ≤ ((m : ℝ) * A) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hexp
      _ = _ := Real.rpow_natCast _ _
  let L : (Fin m → ℚ) →ₗ[ℚ] ℚ := ∑ j, (v j : ℚ) • LinearMap.proj j
  have hL (w : Fin m → ℚ) : L w = ∑ j, (v j : ℚ) * w j := by simp [L]
  have hker : W ≤ LinearMap.ker L := by
    rw [← hsp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change L (Vq (row i)) = 0
    rw [hL]
    have h := congrFun hMv i
    change ∑ j, V (row i) j * v j = 0 at h
    have hq : (∑ j, (V (row i) j : ℚ) * (v j : ℚ)) = 0 := by exact_mod_cast h
    simpa only [Vq, mul_comm] using hq
  refine ⟨v, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hv (funext h)
  · intro i
    have h := hker (Submodule.subset_span (Set.mem_range_self i))
    rw [LinearMap.mem_ker, hL] at h
    dsimp only [Vq] at h
    exact_mod_cast h
  · intro j
    have h := (norm_le_pi_norm v j).trans hnorm'
    simpa only [Int.norm_eq_abs] using h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PolynomialHeight.lean` -/

namespace Counting

noncomputable def coefficientSum (P : MvPolynomial (Fin 2) ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs

lemma natAbs_cast_eq_abs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using
    congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs a)

theorem abs_eval_le_coefficientSum_mul_pow (P : MvPolynomial (Fin 2) ℤ)
    (D : ℕ) (hD : P.totalDegree ≤ D) (z : Fin 2 → ℤ)
    (B : ℝ) (hB : 1 ≤ B) (hz : ∀ k, |(z k : ℝ)| ≤ B) :
    |(MvPolynomial.eval z P : ℝ)| ≤ (coefficientSum P : ℝ) * B ^ D := by
  have heval : (MvPolynomial.eval z P : ℝ) =
      ∑ m ∈ P.support, ((P.coeff m : ℤ) : ℝ) * ((z 0 : ℝ) ^ m 0 * (z 1 : ℝ) ^ m 1) := by
    rw [MvPolynomial.eval_eq']
    simp only [Fin.prod_univ_two]
    push_cast
    rfl
  rw [heval]
  calc
    _ ≤ ∑ m ∈ P.support, |((P.coeff m : ℤ) : ℝ) * ((z 0 : ℝ) ^ m 0 * (z 1 : ℝ) ^ m 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) * B ^ D := by
      apply Finset.sum_le_sum
      intro m hm
      have hdegree : m 0 + m 1 ≤ D := by
        have h := (MvPolynomial.le_totalDegree hm).trans hD
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
        exact h
      rw [abs_mul, abs_mul, abs_pow, abs_pow, ← natAbs_cast_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ B ^ m 0 * B ^ m 1 := by gcongr <;> exact hz _
        _ = B ^ (m 0 + m 1) := (pow_add ..).symm
        _ ≤ B ^ D := pow_le_pow_right₀ hB hdegree
    _ = _ := by simp only [← Finset.sum_mul, coefficientSum, Nat.cast_sum]

theorem log_abs_eval_le_coefficientSum (P : MvPolynomial (Fin 2) ℤ)
    (D : ℕ) (hD : P.totalDegree ≤ D) (z : Fin 2 → ℤ) (hzero : MvPolynomial.eval z P ≠ 0)
    (B : ℝ) (hB : 1 ≤ B) (hz : ∀ k, |(z k : ℝ)| ≤ B) :
    Real.log |(MvPolynomial.eval z P : ℝ)| ≤
      Real.log (coefficientSum P + 1 : ℕ) + D * Real.log B := by
  have hB0 : 0 < B := by linarith
  have hsum : (coefficientSum P : ℝ) ≤ (coefficientSum P + 1 : ℕ) := by
    exact_mod_cast Nat.le_succ (coefficientSum P)
  have hbound := (abs_eval_le_coefficientSum_mul_pow P D hD z B hB hz).trans
    (mul_le_mul_of_nonneg_right hsum (pow_nonneg hB0.le D))
  have hpos : 0 < |(MvPolynomial.eval z P : ℝ)| := abs_pos.mpr (by exact_mod_cast hzero)
  have h := Real.log_le_log hpos hbound
  rwa [Real.log_mul (by positivity) (pow_ne_zero _ hB0.ne'), Real.log_pow] at h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PlaneInterpolation.lean` -/

namespace Counting

open scoped BigOperators _root_.Matrix

variable {K : Type*} [Field K] [CharZero K]

theorem exists_bounded_polynomial_with_support
    (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0)
    (E : Finset (Fin 2 →₀ ℕ)) (hE : P.support ⊆ E)
    (S : Finset (Fin 2 → ℤ))
    (hS : ∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0)
    (A : ℝ) (hA : 1 ≤ A)
    (hentry : ∀ z ∈ S, ∀ e ∈ E,
      |(MvPolynomial.eval z (MvPolynomial.monomial e (1 : ℤ)) : ℝ)| ≤ A) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧ Q.support ⊆ E ∧
      (∀ z ∈ S, MvPolynomial.eval z Q = 0) ∧
      ∀ e, |((Q.coeff e : ℤ) : ℝ)| ≤ ((E.card : ℝ) * A) ^ E.card := by
  classical
  let m := E.card
  let e : Fin m ≃ E := (Finset.equivFin E).symm
  have heinj : Function.Injective (fun i : Fin m => (e i : Fin 2 →₀ ℕ)) :=
    Subtype.val_injective.comp e.injective
  have hPsum : P = ∑ i : Fin m, MvPolynomial.monomial (e i) (P.coeff (e i)) := by
    calc
      P = ∑ a ∈ P.support, MvPolynomial.monomial a (P.coeff a) := P.as_sum
      _ = ∑ a ∈ E, MvPolynomial.monomial a (P.coeff a) := by
        apply Finset.sum_subset hE
        intro a _ ha
        simp only [MvPolynomial.notMem_support_iff.mp ha, map_zero]
      _ = _ := by
        rw [← Finset.sum_coe_sort]
        exact (e.sum_comp _).symm
  have hvP : ∃ i : Fin m, P.coeff (e i) ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    rw [hPsum]
    simp [h]
  have hm : 0 < m := by obtain ⟨i, _⟩ := hvP; exact (Nat.zero_le i.val).trans_lt i.isLt
  let V : S → Fin m → ℤ := fun z i =>
    MvPolynomial.eval z.val (MvPolynomial.monomial (e i) 1)
  have hdet (f : Fin m → S) : (Matrix.of fun i j => V (f i) j).det = 0 := by
    let M : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => (V (f i) j : K)
    have hmul : M *ᵥ (fun j => P.coeff (e j)) = 0 := by
      ext i
      have h := hS (f i).val (f i).property
      rw [hPsum, map_sum] at h
      change ∑ j, (V (f i) j : K) * P.coeff (e j) = 0
      simp only [V, MvPolynomial.eval_monomial, one_mul] at h ⊢
      simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two] at h ⊢
      push_cast
      simpa only [mul_comm] using h
    have hM : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨fun j => P.coeff (e j), by simpa only [ne_eq, funext_iff, Pi.zero_apply,
        not_forall] using hvP, hmul⟩
    have hmap := (Int.castRingHom K).map_det (Matrix.of fun i j => V (f i) j)
    change ((Matrix.of fun i j => V (f i) j).det : K) = M.det at hmap
    rw [hM] at hmap
    exact_mod_cast hmap
  obtain ⟨v, hv, hvan, hbound⟩ := exists_bounded_integer_kernel m hm V A hA
    (fun z i => hentry z.val z.property (e i) (e i).property) hdet
  let Q : MvPolynomial (Fin 2) ℤ := ∑ i : Fin m, MvPolynomial.monomial (e i) (v i)
  have hcoeff (i : Fin m) : Q.coeff (e i) = v i := by
    simp [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, heinj.eq_iff]
  have hcoeffzero (a : Fin 2 →₀ ℕ) (ha : a ∉ E) : Q.coeff a = 0 := by
    simp only [Q, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hne : (e i : Fin 2 →₀ ℕ) ≠ a := by
      intro h
      exact ha (h ▸ (e i).property)
    simp [MvPolynomial.coeff_monomial, hne]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hv
    intro hQ
    have h := hcoeff i
    rw [hQ, MvPolynomial.coeff_zero] at h
    exact hi h.symm
  · intro a ha
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp ha) (hcoeffzero a h)
  · intro z hz
    have h := hvan ⟨z, hz⟩
    simpa only [Q, map_sum, MvPolynomial.eval_monomial, V, one_mul] using h
  · intro a
    by_cases ha : a ∈ E
    · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
      have hei : (e i : Fin 2 →₀ ℕ) = a := congrArg Subtype.val hi
      rw [← hei, hcoeff]
      exact hbound i
    · rw [hcoeffzero a ha, Int.cast_zero, abs_zero]
      exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one hA)) _

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/DegreeHeight.lean` -/

namespace Counting

lemma plane_support_card_le {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin 2) R) (D : ℕ) (hD : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (s := P.support)
    (t := (Finset.range (D + 1)) ×ˢ (Finset.range (D + 1)))
    (fun m => (m 0, m 1)) (by
      intro m hm
      have hdeg := (MvPolynomial.le_totalDegree hm).trans hD
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
      change (m 0, m 1) ∈ (Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))
      simp only [Finset.mem_product, Finset.mem_range]
      omega) (by
      intro a _ b _ h
      ext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h)
  simpa only [Finset.card_product, Finset.card_range, pow_two] using h

lemma abs_eval_plane_monomial_le {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin 2) R) (D : ℕ) (hD : P.totalDegree ≤ D)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support)
    (z : Fin 2 → ℤ) (B : ℝ) (hB : 1 ≤ B) (hz : ∀ k, |(z k : ℝ)| ≤ B) :
    |(MvPolynomial.eval z (MvPolynomial.monomial m (1 : ℤ)) : ℝ)| ≤ B ^ D := by
  have hdeg := (MvPolynomial.le_totalDegree hm).trans hD
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
  rw [MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  push_cast
  rw [abs_mul, abs_pow, abs_pow]
  calc
    _ ≤ B ^ m 0 * B ^ m 1 := by gcongr <;> exact hz _
    _ = B ^ (m 0 + m 1) := (pow_add ..).symm
    _ ≤ B ^ D := pow_le_pow_right₀ hB hdeg

lemma coefficientSum_pderiv_le (P : MvPolynomial (Fin 2) ℤ)
    (D : ℕ) (hD : P.totalDegree ≤ D) (H : ℝ) (hH : 0 ≤ H)
    (hcoeff : ∀ m, |((P.coeff m : ℤ) : ℝ)| ≤ H) (i : Fin 2) :
    (coefficientSum (MvPolynomial.pderiv i P) : ℝ) ≤ (D + 1 : ℝ) ^ 2 * D * H := by
  classical
  have hcard : (MvPolynomial.pderiv i P).support.card ≤ (D + 1) ^ 2 :=
    plane_support_card_le _ D
      ((Geometry.totalDegree_pderiv_le P i).trans ((Nat.sub_le _ _).trans hD))
  have heach (m) (hm : m ∈ (MvPolynomial.pderiv i P).support) :
      (((MvPolynomial.pderiv i P).coeff m).natAbs : ℝ) ≤ (D : ℝ) * H := by
    have hnonzero := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hnonzero
    have hmP : m + Finsupp.single i 1 ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnonzero)
    have hmi : m i + 1 ≤ D := by
      have h := (MvPolynomial.le_degreeOf_of_mem_support i hmP).trans
        ((MvPolynomial.degreeOf_le_totalDegree P i).trans hD)
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using h
    rw [natAbs_cast_eq_abs, MvPolynomial.coeff_pderiv]
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m i : ℝ) + 1)]
    have hmiR : (m i : ℝ) + 1 ≤ D := by exact_mod_cast hmi
    calc
      _ ≤ H * (D : ℝ) := mul_le_mul (hcoeff _) hmiR (by positivity) hH
      _ = _ := mul_comm _ _
  calc
    _ = ∑ m ∈ (MvPolynomial.pderiv i P).support,
        (((MvPolynomial.pderiv i P).coeff m).natAbs : ℝ) := by
      simp only [coefficientSum, Nat.cast_sum]
    _ ≤ ∑ _m ∈ (MvPolynomial.pderiv i P).support, (D : ℝ) * H := Finset.sum_le_sum heach
    _ = ((MvPolynomial.pderiv i P).support.card : ℝ) * ((D : ℝ) * H) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D + 1 : ℝ) ^ 2 * ((D : ℝ) * H) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) hH)
      exact_mod_cast hcard
    _ = _ := by ring

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/UniformEquation.lean` -/

namespace Counting

open Erdos477.Geometry

variable {K : Type*} [Field K] [CharZero K]

noncomputable def planeCoefficientBound (D : ℕ) (B : ℝ) : ℝ :=
  ((D + 1 : ℝ) ^ 2 * B ^ D) ^ ((D + 1) ^ 2)

lemma one_le_planeCoefficientBound (D : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    1 ≤ planeCoefficientBound D B := by
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]))
    (one_le_pow₀ hB)

theorem exists_bounded_integer_equation (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0)
    (D : ℕ) (hD : P.totalDegree ≤ D) (B : ℝ) (hB : 1 ≤ B)
    (S : Finset (Fin 2 → ℤ))
    (hS : ∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0)
    (hheight : ∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
      (∀ z ∈ S, MvPolynomial.eval z Q = 0) ∧
      ∀ e, |((Q.coeff e : ℤ) : ℝ)| ≤ planeCoefficientBound D B := by
  obtain ⟨Q, hQ, hsupport, hvan, hcoeff⟩ := exists_bounded_polynomial_with_support
    P hP P.support (fun _ h => h) S hS (B ^ D) (one_le_pow₀ hB)
    (fun z hz m hm => abs_eval_plane_monomial_le P D hD m hm z B hB (hheight z hz))
  refine ⟨Q, hQ, (Finset.sup_mono hsupport).trans hD, hvan, ?_⟩
  intro m
  apply (hcoeff m).trans
  have hcard := plane_support_card_le P D hD
  have hcardR : (P.support.card : ℝ) ≤ (D + 1 : ℝ) ^ 2 := by exact_mod_cast hcard
  have hbase : 1 ≤ (D + 1 : ℝ) ^ 2 * B ^ D :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]))
      (one_le_pow₀ hB)
  calc
    _ ≤ ((D + 1 : ℝ) ^ 2 * B ^ D) ^ P.support.card :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hcardR (pow_nonneg (by linarith) _)) _
    _ ≤ _ := pow_le_pow_right₀ hbase hcard

omit [CharZero K] in
lemma associated_of_dvd_of_totalDegree_le (P Q : MvPolynomial (Fin 2) K)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hdiv : P ∣ Q) (hdegree : Q.totalDegree ≤ P.totalDegree) :
    Associated P Q := by
  obtain ⟨G, hG⟩ := hdiv
  have hG0 : G ≠ 0 := by intro h; rw [h, mul_zero] at hG; exact hQ hG
  have hdegG : G.totalDegree = 0 := by
    rw [hG, MvPolynomial.totalDegree_mul_of_isDomain hP hG0] at hdegree
    omega
  have hconstant := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegG
  have hcoeff : G.coeff 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hconstant
    exact hG0 hconstant
  have hunit : IsUnit G := by
    rw [hconstant]
    exact (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C
  rw [hG]
  exact associated_mul_unit_right _ _ hunit

lemma card_integer_points_common_zeroes_le (P : MvPolynomial (Fin 2) K)
    (Q : MvPolynomial (Fin 2) ℤ) (hP : Irreducible P)
    (hdiv : ¬ P ∣ MvPolynomial.map (Int.castRingHom K) Q)
    (S : Finset (Fin 2 → ℤ))
    (hS : ∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0 ∧
      MvPolynomial.eval z Q = 0) : S.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  let π : (Fin 2 → ℤ) → K × K := fun z => (z 0, z 1)
  have hinj : Function.Injective π := by
    intro z w h
    have h0 : z 0 = w 0 := Int.cast_injective (congrArg Prod.fst h)
    have h1 : z 1 = w 1 := Int.cast_injective (congrArg Prod.snd h)
    ext k
    fin_cases k
    · exact h0
    · exact h1
  have h := card_common_zeroes_le P (MvPolynomial.map (Int.castRingHom K) Q)
    hP hdiv (S.image π) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      have hvec : ![(π z).1, (π z).2] = fun k => (z k : K) := by ext k; fin_cases k <;> rfl
      rw [hvec, eval_integer_polynomial_map, (hS z hz).2, Int.cast_zero]
      exact ⟨(hS z hz).1, rfl⟩)
  rw [Finset.card_image_of_injective _ hinj,
    totalDegree_map_of_injective _ Int.cast_injective] at h
  exact h

/-- More than `d^2` integer points force the bounded interpolating equation
to be associated to the original irreducible degree-`d` equation. -/
theorem exists_bounded_associated_equation (P : MvPolynomial (Fin 2) K)
    (hP : Irreducible P) (B : ℝ) (hB : 1 ≤ B)
    (S : Finset (Fin 2 → ℤ)) (hcard : P.totalDegree ^ 2 < S.card)
    (hS : ∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0)
    (hheight : ∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧
      Associated P (MvPolynomial.map (Int.castRingHom K) Q) ∧
      (∀ z ∈ S, MvPolynomial.eval z Q = 0) ∧
      ∀ e, |((Q.coeff e : ℤ) : ℝ)| ≤ planeCoefficientBound P.totalDegree B := by
  obtain ⟨Q, hQ, hdegree, hvan, hcoeff⟩ := exists_bounded_integer_equation P hP.ne_zero
    P.totalDegree le_rfl B hB S hS hheight
  have hdiv : P ∣ MvPolynomial.map (Int.castRingHom K) Q := by
    by_contra h
    have hbound := card_integer_points_common_zeroes_le P Q hP h S
      (fun z hz => ⟨hS z hz, hvan z hz⟩)
    have hbound' := hbound.trans (Nat.mul_le_mul_left P.totalDegree hdegree)
    nlinarith
  refine ⟨Q, hQ, hdegree, ?_, hvan, hcoeff⟩
  refine associated_of_dvd_of_totalDegree_le P _ hP.ne_zero ?_ hdiv ?_
  · intro h
    apply hQ
    exact (MvPolynomial.map_injective _ Int.cast_injective) (h.trans (map_zero _).symm)
  · rwa [totalDegree_map_of_injective _ Int.cast_injective]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/UniformLogHeight.lean` -/

namespace Counting

theorem exists_uniform_log_derivative_bound (D : ℕ) : ∃ L : ℝ, 0 < L ∧
    ∀ B : ℝ, 1 ≤ B → ∀ Q : MvPolynomial (Fin 2) ℤ, Q.totalDegree ≤ D →
    (∀ e, |((Q.coeff e : ℤ) : ℝ)| ≤ planeCoefficientBound D B) →
    ∀ i : Fin 2,
      Real.log (coefficientSum (MvPolynomial.pderiv i Q) + 1 : ℕ) +
        Q.totalDegree * Real.log B + 1 ≤ L * (Real.log B + 1) := by
  let M := (D + 1) ^ 2
  let N := D * M
  let K : ℝ := ((D + 1 : ℝ) ^ 2 * D + 1) * ((D + 1 : ℝ) ^ 2) ^ M
  have hK : 0 < K := by dsimp only [K]; positivity
  let L : ℝ := |Real.log K| + N + D + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro B hB Q hD hcoeff i
  have hB0 : 0 < B := by linarith
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hH1 := one_le_planeCoefficientBound D B hB
  have hsum := coefficientSum_pderiv_le Q D hD (planeCoefficientBound D B)
    (le_trans zero_le_one hH1) hcoeff i
  have hH : planeCoefficientBound D B = ((D + 1 : ℝ) ^ 2) ^ M * B ^ N := by
    simp only [planeCoefficientBound, M, N, mul_pow, pow_mul]
  have hsum' : ((coefficientSum (MvPolynomial.pderiv i Q) + 1 : ℕ) : ℝ) ≤ K * B ^ N := by
    push_cast
    calc
      _ ≤ ((D + 1 : ℝ) ^ 2 * D) * planeCoefficientBound D B +
          planeCoefficientBound D B := add_le_add hsum hH1
      _ = K * B ^ N := by rw [hH]; dsimp only [K]; ring
  have hlogsum := Real.log_le_log (by positivity :
    (0 : ℝ) < (coefficientSum (MvPolynomial.pderiv i Q) + 1 : ℕ)) hsum'
  rw [Real.log_mul hK.ne' (pow_ne_zero _ hB0.ne'), Real.log_pow] at hlogsum
  have hdegreeR : (Q.totalDegree : ℝ) ≤ D := by exact_mod_cast hD
  have hdegree := mul_le_mul_of_nonneg_right hdegreeR hlog
  have hlogK : Real.log K ≤ |Real.log K| := le_abs_self _
  have hproduct : 0 ≤ (|Real.log K| + 1) * Real.log B := by positivity
  dsimp only [L]
  nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N,
    show (0 : ℝ) ≤ D from Nat.cast_nonneg D]

theorem ceil_height_le_log (C L : ℝ) (hC : 0 ≤ C)
    (B W : ℝ) (hB : 1 ≤ B) (hW : 0 ≤ W) (hbound : W ≤ L * (Real.log B + 1)) :
    ((⌈C * W⌉₊ + 1 : ℕ) : ℝ) ≤ (C * L + 2) * (Real.log B + 1) := by
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hC hW)).le
  have hlog := Real.log_nonneg hB
  have hmul := mul_le_mul_of_nonneg_left hbound hC
  push_cast
  nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveMonomials.lean` -/

namespace Counting

abbrev CurveMonomial (d n : ℕ) := Fin d × Fin n

def curveDegree {d n : ℕ} (a : CurveMonomial d n) : ℕ := a.1.val + a.2.val

lemma card_curveMonomial (d n : ℕ) : Fintype.card (CurveMonomial d n) = d * n := by
  simp [CurveMonomial]

lemma two_mul_sum_fin_val (n : ℕ) : 2 * (∑ i : Fin n, i.val) + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith

lemma sum_curveDegree (d n : ℕ) :
    2 * (∑ a : CurveMonomial d n, curveDegree a) + 2 * d * n = d * n * (d + n) := by
  have hsum : (∑ a : CurveMonomial d n, curveDegree a) =
      n * (∑ i : Fin d, i.val) + d * (∑ j : Fin n, j.val) := by
    simp [Fintype.sum_prod_type, curveDegree, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  have hd := two_mul_sum_fin_val d
  have hn := two_mul_sum_fin_val n
  nlinarith only [congrArg (n * ·) hd, congrArg (d * ·) hn]

noncomputable def curveExponent {d n : ℕ} (a : CurveMonomial d n) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a.1.val, a.2.val]

@[simp] lemma curveExponent_zero {d n : ℕ} (a : CurveMonomial d n) :
    curveExponent a 0 = a.1.val := rfl

@[simp] lemma curveExponent_one {d n : ℕ} (a : CurveMonomial d n) :
    curveExponent a 1 = a.2.val := rfl

lemma curveExponent_injective {d n : ℕ} :
    Function.Injective (curveExponent (d := d) (n := n)) := by
  intro a b h
  apply Prod.ext
  · exact Fin.ext (congrArg (fun e : Fin 2 →₀ ℕ => e 0) h)
  · exact Fin.ext (congrArg (fun e : Fin 2 →₀ ℕ => e 1) h)

lemma sum_curveExponent {d n : ℕ} (a : CurveMonomial d n) :
    (curveExponent a).sum (fun _ k => k) = curveDegree a := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_two, curveExponent_zero, curveExponent_one, curveDegree]

variable {R : Type*} [CommRing R]

noncomputable def curvePolynomial {d n : ℕ} (a : CurveMonomial d n) :
    MvPolynomial (Fin 2) R := MvPolynomial.monomial (curveExponent a) 1

noncomputable def curveCombination {d n : ℕ} (v : CurveMonomial d n → R) :
    MvPolynomial (Fin 2) R := ∑ a, MvPolynomial.monomial (curveExponent a) (v a)

lemma coeff_curveCombination {d n : ℕ} (v : CurveMonomial d n → R) (a : CurveMonomial d n) :
    (curveCombination v).coeff (curveExponent a) = v a := by
  classical
  simp [curveCombination, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    curveExponent_injective.eq_iff]

lemma curveCombination_ne_zero {d n : ℕ} (v : CurveMonomial d n → R) (hv : ∃ a, v a ≠ 0) :
    curveCombination v ≠ 0 := by
  obtain ⟨a, ha⟩ := hv
  intro h
  have hcoeff := congrArg (MvPolynomial.coeff (curveExponent a)) h
  rw [coeff_curveCombination, MvPolynomial.coeff_zero] at hcoeff
  exact ha hcoeff

lemma degreeOf_curveCombination {d n : ℕ} (v : CurveMonomial d n → R) :
    (curveCombination v).degreeOf 0 ≤ d - 1 := by
  classical
  apply (MvPolynomial.degreeOf_sum_le 0 _ _).trans
  apply Finset.sup_le
  intro a _
  by_cases ha : v a = 0
  · simp [ha]
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ ha, curveExponent_zero]
    exact Nat.le_sub_one_of_lt a.1.isLt

lemma totalDegree_curveCombination {d n : ℕ} (v : CurveMonomial d n → R) :
    (curveCombination v).totalDegree ≤ d + n - 2 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  change (curveExponent a).sum (fun _ k => k) ≤ d + n - 2
  rw [sum_curveExponent, curveDegree]
  have h1 := a.1.isLt
  have h2 := a.2.isLt
  omega

lemma eval_curveCombination {d n : ℕ} (v : CurveMonomial d n → R) (z : Fin 2 → R) :
    MvPolynomial.eval z (curveCombination v) = ∑ a, v a * (z 0 ^ a.1.val * z 1 ^ a.2.val) := by
  simp only [curveCombination, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, curveExponent_zero, curveExponent_one]

lemma eval_curvePolynomial {d n : ℕ} (a : CurveMonomial d n) (z : Fin 2 → R) :
    MvPolynomial.eval z (curvePolynomial a) = z 0 ^ a.1.val * z 1 ^ a.2.val := by
  rw [curvePolynomial, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, curveExponent_zero, curveExponent_one]

lemma abs_eval_curvePolynomial_le {d n : ℕ} (a : CurveMonomial d n) (z : Fin 2 → ℤ)
    (B : ℝ) (hz : ∀ k, |(z k : ℝ)| ≤ B) :
    |(MvPolynomial.eval z (curvePolynomial a) : ℝ)| ≤ B ^ curveDegree a := by
  have hB : 0 ≤ B := (abs_nonneg (z 0 : ℝ)).trans (hz 0)
  rw [eval_curvePolynomial]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, curveDegree, pow_add]
  gcongr
  · exact hz 0
  · exact hz 1

/-- The rectangular family is independent modulo any curve equation whose
degree in the first variable is exactly d. -/
lemma curve_not_dvd_combination [IsDomain R] {d n : ℕ} (hd : 0 < d)
    (P : MvPolynomial (Fin 2) R) (hP : P.degreeOf 0 = d)
    (v : CurveMonomial d n → R) (hv : ∃ a, v a ≠ 0) : ¬ P ∣ curveCombination v := by
  have hQ := curveCombination_ne_zero v hv
  have hQdegree := degreeOf_curveCombination v
  have hP0 : P ≠ 0 := MvPolynomial.ne_zero_of_degreeOf_ne_zero (hP.trans_ne hd.ne')
  rintro ⟨G, hG⟩
  have hG0 : G ≠ 0 := by intro h; rw [h, mul_zero] at hG; exact hQ hG
  rw [hG, MvPolynomial.degreeOf_mul_eq hP0 hG0, hP] at hQdegree
  omega

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveDegreeChoice.lean` -/

namespace Counting

lemma exists_curve_auxiliary_index (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ 1 ≤ ε * ((n : ℝ) - 1) := by
  refine ⟨⌈1 / ε⌉₊ + 2, by omega, ?_⟩
  have hceil := Nat.le_ceil (1 / ε)
  have hmul := mul_le_mul_of_nonneg_left hceil hε.le
  rw [mul_one_div_cancel hε.ne'] at hmul
  push_cast
  nlinarith

/-- The local divisibility exponent exceeds the total monomial weight by
a fixed positive margin when the modulus grows as `B^(1/d+ε)`. -/
theorem curve_degree_coefficient_inequality (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1)) :
    ((∑ a : CurveMonomial d n, curveDegree a : ℕ) : ℝ) + (d * n : ℕ) / 2 ≤
      ((d * n).choose 2 : ℝ) * (1 / d + ε) := by
  let s : ℝ := d * n
  let t : ℝ := (∑ a : CurveMonomial d n, curveDegree a : ℕ)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := by linarith
  have hs0 : 0 ≤ s := by dsimp only [s]; positivity
  have hpart : (n : ℝ) - 1 ≤ (s - 1) / d := by
    apply (le_div_iff₀ hd0).mpr
    dsimp only [s]
    nlinarith
  have hdiff : (d : ℝ) * ((n : ℝ) - 1) ≤ s - 1 := by
    dsimp only [s]
    nlinarith
  have heps : (d : ℝ) ≤ ε * (s - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hεn hd0.le
    have h2 := mul_le_mul_of_nonneg_left hdiff hε
    nlinarith only [h1, h2]
  have hlarge : (n : ℝ) + d - 1 ≤ (s - 1) / d + ε * (s - 1) := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hlarge hs0
  have hsum : 2 * t + 2 * s = s * ((d : ℝ) + n) := by
    dsimp only [s, t]
    exact_mod_cast (show 2 * (∑ a : CurveMonomial d n, curveDegree a) + 2 * (d * n) =
      d * n * (d + n) by simpa only [mul_assoc] using sum_curveDegree d n)
  have hchoose : 2 * ((d * n).choose 2 : ℝ) * (1 / d + ε) =
      s * ((s - 1) / d + ε * (s - 1)) := by
    rw [Nat.cast_choose_two]
    dsimp only [s]
    push_cast
    ring
  change t + ((d * n : ℕ) : ℝ) / 2 ≤ _
  rw [Nat.cast_mul]
  change t + s / 2 ≤ _
  nlinarith only [hsum, hscaled, hchoose]

/-- Above a constant height threshold the determinant's local lower bound
strictly exceeds its archimedean upper bound. -/
theorem curve_log_determinant_inequality (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1))
    (B q : ℝ) (hB : 1 ≤ B) (hlarge : 2 * Real.log (d * n : ℕ) < Real.log B)
    (hq : (1 / (d : ℝ) + ε) * Real.log B ≤ Real.log q) :
    (d * n : ℕ) * Real.log (d * n : ℕ) +
      (∑ a : CurveMonomial d n, curveDegree a : ℕ) * Real.log B <
      ((d * n).choose 2 : ℝ) * Real.log q := by
  have hs : (0 : ℝ) < (d * n : ℕ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hcoeff := curve_degree_coefficient_inequality d n hd hn ε hε hεn
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hscaled := mul_le_mul_of_nonneg_right hcoeff hlogB
  have hgap := mul_lt_mul_of_pos_left hlarge (show 0 < ((d * n : ℕ) : ℝ) / 2 by positivity)
  have hq' := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg ((d * n).choose 2))
  nlinarith only [hscaled, hgap, hq']

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/HeightDeterminant.lean` -/

namespace Counting

lemma abs_det_le_factorial_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b : ι → ℝ)
    (hM : ∀ i j, |M i j| ≤ b i) :
    |M.det| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * ∏ i, b i := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  change abv M.det ≤ _
  calc
    _ = abv (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
      congrArg abv (Matrix.det_apply M)
    _ ≤ ∑ σ : Equiv.Perm ι, abv (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
      abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, abv (M (σ i) i) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ σ : Equiv.Perm ι, ∏ i, b (σ i) := by
      apply Finset.sum_le_sum
      intro σ _
      apply Finset.prod_le_prod
      · intro i _
        exact abv.nonneg _
      · intro i _
        exact hM (σ i) i
    _ = _ := by
      simp only [Equiv.prod_comp, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, nsmul_eq_mul]

/-- Monomial rows of degrees `w i` on a box of side `B` give the standard
factorial-times-product determinant estimate. -/
theorem log_abs_det_le {s : ℕ} (hs : 0 < s) (M : Matrix (Fin s) (Fin s) ℝ)
    (hM0 : M.det ≠ 0) (B : ℝ) (hB : 0 < B) (w : Fin s → ℕ)
    (hM : ∀ i j, |M i j| ≤ B ^ w i) :
    Real.log |M.det| ≤ (s : ℝ) * Real.log s + (∑ i, w i : ℕ) * Real.log B := by
  have hbound := abs_det_le_factorial_prod M (fun i => B ^ w i) hM
  rw [Finset.prod_pow_eq_pow_sum, Fintype.card_fin] at hbound
  have hfac : (Nat.factorial s : ℝ) ≤ (s : ℝ) ^ s := by
    exact_mod_cast Nat.factorial_le_pow s
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_right hfac
    (pow_nonneg hB.le (∑ i, w i)))
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hlog := Real.log_le_log (abs_pos.mpr hM0) hbound'
  rw [Real.log_mul (pow_ne_zero _ hsR.ne') (pow_ne_zero _ hB.ne'),
    Real.log_pow, Real.log_pow] at hlog
  exact hlog

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveEvaluation.lean` -/

namespace Counting

noncomputable def curveIndex (d n : ℕ) :
    Fin (Fintype.card (CurveMonomial d n)) ≃ CurveMonomial d n :=
  (Fintype.equivFin (CurveMonomial d n)).symm

noncomputable def curveEvaluationMatrix (d n : ℕ)
    (z : Fin (Fintype.card (CurveMonomial d n)) → Fin 2 → ℤ) :
    Matrix (Fin (Fintype.card (CurveMonomial d n)))
      (Fin (Fintype.card (CurveMonomial d n))) ℤ :=
  Matrix.of fun i j => MvPolynomial.eval (z j) (curvePolynomial (curveIndex d n i))

lemma log_pow_le_log_abs_of_dvd (q : ℕ) (hq : 0 < q) (N : ℕ) (D : ℤ) (hD : D ≠ 0)
    (hdiv : (q : ℤ) ^ N ∣ D) : (N : ℝ) * Real.log q ≤ Real.log |(D : ℝ)| := by
  have hle : (q : ℤ) ^ N ≤ |D| :=
    Int.le_of_dvd (abs_pos.mpr hD) ((dvd_abs _ _).mpr hdiv)
  have hle' : (q : ℝ) ^ N ≤ |(D : ℝ)| := by exact_mod_cast hle
  have h := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq) N) hle'
  simpa only [Real.log_pow] using h

/-- The degree parameter depends only on d and epsilon. Inside a sufficiently
large smooth residue class, every sampled evaluation determinant vanishes. -/
theorem curveEvaluationMatrix_det_eq_zero (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1))
    (B : ℝ) (hB : 1 ≤ B) (hlarge : 2 * Real.log (d * n : ℕ) < Real.log B)
    (q : ℕ) (hq : 0 < q) (hqB : (1 / (d : ℝ) + ε) * Real.log B ≤ Real.log q)
    (P : MvPolynomial (Fin 2) ℤ) (a : Fin 2 → ℤ)
    (z : Fin (Fintype.card (CurveMonomial d n)) → Fin 2 → ℤ)
    (hcop : IsCoprime (q : ℤ) (MvPolynomial.eval a (MvPolynomial.pderiv 0 P)))
    (hroot : ∀ j, MvPolynomial.eval (z j) P = 0)
    (hclass : ∀ j k, (q : ℤ) ∣ z j k - a k)
    (hheight : ∀ j k, |(z j k : ℝ)| ≤ B) : (curveEvaluationMatrix d n z).det = 0 := by
  let s := Fintype.card (CurveMonomial d n)
  have hs : 0 < s := by
    dsimp only [s]
    rw [card_curveMonomial]
    exact Nat.mul_pos (by omega) (by omega)
  have hB0 : 0 < B := by linarith
  by_contra hD
  let M := curveEvaluationMatrix d n z
  let φ : ℤ →+* ℝ := Int.castRingHom ℝ
  let Mr := M.map φ
  have hmap : (M.det : ℝ) = Mr.det := φ.map_det M
  have hMr : Mr.det ≠ 0 := by rw [← hmap]; exact_mod_cast hD
  have hentry (i j : Fin s) : |Mr i j| ≤ B ^ curveDegree (curveIndex d n i) :=
    abs_eval_curvePolynomial_le (curveIndex d n i) (z j) B (hheight j)
  have hupp := log_abs_det_le hs Mr hMr B hB0
    (fun i => curveDegree (curveIndex d n i)) hentry
  have hw : (∑ i : Fin s, curveDegree (curveIndex d n i)) =
      ∑ a : CurveMonomial d n, curveDegree a := (curveIndex d n).sum_comp curveDegree
  rw [← hmap, hw] at hupp
  have hdiv := pow_dvd_curve_mv_eval_det_of_congruence P
    (fun i => curvePolynomial (curveIndex d n i)) (q : ℤ) a z hcop hroot hclass
  have hlow := log_pow_le_log_abs_of_dvd q hq (s.choose 2) M.det hD hdiv
  have hsize := curve_log_determinant_inequality d n hd hn ε hε hεn B q hB hlarge hqB
  have hsval : s = d * n := card_curveMonomial d n
  rw [hsval] at hupp hlow
  exact (not_lt_of_ge hupp) (hsize.trans_le hlow)

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveAuxiliary.lean` -/

namespace Counting

lemma exists_curve_combination_of_det_eq_zero (d n : ℕ) (S : Finset (Fin 2 → ℤ))
    (hdet : ∀ z : Fin (Fintype.card (CurveMonomial d n)) → Fin 2 → ℤ,
      (∀ j, z j ∈ S) → (curveEvaluationMatrix d n z).det = 0) :
    ∃ v : CurveMonomial d n → ℤ, (∃ a, v a ≠ 0) ∧
      ∀ z ∈ S, MvPolynomial.eval z (curveCombination v) = 0 := by
  classical
  let s := Fintype.card (CurveMonomial d n)
  let V : ↥S → Fin s → ℤ := fun z i =>
    MvPolynomial.eval z.val (curvePolynomial (curveIndex d n i))
  have hdet' (f : Fin s → ↥S) : (Matrix.of fun i j => V (f i) j).det = 0 := by
    change (curveEvaluationMatrix d n (fun j => (f j).val)).transpose.det = 0
    rw [Matrix.det_transpose]
    exact hdet _ (fun j => (f j).property)
  obtain ⟨w, ⟨i, hi⟩, hw⟩ := exists_integer_kernel_of_det_eq_zero V hdet'
  let v : CurveMonomial d n → ℤ := fun a => w ((curveIndex d n).symm a)
  refine ⟨v, ⟨curveIndex d n i, by simpa only [v, Equiv.symm_apply_apply] using hi⟩, ?_⟩
  intro z hz
  rw [eval_curveCombination]
  simp_rw [← eval_curvePolynomial]
  have hsum := (curveIndex d n).sum_comp
    (fun a => v a * MvPolynomial.eval z (curvePolynomial a))
  rw [← hsum]
  simpa only [v, Equiv.symm_apply_apply, V] using hw ⟨z, hz⟩

/-- This degree bound is independent of the height and the coefficients of
the original curve. The degree parameter n is chosen in `CurveDegreeChoice`. -/
theorem exists_curve_auxiliary_of_congruence (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1))
    (B : ℝ) (hB : 1 ≤ B) (hlarge : 2 * Real.log (d * n : ℕ) < Real.log B)
    (q : ℕ) (hq : 0 < q) (hqB : (1 / (d : ℝ) + ε) * Real.log B ≤ Real.log q)
    (P : MvPolynomial (Fin 2) ℤ) (hPdegree : P.degreeOf 0 = d)
    (a : Fin 2 → ℤ) (S : Finset (Fin 2 → ℤ))
    (hcop : IsCoprime (q : ℤ) (MvPolynomial.eval a (MvPolynomial.pderiv 0 P)))
    (hroot : ∀ z ∈ S, MvPolynomial.eval z P = 0)
    (hclass : ∀ z ∈ S, ∀ k, (q : ℤ) ∣ z k - a k)
    (hheight : ∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧ Q.degreeOf 0 ≤ d - 1 ∧
      Q.totalDegree ≤ d + n - 2 ∧ ¬ P ∣ Q ∧ ∀ z ∈ S, MvPolynomial.eval z Q = 0 := by
  have hdet (z : Fin (Fintype.card (CurveMonomial d n)) → Fin 2 → ℤ) (hz : ∀ j, z j ∈ S) :
      (curveEvaluationMatrix d n z).det = 0 :=
    curveEvaluationMatrix_det_eq_zero d n hd hn ε hε hεn B hB hlarge q hq hqB P a z hcop
      (fun j => hroot (z j) (hz j)) (fun j => hclass (z j) (hz j))
      (fun j => hheight (z j) (hz j))
  obtain ⟨v, hv, hzero⟩ := exists_curve_combination_of_det_eq_zero d n S hdet
  exact ⟨curveCombination v, curveCombination_ne_zero v hv, degreeOf_curveCombination v,
    totalDegree_curveCombination v, curve_not_dvd_combination hd P hPdegree v hv, hzero⟩

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveResidueBound.lean` -/

namespace Counting

variable {K : Type*} [Field K] [CharZero K]

/-- A smooth class modulo `q >= B^(1/d+ε)` contains only a bounded number
of integer points. All auxiliary construction and intersection inputs are proved. -/
theorem card_curve_residue_class_le (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1))
    (B : ℝ) (hB : 1 ≤ B) (hlarge : 2 * Real.log (d * n : ℕ) < Real.log B)
    (q : ℕ) (hq : 0 < q) (hqB : (1 / (d : ℝ) + ε) * Real.log B ≤ Real.log q)
    (P : MvPolynomial (Fin 2) ℤ) (hPdegree : P.degreeOf 0 = d)
    (hP : Irreducible (MvPolynomial.map (Int.castRingHom K) P))
    (a : Fin 2 → ℤ) (S : Finset (Fin 2 → ℤ))
    (hcop : IsCoprime (q : ℤ) (MvPolynomial.eval a (MvPolynomial.pderiv 0 P)))
    (hroot : ∀ z ∈ S, MvPolynomial.eval z P = 0)
    (hclass : ∀ z ∈ S, ∀ k, (q : ℤ) ∣ z k - a k)
    (hheight : ∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) :
    S.card ≤ P.totalDegree * (d + n - 2) := by
  obtain ⟨Q, hQ, hQdeg, hQtotal, _, hzero⟩ := exists_curve_auxiliary_of_congruence
    d n hd hn ε hε hεn B hB hlarge q hq hqB P hPdegree a S hcop hroot hclass hheight
  exact (Geometry.card_integer_plane_common_zeroes_le_of_degreeOf (K := K) d hd P Q
    hP hPdegree hQ hQdeg S (fun z hz => ⟨hroot z hz, hzero z hz⟩)).trans
      (Nat.mul_le_mul_left _ hQtotal)

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveRootCongruence.lean` -/

namespace Counting

open _root_.Polynomial
open Erdos477.Geometry

variable {R : Type*} [CommRing R]

theorem pow_dvd_curve_root_sub (P : R[X][X]) (q x y a b : R) (r : ℕ)
    (hcop : IsCoprime q ((P.map (evalRingHom a)).derivative.eval b))
    (hroot : (P.map (evalRingHom x)).eval y = 0)
    (hcenter : (P.map (evalRingHom a)).eval b = 0)
    (hx : q ∣ x - a) (hy : q ∣ y - b) (hfree : q ^ r ∣ x - a) : q ^ r ∣ y - b := by
  obtain ⟨v, w, hvw⟩ := hcop.symm
  have hv : q ∣ v * (P.map (evalRingHom a)).derivative.eval b - 1 := by
    refine ⟨-w, ?_⟩
    linear_combination hvw
  have hder : q ∣ v * (P.map (evalRingHom x)).derivative.eval y - 1 := by
    have hdiff := dvd_bivariate_eval_sub P.derivative q x y a b hx hy
    simp only [← Polynomial.derivative_map] at hdiff
    convert dvd_add (dvd_mul_of_dvd_right hdiff v) hv using 1
    ring
  let G := newtonApproximation P (C v) (C b) r
  have hGcenter : G.eval a = b := by
    rw [eval_newton_graph]
    exact newtonApproximation_eq_of_root _ v b hcenter r
  have herror : q ^ r ∣ y - G.eval x := (pow_dvd_pow q (Nat.le_succ r)).trans
    (pow_dvd_newton_graph_error P q v b x y r hroot hder hy)
  have hGdiff : q ^ r ∣ G.eval x - b := by
    rw [← hGcenter]
    exact hfree.trans (Polynomial.sub_dvd_eval_sub x a G)
  simpa only [sub_add_sub_cancel] using dvd_add herror hGdiff

theorem pow_dvd_curve_coordinate_sub (P : MvPolynomial (Fin 2) R) (q : R)
    (z a : Fin 2 → R) (r : ℕ)
    (hcop : IsCoprime q (MvPolynomial.eval a (MvPolynomial.pderiv 0 P)))
    (hroot : MvPolynomial.eval z P = 0) (hcenter : MvPolynomial.eval a P = 0)
    (hclass : ∀ k, q ∣ z k - a k) (hfree : q ^ r ∣ z 1 - a 1) : q ^ r ∣ z 0 - a 0 := by
  have ha : ![a 0, a 1] = a := by ext k; fin_cases k <;> rfl
  have hz : ![z 0, z 1] = z := by ext k; fin_cases k <;> rfl
  apply pow_dvd_curve_root_sub (bivariateEquiv R P) q (z 1) (z 0) (a 1) (a 0) r
  · simpa only [eval_derivative_bivariateEquiv_map, ha] using hcop
  · simpa only [eval_bivariateEquiv_map, hz] using hroot
  · simpa only [eval_bivariateEquiv_map, ha] using hcenter
  · exact hclass 1
  · exact hclass 0
  · exact hfree

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveResidueImage.lean` -/

namespace Counting

noncomputable def curveResidueImage (p r : ℕ) (S : Finset (Fin 2 → ℤ)) :
    Finset (Fin 2 → ZMod (p ^ r)) := by
  classical
  exact S.image (fun z k => (z k : ZMod (p ^ r)))

theorem card_curveResidueImage_le (p r : ℕ) [NeZero p] (P : MvPolynomial (Fin 2) ℤ)
    (S : Finset (Fin 2 → ℤ)) (hroot : ∀ z ∈ S, MvPolynomial.eval z P = 0)
    (hcop : ∀ z ∈ S, IsCoprime (p : ℤ) (MvPolynomial.eval z (MvPolynomial.pderiv 0 P))) :
    (curveResidueImage p r S).card ≤ p ^ 2 * p ^ r := by
  classical
  let T := curveResidueImage p r S
  have hrep (a : ↥T) : ∃ z ∈ S, (fun k => (z k : ZMod (p ^ r))) = a.val :=
    Finset.mem_image.mp a.property
  choose z hz heq using hrep
  let f : ↥T → (Fin 2 → ZMod p) × ZMod (p ^ r) := fun a =>
    (fun k => (z a k : ZMod p), (z a 1 : ZMod (p ^ r)))
  have hinj : Function.Injective f := by
    intro a b hab
    have hres := congrArg Prod.fst hab
    have hfree := congrArg Prod.snd hab
    have hclass (k) : (p : ℤ) ∣ z b k - z a k :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun hres k)
    have hfree' : (p : ℤ) ^ r ∣ z b 1 - z a 1 := by
      simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hfree
    have h0 := pow_dvd_curve_coordinate_sub P (p : ℤ) (z b) (z a) r
      (hcop _ (hz a)) (hroot _ (hz b)) (hroot _ (hz a)) hclass hfree'
    apply Subtype.ext
    rw [← heq a, ← heq b]
    ext k
    fin_cases k
    · apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      change ((p ^ r : ℕ) : ℤ) ∣ z b 0 - z a 0
      rw [Nat.cast_pow]
      exact h0
    · exact hfree
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card] using hcard

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurvePrimePowerBound.lean` -/

namespace Counting

variable {K : Type*} [Field K] [CharZero K]

theorem card_curve_smooth_chart_le (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1))
    (B : ℝ) (hB : 1 ≤ B) (hlarge : 2 * Real.log (d * n : ℕ) < Real.log B)
    (p r : ℕ) [NeZero p] (hqB : (1 / (d : ℝ) + ε) * Real.log B ≤ Real.log (p ^ r : ℕ))
    (P : MvPolynomial (Fin 2) ℤ) (hPdegree : P.degreeOf 0 = d)
    (hP : Irreducible (MvPolynomial.map (Int.castRingHom K) P))
    (S : Finset (Fin 2 → ℤ))
    (hcop : ∀ z ∈ S, IsCoprime (p : ℤ) (MvPolynomial.eval z (MvPolynomial.pderiv 0 P)))
    (hroot : ∀ z ∈ S, MvPolynomial.eval z P = 0)
    (hheight : ∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) :
    S.card ≤ (p ^ 2 * p ^ r) * (P.totalDegree * (d + n - 2)) := by
  classical
  let T := curveResidueImage p r S
  let U : (Fin 2 → ZMod (p ^ r)) → Finset (Fin 2 → ℤ) := fun a =>
    S.filter (fun z => (fun k => (z k : ZMod (p ^ r))) = a)
  have hcover : S ⊆ T.biUnion U := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨(fun k => (z k : ZMod (p ^ r))),
      Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  have hbound (a) (ha : a ∈ T) : (U a).card ≤ P.totalDegree * (d + n - 2) := by
    obtain ⟨center, hcenter, hca⟩ := Finset.mem_image.mp ha
    apply card_curve_residue_class_le (K := K) d n hd hn ε hε hεn B hB hlarge (p ^ r)
      (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) r) hqB P hPdegree hP center (U a)
    · simpa only [Nat.cast_pow] using (hcop center hcenter).pow_left (m := r)
    · intro z hz
      exact hroot z (Finset.mem_filter.mp hz).1
    · intro z hz k
      have hza := (Finset.mem_filter.mp hz).2
      have hres := congrFun (hca.trans hza.symm) k
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hres
    · intro z hz
      exact hheight z (Finset.mem_filter.mp hz).1
  calc
    S.card ≤ (T.biUnion U).card := Finset.card_le_card hcover
    _ ≤ ∑ a ∈ T, (U a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ T, P.totalDegree * (d + n - 2) := Finset.sum_le_sum hbound
    _ = T.card * (P.totalDegree * (d + n - 2)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_curveResidueImage_le p r P S hroot hcop)

/-- Choosing a prime-power modulus just above `B^(1/d+ε)` converts the
residue-class count to a height bound for one prime's smooth chart. -/
theorem card_curve_smooth_chart_le_rpow (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1))
    (B : ℝ) (hB : 1 ≤ B) (hlarge : 2 * Real.log (d * n : ℕ) < Real.log B)
    (p : ℕ) (hp : p.Prime)
    (P : MvPolynomial (Fin 2) ℤ) (hPdegree : P.degreeOf 0 = d)
    (hP : Irreducible (MvPolynomial.map (Int.castRingHom K) P))
    (S : Finset (Fin 2 → ℤ))
    (hcop : ∀ z ∈ S, IsCoprime (p : ℤ) (MvPolynomial.eval z (MvPolynomial.pderiv 0 P)))
    (hroot : ∀ z ∈ S, MvPolynomial.eval z P = 0)
    (hheight : ∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) :
    (S.card : ℝ) ≤ (p : ℝ) ^ 3 * (P.totalDegree * (d + n - 2) : ℕ) *
      B ^ (1 / (d : ℝ) + ε) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hB0 : 0 < B := by linarith
  have hα : 0 ≤ 1 / (d : ℝ) + ε := by positivity
  have hQ : 1 ≤ B ^ (1 / (d : ℝ) + ε) := Real.one_le_rpow hB hα
  obtain ⟨r, hr, hr'⟩ := exists_nat_pow_near hQ hp1
  have hlog : (1 / (d : ℝ) + ε) * Real.log B ≤ Real.log (p ^ (r + 1) : ℕ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hB0 _) hr'.le
    rw [Real.log_rpow hB0] at h
    simpa only [Nat.cast_pow] using h
  have hcard := card_curve_smooth_chart_le (K := K) d n hd hn ε hε hεn B hB hlarge
    p (r + 1) hlog P hPdegree hP S hcop hroot hheight
  have hcard' : (S.card : ℝ) ≤ ((p : ℝ) ^ 2 * (p : ℝ) ^ (r + 1)) *
      (P.totalDegree * (d + n - 2) : ℕ) := by exact_mod_cast hcard
  have hq : (p : ℝ) ^ (r + 1) ≤ p * B ^ (1 / (d : ℝ) + ε) := by
    rw [pow_succ]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hr hp0.le
  calc
    (S.card : ℝ) ≤ ((p : ℝ) ^ 2 * (p : ℝ) ^ (r + 1)) *
        (P.totalDegree * (d + n - 2) : ℕ) := hcard'
    _ ≤ ((p : ℝ) ^ 2 * (p * B ^ (1 / (d : ℝ) + ε))) *
        (P.totalDegree * (d + n - 2) : ℕ) := by gcongr
    _ = _ := by ring

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PrimeSelection.lean` -/

namespace Counting

open _root_.Filter

lemma exists_theta_linear_lower : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    Real.log 2 / 2 * N ≤ Chebyshev.theta N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hevent : ∀ᶠ x : ℝ in atTop, Real.log x ≤ Real.log 2 / 16 * Real.sqrt x := by
    filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show 0 < Real.log 2 / 16 by positivity)] with x hx
    have hx' : |Real.log x| ≤ Real.log 2 / 16 * Real.sqrt x := by
      simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
        abs_of_nonneg (Real.sqrt_nonneg x)] using hx
    exact (le_abs_self _).trans hx'
  obtain ⟨A, hA⟩ := eventually_atTop.mp hevent
  refine ⟨⌈max 4 A⌉₊, ?_⟩
  intro N hN
  have hbase : max 4 A ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hbase
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog := hA N ((le_max_right _ _).trans hbase)
  have hsqrt : Real.sqrt N ≤ (N : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have herror : 2 * Real.sqrt N * Real.log N ≤ Real.log 2 / 8 * N := by
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * Real.sqrt N by positivity)
    have heq := congrArg (fun x : ℝ => Real.log 2 * x) (Real.sq_sqrt hN0)
    nlinarith only [hm, heq]
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log 2 + Real.log N := by
    have h := Real.log_le_log (show 0 < (N : ℝ) + 1 by positivity)
      (show (N : ℝ) + 1 ≤ 2 * N by linarith)
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos.ne'] at h
  have hsmall : Real.log ((N : ℝ) + 1) ≤ 5 * Real.log 2 / 16 * N := by
    have hm := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ Real.log 2 / 16 by positivity)
    have hn := mul_le_mul_of_nonneg_left hN4 hlog2.le
    nlinarith only [hlogN1, hlog, hm, hn]
  have htheta := Chebyshev.theta_ge N
  nlinarith only [htheta, herror, hsmall, mul_nonneg hlog2.le hN0]

/-- Every nonzero integer has a prime nondivisor of size logarithmic in
its absolute value. The constant is absolute, not dependent on the integer. -/
theorem exists_small_prime_nondivisor : ∃ C : ℝ, 0 < C ∧ ∀ D : ℤ, D ≠ 0 →
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ C * (Real.log |(D : ℝ)| + 1) ∧ ¬ (p : ℤ) ∣ D := by
  obtain ⟨N₀, htheta⟩ := exists_theta_linear_lower
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := N₀ + 4 / Real.log 2 + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro D hD
  let L : ℝ := Real.log |(D : ℝ)|
  have hDabs : (1 : ℝ) ≤ |(D : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hD)
  have hL : 0 ≤ L := Real.log_nonneg hDabs
  let N : ℕ := N₀ + ⌈4 * (L + 1) / Real.log 2⌉₊
  have hN0 : N₀ ≤ N := Nat.le_add_right _ _
  have hNlower : 4 * (L + 1) / Real.log 2 ≤ (N : ℝ) := by
    have h := Nat.le_ceil (4 * (L + 1) / Real.log 2)
    dsimp only [N]
    push_cast
    linarith [show (0 : ℝ) ≤ N₀ from Nat.cast_nonneg N₀]
  have hthetaL : L < Chebyshev.theta N := by
    have hn := (div_le_iff₀ hlog2).mp hNlower
    have ht := htheta N hN0
    nlinarith only [hn, ht, hL]
  have hNupper : (N : ℝ) ≤ C * (L + 1) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 4 * (L + 1) / Real.log 2 by positivity)
    dsimp only [N, C]
    push_cast
    have hN0nonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    have hprod := mul_nonneg hN0nonneg hL
    simp only [div_eq_mul_inv] at hceil ⊢
    nlinarith only [hceil, hprod, hL]
  have hex : ∃ p ∈ Nat.primesLE N, ¬ (p : ℤ) ∣ D := by
    by_contra h
    push Not at h
    have hprod : primorial N ∣ D.natAbs := by
      apply Finset.prod_primes_dvd D.natAbs
      · intro p hp
        exact (Nat.prime_of_mem_primesLE hp).prime
      · intro p hp
        exact Int.natCast_dvd.mp (h p hp)
    have hle : primorial N ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hprod
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos N))
      (show (primorial N : ℝ) ≤ D.natAbs by exact_mod_cast hle)
    have heq : Chebyshev.theta N = Real.log (primorial N) := by
      rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    have hcast : (D.natAbs : ℝ) = |(D : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs D)
    rw [← heq, hcast] at hlog
    exact (not_lt_of_ge hlog) hthetaL
  obtain ⟨p, hp, hpd⟩ := hex
  exact ⟨p, (Nat.mem_primesLE.mp hp).2,
    (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans hNupper, hpd⟩

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/EvaluationPrime.lean` -/

namespace Counting

lemma prime_isCoprime_int_of_not_dvd (p : ℕ) (hp : p.Prime) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : IsCoprime (p : ℤ) a := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact hp.coprime_iff_not_dvd.mpr (fun h => ha (Int.natCast_dvd.mpr h))

/-- The same absolute constant works for every polynomial, degree, height,
and point. Dependence on the coefficients is explicitly logarithmic. -/
theorem exists_small_prime_for_polynomial_value : ∃ C : ℝ, 0 < C ∧
    ∀ (P : MvPolynomial (Fin 2) ℤ) (D : ℕ), P.totalDegree ≤ D →
    ∀ (z : Fin 2 → ℤ) (B : ℝ), 1 ≤ B → (∀ k, |(z k : ℝ)| ≤ B) →
      MvPolynomial.eval z P ≠ 0 → ∃ p : ℕ, p.Prime ∧
        (p : ℝ) ≤ C * (Real.log (coefficientSum P + 1 : ℕ) + D * Real.log B + 1) ∧
        IsCoprime (p : ℤ) (MvPolynomial.eval z P) := by
  obtain ⟨C, hC, hprime⟩ := exists_small_prime_nondivisor
  refine ⟨C, hC, ?_⟩
  intro P D hD z B hB hz hzero
  obtain ⟨p, hp, hbound, hnot⟩ := hprime (MvPolynomial.eval z P) hzero
  refine ⟨p, hp, ?_, prime_isCoprime_int_of_not_dvd p hp _ hnot⟩
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (by linarith [log_abs_eval_le_coefficientSum P D hD z hzero B hB hz]) hC.le)

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveHeightBound.lean` -/

namespace Counting

variable {K : Type*} [Field K] [CharZero K]

theorem card_curve_le_of_prime_cover (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1))
    (B : ℝ) (hB : 1 ≤ B) (hlarge : 2 * Real.log (d * n : ℕ) < Real.log B)
    (P : MvPolynomial (Fin 2) ℤ) (hPdegree : P.degreeOf 0 = d)
    (hP : Irreducible (MvPolynomial.map (Int.castRingHom K) P))
    (S : Finset (Fin 2 → ℤ))
    (hroot : ∀ z ∈ S, MvPolynomial.eval z P = 0)
    (hheight : ∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B)
    (T : ℕ) (hcover : ∀ z ∈ S, MvPolynomial.eval z (MvPolynomial.pderiv 0 P) ≠ 0 →
      ∃ p ∈ Nat.primesLE T, IsCoprime (p : ℤ) (MvPolynomial.eval z (MvPolynomial.pderiv 0 P))) :
    (S.card : ℝ) ≤ (P.totalDegree * (P.totalDegree - 1) : ℕ) +
      ((T + 1 : ℕ) : ℝ) ^ 4 * (P.totalDegree * (d + n - 2) : ℕ) *
        B ^ (1 / (d : ℝ) + ε) := by
  classical
  let E := S.filter (fun z => MvPolynomial.eval z (MvPolynomial.pderiv 0 P) = 0)
  let U : ℕ → Finset (Fin 2 → ℤ) := fun p =>
    S.filter (fun z => IsCoprime (p : ℤ) (MvPolynomial.eval z (MvPolynomial.pderiv 0 P)))
  have hsub : S ⊆ E ∪ (Nat.primesLE T).biUnion U := by
    intro z hz
    by_cases hzero : MvPolynomial.eval z (MvPolynomial.pderiv 0 P) = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hzero⟩)
    · obtain ⟨p, hp, hcop⟩ := hcover z hz hzero
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hz, hcop⟩⟩)
  have hE : E.card ≤ P.totalDegree * (P.totalDegree - 1) :=
    Geometry.card_integer_curve_critical_points_le (K := K) P hP (by rw [hPdegree]; exact hd)
      E (fun z hz => ⟨hroot z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩)
  have hU (p) (hp : p ∈ Nat.primesLE T) :
      ((U p).card : ℝ) ≤ ((T + 1 : ℕ) : ℝ) ^ 3 * (P.totalDegree * (d + n - 2) : ℕ) *
        B ^ (1 / (d : ℝ) + ε) := by
    have h := card_curve_smooth_chart_le_rpow (K := K) d n hd hn ε hε hεn B hB hlarge
      p (Nat.mem_primesLE.mp hp).2 P hPdegree hP (U p)
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (fun z hz => hroot z (Finset.mem_filter.mp hz).1)
      (fun z hz => hheight z (Finset.mem_filter.mp hz).1)
    apply h.trans
    have hpT : (p : ℝ) ≤ (T + 1 : ℕ) := by
      exact_mod_cast ((Nat.mem_primesLE.mp hp).1.trans (Nat.le_succ T))
    gcongr
  have hprimes : (Nat.primesLE T).card ≤ T + 1 := by
    have hsub : Nat.primesLE T ⊆ Finset.range (T + 1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hnat : S.card ≤ E.card + ∑ p ∈ Nat.primesLE T, (U p).card := by
    calc
      _ ≤ (E ∪ (Nat.primesLE T).biUnion U).card := Finset.card_le_card hsub
      _ ≤ E.card + ((Nat.primesLE T).biUnion U).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le E.card
  have hreal : (S.card : ℝ) ≤ (E.card : ℝ) + ∑ p ∈ Nat.primesLE T, ((U p).card : ℝ) := by
    exact_mod_cast hnat
  calc
    (S.card : ℝ) ≤ (E.card : ℝ) + ∑ p ∈ Nat.primesLE T, ((U p).card : ℝ) := hreal
    _ ≤ (P.totalDegree * (P.totalDegree - 1) : ℕ) +
        ∑ _p ∈ Nat.primesLE T, ((T + 1 : ℕ) : ℝ) ^ 3 *
          (P.totalDegree * (d + n - 2) : ℕ) * B ^ (1 / (d : ℝ) + ε) :=
      add_le_add (Nat.cast_le.mpr hE) (Finset.sum_le_sum hU)
    _ ≤ (P.totalDegree * (P.totalDegree - 1) : ℕ) +
        ((T + 1 : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) ^ 3 *
          (P.totalDegree * (d + n - 2) : ℕ) * B ^ (1 / (d : ℝ) + ε)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by ring

/-- The curve point bound with logarithmic dependence on the coefficient
sum of its derivative. Uniform coefficient reduction is a separate next step. -/
theorem exists_curve_height_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (d n : ℕ), 1 ≤ d → 2 ≤ n → ∀ ε : ℝ, 0 ≤ ε → 1 ≤ ε * ((n : ℝ) - 1) →
    ∀ B : ℝ, 1 ≤ B → 2 * Real.log (d * n : ℕ) < Real.log B →
    ∀ P : MvPolynomial (Fin 2) ℤ, P.degreeOf 0 = d →
    Irreducible (MvPolynomial.map (Int.castRingHom K) P) →
    ∀ S : Finset (Fin 2 → ℤ), (∀ z ∈ S, MvPolynomial.eval z P = 0) →
    (∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) →
    let T := ⌈C * (Real.log (coefficientSum (MvPolynomial.pderiv 0 P) + 1 : ℕ) +
      P.totalDegree * Real.log B + 1)⌉₊
    (S.card : ℝ) ≤ (P.totalDegree * (P.totalDegree - 1) : ℕ) +
      ((T + 1 : ℕ) : ℝ) ^ 4 * (P.totalDegree * (d + n - 2) : ℕ) *
        B ^ (1 / (d : ℝ) + ε) := by
  obtain ⟨C, hC, hprime⟩ := exists_small_prime_for_polynomial_value
  refine ⟨C, hC, ?_⟩
  intro d n hd hn ε hε hεn B hB hlarge P hPdegree hP S hroot hheight T
  apply card_curve_le_of_prime_cover (K := K) d n hd hn ε hε hεn B hB hlarge P hPdegree hP
    S hroot hheight T
  intro z hz hzero
  obtain ⟨p, hp, hbound, hcop⟩ := hprime (MvPolynomial.pderiv 0 P) P.totalDegree
    ((Geometry.totalDegree_pderiv_le P 0).trans (Nat.sub_le _ _)) z B hB (hheight z hz) hzero
  refine ⟨p, Nat.mem_primesLE.mpr ⟨?_, hp⟩, hcop⟩
  exact Nat.cast_le.mp (hbound.trans (Nat.le_ceil _))

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveUniformLog.lean` -/

namespace Counting

open Erdos477.Geometry

variable {K : Type*} [Field K]

lemma degreeOf_le_of_dvd_plane (P Q : MvPolynomial (Fin 2) K)
    (hQ : Q ≠ 0) (hdiv : P ∣ Q) (i : Fin 2) : P.degreeOf i ≤ Q.degreeOf i := by
  obtain ⟨G, hG⟩ := hdiv
  have hP0 : P ≠ 0 := by intro h; rw [h, zero_mul] at hG; exact hQ hG
  have hG0 : G ≠ 0 := by intro h; rw [h, mul_zero] at hG; exact hQ hG
  rw [hG, MvPolynomial.degreeOf_mul_eq hP0 hG0]
  omega

lemma degreeOf_eq_of_associated_plane (P Q : MvPolynomial (Fin 2) K)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : Associated P Q) (i : Fin 2) :
    P.degreeOf i = Q.degreeOf i :=
  (degreeOf_le_of_dvd_plane P Q hQ h.dvd i).antisymm
    (degreeOf_le_of_dvd_plane Q P hP h.symm.dvd i)

variable [CharZero K]

theorem exists_uniform_curve_log_bound (D d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hεn : 1 ≤ ε * ((n : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      2 * Real.log (d * n : ℕ) < Real.log B →
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → P.totalDegree = D →
      P.degreeOf 0 = d → ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0) →
      (∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * (Real.log B + 1) ^ 4 * B ^ (1 / (d : ℝ) + ε) := by
  obtain ⟨C₀, hC₀, hcurve⟩ := exists_curve_height_bound (K := K)
  obtain ⟨L, hL, hlog⟩ := exists_uniform_log_derivative_bound D
  let J := C₀ * L + 2
  have hJ : 0 < J := by dsimp only [J]; positivity
  let C : ℝ := (D : ℝ) ^ 2 + J ^ 4 * (D * (d + n - 2) : ℕ) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro B hB hlarge P hP hD hPd S hS hheight
  have hBlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hfactor : 1 ≤ (Real.log B + 1) ^ 4 * B ^ (1 / (d : ℝ) + ε) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_rpow hB (by positivity))
  have hDcard : (D : ℝ) ^ 2 ≤ C := by
    have h : 0 ≤ J ^ 4 * (D * (d + n - 2) : ℕ) := by positivity
    dsimp only [C]
    linarith
  by_cases hsmall : S.card ≤ D ^ 2
  · have hsmallR : (S.card : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hsmall
    calc
      _ ≤ C := hsmallR.trans hDcard
      _ ≤ C * ((Real.log B + 1) ^ 4 * B ^ (1 / (d : ℝ) + ε)) :=
        le_mul_of_one_le_right hC.le hfactor
      _ = _ := by ring
  have hlargecard : P.totalDegree ^ 2 < S.card := by rw [hD]; omega
  obtain ⟨Q, hQ, hQD, hassoc, hvan, hcoeff⟩ := exists_bounded_associated_equation
    P hP B hB S hlargecard hS hheight
  rw [hD] at hQD hcoeff
  have hQmap : Irreducible (MvPolynomial.map (Int.castRingHom K) Q) :=
    hassoc.irreducible hP
  have hQd : Q.degreeOf 0 = d := by
    have h := degreeOf_eq_of_associated_plane P _ hP.ne_zero hQmap.ne_zero hassoc 0
    rw [degreeOf_map_of_injective _ Int.cast_injective, hPd] at h
    exact h.symm
  let W := Real.log (coefficientSum (MvPolynomial.pderiv 0 Q) + 1 : ℕ) +
    Q.totalDegree * Real.log B + 1
  let T := ⌈C₀ * W⌉₊
  have hW : 0 ≤ W := by
    have hlogQ : 0 ≤ Real.log (coefficientSum (MvPolynomial.pderiv 0 Q) + 1 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 _)
    dsimp only [W]
    positivity
  have hT : ((T + 1 : ℕ) : ℝ) ≤ J * (Real.log B + 1) :=
    ceil_height_le_log C₀ L hC₀.le B W hB hW (hlog B hB Q hQD hcoeff 0)
  have hbound := hcurve d n hd hn ε hε hεn B hB hlarge Q hQd hQmap S hvan hheight
  change (S.card : ℝ) ≤ (Q.totalDegree * (Q.totalDegree - 1) : ℕ) +
    ((T + 1 : ℕ) : ℝ) ^ 4 * (Q.totalDegree * (d + n - 2) : ℕ) *
      B ^ (1 / (d : ℝ) + ε) at hbound
  have hQD' : (Q.totalDegree * (Q.totalDegree - 1) : ℕ) ≤ D ^ 2 := by
    calc
      _ ≤ D * D := Nat.mul_le_mul hQD ((Nat.sub_le _ _).trans hQD)
      _ = _ := (pow_two D).symm
  have hpoly : (Q.totalDegree * (d + n - 2) : ℕ) ≤ D * (d + n - 2) :=
    Nat.mul_le_mul_right _ hQD
  have hbound' : (S.card : ℝ) ≤ (D : ℝ) ^ 2 +
      (J * (Real.log B + 1)) ^ 4 * (D * (d + n - 2) : ℕ) *
        B ^ (1 / (d : ℝ) + ε) := by
    apply hbound.trans
    gcongr
    · exact_mod_cast hQD'
  apply hbound'.trans
  have hfirst := mul_le_mul_of_nonneg_left hfactor (sq_nonneg (D : ℝ))
  have hnonneg := mul_nonneg hC.le (sub_nonneg.mpr hfactor)
  dsimp only [C]
  nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CurveUniformPower.lean` -/

namespace Counting

open _root_.Filter

lemma eventually_log_add_one_pow_four_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, (Real.log B + 1) ^ 4 ≤ B ^ ε := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 4 hε).bound
      (by norm_num : (0 : ℝ) < 1 / 16),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)] with B h hlog hB
  have hBlog : 0 ≤ Real.log B := by linarith
  have hBpow := Real.rpow_nonneg (by linarith : 0 ≤ B) ε
  have h' : Real.log B ^ 4 ≤ (1 / 16 : ℝ) * B ^ ε := by
    simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hBlog 4), abs_of_nonneg hBpow] using h
  calc
    _ ≤ (2 * Real.log B) ^ 4 := by gcongr; linarith
    _ = 16 * Real.log B ^ 4 := by ring
    _ ≤ _ := by linarith

variable {K : Type*} [Field K] [CharZero K]

/-- Uniform in all coefficients. The exponent uses degree in the first
variable; a degree-preserving coordinate choice is a separate geometric step. -/
theorem exists_uniform_curve_power_bound (D d : ℕ) (hd : 1 ≤ d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → P.totalDegree = D →
      P.degreeOf 0 = d → ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0) →
      (∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ (1 / (d : ℝ) + ε) := by
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨n, hn, hεn⟩ := exists_curve_auxiliary_index (ε / 2) hhalf
  obtain ⟨C, hC, hbound⟩ := exists_uniform_curve_log_bound (K := K)
    D d n hd hn (ε / 2) hhalf.le hεn
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (2 * Real.log (d * n : ℕ)),
    eventually_log_add_one_pow_four_le_rpow (ε / 2) hhalf] with B hB hlarge hlog
  intro P hP hD hPd S hS hheight
  calc
    _ ≤ C * (Real.log B + 1) ^ 4 * B ^ (1 / (d : ℝ) + ε / 2) :=
      hbound B hB hlarge P hP hD hPd S hS hheight
    _ ≤ C * B ^ (ε / 2) * B ^ (1 / (d : ℝ) + ε / 2) := by gcongr
    _ = C * B ^ (ε / 2 + (1 / (d : ℝ) + ε / 2)) := by
      rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < B)]
    _ = _ := by congr 2; ring

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/LeadingSlope.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def leadingSlope (P : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ m ∈ P.support.filter (fun m => m 0 + m 1 = P.totalDegree),
    Polynomial.monomial (m 1) (P.coeff m * (-1) ^ m 1)

lemma natDegree_leadingSlope (P : MvPolynomial (Fin 2) K) :
    (leadingSlope P).natDegree ≤ P.totalDegree := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [leadingSlope, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  have hdeg := (Finset.mem_filter.mp hm).2
  have hne : m 1 ≠ n := by omega
  simp only [Polynomial.coeff_monomial, if_neg hne]

lemma leadingSlope_ne_zero (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0) :
    leadingSlope P ≠ 0 := by
  classical
  obtain ⟨m, hm, htop⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.mpr hP) (fun m => m.sum (fun _ e => e))
  have htop' : m 0 + m 1 = P.totalDegree := by
    change P.totalDegree = m.sum (fun _ e => e) at htop
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htop
    exact htop.symm
  have hcoeff : (leadingSlope P).coeff (m 1) = P.coeff m * (-1) ^ m 1 := by
    simp only [leadingSlope, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single m]
    · simp
    · intro a ha hne
      have hatop := (Finset.mem_filter.mp ha).2
      have hne' : a 1 ≠ m 1 := by
        intro h
        apply hne
        ext i
        fin_cases i
        · change a 0 = m 0
          omega
        · exact h
      simp only [Polynomial.coeff_monomial, if_neg hne']
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨hm, htop'⟩)).elim
  intro hzero
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hcoeff.symm

noncomputable def lineRestriction (a : K) : MvPolynomial (Fin 2) K →+* K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C (-a) * Polynomial.X]

lemma lineRestriction_monomial (a c : K) (m : Fin 2 →₀ ℕ) :
    lineRestriction a (MvPolynomial.monomial m c) =
      Polynomial.C (c * (-a) ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
  rw [lineRestriction, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_pow, map_mul, map_pow, pow_add]
  ring

lemma coeff_lineRestriction_top (a : K) (P : MvPolynomial (Fin 2) K) :
    (lineRestriction a P).coeff P.totalDegree = (leadingSlope P).eval a := by
  classical
  have hsum : lineRestriction a P = ∑ m ∈ P.support,
      lineRestriction a (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  simp only [Polynomial.finsetSum_coeff, lineRestriction_monomial,
    Polynomial.coeff_C_mul_X_pow, leadingSlope, Polynomial.eval_finsetSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : m 0 + m 1 = P.totalDegree
  · simp only [h, if_true, Polynomial.eval_monomial]
    rw [neg_eq_neg_one_mul a, mul_pow]
    ring
  · simp only [h, Ne.symm h, if_false, Polynomial.eval_zero]

lemma lineRestriction_eq_map (a : K) (P : MvPolynomial (Fin 2) K) :
    lineRestriction a P = (bivariateEquiv K (shear a P)).map (Polynomial.evalRingHom 0) := by
  have hhom : lineRestriction a =
      ((Polynomial.mapRingHom (Polynomial.evalRingHom 0)).comp
        (bivariateEquiv K).toRingHom).comp (shear a) := by
    ext i : 2
    · simp [lineRestriction, bivariateEquiv_C]
    · fin_cases i
      · simp [lineRestriction, bivariateEquiv_X_zero]
      · simp [lineRestriction, bivariateEquiv_X_zero, bivariateEquiv_X_one,
          bivariateEquiv_C, neg_mul]
  exact congrArg (fun f : MvPolynomial (Fin 2) K →+* K[X] => f P) hhom

lemma degreeOf_shear_eq_of_leadingSlope_ne_zero (a : K) (P : MvPolynomial (Fin 2) K)
    (ha : (leadingSlope P).eval a ≠ 0) : (shear a P).degreeOf 0 = P.totalDegree := by
  apply le_antisymm
  · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (totalDegree_shear a P)
  · have hlow := Polynomial.le_natDegree_of_ne_zero
      (show (lineRestriction a P).coeff P.totalDegree ≠ 0 by rwa [coeff_lineRestriction_top])
    rw [lineRestriction_eq_map] at hlow
    exact hlow.trans (Polynomial.natDegree_map_le.trans_eq (bivariateEquiv_natDegree _))

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/BoundedShear.lean` -/

namespace Geometry

variable {K : Type*} [Field K] [CharZero K]

lemma exists_bounded_nat_eval_ne_zero (P : Polynomial K) (hP : P ≠ 0)
    (D : ℕ) (hD : P.natDegree ≤ D) : ∃ a : ℕ, a ≤ D ∧ P.eval (a : K) ≠ 0 := by
  by_contra! h
  apply hP
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun a : Fin (D + 1) => (a.val : K))
  · intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  · intro a
    exact h a.val (Nat.le_of_lt_succ a.isLt)
  · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hD

theorem exists_bounded_degree_shear (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0) :
    ∃ a : ℕ, a ≤ P.totalDegree ∧ (shear (a : K) P).degreeOf 0 = P.totalDegree := by
  obtain ⟨a, ha, hnonzero⟩ := exists_bounded_nat_eval_ne_zero (leadingSlope P)
    (leadingSlope_ne_zero P hP) P.totalDegree (natDegree_leadingSlope P)
  exact ⟨a, ha, degreeOf_shear_eq_of_leadingSlope_ne_zero (a : K) P hnonzero⟩

def integerShear (a : ℕ) (z : Fin 2 → ℤ) : Fin 2 → ℤ := ![z 0, z 1 + a * z 0]

lemma integerShear_injective (a : ℕ) : Function.Injective (integerShear a) := by
  intro z w h
  have h0 : z 0 = w 0 := congrFun h 0
  have h1 : z 1 + a * z 0 = w 1 + a * w 0 := congrFun h 1
  ext i
  fin_cases i
  · exact h0
  · change z 1 = w 1
    rw [h0] at h1
    exact add_right_cancel h1

omit [CharZero K] in
lemma eval_integerShear (a : ℕ) (z : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval (fun i => (integerShear a z i : K)) (shear (a : K) P) =
      MvPolynomial.eval (fun i => (z i : K)) P := by
  have hleft : (fun i => (integerShear a z i : K)) =
      ![(z 0 : K), (z 1 : K) + (a : K) * (z 0 : K)] := by
    ext i
    fin_cases i <;> simp [integerShear]
  have hright : (fun i => (z i : K)) = ![(z 0 : K), (z 1 : K)] := by
    ext i
    fin_cases i <;> rfl
  rw [hleft, hright, eval_shear]

lemma height_integerShear (D a : ℕ) (ha : a ≤ D) (z : Fin 2 → ℤ)
    (B : ℝ) (hB : 0 ≤ B) (hz : ∀ i, |(z i : ℝ)| ≤ B) :
    ∀ i, |(integerShear a z i : ℝ)| ≤ (D + 1 : ℝ) * B := by
  intro i
  fin_cases i
  · change |(z 0 : ℝ)| ≤ _
    have h : (1 : ℝ) ≤ D + 1 := by linarith [show (0 : ℝ) ≤ D from Nat.cast_nonneg D]
    exact (hz 0).trans (le_mul_of_one_le_left hB h)
  · change |((z 1 + (a : ℤ) * z 0 : ℤ) : ℝ)| ≤ _
    push_cast
    calc
      _ ≤ |(z 1 : ℝ)| + |(a : ℝ) * (z 0 : ℝ)| := abs_add_le _ _
      _ = |(z 1 : ℝ)| + (a : ℝ) * |(z 0 : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
      _ ≤ B + (D : ℝ) * B := by gcongr <;> exact hz _
      _ = _ := by ring

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PlaneCurveBound.lean` -/

namespace Counting

open _root_.Filter Erdos477.Geometry

variable {K : Type*} [Field K] [CharZero K]

theorem exists_eventual_plane_curve_bound (D : ℕ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → P.totalDegree = D →
      ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0) →
      (∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ (1 / (D : ℝ) + ε) := by
  classical
  obtain ⟨C₀, hC₀, hbound⟩ := exists_uniform_curve_power_bound (K := K) D D hD ε hε
  have hDpos : (0 : ℝ) < D + 1 := by positivity
  have htendsto : Tendsto (fun B : ℝ => (D + 1 : ℝ) * B) atTop atTop :=
    Tendsto.const_mul_atTop hDpos tendsto_id
  refine ⟨C₀ * (D + 1 : ℝ) ^ (1 / (D : ℝ) + ε), by positivity, ?_⟩
  filter_upwards [htendsto.eventually hbound, eventually_ge_atTop (0 : ℝ)] with B hBbound hB
  intro P hP hdegree S hS hheight
  obtain ⟨a, ha, hsheardegree⟩ := exists_bounded_degree_shear P hP.ne_zero
  rw [hdegree] at ha hsheardegree
  let T := S.image (integerShear a)
  have hQ : Irreducible (shear (a : K) P) :=
    (MulEquiv.irreducible_iff (shearEquiv (a : K))).mpr hP
  have hcount := hBbound (shear (a : K) P) hQ
    ((totalDegree_shear _ _).trans hdegree) hsheardegree T (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      rw [eval_integerShear]
      exact hS z hz) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact height_integerShear D a ha z B hB (hheight z hz))
  rw [show T.card = S.card from Finset.card_image_of_injective _ (integerShear_injective a),
    Real.mul_rpow hDpos.le hB, ← mul_assoc] at hcount
  exact hcount

noncomputable def integerPlaneBox (B : ℝ) : Finset (Fin 2 → ℤ) := by
  classical
  exact Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(⌈B⌉₊ : ℤ)) ⌈B⌉₊)

lemma mem_integerPlaneBox_of_height (B : ℝ) (z : Fin 2 → ℤ)
    (hz : ∀ i, |(z i : ℝ)| ≤ B) : z ∈ integerPlaneBox B := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  have h := (hz i).trans (Nat.le_ceil B)
  exact_mod_cast h

/-- For each degree and each positive exponent loss, the constant is
uniform over all irreducible plane equations, including their coefficients. -/
theorem exists_plane_curve_bound (D : ℕ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → P.totalDegree = D →
      ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0) →
      (∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ (1 / (D : ℝ) + ε) := by
  obtain ⟨C₀, hC₀, hevent⟩ := exists_eventual_plane_curve_bound (K := K) D hD ε hε
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hevent
  let F : ℝ := (integerPlaneBox B₀).card
  let C := max C₀ (F + 1)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro B hB P hP hdegree S hS hheight
  by_cases hlarge : B₀ ≤ B
  · exact (hB₀ B hlarge P hP hdegree S hS hheight).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  · have hsub : S ⊆ integerPlaneBox B₀ := by
      intro z hz
      exact mem_integerPlaneBox_of_height B₀ z (fun i =>
        (hheight z hz i).trans (le_of_not_ge hlarge))
    have hcard : (S.card : ℝ) ≤ F := by
      dsimp only [F]
      exact_mod_cast Finset.card_le_card hsub
    have hFC : F ≤ C := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hpower : 1 ≤ B ^ (1 / (D : ℝ) + ε) := Real.one_le_rpow hB (by positivity)
    exact (hcard.trans hFC).trans (le_mul_of_one_le_right hC.le hpower)

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PositiveProjection.lean` -/

namespace Geometry

variable {K : Type*} [Field K] [CharZero K]

def integerPlaneProjection (z : Fin 3 → ℤ) : K × K := (z 1, z 2)

lemma integerPlaneProjection_injOn (c : ℤ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ z ∈ S, 0 ≤ z 0 ∧ z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c) :
    Set.InjOn (integerPlaneProjection (K := K)) S := by
  intro z hz w hw hproj
  have h1 : z 1 = w 1 := Int.cast_injective (congrArg Prod.fst hproj)
  have h2 : z 2 = w 2 := Int.cast_injective (congrArg Prod.snd hproj)
  have hpow : z 0 ^ 6 = w 0 ^ 6 := by
    have hz' := (hS z hz).2
    have hw' := (hS w hw).2
    rw [h1, h2] at hz'
    omega
  have h0 : z 0 = w 0 :=
    (pow_left_inj₀ (hS z hz).1 (hS w hw).1 (by decide : 6 ≠ 0)).mp hpow
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/BoundedDegreeCurves.lean` -/

namespace Counting

open Erdos477.Geometry

variable {K : Type*} [Field K] [CharZero K]

theorem exists_bounded_degree_curve_bound (m N : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → m ≤ P.totalDegree →
      P.totalDegree ≤ N → ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0) →
      (∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ (1 / (m : ℝ) + ε) := by
  have hex (D : Fin (N + 1)) : ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → P.totalDegree = D.val →
      m ≤ D.val → ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, MvPolynomial.eval (fun k => (z k : K)) P = 0) →
      (∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ (1 / (D.val : ℝ) + ε) := by
    by_cases hD : m ≤ D.val
    · obtain ⟨C, hC, hcount⟩ := exists_plane_curve_bound (K := K) D.val (hm.trans hD) ε hε
      exact ⟨C, hC, fun B hB P hP hp _ S hS hheight => hcount B hB P hP hp S hS hheight⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ h => (hD h).elim⟩
  choose C hC hcount using hex
  let A : ℝ := (∑ D, C D) + 1
  have hA : 0 < A := by
    have hsum : 0 ≤ ∑ D, C D := Finset.sum_nonneg (fun D _ => (hC D).le)
    dsimp only [A]
    linarith
  refine ⟨A, hA, ?_⟩
  intro B hB P hP hmP hPN S hS hheight
  let D : Fin (N + 1) := ⟨P.totalDegree, Nat.lt_succ_of_le hPN⟩
  have hCA : C D ≤ A := by
    have hsum : C D ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ D)
    dsimp only [A]
    linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hdegreeR : (m : ℝ) ≤ D.val := by exact_mod_cast hmP
  have hexponent : 1 / (D.val : ℝ) + ε ≤ 1 / (m : ℝ) + ε := by
    linarith [one_div_le_one_div_of_le hmR hdegreeR]
  exact (hcount D B hB P hP rfl hmP S hS hheight).trans
    (mul_le_mul hCA (Real.rpow_le_rpow_of_exponent_le hB hexponent)
      (Real.rpow_nonneg (by linarith) _) hA.le)

def lastTwoCoordinates (z : Fin 3 → ℤ) : Fin 2 → ℤ := ![z 1, z 2]

lemma lastTwoCoordinates_injOn (c : ℤ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ z ∈ S, 0 ≤ z 0 ∧ z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c) :
    Set.InjOn lastTwoCoordinates S := by
  intro z hz w hw h
  apply integerPlaneProjection_injOn (K := ℚ) c S hS hz hw
  have h1 : z 1 = w 1 := congrFun h 0
  have h2 : z 2 = w 2 := congrFun h 1
  exact Prod.ext (congrArg (Int.cast : ℤ → ℚ) h1) (congrArg (Int.cast : ℤ → ℚ) h2)

theorem exists_high_degree_cylinder_bound (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, ∀ B : ℝ, 1 ≤ B →
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → 3 ≤ P.totalDegree →
      P.totalDegree ≤ N → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, 0 ≤ z 0 ∧ z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c) →
      (∀ z ∈ S, MvPolynomial.eval ![(z 1 : K), (z 2 : K)] P = 0) →
      (∀ z ∈ S, ∀ k, |(z k : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  classical
  obtain ⟨C, hC, hcount⟩ := exists_bounded_degree_curve_bound (K := K) 3 N (by decide) ε hε
  refine ⟨C, hC, ?_⟩
  intro c B hB P hP hP3 hPN S hS hroot hheight
  let T := S.image lastTwoCoordinates
  have h := hcount B hB P hP hP3 hPN T (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have hvec : (fun k => (lastTwoCoordinates z k : K)) = ![(z 1 : K), (z 2 : K)] := by
      ext k
      fin_cases k <;> rfl
    rw [hvec]
    exact hroot z hz) (by
    intro w hw k
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    fin_cases k
    · exact hheight z hz 1
    · exact hheight z hz 2)
  rwa [show T.card = S.card from Finset.card_image_of_injOn (lastTwoCoordinates_injOn c S hS)] at h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CertificatePointBound.lean` -/

namespace Counting

open Erdos477.Geometry
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_certificate_point_bound (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ∉ PowerValues 6 → ∀ a : ℕ, a ≤ 1 →
      ∀ G N D : MvPolynomial (Fin 2) K, G ≠ 0 → G.totalDegree ≤ d →
      G ∣ sexticRationalCertificate (a : K) (c : K) N D →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z) →
      (∀ z ∈ S, MvPolynomial.eval (projectedFieldPoint a z) G = 0) →
      (∀ z ∈ S, MvPolynomial.eval (projectedFieldPoint a z) D ≠ 0) →
      (∀ z ∈ S, MvPolynomial.eval (projectedFieldPoint a z) N =
        (z 0 : K) * MvPolynomial.eval (projectedFieldPoint a z) D) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  classical
  obtain ⟨L, hL, hcurve⟩ := exists_bounded_degree_curve_bound (K := K) 3 d (by decide) ε hε
  let A : ℝ := 4 + L * 2 ^ ((1 : ℝ) / 3 + ε)
  have hA : 0 < A := by dsimp only [A]; positivity
  let C : ℝ := d * A + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro c hc a ha G N D hG hdegree hdiv B hB S hS hroot hden hinverse hheight
  have hB0 : 0 ≤ B := by linarith
  have hpower : 1 ≤ B ^ ((1 : ℝ) / 3 + ε) := Real.one_le_rpow hB (by positivity)
  obtain ⟨F, hF, _, _, hFcard, hcover⟩ := exists_distinct_factor_cover G hG
  let U := fun P : MvPolynomial (Fin 2) K =>
    S.filter (fun z => MvPolynomial.eval (projectedFieldPoint a z) P = 0)
  have heach (P) (hPF : P ∈ F) : ((U P).card : ℝ) ≤ A * B ^ ((1 : ℝ) / 3 + ε) := by
    have hP := (hF P hPF).1
    have hPd := (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (hF P hPF).2 hG).trans hdegree
    have hUS : U P ⊆ S := Finset.filter_subset _ _
    by_cases hsmall : P.totalDegree ≤ 2
    · have hcount := card_low_degree_certificate_points_le c hc a P N D hP hsmall
        ((hF P hPF).2.trans hdiv) (U P) (fun z hz => hS z (hUS hz))
        (fun _ hz => (Finset.mem_filter.mp hz).2)
        (fun z hz => hden z (hUS hz)) (fun z hz => hinverse z (hUS hz))
      have hcountR : ((U P).card : ℝ) ≤ 4 := by exact_mod_cast hcount
      have h4A : (4 : ℝ) ≤ A := by
        dsimp only [A]
        have hnonneg : 0 ≤ L * 2 ^ ((1 : ℝ) / 3 + ε) := by positivity
        linarith
      exact (hcountR.trans h4A).trans (le_mul_of_one_le_right hA.le hpower)
    · let T := (U P).image (projectedIntegerPoint a)
      have hT := hcurve (2 * B) (by linarith) P hP (by omega) hPd T (by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        exact (Finset.mem_filter.mp hz).2) (by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        exact height_projectedIntegerPoint a ha z B hB0 (hheight z (hUS hz)))
      rw [show T.card = (U P).card from Finset.card_image_of_injOn
        (projectedIntegerPoint_injOn_of_inverse a N D (U P)
          (fun z hz => hden z (hUS hz)) (fun z hz => hinverse z (hUS hz))),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hB0, ← mul_assoc] at hT
      apply hT.trans
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB0 _)
      dsimp only [A]
      linarith
  have hsub : S ⊆ F.biUnion U := by
    intro z hz
    obtain ⟨P, hPF, hzero⟩ := hcover (projectedFieldPoint a z) (hroot z hz)
    exact Finset.mem_biUnion.mpr ⟨P, hPF, Finset.mem_filter.mpr ⟨hz, hzero⟩⟩
  have hnat : S.card ≤ ∑ P ∈ F, (U P).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : (S.card : ℝ) ≤ ∑ P ∈ F, ((U P).card : ℝ) := by exact_mod_cast hnat
  have hFd : (F.card : ℝ) ≤ d := by exact_mod_cast hFcard.trans hdegree
  calc
    _ ≤ ∑ P ∈ F, ((U P).card : ℝ) := hreal
    _ ≤ ∑ _P ∈ F, A * B ^ ((1 : ℝ) / 3 + ε) := Finset.sum_le_sum heach
    _ = (F.card : ℝ) * (A * B ^ ((1 : ℝ) / 3 + ε)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (A * B ^ ((1 : ℝ) / 3 + ε)) :=
      mul_le_mul_of_nonneg_right hFd (by positivity)
    _ ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
      dsimp only [C]
      nlinarith [Real.rpow_nonneg hB0 ((1 : ℝ) / 3 + ε)]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/FermatPlane.lean` -/

namespace Geometry

variable {K : Type*} [Field K]

noncomputable def sixthSumCurve (c : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 6 - MvPolynomial.C c

lemma finSuccEquiv_sixthSumCurve (c : K) :
    MvPolynomial.finSuccEquiv K 1 (sixthSumCurve c) =
      Polynomial.X ^ 6 - Polynomial.C
        (MvPolynomial.C c - MvPolynomial.X (0 : Fin 1) ^ 6) := by
  simp only [sixthSumCurve, MvPolynomial.finSuccEquiv_apply,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Fin.cases_zero, MvPolynomial.eval₂_C,
    RingHom.coe_comp, Function.comp_apply, map_add, map_sub, map_pow]
  change Polynomial.X ^ 6 + Polynomial.C (MvPolynomial.X (0 : Fin 1)) ^ 6 -
    Polynomial.C (MvPolynomial.C c) = _
  ring

theorem irreducible_sixthSumCurve [CharZero K] [IsAlgClosed K] (c : K) (hc : c ≠ 0) :
    Irreducible (sixthSumCurve c) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 6)
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at ha; exact hc ha.symm
  let g : MvPolynomial (Fin 1) K := MvPolynomial.C c - MvPolynomial.X 0 ^ 6
  have hg : MvPolynomial.eval (fun _ => a) g = 0 := by simp [g, ha]
  have hderiv : MvPolynomial.eval (fun _ => a) (MvPolynomial.pderiv 0 g) ≠ 0 := by
    have h6 : (6 : K) ≠ 0 := by norm_num
    simpa [g, MvPolynomial.pderiv_pow] using neg_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 5 ha0))
  have h := irreducible_X_pow_sub_of_simple_zero g (fun _ => a) hg 0 hderiv 6 (by decide)
  rw [← finSuccEquiv_sixthSumCurve c] at h
  exact (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv K 1)).mp h

lemma degreeOf_sixthSumCurve_zero (c : K) : (sixthSumCurve c).degreeOf 0 = 6 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv, finSuccEquiv_sixthSumCurve]
  exact Polynomial.natDegree_X_pow_sub_C

lemma totalDegree_sixthSumCurve (c : K) : (sixthSumCurve c).totalDegree = 6 := by
  apply le_antisymm
  · apply (MvPolynomial.totalDegree_sub_C_le _ c).trans
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  · rw [← degreeOf_sixthSumCurve_zero c]
    exact MvPolynomial.degreeOf_le_totalDegree _ _

theorem exists_sixth_sum_point_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℤ, k ≠ 0 → ∀ B : ℝ, 1 ≤ B →
      ∀ S : Finset (Fin 2 → ℤ), (∀ z ∈ S, z 0 ^ 6 + z 1 ^ 6 = k) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 6 + ε) := by
  obtain ⟨C, hC, hbound⟩ := Counting.exists_plane_curve_bound (K := ℂ) 6 (by decide) ε hε
  refine ⟨C, hC, ?_⟩
  intro k hk B hB S hS hheight
  apply hbound B hB (sixthSumCurve (k : ℂ))
    (irreducible_sixthSumCurve _ (by exact_mod_cast hk)) (totalDegree_sixthSumCurve _) S _ hheight
  intro z hz
  have h : (z 0 : ℂ) ^ 6 + (z 1 : ℂ) ^ 6 = k := by exact_mod_cast hS z hz
  simpa [sixthSumCurve] using sub_eq_zero.mpr h

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/VerticalFibers.lean` -/

namespace Counting

open scoped BigOperators _root_.Polynomial

variable {K : Type*} [Field K] [CharZero K]

lemma card_integer_polynomial_roots_le (p : K[X]) (hp : p ≠ 0) (T : Finset ℤ)
    (hT : ∀ x ∈ T, p.eval (x : K) = 0) : T.card ≤ p.natDegree := by
  classical
  have h : (T.image (Int.cast : ℤ → K)).card ≤ p.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact (Polynomial.mem_roots hp).mpr (hT n hn)
  rwa [Finset.card_image_of_injective _ Int.cast_injective] at h

theorem exists_vertical_fiber_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c x : ℤ, ∀ B : ℝ, 1 ≤ B →
      ∀ S : Finset (Fin 3 → ℤ), (∀ z ∈ S, IntegerDiagonalPoint c z ∧ z 2 = x) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 6 + ε) := by
  classical
  obtain ⟨C, hC, hbound⟩ := Geometry.exists_sixth_sum_point_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro c x B hB S hS hheight
  by_cases hempty : S = ∅
  · simp only [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hk : c + x ^ 6 ≠ 0 := by
    have heq := (hS z hz).1.2.2.2
    rw [(hS z hz).2] at heq
    have hp : 0 < z 0 ^ 6 := pow_pos (by have := (hS z hz).1.1; omega) 6
    have hy : 0 ≤ z 1 ^ 6 := pow_nonneg (hS z hz).1.2.1 6
    omega
  let π : (Fin 3 → ℤ) → (Fin 2 → ℤ) := fun z => ![z 0, z 1]
  have hinj : Set.InjOn π S := by
    intro z hz w hw h
    have h0 : z 0 = w 0 := congrFun h 0
    have h1 : z 1 = w 1 := congrFun h 1
    have h2 := (hS z hz).2.trans (hS w hw).2.symm
    funext i
    fin_cases i <;> assumption
  have h := hbound (c + x ^ 6) hk B hB (S.image π) (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    change z 0 ^ 6 + z 1 ^ 6 = _
    have heq := (hS z hz).1.2.2.2
    rw [(hS z hz).2] at heq
    omega) (by
    intro w hw i
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    fin_cases i
    · exact hheight z hz 0
    · exact hheight z hz 1)
  rwa [Finset.card_image_of_injOn hinj] at h

theorem exists_polynomial_vertical_fiber_bound (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, ∀ p : K[X], p ≠ 0 → p.natDegree ≤ d →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z) →
      (∀ z ∈ S, p.eval (z 2 : K) = 0) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 6 + ε) := by
  classical
  obtain ⟨L, hL, hbound⟩ := exists_vertical_fiber_bound ε hε
  refine ⟨d * L + 1, by positivity, ?_⟩
  intro c p hp hd B hB S hS hroot hheight
  let T := S.image (fun z => z 2)
  have hT : T.card ≤ d := (card_integer_polynomial_roots_le p hp T (by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact hroot z hz)).trans hd
  have heach (x : ℤ) :
      ((S.filter (fun z => z 2 = x)).card : ℝ) ≤ L * B ^ ((1 : ℝ) / 6 + ε) := by
    apply hbound c x B hB
    · intro z hz
      exact ⟨hS z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
    · intro z hz
      exact hheight z (Finset.mem_filter.mp hz).1
  have hcard : (S.card : ℝ) = ∑ x ∈ T, ((S.filter (fun z => z 2 = x)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (fun z : Fin 3 → ℤ => z 2) S
  rw [hcard]
  calc
    _ ≤ ∑ _x ∈ T, L * B ^ ((1 : ℝ) / 6 + ε) := Finset.sum_le_sum (fun x _ => heach x)
    _ = (T.card : ℝ) * (L * B ^ ((1 : ℝ) / 6 + ε)) := by simp
    _ ≤ (d : ℝ) * (L * B ^ ((1 : ℝ) / 6 + ε)) := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hT)
      positivity
    _ ≤ _ := by nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ B) ((1 : ℝ) / 6 + ε)]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/LinearSquareCylinderBound.lean` -/

namespace Counting

open Erdos477.Geometry
open _root_.Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_linear_square_cylinder_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ∉ PowerValues 6 →
      ∀ g n d : K[X], g.natDegree ≤ 2 → d.natDegree ≤ 1 → d ≠ 0 →
      Polynomial.C d * X - Polynomial.C n ∣
        X ^ 6 - Polynomial.C (X ^ 6 + Polynomial.C (c : K) - g ^ 3) →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z) →
      (∀ z ∈ S, (z 1 : K) ^ 2 = g.eval (z 2 : K)) →
      (∀ z ∈ S, n.eval (z 2 : K) = (z 0 : K) * d.eval (z 2 : K)) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  classical
  obtain ⟨L, hL, hgood⟩ := exists_certificate_point_bound (K := K) 2 ε hε
  obtain ⟨M, hM, hbad⟩ := exists_polynomial_vertical_fiber_bound (K := K) 1 ε hε
  refine ⟨M + L, by positivity, ?_⟩
  intro c hc g n d hg hd hd0 hdiv B hB S hS hsquare hinverse hheight
  let T := S.filter (fun z => d.eval (z 2 : K) = 0)
  let U := S.filter (fun z => d.eval (z 2 : K) ≠ 0)
  have hTsub : T ⊆ S := Finset.filter_subset _ _
  have hUsub : U ⊆ S := Finset.filter_subset _ _
  have hT := hbad c d hd0 hd B hB T (fun z hz => hS z (hTsub hz))
    (fun _ hz => (Finset.mem_filter.mp hz).2) (fun z hz => hheight z (hTsub hz))
  have hproj (z : Fin 3 → ℤ) :
      projectedFieldPoint (K := K) 0 z = ![(z 1 : K), (z 2 : K)] := by
    funext i
    fin_cases i <;> simp [projectedFieldPoint, projectedIntegerPoint]
  have hU := hgood c hc 0 (by decide) (squareCylinderEquation g)
    (secondPolynomial n) (secondPolynomial d) (squareCylinderEquation_ne_zero g)
    (totalDegree_squareCylinderEquation g hg)
    (by simpa only [Nat.cast_zero, rationalGraphEquation] using
      squareCylinderEquation_dvd_rationalGraphEquation _ g n d hd0 hdiv) B hB U
    (fun z hz => hS z (hUsub hz)) (by
      intro z hz
      rw [hproj]
      simpa only [squareCylinderEquation, map_sub, map_pow, MvPolynomial.eval_X,
        eval_secondPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero] using
        sub_eq_zero.mpr (hsquare z (hUsub hz))) (by
      intro z hz
      rw [hproj]
      simpa only [eval_secondPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (Finset.mem_filter.mp hz).2) (by
      intro z hz
      rw [hproj]
      simpa only [eval_secondPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero] using
        hinverse z (hUsub hz)) (fun z hz => hheight z (hUsub hz))
  have hcard : (T.card : ℝ) + U.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S)
      (fun z => d.eval (z 2 : K) = 0)
  have hp : B ^ ((1 : ℝ) / 6 + ε) ≤ B ^ ((1 : ℝ) / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hp hM.le)
  nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuarticProjection.lean` -/

namespace Geometry

def quarticProjection {R : Type*} [CommRing R] (h g t : R) : R :=
  t ^ 4 - 2 * (h + g) * t ^ 2 + (h - g) ^ 2

lemma quarticProjection_of_squares {R : Type*} [CommRing R]
    (u y h g : R) (hu : u ^ 2 = h) (hy : y ^ 2 = g) : quarticProjection h g (u + y) = 0 := by
  rw [← hu, ← hy]
  dsimp only [quarticProjection]
  ring

def squareSexticQuotient {R : Type*} [CommRing R] (n m h g d : R) : R :=
  n ^ 4 + n ^ 2 * h * d ^ 2 + h ^ 2 * d ^ 4 +
    m ^ 4 + m ^ 2 * g * d ^ 2 + g ^ 2 * d ^ 4

lemma square_sextic_certificate {R : Type*} [CommRing R] (n m h g d q : R)
    (hn : n ^ 2 - h * d ^ 2 = q) (hm : m ^ 2 - g * d ^ 2 = q) :
    n ^ 6 + m ^ 6 - (h ^ 3 + g ^ 3) * d ^ 6 = q * squareSexticQuotient n m h g d := by
  dsimp only [squareSexticQuotient]
  linear_combination (n ^ 4 + n ^ 2 * h * d ^ 2 + h ^ 2 * d ^ 4) * hn +
    (m ^ 4 + m ^ 2 * g * d ^ 2 + g ^ 2 * d ^ 4) * hm

theorem quartic_rational_certificate {R : Type*} [CommRing R] (h g t x k : R)
    (hsextic : h ^ 3 + g ^ 3 - x ^ 6 = k) :
    quarticProjection h g t ∣ (t ^ 2 + h - g) ^ 6 +
      (t * (2 * t) - (t ^ 2 + h - g)) ^ 6 - x ^ 6 * (2 * t) ^ 6 - k * (2 * t) ^ 6 := by
  have hn : (t ^ 2 + h - g) ^ 2 - h * (2 * t) ^ 2 = quarticProjection h g t := by
    dsimp only [quarticProjection]
    ring
  have hm : (t * (2 * t) - (t ^ 2 + h - g)) ^ 2 - g * (2 * t) ^ 2 =
      quarticProjection h g t := by dsimp only [quarticProjection]; ring
  refine ⟨squareSexticQuotient (t ^ 2 + h - g) (t * (2 * t) - (t ^ 2 + h - g)) h g (2 * t), ?_⟩
  have hcert := square_sextic_certificate _ _ _ _ _ _ hn hm
  linear_combination hcert + (2 * t) ^ 6 * hsextic

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SquareProjectionEquation.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def squareProjectionEquation (h g : K[X]) : MvPolynomial (Fin 2) K :=
  quarticProjection (secondPolynomial h) (secondPolynomial g) (MvPolynomial.X 0)

noncomputable def squareProjectionNumerator (h g : K[X]) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 2 + secondPolynomial h - secondPolynomial g

noncomputable def squareProjectionDenominator : MvPolynomial (Fin 2) K :=
  2 * MvPolynomial.X 0

lemma squareProjectionEquation_ne_zero (h g : K[X]) : squareProjectionEquation h g ≠ 0 := by
  have heq : bivariateEquiv K (squareProjectionEquation h g) =
      X ^ 4 + C (-2 * (h + g)) * X ^ 2 + C ((h - g) ^ 2) := by
    simp only [squareProjectionEquation, quarticProjection, map_add, map_sub, map_mul,
      map_pow, map_ofNat, map_neg, bivariateEquiv_secondPolynomial, bivariateEquiv_X_zero]
    ring
  intro hz
  have hc := congrArg (fun p : K[X][X] => p.coeff 4) heq
  rw [hz, map_zero] at hc
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at hc
  norm_num at hc

lemma totalDegree_squareProjectionEquation (h g : K[X])
    (hh : h.natDegree ≤ 2) (hg : g.natDegree ≤ 2) :
    (squareProjectionEquation h g).totalDegree ≤ 4 := by
  have hH := (totalDegree_secondPolynomial h).trans hh
  have hG := (totalDegree_secondPolynomial g).trans hg
  have hsum := (MvPolynomial.totalDegree_add (secondPolynomial h) (secondPolynomial g)).trans
    (max_le hH hG)
  have hsub := (MvPolynomial.totalDegree_sub (secondPolynomial h) (secondPolynomial g)).trans
    (max_le hH hG)
  have htwo : (2 * (secondPolynomial h + secondPolynomial g)).totalDegree ≤ 2 := by
    have hc : ((2 : MvPolynomial (Fin 2) K)).totalDegree = 0 := by
      simpa only [map_ofNat] using MvPolynomial.totalDegree_C (σ := Fin 2) (2 : K)
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [hc, zero_add]
    exact hsum
  unfold squareProjectionEquation quarticProjection
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le (by simp)
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_X_pow]
    omega
  · exact (MvPolynomial.totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 hsub)

lemma squareProjectionEquation_dvd_certificate (k : K) (h g : K[X])
    (hsextic : h ^ 3 + g ^ 3 - X ^ 6 = C k) :
    squareProjectionEquation h g ∣ sexticRationalCertificate 1 k
      (squareProjectionNumerator h g) squareProjectionDenominator := by
  have hs : secondPolynomial h ^ 3 + secondPolynomial g ^ 3 - MvPolynomial.X 1 ^ 6 =
      MvPolynomial.C k := by
    simpa only [map_add, map_sub, map_pow, secondPolynomial_X, secondPolynomial_C] using
      congrArg secondPolynomial hsextic
  simpa only [squareProjectionEquation, squareProjectionNumerator, squareProjectionDenominator,
    sexticRationalCertificate, map_one, one_mul] using
    quartic_rational_certificate (secondPolynomial h) (secondPolynomial g)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C k) hs

lemma eval_squareProjectionEquation (u y x : K) (h g : K[X])
    (hu : u ^ 2 = h.eval x) (hy : y ^ 2 = g.eval x) :
    MvPolynomial.eval ![y + u, x] (squareProjectionEquation h g) = 0 := by
  simp only [squareProjectionEquation, quarticProjection, map_add, map_sub, map_mul,
    map_pow, map_ofNat, eval_secondPolynomial, MvPolynomial.eval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  simpa only [quarticProjection, add_comm u y] using
    quarticProjection_of_squares u y (h.eval x) (g.eval x) hu hy

lemma eval_squareProjection_inverse (u y x : K) (h g : K[X])
    (hu : u ^ 2 = h.eval x) (hy : y ^ 2 = g.eval x) :
    MvPolynomial.eval ![y + u, x] (squareProjectionNumerator h g) =
      u * MvPolynomial.eval ![y + u, x] squareProjectionDenominator := by
  simp only [squareProjectionNumerator, squareProjectionDenominator, map_add, map_sub,
    map_mul, map_pow, map_ofNat, eval_secondPolynomial, MvPolynomial.eval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← hu, ← hy]
  ring

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SquareCylinderBound.lean` -/

namespace Counting

open Erdos477.Geometry
open scoped _root_.Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_square_cylinder_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ∉ PowerValues 6 →
      ∀ h g : K[X], h.natDegree ≤ 2 → g.natDegree ≤ 2 →
      h ^ 3 + g ^ 3 - Polynomial.X ^ 6 = Polynomial.C (c : K) →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z) →
      (∀ z ∈ S, (z 0 : K) ^ 2 = h.eval (z 2 : K) ∧
        (z 1 : K) ^ 2 = g.eval (z 2 : K)) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_certificate_point_bound (K := K) 4 ε hε
  refine ⟨C, hC, ?_⟩
  intro c hc h g hh hg hsextic B hB S hS hsquare hheight
  have hproj (z : Fin 3 → ℤ) :
      projectedFieldPoint (K := K) 1 z = ![(z 1 : K) + (z 0 : K), (z 2 : K)] := by
    funext i
    fin_cases i <;> simp [projectedFieldPoint, projectedIntegerPoint]
  apply hbound c hc 1 (by decide) (squareProjectionEquation h g)
    (squareProjectionNumerator h g) squareProjectionDenominator
    (squareProjectionEquation_ne_zero h g) (totalDegree_squareProjectionEquation h g hh hg)
    (by simpa only [Nat.cast_one] using squareProjectionEquation_dvd_certificate _ h g hsextic)
    B hB S hS _ _ _ hheight
  · intro z hz
    rw [hproj]
    exact eval_squareProjectionEquation _ _ _ h g (hsquare z hz).1 (hsquare z hz).2
  · intro z hz
    have hsum : z 1 + z 0 ≠ 0 := by
      have h0 := (hS z hz).1
      have h1 := (hS z hz).2.1
      omega
    have hsumK : (z 1 : K) + (z 0 : K) ≠ 0 := by exact_mod_cast hsum
    rw [hproj]
    simpa only [squareProjectionDenominator, map_mul, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero] using mul_ne_zero (by norm_num : (2 : K) ≠ 0) hsumK
  · intro z hz
    rw [hproj]
    exact eval_squareProjection_inverse _ _ _ h g (hsquare z hz).1 (hsquare z hz).2

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PlaneQuadraticLinear.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def planeLinearCoefficient (a : Fin 6 → K) : K[X] := C (a 1) * X + C (a 3)

noncomputable def planeConstantCoefficient (a : Fin 6 → K) : K[X] :=
  C (a 2) * X ^ 2 + C (a 4) * X + C (a 5)

lemma degree_planeLinearCoefficient (a : Fin 6 → K) :
    (planeLinearCoefficient a).natDegree ≤ 1 := natDegree_linear_le

lemma degree_planeConstantCoefficient (a : Fin 6 → K) :
    (planeConstantCoefficient a).natDegree ≤ 2 := by
  unfold planeConstantCoefficient
  rw [natDegree_add_C]
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (by simp))
    ((natDegree_C_mul_le _ _).trans (by simp))

lemma planeQuadratic_eq_linear (a : Fin 6 → K) (ha : a 0 = 0) :
    planeQuadratic a = secondPolynomial (planeLinearCoefficient a) * MvPolynomial.X 0 +
      secondPolynomial (planeConstantCoefficient a) := by
  rw [planeQuadratic_eq]
  simp only [ha, map_zero, zero_mul, zero_add, planeLinearCoefficient, planeConstantCoefficient,
    map_add, map_mul, map_pow, secondPolynomial_C, secondPolynomial_X]
  ring

lemma bivariateEquiv_planeQuadratic_linear (a : Fin 6 → K) (ha : a 0 = 0) :
    bivariateEquiv K (planeQuadratic a) =
      C (planeLinearCoefficient a) * X + C (planeConstantCoefficient a) := by
  simp only [planeQuadratic_eq_linear a ha, map_add, map_mul,
    bivariateEquiv_secondPolynomial, bivariateEquiv_X_zero]

lemma eval_planeQuadratic_linear (a : Fin 6 → K) (ha : a 0 = 0) (y x : K) :
    MvPolynomial.eval ![y, x] (planeQuadratic a) =
      (planeLinearCoefficient a).eval x * y + (planeConstantCoefficient a).eval x := by
  simp only [planeQuadratic_eq_linear a ha, map_add, map_mul, eval_secondPolynomial,
    MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

lemma planeConstantCoefficient_ne_zero (a : Fin 6 → K) (ha : a 0 = 0)
    (hlinear : planeLinearCoefficient a = 0) (hP : planeQuadratic a ≠ 0) :
    planeConstantCoefficient a ≠ 0 := by
  intro hconstant
  rw [planeQuadratic_eq_linear a ha, hlinear, hconstant, map_zero, zero_mul, zero_add] at hP
  exact hP rfl

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/PlaneQuadraticNormalization.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def normalizedQuadraticTrace (a : Fin 6 → K) : K[X] :=
  C ((a 0)⁻¹) * (C (a 1) * X + C (a 3))

noncomputable def normalizedQuadraticConstant (a : Fin 6 → K) : K[X] :=
  C ((a 0)⁻¹) * (C (a 2) * X ^ 2 + C (a 4) * X + C (a 5))

lemma degree_normalizedQuadraticTrace (a : Fin 6 → K) :
    (normalizedQuadraticTrace a).natDegree ≤ 1 := by
  exact (natDegree_C_mul_le _ _).trans natDegree_linear_le

lemma degree_normalizedQuadraticConstant (a : Fin 6 → K) :
    (normalizedQuadraticConstant a).natDegree ≤ 2 := by
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_add_C]
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (by simp))
    ((natDegree_C_mul_le _ _).trans (by simp))

lemma bivariateEquiv_planeQuadratic_normalized (a : Fin 6 → K) (ha : a 0 ≠ 0) :
    bivariateEquiv K (planeQuadratic a) = C (C (a 0)) *
      (X ^ 2 + C (normalizedQuadraticTrace a) * X + C (normalizedQuadraticConstant a)) := by
  have hinv : C (C (a 0)) * C (C ((a 0)⁻¹)) = (1 : K[X][X]) := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  rw [planeQuadratic_eq]
  simp only [map_add, map_mul, map_pow, bivariateEquiv_C,
    bivariateEquiv_X_zero, bivariateEquiv_X_one,
    normalizedQuadraticTrace, normalizedQuadraticConstant]
  linear_combination -(C (C (a 1)) * C X * X + C (C (a 3)) * X +
    C (C (a 2)) * C X ^ 2 + C (C (a 4)) * C X + C (C (a 5))) * hinv

lemma irreducible_normalized_planeQuadratic (a : Fin 6 → K) (ha : a 0 ≠ 0)
    (hP : Irreducible (planeQuadratic a)) :
    Irreducible (X ^ 2 + C (normalizedQuadraticTrace a) * X +
      C (normalizedQuadraticConstant a)) := by
  have h := (MulEquiv.irreducible_iff (bivariateEquiv K)).mpr hP
  rw [bivariateEquiv_planeQuadratic_normalized a ha] at h
  have hunit : IsUnit (C (C (a 0)) : K[X][X]) :=
    ((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).map Polynomial.C
  exact (associated_unit_mul_right _ _ hunit).irreducible_iff.mpr h

lemma eval_planeQuadratic_normalized (a : Fin 6 → K) (ha : a 0 ≠ 0) (y x : K) :
    MvPolynomial.eval ![y, x] (planeQuadratic a) =
      a 0 * (y ^ 2 + (normalizedQuadraticTrace a).eval x * y +
        (normalizedQuadraticConstant a).eval x) := by
  have h := congrArg (bivariateEval x y) (bivariateEquiv_planeQuadratic_normalized a ha)
  rw [bivariateEquiv_eval] at h
  simpa [bivariateEval] using h

lemma planeQuadratic_root_iff_normalized (a : Fin 6 → K) (ha : a 0 ≠ 0) (y x : K) :
    MvPolynomial.eval ![y, x] (planeQuadratic a) = 0 ↔
      y ^ 2 + (normalizedQuadraticTrace a).eval x * y +
        (normalizedQuadraticConstant a).eval x = 0 := by
  rw [eval_planeQuadratic_normalized a ha, mul_eq_zero, or_iff_right ha]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticSixthDegree.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

lemma degree_quadraticSixthLinear (b c : K[X]) (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 2) :
    (quadraticSixthLinear b c).natDegree ≤ 5 := by
  have hb2 : (b ^ 2).natDegree ≤ 2 := by simpa using natDegree_pow_le_of_le 2 hb
  have hc3 : ((3 : K[X]) * c).natDegree ≤ 2 := by
    simpa only [C_ofNat] using (natDegree_C_mul_le (3 : K) c).trans hc
  have hbc : (b ^ 2 - c).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le hb2 hc)
  have hbc3 : (b ^ 2 - 3 * c).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le hb2 hc3)
  have hneg : (-b).natDegree ≤ 1 := by simpa only [natDegree_neg] using hb
  have hprod : (-b * (b ^ 2 - c)).natDegree ≤ 3 :=
    natDegree_mul_le.trans (Nat.add_le_add hneg hbc)
  exact natDegree_mul_le.trans (Nat.add_le_add hprod hbc3)

lemma degree_quadraticSixthConstant (b c : K[X]) (hb : b.natDegree ≤ 1)
    (hc : c.natDegree ≤ 2) : (quadraticSixthConstant b c).natDegree ≤ 6 := by
  have hb2 : (b ^ 2).natDegree ≤ 2 := by simpa using natDegree_pow_le_of_le 2 hb
  have hb4 : (b ^ 4).natDegree ≤ 4 := by simpa using natDegree_pow_le_of_le 4 hb
  have hc2 : (c ^ 2).natDegree ≤ 4 := by simpa using natDegree_pow_le_of_le 2 hc
  have hc3 : (c ^ 3).natDegree ≤ 6 := by simpa using natDegree_pow_le_of_le 3 hc
  have hleft : (-b ^ 4 * c).natDegree ≤ 6 :=
    natDegree_mul_le.trans (Nat.add_le_add (by simpa only [natDegree_neg] using hb4) hc)
  have hmid0 : ((3 : K[X]) * b ^ 2).natDegree ≤ 2 := by
    simpa only [C_ofNat] using (natDegree_C_mul_le (3 : K) (b ^ 2)).trans hb2
  have hmid : (3 * b ^ 2 * c ^ 2).natDegree ≤ 6 :=
    natDegree_mul_le.trans (Nat.add_le_add hmid0 hc2)
  exact (natDegree_sub_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le hleft hmid)) hc3)

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticSixthZero.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

lemma not_irreducible_scaled_quadratic (b : K[X]) (k : K) :
    ¬ Irreducible (X ^ 2 + C b * X + C (C k * b ^ 2) : K[X][X]) := by
  let p : K[X] := X ^ 2 + X + C k
  have hcoeff : p.coeff 2 ≠ 0 := by norm_num [p, coeff_add, coeff_X]
  have hdegree : p.degree ≠ 0 := by
    have h := le_natDegree_of_ne_zero hcoeff
    exact (natDegree_pos_iff_degree_pos.mp (by omega : 0 < p.natDegree)).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdegree
  have hr' : r ^ 2 + r + k = 0 := by simpa [p, Polynomial.IsRoot] using hr
  have hk : k = -r - r ^ 2 := by linear_combination hr'
  let L : K[X][X] := X - C (C r * b)
  let M : K[X][X] := X - C (C (-1 - r) * b)
  have hfactor : (X ^ 2 + C b * X + C (C k * b ^ 2) : K[X][X]) = L * M := by
    rw [hk]
    simp only [L, M, map_sub, map_neg, map_mul, map_pow, map_one]
    ring
  intro h
  rcases h.isUnit_or_isUnit hfactor with hL | hM
  · exact not_isUnit_of_natDegree_pos L (by simp only [L, natDegree_X_sub_C]; decide) hL
  · exact not_isUnit_of_natDegree_pos M (by simp only [M, natDegree_X_sub_C]; decide) hM

theorem quadraticSixthLinear_ne_zero_of_irreducible [CharZero K] (b c : K[X])
    (hP : Irreducible (X ^ 2 + C b * X + C c : K[X][X]))
    (hb : b ≠ 0) : quadraticSixthLinear b c ≠ 0 := by
  intro hzero
  rcases (quadraticSixthLinear_eq_zero_iff b c).mp hzero with h | h | h
  · exact hb h
  · apply not_irreducible_scaled_quadratic b 1
    simpa only [map_one, one_mul, ← h] using hP
  · have hinv : C ((1 : K) / 3) * (3 : K[X]) = 1 := by
      rw [← C_ofNat 3, ← map_mul]
      norm_num
    have hc : c = C ((1 : K) / 3) * b ^ 2 := by
      calc
        c = (C ((1 : K) / 3) * 3) * c := by rw [hinv, one_mul]
        _ = C ((1 : K) / 3) * b ^ 2 := by rw [h]; ring
    apply not_irreducible_scaled_quadratic b ((1 : K) / 3)
    rwa [hc] at hP

theorem quadraticSixthLinear_zero_forces_zero_trace [CharZero K] (b c : K[X])
    (hP : Irreducible (X ^ 2 + C b * X + C c : K[X][X]))
    (hzero : quadraticSixthLinear b c = 0) : b = 0 := by
  by_contra hb
  exact quadraticSixthLinear_ne_zero_of_irreducible b c hP hb hzero

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticSixthDivisor.lean` -/

namespace Geometry

open _root_.Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

lemma natDegree_monic_quadratic (b c : R) : (X ^ 2 + C b * X + C c : R[X]).natDegree = 2 := by
  rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have h := natDegree_C_mul_le b (X : R[X])
    simp only [natDegree_X] at h
    simpa only [natDegree_X_pow] using h.trans_lt (by decide : 1 < 2)

theorem quadratic_dvd_sixth_sub_constant (b c H : R)
    (hdiv : X ^ 2 + C b * X + C c ∣ X ^ 6 - C H) :
    quadraticSixthLinear b c = 0 ∧ quadraticSixthConstant b c = H := by
  let A := quadraticSixthLinear b c
  let D := quadraticSixthConstant b c
  have hrem := quadratic_dvd_sixth_sub_remainder b c
  have hsub := dvd_sub hdiv hrem
  have hidentity : (X ^ 6 - C H : R[X]) - (X ^ 6 - (C A * X + C D)) =
      C A * X + C (D - H) := by rw [map_sub]; ring
  change X ^ 2 + C b * X + C c ∣ (X ^ 6 - C H) - (X ^ 6 - (C A * X + C D)) at hsub
  rw [hidentity] at hsub
  have hdegree : (C A * X + C (D - H) : R[X]).natDegree ≤ 1 := by
    rw [natDegree_add_C]
    simpa only [natDegree_X] using natDegree_C_mul_le A (X : R[X])
  have hzero : (C A * X + C (D - H) : R[X]) = 0 :=
    eq_zero_of_dvd_of_natDegree_lt hsub (by rw [natDegree_monic_quadratic]; omega)
  have hA := congrArg (fun p : R[X] => p.coeff 1) hzero
  have hD := congrArg (fun p : R[X] => p.coeff 0) hzero
  norm_num [coeff_add, coeff_C_mul_X] at hA hD
  exact ⟨hA, sub_eq_zero.mp hD⟩

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem irreducible_quadratic_sixth_divisor (b c H : K[X])
    (hP : Irreducible (X ^ 2 + C b * X + C c : K[X][X]))
    (hdiv : X ^ 2 + C b * X + C c ∣ X ^ 6 - C H) :
    b = 0 ∧ H = (-c) ^ 3 := by
  obtain ⟨hA, hH⟩ := quadratic_dvd_sixth_sub_constant b c H hdiv
  have hb := quadraticSixthLinear_zero_forces_zero_trace b c hP hA
  refine ⟨hb, ?_⟩
  rw [hb, quadraticSixthConstant_zero] at hH
  calc
    H = -c ^ 3 := hH.symm
    _ = (-c) ^ 3 := by ring

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SmallZeroTraceFactorBound.lean` -/

namespace Counting

open Erdos477.Geometry
open _root_.Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_small_zero_trace_factor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℤ, c ∉ PowerValues 6 →
      ∀ g : K[X], g.natDegree ≤ 2 → ∀ Q : MvPolynomial (Fin 2) K,
      Irreducible Q → Q.totalDegree ≤ 2 → Q ∣ zeroTraceEquation (c : K) g →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z) →
      (∀ z ∈ S, (z 1 : K) ^ 2 = g.eval (z 2 : K)) →
      (∀ z ∈ S, MvPolynomial.eval ![(z 0 : K), (z 2 : K)] Q = 0) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ M * B ^ ((1 : ℝ) / 3 + ε) := by
  obtain ⟨V, hV, hvertical⟩ := exists_polynomial_vertical_fiber_bound (K := K) 2 ε hε
  obtain ⟨L, hL, hlinear⟩ := exists_linear_square_cylinder_bound (K := K) ε hε
  obtain ⟨T, hT, hsquare⟩ := exists_square_cylinder_bound (K := K) ε hε
  refine ⟨V + L + T, by positivity, ?_⟩
  intro c hc g hg Q hQ hdegree hdiv B hB S hS hy hroot hheight
  have hpower : 0 ≤ B ^ ((1 : ℝ) / 3 + ε) := Real.rpow_nonneg (by linarith) _
  let a : Fin 6 → K := fun i => Q.coeff (quadraticExponent i)
  have hQa : Q = planeQuadratic a := eq_planeQuadratic_of_totalDegree_le Q hdegree
  rw [hQa] at hQ hdiv hroot
  have hdiv' := map_dvd (bivariateEquiv K) hdiv
  rw [bivariateEquiv_zeroTraceEquation] at hdiv'
  by_cases ha : a 0 = 0
  · rw [bivariateEquiv_planeQuadratic_linear a ha] at hdiv'
    have hlin (z) (hz : z ∈ S) :
        (planeLinearCoefficient a).eval (z 2 : K) * (z 0 : K) +
          (planeConstantCoefficient a).eval (z 2 : K) = 0 := by
      simpa only [eval_planeQuadratic_linear a ha] using hroot z hz
    by_cases hd : planeLinearCoefficient a = 0
    · have hn := planeConstantCoefficient_ne_zero a ha hd hQ.ne_zero
      have hcount := hvertical c (planeConstantCoefficient a) hn
        (degree_planeConstantCoefficient a) B hB S hS (by
          intro z hz
          simpa only [hd, eval_zero, zero_mul, zero_add] using hlin z hz) hheight
      have hp : B ^ ((1 : ℝ) / 6 + ε) ≤ B ^ ((1 : ℝ) / 3 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hB (by linarith)
      have hcount' := hcount.trans (mul_le_mul_of_nonneg_left hp hV.le)
      exact hcount'.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)
    · have hcount := hlinear c hc g (-planeConstantCoefficient a) (planeLinearCoefficient a)
        hg (degree_planeLinearCoefficient a) hd
        (by simpa only [map_neg, sub_neg_eq_add] using hdiv')
        B hB S hS hy (by
          intro z hz
          rw [eval_neg]
          linear_combination -(hlin z hz)) hheight
      exact hcount.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)
  · let b := normalizedQuadraticTrace a
    let q := normalizedQuadraticConstant a
    have hirr : Irreducible (X ^ 2 + C b * X + C q) :=
      irreducible_normalized_planeQuadratic a ha hQ
    rw [bivariateEquiv_planeQuadratic_normalized a ha] at hdiv'
    have hmono : X ^ 2 + C b * X + C q ∣ X ^ 6 - C (X ^ 6 + C (c : K) - g ^ 3) :=
      (dvd_mul_left _ _).trans hdiv'
    obtain ⟨hb, hrelation⟩ := irreducible_quadratic_sixth_divisor b q
      (X ^ 6 + C (c : K) - g ^ 3) hirr hmono
    have hcount := hsquare c hc (-q) g (by
      simpa only [natDegree_neg] using degree_normalizedQuadraticConstant a) hg (by
        linear_combination -hrelation) B hB S hS (by
          intro z hz
          refine ⟨?_, hy z hz⟩
          have hquad := (planeQuadratic_root_iff_normalized a ha (z 0 : K) (z 2 : K)).mp
            (hroot z hz)
          change (z 0 : K) ^ 2 + b.eval (z 2 : K) * (z 0 : K) + q.eval (z 2 : K) = 0 at hquad
          rw [hb, eval_zero, zero_mul, add_zero] at hquad
          rw [eval_neg]
          linear_combination hquad) hheight
    exact hcount.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/FirstThirdCurveBound.lean` -/

namespace Counting

variable {K : Type*} [Field K] [CharZero K]

theorem exists_first_third_curve_bound (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, ∀ B : ℝ, 1 ≤ B →
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → 3 ≤ P.totalDegree →
      P.totalDegree ≤ N → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z) →
      (∀ z ∈ S, MvPolynomial.eval ![(z 0 : K), (z 2 : K)] P = 0) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_high_degree_cylinder_bound (K := K) N ε hε
  refine ⟨C, hC, ?_⟩
  intro c B hB P hP hdegree hN S hS hroot hheight
  have h := hbound c B hB P hP hdegree hN (S.image swapPositiveCoordinates) (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    change 0 ≤ z 1 ∧ z 1 ^ 6 + z 0 ^ 6 - z 2 ^ 6 = c
    exact ⟨(hS z hz).2.1, by rw [add_comm]; exact (hS z hz).2.2.2⟩) (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact hroot z hz) (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact height_swapPositiveCoordinates z B (hheight z hz))
  rwa [Finset.card_image_of_injective _ swapPositiveCoordinates_injective] at h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/ZeroTraceCylinderBound.lean` -/

namespace Counting

open Erdos477.Geometry
open scoped _root_.Polynomial BigOperators

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_zero_trace_cylinder_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ∉ PowerValues 6 →
      ∀ g : K[X], g.natDegree ≤ 2 → ∀ B : ℝ, 1 ≤ B →
      ∀ S : Finset (Fin 3 → ℤ), (∀ z ∈ S, IntegerDiagonalPoint c z) →
      (∀ z ∈ S, (z 1 : K) ^ 2 = g.eval (z 2 : K)) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  classical
  obtain ⟨L, hL, hsmall⟩ := exists_small_zero_trace_factor_bound (K := K) ε hε
  obtain ⟨M, hM, hlarge⟩ := exists_first_third_curve_bound (K := K) 6 ε hε
  refine ⟨6 * (L + M), by positivity, ?_⟩
  intro c hc g hg B hB S hS hy hheight
  have hR := zeroTraceEquation_ne_zero (c : K) g
  have hdegree := totalDegree_zeroTraceEquation (c : K) g hg
  obtain ⟨F, hF, _, _, hFcard, hcover⟩ := exists_distinct_factor_cover _ hR
  let U := fun Q : MvPolynomial (Fin 2) K =>
    S.filter (fun z => MvPolynomial.eval ![(z 0 : K), (z 2 : K)] Q = 0)
  have heach (Q) (hQF : Q ∈ F) :
      ((U Q).card : ℝ) ≤ (L + M) * B ^ ((1 : ℝ) / 3 + ε) := by
    have hQ := (hF Q hQF).1
    have hdiv := (hF Q hQF).2
    have hsub : U Q ⊆ S := Finset.filter_subset _ _
    have hpower : 0 ≤ B ^ ((1 : ℝ) / 3 + ε) := Real.rpow_nonneg (by linarith) _
    by_cases hlow : Q.totalDegree ≤ 2
    · have h := hsmall c hc g hg Q hQ hlow hdiv B hB (U Q)
        (fun z hz => hS z (hsub hz)) (fun z hz => hy z (hsub hz))
        (fun _ hz => (Finset.mem_filter.mp hz).2) (fun z hz => hheight z (hsub hz))
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)
    · have hQdegree := (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdiv hR).trans hdegree
      have h := hlarge c B hB Q hQ (by omega) hQdegree (U Q)
        (fun z hz => hS z (hsub hz)) (fun _ hz => (Finset.mem_filter.mp hz).2)
        (fun z hz => hheight z (hsub hz))
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)
  have hsub : S ⊆ F.biUnion U := by
    intro z hz
    have heq : (z 0 : K) ^ 6 + (z 1 : K) ^ 6 - (z 2 : K) ^ 6 = (c : K) := by
      exact_mod_cast (hS z hz).2.2.2
    obtain ⟨Q, hQF, hzero⟩ := hcover ![(z 0 : K), (z 2 : K)]
      (eval_zeroTraceEquation (c : K) _ _ _ g (hy z hz) heq)
    exact Finset.mem_biUnion.mpr ⟨Q, hQF, Finset.mem_filter.mpr ⟨hz, hzero⟩⟩
  have hnat : S.card ≤ ∑ Q ∈ F, (U Q).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : (S.card : ℝ) ≤ ∑ Q ∈ F, ((U Q).card : ℝ) := by exact_mod_cast hnat
  have hFd : (F.card : ℝ) ≤ 6 := by exact_mod_cast hFcard.trans hdegree
  calc
    _ ≤ ∑ Q ∈ F, ((U Q).card : ℝ) := hreal
    _ ≤ ∑ _Q ∈ F, (L + M) * B ^ ((1 : ℝ) / 3 + ε) := Finset.sum_le_sum heach
    _ = (F.card : ℝ) * ((L + M) * B ^ ((1 : ℝ) / 3 + ε)) := by simp
    _ ≤ 6 * ((L + M) * B ^ ((1 : ℝ) / 3 + ε)) :=
      mul_le_mul_of_nonneg_right hFd (by positivity)
    _ = _ := by ring

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/QuadraticProjectionEquation.lean` -/

namespace Geometry

open _root_.Polynomial

variable {K : Type*} [Field K]

noncomputable def quadraticProjectionNumerator (k : K) (b c : K[X]) :
    MvPolynomial (Fin 2) K :=
  secondPolynomial (X ^ 6 + C k - quadraticSixthConstant b c) - MvPolynomial.X 0 ^ 6

noncomputable def quadraticProjectionDenominator (b c : K[X]) :
    MvPolynomial (Fin 2) K := secondPolynomial (quadraticSixthLinear b c)

noncomputable def quadraticProjectionEquation (k : K) (b c : K[X]) :
    MvPolynomial (Fin 2) K :=
  let N := quadraticProjectionNumerator k b c
  let D := quadraticProjectionDenominator b c
  N ^ 2 + secondPolynomial b * N * D + secondPolynomial c * D ^ 2

lemma quadraticProjectionEquation_ne_zero (k : K) (b c : K[X]) :
    quadraticProjectionEquation k b c ≠ 0 := by
  let H := X ^ 6 + C k - quadraticSixthConstant b c
  let A := quadraticSixthLinear b c
  have heq : bivariateEquiv K (quadraticProjectionEquation k b c) =
      X ^ 12 + C (-2 * H - b * A) * X ^ 6 + C (H ^ 2 + b * H * A + c * A ^ 2) := by
    simp only [quadraticProjectionEquation, quadraticProjectionNumerator,
      quadraticProjectionDenominator, map_add, map_mul, map_pow, map_sub,
      bivariateEquiv_secondPolynomial, bivariateEquiv_X_zero]
    dsimp only [H, A]
    simp only [map_add, map_neg, map_sub, map_pow, map_ofNat]
    ring
  intro h
  have hc := congrArg (fun p : K[X][X] => p.coeff 12) heq
  rw [h, map_zero] at hc
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at hc
  norm_num at hc

lemma totalDegree_quadraticProjectionNumerator (k : K) (b c : K[X])
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 2) :
    (quadraticProjectionNumerator k b c).totalDegree ≤ 6 := by
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le _ (by simp)
  apply (totalDegree_secondPolynomial _).trans
  apply (natDegree_sub_le _ _).trans
  exact max_le (by simp) (degree_quadraticSixthConstant b c hb hc)

lemma totalDegree_quadraticProjectionDenominator (b c : K[X])
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 2) :
    (quadraticProjectionDenominator b c).totalDegree ≤ 5 :=
  (totalDegree_secondPolynomial _).trans (degree_quadraticSixthLinear b c hb hc)

lemma totalDegree_quadraticProjectionEquation (k : K) (b c : K[X])
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 2) :
    (quadraticProjectionEquation k b c).totalDegree ≤ 12 := by
  have hN := totalDegree_quadraticProjectionNumerator k b c hb hc
  have hD := totalDegree_quadraticProjectionDenominator b c hb hc
  have hB := (totalDegree_secondPolynomial b).trans hb
  have hC := (totalDegree_secondPolynomial c).trans hc
  have hN2 := (MvPolynomial.totalDegree_pow (quadraticProjectionNumerator k b c) 2).trans
    (Nat.mul_le_mul_left 2 hN)
  have hD2 := (MvPolynomial.totalDegree_pow (quadraticProjectionDenominator b c) 2).trans
    (Nat.mul_le_mul_left 2 hD)
  unfold quadraticProjectionEquation
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le hN2 ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hB hN)) hD))
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hC hD2)

lemma quadraticProjectionEquation_dvd_certificate (k : K) (b c : K[X]) :
    quadraticProjectionEquation k b c ∣ sexticRationalCertificate 0 k
      (quadraticProjectionNumerator k b c) (quadraticProjectionDenominator b c) := by
  refine ⟨quadraticSixthHomogeneousQuotient (secondPolynomial b) (secondPolynomial c)
    (quadraticProjectionNumerator k b c) (quadraticProjectionDenominator b c), ?_⟩
  have h := quadratic_remainder_certificate (secondPolynomial b) (secondPolynomial c)
    (quadraticProjectionNumerator k b c) (quadraticProjectionDenominator b c)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.C k)
    (secondPolynomial_quadraticSixthLinear b c) (by
      simp only [quadraticProjectionNumerator, map_sub, map_add, map_pow,
        secondPolynomial_X, secondPolynomial_C, secondPolynomial_quadraticSixthConstant]
      ring)
  simpa only [sexticRationalCertificate, map_zero, zero_mul, sub_zero,
    quadraticProjectionEquation] using h

lemma eval_quadraticProjection_inverse (k t x y : K) (b c : K[X])
    (hquad : y ^ 2 + b.eval x * y + c.eval x = 0)
    (hsextic : t ^ 6 + y ^ 6 - x ^ 6 = k) :
    MvPolynomial.eval ![t, x] (quadraticProjectionNumerator k b c) =
      y * MvPolynomial.eval ![t, x] (quadraticProjectionDenominator b c) := by
  have h := sixth_eq_quadratic_remainder (b.eval x) (c.eval x) y hquad
  simp only [quadraticProjectionNumerator, quadraticProjectionDenominator, map_sub,
    eval_secondPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero, map_pow,
    MvPolynomial.eval_X, eval_add, eval_pow, eval_X, eval_C]
  have hA : (quadraticSixthLinear b c).eval x = quadraticSixthLinear (b.eval x) (c.eval x) := by
    simp only [quadraticSixthLinear, eval_mul, eval_neg, eval_sub, eval_pow, eval_ofNat]
  have hD : (quadraticSixthConstant b c).eval x =
      quadraticSixthConstant (b.eval x) (c.eval x) := by
    simp only [quadraticSixthConstant, eval_mul, eval_add, eval_neg, eval_sub, eval_pow,
      eval_ofNat]
  rw [hA, hD]
  linear_combination h - hsextic

lemma eval_quadraticProjectionEquation (k t x y : K) (b c : K[X])
    (hquad : y ^ 2 + b.eval x * y + c.eval x = 0)
    (hsextic : t ^ 6 + y ^ 6 - x ^ 6 = k) :
    MvPolynomial.eval ![t, x] (quadraticProjectionEquation k b c) = 0 := by
  have hN := eval_quadraticProjection_inverse k t x y b c hquad hsextic
  simp only [quadraticProjectionEquation, map_add, map_mul, map_pow,
    eval_secondPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero, hN]
  linear_combination
    (MvPolynomial.eval ![t, x] (quadraticProjectionDenominator b c)) ^ 2 * hquad

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SwappedCertificateBound.lean` -/

namespace Counting

open Erdos477.Geometry

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_swapped_certificate_bound (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ∉ PowerValues 6 →
      ∀ G N D : MvPolynomial (Fin 2) K, G ≠ 0 → G.totalDegree ≤ d →
      G ∣ sexticRationalCertificate 0 (c : K) N D →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z ∧ 1 ≤ z 1) →
      (∀ z ∈ S, MvPolynomial.eval ![(z 0 : K), (z 2 : K)] G = 0) →
      (∀ z ∈ S, MvPolynomial.eval ![(z 0 : K), (z 2 : K)] D ≠ 0) →
      (∀ z ∈ S, MvPolynomial.eval ![(z 0 : K), (z 2 : K)] N =
        (z 1 : K) * MvPolynomial.eval ![(z 0 : K), (z 2 : K)] D) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_certificate_point_bound (K := K) d ε hε
  refine ⟨C, hC, ?_⟩
  intro c hc G N D hG hdegree hdiv B hB S hS hroot hden hinverse hheight
  have hproj (z : Fin 3 → ℤ) :
      projectedFieldPoint (K := K) 0 (swapPositiveCoordinates z) = ![(z 0 : K), (z 2 : K)] := by
    funext i
    fin_cases i <;> simp [projectedFieldPoint, projectedIntegerPoint, swapPositiveCoordinates]
  have h := hbound c hc 0 (by decide) G N D hG hdegree (by simpa using hdiv)
    B hB (S.image swapPositiveCoordinates) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact (hS z hz).1.swap (hS z hz).2) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      rw [hproj]
      exact hroot z hz) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      rw [hproj]
      exact hden z hz) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      rw [hproj]
      exact hinverse z hz) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact height_swapPositiveCoordinates z B (hheight z hz))
  rwa [Finset.card_image_of_injective _ swapPositiveCoordinates_injective] at h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/QuadraticTraceBound.lean` -/

namespace Counting

open Erdos477.Geometry
open scoped _root_.Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_quadratic_trace_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ∉ PowerValues 6 →
      ∀ b q : K[X], b.natDegree ≤ 1 → q.natDegree ≤ 2 → quadraticSixthLinear b q ≠ 0 →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z ∧ 1 ≤ z 1) →
      (∀ z ∈ S, (z 1 : K) ^ 2 + b.eval (z 2 : K) * (z 1 : K) + q.eval (z 2 : K) = 0) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  classical
  obtain ⟨L, hL, hgood⟩ := exists_swapped_certificate_bound (K := K) 12 ε hε
  obtain ⟨M, hM, hbad⟩ := exists_polynomial_vertical_fiber_bound (K := K) 5 ε hε
  refine ⟨M + L, by positivity, ?_⟩
  intro c hc b q hb hq hA B hB S hS hquad hheight
  let A := quadraticSixthLinear b q
  let T := S.filter (fun z => A.eval (z 2 : K) = 0)
  let U := S.filter (fun z => A.eval (z 2 : K) ≠ 0)
  have hTsub : T ⊆ S := Finset.filter_subset _ _
  have hUsub : U ⊆ S := Finset.filter_subset _ _
  have hT := hbad c A hA (degree_quadraticSixthLinear b q hb hq) B hB T
    (fun z hz => (hS z (hTsub hz)).1) (fun _ hz => (Finset.mem_filter.mp hz).2)
    (fun z hz => hheight z (hTsub hz))
  have hsextic (z) (hz : z ∈ S) :
      (z 0 : K) ^ 6 + (z 1 : K) ^ 6 - (z 2 : K) ^ 6 = (c : K) := by
    exact_mod_cast (hS z hz).1.2.2.2
  have hU := hgood c hc (quadraticProjectionEquation (c : K) b q)
    (quadraticProjectionNumerator (c : K) b q) (quadraticProjectionDenominator b q)
    (quadraticProjectionEquation_ne_zero _ _ _)
    (totalDegree_quadraticProjectionEquation _ _ _ hb hq)
    (quadraticProjectionEquation_dvd_certificate _ _ _) B hB U
    (fun z hz => hS z (hUsub hz)) (by
      intro z hz
      exact eval_quadraticProjectionEquation _ _ _ _ _ _ (hquad z (hUsub hz))
        (hsextic z (hUsub hz))) (by
      intro z hz
      simpa only [quadraticProjectionDenominator, eval_secondPolynomial,
        Matrix.cons_val_one, Matrix.cons_val_zero] using (Finset.mem_filter.mp hz).2) (by
      intro z hz
      exact eval_quadraticProjection_inverse _ _ _ _ _ _ (hquad z (hUsub hz))
        (hsextic z (hUsub hz))) (fun z hz => hheight z (hUsub hz))
  have hcard : (T.card : ℝ) + U.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S)
      (fun z => A.eval (z 2 : K) = 0)
  have hp : B ^ ((1 : ℝ) / 6 + ε) ≤ B ^ ((1 : ℝ) / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hp hM.le)
  nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/RationalCylinderBound.lean` -/

namespace Counting

open Erdos477.Geometry
open scoped _root_.Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_rational_cylinder_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ∉ PowerValues 6 →
      ∀ n d : K[X], n.natDegree ≤ 2 → d.natDegree ≤ 1 → d ≠ 0 →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z ∧ 1 ≤ z 1) →
      (∀ z ∈ S, n.eval (z 2 : K) = (z 1 : K) * d.eval (z 2 : K)) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ C * B ^ ((1 : ℝ) / 3 + ε) := by
  classical
  obtain ⟨L, hL, hgood⟩ := exists_swapped_certificate_bound (K := K) 12 ε hε
  obtain ⟨M, hM, hbad⟩ := exists_polynomial_vertical_fiber_bound (K := K) 1 ε hε
  refine ⟨M + L, by positivity, ?_⟩
  intro c hc n d hn hd hd0 B hB S hS hinverse hheight
  let T := S.filter (fun z => d.eval (z 2 : K) = 0)
  let U := S.filter (fun z => d.eval (z 2 : K) ≠ 0)
  have hTsub : T ⊆ S := Finset.filter_subset _ _
  have hUsub : U ⊆ S := Finset.filter_subset _ _
  have hT := hbad c d hd0 hd B hB T
    (fun z hz => (hS z (hTsub hz)).1) (fun _ hz => (Finset.mem_filter.mp hz).2)
    (fun z hz => hheight z (hTsub hz))
  have hU := hgood c hc (rationalGraphEquation (c : K) n d)
    (secondPolynomial n) (secondPolynomial d) (rationalGraphEquation_ne_zero _ _ _ hd0)
    (totalDegree_rationalGraphEquation _ _ _ hn hd) dvd_rfl B hB U
    (fun z hz => hS z (hUsub hz)) (by
      intro z hz
      apply eval_rationalGraphEquation (c : K) (z 0 : K) (z 2 : K) (z 1 : K) n d
        (hinverse z (hUsub hz))
      exact_mod_cast (hS z (hUsub hz)).1.2.2.2) (by
      intro z hz
      simpa only [eval_secondPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (Finset.mem_filter.mp hz).2) (by
      intro z hz
      simpa only [eval_secondPolynomial, Matrix.cons_val_one, Matrix.cons_val_zero] using
        hinverse z (hUsub hz)) (fun z hz => hheight z (hUsub hz))
  have hcard : (T.card : ℝ) + U.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S)
      (fun z => d.eval (z 2 : K) = 0)
  have hp : B ^ ((1 : ℝ) / 6 + ε) ≤ B ^ ((1 : ℝ) / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hp hM.le)
  nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/LowCylinderBound.lean` -/

namespace Counting

open Erdos477.Geometry
open _root_.Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_low_cylinder_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℤ, c ∉ PowerValues 6 →
      ∀ P : MvPolynomial (Fin 2) K, Irreducible P → P.totalDegree ≤ 2 →
      ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z ∧ 1 ≤ z 1) →
      (∀ z ∈ S, MvPolynomial.eval ![(z 1 : K), (z 2 : K)] P = 0) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ M * B ^ ((1 : ℝ) / 3 + ε) := by
  obtain ⟨V, hV, hvertical⟩ := exists_polynomial_vertical_fiber_bound (K := K) 2 ε hε
  obtain ⟨R, hR, hrational⟩ := exists_rational_cylinder_bound (K := K) ε hε
  obtain ⟨T, hT, htrace⟩ := exists_quadratic_trace_bound (K := K) ε hε
  obtain ⟨Z, hZ, hzero⟩ := exists_zero_trace_cylinder_bound (K := K) ε hε
  refine ⟨V + R + T + Z, by positivity, ?_⟩
  intro c hc P hP hdegree B hB S hS hroot hheight
  have hpower : 0 ≤ B ^ ((1 : ℝ) / 3 + ε) := Real.rpow_nonneg (by linarith) _
  let a : Fin 6 → K := fun i => P.coeff (quadraticExponent i)
  have hPa : P = planeQuadratic a := eq_planeQuadratic_of_totalDegree_le P hdegree
  rw [hPa] at hP hroot
  by_cases ha : a 0 = 0
  · have hlin (z) (hz : z ∈ S) :
        (planeLinearCoefficient a).eval (z 2 : K) * (z 1 : K) +
          (planeConstantCoefficient a).eval (z 2 : K) = 0 := by
      simpa only [eval_planeQuadratic_linear a ha] using hroot z hz
    by_cases hd : planeLinearCoefficient a = 0
    · have hn := planeConstantCoefficient_ne_zero a ha hd hP.ne_zero
      have hcount := hvertical c (planeConstantCoefficient a) hn
        (degree_planeConstantCoefficient a) B hB S (fun z hz => (hS z hz).1) (by
          intro z hz
          simpa only [hd, eval_zero, zero_mul, zero_add] using hlin z hz) hheight
      have hp : B ^ ((1 : ℝ) / 6 + ε) ≤ B ^ ((1 : ℝ) / 3 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hB (by linarith)
      have hcount' := hcount.trans (mul_le_mul_of_nonneg_left hp hV.le)
      exact hcount'.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)
    · have hcount := hrational c hc (-planeConstantCoefficient a) (planeLinearCoefficient a)
        (by simpa only [natDegree_neg] using degree_planeConstantCoefficient a)
        (degree_planeLinearCoefficient a) hd B hB S hS (by
          intro z hz
          rw [eval_neg]
          linear_combination -(hlin z hz)) hheight
      exact hcount.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)
  · let b := normalizedQuadraticTrace a
    let q := normalizedQuadraticConstant a
    have hb : b.natDegree ≤ 1 := degree_normalizedQuadraticTrace a
    have hq : q.natDegree ≤ 2 := degree_normalizedQuadraticConstant a
    have hquad (z) (hz : z ∈ S) :
        (z 1 : K) ^ 2 + b.eval (z 2 : K) * (z 1 : K) + q.eval (z 2 : K) = 0 :=
      (planeQuadratic_root_iff_normalized a ha (z 1 : K) (z 2 : K)).mp (hroot z hz)
    by_cases hA : quadraticSixthLinear b q = 0
    · have hirr : Irreducible (X ^ 2 + C b * X + C q) :=
        irreducible_normalized_planeQuadratic a ha hP
      have hb0 := quadraticSixthLinear_zero_forces_zero_trace b q hirr hA
      have hcount := hzero c hc (-q) (by simpa only [natDegree_neg] using hq) B hB S
        (fun z hz => (hS z hz).1) (by
          intro z hz
          have heq := hquad z hz
          rw [hb0, eval_zero, zero_mul, add_zero] at heq
          rw [eval_neg]
          linear_combination heq) hheight
      exact hcount.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)
    · have hcount := htrace c hc b q hb hq hA B hB S hS hquad hheight
      exact hcount.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/BinomialApproximation.lean` -/

namespace Counting

variable {R : Type*} [CommRing R] [BinomialRing R]

lemma binomialSeries_nat_mul (a : R) (n : ℕ) :
    PowerSeries.binomialSeries R ((n : R) * a) =
      (PowerSeries.binomialSeries R a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      PowerSeries.binomialSeries_add, ih, pow_succ]

lemma binomialSeries_sixth_root (a : R) (ha : 6 * a = 1) :
    (PowerSeries.binomialSeries R a) ^ 6 = 1 + PowerSeries.X := by
  rw [← binomialSeries_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [ha]
  simpa using PowerSeries.binomialSeries_nat (R := R) (A := R) 1

/-- Truncation of the sixth-root series; `a` will be the inverse of six. -/
noncomputable def rootApprox (a : R) (N : ℕ) : Polynomial R :=
  PowerSeries.trunc N (PowerSeries.binomialSeries R a)

omit [BinomialRing R] in
lemma X_pow_dvd_of_trunc_eq_zero (P : Polynomial R) (N : ℕ)
    (h : PowerSeries.trunc N (P : PowerSeries R) = 0) :
    Polynomial.X ^ N ∣ P := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  have hc := congrArg (fun Q : Polynomial R => Q.coeff i) h
  simpa only [PowerSeries.coeff_trunc, if_pos hi, Polynomial.coeff_coe,
    Polynomial.coeff_zero] using hc

/-- The truncated root solves the sixth-power equation modulo `X^N`. -/
theorem X_pow_dvd_rootApprox_error (a : R) (ha : 6 * a = 1) (N : ℕ) :
    Polynomial.X ^ N ∣ (rootApprox a N) ^ 6 - (1 + Polynomial.X) := by
  apply X_pow_dvd_of_trunc_eq_zero
  simp only [rootApprox, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X, PowerSeries.trunc_sub,
    PowerSeries.trunc_trunc_pow, binomialSeries_sixth_root a ha, sub_self]

/-- Substitution turns the formal approximation into a congruence modulo
`p^N` whenever its argument is divisible by `p`. -/
theorem pow_dvd_rootApprox_error (a : R) (ha : 6 * a = 1)
    (p z : R) (hz : p ∣ z) (N : ℕ) :
    p ^ N ∣ (rootApprox a N).eval z ^ 6 - (1 + z) := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_rootApprox_error a ha N
  have heval := congrArg (Polynomial.eval z) hQ
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul] at heval
  rw [heval]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hz N) _

/-- Every positive-order truncation has constant coefficient one. -/
lemma rootApprox_coeff_zero (a : R) {N : ℕ} (hN : 0 < N) :
    (rootApprox a N).coeff 0 = 1 := by
  simp only [rootApprox, PowerSeries.coeff_trunc, if_pos hN,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff]

lemma X_dvd_rootApprox_sub_one (a : R) {N : ℕ} (hN : 0 < N) :
    Polynomial.X ∣ rootApprox a N - 1 := by
  rw [Polynomial.X_dvd_iff]
  simp only [Polynomial.coeff_sub, rootApprox_coeff_zero a hN, Polynomial.coeff_one_zero,
    sub_self]

lemma dvd_rootApprox_sub_one (a : R) (p z : R) (hz : p ∣ z)
    {N : ℕ} (hN : 0 < N) : p ∣ (rootApprox a N).eval z - 1 := by
  obtain ⟨Q, hQ⟩ := X_dvd_rootApprox_sub_one a hN
  have heval := congrArg (Polynomial.eval z) hQ
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_mul] at heval
  rw [heval]
  exact dvd_mul_of_dvd_left hz _

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/LocalRoots.lean` -/

namespace Counting

variable {R : Type*} [CommRing R]

/-- The factor remaining after dividing a difference of sixth powers by the
difference of the bases. -/
def sixthQuotient (x y : R) : R :=
  x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5

lemma sixthQuotient_identity (x y : R) :
    (x - y) * sixthQuotient x y = x ^ 6 - y ^ 6 := by
  unfold sixthQuotient
  ring

lemma sixthQuotient_congr_one (p x y : R) (hx : p ∣ x - 1) (hy : p ∣ y - 1) :
    p ∣ sixthQuotient x y - 6 := by
  let I : Ideal R := Ideal.span {p}
  let φ := Ideal.Quotient.mk I
  have hx' : φ x = 1 := by
    have h : φ x = φ 1 := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hx)
    simpa only [map_one] using h
  have hy' : φ y = 1 := by
    have h : φ y = φ 1 := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)
    simpa only [map_one] using h
  have hz : φ (sixthQuotient x y - 6) = 0 := by
    simp only [sixthQuotient, map_sub, map_add, map_mul, map_pow, map_ofNat, hx', hy']
    norm_num
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

/-- Changing a unit by a multiple of a nonunit preserves invertibility in a
local ring. -/
lemma isUnit_of_congr_nonunit [IsLocalRing R] (p a b : R) (hp : ¬ IsUnit p)
    (hb : IsUnit b) (h : p ∣ a - b) : IsUnit a := by
  by_contra ha
  have hpI : p ∈ IsLocalRing.maximalIdeal R := hp
  have haI : a ∈ IsLocalRing.maximalIdeal R := ha
  have hdI : a - b ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.maximalIdeal R).mem_of_dvd h hpI
  have hbI : b ∈ IsLocalRing.maximalIdeal R := by
    simpa only [sub_sub_cancel] using (IsLocalRing.maximalIdeal R).sub_mem haI hdI
  exact hbI hb

lemma sixthQuotient_isUnit [IsLocalRing R] (p x y : R) (hp : ¬ IsUnit p)
    (h6 : IsUnit (6 : R)) (hx : p ∣ x - 1) (hy : p ∣ y - 1) :
    IsUnit (sixthQuotient x y) :=
  isUnit_of_congr_nonunit p _ 6 hp h6 (sixthQuotient_congr_one p x y hx hy)

lemma dvd_sub_of_dvd_sixth_sub [IsLocalRing R] (p x y : R) (hp : ¬ IsUnit p)
    (h6 : IsUnit (6 : R)) (hx : p ∣ x - 1) (hy : p ∣ y - 1) (N : ℕ)
    (hpow : p ^ N ∣ x ^ 6 - y ^ 6) : p ^ N ∣ x - y := by
  obtain ⟨u, hu⟩ := sixthQuotient_isUnit p x y hp h6 hx hy
  rw [← sixthQuotient_identity, ← hu] at hpow
  have hmul := dvd_mul_of_dvd_left hpow (↑u⁻¹ : R)
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hmul

/-- The truncated binomial series approximates the actual sixth root, not
just its sixth power, to any prescribed order in the local parameter. -/
theorem pow_dvd_rootApprox_sub_root [IsLocalRing R] [BinomialRing R]
    (a : R) (ha : 6 * a = 1) (p q z : R) (hp : ¬ IsUnit p)
    (hq : p ∣ q - 1) (hz : p ∣ z) (hroot : q ^ 6 = 1 + z) (N : ℕ) :
    p ^ N ∣ q - (rootApprox a N).eval z := by
  by_cases hN : 0 < N
  · have h6 : IsUnit (6 : R) := IsUnit.of_mul_eq_one a ha
    have hy := dvd_rootApprox_sub_one a p z hz hN
    have herr := pow_dvd_rootApprox_error a ha p z hz N
    apply dvd_sub_of_dvd_sixth_sub p q ((rootApprox a N).eval z) hp h6 hq hy N
    rw [hroot]
    simpa only [neg_sub] using (dvd_neg.mpr herr)
  · have hN0 : N = 0 := by omega
    simp only [hN0, pow_zero, one_dvd]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/LocalDeterminant.lean` -/

namespace Counting

variable {R : Type*} [CommRing R]

/-- The integral exponent furnished by a monomial threshold. -/
def localExponent (s m : ℕ) : ℕ := m * s - m * (m + 1) * (m + 2) / 6

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/LocalGraph.lean` -/

namespace Counting

variable {R : Type*} [CommRing R]

/-- Polynomial evaluation preserves coordinatewise congruences. -/
lemma dvd_eval_sub_eval {σ : Type*} (p : R) (F : MvPolynomial σ R)
    (x y : σ → R) (h : ∀ i, p ∣ x i - y i) :
    p ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  let I : Ideal R := Ideal.span {p}
  let φ := Ideal.Quotient.mk I
  have hxy : φ ∘ x = φ ∘ y := by
    funext i
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  change φ (MvPolynomial.eval₂ (RingHom.id R) x F) =
    φ (MvPolynomial.eval₂ (RingHom.id R) y F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left, hxy]

/-- A polynomial approximation to the coordinate `z` on the graph
`z^6 = G(x,y)`, near the unit `v`. -/
noncomputable def graphApprox [BinomialRing R] (a : R) (v : Rˣ)
    (G : MvPolynomial (Fin 2) R) (N : ℕ) : MvPolynomial (Fin 2) R :=
  MvPolynomial.C (v : R) * (rootApprox a N).eval₂ MvPolynomial.C
    (MvPolynomial.C ((v⁻¹ : Rˣ) : R) ^ 6 * G - 1)

lemma eval_graphApprox [BinomialRing R] (a : R) (v : Rˣ)
    (G : MvPolynomial (Fin 2) R) (N : ℕ) (x : Fin 2 → R) :
    MvPolynomial.eval x (graphApprox a v G N) =
      (v : R) * (rootApprox a N).eval
        (((v⁻¹ : Rˣ) : R) ^ 6 * MvPolynomial.eval x G - 1) := by
  unfold graphApprox
  rw [map_mul, MvPolynomial.eval_C, Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id R := by
    ext r
    simp
  simp only [hc, map_sub, map_mul, map_pow,
    MvPolynomial.eval_C, map_one, Polynomial.eval₂_id]

/-- The local graph approximation agrees to every finite order. The only
geometric hypothesis is the explicit graph equation, with a unit center. -/
theorem pow_dvd_sub_graphApprox [IsLocalRing R] [BinomialRing R]
    (a : R) (ha : 6 * a = 1) (p : R) (hp : ¬ IsUnit p)
    (v : Rˣ) (G : MvPolynomial (Fin 2) R) (x : Fin 2 → R) (z : R)
    (hz : p ∣ z - (v : R)) (hgraph : z ^ 6 = MvPolynomial.eval x G) (N : ℕ) :
    p ^ N ∣ z - MvPolynomial.eval x (graphApprox a v G N) := by
  let q : R := ((v⁻¹ : Rˣ) : R) * z
  let t : R := ((v⁻¹ : Rˣ) : R) ^ 6 * MvPolynomial.eval x G - 1
  have hq : p ∣ q - 1 := by
    have h := dvd_mul_of_dvd_right hz (((v⁻¹ : Rˣ) : R))
    simpa only [mul_sub, Units.inv_mul, q] using h
  have hroot : q ^ 6 = 1 + t := by
    dsimp only [q, t]
    rw [mul_pow, hgraph]
    ring
  have ht : p ∣ t := by
    have h := hq.trans (sub_one_dvd_pow_sub_one q 6)
    simpa only [hroot, add_sub_cancel_left] using h
  have h := pow_dvd_rootApprox_sub_root a ha p q t hp hq ht hroot N
  have hmul := dvd_mul_of_dvd_right h (v : R)
  rw [eval_graphApprox]
  simpa only [mul_sub, q, ← mul_assoc, Units.mul_inv, one_mul, t] using hmul

/-- Substitute the approximate graph coordinate in a polynomial in three
variables. -/
noncomputable def onGraphApprox [BinomialRing R] (a : R) (v : Rˣ)
    (G : MvPolynomial (Fin 2) R) (N : ℕ) (F : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂ MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1, graphApprox a v G N] F

lemma eval_onGraphApprox [BinomialRing R] (a : R) (v : Rˣ)
    (G : MvPolynomial (Fin 2) R) (N : ℕ) (F : MvPolynomial (Fin 3) R) (x y : R) :
    MvPolynomial.eval ![x, y] (onGraphApprox a v G N F) =
      MvPolynomial.eval ![x, y, MvPolynomial.eval ![x, y] (graphApprox a v G N)] F := by
  unfold onGraphApprox
  rw [← MvPolynomial.eval_assoc]
  have hcoords : MvPolynomial.eval ![x, y] ∘
      ![MvPolynomial.X 0, MvPolynomial.X 1, graphApprox a v G N] =
      ![x, y, MvPolynomial.eval ![x, y] (graphApprox a v G N)] := by
    funext i
    fin_cases i <;> simp
  rw [hcoords]

/-- The graph approximation also approximates every polynomial function on
the graph; its coefficients are uniform across the whole residue class. -/
theorem pow_dvd_eval_sub_onGraphApprox [IsLocalRing R] [BinomialRing R]
    (a : R) (ha : 6 * a = 1) (p : R) (hp : ¬ IsUnit p)
    (v : Rˣ) (G : MvPolynomial (Fin 2) R) (F : MvPolynomial (Fin 3) R)
    (x y z : R) (hz : p ∣ z - (v : R))
    (hgraph : z ^ 6 = MvPolynomial.eval ![x, y] G) (N : ℕ) :
    p ^ N ∣ MvPolynomial.eval ![x, y, z] F -
      MvPolynomial.eval ![x, y] (onGraphApprox a v G N F) := by
  rw [eval_onGraphApprox]
  apply dvd_eval_sub_eval
  intro i
  fin_cases i
  · simp
  · simp
  · simpa using pow_dvd_sub_graphApprox a ha p hp v G ![x, y] z hz hgraph N

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/LocalDiagonal.lean` -/

namespace Counting

variable {R : Type*} [CommRing R]

/-- Solve the diagonal equation for the sixth power of its last coordinate. -/
noncomputable def diagonalGraph (b : Fin 3 → Rˣ) (c : R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.C (((b 2)⁻¹ : Rˣ) : R) *
    (MvPolynomial.C c - MvPolynomial.C (b 0 : R) * MvPolynomial.X 0 ^ 6 -
      MvPolynomial.C (b 1 : R) * MvPolynomial.X 1 ^ 6)

lemma eval_diagonalGraph (b : Fin 3 → Rˣ) (c : R) (z : Fin 3 → R)
    (hz : ∑ i, (b i : R) * z i ^ 6 = c) :
    z 2 ^ 6 = MvPolynomial.eval ![z 0, z 1] (diagonalGraph b c) := by
  simp only [Fin.sum_univ_three] at hz
  have hlast : (b 2 : R) * z 2 ^ 6 =
      c - (b 0 : R) * z 0 ^ 6 - (b 1 : R) * z 1 ^ 6 := by
    linear_combination hz
  simp only [diagonalGraph, map_mul, map_sub, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← hlast, ← mul_assoc, Units.inv_mul, one_mul]

lemma diagonal_has_unit_coordinate [IsLocalRing R] (b : Fin 3 → Rˣ)
    (c : R) (hc : IsUnit c) (z : Fin 3 → R)
    (hz : ∑ i, (b i : R) * z i ^ 6 = c) : ∃ k, IsUnit (z k) := by
  by_contra h
  push Not at h
  have hsum : (∑ i, (b i : R) * z i ^ 6) ∈ IsLocalRing.maximalIdeal R := by
    apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_left
    exact Ideal.pow_mem_of_mem (IsLocalRing.maximalIdeal R) (h i) 6 (by decide)
  rw [hz] at hsum
  exact hsum hc

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/DiagonalExpansion.lean` -/

namespace Counting

variable {R : Type*} [CommRing R]

noncomputable def translateBivariate (x y : R) (F : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂ MvPolynomial.C
    ![MvPolynomial.C x + MvPolynomial.X 0, MvPolynomial.C y + MvPolynomial.X 1] F

lemma eval_translateBivariate (a b x y : R) (F : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval ![x, y] (translateBivariate a b F) =
      MvPolynomial.eval ![a + x, b + y] F := by
  unfold translateBivariate
  rw [← MvPolynomial.eval_assoc]
  have hcoords : MvPolynomial.eval ![x, y] ∘
      ![MvPolynomial.C a + MvPolynomial.X 0, MvPolynomial.C b + MvPolynomial.X 1] =
      ![a + x, b + y] := by
    funext k
    fin_cases k <;> simp
  rw [hcoords]

/-- One polynomial expansion works for every point of the residue class and
every polynomial evaluated on the surface. The two free variables are
coordinate differences from the center. -/
theorem exists_diagonal_chart_expansion [IsLocalRing R] [BinomialRing R]
    (a : R) (ha : 6 * a = 1) (p : R) (hp : ¬ IsUnit p)
    (b : Fin 3 → Rˣ) (c : R) (center : Fin 3 → R) (hc : IsUnit (center 2)) (N : ℕ) :
    ∃ H : MvPolynomial (Fin 3) R → MvPolynomial (Fin 2) R,
      ∀ z : Fin 3 → R, p ∣ z 2 - center 2 →
        (∑ k, (b k : R) * z k ^ 6 = c) → ∀ F,
        p ^ N ∣ MvPolynomial.eval z F -
          MvPolynomial.eval ![z 0 - center 0, z 1 - center 1] (H F) := by
  obtain ⟨v, hv⟩ := hc
  let H := fun F => translateBivariate (center 0) (center 1)
    (onGraphApprox a v (diagonalGraph b c) N F)
  refine ⟨H, ?_⟩
  intro z hres hz F
  have hres' : p ∣ z 2 - (v : R) := by rw [hv]; exact hres
  have h := pow_dvd_eval_sub_onGraphApprox a ha p hp v (diagonalGraph b c) F
    (z 0) (z 1) (z 2) hres' (eval_diagonalGraph b c z hz) N
  have hvec : ![z 0, z 1, z 2] = z := by
    funext k
    fin_cases k <;> rfl
  dsimp only [H]
  rw [eval_translateBivariate, add_sub_cancel, add_sub_cancel]
  simpa only [hvec] using h

/-- Choose a unit coordinate and an expansion for a diagonal surface point.
No local parametrization is assumed: it is constructed from the truncated
binomial series proved above. -/
theorem exists_diagonal_expansion [IsLocalRing R] [BinomialRing R]
    (a : R) (ha : 6 * a = 1) (p : R) (hp : ¬ IsUnit p)
    (b : Fin 3 → Rˣ) (c : R) (hc : IsUnit c) (center : Fin 3 → R)
    (hcenter : ∑ k, (b k : R) * center k ^ 6 = c) (N : ℕ) :
    ∃ (e : Equiv.Perm (Fin 3)) (H : MvPolynomial (Fin 3) R → MvPolynomial (Fin 2) R),
      ∀ z : Fin 3 → R, (∀ k, p ∣ z k - center k) →
        (∑ k, (b k : R) * z k ^ 6 = c) → ∀ F,
        p ^ N ∣ MvPolynomial.eval z F -
          MvPolynomial.eval ![z (e 0) - center (e 0), z (e 1) - center (e 1)] (H F) := by
  obtain ⟨k, hk⟩ := diagonal_has_unit_coordinate b c hc center hcenter
  let e : Equiv.Perm (Fin 3) := Equiv.swap 2 k
  have he : e 2 = k := Equiv.swap_apply_left 2 k
  have hunit : IsUnit ((center ∘ e) 2) := by
    simpa only [Function.comp_apply, he] using hk
  obtain ⟨H, hH⟩ := exists_diagonal_chart_expansion a ha p hp (b ∘ e) c
    (center ∘ e) hunit N
  refine ⟨e, (fun F => H (MvPolynomial.rename e.symm F)), ?_⟩
  intro z hres hz F
  have hz' : ∑ i, ((b ∘ e) i : R) * (z ∘ e) i ^ 6 = c :=
    (Equiv.sum_comp e (fun i => (b i : R) * z i ^ 6)).trans hz
  have h := hH (z ∘ e) (hres (e 2)) hz' (MvPolynomial.rename e.symm F)
  rw [MvPolynomial.eval_rename] at h
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    Function.comp_apply] using h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/ResidueMonomials.lean` -/

namespace Counting

variable {κ : Type*} [Fintype κ]

/-- Distinct residue classes supply separate copies of the two-variable
monomials. Their total possible deficit is the number of classes times the
deficit for one class. -/
lemma sum_labeled_deficit_le (S : Finset (κ × (ℕ × ℕ))) (m : ℕ) :
    ∑ e ∈ S, (m - (e.2.1 + e.2.2)) ≤ Fintype.card κ * monomialDeficit m := by
  classical
  let T : Finset (κ × (ℕ × ℕ)) := Finset.univ ×ˢ monomialsBelow m
  calc
    _ ≤ ∑ e ∈ S ∪ T, (m - (e.2.1 + e.2.2)) :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ e ∈ T, (m - (e.2.1 + e.2.2)) := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro e _ he
      have hge : m ≤ e.2.1 + e.2.2 := by
        simpa only [T, Finset.mem_product, Finset.mem_univ, true_and,
          mem_monomialsBelow, not_lt] using he
      exact Nat.sub_eq_zero_of_le hge
    _ = _ := by simp [T, Finset.sum_product, monomialDeficit]

lemma sum_labeled_weights_lower_bound (S : Finset (κ × (ℕ × ℕ))) (m : ℕ) :
    m * S.card ≤ (∑ e ∈ S, (e.2.1 + e.2.2)) + Fintype.card κ * monomialDeficit m := by
  calc
    m * S.card = ∑ _e ∈ S, m := by simp [mul_comm]
    _ ≤ ∑ e ∈ S, ((e.2.1 + e.2.2) + (m - (e.2.1 + e.2.2))) := by
      apply Finset.sum_le_sum
      intro e _
      omega
    _ = (∑ e ∈ S, (e.2.1 + e.2.2)) + (∑ e ∈ S, (m - (e.2.1 + e.2.2))) :=
      Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left (sum_labeled_deficit_le S m) _

/-- The integer exponent for `s` columns lying in at most `q` residue classes. -/
def residueExponent (q s m : ℕ) : ℕ := m * s - q * (m * (m + 1) * (m + 2) / 6)

lemma residueExponent_antitone {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) (s m : ℕ) :
    residueExponent q₂ s m ≤ residueExponent q₁ s m := by
  unfold residueExponent
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _

theorem sum_labeled_weights_injective_lower_bound {ι : Type*} [Fintype ι]
    (f : ι → κ × (ℕ × ℕ)) (hf : Function.Injective f) (m : ℕ) :
    residueExponent (Fintype.card κ) (Fintype.card ι) m ≤
      ∑ i, ((f i).2.1 + (f i).2.2) := by
  classical
  have h := sum_labeled_weights_lower_bound (Finset.univ.image f) m
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ,
    Finset.sum_image (fun i _ j _ hij => hf hij), monomialDeficit_eq] at h
  unfold residueExponent
  omega

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/ResidueDeterminant.lean` -/

namespace Counting

variable {R κ : Type*} [CommRing R] [Fintype κ]

/-- Different residue classes may use different polynomial expansions.
Keeping a class label on each monomial gives a determinant divisor controlled
by the number of classes, without any assumption on their populations. -/
theorem pow_dvd_piecewise_polynomial_eval_det {s : ℕ} (p : R)
    (F : Fin s → κ → MvPolynomial (Fin 2) R) (g : Fin s → κ) (x y : Fin s → R) (m : ℕ) :
    p ^ residueExponent (Fintype.card κ) s m ∣ Matrix.det (Matrix.of fun i j =>
      MvPolynomial.eval ![p * x j, p * y j] (F i (g j))) := by
  classical
  let S : Finset (Fin 2 →₀ ℕ) :=
    Finset.univ.biUnion (fun k => Finset.univ.biUnion (fun i => (F i k).support))
  let e : κ × S → κ × (ℕ × ℕ) := fun k => (k.1, (k.2.val 0, k.2.val 1))
  have he : Function.Injective e := by
    intro a b hab
    refine Prod.ext ?_ ?_
    · exact congrArg (fun q : κ × (ℕ × ℕ) => q.1) hab
    apply Subtype.ext
    apply Finsupp.ext
    intro k
    fin_cases k
    · exact congrArg (fun q => q.2.1) hab
    · exact congrArg (fun q => q.2.2) hab
  have heval (i : Fin s) (k : κ) (j : Fin s) :
      MvPolynomial.eval ![p * x j, p * y j] (F i k) =
      ∑ a : S, (F i k).coeff a.val *
        ((p * x j) ^ (a.val 0) * (p * y j) ^ (a.val 1)) := by
    rw [MvPolynomial.eval_eq']
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc
      _ = ∑ a ∈ S, (F i k).coeff a * ((p * x j) ^ a 0 * (p * y j) ^ a 1) := by
        apply Finset.sum_subset
        · intro a ha
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩⟩
        · intro a _ ha
          have hzero : (F i k).coeff a = 0 := by
            simpa only [MvPolynomial.mem_support_iff, not_not] using ha
          rw [hzero, zero_mul]
      _ = _ := (Finset.sum_coe_sort S (fun a =>
        (F i k).coeff a * ((p * x j) ^ a 0 * (p * y j) ^ a 1))).symm
  let C : Fin s → κ × S → R := fun i k => (F i k.1).coeff k.2.val
  let W : κ × S → Fin s → R := fun k j =>
    if g j = k.1 then x j ^ k.2.val 0 * y j ^ k.2.val 1 else 0
  have hentry (i j : Fin s) :
      (∑ k : κ × S, (C i k * p ^ ((e k).2.1 + (e k).2.2)) * W k j) =
        MvPolynomial.eval ![p * x j, p * y j] (F i (g j)) := by
    dsimp only [C, W, e]
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [heval]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_pow, pow_add]
    ring
  have h := pow_dvd_det_weighted_sum p (fun k => (e k).2.1 + (e k).2.2) C W
    (residueExponent (Fintype.card κ) s m) (fun f hf => by
      simpa only [Function.comp_apply, Fintype.card_fin] using
        sum_labeled_weights_injective_lower_bound (e ∘ f) (he.comp hf) m)
  simpa only [hentry] using h

/-- Approximations on finitely many residue classes suffice to obtain the
same determinant divisor. -/
theorem pow_dvd_det_of_piecewise_expansion {s : ℕ} (p : R)
    (A : Matrix (Fin s) (Fin s) R) (F : Fin s → κ → MvPolynomial (Fin 2) R)
    (g : Fin s → κ) (x y : Fin s → R) (m N : ℕ)
    (hN : residueExponent (Fintype.card κ) s m ≤ N)
    (happrox : ∀ i j, p ^ N ∣ A i j -
      MvPolynomial.eval ![p * x j, p * y j] (F i (g j))) :
    p ^ residueExponent (Fintype.card κ) s m ∣ A.det := by
  apply pow_dvd_det_of_approximation p _ N hN A
    (Matrix.of fun i j => MvPolynomial.eval ![p * x j, p * y j] (F i (g j)))
  · exact happrox
  · exact pow_dvd_piecewise_polynomial_eval_det p F g x y m

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/DiagonalResidues.lean` -/

namespace Counting

variable {R κ : Type*} [CommRing R] [Fintype κ]

/-- Combine all occupied residue classes of an affine diagonal sextic. The
bound uses their number, with no distribution hypothesis on the points. -/
theorem pow_dvd_diagonal_eval_det_residues [IsLocalRing R] [BinomialRing R]
    {s : ℕ} (a : R) (ha : 6 * a = 1) (p : R) (hp : ¬ IsUnit p)
    (b : Fin 3 → Rˣ) (c : R) (hc : IsUnit c) (center : κ → Fin 3 → R)
    (hcenter : ∀ t, ∑ k, (b k : R) * center t k ^ 6 = c)
    (g : Fin s → κ) (z : Fin s → Fin 3 → R)
    (hres : ∀ j k, p ∣ z j k - center (g j) k)
    (hz : ∀ j, ∑ k, (b k : R) * z j k ^ 6 = c)
    (F : Fin s → MvPolynomial (Fin 3) R) (m : ℕ) :
    p ^ residueExponent (Fintype.card κ) s m ∣
      Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) := by
  classical
  let N := residueExponent (Fintype.card κ) s m
  choose e H hH using fun t =>
    exists_diagonal_expansion a ha p hp b c hc (center t) (hcenter t) N
  choose x hx using fun j => hres j (e (g j) 0)
  choose y hy using fun j => hres j (e (g j) 1)
  apply pow_dvd_det_of_piecewise_expansion p _ (fun i t => H t (F i)) g x y m N le_rfl
  intro i j
  have h := hH (g j) (z j) (hres j) (hz j) (F i)
  rwa [hx j, hy j] at h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PadicDeterminant.lean` -/

namespace Counting

/-- The local determinant estimate over the integers, combining finitely
many residue classes of `u^6 + y^6 - x^6 = c` at a prime not dividing `6c`.
This is an unconditional divisibility lemma, not a surface point-count bound. -/
theorem prime_pow_dvd_sextic_eval_det_residues {κ : Type*} [Fintype κ]
    {s : ℕ} (p : ℕ) [Fact p.Prime]
    (r : ℕ) (hr : 0 < r)
    (h6 : p.Coprime 6) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c)
    (center : κ → Fin 3 → ℤ)
    (hcenter : ∀ t, center t 0 ^ 6 + center t 1 ^ 6 - center t 2 ^ 6 = c)
    (g : Fin s → κ) (z : Fin s → Fin 3 → ℤ)
    (hres : ∀ j k, (p : ℤ) ^ r ∣ z j k - center (g j) k)
    (hz : ∀ j, z j 0 ^ 6 + z j 1 ^ 6 - z j 2 ^ 6 = c)
    (F : Fin s → MvPolynomial (Fin 3) ℤ) (m : ℕ) :
    (p : ℤ) ^ (r * residueExponent (Fintype.card κ) s m) ∣
      Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) := by
  let φ : ℤ →+* ℤ_[p] := Int.castRingHom ℤ_[p]
  have hp : ¬ IsUnit (p : ℤ_[p]) := by
    rw [PadicInt.not_isUnit_iff, PadicInt.norm_natCast_lt_one_iff]
  have hpr : ¬ IsUnit ((p : ℤ_[p]) ^ r) :=
    fun h => hp ((isUnit_pow_iff hr.ne').mp h)
  have h6unit : IsUnit (6 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    exact PadicInt.norm_natCast_eq_one_iff.mpr h6
  obtain ⟨six, hsix⟩ := h6unit
  have ha : (6 : ℤ_[p]) * (six⁻¹ : ℤ_[p]ˣ) = 1 := by
    rw [← hsix]
    exact Units.mul_inv six
  have hcunit : IsUnit (φ c) := by
    apply not_not.mp
    rw [PadicInt.not_isUnit_iff]
    exact (PadicInt.norm_intCast_lt_one_iff (z := c)).not.mpr hc
  let b : Fin 3 → ℤ_[p]ˣ := ![1, 1, -1]
  have hcenter' (t) : ∑ k, (b k : ℤ_[p]) * φ (center t k) ^ 6 = φ c := by
    simp only [Fin.sum_univ_three, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Units.val_one, Units.val_neg, one_mul,
      neg_one_mul, ← sub_eq_add_neg]
    simpa only [map_sub, map_add, map_pow] using congrArg φ (hcenter t)
  have hres' (j k) : (p : ℤ_[p]) ^ r ∣ φ (z j k) - φ (center (g j) k) := by
    have h := map_dvd φ (hres j k)
    simpa [φ] using h
  have hz' (j) : ∑ k, (b k : ℤ_[p]) * φ (z j k) ^ 6 = φ c := by
    simp only [Fin.sum_univ_three, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Units.val_one, Units.val_neg, one_mul,
      neg_one_mul, ← sub_eq_add_neg]
    simpa only [map_sub, map_add, map_pow] using congrArg φ (hz j)
  let F' : Fin s → MvPolynomial (Fin 3) ℤ_[p] := fun i => MvPolynomial.map φ (F i)
  have h := pow_dvd_diagonal_eval_det_residues ((six⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ha
    ((p : ℤ_[p]) ^ r) hpr b (φ c) hcunit (fun t => φ ∘ center t) hcenter' g
    (fun j => φ ∘ z j) hres' hz' F' m
  have heval (i j) : MvPolynomial.eval (φ ∘ z j) (F' i) =
      φ (MvPolynomial.eval (z j) (F i)) := by
    dsimp only [F']
    rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
  have hdet : Matrix.det (Matrix.of fun i j => φ (MvPolynomial.eval (z j) (F i))) =
      φ (Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i))) :=
    (φ.map_det _).symm
  simp only [heval, hdet, ← pow_mul] at h
  exact (PadicInt.pow_p_dvd_int_iff _ _).mp h

/-- The first prime-power level, with any finite set of residue classes. -/
theorem pow_dvd_sextic_eval_det_residues {κ : Type*} [Fintype κ]
    {s : ℕ} (p : ℕ) [Fact p.Prime]
    (h6 : p.Coprime 6) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c)
    (center : κ → Fin 3 → ℤ)
    (hcenter : ∀ t, center t 0 ^ 6 + center t 1 ^ 6 - center t 2 ^ 6 = c)
    (g : Fin s → κ) (z : Fin s → Fin 3 → ℤ)
    (hres : ∀ j k, (p : ℤ) ∣ z j k - center (g j) k)
    (hz : ∀ j, z j 0 ^ 6 + z j 1 ^ 6 - z j 2 ^ 6 = c)
    (F : Fin s → MvPolynomial (Fin 3) ℤ) (m : ℕ) :
    (p : ℤ) ^ residueExponent (Fintype.card κ) s m ∣
      Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) := by
  simpa only [pow_one, one_mul] using prime_pow_dvd_sextic_eval_det_residues
    p 1 (by decide) h6 c hc center hcenter g z (by simpa only [pow_one] using hres) hz F m

/-- Deeper prime-power congruences multiply the local exponent by their depth. -/
theorem prime_pow_dvd_sextic_eval_det {s : ℕ} (p : ℕ) [Fact p.Prime]
    (r : ℕ) (h6 : p.Coprime 6) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c)
    (center : Fin 3 → ℤ) (hcenter : center 0 ^ 6 + center 1 ^ 6 - center 2 ^ 6 = c)
    (z : Fin s → Fin 3 → ℤ) (hres : ∀ j k, (p : ℤ) ^ r ∣ z j k - center k)
    (hz : ∀ j, z j 0 ^ 6 + z j 1 ^ 6 - z j 2 ^ 6 = c)
    (F : Fin s → MvPolynomial (Fin 3) ℤ) (m : ℕ) :
    (p : ℤ) ^ (r * localExponent s m) ∣
      Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) := by
  by_cases hr : 0 < r
  · have h := prime_pow_dvd_sextic_eval_det_residues p r hr h6 c hc
      (fun _ : PUnit.{1} => center) (fun _ => hcenter) (fun _ => PUnit.unit) z hres hz F m
    simpa only [Fintype.card_punit, residueExponent, localExponent, one_mul] using h
  · have hr0 : r = 0 := by omega
    simp only [hr0, zero_mul, pow_zero, one_dvd]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/FiniteFieldSurface.lean` -/

namespace Counting

/-- The affine diagonal sextic points modulo `p`. -/
def sexticResidues (p : ℕ) [NeZero p] (c : ℤ) : Finset (Fin 3 → ZMod p) :=
  Finset.univ.filter (fun z => z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = (c : ZMod p))

@[simp] lemma mem_sexticResidues (p : ℕ) [NeZero p] (c : ℤ) (z : Fin 3 → ZMod p) :
    z ∈ sexticResidues p c ↔ z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = (c : ZMod p) := by
  simp only [sexticResidues, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A count defined for all natural moduli, for use in sums over primes. -/
noncomputable def residueCount (p : ℕ) (c : ℤ) : ℕ :=
  Nat.card {z : Fin 3 → ZMod p // z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = (c : ZMod p)}

lemma residueCount_eq (p : ℕ) [NeZero p] (c : ℤ) :
    residueCount p c = (sexticResidues p c).card := by
  simp only [residueCount, Nat.card_eq_fintype_card, Fintype.card_subtype, sexticResidues]

lemma residueCount_pos_of_point (p : ℕ) [NeZero p] (c : ℤ) (z : Fin 3 → ℤ)
    (hz : z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c) : 0 < residueCount p c := by
  rw [residueCount_eq, Finset.card_pos]
  refine ⟨(fun k => (z k : ZMod p)), ?_⟩
  rw [mem_sexticResidues]
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_pow] using
    congrArg (fun n : ℤ => (n : ZMod p)) hz

/-- No residue-class data are needed as hypotheses: reducing the integral
points modulo `p` and choosing occupied representatives supplies them. -/
theorem pow_dvd_sextic_eval_det_all {s : ℕ} (p : ℕ) [Fact p.Prime]
    (h6 : p.Coprime 6) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c)
    (z : Fin s → Fin 3 → ℤ) (hz : ∀ j, z j 0 ^ 6 + z j 1 ^ 6 - z j 2 ^ 6 = c)
    (F : Fin s → MvPolynomial (Fin 3) ℤ) (m : ℕ) :
    (p : ℤ) ^ residueExponent (sexticResidues p c).card s m ∣
      Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) := by
  classical
  let red : Fin s → Fin 3 → ZMod p := fun j k => (z j k : ZMod p)
  let S : Finset (Fin 3 → ZMod p) := Finset.univ.image red
  have hpre (t : S) : ∃ j, red j = t.val := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp t.property
    exact ⟨j, hj⟩
  choose idx hidx using hpre
  let g : Fin s → S := fun j => ⟨red j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  let center : S → Fin 3 → ℤ := fun t => z (idx t)
  have hres (j k) : (p : ℤ) ∣ z j k - center (g j) k := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (center (g j) k) (z j k) p).mp
    exact congrFun (hidx (g j)) k
  have h := pow_dvd_sextic_eval_det_residues p h6 c hc center
    (fun t => hz (idx t)) g z hres hz F m
  have hsub : S ⊆ sexticResidues p c := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    rw [mem_sexticResidues]
    dsimp only [red]
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_pow] using
      congrArg (fun n : ℤ => (n : ZMod p)) (hz j)
  have hcard : Fintype.card S ≤ (sexticResidues p c).card := by
    simpa only [Fintype.card_coe] using Finset.card_le_card hsub
  exact (pow_dvd_pow (p : ℤ) (residueExponent_antitone hcard s m)).trans h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CharacterSums.lean` -/

namespace Counting

variable {F : Type*} [Field F] [Fintype F]

/-- The square-root size of a nontrivial Gauss sum, derived from Mathlib's
product formula and complex conjugation identity. -/
theorem norm_gaussSum (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F) := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq] at h
  have hn := congrArg norm h
  simp only [norm_mul, norm_star, ← pow_two, norm_natCast] at hn
  calc
    _ = Real.sqrt (‖gaussSum χ ψ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := congrArg Real.sqrt hn

/-- The characters that are trivial on a specified subgroup of the unit
group. They are used to detect power residues. -/
noncomputable def annihilator (H : Subgroup Fˣ) : Subgroup (MulChar F ℂ) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar F ℂ H).ofDual

lemma mem_annihilator (H : Subgroup Fˣ) (χ : MulChar F ℂ) :
    χ ∈ annihilator H ↔ ∀ x ∈ H, χ x = 1 :=
  MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff

/-- The annihilator separates every unit outside the original subgroup. -/
lemma exists_annihilator_ne_one (H : Subgroup Fˣ) (x : Fˣ) (hx : x ∉ H) :
    ∃ χ : annihilator H, (χ.val : MulChar F ℂ) x ≠ 1 := by
  by_contra h
  push Not at h
  have hmem : x ∈ (MulChar.subgroupOrderIsoSubgroupMulChar F ℂ).symm
      (OrderDual.toDual (annihilator H)) := by
    rw [MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff]
    intro χ hχ
    exact h ⟨χ, hχ⟩
  have hx' : x ∈ H := by
    simpa only [annihilator, OrderDual.toDual_ofDual, OrderIso.symm_apply_apply] using hmem
  exact hx hx'

/-- Orthogonality on a subgroup of multiplicative characters. -/
theorem sum_annihilator (H : Subgroup Fˣ) [Fintype (annihilator H)]
    [DecidablePred (· ∈ H)] (x : Fˣ) :
    (∑ χ : annihilator H, (χ.val : MulChar F ℂ) x) =
      if x ∈ H then (Fintype.card (annihilator H) : ℂ) else 0 := by
  classical
  by_cases hx : x ∈ H
  · rw [if_pos hx]
    have hχ (χ : annihilator H) : (χ.val : MulChar F ℂ) x = 1 :=
      (mem_annihilator H χ.val).mp χ.property x hx
    simp only [hχ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hx]
    obtain ⟨χ, hχ⟩ := exists_annihilator_ne_one H x hx
    have hmul : (χ.val : MulChar F ℂ) x *
        (∑ η : annihilator H, (η.val : MulChar F ℂ) x) =
        ∑ η : annihilator H, (η.val : MulChar F ℂ) x := by
      simp only [Finset.mul_sum, ← MulChar.mul_apply]
      exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ (fun _ => rfl)
    have hzero : ((χ.val : MulChar F ℂ) x - 1) *
        (∑ η : annihilator H, (η.val : MulChar F ℂ) x) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hχ)

-- [propext, Classical.choice, Quot.sound]
-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PowerCharacters.lean` -/

namespace Counting

variable (F : Type*) [Field F] [Fintype F]

/-- The subgroup of nonzero `d`th powers. -/
def powerResidueSubgroup (d : ℕ) : Subgroup Fˣ := (powMonoidHom d : Fˣ →* Fˣ).range

/-- Characters trivial on `d`th powers. -/
noncomputable def powerCharacters (d : ℕ) : Subgroup (MulChar F ℂ) :=
  annihilator (powerResidueSubgroup F d)

noncomputable instance powerCharactersFintype (d : ℕ) : Fintype (powerCharacters F d) :=
  Fintype.ofFinite _

lemma card_powerCharacters_eq_card_ker (d : ℕ) :
    Nat.card (powerCharacters F d) = Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker := by
  rw [powerCharacters, annihilator, MulChar.card_subgroupOrderIsoSubgroupMulChar]
  change (powerResidueSubgroup F d).index = _
  exact Subgroup.index_range

/-- There are at most `d` characters needed to detect `d`th powers. -/
theorem card_powerCharacters_le (d : ℕ) [NeZero d] :
    Fintype.card (powerCharacters F d) ≤ d := by
  rw [← Nat.card_eq_fintype_card, card_powerCharacters_eq_card_ker]
  have hker : (powMonoidHom d : Fˣ →* Fˣ).ker = rootsOfUnity d F := by
    ext x
    simp only [MonoidHom.mem_ker, powMonoidHom_apply, mem_rootsOfUnity]
  rw [hker]
  exact card_rootsOfUnity F d

variable {F}

/-- The number of roots in the unit group is constant on power residues. -/
lemma card_powerFiber [DecidableEq F] (d : ℕ) (x : Fˣ)
    [Decidable (x ∈ powerResidueSubgroup F d)] :
    (Finset.univ.filter (fun u : Fˣ => u ^ d = x)).card =
      if x ∈ powerResidueSubgroup F d then Fintype.card (powerCharacters F d) else 0 := by
  classical
  have hk : (Finset.univ.filter (fun u : Fˣ => u ^ d = 1)).card =
      Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker := by
    let e : (powMonoidHom d : Fˣ →* Fˣ).ker ≃ {u : Fˣ // u ^ d = 1} :=
      Equiv.subtypeEquivRight (fun u => by simp)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    simp only [Fintype.card_subtype]
  by_cases hx : x ∈ powerResidueSubgroup F d
  · rw [if_pos hx, ← Nat.card_eq_fintype_card, card_powerCharacters_eq_card_ker, ← hk]
    exact MonoidHom.card_fiber_eq_of_mem_range (powMonoidHom d : Fˣ →* Fˣ)
      hx ⟨1, one_pow d⟩
  · rw [if_neg hx, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    exact hx ⟨u, hu'⟩

/-- Orthogonality expresses the number of `d`th roots as a character sum. -/
theorem sum_powerCharacters_eq_card_powerFiber [DecidableEq F] (d : ℕ) (x : Fˣ) :
    (∑ χ : powerCharacters F d, (χ.val : MulChar F ℂ) x) =
      ((Finset.univ.filter (fun u : Fˣ => u ^ d = x)).card : ℂ) := by
  classical
  let : Fintype (annihilator (powerResidueSubgroup F d)) := powerCharactersFintype F d
  rw [card_powerFiber]
  change (∑ χ : annihilator (powerResidueSubgroup F d), (χ.val : MulChar F ℂ) x) = _
  rw [sum_annihilator]
  split_ifs
  · rfl
  · simp only [Nat.cast_zero]

-- [propext, Classical.choice, Quot.sound]
-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PowerSums.lean` -/

namespace Counting

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma sum_field_eq_sum_units_add (f : F → ℂ) :
    (∑ x : F, f x) = (∑ u : Fˣ, f u) + f 0 := by
  classical
  have hsum : (∑ u : Fˣ, f u) = ∑ x ∈ Finset.univ.erase 0, f x := by
    apply Finset.sum_bij (fun (u : Fˣ) _ => (u : F))
    · intro u _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact Units.ne_zero u
    · intro u _ v _ h
      exact Units.ext h
    · intro x hx
      refine ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, ?_⟩
      rfl
    · intro u _
      rfl
  rw [hsum]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ 0)).symm

lemma gaussSum_eq_sum_units (χ : MulChar F ℂ) (ψ : AddChar F ℂ) :
    gaussSum χ ψ = ∑ u : Fˣ, χ u * ψ u := by
  rw [gaussSum, sum_field_eq_sum_units_add]
  simp only [MulChar.map_zero, zero_mul, add_zero]

lemma sum_powerCharacters_gaussSum (d : ℕ) (ψ : AddChar F ℂ) :
    (∑ χ : powerCharacters F d, gaussSum (χ.val : MulChar F ℂ) ψ) =
      ∑ u : Fˣ, ψ ((u : F) ^ d) := by
  classical
  simp_rw [gaussSum_eq_sum_units]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_powerCharacters_eq_card_powerFiber]
  have h := Finset.sum_fiberwise' (Finset.univ : Finset Fˣ) (fun u => u ^ d)
    (fun u : Fˣ => ψ (u : F))
  simpa only [Finset.sum_const, nsmul_eq_mul, Units.val_pow_eq_pow_val] using h

omit [DecidableEq F] in
/-- Expansion of a power exponential sum into at most `d` Gauss sums,
plus the contribution from zero. -/
theorem power_sum_eq_gaussSums (d : ℕ) [NeZero d] (ψ : AddChar F ℂ) :
    (∑ x : F, ψ (x ^ d)) =
      1 + ∑ χ : powerCharacters F d, gaussSum (χ.val : MulChar F ℂ) ψ := by
  classical
  rw [sum_field_eq_sum_units_add, sum_powerCharacters_gaussSum]
  simp only [zero_pow (NeZero.ne d), AddChar.map_zero_eq_one, add_comm]

omit [DecidableEq F] in
lemma one_le_sqrt_card_field : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
  rw [Real.one_le_sqrt]
  exact_mod_cast Fintype.card_pos

omit [DecidableEq F] in
lemma norm_gaussSum_le (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ≤ Real.sqrt (Fintype.card F) := by
  by_cases hχ : χ = 1
  · have hne : ψ ≠ 1 := by simpa only [AddChar.mulShift_one] using hψ one_ne_zero
    rw [hχ, gaussSum_one_left hne, norm_neg, norm_one]
    exact one_le_sqrt_card_field
  · exact (norm_gaussSum χ ψ hχ hψ).le

omit [DecidableEq F] in
/-- A coefficient-uniform square-root bound for a power exponential sum.
The harmless constant `d+1` avoids needing cancellation of the trivial
character term. -/
theorem norm_power_sum_le (d : ℕ) [NeZero d] (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    ‖∑ x : F, ψ (x ^ d)‖ ≤ ((d : ℝ) + 1) * Real.sqrt (Fintype.card F) := by
  rw [power_sum_eq_gaussSums]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖∑ χ : powerCharacters F d, gaussSum (χ.val : MulChar F ℂ) ψ‖ :=
      norm_add_le _ _
    _ ≤ 1 + ∑ χ : powerCharacters F d, ‖gaussSum (χ.val : MulChar F ℂ) ψ‖ := by
      rw [norm_one]
      exact add_le_add le_rfl (norm_sum_le Finset.univ
        (fun χ : powerCharacters F d => gaussSum (χ.val : MulChar F ℂ) ψ))
    _ ≤ 1 + (Fintype.card (powerCharacters F d) : ℝ) * Real.sqrt (Fintype.card F) := by
      gcongr
      calc
        _ ≤ ∑ _χ : powerCharacters F d, Real.sqrt (Fintype.card F) :=
          Finset.sum_le_sum (fun χ _ => norm_gaussSum_le χ.val ψ hψ)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 1 + (d : ℝ) * Real.sqrt (Fintype.card F) := by
      gcongr
      exact_mod_cast card_powerCharacters_le F d
    _ ≤ _ := by
      have h := one_le_sqrt_card_field (F := F)
      nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SurfaceFourier.lean` -/

namespace Counting

/-- The complete sextic exponential sum modulo `p`. -/
noncomputable def sexticSum (p : ℕ) [NeZero p] (t : ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (t * x ^ 6)

@[simp] lemma sexticSum_zero (p : ℕ) [NeZero p] : sexticSum p 0 = p := by
  simp [sexticSum]

lemma norm_sexticSum_le (p : ℕ) [Fact p.Prime] (t : ZMod p) (ht : t ≠ 0) :
    ‖sexticSum p t‖ ≤ 7 * Real.sqrt p := by
  have hψ := AddChar.IsPrimitive.of_ne_one ((ZMod.isPrimitive_stdAddChar p) ht)
  have h := norm_power_sum_le 6 ((ZMod.stdAddChar (N := p)).mulShift t) hψ
  simpa only [sexticSum, AddChar.mulShift_apply, ZMod.card, Nat.cast_ofNat,
    show (6 : ℝ) + 1 = 7 by norm_num] using h

lemma sextic_fourier_product (p : ℕ) [NeZero p] (c t : ZMod p) :
    ZMod.stdAddChar (-t * c) * sexticSum p t ^ 2 * sexticSum p (-t) =
      ∑ z : Fin 3 → ZMod p, ZMod.stdAddChar
        (t * (z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 - c)) := by
  let a : Fin 3 → ZMod p := ![t, t, -t]
  have h := Fintype.prod_sum (fun (k : Fin 3) (x : ZMod p) =>
    ZMod.stdAddChar (a k * x ^ 6))
  have hprod : sexticSum p t ^ 2 * sexticSum p (-t) =
      ∑ z : Fin 3 → ZMod p, ZMod.stdAddChar (t * z 0 ^ 6) *
        ZMod.stdAddChar (t * z 1 ^ 6) * ZMod.stdAddChar (-t * z 2 ^ 6) := by
    simpa only [Fin.prod_univ_three, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← pow_two, sexticSum] using h
  rw [mul_assoc, hprod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Additive-character orthogonality counts every affine surface point once. -/
theorem sextic_fourier_count (p : ℕ) [NeZero p] (c : ℤ) :
    (∑ t : ZMod p, ZMod.stdAddChar (-t * (c : ZMod p)) *
      sexticSum p t ^ 2 * sexticSum p (-t)) =
      (p : ℂ) * (sexticResidues p c).card := by
  simp_rw [sextic_fourier_product]
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp only [sub_eq_zero, ZMod.card, apply_ite, Nat.cast_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  change ((sexticResidues p c).card : ℂ) * p = (p : ℂ) * (sexticResidues p c).card
  ring

lemma sextic_fourier_error (p : ℕ) [NeZero p] (c : ℤ) :
    (p : ℂ) * (sexticResidues p c).card - (p : ℂ) ^ 3 =
      ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ZMod.stdAddChar (-t * (c : ZMod p)) * sexticSum p t ^ 2 * sexticSum p (-t) := by
  have h := Finset.sum_erase_add (s := Finset.univ)
    (fun t : ZMod p => ZMod.stdAddChar (-t * (c : ZMod p)) *
      sexticSum p t ^ 2 * sexticSum p (-t)) (Finset.mem_univ 0)
  rw [sextic_fourier_count] at h
  simp only [neg_zero, zero_mul, AddChar.map_zero_eq_one, sexticSum_zero, one_mul] at h
  linear_combination -h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SurfaceCount.lean` -/

namespace Counting

lemma norm_sextic_fourier_term_le (p : ℕ) [Fact p.Prime] (c t : ZMod p) (ht : t ≠ 0) :
    ‖ZMod.stdAddChar (-t * c) * sexticSum p t ^ 2 * sexticSum p (-t)‖ ≤
      (7 * Real.sqrt p) ^ 3 := by
  have hphase : ‖ZMod.stdAddChar (-t * c)‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  rw [norm_mul, norm_mul, norm_pow, hphase, one_mul]
  calc
    _ ≤ (7 * Real.sqrt p) ^ 2 * (7 * Real.sqrt p) := by
      gcongr
      · exact norm_sexticSum_le p t ht
      · exact norm_sexticSum_le p (-t) (neg_ne_zero.mpr ht)
    _ = _ := by ring

/-- The number of affine sextic surface points is `p^2 + O(p^(3/2))`,
with an explicit coefficient-independent constant. No algebraic-geometric
point-count theorem is assumed. -/
theorem sexticResidues_card_error (p : ℕ) [Fact p.Prime] (c : ℤ) :
    |((sexticResidues p c).card : ℝ) - (p : ℝ) ^ 2| ≤ 343 * p * Real.sqrt p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hnorm : ‖(p : ℂ) * (sexticResidues p c).card - (p : ℂ) ^ 3‖ =
      (p : ℝ) * |((sexticResidues p c).card : ℝ) - (p : ℝ) ^ 2| := by
    have heq : (p : ℂ) * (sexticResidues p c).card - (p : ℂ) ^ 3 =
        ((p : ℝ) * (((sexticResidues p c).card : ℝ) - (p : ℝ) ^ 2) : ℝ) := by
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  have hbound : (p : ℝ) * |((sexticResidues p c).card : ℝ) - (p : ℝ) ^ 2| ≤
      (p : ℝ) * (7 * Real.sqrt p) ^ 3 := by
    rw [← hnorm, sextic_fourier_error]
    calc
      _ ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p),
          ‖ZMod.stdAddChar (-t * (c : ZMod p)) * sexticSum p t ^ 2 * sexticSum p (-t)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.univ.erase (0 : ZMod p), (7 * Real.sqrt p) ^ 3 := by
        apply Finset.sum_le_sum
        intro t ht
        exact norm_sextic_fourier_term_le p c t (Finset.mem_erase.mp ht).1
      _ ≤ (p : ℝ) * (7 * Real.sqrt p) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        have h := Finset.card_le_card (Finset.erase_subset (0 : ZMod p) Finset.univ)
        simpa only [Finset.card_univ, ZMod.card] using h
  have hroot : (Real.sqrt (p : ℝ)) ^ 2 = p := Real.sq_sqrt hp.le
  have hcub : (7 * Real.sqrt (p : ℝ)) ^ 3 = 343 * p * Real.sqrt p := by
    calc
      _ = 343 * (Real.sqrt (p : ℝ)) ^ 2 * Real.sqrt p := by ring
      _ = _ := by rw [hroot]
  rw [hcub] at hbound
  exact (mul_le_mul_iff_right₀ hp).mp hbound

theorem sexticResidues_card_upper (p : ℕ) [Fact p.Prime] (c : ℤ) :
    ((sexticResidues p c).card : ℝ) ≤ (p : ℝ) ^ 2 + 343 * p * Real.sqrt p := by
  have h := (abs_le.mp (sexticResidues_card_error p c)).2
  linarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/ResidueExponent.lean` -/

namespace Counting

/-- The explicit leading determinant exponent for `s` columns and `q`
residue classes, with a linear error independent of `q`. -/
theorem residueExponent_lower_bound (q s : ℕ) (hq : 0 < q) :
    (2 : ℝ) / 3 * s * Real.sqrt (2 * s / q) - 3 * s ≤
      (residueExponent q s (Nat.sqrt (2 * s / q)) : ℝ) := by
  let m := Nat.sqrt (2 * s / q)
  let K := m * (m + 1) * (m + 2) / 6
  have hn : m * s ≤ residueExponent q s m + q * K := by
    dsimp only [residueExponent, K]
    omega
  have hk : 6 * K ≤ m * (m + 1) * (m + 2) := by
    dsimp only [K]
    omega
  have hnR : (m : ℝ) * s ≤ (residueExponent q s m : ℝ) + q * K := by exact_mod_cast hn
  have hkR : (6 : ℝ) * K ≤ (m : ℝ) * (m + 1) * (m + 2) := by exact_mod_cast hk
  have hm2nat : q * (m * m) ≤ 2 * s := by
    calc
      _ ≤ q * (2 * s / q) := Nat.mul_le_mul_left q (Nat.sqrt_le _)
      _ ≤ _ := Nat.mul_div_le _ _
  have hm1nat : q * m ≤ 2 * s :=
    (Nat.mul_le_mul_left q (Nat.le_mul_self m)).trans hm2nat
  have hm2 : (q : ℝ) * (m : ℝ) ^ 2 ≤ 2 * s := by
    rw [pow_two]
    exact_mod_cast hm2nat
  have hm1 : (q : ℝ) * m ≤ 2 * s := by exact_mod_cast hm1nat
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hm3 : (q : ℝ) * (m : ℝ) ^ 3 ≤ 2 * m * s := by
    have h := mul_le_mul_of_nonneg_left hm2 hm0
    nlinarith
  have hkq := mul_le_mul_of_nonneg_left hkR hq0
  have huppernat : 2 * s < (m + 1) * (m + 1) * q := by
    apply (Nat.div_lt_iff_lt_mul hq).mp
    exact Nat.sqrt_lt.mp (Nat.lt_succ_self m)
  have hupper : (2 : ℝ) * s ≤ ((m : ℝ) + 1) ^ 2 * q := by
    have h : (2 : ℝ) * s < ((m : ℝ) + 1) * ((m : ℝ) + 1) * q := by
      exact_mod_cast huppernat
    nlinarith
  have hroot : Real.sqrt (2 * (s : ℝ) / q) ≤ (m : ℝ) + 1 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    exact (div_le_iff₀ hqpos).mpr hupper
  have hrootmul := mul_le_mul_of_nonneg_left hroot (show 0 ≤ (2 : ℝ) * s by positivity)
  have hmain : (4 : ℝ) * m * s ≤ 6 * (residueExponent q s m : ℝ) + 10 * s := by
    nlinarith
  change (2 : ℝ) / 3 * s * Real.sqrt (2 * s / q) - 3 * s ≤
    (residueExponent q s m : ℝ)
  nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PrimeWeights.lean` -/

namespace Counting

/-- A telescoping majorant for the summable logarithmic correction. -/
lemma log_weight_le_telescope (x : ℝ) (hx : 1 ≤ x) :
    Real.log (x + 1) / ((x + 1) * x) ≤
      (Real.log x + 2) / x - (Real.log (x + 1) + 2) / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hlog : Real.log (x + 1) - Real.log x ≤ 1 / x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
    rw [Real.log_div hx1.ne' hx0.ne'] at h
    have heq : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    rwa [heq] at h
  have hratio : (x + 1) / x ≤ 2 := (div_le_iff₀ hx0).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog hx1.le
  have hnum : 0 ≤ 2 - (x + 1) * (Real.log (x + 1) - Real.log x) := by
    rw [← mul_div_assoc, mul_one] at hmul
    linarith
  have heq : (Real.log x + 2) / x - (Real.log (x + 1) + 2) / (x + 1) -
      Real.log (x + 1) / ((x + 1) * x) =
      (2 - (x + 1) * (Real.log (x + 1) - Real.log x)) / (x * (x + 1)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [heq]
  exact div_nonneg hnum (mul_nonneg hx0.le hx1.le)

/-- Shift by two to avoid exceptional terms at zero and one. -/
noncomputable def primeWeightError (n : ℕ) : ℝ :=
  Real.log (n + 2) / (((n : ℝ) + 2) * (n + 1))

lemma primeWeightError_nonneg (n : ℕ) : 0 ≤ primeWeightError n := by
  unfold primeWeightError
  apply div_nonneg
  · apply Real.log_nonneg
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · positivity

lemma sum_primeWeightError_le (N : ℕ) :
    ∑ n ∈ Finset.range N, primeWeightError n ≤ 2 := by
  let g : ℕ → ℝ := fun n => (Real.log ((n : ℝ) + 1) + 2) / (n + 1)
  calc
    _ ≤ ∑ n ∈ Finset.range N, (g n - g (n + 1)) := by
      apply Finset.sum_le_sum
      intro n _
      have h := log_weight_le_telescope ((n : ℝ) + 1) (by
        linarith [Nat.cast_nonneg (α := ℝ) n])
      simpa only [g, primeWeightError, Nat.cast_add, Nat.cast_one,
        show (1 : ℝ) + 1 = 2 by norm_num, add_assoc] using h
    _ = g 0 - g N := Finset.sum_range_sub' g N
    _ ≤ 2 := by
      have hg : 0 ≤ g N := by
        dsimp only [g]
        apply div_nonneg
        · have hlog : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by
            linarith [Nat.cast_nonneg (α := ℝ) N])
          linarith
        · positivity
      have hg0 : g 0 = 2 := by simp [g]
      rw [hg0]
      linarith

lemma sum_prime_error_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * (p - 1)) ≤ 2 := by
  let S := Nat.primesLE N
  have hinj : Set.InjOn (fun p : ℕ => p - 2) S := by
    intro p hp q hq heq
    have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
    have hq2 := (Nat.mem_primesLE.mp hq).2.two_le
    change p - 2 = q - 2 at heq
    omega
  have hsub : S.image (fun p => p - 2) ⊆ Finset.range N := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    have hpN := (Nat.mem_primesLE.mp hp).1
    have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
    simp only [Finset.mem_range]
    omega
  have hentry (p : ℕ) (hp : p ∈ S) :
      Real.log p / ((p : ℝ) * (p - 1)) = primeWeightError (p - 2) := by
    have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
    have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      simp only [Nat.cast_sub hp2, Nat.cast_ofNat]
    simp only [primeWeightError, hcast]
    congr 2 <;> ring
  calc
    _ = ∑ p ∈ S, primeWeightError (p - 2) := Finset.sum_congr rfl hentry
    _ = ∑ n ∈ S.image (fun p => p - 2), primeWeightError n := (Finset.sum_image hinj).symm
    _ ≤ ∑ n ∈ Finset.range N, primeWeightError n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => primeWeightError_nonneg n)
    _ ≤ 2 := sum_primeWeightError_le N

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PrimeSums.lean` -/

namespace Counting

lemma primeFactors_factorial (N : ℕ) :
    (Nat.factorial N).primeFactors = Nat.primesLE N := by
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨hp.dvd_factorial.mp hd, hp⟩
  · rintro ⟨hN, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hN, Nat.factorial_ne_zero N⟩

lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (Nat.factorial N) =
      ∑ p ∈ Nat.primesLE N, ((Nat.factorial N).factorization p : ℝ) * Real.log p := by
  have hfac := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero N)
  have hcast : (Nat.factorial N : ℝ) =
      ∏ p ∈ (Nat.factorial N).primeFactors, (p : ℝ) ^ (Nat.factorial N).factorization p := by
    exact_mod_cast hfac
  calc
    _ = Real.log (∏ p ∈ (Nat.factorial N).primeFactors,
        (p : ℝ) ^ (Nat.factorial N).factorization p) := congrArg Real.log hcast
    _ = ∑ p ∈ (Nat.factorial N).primeFactors,
        ((Nat.factorial N).factorization p : ℝ) * Real.log p := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = _ := by rw [primeFactors_factorial]

lemma factorization_factorial_le_real_div (N p : ℕ) (hp : p.Prime) :
    ((Nat.factorial N).factorization p : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
  have hnat : (p - 1) * (Nat.factorial N).factorization p ≤ N := by
    rw [Nat.sub_one_mul_factorization_factorial hp]
    exact Nat.sub_le _ _
  have hreal : ((p - 1 : ℕ) : ℝ) * ((Nat.factorial N).factorization p : ℝ) ≤ N := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at hreal
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  exact (le_div_iff₀ hp1).mpr (by nlinarith)

lemma log_factorial_le_prime_sum (N : ℕ) :
    Real.log (Nat.factorial N) ≤
      (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) - 1) := by
  rw [log_factorial_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := (Nat.mem_primesLE.mp hp).2
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have h := mul_le_mul_of_nonneg_right (factorization_factorial_le_real_div N p hp') hlog
  convert h using 1; ring

lemma log_factorial_lower (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (Nat.factorial N) := by
  have h := Stirling.le_log_factorial_stirling (n := N) (by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by
    have := Real.pi_gt_three
    linarith)
  linarith

/-- The lower half of the first Mertens estimate, with an explicit constant. -/
theorem log_sub_three_le_prime_sum (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) - 3 ≤ ∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ) := by
  have hfac := log_factorial_lower N hN
  have hupp := log_factorial_le_prime_sum N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpred : Real.log (N : ℝ) - 1 ≤
      ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) - 1) := by
    nlinarith
  have hsplit :
      (∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) - 1)) =
      (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * (p - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp'.ne_one)
    field_simp
    ring
  rw [hsplit] at hpred
  have herr := sum_prime_error_le N
  linarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PrimeErrorSeries.lean` -/

namespace Counting

lemma log_div_mul_sqrt_le (x : ℝ) (hx : 0 < x) :
    Real.log x / (x * Real.sqrt x) ≤ 4 * x ^ (-(5 : ℝ) / 4) := by
  have hlog := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1 / 4 by norm_num)
  have heq : (x ^ (1 / 4 : ℝ) / (1 / 4)) / (x * Real.sqrt x) =
      4 * x ^ (-(5 : ℝ) / 4) := by
    have hden : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
      calc
        _ = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = _ := by rw [← Real.rpow_add hx]; norm_num
    rw [hden, div_div, div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg hx.le]
    have hexp : (1 / 4 : ℝ) + -(3 / 2) = -(5 : ℝ) / 4 := by norm_num
    calc
      _ = 4 * (x ^ (1 / 4 : ℝ) * x ^ (-(3 / 2 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hx, hexp]
  rw [← heq]
  exact div_le_div_of_nonneg_right hlog (mul_nonneg hx.le (Real.sqrt_nonneg x))

theorem summable_log_div_mul_sqrt :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * Real.sqrt n)) := by
  have hs : Summable (fun n : ℕ => 4 * (n : ℝ) ^ (-(5 : ℝ) / 4)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(5 : ℝ) / 4 < -1)).mul_left 4
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · exact div_nonneg (Real.log_natCast_nonneg n) (by positivity)
  · by_cases hn : n = 0
    · simp only [hn, Nat.cast_zero, Real.log_zero, zero_mul, zero_div]
      positivity
    · exact log_div_mul_sqrt_le n (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

/-- A single finite constant bounds all finite logarithmic error sums. -/
theorem exists_log_sqrt_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ,
      (∑ n ∈ S, Real.log n / ((n : ℝ) * Real.sqrt n)) ≤ C := by
  refine ⟨∑' n : ℕ, Real.log n / ((n : ℝ) * Real.sqrt n), ?_, ?_⟩
  · exact tsum_nonneg (fun n => div_nonneg (Real.log_natCast_nonneg n) (by positivity))
  · intro S
    exact Summable.sum_le_tsum S (fun n _ =>
      div_nonneg (Real.log_natCast_nonneg n) (by positivity)) summable_log_div_mul_sqrt

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/WeightedPrimeSums.lean` -/

namespace Counting

lemma reciprocal_sqrt_lower (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hcount : q ≤ p ^ 2 + 343 * p * Real.sqrt p) :
    1 / p - 343 / (p * Real.sqrt p) ≤ 1 / Real.sqrt q := by
  have hr : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hden : 0 < p + 343 * Real.sqrt p := by positivity
  have hroot : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp.le
  have hupper : Real.sqrt q ≤ p + 343 * Real.sqrt p := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hden.le, ?_⟩
    nlinarith [mul_pos hp hr]
  have hid : 1 / (p + 343 * Real.sqrt p) - (1 / p - 343 / (p * Real.sqrt p)) =
      117649 / (p * (p + 343 * Real.sqrt p)) := by
    field_simp
    nlinarith
  have hdiff : 1 / p - 343 / (p * Real.sqrt p) ≤ 1 / (p + 343 * Real.sqrt p) := by
    apply sub_nonneg.mp
    rw [hid]
    positivity
  exact hdiff.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hq) hupper)

lemma sum_nonneg_le_sum_sdiff_add (S E : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ S, f n) ≤ (∑ n ∈ S \ E, f n) + ∑ n ∈ E, f n := by
  have hset : S ∪ E = (S \ E) ∪ E := by
    ext n
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  calc
    _ ≤ ∑ n ∈ S ∪ E, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun n _ _ => hf n)
    _ = _ := by
      rw [hset, Finset.sum_union]
      exact Finset.sdiff_disjoint

/-- The leading logarithm survives both the finite-field error and deletion
of any fixed finite collection of primes. -/
theorem exists_reciprocal_sqrt_prime_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (E : Finset ℕ) (q : ℕ → ℝ),
      (∀ p ∈ Nat.primesLE N \ E, 0 < q p ∧
        q p ≤ (p : ℝ) ^ 2 + 343 * p * Real.sqrt p) →
      Real.log N - C - (∑ p ∈ E, Real.log p / (p : ℝ)) ≤
        ∑ p ∈ Nat.primesLE N \ E, Real.log p / Real.sqrt (q p) := by
  obtain ⟨K, hK, hKsum⟩ := exists_log_sqrt_error_bound
  refine ⟨3 + 343 * K, by positivity, ?_⟩
  intro N hN E q hq
  let S := Nat.primesLE N \ E
  have hsplit := sum_nonneg_le_sum_sdiff_add (Nat.primesLE N) E
    (fun p => Real.log p / (p : ℝ)) (fun p =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  have hprime := log_sub_three_le_prime_sum N hN
  have hpoint :
      (∑ p ∈ S, Real.log p / (p : ℝ)) -
        343 * (∑ p ∈ S, Real.log p / ((p : ℝ) * Real.sqrt p)) ≤
      ∑ p ∈ S, Real.log p / Real.sqrt (q p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have h := mul_le_mul_of_nonneg_left
      (reciprocal_sqrt_lower p (q p) (Nat.cast_pos.mpr hpp.pos) (hq p hp).1 (hq p hp).2)
      (Real.log_natCast_nonneg p)
    convert h using 1 <;> ring
  have herr := hKsum S
  change _ ≤ ∑ p ∈ S, Real.log p / Real.sqrt (q p)
  change _ ≤ (∑ p ∈ S, Real.log p / (p : ℝ)) + _ at hsplit
  linarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/PrimeDivisors.lean` -/

namespace Counting

lemma prod_prime_powers_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (D : ℤ) (hdiv : ∀ p ∈ S, (p : ℤ) ^ e p ∣ D) :
    (∏ p ∈ S, (p : ℤ) ^ e p) ∣ D := by
  apply Finset.prod_dvd_of_coprime ?_ hdiv
  intro p hp q hq hpq
  simpa only [Nat.cast_pow] using
    (Nat.coprime_pow_primes (e p) (e q) (hS p hp) (hS q hq) hpq).isCoprime

/-- Each nonzero integer is at least the product of its pairwise coprime
prime-power divisors. Taking logarithms adds their contributions. -/
theorem sum_log_prime_powers_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (D : ℤ) (hD : D ≠ 0) (hdiv : ∀ p ∈ S, (p : ℤ) ^ e p ∣ D) :
    (∑ p ∈ S, (e p : ℝ) * Real.log p) ≤ Real.log |(D : ℝ)| := by
  have hprod := prod_prime_powers_dvd S hS e D hdiv
  have hle : (∏ p ∈ S, (p : ℤ) ^ e p) ≤ |D| :=
    Int.le_of_dvd (abs_pos.mpr hD) ((dvd_abs _ _).mpr hprod)
  have hleR : (∏ p ∈ S, (p : ℝ) ^ e p) ≤ |(D : ℝ)| := by exact_mod_cast hle
  have hpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) ^ e p := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.cast_pos.mpr (hS p hp).pos) _
  calc
    _ = Real.log (∏ p ∈ S, (p : ℝ) ^ e p) := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero)
    _ ≤ _ := Real.log_le_log hpos hleR

lemma log_prime_power_add_sum_le (p : ℕ) (hp : p.Prime) (r : ℕ)
    (S : Finset ℕ) (hpS : p ∉ S) (hS : ∀ q ∈ S, q.Prime)
    (e : ℕ → ℕ) (D : ℤ) (hD : D ≠ 0) (hpr : (p : ℤ) ^ r ∣ D)
    (hdiv : ∀ q ∈ S, (q : ℤ) ^ e q ∣ D) :
    (r : ℝ) * Real.log p + (∑ q ∈ S, (e q : ℝ) * Real.log q) ≤
      Real.log |(D : ℝ)| := by
  have he (q) (hq : q ∈ S) : q ≠ p := fun h => hpS (h ▸ hq)
  have hprime (q) (hq : q ∈ insert p S) : q.Prime := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hS q hq
  have hdvd (q) (hq : q ∈ insert p S) :
      (q : ℤ) ^ (if q = p then r else e q) ∣ D := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simpa only [ite_true] using hpr
    · simpa only [if_neg (he q hq)] using hdiv q hq
  have h := sum_log_prime_powers_le (insert p S) hprime
    (fun q => if q = p then r else e q) D hD hdvd
  rw [Finset.sum_insert hpS] at h
  simpa only [ite_true, Finset.sum_congr rfl (fun q hq =>
    show ((if q = p then r else e q : ℕ) : ℝ) * Real.log q =
      (e q : ℝ) * Real.log q by rw [if_neg (he q hq)])] using h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/GlobalDeterminant.lean` -/

namespace Counting

/-- The finitely many primes where the local sextic argument is unavailable. -/
def excludedPrimes (c : ℤ) : Finset ℕ := (6 * c.natAbs).primeFactors

lemma not_mem_excludedPrimes (c : ℤ) (hc : c ≠ 0) (p : ℕ) (hp : p.Prime) :
    p ∉ excludedPrimes c ↔ p.Coprime 6 ∧ ¬ (p : ℤ) ∣ c := by
  have hc' : 6 * c.natAbs ≠ 0 := mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hc)
  simp only [excludedPrimes, Nat.mem_primeFactors, hp, true_and,
    hp.dvd_mul, hp.coprime_iff_not_dvd, Int.natCast_dvd]
  tauto

lemma exists_good_sextic_prime (c : ℤ) (hc : c ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p.Coprime 6 ∧ ¬ (p : ℤ) ∣ c := by
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (6 * c.natAbs + 1)
  have hpos : 0 < 6 * c.natAbs := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hc)
  have hnot : ¬ p ∣ 6 * c.natAbs := by
    intro h
    have hle := Nat.le_of_dvd hpos h
    omega
  have hgood : p ∉ excludedPrimes c := by
    intro h
    exact hnot (Nat.mem_primeFactors.mp h).2.1
  exact ⟨p, hp, (not_mem_excludedPrimes c hc p hp).mp hgood⟩

/-- The integral local exponent with its threshold chosen for the number of
residue classes modulo a given prime. -/
noncomputable def sexticPrimeExponent (p : ℕ) (c : ℤ) (s : ℕ) : ℕ :=
  residueExponent (residueCount p c) s (Nat.sqrt (2 * s / residueCount p c))

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/OptimizedDeterminant.lean` -/

namespace Counting

lemma log_natSqrt_lower (s : ℕ) (hs : 0 < s) :
    Real.log (s : ℝ) / 2 - Real.log 2 ≤ Real.log (Nat.sqrt s : ℝ) := by
  have hm : 0 < Nat.sqrt s := Nat.sqrt_pos.mpr hs
  have hmR : (1 : ℝ) ≤ Nat.sqrt s := by exact_mod_cast hm
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hupper : Real.sqrt (s : ℝ) ≤ 2 * Nat.sqrt s := by
    have h := Real.real_sqrt_le_nat_sqrt_succ (a := s)
    linarith
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr hsR) hupper
  rw [Real.log_sqrt hsR.le, Real.log_mul (by norm_num) (by positivity)] at hlog
  linarith

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/VanishingDeterminant.lean` -/

namespace Counting

noncomputable def sexticIndex (n : ℕ) :
    Fin (Fintype.card (SexticMonomial n)) ≃ SexticMonomial n :=
  (Fintype.equivFin (SexticMonomial n)).symm

def sexticWeight (n : ℕ) : ℕ := ∑ a : SexticMonomial n, sexticDegree a

noncomputable def sexticEvaluationMatrix (n : ℕ)
    (z : Fin (Fintype.card (SexticMonomial n)) → Fin 3 → ℤ) :
    Matrix (Fin (Fintype.card (SexticMonomial n))) (Fin (Fintype.card (SexticMonomial n))) ℤ :=
  Matrix.of fun i j => MvPolynomial.eval (z j) (sexticPolynomial (sexticIndex n i))

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/DegreeChoice.lean` -/

namespace Counting

lemma sextic_size_bounds (n : ℕ) (hn : 100000 ≤ n) :
    let s : ℝ := Fintype.card (SexticMonomial n)
    let t : ℝ := sexticWeight n
    3 * (n : ℝ) ^ 2 ≤ s ∧ s ≤ 4 * (n : ℝ) ^ 2 ∧
      t ≤ (2001 : ℝ) / 1000 * (n : ℝ) ^ 3 := by
  intro s t
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : s = 3 * (n : ℝ) ^ 2 + 24 * n + 56 := by
    dsimp only [s]
    exact_mod_cast card_sexticMonomial n
  have ht : 2 * t = 4 * (n : ℝ) ^ 3 + 57 * (n : ℝ) ^ 2 + 263 * n + 420 := by
    dsimp only [t, sexticWeight]
    exact_mod_cast sum_sexticDegree n
  have hcubic : (100000 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hnR (sq_nonneg (n : ℝ))
    nlinarith only [h]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith

lemma scalar_sextic_size_inequality (x s t B C : ℝ)
    (hx : 100000 ≤ x) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hsL : 3 * x ^ 2 ≤ s) (hsU : s ≤ 4 * x ^ 2)
    (ht : t ≤ (2001 : ℝ) / 1000 * x ^ 3)
    (hlogx : 1000 * (C + 1) ≤ Real.log x)
    (hlogB : Real.log B ≤ (100 : ℝ) / 41 * Real.log x) :
    s * Real.log s + t * Real.log B <
      Real.sqrt 2 / 3 * s * Real.sqrt s * Real.log s - C * s * Real.sqrt s := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < s := by nlinarith
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogsL : 2 * Real.log x ≤ Real.log s := by
    have h := Real.log_le_log (pow_pos hx0 2) (show x ^ 2 ≤ s by nlinarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogsU : Real.log s ≤ 3 * Real.log x := by
    have h := Real.log_le_log hs0 hsU
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx0.ne'), Real.log_pow] at h
    have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show 4 ≤ x by linarith)
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have hrL : (1732 : ℝ) / 1000 * x ≤ Real.sqrt s := by
    apply (Real.le_sqrt (by positivity) hs0.le).mpr
    nlinarith
  have hrU : Real.sqrt s ≤ 2 * x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have h2 : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hpos := Real.sqrt_nonneg 2
    nlinarith
  have hlead :
      (489 : ℝ) / 100 * x ^ 3 * Real.log x ≤
        Real.sqrt 2 / 3 * s * Real.sqrt s * Real.log s := by
    have hprod :
        ((1414 : ℝ) / 3000) * (3 * x ^ 2) *
          ((1732 : ℝ) / 1000 * x) * (2 * Real.log x) ≤
        Real.sqrt 2 / 3 * s * Real.sqrt s * Real.log s := by
      have hcoef : (1414 : ℝ) / 3000 ≤ Real.sqrt 2 / 3 := by linarith
      have hfirst := mul_le_mul hcoef hsL (by positivity) (by positivity)
      have hsecond := mul_le_mul hfirst hrL (by positivity) (by positivity)
      exact mul_le_mul hsecond hlogsL (by positivity) (by positivity)
    have hnonneg : 0 ≤ x ^ 3 * Real.log x := by positivity
    nlinarith only [hprod, hnonneg]
  have hroots : s * Real.sqrt s ≤ 8 * x ^ 3 := by
    have h := mul_le_mul hsU hrU (Real.sqrt_nonneg s) (by positivity)
    nlinarith only [h]
  have hlogs : s * Real.log s ≤ (1 : ℝ) / 1000 * x ^ 3 * Real.log x := by
    have hprod := mul_le_mul hsU hlogsU (by linarith : 0 ≤ Real.log s) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (show (12000 : ℝ) ≤ x by linarith)
      (show 0 ≤ x ^ 2 * Real.log x by positivity)
    nlinarith only [hprod, hmul]
  have htlog := mul_le_mul ht hlogB hlogB0 (by positivity)
  have hupper : s * Real.log s + t * Real.log B ≤
      ((489 : ℝ) / 100 - 1 / 125) * x ^ 3 * Real.log x := by
    have hnonneg : 0 ≤ x ^ 3 * Real.log x := by positivity
    nlinarith only [hlogs, htlog, hnonneg]
  have hCroots := mul_le_mul_of_nonneg_left hroots hC
  have hgap : 8 * C * x ^ 3 < (1 : ℝ) / 125 * x ^ 3 * Real.log x := by
    have hsmall : 8 * C < Real.log x / 125 := by linarith
    have h := mul_lt_mul_of_pos_left hsmall (pow_pos hx0 3)
    nlinarith only [h]
  nlinarith only [hupper, hlead, hCroots, hgap]

/-- Explicit sufficient numerical conditions for all the evaluation
determinants to vanish; no asymptotic estimate is left as a hypothesis. -/
theorem sextic_size_inequality (n : ℕ) (hn : 100000 ≤ n) (B C : ℝ)
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hlogn : 1000 * (C + 1) ≤ Real.log (n : ℝ))
    (hlogB : Real.log B ≤ (100 : ℝ) / 41 * Real.log n) :
    let s := Fintype.card (SexticMonomial n)
    (s : ℝ) * Real.log s + sexticWeight n * Real.log B <
      Real.sqrt 2 / 3 * s * Real.sqrt s * Real.log s - C * s * Real.sqrt s := by
  intro s
  obtain ⟨hsL, hsU, ht⟩ := sextic_size_bounds n hn
  exact scalar_sextic_size_inequality n s (sexticWeight n) B C (by exact_mod_cast hn)
    hC hB hsL hsU ht hlogn hlogB

/-- The numerical threshold is met by a degree of order `B^(41/100)`.
The multiplicative constant can depend on the fixed surface. -/
theorem exists_sextic_degree_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B → ∃ n : ℕ,
      100000 ≤ n ∧ (n : ℝ) + 5 ≤ K * B ^ ((41 : ℝ) / 100) ∧
      let s := Fintype.card (SexticMonomial n)
      (s : ℝ) * Real.log s + sexticWeight n * Real.log B <
        Real.sqrt 2 / 3 * s * Real.sqrt s * Real.log s - C * s * Real.sqrt s := by
  let K := max 100000 (Real.exp (1000 * (C + 1)))
  have hK : 100000 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  refine ⟨K + 6, by positivity, ?_⟩
  intro B hB
  have hB0 : 0 < B := by linarith
  let b := B ^ ((41 : ℝ) / 100)
  have hb : 1 ≤ b := Real.one_le_rpow hB (by norm_num)
  have hb0 : 0 < b := by linarith
  let n := ⌈K * b⌉₊
  have hceil : K * b ≤ (n : ℝ) := Nat.le_ceil _
  have hKle : K ≤ (n : ℝ) :=
    (le_mul_of_one_le_right hK0.le hb).trans hceil
  have hn : 100000 ≤ n := by exact_mod_cast hK.trans hKle
  have hdegree : (n : ℝ) + 5 ≤ (K + 6) * b := by
    have hu : (n : ℝ) < K * b + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [hu, hb]
  refine ⟨n, hn, hdegree, sextic_size_inequality n hn B C hC hB ?_ ?_⟩
  · have he : Real.exp (1000 * (C + 1)) ≤ (n : ℝ) :=
      (le_max_right _ _).trans hKle
    have hlog := Real.log_le_log (Real.exp_pos _) he
    simpa only [Real.log_exp] using hlog
  · have hbn : b ≤ (n : ℝ) :=
      (le_mul_of_one_le_left hb0.le (by linarith : 1 ≤ K)).trans hceil
    have hlog := Real.log_le_log hb0 hbn
    dsimp only [b] at hlog
    rw [Real.log_rpow hB0] at hlog
    linarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/AuxiliaryPolynomial.lean` -/

namespace Counting

lemma exists_sextic_combination_of_det_eq_zero (n : ℕ) (S : Finset (Fin 3 → ℤ))
    (hdet : ∀ z : Fin (Fintype.card (SexticMonomial n)) → Fin 3 → ℤ,
      (∀ j, z j ∈ S) → (sexticEvaluationMatrix n z).det = 0) :
    ∃ v : SexticMonomial n → ℤ, (∃ a, v a ≠ 0) ∧
      ∀ z ∈ S, MvPolynomial.eval z (sexticCombination v) = 0 := by
  classical
  let s := Fintype.card (SexticMonomial n)
  let V : ↥S → Fin s → ℤ := fun z i =>
    MvPolynomial.eval z.val (sexticPolynomial (sexticIndex n i))
  have hdet' (f : Fin s → ↥S) : (Matrix.of fun i j => V (f i) j).det = 0 := by
    change (sexticEvaluationMatrix n (fun j => (f j).val)).transpose.det = 0
    rw [Matrix.det_transpose]
    exact hdet _ (fun j => (f j).property)
  obtain ⟨w, ⟨i, hi⟩, hw⟩ := exists_integer_kernel_of_det_eq_zero V hdet'
  let v : SexticMonomial n → ℤ := fun a => w ((sexticIndex n).symm a)
  refine ⟨v, ⟨sexticIndex n i, by simpa only [v, Equiv.symm_apply_apply] using hi⟩, ?_⟩
  intro z hz
  rw [eval_sexticCombination]
  have hsum := (sexticIndex n).sum_comp
    (fun a => v a * MvPolynomial.eval z (sexticPolynomial a))
  rw [← hsum]
  simpa only [v, Equiv.symm_apply_apply, V] using hw ⟨z, hz⟩

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CongruenceDegree.lean` -/

namespace Counting

lemma sextic_log_coefficient_bound (n : ℕ) (hn : 100000 ≤ n) :
    let s : ℝ := Fintype.card (SexticMonomial n)
    (100 : ℝ) / 41 * sexticWeight n + 3 * s ≤
      2 * (Real.sqrt 2 / 3 * s * Real.sqrt s) := by
  intro s
  obtain ⟨hsL, hsU, ht⟩ := sextic_size_bounds n hn
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 < s := by dsimp only [s]; nlinarith
  have hrL : (1732 : ℝ) / 1000 * n ≤ Real.sqrt s := by
    apply (Real.le_sqrt (by positivity) hs0.le).mpr
    dsimp only [s]
    nlinarith
  have hcoef : (2828 : ℝ) / 3000 ≤ 2 * Real.sqrt 2 / 3 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hpos := Real.sqrt_nonneg 2
    nlinarith
  have hprod := mul_le_mul (mul_le_mul hcoef hsL (by positivity) (by positivity))
    hrL (by positivity) (by positivity)
  have hcubic : (100000 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hnR (sq_nonneg (n : ℝ))
    nlinarith only [h]
  dsimp only [s] at hprod ⊢
  nlinarith only [hprod, hcubic, hsU, ht, pow_nonneg hn0.le 3]

/-- The global degree choice remains valid after dividing the degree by a
modulus `q`, as long as `1 <= q <= B^(41/100)`. -/
theorem exists_sextic_congruence_degree_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B q : ℝ), 1 ≤ B → 1 ≤ q →
      q ≤ B ^ ((41 : ℝ) / 100) → ∃ n : ℕ,
      (n : ℝ) + 5 ≤ K * B ^ ((41 : ℝ) / 100) / q ∧
      let s := Fintype.card (SexticMonomial n)
      (s : ℝ) * Real.log s + sexticWeight n * Real.log B <
        Real.sqrt 2 / 3 * s * Real.sqrt s * (Real.log s + 2 * Real.log q) -
          C * s * Real.sqrt s - 3 * s * Real.log q := by
  obtain ⟨K, hK, hdegree⟩ := exists_sextic_degree_bound C hC
  refine ⟨K, hK, ?_⟩
  intro B q hB hq hqB
  have hB0 : 0 < B := by linarith
  have hq0 : 0 < q := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hqlog : Real.log q ≤ (41 : ℝ) / 100 * Real.log B := by
    have h := Real.log_le_log hq0 hqB
    rwa [Real.log_rpow hB0] at h
  let b := Real.exp (Real.log B - (100 : ℝ) / 41 * Real.log q)
  have hb : 1 ≤ b := Real.one_le_exp_iff.mpr (by linarith)
  have hb0 : 0 < b := by linarith
  have hlogb : Real.log b = Real.log B - (100 : ℝ) / 41 * Real.log q := Real.log_exp _
  have heq : b ^ ((41 : ℝ) / 100) = B ^ ((41 : ℝ) / 100) / q := by
    apply Real.log_injOn_pos (Real.rpow_pos_of_pos hb0 _)
      (div_pos (Real.rpow_pos_of_pos hB0 _) hq0)
    rw [Real.log_rpow hb0, hlogb, Real.log_div (by positivity) hq0.ne',
      Real.log_rpow hB0]
    ring
  obtain ⟨n, hn, hd, hsmall⟩ := hdegree b hb
  refine ⟨n, ?_, ?_⟩
  · rw [heq] at hd
    simpa only [mul_div_assoc] using hd
  · have hcoef := mul_le_mul_of_nonneg_right (sextic_log_coefficient_bound n hn) hlogq
    rw [hlogb] at hsmall
    dsimp only at hcoef hsmall ⊢
    nlinarith only [hsmall, hcoef]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/LocalExponent.lean` -/

namespace Counting

/-- An explicit version of the leading `2√2/3 · s^(3/2)` local exponent,
with a linear error. No asymptotic or point-counting hypothesis is used. -/
theorem localExponent_lower_bound (s : ℕ) :
    (2 : ℝ) / 3 * s * Real.sqrt (2 * s) - 3 * s ≤
      (localExponent s (Nat.sqrt (2 * s)) : ℝ) := by
  let m := Nat.sqrt (2 * s)
  let K := m * (m + 1) * (m + 2) / 6
  have hn : m * s ≤ localExponent s m + K := by
    dsimp only [localExponent, K]
    omega
  have hk : 6 * K ≤ m * (m + 1) * (m + 2) := by
    dsimp only [K]
    omega
  have hnR : (m : ℝ) * s ≤ (localExponent s m : ℝ) + K := by exact_mod_cast hn
  have hkR : (6 : ℝ) * K ≤ (m : ℝ) * (m + 1) * (m + 2) := by exact_mod_cast hk
  have hm2 : (m : ℝ) ^ 2 ≤ 2 * s := by
    have h := Nat.sqrt_le (2 * s)
    change m * m ≤ 2 * s at h
    rw [pow_two]
    exact_mod_cast h
  have hm1 : (m : ℝ) ≤ 2 * s := by exact_mod_cast Nat.sqrt_le_self (2 * s)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hm3 : (m : ℝ) ^ 3 ≤ 2 * m * s := by
    have h := mul_le_mul_of_nonneg_left hm2 hm0
    nlinarith
  have hroot : Real.sqrt (2 * (s : ℝ)) ≤ (m : ℝ) + 1 := by
    have h := (Real.real_sqrt_lt_nat_sqrt_succ (a := 2 * s)).le
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hrootmul : 2 * (s : ℝ) * Real.sqrt (2 * s) ≤ 2 * s * ((m : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hroot (by positivity)
  have hmain : (4 : ℝ) * m * s ≤ 6 * (localExponent s m : ℝ) + 6 * s + 2 * m := by
    nlinarith
  change (2 : ℝ) / 3 * s * Real.sqrt (2 * s) - 3 * s ≤ (localExponent s m : ℝ)
  nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/GlobalCongruence.lean` -/

namespace Counting

/-- The contribution from a prescribed prime-power class is added to the
global contributions from all other primes, without counting any prime twice. -/
theorem exists_global_det_lower_congruence (c : ℤ) (hc : c ≠ 0)
    (p : ℕ) [Fact p.Prime] (h6 : p.Coprime 6) (hpc : ¬ (p : ℤ) ∣ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N s r : ℕ), 1 ≤ N → 0 < s →
      ∀ (center : Fin 3 → ℤ),
      center 0 ^ 6 + center 1 ^ 6 - center 2 ^ 6 = c →
      ∀ (z : Fin s → Fin 3 → ℤ),
      (∀ j k, (p : ℤ) ^ r ∣ z j k - center k) →
      (∀ j, z j 0 ^ 6 + z j 1 ^ 6 - z j 2 ^ 6 = c) →
      ∀ (F : Fin s → MvPolynomial (Fin 3) ℤ),
      (Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) ≠ 0) →
      (2 : ℝ) / 3 * s * Real.sqrt (2 * s) * (Real.log N + r * Real.log p - C) -
        3 * s * (Real.log 4 * N + r * Real.log p) ≤
      Real.log |((Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) : ℤ) : ℝ)| := by
  obtain ⟨C₀, hC₀, hCsum⟩ := exists_reciprocal_sqrt_prime_bound
  let E := insert p (excludedPrimes c)
  let B : ℝ := ∑ q ∈ E, Real.log q / (q : ℝ)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun q _ =>
    div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))
  refine ⟨C₀ + B, by positivity, ?_⟩
  intro N s r hN hs center hcenter z hres hz F hD
  let S := Nat.primesLE N \ E
  let q : ℕ → ℝ := fun l => residueCount l c
  let A : ℝ := (2 : ℝ) / 3 * s * Real.sqrt (2 * s)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hprime (l : ℕ) (hl : l ∈ S) : l.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hl).1).2
  have hpS : p ∉ S := by simp [S, E]
  have hqpos (l : ℕ) (hl : l ∈ S) : 0 < residueCount l c := by
    let : Fact l.Prime := ⟨hprime l hl⟩
    exact residueCount_pos_of_point l c (z ⟨0, hs⟩) (hz ⟨0, hs⟩)
  have hq (l : ℕ) (hl : l ∈ S) :
      0 < q l ∧ q l ≤ (l : ℝ) ^ 2 + 343 * l * Real.sqrt l := by
    let : Fact l.Prime := ⟨hprime l hl⟩
    refine ⟨Nat.cast_pos.mpr (hqpos l hl), ?_⟩
    dsimp only [q]
    rw [residueCount_eq]
    exact sexticResidues_card_upper l c
  have hweight := hCsum N hN E q hq
  have hexp (l : ℕ) (hl : l ∈ S) :
      A * (Real.log l / Real.sqrt (q l)) - 3 * s * Real.log l ≤
        (sexticPrimeExponent l c s : ℝ) * Real.log l := by
    have h := residueExponent_lower_bound (residueCount l c) s (hqpos l hl)
    rw [Real.sqrt_div (by positivity)] at h
    have hmul := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg l)
    dsimp only [A, q, sexticPrimeExponent]
    convert hmul using 1 <;> first | rfl | ring
  have hexpsum :
      A * (∑ l ∈ S, Real.log l / Real.sqrt (q l)) -
        3 * s * (∑ l ∈ S, Real.log l) ≤
      ∑ l ∈ S, (sexticPrimeExponent l c s : ℝ) * Real.log l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hexp
  have hlogs : (∑ l ∈ S, Real.log l) ≤ Real.log 4 * N := by
    calc
      _ ≤ ∑ l ∈ Nat.primesLE N, Real.log l :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun l _ _ => Real.log_natCast_nonneg l)
      _ = Chebyshev.theta N := (Chebyshev.theta_eq_sum_primesLE_log N).symm
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
  have hdiv (l : ℕ) (hl : l ∈ S) :
      (l : ℤ) ^ sexticPrimeExponent l c s ∣
        Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) := by
    let : Fact l.Prime := ⟨hprime l hl⟩
    have hnot : l ∉ excludedPrimes c := fun h =>
      (Finset.mem_sdiff.mp hl).2 (Finset.mem_insert_of_mem h)
    have hgood := (not_mem_excludedPrimes c hc l (hprime l hl)).mp hnot
    have h := pow_dvd_sextic_eval_det_all l hgood.1 c hgood.2 z hz F
      (Nat.sqrt (2 * s / residueCount l c))
    rw [← residueCount_eq] at h
    exact h
  have hpr := prime_pow_dvd_sextic_eval_det p r h6 c hpc center hcenter z hres hz F
    (Nat.sqrt (2 * s))
  have hdet := log_prime_power_add_sum_le p Fact.out
    (r * localExponent s (Nat.sqrt (2 * s))) S hpS hprime
    (fun l => sexticPrimeExponent l c s) _ hD hpr hdiv
  have hlocal := mul_le_mul_of_nonneg_right (localExponent_lower_bound s)
    (show 0 ≤ (r : ℝ) * Real.log p by positivity)
  have hweight' : Real.log N - (C₀ + B) ≤
      ∑ l ∈ S, Real.log l / Real.sqrt (q l) := by
    dsimp only [B]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hweight' hA
  have hlogscaled := mul_le_mul_of_nonneg_left hlogs (show (0 : ℝ) ≤ 3 * s by positivity)
  push_cast only [Nat.cast_mul] at hdet
  change A * (Real.log N + r * Real.log p - (C₀ + B)) -
    3 * s * (Real.log 4 * N + r * Real.log p) ≤ _
  apply le_trans ?_ hdet
  change (A - 3 * s) * ((r : ℝ) * Real.log p) ≤ _ at hlocal
  nlinarith only [hscaled, hlogscaled, hexpsum, hlocal]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/OptimizedCongruence.lean` -/

namespace Counting

theorem exists_global_det_lower_sqrt_congruence (c : ℤ) (hc : c ≠ 0)
    (p : ℕ) [Fact p.Prime] (h6 : p.Coprime 6) (hpc : ¬ (p : ℤ) ∣ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s r : ℕ), 0 < s →
      ∀ (center : Fin 3 → ℤ),
      center 0 ^ 6 + center 1 ^ 6 - center 2 ^ 6 = c →
      ∀ (z : Fin s → Fin 3 → ℤ),
      (∀ j k, (p : ℤ) ^ r ∣ z j k - center k) →
      (∀ j, z j 0 ^ 6 + z j 1 ^ 6 - z j 2 ^ 6 = c) →
      ∀ (F : Fin s → MvPolynomial (Fin 3) ℤ),
      (Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) ≠ 0) →
      Real.sqrt 2 / 3 * s * Real.sqrt s * (Real.log s + 2 * r * Real.log p) -
        C * s * Real.sqrt s - 3 * s * r * Real.log p ≤
      Real.log |((Matrix.det (Matrix.of fun i j => MvPolynomial.eval (z j) (F i)) : ℤ) : ℝ)| := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_global_det_lower_congruence c hc p h6 hpc
  let C := (2 : ℝ) / 3 * Real.sqrt 2 * (C₀ + Real.log 2) + 3 * Real.log 4
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro s r hs center hcenter z hres hz F hD
  have hm : 1 ≤ Nat.sqrt s := Nat.sqrt_pos.mpr hs
  have h := hbound (Nat.sqrt s) s r hm hs center hcenter z hres hz F hD
  have hroot : Real.sqrt (2 * (s : ℝ)) = Real.sqrt 2 * Real.sqrt s :=
    Real.sqrt_mul (by norm_num) _
  let A := (2 : ℝ) / 3 * s * Real.sqrt (2 * s)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hlog : A * (Real.log (s : ℝ) / 2 - Real.log 2 + r * Real.log p - C₀) ≤
      A * (Real.log (Nat.sqrt s : ℝ) + r * Real.log p - C₀) := by
    apply mul_le_mul_of_nonneg_left _ hA
    linarith only [log_natSqrt_lower s hs]
  have hcut : 3 * Real.log 4 * s * (Nat.sqrt s : ℝ) ≤
      3 * Real.log 4 * s * Real.sqrt s :=
    mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)
  calc
    _ = A * (Real.log (s : ℝ) / 2 - Real.log 2 + r * Real.log p - C₀) -
        3 * Real.log 4 * s * Real.sqrt s - 3 * s * r * Real.log p := by
      dsimp only [A, C]
      rw [hroot]
      ring
    _ ≤ A * (Real.log (Nat.sqrt s : ℝ) + r * Real.log p - C₀) -
        3 * s * (Real.log 4 * Nat.sqrt s + r * Real.log p) := by
      nlinarith only [hlog, hcut]
    _ ≤ _ := h

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/CongruenceAuxiliary.lean` -/

namespace Counting

theorem exists_sextic_congruence_auxiliary (c : ℤ) (hc : c ≠ 0)
    (p : ℕ) [Fact p.Prime] (h6 : p.Coprime 6) (hpc : ¬ (p : ℤ) ∣ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℝ) (r : ℕ), 1 ≤ B →
      (p : ℝ) ^ r ≤ B ^ ((41 : ℝ) / 100) →
      ∀ (center : Fin 3 → ℤ), center 0 ^ 6 + center 1 ^ 6 - center 2 ^ 6 = c →
      ∃ P : MvPolynomial (Fin 3) ℤ, P ≠ 0 ∧ P.degreeOf 2 ≤ 5 ∧
        (P.totalDegree : ℝ) ≤ K * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ r ∧
        ¬ sexticSurface c ∣ P ∧
        ∀ z : Fin 3 → ℤ, z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c →
          (∀ k, |(z k : ℝ)| ≤ B) → (∀ k, (p : ℤ) ^ r ∣ z k - center k) →
          MvPolynomial.eval z P = 0 := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_global_det_lower_sqrt_congruence c hc p h6 hpc
  obtain ⟨K, hK, hdegree⟩ := exists_sextic_congruence_degree_bound C hC
  refine ⟨K, hK, ?_⟩
  intro B r hB hqB center hcenter
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hq1 : (1 : ℝ) ≤ (p : ℝ) ^ r := one_le_pow₀ hp1
  obtain ⟨n, hn, hsmall⟩ := hdegree B ((p : ℝ) ^ r) hB hq1 hqB
  let s := Fintype.card (SexticMonomial n)
  let S := (sexticBox c B).filter (fun z => ∀ k, (p : ℤ) ^ r ∣ z k - center k)
  have hdet (z : Fin s → Fin 3 → ℤ) (hz : ∀ j, z j ∈ S) :
      (sexticEvaluationMatrix n z).det = 0 := by
    by_contra hD
    have hpoints (j) := (mem_sexticBox c B (z j)).mp (Finset.mem_filter.mp (hz j)).1
    have hres (j k) := (Finset.mem_filter.mp (hz j)).2 k
    have hs : 0 < s := by dsimp only [s]; rw [card_sexticMonomial]; omega
    let M := sexticEvaluationMatrix n z
    let φ : ℤ →+* ℝ := Int.castRingHom ℝ
    let Mr : Matrix (Fin s) (Fin s) ℝ := M.map φ
    have hmap : (M.det : ℝ) = Mr.det := φ.map_det M
    have hMr : Mr.det ≠ 0 := by rw [← hmap]; exact_mod_cast hD
    have hentry (i j : Fin s) : |Mr i j| ≤ B ^ sexticDegree (sexticIndex n i) :=
      abs_eval_sexticPolynomial_le (sexticIndex n i) (z j) B
        (by linarith) (hpoints j).2
    have hw : (∑ i : Fin s, sexticDegree (sexticIndex n i)) = sexticWeight n :=
      (sexticIndex n).sum_comp sexticDegree
    have hupp := log_abs_det_le hs Mr hMr B (by linarith)
      (fun i => sexticDegree (sexticIndex n i)) hentry
    rw [← hmap, hw] at hupp
    have hlow := hbound s r hs center hcenter z hres (fun j => (hpoints j).1)
      (fun i => sexticPolynomial (sexticIndex n i)) hD
    rw [Real.log_pow] at hsmall
    have hsmall' : (s : ℝ) * Real.log s + sexticWeight n * Real.log B <
        Real.sqrt 2 / 3 * s * Real.sqrt s * (Real.log s + 2 * r * Real.log p) -
          C * s * Real.sqrt s - 3 * s * r * Real.log p := by
      convert hsmall using 1
      ring
    exact (not_lt_of_ge hupp) (hsmall'.trans_le hlow)
  obtain ⟨v, hv, heval⟩ := exists_sextic_combination_of_det_eq_zero n S hdet
  refine ⟨sexticCombination v, sexticCombination_ne_zero v hv,
    degreeOf_sexticCombination v, ?_, sexticSurface_not_dvd_combination c v hv, ?_⟩
  · have hd : ((sexticCombination v).totalDegree : ℝ) ≤ (n : ℝ) + 5 := by
      exact_mod_cast totalDegree_sexticCombination v
    exact hd.trans hn
  · intro z hz hheight hres
    exact heval z (Finset.mem_filter.mpr ⟨(mem_sexticBox c B z).mpr ⟨hz, hheight⟩, hres⟩)

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/RootCongruence.lean` -/

namespace Counting

lemma prime_pow_dvd_sub_of_sixth_pow_congr (p : ℕ) [Fact p.Prime]
    (h6 : p.Coprime 6) (x y : ℤ) (hx : ¬ (p : ℤ) ∣ x)
    (hxy : (p : ℤ) ∣ x - y) (r : ℕ)
    (hpow : (p : ℤ) ^ r ∣ x ^ 6 - y ^ 6) : (p : ℤ) ^ r ∣ x - y := by
  have hp : p.Prime := Fact.out
  have hcast : (x : ZMod p) = (y : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub y x p).mpr hxy |>.symm
  have hx0 : (x : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).not.mpr hx
  have h60 : (6 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (6 : ℤ) p).mp (by simpa using h)
    have hnot : ¬ p ∣ 6 := hp.coprime_iff_not_dvd.mp h6
    exact hnot (by exact_mod_cast hdiv)
  have hQcast : ((sixthQuotient x y : ℤ) : ZMod p) = 6 * (x : ZMod p) ^ 5 := by
    simp only [sixthQuotient, Int.cast_add, Int.cast_mul, Int.cast_pow, ← hcast]
    ring
  have hQ : ¬ (p : ℤ) ∣ sixthQuotient x y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hQcast]
    exact mul_ne_zero h60 (pow_ne_zero _ hx0)
  have hcop : IsCoprime (p : ℤ) (sixthQuotient x y) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (Int.natCast_dvd.not.mp hQ)
  apply hcop.pow_left.dvd_of_dvd_mul_right
  rwa [sixthQuotient_identity]

lemma sextic_has_nondvd_coordinate (p : ℕ) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c)
    (z : Fin 3 → ℤ) (hz : z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c) :
    ∃ k, ¬ (p : ℤ) ∣ z k := by
  by_contra h
  push Not at h
  have hzq : (z 0 : ZMod p) ^ 6 + (z 1 : ZMod p) ^ 6 - (z 2 : ZMod p) ^ 6 = c := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_pow] using
      congrArg (fun t : ℤ => (t : ZMod p)) hz
  have hzero (k) : (z k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)
  simp only [hzero, zero_pow (by decide : 6 ≠ 0), add_zero, sub_self] at hzq
  exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzq.symm)

/-- Within a fixed residue class modulo `p`, two free coordinates determine
the remaining coordinate modulo `p^r`, provided that coordinate is a unit. -/
lemma sextic_chart_congruence (p : ℕ) [Fact p.Prime] (h6 : p.Coprime 6)
    (r : ℕ) (c : ℤ) (z w : Fin 3 → ℤ)
    (hz : z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c)
    (hw : w 0 ^ 6 + w 1 ^ 6 - w 2 ^ 6 = c)
    (k : Fin 3) (hk : ¬ (p : ℤ) ∣ z k)
    (hres : ∀ j, (z j : ZMod p) = (w j : ZMod p))
    (hfree : ∀ j, j ≠ k → (z j : ZMod (p ^ r)) = (w j : ZMod (p ^ r))) :
    ∀ j, (z j : ZMod (p ^ r)) = (w j : ZMod (p ^ r)) := by
  have hzq : (z 0 : ZMod (p ^ r)) ^ 6 + (z 1 : ZMod (p ^ r)) ^ 6 -
      (z 2 : ZMod (p ^ r)) ^ 6 = c := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_pow] using
      congrArg (fun t : ℤ => (t : ZMod (p ^ r))) hz
  have hwq : (w 0 : ZMod (p ^ r)) ^ 6 + (w 1 : ZMod (p ^ r)) ^ 6 -
      (w 2 : ZMod (p ^ r)) ^ 6 = c := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_pow] using
      congrArg (fun t : ℤ => (t : ZMod (p ^ r))) hw
  have heq : (z k : ZMod (p ^ r)) ^ 6 = (w k : ZMod (p ^ r)) ^ 6 := by
    fin_cases k
    · change (z 0 : ZMod (p ^ r)) ^ 6 = (w 0 : ZMod (p ^ r)) ^ 6
      rw [hfree 1 (by decide), hfree 2 (by decide)] at hzq
      linear_combination hzq - hwq
    · change (z 1 : ZMod (p ^ r)) ^ 6 = (w 1 : ZMod (p ^ r)) ^ 6
      rw [hfree 0 (by decide), hfree 2 (by decide)] at hzq
      linear_combination hzq - hwq
    · change (z 2 : ZMod (p ^ r)) ^ 6 = (w 2 : ZMod (p ^ r)) ^ 6
      rw [hfree 0 (by decide), hfree 1 (by decide)] at hzq
      linear_combination hwq - hzq
  have hpow : (p : ℤ) ^ r ∣ z k ^ 6 - w k ^ 6 := by
    have hzero : ((z k ^ 6 - w k ^ 6 : ℤ) : ZMod (p ^ r)) = 0 := by
      push_cast
      exact sub_eq_zero.mpr heq
    simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hxy : (p : ℤ) ∣ z k - w k :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hres k).symm
  have hlast := prime_pow_dvd_sub_of_sixth_pow_congr p h6 (z k) (w k) hk hxy r hpow
  intro j
  by_cases hj : j = k
  · subst j
    apply ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ?_).symm
    simpa only [Nat.cast_pow] using hlast
  · exact hfree j hj

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/ResidueImage.lean` -/

namespace Counting

noncomputable def sexticResidueImage (p r : ℕ) (S : Finset (Fin 3 → ℤ)) :
    Finset (Fin 3 → ZMod (p ^ r)) := by
  classical
  exact S.image (fun z k => (z k : ZMod (p ^ r)))

/-- A bound with a constant depending on the fixed prime is enough for the
nested residue-class construction. No Hensel existence theorem is needed. -/
theorem card_sexticResidueImage_le (p : ℕ) [Fact p.Prime] (h6 : p.Coprime 6)
    (r : ℕ) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ z ∈ S, z 0 ^ 6 + z 1 ^ 6 - z 2 ^ 6 = c) :
    (sexticResidueImage p r S).card ≤ 3 * p ^ 3 * (p ^ r) ^ 2 := by
  classical
  let T := sexticResidueImage p r S
  have hrep (a : ↥T) : ∃ z ∈ S, (fun k => (z k : ZMod (p ^ r))) = a.val :=
    Finset.mem_image.mp a.property
  choose z hz heq using hrep
  have hunit (a : ↥T) : ∃ k, ¬ (p : ℤ) ∣ z a k :=
    sextic_has_nondvd_coordinate p c hc (z a) (hS _ (hz a))
  choose k hk using hunit
  let f : ↥T → (Fin 3 → ZMod p) × Fin 3 × (Fin 2 → ZMod (p ^ r)) := fun a =>
    (fun j => (z a j : ZMod p), k a, fun j => (z a ((k a).succAbove j) : ZMod (p ^ r)))
  have hinj : Function.Injective f := by
    intro a b hab
    have hres := congrArg Prod.fst hab
    have hrest := congrArg Prod.snd hab
    have hkab : k a = k b := congrArg Prod.fst hrest
    have hfree : ∀ j, j ≠ k a →
        (z a j : ZMod (p ^ r)) = (z b j : ZMod (p ^ r)) := by
      intro j hj
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj
      have h := congrFun (congrArg Prod.snd hrest) i
      change (z a ((k a).succAbove i) : ZMod (p ^ r)) =
        (z b ((k b).succAbove i) : ZMod (p ^ r)) at h
      simpa only [← hkab, hi] using h
    have h := sextic_chart_congruence p h6 r c (z a) (z b)
      (hS _ (hz a)) (hS _ (hz b)) (k a) (hk a) (fun j => congrFun hres j) hfree
    apply Subtype.ext
    rw [← heq a, ← heq b]
    exact funext h
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, mul_comm, mul_left_comm, mul_assoc] using hcard

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/AuxiliaryCover.lean` -/

namespace Counting

lemma prime_power_depth (p : ℕ) (hp : p.Prime) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ r : ℕ, (p : ℝ) ^ r ≤ Q ∧ Q < (p : ℝ) ^ (r + 1) ∧
      (r : ℝ) ≤ Real.log Q / Real.log p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨r, hr, hr'⟩ := exists_nat_pow_near hQ hp1
  refine ⟨r, hr, hr', ?_⟩
  apply (le_div_iff₀ (Real.log_pos hp1)).mpr
  have h := Real.log_le_log (pow_pos hp0 r) hr
  simpa only [Real.log_pow] using h

/-- Each occupied prime-power class is contained in one auxiliary hypersurface,
and the degree decreases by the modulus. -/
theorem exists_sextic_class_cover (c : ℤ) (hc : c ≠ 0)
    (p : ℕ) [Fact p.Prime] (h6 : p.Coprime 6) (hpc : ¬ (p : ℤ) ∣ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℝ) (r : ℕ), 1 ≤ B →
      (p : ℝ) ^ r ≤ B ^ ((41 : ℝ) / 100) →
      ∀ a ∈ sexticResidueImage p r (sexticBox c B),
      ∃ P : MvPolynomial (Fin 3) ℤ, P ≠ 0 ∧ P.degreeOf 2 ≤ 5 ∧
        (P.totalDegree : ℝ) ≤ K * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ r ∧
        ¬ sexticSurface c ∣ P ∧
        ∀ z ∈ sexticBox c B, (fun k => (z k : ZMod (p ^ r))) = a →
          MvPolynomial.eval z P = 0 := by
  classical
  obtain ⟨K, hK, haux⟩ := exists_sextic_congruence_auxiliary c hc p h6 hpc
  refine ⟨K, hK, ?_⟩
  intro B r hB hr a ha
  obtain ⟨center, hcenter, hca⟩ := Finset.mem_image.mp ha
  have hcenter' := (mem_sexticBox c B center).mp hcenter
  obtain ⟨P, hP, hlast, hdeg, hdiv, heval⟩ := haux B r hB hr center hcenter'.1
  refine ⟨P, hP, hlast, hdeg, hdiv, ?_⟩
  intro z hz hza
  have hz' := (mem_sexticBox c B z).mp hz
  apply heval z hz'.1 hz'.2
  intro k
  have hcast : (center k : ZMod (p ^ r)) = (z k : ZMod (p ^ r)) :=
    congrFun (hca.trans hza.symm) k
  simpa only [Nat.cast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast

/-- There is an unconditional finite sequence of covers down to bounded
auxiliary degree. This result does not yet count the points on intersections. -/
theorem exists_sextic_refinement_covers (c : ℤ) (hc : c ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B → ∃ r : ℕ,
      (p : ℝ) ^ r ≤ B ^ ((41 : ℝ) / 100) ∧
      B ^ ((41 : ℝ) / 100) < (p : ℝ) ^ (r + 1) ∧
      (r : ℝ) ≤ (41 : ℝ) / 100 * Real.log B / Real.log p ∧
      (∀ t : ℕ, t ≤ r →
        (sexticResidueImage p t (sexticBox c B)).card ≤ 3 * p ^ 3 * (p ^ t) ^ 2 ∧
        ∀ a ∈ sexticResidueImage p t (sexticBox c B),
        ∃ P : MvPolynomial (Fin 3) ℤ, P ≠ 0 ∧ P.degreeOf 2 ≤ 5 ∧
          (P.totalDegree : ℝ) ≤ K * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ t ∧
          ¬ sexticSurface c ∣ P ∧
          ∀ z ∈ sexticBox c B, (fun k => (z k : ZMod (p ^ t))) = a →
            MvPolynomial.eval z P = 0) ∧
      K * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ r < K * p := by
  obtain ⟨p, hp, h6, hpc⟩ := exists_good_sextic_prime c hc
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hK, hcover⟩ := exists_sextic_class_cover c hc p h6 hpc
  refine ⟨p, hp, K, hK, ?_⟩
  intro B hB
  have hB0 : 0 < B := by linarith
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  obtain ⟨r, hr, hr', hlog⟩ := prime_power_depth p hp (B ^ ((41 : ℝ) / 100))
    (Real.one_le_rpow hB (by norm_num))
  refine ⟨r, hr, hr', ?_, ?_, ?_⟩
  · rwa [Real.log_rpow hB0] at hlog
  · intro t ht
    refine ⟨card_sexticResidueImage_le p h6 t c hpc (sexticBox c B)
      (fun z hz => ((mem_sexticBox c B z).mp hz).1), ?_⟩
    exact hcover B t hB ((pow_le_pow_right₀ hp1 ht).trans hr)
  · apply (div_lt_iff₀ (pow_pos hp0 r)).mpr
    have h := mul_lt_mul_of_pos_left hr' hK
    rw [pow_succ] at h
    nlinarith only [h]

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/ResidueCodes.lean` -/

namespace Counting

def residueCode (p r : ℕ) (z : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun k => z k % (p : ℤ) ^ r

lemma residueCode_zero (p : ℕ) (z : Fin 3 → ℤ) : residueCode p 0 z = 0 := by
  ext k
  simp [residueCode]

lemma residueCode_refines (p r : ℕ) (z : Fin 3 → ℤ) :
    residueCode p r (residueCode p (r + 1) z) = residueCode p r z := by
  ext k
  exact Int.emod_emod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ r))

lemma residueCode_eq_iff (p r : ℕ) (z w : Fin 3 → ℤ) :
    residueCode p r z = residueCode p r w ↔
      (fun k => (z k : ZMod (p ^ r))) = (fun k => (w k : ZMod (p ^ r))) := by
  constructor <;> intro h <;> ext k
  · apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr
    simpa only [residueCode, Nat.cast_pow] using congrFun h k
  · have hk := (ZMod.intCast_eq_intCast_iff' _ _ _).mp (congrFun h k)
    simpa only [residueCode, Nat.cast_pow] using hk

lemma card_residueCode_image_le (p r : ℕ) (hp : p ≠ 0) (S : Finset (Fin 3 → ℤ)) :
    (S.image (residueCode p r)).card ≤ (sexticResidueImage p r S).card := by
  classical
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp⟩
  have hrepr (z : Fin 3 → ℤ) :
      residueCode p r z = fun k => ((z k : ZMod (p ^ r)).val : ℤ) := by
    ext k
    simp only [residueCode, ZMod.val_intCast, Nat.cast_pow]
  have himage : S.image (residueCode p r) =
      (sexticResidueImage p r S).image
        (fun (a : Fin 3 → ZMod (p ^ r)) k => ((a k).val : ℤ)) := by
    simp only [sexticResidueImage, Finset.image_image]
    apply Finset.image_congr
    intro z _
    exact hrepr z
  rw [himage]
  exact Finset.card_image_le

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/MultivariateResultant.lean` -/

namespace Geometry

open scoped BigOperators _root_.Polynomial

variable {ι σ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

lemma totalDegree_det_le_of_weights (M : Matrix ι ι (MvPolynomial σ K))
    (a b : ι → ℕ) (N : ℕ) (hsum : (∑ i, a i) ≤ N + ∑ j, b j)
    (hentry : ∀ i j, M i j ≠ 0 → (M i j).totalDegree + b j ≤ a i) :
    M.det.totalDegree ≤ N := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e _
  by_cases hzero : (∏ i, M (e i) i) = 0
  · rw [hzero, smul_zero, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  have hne (i) : M (e i) i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hzero) i (Finset.mem_univ i)
  have hsum' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hentry (e i) i (hne i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp] at hsum'
  rw [Units.smul_def]
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  omega

theorem totalDegree_resultant_le (f g : (MvPolynomial σ K)[X]) (m n d e : ℕ)
    (hm : m ≤ d) (hn : n ≤ e)
    (hf : ∀ j, f.coeff j ≠ 0 → (f.coeff j).totalDegree + j ≤ d)
    (hg : ∀ j, g.coeff j ≠ 0 → (g.coeff j).totalDegree + j ≤ e) :
    (f.resultant g m n).totalDegree ≤ d * e := by
  let a : Fin (m + n) → ℕ := fun i =>
    Fin.addCases (fun j : Fin m => e + j.val) (fun j : Fin n => d + j.val) i
  let b : Fin (m + n) → ℕ := fun j => j.val
  have hcross : m * e + n * d ≤ d * e + m * n := by
    rw [← Nat.sub_add_cancel hm, ← Nat.sub_add_cancel hn]
    nlinarith
  have hsum : (∑ i, a i) ≤ d * e + ∑ j, b j := by
    simp only [a, b, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    nlinarith only [hcross]
  rw [Polynomial.resultant, ← Matrix.det_transpose]
  apply totalDegree_det_le_of_weights _ a b (d * e) hsum
  intro i j hne
  induction i using Fin.addCases with
  | left i =>
      simp only [Polynomial.sylvester, Matrix.transpose_apply, Matrix.of_apply,
        Fin.addCases_left] at hne ⊢
      split_ifs with hij
      · have hcoeff : g.coeff (j.val - i.val) ≠ 0 := by simpa only [if_pos hij] using hne
        have hd := hg _ hcoeff
        have hlow := hij.1
        simp only [a, b, Fin.addCases_left]
        omega
      · exact (hne (if_neg hij)).elim
  | right i =>
      simp only [Polynomial.sylvester, Matrix.transpose_apply, Matrix.of_apply,
        Fin.addCases_right] at hne ⊢
      split_ifs with hij
      · have hcoeff : f.coeff (j.val - i.val) ≠ 0 := by simpa only [if_pos hij] using hne
        have hd := hf _ hcoeff
        have hlow := hij.1
        simp only [a, b, Fin.addCases_right]
        omega
      · exact (hne (if_neg hij)).elim

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SurfaceElimination.lean` -/

namespace Geometry

variable {K : Type*} [Field K]

lemma eval_finSuccEquiv_three (P : MvPolynomial (Fin 3) K) (z : Fin 3 → K) :
    Polynomial.eval₂ (MvPolynomial.eval ![z 1, z 2]) (z 0)
      (MvPolynomial.finSuccEquiv K 2 P) = MvPolynomial.eval z P := by
  have h := MvPolynomial.eval_eq_eval_mv_eval' ![z 1, z 2] (z 0) P
  rw [Polynomial.eval_map] at h
  have hvec : Fin.cons (z 0) ![z 1, z 2] = z := by
    ext i
    fin_cases i <;> rfl
  rw [hvec] at h
  exact h.symm

/-- Projection of the intersection lies on a nonzero plane polynomial of
degree at most six times the auxiliary degree. No intersection theorem is
used to obtain this eliminant. -/
theorem exists_sextic_plane_eliminant [CharZero K] [IsAlgClosed K]
    (c : K) (hc : c ≠ 0) (P : MvPolynomial (Fin 3) K)
    (hP : ¬ sexticSurface c ∣ P) :
    ∃ Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ Q.totalDegree ≤ 6 * P.totalDegree ∧
      ∀ z : Fin 3 → K, MvPolynomial.eval z (sexticSurface c) = 0 →
        MvPolynomial.eval z P = 0 → MvPolynomial.eval ![z 1, z 2] Q = 0 := by
  let e := MvPolynomial.finSuccEquiv K 2
  let f := e (sexticSurface c)
  let g := e P
  have hf : Irreducible f := (MulEquiv.irreducible_iff e).mpr (irreducible_sexticSurface c hc)
  have hfg : ¬ f ∣ g := by
    intro h
    apply hP
    simpa only [f, g, AlgEquiv.symm_apply_apply] using map_dvd e.symm h
  have hfdeg : f.natDegree = 6 := by
    change (MvPolynomial.finSuccEquiv K 2 (sexticSurface c)).natDegree = 6
    rw [finSuccEquiv_sexticSurface, Polynomial.natDegree_X_pow_sub_C]
  have hgdeg : g.natDegree ≤ P.totalDegree := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree P 0
  have hfweight (j) (hj : f.coeff j ≠ 0) : (f.coeff j).totalDegree + j ≤ 6 :=
    (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (sexticSurface c) j hj).trans
      (totalDegree_sexticSurface_le c)
  have hgweight (j) (hj : g.coeff j ≠ 0) :
      (g.coeff j).totalDegree + j ≤ P.totalDegree :=
    MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P j hj
  refine ⟨f.resultant g, resultant_ne_zero_of_irreducible_not_dvd f g hf hfg,
    totalDegree_resultant_le f g f.natDegree g.natDegree 6 P.totalDegree
      hfdeg.le hgdeg hfweight hgweight, ?_⟩
  intro z hz hPz
  obtain ⟨A, B, _, _, hAB⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl
    (Or.inl (by rw [hfdeg]; decide))
  let φ := Polynomial.eval₂RingHom (MvPolynomial.eval ![z 1, z 2]) (z 0)
  have hfz : φ f = 0 := (eval_finSuccEquiv_three (sexticSurface c) z).trans hz
  have hgz : φ g = 0 := (eval_finSuccEquiv_three P z).trans hPz
  have h := congrArg φ hAB
  simp only [map_add, map_mul, hfz, hgz, zero_mul, add_zero] at h
  simpa only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using h.symm

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SexticPlaneClasses.lean` -/

namespace Geometry

open Counting

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- At every level the occupied classes have plane eliminants. Unoccupied
classes are assigned the constant polynomial one, so the family is total. -/
theorem exists_sextic_plane_classes (c : ℤ) (hc : c ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ L : ℝ, 0 < L ∧ ∀ B : ℝ, 1 ≤ B → ∃ r : ℕ,
      (r : ℝ) ≤ (41 : ℝ) / 100 * Real.log B / Real.log p ∧
      L * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ r < L * p ∧
      (∀ t ≤ r, ((sexticBox c B).image (residueCode p t)).card ≤
        3 * p ^ 3 * (p ^ t) ^ 2) ∧
      ∃ P : ℕ → (Fin 3 → ℤ) → MvPolynomial (Fin 2) K,
        (∀ t a, P t a ≠ 0) ∧
        (∀ t ≤ r, ∀ a, ((P t a).totalDegree : ℝ) ≤
          L * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ t) ∧
        ∀ t ≤ r, ∀ z ∈ sexticBox c B,
          MvPolynomial.eval ![(z 1 : K), (z 2 : K)] (P t (residueCode p t z)) = 0 := by
  classical
  obtain ⟨p, hp, L, hL, hcovers⟩ := exists_sextic_refinement_covers c hc
  refine ⟨p, hp, 6 * L, by positivity, ?_⟩
  intro B hB
  obtain ⟨r, _, _, hdepth, hlevels, hlast⟩ := hcovers B hB
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hB0 : 0 < B := by linarith
  have hbound (t : ℕ) : 0 ≤ 6 * L * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ t :=
    le_of_lt (by positivity)
  have hex (t : ℕ) (a : Fin 3 → ℤ) :
      ∃ Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧
        (t ≤ r → (Q.totalDegree : ℝ) ≤
          6 * L * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ t) ∧
        (t ≤ r → ∀ z ∈ sexticBox c B, residueCode p t z = a →
          MvPolynomial.eval ![(z 1 : K), (z 2 : K)] Q = 0) := by
    by_cases ha : t ≤ r ∧ a ∈ (sexticBox c B).image (residueCode p t)
    · obtain ⟨center, hcenter, hca⟩ := Finset.mem_image.mp ha.2
      obtain ⟨Q, hQ, hdeg2, hdeg, _, heval⟩ := (hlevels t ha.1).2
        (fun k => (center k : ZMod (p ^ t))) (Finset.mem_image.mpr ⟨center, hcenter, rfl⟩)
      let QK := MvPolynomial.map (Int.castRingHom K) Q
      have hQK := integer_auxiliary_field_extension (K := K) c Q hQ hdeg2
      obtain ⟨R, hR, hRdeg, hRzero⟩ := exists_sextic_plane_eliminant
        (c : K) (by exact_mod_cast hc) QK hQK.2.2.2
      refine ⟨R, hR, fun _ => ?_, ?_⟩
      · have hRdeg' : (R.totalDegree : ℝ) ≤ 6 * Q.totalDegree := by
          rw [hQK.2.2.1] at hRdeg
          exact_mod_cast hRdeg
        calc
          _ ≤ 6 * (L * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ t) :=
            hRdeg'.trans (mul_le_mul_of_nonneg_left hdeg (by norm_num))
          _ = _ := by ring
      · intro _ z hz hza
        apply hRzero (fun k => (z k : K))
        · rw [← map_integer_sexticSurface, eval_integer_polynomial_map, eval_sexticSurface]
          have heq := ((mem_sexticBox c B z).mp hz).1
          rw [heq, sub_self, Int.cast_zero]
        · rw [eval_integer_polynomial_map]
          apply Int.cast_eq_zero.mpr
          exact heval z hz ((residueCode_eq_iff p t z center).mp (hza.trans hca.symm))
    · refine ⟨1, one_ne_zero, fun _ => ?_, ?_⟩
      · simpa only [MvPolynomial.totalDegree_one, Nat.cast_zero] using hbound t
      · intro ht z hz hza
        exact (ha ⟨ht, Finset.mem_image.mpr ⟨z, hz, hza⟩⟩).elim
  choose P hP0 hPdeg hPzero using hex
  refine ⟨r, hdepth, ?_, ?_, P, hP0, ?_, ?_⟩
  · calc
      _ = 6 * (L * B ^ ((41 : ℝ) / 100) / (p : ℝ) ^ r) := by ring
      _ < 6 * (L * p) := mul_lt_mul_of_pos_left hlast (by norm_num)
      _ = _ := by ring
  · intro t ht
    exact (card_residueCode_image_le p t hp.ne_zero (sexticBox c B)).trans (hlevels t ht).1
  · intro t ht a
    exact hPdeg t a ht
  · intro t ht z hz
    exact hPzero t (residueCode p t z) ht z hz rfl

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/TransitionBound.lean` -/

namespace Geometry

variable {K : Type*} [Field K] [Infinite K]

/-- Pairwise relatively prime components of a parent equation that do not
divide the child equation contribute at most the product of the two degrees. -/
theorem card_component_drop_le (P Q : MvPolynomial (Fin 2) K) (hP : P ≠ 0)
    (C : Finset (MvPolynomial (Fin 2) K)) (hirr : ∀ F ∈ C, Irreducible F)
    (hpair : (↑C : Set (MvPolynomial (Fin 2) K)).Pairwise IsRelPrime)
    (hdiv : ∀ F ∈ C, F ∣ P) (hnot : ∀ F ∈ C, ¬ F ∣ Q)
    (S : Finset (K × K))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![z.1, z.2] Q = 0 ∧
      ∃ F ∈ C, MvPolynomial.eval ![z.1, z.2] F = 0) :
    S.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  let U : MvPolynomial (Fin 2) K → Finset (K × K) := fun F =>
    S.filter (fun z => MvPolynomial.eval ![z.1, z.2] F = 0)
  have hcover : S ⊆ C.biUnion U := by
    intro z hz
    obtain ⟨F, hF, hzero⟩ := (hS z hz).2
    exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr ⟨hz, hzero⟩⟩
  have hbound (F) (hF : F ∈ C) : (U F).card ≤ F.totalDegree * Q.totalDegree := by
    apply card_common_zeroes_le F Q (hirr F hF) (hnot F hF)
    intro z hz
    have hmem := Finset.mem_filter.mp hz
    exact ⟨hmem.2, (hS z hmem.1).1⟩
  have hdegrees := sum_degrees_le_of_pairwise_dvd C
    (fun F hF => (hirr F hF).ne_zero) hpair P hP hdiv
  calc
    S.card ≤ (C.biUnion U).card := Finset.card_le_card hcover
    _ ≤ ∑ F ∈ C, (U F).card := Finset.card_biUnion_le
    _ ≤ ∑ F ∈ C, F.totalDegree * Q.totalDegree := Finset.sum_le_sum hbound
    _ = (∑ F ∈ C, F.totalDegree) * Q.totalDegree := (Finset.sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hdegrees

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/RefinementTree.lean` -/

namespace Geometry

lemma exists_loss_step (P : ℕ → Prop) (r : ℕ) (h0 : P 0) (hr : ¬ P r) :
    ∃ t < r, P t ∧ ¬ P (t + 1) := by
  induction r with
  | zero => exact (hr h0).elim
  | succ r ih =>
      by_cases h : P r
      · exact ⟨r, Nat.lt_succ_self r, h, hr⟩
      · obtain ⟨t, ht, hyes, hno⟩ := ih h
        exact ⟨t, ht.trans (Nat.lt_succ_self r), hyes, hno⟩

variable {K X I : Type*} [Field K] [Infinite K] [DecidableEq I]

/-- A refining family of auxiliary equations leaves bounded-degree root
factors and an exceptional set controlled by the sum of the edge costs.
The projection is required to be injective only on the finite point set. -/
theorem exists_pruned_plane_cover (S : Finset X) (π : X → K × K)
    (hinj : Set.InjOn π S) (r : ℕ) (cls : ℕ → X → I) (parent : ℕ → I → I)
    (a0 : I) (hroot : ∀ z ∈ S, cls 0 z = a0)
    (hparent : ∀ t < r, ∀ z ∈ S, cls t z = parent t (cls (t + 1) z))
    (P : ℕ → I → MvPolynomial (Fin 2) K) (hroot0 : P 0 a0 ≠ 0)
    (d : ℕ → ℝ) (hd : ∀ t ≤ r, 0 ≤ d t)
    (hP : ∀ t ≤ r, ∀ z ∈ S, P t (cls t z) ≠ 0 ∧
      ((P t (cls t z)).totalDegree : ℝ) ≤ d t ∧
      MvPolynomial.eval ![(π z).1, (π z).2] (P t (cls t z)) = 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) K), ∃ E : Finset X,
      (∀ F ∈ C, Irreducible F ∧ F ∣ P 0 a0 ∧ (F.totalDegree : ℝ) ≤ d r) ∧
      C.card ≤ (P 0 a0).totalDegree ∧ E ⊆ S ∧
      (∀ z ∈ S, z ∈ E ∨ ∃ F ∈ C, MvPolynomial.eval ![(π z).1, (π z).2] F = 0) ∧
      (E.card : ℝ) ≤ ∑ t ∈ Finset.range r,
        ((S.image (cls (t + 1))).card : ℝ) * d t * d (t + 1) := by
  classical
  obtain ⟨C0, hirr, hpair, _, hcard, hcover⟩ := exists_distinct_factor_cover (P 0 a0) hroot0
  let C := C0.filter (fun F => ∃ a ∈ S.image (cls r), F ∣ P r a)
  let T : ℕ → I → Finset (MvPolynomial (Fin 2) K) := fun t a =>
    C0.filter (fun F => F ∣ P t (parent t a) ∧ ¬ F ∣ P (t + 1) a)
  let D : ℕ → I → Finset X := fun t a =>
    S.filter (fun z => cls (t + 1) z = a ∧
      ∃ F ∈ T t a, MvPolynomial.eval ![(π z).1, (π z).2] F = 0)
  let E := (Finset.range r).biUnion (fun t => (S.image (cls (t + 1))).biUnion (D t))
  have hDsub (t a) : D t a ⊆ S := Finset.filter_subset _ _
  have hD (t) (ht : t < r) (a) (ha : a ∈ S.image (cls (t + 1))) :
      ((D t a).card : ℝ) ≤ d t * d (t + 1) := by
    obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp ha
    have hpa : cls t z = parent t a := by rw [← hza]; exact hparent t ht z hz
    have hprev := hP t ht.le z hz
    have hnext := hP (t + 1) ht z hz
    rw [hpa] at hprev
    rw [hza] at hnext
    have hb := card_component_drop_le (P t (parent t a)) (P (t + 1) a) hprev.1
      (T t a) (fun F hF => (hirr F (Finset.mem_filter.mp hF).1).1)
      (hpair.mono (Finset.filter_subset _ _))
      (fun F hF => (Finset.mem_filter.mp hF).2.1)
      (fun F hF => (Finset.mem_filter.mp hF).2.2)
      ((D t a).image π) (by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have hv' := Finset.mem_filter.mp hv
        have heval := (hP (t + 1) ht v hv'.1).2.2
        rw [hv'.2.1] at heval
        exact ⟨heval, hv'.2.2⟩)
    rw [Finset.card_image_of_injOn (hinj.mono (hDsub t a))] at hb
    have hb' : ((D t a).card : ℝ) ≤
        (P t (parent t a)).totalDegree * (P (t + 1) a).totalDegree := by exact_mod_cast hb
    exact hb'.trans (mul_le_mul hprev.2.1 hnext.2.1 (Nat.cast_nonneg _) (hd t ht.le))
  refine ⟨C, E, ?_, (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨hF0, a, ha, hdiv⟩ := Finset.mem_filter.mp hF
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hp := hP r le_rfl z hz
    have hdeg := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdiv hp.1
    exact ⟨(hirr F hF0).1, (hirr F hF0).2, (Nat.cast_le.mpr hdeg).trans hp.2.1⟩
  · intro z hz
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp ht
    exact hDsub t a ha
  · intro z hz
    have hzero := (hP 0 (Nat.zero_le r) z hz).2.2
    rw [hroot z hz] at hzero
    obtain ⟨F, hF, hFz⟩ := hcover ![(π z).1, (π z).2] hzero
    by_cases hFC : F ∈ C
    · exact Or.inr ⟨F, hFC, hFz⟩
    · have hterminal : ¬ F ∣ P r (cls r z) := by
        intro h
        exact hFC (Finset.mem_filter.mpr ⟨hF, cls r z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, h⟩)
      have hinitial : F ∣ P 0 (cls 0 z) := by rw [hroot z hz]; exact (hirr F hF).2
      obtain ⟨t, ht, hyes, hno⟩ := exists_loss_step (fun t => F ∣ P t (cls t z)) r
        hinitial hterminal
      have hFT : F ∈ T t (cls (t + 1) z) := by
        apply Finset.mem_filter.mpr
        exact ⟨hF, (hparent t ht z hz) ▸ hyes, hno⟩
      apply Or.inl
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht,
        Finset.mem_biUnion.mpr ⟨cls (t + 1) z, Finset.mem_image.mpr ⟨z, hz, rfl⟩,
          Finset.mem_filter.mpr ⟨hz, rfl, F, hFT, hFz⟩⟩⟩
  · have hnat : E.card ≤ ∑ t ∈ Finset.range r,
        ∑ a ∈ S.image (cls (t + 1)), (D t a).card := by
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
    have hreal : (E.card : ℝ) ≤ ∑ t ∈ Finset.range r,
        ∑ a ∈ S.image (cls (t + 1)), ((D t a).card : ℝ) := by exact_mod_cast hnat
    apply hreal.trans
    apply Finset.sum_le_sum
    intro t ht
    calc
      _ ≤ ∑ _a ∈ S.image (cls (t + 1)), d t * d (t + 1) :=
        Finset.sum_le_sum (hD t (Finset.mem_range.mp ht))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/SexticCylinderCover.lean` -/

namespace Geometry

open Counting
lemma refinement_edge_cost (p L Q : ℝ) (hp : p ≠ 0) (t : ℕ) :
    (3 * p ^ 3 * (p ^ (t + 1)) ^ 2) * (L * Q / p ^ t) *
      (L * Q / p ^ (t + 1)) = 3 * p ^ 4 * L ^ 2 * Q ^ 2 := by
  rw [pow_succ]
  field_simp
  ring

lemma square_rpow_forty_one (B : ℝ) (hB : 0 ≤ B) :
    (B ^ ((41 : ℝ) / 100)) ^ 2 = B ^ ((82 : ℝ) / 100) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
  norm_num

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Except for `O_c(B^(82/100) log B)` points, the sextic points with
nonnegative first coordinate lie in `O_c(B^(41/100))` plane cylinders of
bounded degree. The remaining integral-curve bound is not part of this theorem. -/
theorem exists_sextic_cylinder_cover (c : ℤ) (hc : c ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ B : ℝ, 1 ≤ B →
      ∀ S : Finset (Fin 3 → ℤ), S ⊆ sexticBox c B → (∀ z ∈ S, 0 ≤ z 0) →
      ∃ C : Finset (MvPolynomial (Fin 2) K), ∃ E : Finset (Fin 3 → ℤ),
        (∀ F ∈ C, Irreducible F ∧ F.totalDegree ≤ N) ∧
        (C.card : ℝ) ≤ M * B ^ ((41 : ℝ) / 100) ∧ E ⊆ S ∧
        (∀ z ∈ S, z ∈ E ∨ ∃ F ∈ C, MvPolynomial.eval ![(z 1 : K), (z 2 : K)] F = 0) ∧
        (E.card : ℝ) ≤ M * B ^ ((82 : ℝ) / 100) * Real.log B := by
  classical
  obtain ⟨p, hp, L, hL, hclasses⟩ := exists_sextic_plane_classes (K := K) c hc
  let A : ℝ := 3 * (p : ℝ) ^ 4 * L ^ 2
  let M : ℝ := max L (A * ((41 : ℝ) / 100) / Real.log p)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hLM : L ≤ M := le_max_left _ _
  have hAM : A * ((41 : ℝ) / 100) / Real.log p ≤ M := le_max_right _ _
  refine ⟨M, hL.trans_le hLM, ⌈L * p⌉₊, ?_⟩
  intro B hB S hS hnonneg
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  let Q : ℝ := B ^ ((41 : ℝ) / 100)
  have hQ : 0 < Q := Real.rpow_pos_of_pos hB0 _
  obtain ⟨r, hdepth, hlast, hcount, P, hP0, hPdeg, hPzero⟩ := hclasses B hB
  let d : ℕ → ℝ := fun t => L * Q / (p : ℝ) ^ t
  have hd (t : ℕ) : 0 ≤ d t := le_of_lt (by dsimp only [d]; positivity)
  obtain ⟨C, E, hC, hCcard, hES, hcover, hE⟩ := exists_pruned_plane_cover S
    (integerPlaneProjection (K := K))
    (integerPlaneProjection_injOn c S (fun z hz =>
      ⟨hnonneg z hz, ((mem_sexticBox c B z).mp (hS hz)).1⟩))
    r (residueCode p) (fun t => residueCode p t) 0 (fun z _ => residueCode_zero p z)
    (fun t _ z _ => (residueCode_refines p t z).symm) P (hP0 0 0) d
    (fun t _ => hd t) (fun t ht z hz =>
      ⟨hP0 t _, hPdeg t ht _, hPzero t ht z (hS hz)⟩)
  refine ⟨C, E, ?_, ?_, hES, hcover, ?_⟩
  · intro F hF
    have hdeg := (hC F hF).2.2
    have hceil : (F.totalDegree : ℝ) ≤ ⌈L * p⌉₊ :=
      (hdeg.trans hlast.le).trans (Nat.le_ceil _)
    exact ⟨(hC F hF).1, Nat.cast_le.mp hceil⟩
  · calc
      (C.card : ℝ) ≤ (P 0 0).totalDegree := Nat.cast_le.mpr hCcard
      _ ≤ L * Q := by simpa using hPdeg 0 (Nat.zero_le r) 0
      _ ≤ M * Q := mul_le_mul_of_nonneg_right hLM hQ.le
  · have heach (t : ℕ) (ht : t ∈ Finset.range r) :
        (((S.image (residueCode p (t + 1))).card : ℝ) * d t * d (t + 1)) ≤ A * Q ^ 2 := by
      have hct := (Finset.card_le_card (Finset.image_subset_image hS)).trans
        (hcount (t + 1) (Finset.mem_range.mp ht))
      have hct' : ((S.image (residueCode p (t + 1))).card : ℝ) ≤
          3 * (p : ℝ) ^ 3 * ((p : ℝ) ^ (t + 1)) ^ 2 := by exact_mod_cast hct
      calc
        _ ≤ (3 * (p : ℝ) ^ 3 * ((p : ℝ) ^ (t + 1)) ^ 2) * d t * d (t + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hct' (hd t)) (hd (t + 1))
        _ = _ := refinement_edge_cost p L Q hp0.ne' t
    calc
      (E.card : ℝ) ≤ ∑ t ∈ Finset.range r,
          ((S.image (residueCode p (t + 1))).card : ℝ) * d t * d (t + 1) := hE
      _ ≤ ∑ _t ∈ Finset.range r, A * Q ^ 2 := Finset.sum_le_sum heach
      _ = (r : ℝ) * (A * Q ^ 2) := by simp
      _ ≤ ((41 : ℝ) / 100 * Real.log B / Real.log p) * (A * Q ^ 2) :=
        mul_le_mul_of_nonneg_right hdepth (mul_nonneg hA (sq_nonneg Q))
      _ = (A * ((41 : ℝ) / 100) / Real.log p) * Q ^ 2 * Real.log B := by ring
      _ ≤ M * Q ^ 2 * Real.log B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAM (sq_nonneg Q)) hlogB
      _ = _ := by rw [show Q ^ 2 = B ^ ((82 : ℝ) / 100) from square_rpow_forty_one B hB0.le]

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Geometry/LowCylinderCover.lean` -/

namespace Geometry

open Counting
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- All cylinders of plane degree at least three can be absorbed in the
exceptional set using the unconditional uniform plane-curve estimate. -/
theorem exists_low_degree_cylinder_cover (c : ℤ) (hc : c ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ B : ℝ, 1 ≤ B →
      ∀ S : Finset (Fin 3 → ℤ), S ⊆ sexticBox c B → (∀ z ∈ S, 0 ≤ z 0) →
      ∃ C : Finset (MvPolynomial (Fin 2) K), ∃ E : Finset (Fin 3 → ℤ),
        (∀ F ∈ C, Irreducible F ∧ F.totalDegree ≤ 2) ∧
        (C.card : ℝ) ≤ A * B ^ ((41 : ℝ) / 100) ∧ E ⊆ S ∧
        (∀ z ∈ S, z ∈ E ∨ ∃ F ∈ C, MvPolynomial.eval ![(z 1 : K), (z 2 : K)] F = 0) ∧
        (E.card : ℝ) ≤ A * B ^ ((82 : ℝ) / 100) * (Real.log B + 1) := by
  classical
  obtain ⟨M, hM, N, hcover⟩ := exists_sextic_cylinder_cover (K := K) c hc
  obtain ⟨L, hL, hcurve⟩ := exists_high_degree_cylinder_bound (K := K) N
    ((1 : ℝ) / 100) (by norm_num)
  let A := M * (1 + L)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hMA : M ≤ A := by dsimp only [A]; nlinarith
  refine ⟨A, hA, ?_⟩
  intro B hB S hS hnonneg
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  obtain ⟨C, E, hC, hCcard, hES, hCE, hEcard⟩ := hcover B hB S hS hnonneg
  let small := C.filter (fun F => F.totalDegree ≤ 2)
  let large := C.filter (fun F => 3 ≤ F.totalDegree)
  let U := fun F : MvPolynomial (Fin 2) K =>
    S.filter (fun z => MvPolynomial.eval ![(z 1 : K), (z 2 : K)] F = 0)
  let E' := E ∪ large.biUnion U
  have hU (F) (hF : F ∈ large) :
      ((U F).card : ℝ) ≤ L * B ^ ((1 : ℝ) / 3 + 1 / 100) := by
    have hFC := (Finset.mem_filter.mp hF).1
    exact hcurve c B hB F (hC F hFC).1 (Finset.mem_filter.mp hF).2 (hC F hFC).2
      (U F) (fun z hz =>
        ⟨hnonneg z (Finset.mem_filter.mp hz).1,
          ((mem_sexticBox c B z).mp (hS (Finset.mem_filter.mp hz).1)).1⟩)
      (fun _ hz => (Finset.mem_filter.mp hz).2)
      (fun z hz => ((mem_sexticBox c B z).mp (hS (Finset.mem_filter.mp hz).1)).2)
  have hlargecard : (large.card : ℝ) ≤ M * B ^ ((41 : ℝ) / 100) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hCcard
  have hE' : (E'.card : ℝ) ≤ (E.card : ℝ) +
      (large.card : ℝ) * (L * B ^ ((1 : ℝ) / 3 + 1 / 100)) := by
    have hnat : E'.card ≤ E.card + ∑ F ∈ large, (U F).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hreal : (E'.card : ℝ) ≤ (E.card : ℝ) + ∑ F ∈ large, ((U F).card : ℝ) := by
      exact_mod_cast hnat
    apply hreal.trans
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact add_le_add le_rfl (Finset.sum_le_sum hU)
  refine ⟨small, E', ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF
    exact ⟨(hC F (Finset.mem_filter.mp hF).1).1, (Finset.mem_filter.mp hF).2⟩
  · exact ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hCcard).trans
      (mul_le_mul_of_nonneg_right hMA (Real.rpow_nonneg hB0.le _))
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hES hz
    · obtain ⟨F, _, hz⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hz).1
  · intro z hz
    rcases hCE z hz with hzE | ⟨F, hF, hzero⟩
    · exact Or.inl (Finset.mem_union_left _ hzE)
    · by_cases hsmall : F.totalDegree ≤ 2
      · exact Or.inr ⟨F, Finset.mem_filter.mpr ⟨hF, hsmall⟩, hzero⟩
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨F, Finset.mem_filter.mpr ⟨hF, by omega⟩, Finset.mem_filter.mpr ⟨hz, hzero⟩⟩))
  · have hpower : B ^ ((41 : ℝ) / 100) * B ^ ((1 : ℝ) / 3 + 1 / 100) ≤
        B ^ ((82 : ℝ) / 100) := by
      rw [← Real.rpow_add hB0]
      exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    calc
      _ ≤ (E.card : ℝ) + (large.card : ℝ) *
          (L * B ^ ((1 : ℝ) / 3 + 1 / 100)) := hE'
      _ ≤ M * B ^ ((82 : ℝ) / 100) * Real.log B +
          (M * B ^ ((41 : ℝ) / 100)) * (L * B ^ ((1 : ℝ) / 3 + 1 / 100)) :=
        add_le_add hEcard (mul_le_mul_of_nonneg_right hlargecard (by positivity))
      _ = M * B ^ ((82 : ℝ) / 100) * Real.log B +
          M * L * (B ^ ((41 : ℝ) / 100) * B ^ ((1 : ℝ) / 3 + 1 / 100)) := by ring
      _ ≤ M * B ^ ((82 : ℝ) / 100) * Real.log B + M * L * B ^ ((82 : ℝ) / 100) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpower (mul_nonneg hM.le hL.le))
      _ ≤ A * B ^ ((82 : ℝ) / 100) * (Real.log B + 1) := by
        have h1 := mul_nonneg (mul_nonneg hM.le hL.le)
          (mul_nonneg (Real.rpow_nonneg hB0.le ((82 : ℝ) / 100)) hlogB)
        have h2 := mul_nonneg hM.le (Real.rpow_nonneg hB0.le ((82 : ℝ) / 100))
        dsimp only [A]
        nlinarith

-- [propext, Classical.choice, Quot.sound]

end Geometry

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/SelectedSurfaceBound.lean` -/

namespace Counting

open Erdos477.Geometry
theorem exists_positive_surface_log_bound (c : ℤ) (hc : c ∉ PowerValues 6) :
    ∃ M : ℝ, 0 < M ∧ ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z ∧ 1 ≤ z 1) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ M * B ^ ((82 : ℝ) / 100) * (Real.log B + 1) := by
  classical
  have hc0 : c ≠ 0 := by intro h; exact hc ⟨0, by simp [h]⟩
  obtain ⟨A, hA, hcover⟩ := exists_low_degree_cylinder_cover (K := ℂ) c hc0
  obtain ⟨L, hL, hcurve⟩ := exists_low_cylinder_bound (K := ℂ) ((1 : ℝ) / 100) (by norm_num)
  refine ⟨A * (1 + L), by positivity, ?_⟩
  intro B hB S hS hheight
  have hB0 : 0 < B := by linarith
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  obtain ⟨C, E, hC, hCcard, _, hCE, hEcard⟩ := hcover B hB S (by
    intro z hz
    exact (mem_sexticBox c B z).mpr ⟨(hS z hz).1.2.2.2, hheight z hz⟩)
    (fun z hz => (hS z hz).1.nonnegative 0)
  let U := fun P : MvPolynomial (Fin 2) ℂ =>
    S.filter (fun z => MvPolynomial.eval ![(z 1 : ℂ), (z 2 : ℂ)] P = 0)
  have heach (P) (hPC : P ∈ C) :
      ((U P).card : ℝ) ≤ L * B ^ ((1 : ℝ) / 3 + 1 / 100) :=
    hcurve c hc P (hC P hPC).1 (hC P hPC).2 B hB (U P)
      (fun z hz => hS z (Finset.mem_filter.mp hz).1)
      (fun _ hz => (Finset.mem_filter.mp hz).2)
      (fun z hz => hheight z (Finset.mem_filter.mp hz).1)
  have hsub : S ⊆ E ∪ C.biUnion U := by
    intro z hz
    rcases hCE z hz with hE | ⟨P, hPC, hzero⟩
    · exact Finset.mem_union_left _ hE
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨P, hPC, Finset.mem_filter.mpr ⟨hz, hzero⟩⟩)
  have hnat : S.card ≤ E.card + ∑ P ∈ C, (U P).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hreal : (S.card : ℝ) ≤ E.card + ∑ P ∈ C, ((U P).card : ℝ) := by exact_mod_cast hnat
  have hpower : B ^ ((41 : ℝ) / 100) * B ^ ((1 : ℝ) / 3 + 1 / 100) ≤
      B ^ ((82 : ℝ) / 100) := by
    rw [← Real.rpow_add hB0]
    exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  calc
    _ ≤ E.card + ∑ P ∈ C, ((U P).card : ℝ) := hreal
    _ ≤ E.card + (C.card : ℝ) * (L * B ^ ((1 : ℝ) / 3 + 1 / 100)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact add_le_add le_rfl (Finset.sum_le_sum heach)
    _ ≤ A * B ^ ((82 : ℝ) / 100) * (Real.log B + 1) +
        (A * B ^ ((41 : ℝ) / 100)) * (L * B ^ ((1 : ℝ) / 3 + 1 / 100)) :=
      add_le_add hEcard (mul_le_mul_of_nonneg_right hCcard (by positivity))
    _ = A * B ^ ((82 : ℝ) / 100) * (Real.log B + 1) +
        A * L * (B ^ ((41 : ℝ) / 100) * B ^ ((1 : ℝ) / 3 + 1 / 100)) := by ring
    _ ≤ A * B ^ ((82 : ℝ) / 100) * (Real.log B + 1) + A * L * B ^ ((82 : ℝ) / 100) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hpower (mul_nonneg hA.le hL.le))
    _ ≤ _ := by
      have hp := mul_nonneg (mul_nonneg (mul_nonneg hA.le hL.le)
        (Real.rpow_nonneg hB0.le ((82 : ℝ) / 100))) hlog
      nlinarith

lemma log_add_one_le_small_power (B : ℝ) (hB : 1 ≤ B) :
    Real.log B + 1 ≤ 100 * B ^ ((1 : ℝ) / 100) := by
  have hB0 : 0 < B := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hB0 ((1 : ℝ) / 100))
  rw [Real.log_rpow hB0] at h
  linarith

theorem exists_selected_surface_bound (c : ℤ) (hc : c ∉ PowerValues 6) :
    ∃ M : ℝ, 0 < M ∧ ∀ B : ℝ, 1 ≤ B → ∀ S : Finset (Fin 3 → ℤ),
      (∀ z ∈ S, IntegerDiagonalPoint c z) →
      (∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ B) →
      (S.card : ℝ) ≤ M * B ^ ((83 : ℝ) / 100) := by
  classical
  obtain ⟨L, hL, hpositive⟩ := exists_positive_surface_log_bound c hc
  let Z := (sexticBox c (c.natAbs : ℝ)).card
  refine ⟨(Z : ℝ) + 100 * L, by positivity, ?_⟩
  intro B hB S hS hheight
  let T := S.filter (fun z => z 1 = 0)
  let U := S.filter (fun z => z 1 ≠ 0)
  have hT : (T.card : ℝ) ≤ Z := by
    exact_mod_cast card_zero_middle_points_le c (by intro h; exact hc ⟨0, by simp [h]⟩) T
      (fun z hz => ⟨hS z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩)
  have hU := hpositive B hB U (by
    intro z hz
    have h := hS z (Finset.mem_filter.mp hz).1
    refine ⟨h, ?_⟩
    have hne := (Finset.mem_filter.mp hz).2
    have hnonneg := h.2.1
    omega) (fun z hz => hheight z (Finset.mem_filter.mp hz).1)
  have hU' : (U.card : ℝ) ≤ (100 * L) * B ^ ((83 : ℝ) / 100) := by
    calc
      _ ≤ L * B ^ ((82 : ℝ) / 100) * (Real.log B + 1) := hU
      _ ≤ L * B ^ ((82 : ℝ) / 100) * (100 * B ^ ((1 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left (log_add_one_le_small_power B hB) (by positivity)
      _ = (100 * L) * B ^ ((83 : ℝ) / 100) := by
        rw [show L * B ^ ((82 : ℝ) / 100) * (100 * B ^ ((1 : ℝ) / 100)) =
          (100 * L) * (B ^ ((82 : ℝ) / 100) * B ^ ((1 : ℝ) / 100)) by ring,
          ← Real.rpow_add (by linarith : 0 < B)]
        norm_num
  have hcard : (T.card : ℝ) + U.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun z => z 1 = 0)
  have hp : 1 ≤ B ^ ((83 : ℝ) / 100) := Real.one_le_rpow hB (by norm_num)
  have hZ : (Z : ℝ) ≤ Z * B ^ ((83 : ℝ) / 100) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hp
  nlinarith

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/BadShiftHeight.lean` -/

namespace Counting

noncomputable def badShiftHeight (c : ℤ) (N : ℕ) : ℝ :=
  (1 + (c.natAbs : ℝ)) * (N : ℝ) ^ ((6 : ℝ) / 5)

lemma badShiftHeight_ge_one (c : ℤ) (N : ℕ) (hN : 1 ≤ N) : 1 ≤ badShiftHeight c N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpower : 1 ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := Real.one_le_rpow hNr (by norm_num)
  unfold badShiftHeight
  nlinarith [show (0 : ℝ) ≤ c.natAbs from Nat.cast_nonneg _]

lemma sixth_root_height_bound (c : ℤ) (N m : ℕ) (hN : 1 ≤ N)
    (hm : (m : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 + c.natAbs) :
    (m : ℝ) ≤ badShiftHeight c N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hC : (1 : ℝ) ≤ 1 + (c.natAbs : ℝ) := by
    have h := (Nat.cast_nonneg c.natAbs : (0 : ℝ) ≤ c.natAbs)
    linarith
  have hC5 : 1 + (c.natAbs : ℝ) ≤ (1 + (c.natAbs : ℝ)) ^ 5 :=
    le_self_pow₀ hC (by decide)
  have hN6 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ hNr
  have hscale : (N : ℝ) ^ 6 + c.natAbs ≤
      (1 + (c.natAbs : ℝ)) ^ 5 * (N : ℝ) ^ 6 := by
    have h := mul_le_mul_of_nonneg_right hC5 (pow_nonneg (Nat.cast_nonneg N) 6)
    have hc := mul_le_mul_of_nonneg_left hN6 (Nat.cast_nonneg c.natAbs : (0 : ℝ) ≤ c.natAbs)
    nlinarith
  have hp : ((N : ℝ) ^ ((6 : ℝ) / 5)) ^ 5 = (N : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0)
    ((by norm_num : (0 : ℝ) ≤ 1).trans (badShiftHeight_ge_one c N hN))
  simpa only [badShiftHeight, mul_pow, hp] using hm.trans hscale

theorem badShift_bounded_point (c : ℤ) (hc : c ∉ PowerValues 6)
    (N t : ℕ) (ht : 1 ≤ t) (htN : t ≤ N) (hbad : IsBadShift c t) :
    ∃ z : Fin 3 → ℤ, IntegerDiagonalPoint c z ∧ z 0 = (t : ℤ) ∧
      ∀ i, |(z i : ℝ)| ≤ badShiftHeight c N := by
  obtain ⟨u, v, heq, hbound⟩ := badShift_witness_bound hc hbad
  have hN : 1 ≤ N := ht.trans htN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmax : ((max u v : ℕ) : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 + c.natAbs := by
    have hbound' : ((max u v : ℕ) : ℝ) ^ 5 ≤ (t : ℝ) ^ 6 + c.natAbs := by
      exact_mod_cast (by simpa only [Int.natCast_natAbs] using hbound :
        ((max u v : ℕ) : ℤ) ^ 5 ≤ (t : ℤ) ^ 6 + (c.natAbs : ℤ))
    have hp : (t : ℝ) ^ 6 ≤ (N : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg t) (by exact_mod_cast htN) 6
    exact hbound'.trans (add_le_add hp le_rfl)
  have hm := sixth_root_height_bound c N (max u v) hN hmax
  have hNheight : (N : ℝ) ≤ badShiftHeight c N := by
    have hp : (N : ℝ) ≤ (N : ℝ) ^ ((6 : ℝ) / 5) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hNr (by norm_num : (1 : ℝ) ≤ 6 / 5)
    unfold badShiftHeight
    have hn := Real.rpow_nonneg (Nat.cast_nonneg N) ((6 : ℝ) / 5)
    nlinarith [show (0 : ℝ) ≤ c.natAbs from Nat.cast_nonneg _]
  refine ⟨![(t : ℤ), (v : ℤ), (u : ℤ)], ?_, rfl, ?_⟩
  · change 1 ≤ (t : ℤ) ∧ 0 ≤ (v : ℤ) ∧ 0 ≤ (u : ℤ) ∧
      (t : ℤ) ^ 6 + (v : ℤ) ^ 6 - (u : ℤ) ^ 6 = c
    exact ⟨by exact_mod_cast ht, Nat.cast_nonneg _, Nat.cast_nonneg _, by omega⟩
  · intro i
    fin_cases i
    · change |((t : ℤ) : ℝ)| ≤ _
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
      exact (by exact_mod_cast htN : (t : ℝ) ≤ N).trans hNheight
    · change |((v : ℤ) : ℝ)| ≤ _
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg v : (0 : ℝ) ≤ v)]
      exact (by exact_mod_cast le_max_right u v : (v : ℝ) ≤ max u v).trans hm
    · change |((u : ℤ) : ℝ)| ≤ _
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
      exact (by exact_mod_cast le_max_left u v : (u : ℝ) ≤ max u v).trans hm

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/Counting/BadShiftCount.lean` -/

namespace Counting

theorem exists_bad_shift_bound (c : ℤ) (hc : c ∉ PowerValues 6) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 1 ≤ N → ∀ T : Finset ℕ,
      (∀ t ∈ T, 1 ≤ t ∧ t ≤ N ∧ IsBadShift c t) →
      (T.card : ℝ) ≤ M * (N : ℝ) ^ ((249 : ℝ) / 250) := by
  classical
  obtain ⟨L, hL, hbound⟩ := exists_selected_surface_bound c hc
  refine ⟨L * (1 + (c.natAbs : ℝ)) ^ ((83 : ℝ) / 100), by positivity, ?_⟩
  intro N hN T hT
  have hex (t : T) : ∃ z : Fin 3 → ℤ, IntegerDiagonalPoint c z ∧ z 0 = (t.val : ℤ) ∧
      ∀ i, |(z i : ℝ)| ≤ badShiftHeight c N :=
    badShift_bounded_point c hc N t.val (hT t.val t.property).1
      (hT t.val t.property).2.1 (hT t.val t.property).2.2
  choose z hz using hex
  have hinj : Function.Injective z := by
    intro s t h
    apply Subtype.ext
    have hcast : (s.val : ℤ) = (t.val : ℤ) :=
      (hz s).2.1.symm.trans ((congrFun h 0).trans (hz t).2.1)
    exact_mod_cast hcast
  let S := Finset.univ.image z
  have hcard : S.card = T.card := by
    simp only [S, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hcount := hbound (badShiftHeight c N) (badShiftHeight_ge_one c N hN) S (by
    intro w hw
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
    exact (hz t).1) (by
    intro w hw
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
    exact (hz t).2.2)
  rw [hcard] at hcount
  have hpower : (badShiftHeight c N) ^ ((83 : ℝ) / 100) =
      (1 + (c.natAbs : ℝ)) ^ ((83 : ℝ) / 100) * (N : ℝ) ^ ((249 : ℝ) / 250) := by
    rw [badShiftHeight, Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  rw [hpower, ← mul_assoc] at hcount
  exact hcount

lemma exists_nat_sublinear_gap (M : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ M * (N : ℝ) ^ ((249 : ℝ) / 250) < N := by
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 250))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 250)).comp tendsto_natCast_atTop_atTop
  have hevent := (Filter.tendsto_atTop.1 htend) (M + 1)
  obtain ⟨N, hM, hN⟩ := (hevent.and (Filter.eventually_ge_atTop 1)).exists
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨N, hN, ?_⟩
  calc
    _ < (N : ℝ) ^ ((1 : ℝ) / 250) * (N : ℝ) ^ ((249 : ℝ) / 250) :=
      mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hNr _)
    _ = N := by rw [← Real.rpow_add hNr]; norm_num

-- [propext, Classical.choice, Quot.sound]

end Counting

/-! ### Upstream module `ErdosProblems/Erdos477/SixthPowerTiling.lean` -/

theorem sixth_power_finiteAvoidance : FiniteAvoidance (PowerValues 6) := by
  classical
  intro C hC
  have hex (c : C) := Counting.exists_bad_shift_bound c.val (hC c.val c.property)
  choose M hM hbound using hex
  obtain ⟨N, hN, hgap⟩ := Counting.exists_nat_sublinear_gap (∑ c : C, M c)
  have havoid : ∃ t ∈ Finset.Icc 1 N, ∀ c ∈ C, ¬IsBadShift c t := by
    by_contra! h
    let U : C → Finset ℕ := fun c => (Finset.Icc 1 N).filter (IsBadShift c.val)
    have heach (c : C) : ((U c).card : ℝ) ≤ M c * (N : ℝ) ^ ((249 : ℝ) / 250) := by
      apply hbound c N hN
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      have hrange := Finset.mem_Icc.mp ht'.1
      exact ⟨hrange.1, hrange.2, ht'.2⟩
    have hsub : Finset.Icc 1 N ⊆ Finset.univ.biUnion U := by
      intro t ht
      obtain ⟨c, hc, hbad⟩ := h t ht
      exact Finset.mem_biUnion.mpr
        ⟨⟨c, hc⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, hbad⟩⟩
    have hnat : N ≤ ∑ c : C, (U c).card := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hreal : (N : ℝ) ≤ ∑ c : C, ((U c).card : ℝ) := by exact_mod_cast hnat
    have hsum : (N : ℝ) ≤ (∑ c : C, M c) * (N : ℝ) ^ ((249 : ℝ) / 250) := by
      rw [Finset.sum_mul]
      exact hreal.trans (Finset.sum_le_sum (fun c _ => heach c))
    exact (not_lt_of_ge hsum) hgap
  obtain ⟨t, _, ht⟩ := havoid
  refine ⟨(t : ℤ) ^ 6, ⟨t, rfl⟩, ?_⟩
  intro c hc
  exact fun h => ht c hc ((mem_difference_iff_isBadShift c t).mp h)

theorem exists_sixth_power_tiling : ∃ A : Set ℤ, IsTiling A (PowerValues 6) :=
  exists_tiling_of_finiteAvoidance sixth_power_finiteAvoidance

-- [propext, Classical.choice, Quot.sound]
-- [propext, Classical.choice, Quot.sound]

/-! ### Upstream module `ErdosProblems/Erdos477.lean` -/

/-- The original problem, with uniqueness of the pair of summand values. -/
def OriginalStatement : Prop :=
  ∃ f : Polynomial ℤ, 2 ≤ f.natDegree ∧
    ∃ A : Set ℤ, IsTiling A (Set.range (fun k : ℤ => f.eval k))

/-- Replacing integer inputs by nonnegative inputs does not alter the tile. -/
theorem sixth_power_formulation (A : Set ℤ) :
    IsTiling A (Set.range (fun k : ℤ => (Polynomial.X ^ 6 : Polynomial ℤ).eval k)) ↔
      IsTiling A (PowerValues 6) := by
  rw [sixth_power_value_range]

/-- The proposed polynomial has the degree required in the original question. -/
theorem sixth_power_degree_at_least_two :
    2 ≤ (Polynomial.X ^ 6 : Polynomial ℤ).natDegree := by
  rw [sixth_power_natDegree]
  decide

/-- The original affirmative answer, witnessed by the integer polynomial `X^6`. -/
theorem erdos477 : OriginalStatement := by
  obtain ⟨A, hA⟩ := exists_sixth_power_tiling
  exact ⟨Polynomial.X ^ 6, sixth_power_degree_at_least_two, A,
    (sixth_power_formulation A).mpr hA⟩

theorem erdos_477 : OriginalStatement := erdos477

-- [propext, Classical.choice, Quot.sound]

#print axioms erdos_477
-- 'Erdos477.erdos_477' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos477
