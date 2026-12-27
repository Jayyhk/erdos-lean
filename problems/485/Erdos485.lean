import Mathlib

namespace Erdos485

/-
# Erdős Problem 485

Let $f(k)$ be the minimum number of terms in $P(x)^2$, where $P\in \mathbb{Q}[x]$ ranges over all
polynomials with exactly $k$ non-zero terms. Is it true that $f(k)\to\infty$ as $k\to \infty$?

The answer is **yes**, by Schinzel, who proved $f(k) > \frac{\log\log k}{\log 2}$: `erdos_485` shows
that $f(k) \to \infty$.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos485.lean`), with Codex and GPT-5.6
Sol as formal authors; the 22 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_485` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos485/Arithmetic.lean` -/

/-!
# Elementary numerical bounds for Erdős Problem 485

This file isolates the natural-number arithmetic used by the induction in the
formal proof.  The deliberately generous bound

`B t = 1 + 32 ^ (2 ^ (t - 3) - 1)`

starts with `B 3 = 2`, grows more than quadratically from that point onward,
and absorbs the exceptional all-zero contribution appearing in the
coefficient-counting argument.
-/

/-- The explicit support bound used in the induction. -/
def B (t : ℕ) : ℕ :=
  1 + 32 ^ (2 ^ (t - 3) - 1)

@[simp] theorem B_three : B 3 = 2 := by
  norm_num [B]

/-- The explicit bound is monotone (in fact this holds even below `3`, where
the truncated subtractions make it constant). -/
theorem B_mono : Monotone B := by
  intro s t hst
  unfold B
  apply Nat.add_le_add_left
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.sub_le_sub_right
  apply Nat.pow_le_pow_right (by norm_num)
  exact Nat.sub_le_sub_right hst 3

private theorem linear_exponent_le (n : ℕ) :
    3 * n + 5 ≤ 5 * (2 ^ (n + 1) - 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ]
      have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega

/-- The term arising when every auxiliary order is zero is absorbed by `B`.
The division is natural-number division, as it is in the finite counting
argument. -/
theorem all_zero_estimate {t : ℕ} (ht : 4 ≤ t) :
    1 + 8 ^ (t - 2) / 2 ≤ B t := by
  let n := t - 4
  have ht_two : t - 2 = n + 2 := by
    dsimp [n]
    omega
  have ht_three : t - 3 = n + 1 := by
    dsimp [n]
    omega
  have hlhs : 8 ^ (n + 2) / 2 = 2 ^ (3 * n + 5) := by
    rw [show 8 = 2 ^ 3 by norm_num, ← pow_mul]
    rw [show 3 * (n + 2) = (3 * n + 5) + 1 by omega, pow_succ]
    simp
  have hrhs : 32 ^ (2 ^ (n + 1) - 1) =
      2 ^ (5 * (2 ^ (n + 1) - 1)) := by
    rw [show 32 = 2 ^ 5 by norm_num, pow_mul]
  rw [B, ht_two, ht_three, hlhs, hrhs]
  exact Nat.add_le_add_left
    (Nat.pow_le_pow_right (by norm_num) (linear_exponent_le n)) 1

/-- From level `4` onward, the next value of `B` is strictly larger than the
square of the preceding value. -/
theorem B_pred_sq_lt {t : ℕ} (ht : 4 ≤ t) :
    B (t - 1) ^ 2 < B t := by
  have hprev : t - 1 - 3 = t - 4 := by omega
  have hcurr : t - 3 = (t - 4) + 1 := by omega
  have hn : 1 ≤ 2 ^ (t - 4) := Nat.one_le_pow _ _ (by norm_num)
  have hexp : 2 ^ (t - 4) * 2 - 1 =
      (2 ^ (t - 4) - 1) * 2 + 1 := by
    omega
  have hexp_full : 2 ^ (t - 3) - 1 =
      (2 ^ (t - 4) - 1) * 2 + 1 := by
    rw [hcurr, pow_succ, hexp]
  have hrhs : 32 ^ (2 ^ (t - 3) - 1) =
      (32 ^ (2 ^ (t - 4) - 1)) ^ 2 * 32 := by
    rw [hexp_full, pow_add, pow_mul]
    norm_num
  rw [B, B, hprev, hrhs]
  have ha : 1 ≤ 32 ^ (2 ^ (t - 4) - 1) :=
    Nat.one_le_pow _ _ (by norm_num)
  nlinarith

/-- A simpler, looser upper bound useful when only a closed expression is
needed. -/
theorem B_le_coarse (t : ℕ) :
    B t ≤ 1 + 32 ^ (2 ^ t) := by
  unfold B
  apply Nat.add_le_add_left
  apply Nat.pow_le_pow_right (by norm_num)
  exact (Nat.sub_le _ _).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le t 3))

/-! ### Upstream module `ErdosProblems/Erdos485/Basic.lean` -/

/-!
# Basic definitions for Erdős Problem 485

For a polynomial over `ℚ`, `termCount` is the number of nonzero
coefficients.  The set `squareTermCounts k` consists of all term counts of
squares of polynomials having exactly `k` terms, and `f k` is its least
element.

This file also records the elementary order-theoretic part of the problem:
the infimum is always attained, including at `k = 0`, and any uniform bound

`termCount P ≤ 1 + 32 ^ (2 ^ termCount (P ^ 2))`

for polynomials with at least two terms implies `f k → ∞`.
-/

section

open _root_.Filter _root_.Polynomial

noncomputable section

/-- The number of nonzero coefficients (terms) of a rational polynomial. -/
def termCount (P : ℚ[X]) : ℕ :=
  P.support.card

/-- The possible numbers of terms in `P²`, as `P` ranges over rational
polynomials having exactly `k` terms. -/
def squareTermCounts (k : ℕ) : Set ℕ :=
  {m | ∃ P : ℚ[X], termCount P = k ∧ termCount (P ^ 2) = m}

/-- An explicit polynomial with support `range k`.  Defining it through its
finitely supported coefficient function makes the `k = 0` case definitionally
the zero polynomial. -/
private def densePolynomial (k : ℕ) : ℚ[X] :=
  ⟨AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (Finset.range k)
      (fun n ↦ if n < k then (1 : ℚ) else 0)
      (by simp_all [Finset.mem_range])⟩

private theorem densePolynomial_support (k : ℕ) :
    (densePolynomial k).support = Finset.range k := by
  ext n
  simp [densePolynomial, Polynomial.support, Finset.mem_range]

private theorem densePolynomial_termCount (k : ℕ) :
    termCount (densePolynomial k) = k := by
  simp [termCount, densePolynomial_support]

/-- For every `k`, there is a rational polynomial with exactly `k` terms;
hence the set over which `f k` is minimized is nonempty. -/
theorem squareTermCounts_nonempty (k : ℕ) : (squareTermCounts k).Nonempty := by
  refine ⟨termCount ((densePolynomial k) ^ 2), densePolynomial k, ?_, rfl⟩
  exact densePolynomial_termCount k

/-- The minimum possible term count in a square of a `k`-term rational
polynomial. -/
def f (k : ℕ) : ℕ :=
  sInf (squareTermCounts k)

/-- The infimum defining `f` is attained by an actual rational polynomial. -/
theorem f_attained (k : ℕ) :
    ∃ P : ℚ[X], termCount P = k ∧ termCount (P ^ 2) = f k := by
  simpa only [f, squareTermCounts, Set.mem_ofPred_eq] using
    Nat.sInf_mem (squareTermCounts_nonempty k)

/-- The elementary final step of the resolution of Erdős Problem 485.

The assumed estimate says that a polynomial with at least two terms cannot
have a square with boundedly many terms while its own term count becomes
arbitrarily large.  Applying it to a minimizer for each `k` proves that `f`
tends to infinity. -/
theorem tendsto_f_atTop_of_uniform_bound
    (hbound : ∀ P : ℚ[X], 2 ≤ termCount P →
      termCount P ≤ 1 + 32 ^ (2 ^ termCount (P ^ 2))) :
    Tendsto f atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨2 + 32 ^ (2 ^ B), ?_⟩
  intro k hk
  by_contra hfB
  have hfB' : f k ≤ B := Nat.le_of_lt (Nat.lt_of_not_ge hfB)
  obtain ⟨P, hPk, hP2⟩ := f_attained k
  have hP_ge_two : 2 ≤ termCount P :=
    (Nat.le_add_right 2 (32 ^ (2 ^ B))).trans (hk.trans_eq hPk.symm)
  have hk_upper : k ≤ 1 + 32 ^ (2 ^ f k) := by
    simpa only [hPk, hP2] using hbound P hP_ge_two
  have hpow : 32 ^ (2 ^ f k) ≤ 32 ^ (2 ^ B) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hfB')
  omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/Hajos.lean` -/

/-!
# Hajós' lemma for sparse polynomials

The key operation in the usual proof is the Euler reduction
`X * P.derivative - C n * P`.  In characteristic zero its support is exactly the
support of `P` with the exponent `n` removed.  At a nonzero root it lowers the
root multiplicity by at most one.  Strong induction on the support then gives
Hajós' bound.
-/

noncomputable section

section

open _root_.Polynomial

section Hajos

variable {K : Type*} [Field K] [CharZero K]

/-- The Euler reduction which deletes the term of exponent `n`. -/
def eulerReduce (p : K[X]) (n : ℕ) : K[X] :=
  X * p.derivative - C (n : K) * p

@[simp]
theorem coeff_eulerReduce (p : K[X]) (n k : ℕ) :
    (eulerReduce p n).coeff k = ((k : K) - (n : K)) * p.coeff k := by
  cases k with
  | zero => simp [eulerReduce]
  | succ k =>
      simp only [eulerReduce, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul,
        Nat.cast_succ]
      ring

/-- In characteristic zero, Euler reduction removes exactly the selected term. -/
theorem support_eulerReduce (p : K[X]) (n : ℕ) :
    (eulerReduce p n).support = p.support.erase n := by
  ext k
  simp only [mem_support_iff, coeff_eulerReduce, mul_ne_zero_iff, Finset.mem_erase]
  constructor
  · rintro ⟨hkn, hk⟩
    exact ⟨fun h ↦ hkn (by simp [h]), hk⟩
  · rintro ⟨hkn, hk⟩
    exact ⟨sub_ne_zero.mpr (Nat.cast_injective.ne hkn), hk⟩

theorem card_support_eulerReduce {p : K[X]} {n : ℕ} (hn : n ∈ p.support) :
    (eulerReduce p n).support.card + 1 = p.support.card := by
  have hpos : 0 < p.support.card := Finset.card_pos.mpr ⟨n, hn⟩
  rw [support_eulerReduce, Finset.card_erase_of_mem hn]
  omega

omit [CharZero K] in
/-- A nonzero monomial cannot vanish at a nonzero point. -/
theorem two_le_card_support_of_isRoot {p : K[X]} {a : K}
    (hp : p ≠ 0) (ha : a ≠ 0) (hroot : p.IsRoot a) :
    2 ≤ p.support.card := by
  by_contra h
  have hcard : p.support.card ≤ 1 := by omega
  obtain ⟨n, c, rfl⟩ := Polynomial.card_support_le_one_iff_monomial.mp hcard
  have hc : c ≠ 0 := by
    intro hc
    apply hp
    simp [hc]
  have heval : (monomial n c).eval a ≠ 0 := by
    simp [Polynomial.eval_monomial, hc, ha]
  exact heval hroot

/-- **Hajós' lemma.**  The multiplicity of a nonzero root of a nonzero
characteristic-zero polynomial is strictly smaller than its number of terms. -/
theorem hajos_rootMultiplicity_lt_support_card {p : K[X]} {a : K}
    (hp : p ≠ 0) (ha : a ≠ 0) :
    p.rootMultiplicity a < p.support.card := by
  induction hcard : p.support.card using Nat.strong_induction_on generalizing p with
  | h N ih =>
      by_cases hroot : p.IsRoot a
      · have htwo : 2 ≤ p.support.card :=
          two_le_card_support_of_isRoot hp ha hroot
        obtain ⟨n, hn⟩ := p.support.nonempty_of_ne_empty (by
          intro hs
          simp [hs] at htwo)
        let q : K[X] := eulerReduce p n
        have hqcard : q.support.card + 1 = p.support.card := by
          simpa [q] using card_support_eulerReduce hn
        have hqcard_pos : 0 < q.support.card := by omega
        have hq : q ≠ 0 := by
          intro hqzero
          have : q.support.card = 0 := Polynomial.card_support_eq_zero.mpr hqzero
          omega
        have hqlt : q.support.card < N := by omega
        have hiq : q.rootMultiplicity a < q.support.card :=
          ih q.support.card hqlt hq rfl
        have hderiv :
            p.derivative.rootMultiplicity a = p.rootMultiplicity a - 1 :=
          Polynomial.derivative_rootMultiplicity_of_root hroot
        have hmult : p.rootMultiplicity a - 1 ≤ q.rootMultiplicity a := by
          rw [Polynomial.le_rootMultiplicity_iff hq]
          have hdderiv :
              (X - C a) ^ (p.rootMultiplicity a - 1) ∣ p.derivative := by
            rw [← hderiv]
            exact p.derivative.pow_rootMultiplicity_dvd a
          have hdp : (X - C a) ^ (p.rootMultiplicity a - 1) ∣ p :=
            (pow_dvd_pow (X - C a) (Nat.sub_le _ _)).trans
              (p.pow_rootMultiplicity_dvd a)
          apply dvd_sub
          · exact dvd_mul_of_dvd_right hdderiv X
          · exact dvd_mul_of_dvd_right hdp (C (n : K))
        have hrpos : 0 < p.rootMultiplicity a :=
          (Polynomial.rootMultiplicity_pos hp).mpr hroot
        omega
      · rw [Polynomial.rootMultiplicity_eq_zero hroot]
        have hnecard : p.support.card ≠ 0 := fun h ↦
          hp (Polynomial.card_support_eq_zero.mp h)
        omega

/-- A convenient inequality form of Hajós' lemma. -/
theorem hajos_support_bound {p : K[X]} {a : K} (hp : p ≠ 0) (ha : a ≠ 0)
    {m : ℕ} (hm : m ≤ p.rootMultiplicity a) :
    m + 1 ≤ p.support.card := by
  have h := hajos_rootMultiplicity_lt_support_card hp ha
  omega

omit [CharZero K] in
/-- Reflection, and hence reversal, preserves the number of nonzero terms. -/
theorem card_support_reflect (p : K[X]) (N : ℕ) :
    (p.reflect N).support.card = p.support.card := by
  rw [Polynomial.reflect_support,
    Finset.card_image_of_injective _ (Polynomial.revAt N).injective]

omit [CharZero K] in
theorem card_support_reverse (p : K[X]) :
    p.reverse.support.card = p.support.card := by
  exact card_support_reflect p p.natDegree

section AlgebraicallyClosed

variable [IsAlgClosed K]

/-- A polynomial with nonzero constant coefficient and positive degree has a
nonzero root; applying Hajós to its square gives the first nontrivial square
support bound. -/
theorem three_le_sq_support_card_of_coeff_zero_ne_algClosed {p : K[X]}
    (hp0 : p.coeff 0 ≠ 0) (hdeg : 0 < p.natDegree) :
    3 ≤ (p ^ 2).support.card := by
  have hp : p ≠ 0 := by
    intro hp
    simp [hp] at hp0
  have hpdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp]
    exact_mod_cast hdeg.ne'
  obtain ⟨a, haRoot⟩ := IsAlgClosed.exists_root p hpdeg
  have ha : a ≠ 0 := by
    intro ha
    subst a
    apply hp0
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact haRoot
  have hpSq : p ^ 2 ≠ 0 := pow_ne_zero _ hp
  have hm : 2 ≤ (p ^ 2).rootMultiplicity a := by
    rw [pow_two, Polynomial.rootMultiplicity_mul (mul_ne_zero hp hp)]
    have hpos : 0 < p.rootMultiplicity a :=
      (Polynomial.rootMultiplicity_pos hp).mpr haRoot
    omega
  exact hajos_support_bound hpSq ha hm

end AlgebraicallyClosed

/-- The algebraically-closed hypothesis in the preceding lemma can be removed
by mapping to an algebraic closure.  Injectivity of the coefficient map
preserves support exactly. -/
theorem three_le_sq_support_card_of_coeff_zero_ne {p : K[X]}
    (hp0 : p.coeff 0 ≠ 0) (hdeg : 0 < p.natDegree) :
    3 ≤ (p ^ 2).support.card := by
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hι : Function.Injective ι := RingHom.injective ι
  let q : (AlgebraicClosure K)[X] := p.map ι
  have hq0 : q.coeff 0 ≠ 0 := by
    intro hzero
    apply hp0
    apply hι
    simpa [q, ι] using hzero
  have hqdeg : 0 < q.natDegree := by
    change 0 < (p.map ι).natDegree
    rw [Polynomial.natDegree_map_eq_of_injective hι]
    exact hdeg
  have hqbound : 3 ≤ (q ^ 2).support.card :=
    three_le_sq_support_card_of_coeff_zero_ne_algClosed hq0 hqdeg
  have hpow : q ^ 2 = (p ^ 2).map ι := by
    simp [q, Polynomial.map_pow]
  rw [hpow, Polynomial.support_map_of_injective (p ^ 2) hι] at hqbound
  exact hqbound

/-- If a characteristic-zero polynomial has at least two terms, then its
square has at least three terms.  Reversal removes its largest monomial factor:
`p.reverse` has nonzero constant coefficient, the same number of terms as `p`,
and reversal commutes with squaring. -/
theorem three_le_sq_support_card {p : K[X]} (hpterms : 2 ≤ p.support.card) :
    3 ≤ (p ^ 2).support.card := by
  have hp : p ≠ 0 := by
    intro hpzero
    simp [hpzero] at hpterms
  let q : K[X] := p.reverse
  have hqterms : 2 ≤ q.support.card := by
    simpa [q, card_support_reverse] using hpterms
  have hq0 : q.coeff 0 ≠ 0 := by
    simpa [q] using (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hqdeg : 0 < q.natDegree := by
    by_contra hdeg
    have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
    have hqeq : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hcard : q.support.card ≤ 1 := by
      rw [hqeq]
      simpa using
        (Polynomial.card_support_C_mul_X_pow_le_one (R := K)
          (c := q.coeff 0) (n := 0))
    omega
  have hqbound : 3 ≤ (q ^ 2).support.card :=
    three_le_sq_support_card_of_coeff_zero_ne hq0 hqdeg
  have hreverse : (p ^ 2).reverse = q ^ 2 := by
    simp [q, pow_two, Polynomial.reverse_mul_of_domain]
  calc
    3 ≤ (q ^ 2).support.card := hqbound
    _ = (p ^ 2).reverse.support.card := congrArg (fun r : K[X] ↦ r.support.card) hreverse.symm
    _ = (p ^ 2).support.card := card_support_reverse (p ^ 2)

end Hajos

end

end
/-! ### Upstream module `ErdosProblems/Erdos485/SquareDescent.lean` -/

/-!
# Square descent for sparse polynomials

The key observation is that, in characteristic zero, squaring cannot hide the
least exponent outside a prescribed divisibility class.  If `n` is the least
exponent of `A` not divisible by `d`, all the interior summands in the
convolution formula for the coefficient of degree `n` vanish.  That
coefficient is therefore `2 * A.coeff 0 * A.coeff n`, which is nonzero.
-/

section

open _root_.Polynomial

noncomputable section

/-- A polynomial whose support is contained in the multiples of `d` is a
polynomial in `X ^ d`.  The witness is obtained by dividing all exponents by
`d`. -/
theorem exists_eq_comp_X_pow_of_support_dvd
    {R : Type*} [CommSemiring R] (A : R[X]) (d : ℕ)
    (hdiv : ∀ n ∈ A.support, d ∣ n) :
    ∃ B : R[X], A = B.comp (X ^ d) := by
  classical
  let B : R[X] := ∑ n ∈ A.support, C (A.coeff n) * X ^ (n / d)
  refine ⟨B, ?_⟩
  calc
    A = ∑ n ∈ A.support, C (A.coeff n) * X ^ n :=
      A.as_sum_support_C_mul_X_pow
    _ = ∑ n ∈ A.support,
          (C (A.coeff n) * X ^ (n / d)).comp (X ^ d) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Polynomial.C_mul_comp, Polynomial.X_pow_comp]
      rw [← pow_mul, Nat.mul_div_cancel' (hdiv n hn)]
    _ = B.comp (X ^ d) := by
      dsimp only [B]
      rw [Polynomial.sum_comp]

/-- If a polynomial over a characteristic-zero field has nonzero constant
coefficient and every exponent occurring in its square is divisible by `d`,
then every exponent occurring in the polynomial itself is divisible by `d`.

This is the square-descent step used in the proof of Erdős Problem 485. -/
theorem square_support_dvd_imp_support_dvd
    {K : Type*} [Field K] [CharZero K]
    (A : K[X]) (d : ℕ) (hA0 : A.coeff 0 ≠ 0) (_hd : 0 < d)
    (hSq : ∀ n ∈ (A ^ 2).support, d ∣ n) :
    ∀ n ∈ A.support, d ∣ n := by
  classical
  by_contra h
  push Not at h
  let bad : Finset ℕ := A.support.filter fun n ↦ ¬d ∣ n
  have hbad : bad.Nonempty := by
    obtain ⟨n, hnA, hn⟩ := h
    exact ⟨n, by simp [bad, hnA, hn]⟩
  let n : ℕ := bad.min' hbad
  have hn_bad : n ∈ bad := Finset.min'_mem bad hbad
  have hnA : n ∈ A.support := (Finset.mem_filter.mp hn_bad).1
  have hnd : ¬d ∣ n := (Finset.mem_filter.mp hn_bad).2
  have hn0 : n ≠ 0 := by
    intro hn
    apply hnd
    simp [hn]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hminimal {k : ℕ} (hk : k < n) (hkA : k ∈ A.support) : d ∣ k := by
    by_contra hkd
    have hkbad : k ∈ bad := by simp [bad, hkA, hkd]
    have hnk : n ≤ k := Finset.min'_le bad k hkbad
    omega
  have hinterior {k : ℕ} (hk : k ∈ Finset.range n) (hk0 : k ≠ 0) :
      A.coeff k * A.coeff (n - k) = 0 := by
    have hkn : k < n := Finset.mem_range.mp hk
    by_cases hkcoeff : A.coeff k = 0
    · simp [hkcoeff]
    have hkA : k ∈ A.support := Polynomial.mem_support_iff.mpr hkcoeff
    have hdk : d ∣ k := hminimal hkn hkA
    have hsub_lt : n - k < n := Nat.sub_lt hnpos (Nat.pos_of_ne_zero hk0)
    have hsubcoeff : A.coeff (n - k) = 0 := by
      by_contra hsubcoeff
      have hsubA : n - k ∈ A.support :=
        Polynomial.mem_support_iff.mpr hsubcoeff
      have hdsub : d ∣ n - k := hminimal hsub_lt hsubA
      apply hnd
      rw [← Nat.sub_add_cancel hkn.le]
      exact Nat.dvd_add hdsub hdk
    simp [hsubcoeff]
  have hcoeff : (A ^ 2).coeff n = 2 * A.coeff 0 * A.coeff n := by
    rw [pow_two, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    have hfirst :
        (∑ k ∈ Finset.range n, A.coeff k * A.coeff (n - k)) =
          A.coeff 0 * A.coeff n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        exact hinterior hk hk0
      · simp [hnpos.ne']
    rw [hfirst]
    simp
    ring
  have hncoeff : A.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hnA
  have hsqcoeff : (A ^ 2).coeff n ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA0) hncoeff
  exact hnd (hSq n (Polynomial.mem_support_iff.mpr hsqcoeff))

/-- Composition form of `square_support_dvd_imp_support_dvd`: under the same
hypotheses, `A` is a polynomial in `X ^ d`. -/
theorem exists_eq_comp_X_pow_of_square_support_dvd
    {K : Type*} [Field K] [CharZero K]
    (A : K[X]) (d : ℕ) (hA0 : A.coeff 0 ≠ 0) (hd : 0 < d)
    (hSq : ∀ n ∈ (A ^ 2).support, d ∣ n) :
    ∃ B : K[X], A = B.comp (X ^ d) :=
  exists_eq_comp_X_pow_of_support_dvd A d
    (square_support_dvd_imp_support_dvd A d hA0 hd hSq)

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/Normalization.lean` -/

/-!
# Primitive normalization for Erdős Problem 485

This file records the support bookkeeping needed to replace a polynomial by
one whose square has nonzero constant coefficient and primitive exponent
set.  The normalization uses polynomial reversal to remove the initial
monomial and then the square-descent lemma.
-/

section

open _root_.Polynomial

noncomputable section

/-- Substitution `X ↦ X^d`, for positive `d`, sends the support bijectively
to its dilation by `d`. -/
theorem support_comp_X_pow {R : Type*} [Semiring R] (p : R[X]) {d : ℕ} (hd : 0 < d) :
    (p.comp (X ^ d)).support = p.support.image (fun n ↦ d * n) := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  ext k
  simp only [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff, Finset.mem_image]
  constructor
  · intro hk
    obtain ⟨n, hn, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [← pow_mul, Polynomial.coeff_C_mul_X_pow] at hterm
    have hkn : k = d * n := by
      exact (ite_ne_right_iff.mp hterm).1
    exact ⟨n, Polynomial.mem_support_iff.mp hn, hkn.symm⟩
  · rintro ⟨n, hn, rfl⟩
    rw [Finset.sum_eq_single n]
    · rw [← pow_mul, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact hn
    · intro m hm hmn
      have hne : d * n ≠ d * m := by
        exact fun h ↦ hmn (Nat.eq_of_mul_eq_mul_left hd h.symm)
      rw [← pow_mul, Polynomial.coeff_C_mul_X_pow, if_neg hne]
    · simp [hn]

/-- In particular, positive monomial substitution preserves support
cardinality. -/
theorem card_support_comp_X_pow {R : Type*} [Semiring R] (p : R[X]) {d : ℕ}
    (hd : 0 < d) :
    (p.comp (X ^ d)).support.card = p.support.card := by
  rw [support_comp_X_pow p hd]
  exact Finset.card_image_of_injective _ fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h

/-- The gcd of a dilated finite exponent set is dilated by the same factor. -/
theorem finset_gcd_image_mul_left (s : Finset ℕ) (d : ℕ) :
    (s.image (fun n ↦ d * n)).gcd id = d * s.gcd id := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
      simp [ih]

/-- Data supplied by primitive normalization.  `original` is retained in the
structure so later arguments can use the support-count equalities without
unfolding the construction. -/
structure PrimitiveNormalization {K : Type*} [Field K] [CharZero K]
    (P : K[X]) where
  /-- The polynomial after reversal, gcd extraction, and square descent. -/
  poly : K[X]
  /-- The common divisor extracted from the square's exponents. -/
  dilation : ℕ
  dilation_pos : 0 < dilation
  reversed_eq_comp : P.reverse = poly.comp (X ^ dilation)
  coeff_zero_ne : poly.coeff 0 ≠ 0
  two_le_support : 2 ≤ poly.support.card
  card_support_eq : poly.support.card = P.support.card
  card_sq_support_eq : (poly ^ 2).support.card = (P ^ 2).support.card
  three_le_sq_support : 3 ≤ (poly ^ 2).support.card
  primitive_sq_support : (poly ^ 2).support.gcd id = 1
  natDegree_sq : (poly ^ 2).natDegree = 2 * poly.natDegree

/-- Every polynomial with at least two terms admits primitive normalization.

Reversal removes its initial monomial (without changing any support count).
The gcd of the exponents in the reversed square is then extracted, and
square descent supplies the normalized polynomial. -/
theorem exists_primitiveNormalization {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (hP : 2 ≤ P.support.card) :
    Nonempty (PrimitiveNormalization P) := by
  classical
  have hPne : P ≠ 0 := by
    intro h
    simp [h] at hP
  let A : K[X] := P.reverse
  have hA0 : A.coeff 0 ≠ 0 := by
    simpa [A] using Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hAcard : A.support.card = P.support.card := by
    exact card_support_reverse P
  have hAcard2 : 2 ≤ A.support.card := by omega
  have hAdeg : 0 < A.natDegree := by
    by_contra h
    have hdeg0 : A.natDegree = 0 := by omega
    have hsub : A.support ⊆ {0} := by
      intro n hn
      have hnle : n ≤ A.natDegree := Polynomial.le_natDegree_of_ne_zero
        (Polynomial.mem_support_iff.mp hn)
      simp only [Finset.mem_singleton] at hnle ⊢
      omega
    have hcardle : A.support.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  have hAne : A ≠ 0 := by
    exact fun h ↦ hA0 (by simp [h])
  have hAsqne : A ^ 2 ≠ 0 := pow_ne_zero _ hAne
  have hAsqdeg : 0 < (A ^ 2).natDegree := by
    rw [Polynomial.natDegree_pow]
    omega
  let d : ℕ := (A ^ 2).support.gcd id
  have hd0 : d ≠ 0 := by
    change (A ^ 2).support.gcd id ≠ 0
    rw [Finset.gcd_ne_zero_iff]
    exact ⟨(A ^ 2).natDegree,
      Polynomial.natDegree_mem_support_of_nonzero hAsqne, hAsqdeg.ne'⟩
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hdiv : ∀ n ∈ (A ^ 2).support, d ∣ n := by
    intro n hn
    exact Finset.gcd_dvd hn
  obtain ⟨B, hAB⟩ := exists_eq_comp_X_pow_of_square_support_dvd A d hA0 hd hdiv
  have hB0 : B.coeff 0 ≠ 0 := by
    have hcoeff : A.coeff 0 = B.coeff 0 := by
      calc
        A.coeff 0 = A.eval 0 := Polynomial.coeff_zero_eq_eval_zero A
        _ = (B.comp (X ^ d)).eval 0 := congrArg (Polynomial.eval 0) hAB
        _ = B.coeff 0 := by
          rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
            zero_pow hd.ne']
          exact (Polynomial.coeff_zero_eq_eval_zero B).symm
    exact hcoeff ▸ hA0
  have hBcard : B.support.card = P.support.card := by
    have hcompcard := card_support_comp_X_pow B hd
    rw [← hAB] at hcompcard
    exact hcompcard.symm.trans hAcard
  have hsqcomp : A ^ 2 = (B ^ 2).comp (X ^ d) := by
    rw [hAB]
    simp only [pow_two, Polynomial.mul_comp]
  have hAsqcardP : (A ^ 2).support.card = (P ^ 2).support.card := by
    have hrev : A ^ 2 = (P ^ 2).reverse := by
      simp only [A, pow_two, Polynomial.reverse_mul_of_domain]
    rw [hrev, card_support_reverse]
  have hBsqcard : (B ^ 2).support.card = (P ^ 2).support.card := by
    have hcompcard := card_support_comp_X_pow (B ^ 2) hd
    rw [← hsqcomp] at hcompcard
    exact hcompcard.symm.trans hAsqcardP
  have hprimitive : (B ^ 2).support.gcd id = 1 := by
    have hsupp : (A ^ 2).support =
        (B ^ 2).support.image (fun n ↦ d * n) := by
      rw [hsqcomp, support_comp_X_pow (B ^ 2) hd]
    have hgcd : d = d * (B ^ 2).support.gcd id := by
      calc
        d = (A ^ 2).support.gcd id := rfl
        _ = ((B ^ 2).support.image (fun n ↦ d * n)).gcd id := by rw [hsupp]
        _ = d * (B ^ 2).support.gcd id := finset_gcd_image_mul_left _ _
    have hone : 1 = (B ^ 2).support.gcd id := by
      apply Nat.eq_of_mul_eq_mul_left hd
      simpa using hgcd
    exact hone.symm
  exact ⟨{
    poly := B
    dilation := d
    dilation_pos := hd
    reversed_eq_comp := hAB
    coeff_zero_ne := hB0
    two_le_support := by rw [hBcard]; exact hP
    card_support_eq := hBcard
    card_sq_support_eq := hBsqcard
    three_le_sq_support := by
      apply three_le_sq_support_card_of_coeff_zero_ne hB0
      by_contra hdeg
      have hdeg0 : B.natDegree = 0 := by omega
      have hsub : B.support ⊆ {0} := by
        intro n hn
        have hnle : n ≤ B.natDegree := Polynomial.le_natDegree_of_ne_zero
          (Polynomial.mem_support_iff.mp hn)
        simp only [Finset.mem_singleton] at hnle ⊢
        omega
      have hcardle : B.support.card ≤ 1 := by simpa using Finset.card_le_card hsub
      rw [hBcard] at hcardle
      omega
    primitive_sq_support := hprimitive
    natDegree_sq := by simp [Polynomial.natDegree_pow] }⟩

/-- The increasing enumeration of the normalized square's support. -/
def PrimitiveNormalization.sqExponent {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) :
    Fin (N.poly ^ 2).support.card ↪o ℕ :=
  (N.poly ^ 2).support.orderEmbOfFin rfl

theorem PrimitiveNormalization.sqExponent_mem {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P)
    (i : Fin (N.poly ^ 2).support.card) :
    N.sqExponent i ∈ (N.poly ^ 2).support :=
  Finset.orderEmbOfFin_mem _ _ _

theorem PrimitiveNormalization.sqExponent_range {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) :
    Set.range N.sqExponent = (N.poly ^ 2).support :=
  Finset.range_orderEmbOfFin _ _

/-- The normalized polynomial is genuinely nonconstant. -/
theorem PrimitiveNormalization.natDegree_pos {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) : 0 < N.poly.natDegree := by
  by_contra hdeg
  have hdeg0 : N.poly.natDegree = 0 := by omega
  have hsub : N.poly.support ⊆ {0} := by
    intro n hn
    have hnle : n ≤ N.poly.natDegree := Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hn)
    simp only [Finset.mem_singleton] at hnle ⊢
    omega
  have hcardle : N.poly.support.card ≤ 1 := by simpa using Finset.card_le_card hsub
  have hcardge : 2 ≤ N.poly.support.card := N.two_le_support
  omega

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/Trinomial.lean` -/

/-!
# The normalized trinomial base case for Erdős problem 485

This file formalizes the root-uniqueness argument in Schinzel's proof.  A
polynomial whose square has support `{0,u,n}` with `gcd u n = 1` has only one
distinct root.  Hajós' multiplicity bound then forces that root to be simple,
so the polynomial is a binomial.
-/

section

open _root_.Polynomial

noncomputable section

section AlgebraicallyClosed

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The algebraically closed form of Schinzel's trinomial base case. -/
theorem card_support_eq_two_of_sq_support_eq_three_of_primitive
    {f : K[X]} (hf0 : f.coeff 0 ≠ 0) (hftwo : 2 ≤ f.support.card)
    (hthree : (f ^ 2).support.card = 3)
    (hprimitive : (f ^ 2).support.gcd id = 1) :
    f.support.card = 2 := by
  classical
  let q : K[X] := f ^ 2
  have hq0 : q.coeff 0 ≠ 0 := by
    simpa [q, pow_two] using mul_ne_zero hf0 hf0
  have hq : q ≠ 0 := fun h ↦ hq0 (by simp [h])
  have hqcard : q.support.card = 3 := by simpa [q] using hthree
  let e : Fin 3 ↪o ℕ := q.support.orderEmbOfFin hqcard
  let i0 : Fin 3 := ⟨0, by omega⟩
  let i1 : Fin 3 := ⟨1, by omega⟩
  let i2 : Fin 3 := ⟨2, by omega⟩
  let u : ℕ := e i1
  let n : ℕ := e i2
  have hi01 : i0 < i1 := by simp [i0, i1]
  have hi12 : i1 < i2 := by simp [i1, i2]
  have he01 : e i0 < e i1 := e.lt_iff_lt.mpr hi01
  have he12 : e i1 < e i2 := e.lt_iff_lt.mpr hi12
  have hsupp : q.support = {e i0, u, n} := by
    rw [← q.support.image_orderEmbOfFin_univ hqcard]
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [e, i0, i1, i2, u, n]
    · intro hk
      rcases hk with hk | hk | hk
      · exact ⟨i0, by simpa [e] using hk.symm⟩
      · exact ⟨i1, by simpa [e, u] using hk.symm⟩
      · exact ⟨i2, by simpa [e, n] using hk.symm⟩
  have he0 : e i0 = 0 := by
    have hz : 0 ∈ q.support := Polynomial.mem_support_iff.mpr hq0
    rw [hsupp] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz
    · exact hz.symm
    · have : e i0 < 0 := by simpa [u, hz] using he01
      omega
    · have h02 : e i0 < e i2 := he01.trans he12
      have : e i0 < 0 := by simpa [n, hz] using h02
      omega
  have hu_pos : 0 < u := by
    simpa [u, he0] using he01
  have hun : u < n := by simpa [u, n] using he12
  have hnq : n = q.natDegree := by
    have hnd : q.natDegree ∈ q.support := q.natDegree_mem_support_of_nonzero hq
    rw [hsupp] at hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnd
    rcases hnd with hnd | hnd | hnd
    · have hqdeg : 0 < q.natDegree := by
        have hfdeg : 0 < f.natDegree := by
          by_contra hfdeg
          have hfdeg0 : f.natDegree = 0 := by omega
          have hcard : f.support.card ≤ 1 := by
            exact (Polynomial.card_supp_le_succ_natDegree f).trans (by omega)
          omega
        simp only [q, Polynomial.natDegree_pow]
        omega
      rw [he0] at hnd
      omega
    · have hnmem : n ∈ q.support := by rw [hsupp]; simp
      have hnle : n ≤ q.natDegree :=
        q.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hnmem)
      have humem : u ∈ q.support := by rw [hsupp]; simp
      have hule : u ≤ q.natDegree :=
        q.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp humem)
      omega
    · exact hnd.symm
  have hcoprime : u.Coprime n := by
    have hp : q.support.gcd id = 1 := by simpa [q] using hprimitive
    rw [hsupp, he0] at hp
    exact Nat.coprime_iff_gcd_eq_one.mpr (by
      simpa [gcd_eq_nat_gcd] using hp)
  let c0 : K := q.coeff 0
  let cu : K := q.coeff u
  let cn : K := q.coeff n
  have hcu : cu ≠ 0 := by
    exact Polynomial.mem_support_iff.mp (by rw [hsupp]; simp)
  have hcn : cn ≠ 0 := by
    exact Polynomial.mem_support_iff.mp (by rw [hsupp]; simp)
  have hqform : q = C c0 + C cu * X ^ u + C cn * X ^ n := by
    rw [q.as_sum_support_C_mul_X_pow, hsupp, he0]
    have h0 : 0 ∉ ({u, n} : Finset ℕ) := by
      simp [hu_pos.ne, (hu_pos.trans hun).ne]
    have hu : u ∉ ({n} : Finset ℕ) := by simp [hun.ne]
    rw [Finset.sum_insert h0, Finset.sum_insert hu, Finset.sum_singleton]
    simp [c0, cu, cn]
    ring
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hfdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hf]
    exact_mod_cast (show f.natDegree ≠ 0 by
      intro h
      have hcard : f.support.card ≤ 1 := by
        exact (Polynomial.card_supp_le_succ_natDegree f).trans (by omega)
      omega)
  obtain ⟨a, haRoot⟩ := IsAlgClosed.exists_root f hfdeg
  have haeval : f.eval a = 0 := Polynomial.IsRoot.def.mp haRoot
  have ha : a ≠ 0 := by
    intro ha
    subst a
    apply hf0
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact haeval
  have hroot_unique : ∀ b, f.IsRoot b → b = a := by
    intro b hbRoot
    have hbeval : f.eval b = 0 := Polynomial.IsRoot.def.mp hbRoot
    have hb : b ≠ 0 := by
      intro hb
      subst b
      apply hf0
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hbeval
    have hqa : q.eval a = 0 := by simp [q, haeval]
    have hqb : q.eval b = 0 := by simp [q, hbeval]
    have hqda : q.derivative.eval a = 0 := by
      simp [q, pow_two, haeval]
    have hqdb : q.derivative.eval b = 0 := by
      simp [q, pow_two, hbeval]
    have hqa' : c0 + cu * a ^ u + cn * a ^ n = 0 := by
      simpa [hqform] using hqa
    have hqb' : c0 + cu * b ^ u + cn * b ^ n = 0 := by
      simpa [hqform] using hqb
    have hqda' :
        cu * ((u : K) * a ^ (u - 1)) + cn * ((n : K) * a ^ (n - 1)) = 0 := by
      simpa [hqform, Polynomial.derivative_X_pow] using hqda
    have hqdb' :
        cu * ((u : K) * b ^ (u - 1)) + cn * ((n : K) * b ^ (n - 1)) = 0 := by
      simpa [hqform, Polynomial.derivative_X_pow] using hqdb
    have hpow (x : K) {k : ℕ} (hk : 0 < k) : x * x ^ (k - 1) = x ^ k := by
      calc
        x * x ^ (k - 1) = x ^ (k - 1) * x := mul_comm _ _
        _ = x ^ ((k - 1) + 1) := (pow_succ x (k - 1)).symm
        _ = x ^ k := by rw [Nat.sub_add_cancel hk]
    have hn_pos : 0 < n := hu_pos.trans hun
    have hea : (u : K) * cu * a ^ u + (n : K) * cn * a ^ n = 0 := by
      calc
        (u : K) * cu * a ^ u + (n : K) * cn * a ^ n =
            a * (cu * ((u : K) * a ^ (u - 1)) +
              cn * ((n : K) * a ^ (n - 1))) := by
                rw [← hpow a hu_pos, ← hpow a hn_pos]
                ring
        _ = 0 := by rw [hqda']; simp
    have heb : (u : K) * cu * b ^ u + (n : K) * cn * b ^ n = 0 := by
      calc
        (u : K) * cu * b ^ u + (n : K) * cn * b ^ n =
            b * (cu * ((u : K) * b ^ (u - 1)) +
              cn * ((n : K) * b ^ (n - 1))) := by
                rw [← hpow b hu_pos, ← hpow b hn_pos]
                ring
        _ = 0 := by rw [hqdb']; simp
    have hsum : cu * (a ^ u - b ^ u) + cn * (a ^ n - b ^ n) = 0 := by
      linear_combination hqa' - hqb'
    have hweighted :
        (u : K) * cu * (a ^ u - b ^ u) +
          (n : K) * cn * (a ^ n - b ^ n) = 0 := by
      linear_combination hea - heb
    have hcoef : ((n : K) - (u : K)) ≠ 0 := by
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hun.ne')
    have haupow : a ^ u = b ^ u := by
      have hz : ((n : K) - (u : K)) * (cu * (a ^ u - b ^ u)) = 0 := by
        linear_combination (n : K) * hsum - hweighted
      have hz' : cu * (a ^ u - b ^ u) = 0 :=
        (mul_eq_zero.mp hz).resolve_left hcoef
      have : a ^ u - b ^ u = 0 := (mul_eq_zero.mp hz').resolve_left hcu
      exact sub_eq_zero.mp this
    have hanpow : a ^ n = b ^ n := by
      have hz : ((n : K) - (u : K)) * (cn * (a ^ n - b ^ n)) = 0 := by
        linear_combination hweighted - (u : K) * hsum
      have hz' : cn * (a ^ n - b ^ n) = 0 :=
        (mul_eq_zero.mp hz).resolve_left hcoef
      have : a ^ n - b ^ n = 0 := (mul_eq_zero.mp hz').resolve_left hcn
      exact sub_eq_zero.mp this
    let r : K := a / b
    have hru : r ^ u = 1 := by
      dsimp [r]
      rw [div_pow, haupow, div_self (pow_ne_zero _ hb)]
    have hrn : r ^ n = 1 := by
      dsimp [r]
      rw [div_pow, hanpow, div_self (pow_ne_zero _ hb)]
    have hr : r = 1 := (pow_eq_one_iff_of_coprime hcoprime).mp ⟨hru, hrn⟩
    have hab : a = b := (div_eq_one_iff_eq hb).mp (by simpa [r] using hr)
    exact hab.symm
  have hmult : f.rootMultiplicity a = f.natDegree := by
    rw [← Polynomial.count_roots]
    have hcount : f.roots.count a = f.roots.card := by
      apply Multiset.count_eq_card.mpr
      intro b hbmem
      exact (hroot_unique b ((Polynomial.mem_roots hf).mp hbmem)).symm
    rw [hcount, IsAlgClosed.card_roots_eq_natDegree]
  have hqmult : q.rootMultiplicity a = 2 * f.natDegree := by
    dsimp [q]
    rw [pow_two, Polynomial.rootMultiplicity_mul (mul_ne_zero hf hf), hmult]
    omega
  have hhajos := hajos_rootMultiplicity_lt_support_card hq ha
  rw [hqmult, hqcard] at hhajos
  have hfdeg_le : f.natDegree ≤ 1 := by omega
  apply Nat.le_antisymm
  · exact (Polynomial.card_supp_le_succ_natDegree f).trans (by omega)
  · exact hftwo

end AlgebraicallyClosed

section General

variable {K : Type*} [Field K] [CharZero K]

/-- The normalized trinomial base case over an arbitrary characteristic-zero
field, obtained by passing to the algebraic closure. -/
theorem primitive_trinomial_support_card_eq_two
    {P : K[X]} (N : PrimitiveNormalization P)
    (_hN : 2 ≤ N.poly.support.card)
    (hthree : (N.poly ^ 2).support.card = 3) :
    N.poly.support.card = 2 := by
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hι : Function.Injective ι := RingHom.injective ι
  let Q : (AlgebraicClosure K)[X] := N.poly.map ι
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h
    apply N.coeff_zero_ne
    apply hι
    simpa [Q, ι] using h
  have hQsupport : Q.support = N.poly.support := by
    exact Polynomial.support_map_of_injective N.poly hι
  have hQtwo : 2 ≤ Q.support.card := by rw [hQsupport]; exact N.two_le_support
  have hQsqSupport : (Q ^ 2).support = (N.poly ^ 2).support := by
    rw [show Q ^ 2 = (N.poly ^ 2).map ι by simp [Q, Polynomial.map_pow],
      Polynomial.support_map_of_injective (N.poly ^ 2) hι]
  have hQthree : (Q ^ 2).support.card = 3 := by rw [hQsqSupport]; exact hthree
  have hQprimitive : (Q ^ 2).support.gcd id = 1 := by
    rw [hQsqSupport]
    exact N.primitive_sq_support
  have hQcard : Q.support.card = 2 :=
    card_support_eq_two_of_sq_support_eq_three_of_primitive
      hQ0 hQtwo hQthree hQprimitive
  rwa [hQsupport] at hQcard

end General

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/Dirichlet.lean` -/

/-!
# A finite simultaneous Dirichlet approximation lemma

This file contains the pigeonhole argument used in the proof of Erdős
Problem 485.  The strict inequality comes from using half-open boxes: two
fractional parts in the same box differ by *strictly* less than its width.
-/

noncomputable section

private def dirichletBox {E : Type*} (alpha : E → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (r : ℕ) (e : E) : Fin Q :=
  ⟨⌊Int.fract ((r : ℝ) * alpha e) * Q⌋₊, by
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _))]
    have hfract := Int.fract_lt_one ((r : ℝ) * alpha e)
    have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    nlinarith⟩

private lemma abs_fract_sub_lt_inv_of_box_eq {E : Type*} (alpha : E → ℝ)
    (Q : ℕ) (hQ : 0 < Q) {a b : ℕ} {e : E}
    (hbox : dirichletBox alpha Q hQ a e = dirichletBox alpha Q hQ b e) :
    |Int.fract ((b : ℝ) * alpha e) - Int.fract ((a : ℝ) * alpha e)| < (1 : ℝ) / Q := by
  have hfloor :
      ⌊Int.fract ((a : ℝ) * alpha e) * Q⌋₊ =
        ⌊Int.fract ((b : ℝ) * alpha e) * Q⌋₊ :=
    congrArg Fin.val hbox
  have ha0 : 0 ≤ Int.fract ((a : ℝ) * alpha e) * (Q : ℝ) :=
    mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _)
  have hb0 : 0 ≤ Int.fract ((b : ℝ) * alpha e) * (Q : ℝ) :=
    mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _)
  have haL :
      (⌊Int.fract ((a : ℝ) * alpha e) * Q⌋₊ : ℝ) ≤
        Int.fract ((a : ℝ) * alpha e) * Q :=
    Nat.floor_le ha0
  have hbL :
      (⌊Int.fract ((b : ℝ) * alpha e) * Q⌋₊ : ℝ) ≤
        Int.fract ((b : ℝ) * alpha e) * Q :=
    Nat.floor_le hb0
  have haU :
      Int.fract ((a : ℝ) * alpha e) * Q <
        (⌊Int.fract ((a : ℝ) * alpha e) * Q⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one (Int.fract ((a : ℝ) * alpha e) * Q)
  have hbU :
      Int.fract ((b : ℝ) * alpha e) * Q <
        (⌊Int.fract ((b : ℝ) * alpha e) * Q⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one (Int.fract ((b : ℝ) * alpha e) * Q)
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hab :
      Int.fract ((a : ℝ) * alpha e) - Int.fract ((b : ℝ) * alpha e) <
        (1 : ℝ) / Q := by
    apply (lt_div_iff₀ hQr).2
    rw [← hfloor] at hbL hbU
    nlinarith
  have hba :
      Int.fract ((b : ℝ) * alpha e) - Int.fract ((a : ℝ) * alpha e) <
        (1 : ℝ) / Q := by
    apply (lt_div_iff₀ hQr).2
    rw [hfloor] at haL haU
    nlinarith
  exact abs_lt.mpr ⟨by linarith, hba⟩

/-- The multiplicative-error form of simultaneous Dirichlet approximation.

For a positive integer `Q` and a finite family `alpha`, there is a positive
integer `q ≤ Q ^ |E|` such that every `q * alpha e` is strictly within
`1 / Q` of an integer. -/
theorem simultaneous_dirichlet_mul {E : Type*} [Fintype E] (alpha : E → ℝ)
    (Q : ℕ) (hQ : 0 < Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card E ∧
      ∀ e, ∃ z : ℤ, |(q : ℝ) * alpha e - z| < (1 : ℝ) / Q := by
  classical
  let f : Fin (Q ^ Fintype.card E + 1) → (E → Fin Q) :=
    fun r e ↦ dirichletBox alpha Q hQ r e
  have hcard :
      Fintype.card (E → Fin Q) < Fintype.card (Fin (Q ^ Fintype.card E + 1)) := by
    simp [Fintype.card_pi, Finset.prod_const]
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt
  · refine ⟨y - x, Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hxy_lt), ?_, ?_⟩
    · exact (Nat.sub_le y x).trans (Nat.le_of_lt_succ y.isLt)
    · intro e
      let z : ℤ := ⌊(y : ℝ) * alpha e⌋ - ⌊(x : ℝ) * alpha e⌋
      refine ⟨z, ?_⟩
      have hbox : dirichletBox alpha Q hQ x e = dirichletBox alpha Q hQ y e :=
        congrFun hf e
      have hfract := abs_fract_sub_lt_inv_of_box_eq alpha Q hQ hbox
      have hxdecomp := Int.fract_add_floor ((x : ℝ) * alpha e)
      have hydecomp := Int.fract_add_floor ((y : ℝ) * alpha e)
      dsimp [z]
      have heq :
          ((y - x : ℕ) : ℝ) * alpha e -
              (↑(⌊(y : ℝ) * alpha e⌋ - ⌊(x : ℝ) * alpha e⌋) : ℝ) =
            Int.fract ((y : ℝ) * alpha e) - Int.fract ((x : ℝ) * alpha e) := by
        rw [Nat.cast_sub hxy_lt.le]
        push_cast
        linarith
      rw [heq]
      exact hfract
  · refine ⟨x - y, Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hyx_lt), ?_, ?_⟩
    · exact (Nat.sub_le x y).trans (Nat.le_of_lt_succ x.isLt)
    · intro e
      let z : ℤ := ⌊(x : ℝ) * alpha e⌋ - ⌊(y : ℝ) * alpha e⌋
      refine ⟨z, ?_⟩
      have hbox : dirichletBox alpha Q hQ y e = dirichletBox alpha Q hQ x e :=
        (congrFun hf e).symm
      have hfract := abs_fract_sub_lt_inv_of_box_eq alpha Q hQ hbox
      have hxdecomp := Int.fract_add_floor ((x : ℝ) * alpha e)
      have hydecomp := Int.fract_add_floor ((y : ℝ) * alpha e)
      dsimp [z]
      have heq :
          ((x - y : ℕ) : ℝ) * alpha e -
              (↑(⌊(x : ℝ) * alpha e⌋ - ⌊(y : ℝ) * alpha e⌋) : ℝ) =
            Int.fract ((x : ℝ) * alpha e) - Int.fract ((y : ℝ) * alpha e) := by
        rw [Nat.cast_sub hyx_lt.le]
        push_cast
        linarith
      rw [heq]
      exact hfract

/-- **Finite simultaneous Dirichlet box lemma.**

If `m ≥ 1`, all coordinates of `alpha` lie strictly between zero and one,
and `Q ≥ 2`, then there is a denominator `1 ≤ q ≤ Q ^ m` and integer
numerators in `[0,q]` which approximate every coordinate with error strictly
less than `1 / (Q*q)`. -/
theorem finite_simultaneous_dirichlet {m Q : ℕ} (_hm : 1 ≤ m) (hQ : 2 ≤ Q)
    (alpha : Fin m → ℝ) (halpha : ∀ j, 0 < alpha j ∧ alpha j < 1) :
    ∃ q : ℕ, ∃ p : Fin m → ℤ,
      1 ≤ q ∧ q ≤ Q ^ m ∧
        (∀ j, |alpha j - (p j : ℝ) / q| < 1 / ((Q : ℝ) * q)) ∧
        ∀ j, (0 : ℤ) ≤ p j ∧ p j ≤ q := by
  obtain ⟨q, hqpos, hqQ, hp⟩ :=
    simultaneous_dirichlet_mul alpha Q (lt_of_lt_of_le Nat.zero_lt_two hQ)
  choose p hp using hp
  simp only [Fintype.card_fin] at hqQ
  refine ⟨q, p, hqpos, hqQ, ?_, ?_⟩
  · intro j
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    have heq :
        alpha j - (p j : ℝ) / q = ((q : ℝ) * alpha j - p j) / q := by
      field_simp
    have hrhs :
        (1 : ℝ) / ((Q : ℝ) * q) = ((1 : ℝ) / Q) / q := by
      ring
    rw [heq, abs_div, abs_of_pos hqR, hrhs, div_lt_div_iff_of_pos_right hqR]
    exact hp j
  · intro j
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hQR : (0 : ℝ) < Q := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hQ
    have hInvLtOne : (1 : ℝ) / Q < 1 := by
      rw [div_lt_one hQR]
      exact_mod_cast hQ
    have h := hp j
    rw [abs_lt] at h
    constructor
    · have hp_nonneg : 0 ≤ (p j : ℝ) := by
        by_contra hn
        have hp_neg : p j < 0 := by exact_mod_cast (lt_of_not_ge hn)
        have hp_le : (p j : ℝ) ≤ -1 := by
          exact_mod_cast (Int.lt_add_one_iff.mp hp_neg)
        nlinarith [halpha j]
      exact_mod_cast hp_nonneg
    · have hp_le_q : (p j : ℝ) ≤ q := by
        by_contra hn
        have hq_lt : (q : ℤ) < p j := by exact_mod_cast (lt_of_not_ge hn)
        have hq_add_one : (q : ℝ) + 1 ≤ p j := by
          exact_mod_cast (Int.add_one_le_iff.mpr hq_lt)
        nlinarith [halpha j]
      exact_mod_cast hp_le_q

end

/-! ### Upstream module `ErdosProblems/Erdos485/Bivariate.lean` -/

/-!
# Bivariate polynomial infrastructure for Erdős problem 485

The orientation in this file is fixed as follows.  A polynomial in `K[y,z]` is represented by
`Polynomial (Polynomial K)`: the **outer** polynomial variable is `y`, while the variable of an
outer coefficient is `z`.  Thus `biMonomial a b c` means `c * y^a * z^b`, and specialization at
`y = x^n`, `z = x` sends its exponent pair `(a,b)` to the exponent `n * a + b`.
-/

section

open _root_.Polynomial

noncomputable section

/-- Polynomials in `K[y,z]`, with `y` the outer and `z` the inner variable. -/
abbrev BiPolynomial (K : Type*) [Semiring K] := Polynomial (Polynomial K)

/-- The coefficient of `y^a z^b`. -/
def biCoeff {K : Type*} [Semiring K] (H : BiPolynomial K) (a b : ℕ) : K :=
  (H.coeff a).coeff b

/-- The monomial `c * y^a * z^b` in the outer-`y`, inner-`z` convention. -/
def biMonomial {K : Type*} [Semiring K] (a b : ℕ) (c : K) : BiPolynomial K :=
  monomial a (monomial b c)

@[simp] theorem biCoeff_biMonomial {K : Type*} [Semiring K]
    (a b i j : ℕ) (c : K) :
    biCoeff (biMonomial a b c) i j = if i = a ∧ j = b then c else 0 := by
  by_cases hia : i = a
  · subst i
    by_cases hjb : j = b
    · subst j; simp [biCoeff, biMonomial]
    · simp [biCoeff, biMonomial, coeff_monomial, hjb, Ne.symm hjb]
  · simp [biCoeff, biMonomial, coeff_monomial, hia, Ne.symm hia]

/-- The finite set of exponent pairs carrying nonzero coefficients. -/
def exponentPairs {K : Type*} [Semiring K] (H : BiPolynomial K) : Finset (ℕ × ℕ) :=
  H.support.biUnion fun a => (H.coeff a).support.image fun b => (a, b)

/-- The Kronecker weight corresponding to `y = x^n`, `z = x`. -/
def exponentWeight (n : ℕ) (ab : ℕ × ℕ) : ℕ := n * ab.1 + ab.2

/-- Specialization `K[y,z] → K[x]`, `y ↦ x^n`, `z ↦ x`. -/
def specialize {K : Type*} [CommSemiring K] (n : ℕ) : BiPolynomial K →+* Polynomial K :=
  eval₂RingHom (RingHom.id (Polynomial K)) (X ^ n)

@[simp] theorem specialize_apply {K : Type*} [CommSemiring K] (n : ℕ)
    (H : BiPolynomial K) : specialize n H = H.eval₂ (RingHom.id _) (X ^ n) := rfl

@[simp] theorem specialize_biMonomial {K : Type*} [CommSemiring K]
    (n a b : ℕ) (c : K) :
    specialize n (biMonomial a b c) = monomial (n * a + b) c := by
  rw [specialize_apply]
  unfold biMonomial
  rw [eval₂_monomial, RingHom.id_apply]
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  rw [← pow_mul, mul_assoc, ← pow_add, add_comm]

@[simp] theorem mem_exponentPairs_iff {K : Type*} [Semiring K]
    (H : BiPolynomial K) (a b : ℕ) :
    (a, b) ∈ exponentPairs H ↔ biCoeff H a b ≠ 0 := by
  classical
  simp only [exponentPairs, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq,
    exists_eq_right_right, mem_support_iff, biCoeff]
  constructor
  · rintro ⟨ha, hb⟩
    exact hb
  · intro hab
    refine ⟨?_, hab⟩
    intro ha
    apply hab
    exact (congrArg (fun p : Polynomial K => p.coeff b) ha).trans (coeff_zero b)

/-- Every inner (`z`) coefficient polynomial of `H` has degree strictly below `n`.
Only nonzero outer coefficients need to be checked. -/
def ZDegreeLT {K : Type*} [Semiring K] (n : ℕ) (H : BiPolynomial K) : Prop :=
  ∀ a ∈ H.support, (H.coeff a).natDegree < n

theorem snd_lt_of_mem_exponentPairs {K : Type*} [Semiring K]
    {n : ℕ} {H : BiPolynomial K} (hdeg : ZDegreeLT n H)
    {ab : ℕ × ℕ} (hab : ab ∈ exponentPairs H) : ab.2 < n := by
  have hcoeff : biCoeff H ab.1 ab.2 ≠ 0 := by
    simpa only [Prod.eta] using (mem_exponentPairs_iff H ab.1 ab.2).mp hab
  have ha : ab.1 ∈ H.support := mem_support_iff.mpr fun h =>
    hcoeff (by simp [biCoeff, h])
  exact (le_natDegree_of_ne_zero hcoeff).trans_lt (hdeg ab.1 ha)

/-- Under the digit bound `b < n`, Kronecker weights have no collisions. -/
theorem exponentWeight_injOn {K : Type*} [Semiring K]
    {n : ℕ} {H : BiPolynomial K} (hn : 0 < n) (hdeg : ZDegreeLT n H) :
    Set.InjOn (exponentWeight n) (exponentPairs H : Set (ℕ × ℕ)) := by
  intro ab hab cd hcd hw
  have hablt := snd_lt_of_mem_exponentPairs hdeg hab
  have hcdlt := snd_lt_of_mem_exponentPairs hdeg hcd
  have hsnd : ab.2 = cd.2 := by
    have hm := congrArg (fun e : ℕ => e % n) hw
    simpa [exponentWeight, Nat.mul_add_mod, Nat.mod_eq_of_lt hablt,
      Nat.mod_eq_of_lt hcdlt] using hm
  have hfst_mul : n * ab.1 = n * cd.1 := by
    have hadd : n * ab.1 + ab.2 = n * cd.1 + ab.2 := by
      simpa [exponentWeight, hsnd] using hw
    exact Nat.add_right_cancel hadd
  have hfst : ab.1 = cd.1 := Nat.eq_of_mul_eq_mul_left hn hfst_mul
  exact Prod.ext hfst hsnd

/-- The coefficient at the encoded exponent `n*a+b` is exactly the original bivariate
coefficient, provided all `z`-degrees are `< n` and `b < n`. -/
theorem coeff_specialize_exponentWeight {K : Type*} [CommSemiring K]
    {n : ℕ} {H : BiPolynomial K} (_hn : 0 < n) (hdeg : ZDegreeLT n H)
    (a b : ℕ) (hb : b < n) :
    (specialize n H).coeff (n * a + b) = biCoeff H a b := by
  rw [specialize_apply, eval₂_eq_sum, coeff_sum]
  simp only [RingHom.id_apply, ← pow_mul]
  rw [sum_def]
  have hterm : ∀ i ∈ H.support, i ≠ a →
      (H.coeff i * X ^ (n * i)).coeff (n * a + b) = 0 := by
    intro i hi hia
    rw [coeff_mul_X_pow']
    by_cases hlt : i < a
    · rw [if_pos]
      · apply coeff_eq_zero_of_natDegree_lt
        apply (hdeg i hi).trans_le
        apply Nat.le_sub_of_add_le
        have hmul : n * (i + 1) ≤ n * a :=
          Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr hlt)
        simpa [Nat.mul_succ, Nat.add_comm] using
          hmul.trans (Nat.le_add_right (n * a) b)
      · exact Nat.mul_le_mul_left n (Nat.le_of_lt hlt) |>.trans (Nat.le_add_right _ _)
    · have hai : a < i := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hia)
      rw [if_neg]
      have hstep : n * a + b < n * (a + 1) := by
        rw [Nat.mul_succ]
        exact Nat.add_lt_add_left hb _
      have hmul : n * (a + 1) ≤ n * i :=
        Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr hai)
      exact not_le.mpr (hstep.trans_le hmul)
  rw [Finset.sum_eq_single a]
  · rw [coeff_mul_X_pow', if_pos (Nat.le_add_right _ _)]
    simp [biCoeff]
  · exact fun i hi hia => hterm i hi hia
  · intro ha
    have hc : H.coeff a = 0 := by
      simpa only [mem_support_iff, not_not] using ha
    simp [hc]

/-- A collision-free specialization of a nonzero bivariate polynomial is nonzero. -/
theorem specialize_ne_zero {K : Type*} [CommSemiring K]
    {n : ℕ} {H : BiPolynomial K} (hn : 0 < n) (hdeg : ZDegreeLT n H)
    (hH : H ≠ 0) : specialize n H ≠ 0 := by
  obtain ⟨a, ha⟩ := (nonempty_support_iff.mpr hH)
  have hcoeffa : H.coeff a ≠ 0 := mem_support_iff.mp ha
  obtain ⟨b, hb⟩ := nonempty_support_iff.mpr hcoeffa
  have hblt : b < n :=
    (le_natDegree_of_mem_supp b hb).trans_lt (hdeg a ha)
  have hc : (specialize n H).coeff (n * a + b) ≠ 0 := by
    rw [coeff_specialize_exponentWeight hn hdeg a b hblt]
    exact mem_support_iff.mp hb
  exact fun hzero => hc (by rw [hzero, coeff_zero])

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/Deformation.lean` -/

/-!
# The Dirichlet deformation in Schinzel's proof

This file implements the passage from a primitively normalized square to the
small bivariate polynomial used in the squarefree-gap argument.
-/

section

open _root_.Polynomial
noncomputable section

/-- The `j`-th interior position in a list of length `t`. -/
def middleIndex {t : ℕ} (ht : 2 ≤ t) (j : Fin (t - 2)) : Fin t :=
  ⟨j.1 + 1, by omega⟩

/-- The first exponent of a primitive normalized square is zero. -/
def PrimitiveNormalization.firstSqIndex {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) : Fin (N.poly ^ 2).support.card :=
  ⟨0, lt_of_lt_of_le (by decide : 0 < 3) N.three_le_sq_support⟩

def PrimitiveNormalization.lastSqIndex {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) : Fin (N.poly ^ 2).support.card :=
  ⟨(N.poly ^ 2).support.card - 1,
    Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 3) N.three_le_sq_support) (by decide)⟩

theorem PrimitiveNormalization.sqExponent_zero {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) :
    N.sqExponent N.firstSqIndex = 0 := by
  let S := (N.poly ^ 2).support
  have hzero : 0 ∈ S := by
    rw [Polynomial.mem_support_iff]
    simpa [S, pow_two] using pow_ne_zero 2 N.coeff_zero_ne
  rw [PrimitiveNormalization.sqExponent]
  unfold PrimitiveNormalization.firstSqIndex
  rw [Finset.orderEmbOfFin_zero rfl
    (lt_of_lt_of_le (by decide : 0 < 3) N.three_le_sq_support)]
  exact Nat.eq_zero_of_le_zero (Finset.min'_le S 0 hzero)

/-- The final exponent of a primitive normalized square is its natural degree. -/
theorem PrimitiveNormalization.sqExponent_last {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) :
    N.sqExponent N.lastSqIndex =
      (N.poly ^ 2).natDegree := by
  have hsq : N.poly ^ 2 ≠ 0 := by
    intro h
    have : (N.poly ^ 2).coeff 0 = 0 := by simp [h]
    have hn : (N.poly ^ 2).coeff 0 ≠ 0 := by
      simpa [pow_two] using pow_ne_zero 2 N.coeff_zero_ne
    exact hn this
  rw [PrimitiveNormalization.sqExponent]
  unfold PrimitiveNormalization.lastSqIndex
  rw [Finset.orderEmbOfFin_last rfl
    (lt_of_lt_of_le (by decide : 0 < 3) N.three_le_sq_support)]
  exact (Polynomial.natDegree_eq_support_max' hsq).symm

/-- Data produced by the nontrivial branch of the Dirichlet deformation. -/
structure Deformation {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) where
  q : ℕ
  q_pos : 1 ≤ q
  q_le : q ≤ 8 ^ ((N.poly ^ 2).support.card - 2)
  p : Fin (N.poly ^ 2).support.card → ℕ
  p_zero : p N.firstSqIndex = 0
  p_last : p N.lastSqIndex = q
  residual : Fin (N.poly ^ 2).support.card → ℤ
  residual_eq : ∀ j, residual j =
    (q : ℤ) * N.sqExponent j - ((N.poly ^ 2).natDegree : ℤ) * p j
  residual_zero : residual N.firstSqIndex = 0
  residual_last : residual N.lastSqIndex = 0
  residual_abs_lt : ∀ j, (8 : ℝ) * |(residual j : ℝ)| < (N.poly ^ 2).natDegree
  some_residual_ne : ∃ j, residual j ≠ 0
  shift : ℤ
  shift_le : ∀ j, shift ≤ residual j
  shift_mem : ∃ j, shift = residual j
  shift_nonpos : shift ≤ 0
  zExponent : Fin (N.poly ^ 2).support.card → ℕ
  zExponent_eq : ∀ j, zExponent j = Int.toNat (residual j - shift)
  pair_injective : Function.Injective (fun j ↦ (p j, zExponent j))
  F : BiPolynomial K
  F_eq : F = ∑ j, biMonomial (p j) (zExponent j)
    ((N.poly ^ 2).coeff (N.sqExponent j))
  exponentPairs_eq : exponentPairs F =
    Finset.univ.image (fun j ↦ (p j, zExponent j))
  card_exponentPairs : (exponentPairs F).card = (N.poly ^ 2).support.card
  four_mul_zExponent_lt : ∀ j, 4 * zExponent j < (N.poly ^ 2).natDegree
  zDegreeLT : ZDegreeLT (N.poly ^ 2).natDegree F
  coeff_y_zero_ne : biCoeff F 0 (zExponent N.firstSqIndex) ≠ 0
  coeff_z_zero_ne : ∃ a, biCoeff F a 0 ≠ 0
  specialize_eq : specialize (N.poly ^ 2).natDegree F =
    (N.poly.comp (X ^ q)) ^ 2 * X ^ Int.toNat (-shift)

/-- Extend data on the interior indices by prescribed endpoint values. -/
def extendInterior {t : ℕ} (ht : 3 ≤ t) (left right : ℕ)
    (u : Fin (t - 2) → ℕ) (j : Fin t) : ℕ :=
  if j.1 = 0 then left
  else if j.1 = t - 1 then right
  else u ⟨(j.1 - 1) % (t - 2), Nat.mod_lt _ (by omega)⟩

@[simp] theorem extendInterior_first {t : ℕ} (ht : 3 ≤ t) (left right : ℕ)
    (u : Fin (t - 2) → ℕ) :
    extendInterior ht left right u ⟨0, by omega⟩ = left := by
  simp [extendInterior]

@[simp] theorem extendInterior_last {t : ℕ} (ht : 3 ≤ t) (left right : ℕ)
    (u : Fin (t - 2) → ℕ) :
    extendInterior ht left right u ⟨t - 1, by omega⟩ = right := by
  have hne : t - 1 ≠ 0 := by omega
  simp [extendInterior, hne]

@[simp] theorem extendInterior_middle {t : ℕ} (ht : 3 ≤ t) (left right : ℕ)
    (u : Fin (t - 2) → ℕ) (i : Fin (t - 2)) :
    extendInterior ht left right u (middleIndex (by omega) i) = u i := by
  have h0 : i.1 + 1 ≠ 0 := by omega
  have hlast : i.1 + 1 ≠ t - 1 := by
    have hi := i.2
    omega
  simp only [extendInterior, middleIndex, h0, hlast, if_false]
  congr 1
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.2]

/-- The simultaneous approximation, including its two exact endpoints. -/
structure DirichletData {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) where
  q : ℕ
  q_pos : 1 ≤ q
  q_le : q ≤ 8 ^ ((N.poly ^ 2).support.card - 2)
  p : Fin (N.poly ^ 2).support.card → ℕ
  p_zero : p N.firstSqIndex = 0
  p_last : p N.lastSqIndex = q
  residual : Fin (N.poly ^ 2).support.card → ℤ
  residual_eq : ∀ j, residual j =
    (q : ℤ) * N.sqExponent j - ((N.poly ^ 2).natDegree : ℤ) * p j
  residual_zero : residual N.firstSqIndex = 0
  residual_last : residual N.lastSqIndex = 0
  residual_abs_lt : ∀ j, (8 : ℝ) * |(residual j : ℝ)| < (N.poly ^ 2).natDegree

theorem PrimitiveNormalization.natDegree_sq_pos {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) : 0 < (N.poly ^ 2).natDegree := by
  by_contra h
  have hdeg : (N.poly ^ 2).natDegree = 0 := by omega
  have hsub : (N.poly ^ 2).support ⊆ {0} := by
    intro i hi
    have := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    simp only [Finset.mem_singleton]
    omega
  have := Finset.card_le_card hsub
  simp at this
  have hthree := N.three_le_sq_support
  omega

/-- Dirichlet's box lemma applied to the interior normalized exponents. -/
theorem exists_dirichletData {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P)
    (ht : 4 ≤ (N.poly ^ 2).support.card) : Nonempty (DirichletData N) := by
  classical
  let t := (N.poly ^ 2).support.card
  let n := (N.poly ^ 2).natDegree
  have ht3 : 3 ≤ t := by omega
  have hn : 0 < n := N.natDegree_sq_pos
  let alpha : Fin (t - 2) → ℝ := fun i ↦
    (N.sqExponent (middleIndex (by omega) i) : ℝ) / n
  have halpha : ∀ i, 0 < alpha i ∧ alpha i < 1 := by
    intro i
    have hfirst : N.firstSqIndex < middleIndex (by omega) i := by
      apply Fin.mk_lt_mk.mpr
      simp
    have hlast : middleIndex (by omega) i < N.lastSqIndex := by
      apply Fin.mk_lt_mk.mpr
      change i.1 + 1 < t - 1
      have hi := i.2
      omega
    have hpos : 0 < N.sqExponent (middleIndex (by omega) i) := by
      rw [← N.sqExponent_zero]
      exact N.sqExponent.strictMono hfirst
    have hlt : N.sqExponent (middleIndex (by omega) i) < n := by
      change N.sqExponent (middleIndex (by omega) i) < (N.poly ^ 2).natDegree
      rw [← N.sqExponent_last]
      exact N.sqExponent.strictMono hlast
    constructor
    · exact div_pos (by exact_mod_cast hpos) (by exact_mod_cast hn)
    · rw [div_lt_one (by exact_mod_cast hn)]
      exact_mod_cast hlt
  obtain ⟨q, pInt, hqpos, hqle, happ, hpInt⟩ :=
    finite_simultaneous_dirichlet (m := t - 2) (Q := 8) (by omega) (by omega)
      alpha halpha
  let pMid : Fin (t - 2) → ℕ := fun i ↦ Int.toNat (pInt i)
  have hpMid_cast : ∀ i, (pMid i : ℤ) = pInt i := by
    intro i
    exact Int.toNat_of_nonneg (hpInt i).1
  let p : Fin t → ℕ := extendInterior ht3 0 q pMid
  let residual : Fin t → ℤ := fun j ↦
    (q : ℤ) * N.sqExponent j - (n : ℤ) * p j
  have hpzero : p N.firstSqIndex = 0 := by
    have hi : N.firstSqIndex = (⟨0, by omega⟩ : Fin t) := by
      apply Fin.ext
      rfl
    rw [hi]
    exact extendInterior_first ht3 0 q pMid
  have hplast : p N.lastSqIndex = q := by
    have hi : N.lastSqIndex = (⟨t - 1, by omega⟩ : Fin t) := by
      apply Fin.ext
      rfl
    rw [hi]
    exact extendInterior_last ht3 0 q pMid
  have hrzero : residual N.firstSqIndex = 0 := by
    simp [residual, hpzero, N.sqExponent_zero]
  have hrlast : residual N.lastSqIndex = 0 := by
    dsimp [residual]
    rw [hplast, N.sqExponent_last]
    dsimp [n]
    ring
  have hrabs : ∀ j, (8 : ℝ) * |(residual j : ℝ)| < n := by
    intro j
    by_cases h0 : j.1 = 0
    · have hj : j = N.firstSqIndex := by
        apply Fin.ext
        simpa [PrimitiveNormalization.firstSqIndex]
      rw [hj, hrzero]
      norm_num
      exact_mod_cast hn
    by_cases hlast : j.1 = t - 1
    · have hj : j = N.lastSqIndex := by
        apply Fin.ext
        simpa [PrimitiveNormalization.lastSqIndex]
      rw [hj, hrlast]
      norm_num
      exact_mod_cast hn
    · let i : Fin (t - 2) := ⟨j.1 - 1, by omega⟩
      have hj : j = middleIndex (by omega) i := by
        apply Fin.ext
        simp [i, middleIndex]
        omega
      have hpj : p j = pMid i := by
        rw [hj]
        exact extendInterior_middle ht3 0 q pMid i
      have happrox := happ i
      have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hrewrite :
          alpha i - (pInt i : ℝ) / q =
            ((residual j : ℤ) : ℝ) / ((n : ℝ) * q) := by
        simp only [alpha, residual]
        rw [hpj, hpMid_cast, hj]
        push_cast
        field_simp
      rw [hrewrite] at happrox
      rw [abs_div, abs_of_pos (mul_pos hnR hqR)] at happrox
      have hscaled := (div_lt_iff₀ (mul_pos hnR hqR)).mp happrox
      have hrhs :
          (1 : ℝ) / ((8 : ℕ) * q) * (n * q) = n / 8 := by
        push_cast
        field_simp
      rw [hrhs] at hscaled
      nlinarith
  exact ⟨{
    q := q
    q_pos := hqpos
    q_le := by simpa [t] using hqle
    p := p
    p_zero := hpzero
    p_last := hplast
    residual := residual
    residual_eq := by intro j; rfl
    residual_zero := hrzero
    residual_last := hrlast
    residual_abs_lt := by simpa [n] using hrabs }⟩

/-- If every residual vanishes, primitivity forces the top exponent to divide
the Dirichlet denominator, giving Schinzel's elementary branch. -/
theorem DirichletData.small_bound_of_all_residual_zero
    {K : Type*} [Field K] [CharZero K] {P : K[X]}
    {N : PrimitiveNormalization P} (D : DirichletData N)
    (hall : ∀ j, D.residual j = 0) :
    N.poly.support.card ≤
      1 + 8 ^ ((N.poly ^ 2).support.card - 2) / 2 := by
  classical
  let n := (N.poly ^ 2).natDegree
  have hdiv_each : ∀ e ∈ (N.poly ^ 2).support, n ∣ D.q * e := by
    intro e he
    have herange : e ∈ Set.range N.sqExponent := by
      rw [N.sqExponent_range]
      exact he
    obtain ⟨j, rfl⟩ := herange
    have hr := D.residual_eq j
    rw [hall j] at hr
    have heqI : (D.q : ℤ) * N.sqExponent j =
        (n : ℤ) * D.p j := by
      dsimp [n]
      omega
    have heqN : D.q * N.sqExponent j = n * D.p j := by
      exact_mod_cast heqI
    exact ⟨D.p j, heqN⟩
  have hdivg : n ∣ (N.poly ^ 2).support.gcd (fun e ↦ D.q * e) :=
    Finset.dvd_gcd hdiv_each
  have hnq : n ∣ D.q := by
    rw [Finset.gcd_mul_left] at hdivg
    have hgcd : (N.poly ^ 2).support.gcd (fun e ↦ e) = 1 := by
      change (N.poly ^ 2).support.gcd id = 1
      exact N.primitive_sq_support
    rw [hgcd] at hdivg
    simpa using hdivg
  have hnleq : n ≤ D.q := Nat.le_of_dvd D.q_pos hnq
  have hsupp_le : N.poly.support.card ≤ N.poly.natDegree + 1 := by
    have hc : N.poly.support.card ≤ (Finset.range (N.poly.natDegree + 1)).card := by
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero
        (Polynomial.mem_support_iff.mp he))
    simpa using hc
  have hdeg : n = 2 * N.poly.natDegree := N.natDegree_sq
  have hhalf : N.poly.natDegree ≤ D.q / 2 := by
    omega
  exact hsupp_le.trans (by
    have := D.q_le
    omega)

theorem biCoeff_finset_sum {K I : Type*} [Semiring K]
    (s : Finset I) (H : I → BiPolynomial K) (a b : ℕ) :
    biCoeff (∑ i ∈ s, H i) a b = ∑ i ∈ s, biCoeff (H i) a b := by
  simp [biCoeff]

theorem exponentPairs_sum_biMonomial {K I : Type*} [Semiring K]
    [Fintype I] (a b : I → ℕ) (c : I → K)
    (hc : ∀ i, c i ≠ 0) (hinj : Function.Injective (fun i ↦ (a i, b i))) :
    exponentPairs (∑ i, biMonomial (a i) (b i) (c i)) =
      Finset.univ.image (fun i ↦ (a i, b i)) := by
  classical
  ext ab
  rw [Finset.mem_image]
  rw [mem_exponentPairs_iff]
  rw [show (∑ i, biMonomial (a i) (b i) (c i)) =
      ∑ i ∈ Finset.univ, biMonomial (a i) (b i) (c i) by simp]
  rw [biCoeff_finset_sum]
  constructor
  · intro h
    obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hp : ab = (a i, b i) := by
      by_contra hp
      have : biCoeff (biMonomial (a i) (b i) (c i)) ab.1 ab.2 = 0 := by
        rw [biCoeff_biMonomial]
        have hpair : ¬ (ab.1 = a i ∧ ab.2 = b i) := by
          intro hpair
          exact hp (Prod.ext hpair.1 hpair.2)
        simp [hpair]
      exact hterm this
    exact ⟨i, hi, hp.symm⟩
  · rintro ⟨i, -, rfl⟩
    rw [Finset.sum_eq_single i]
    · simpa using hc i
    · intro j _ hji
      rw [biCoeff_biMonomial]
      split
      · rename_i hpair
        exfalso
        apply hji
        apply hinj
        exact Prod.ext hpair.1.symm hpair.2.symm
      · rfl
    · simp

theorem sum_monomial_sqExponent {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) :
    (∑ j, monomial (N.sqExponent j)
      ((N.poly ^ 2).coeff (N.sqExponent j))) = N.poly ^ 2 := by
  classical
  have hmap : Finset.univ.map N.sqExponent.toEmbedding = (N.poly ^ 2).support :=
    Finset.map_orderEmbOfFin_univ _ rfl
  calc
    (∑ j, monomial (N.sqExponent j)
      ((N.poly ^ 2).coeff (N.sqExponent j))) =
        ∑ j ∈ Finset.univ, monomial (N.sqExponent j)
          ((N.poly ^ 2).coeff (N.sqExponent j)) := by simp
    _ = ∑ e ∈ Finset.univ.map N.sqExponent.toEmbedding,
        monomial e ((N.poly ^ 2).coeff e) := by
      rw [Finset.sum_map]
      rfl
    _ = ∑ e ∈ (N.poly ^ 2).support,
        monomial e ((N.poly ^ 2).coeff e) := by rw [hmap]
    _ = (N.poly ^ 2).sum (fun e c ↦ monomial e c) := by
      rw [Polynomial.sum_def]
    _ = N.poly ^ 2 := Polynomial.sum_monomial_eq _

theorem comp_X_pow_eq_sum_sqExponent {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (N : PrimitiveNormalization P) (q : ℕ) :
    (N.poly ^ 2).comp (X ^ q) =
      ∑ j, monomial (q * N.sqExponent j)
        ((N.poly ^ 2).coeff (N.sqExponent j)) := by
  classical
  calc
    (N.poly ^ 2).comp (X ^ q) =
        (∑ j, monomial (N.sqExponent j)
          ((N.poly ^ 2).coeff (N.sqExponent j))).comp (X ^ q) := by
      rw [sum_monomial_sqExponent]
    _ = ∑ j, (monomial (N.sqExponent j)
          ((N.poly ^ 2).coeff (N.sqExponent j))).comp (X ^ q) := by
      rw [Polynomial.sum_comp]
    _ = ∑ j, monomial (q * N.sqExponent j)
          ((N.poly ^ 2).coeff (N.sqExponent j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial]

/-- A nonzero residual produces the shifted ordinary bivariate deformation. -/
theorem DirichletData.toDeformation_of_some_residual_ne
    {K : Type*} [Field K] [CharZero K] {P : K[X]}
    {N : PrimitiveNormalization P} (D : DirichletData N)
    (hsome : ∃ j, D.residual j ≠ 0) : Nonempty (Deformation N) := by
  classical
  let R : Finset ℤ := Finset.univ.image D.residual
  have hR : R.Nonempty := by
    refine ⟨D.residual N.firstSqIndex, ?_⟩
    simp [R]
  let shift : ℤ := R.min' hR
  have hshift_le : ∀ j, shift ≤ D.residual j := by
    intro j
    apply Finset.min'_le
    simp [R]
  have hshift_mem : ∃ j, shift = D.residual j := by
    have hm : shift ∈ R := Finset.min'_mem R hR
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
    exact ⟨j, hj.symm⟩
  have hshift_nonpos : shift ≤ 0 := by
    simpa [D.residual_zero] using hshift_le N.firstSqIndex
  let zExponent : Fin (N.poly ^ 2).support.card → ℕ := fun j ↦
    Int.toNat (D.residual j - shift)
  have hzcast : ∀ j, (zExponent j : ℤ) = D.residual j - shift := by
    intro j
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (hshift_le j))
  have hpairinj : Function.Injective (fun j ↦ (D.p j, zExponent j)) := by
    intro i j hij
    have hp : D.p i = D.p j := congrArg Prod.fst hij
    have hz : zExponent i = zExponent j := congrArg Prod.snd hij
    have hr : D.residual i = D.residual j := by
      have hzI : (zExponent i : ℤ) = zExponent j := by exact_mod_cast hz
      rw [hzcast i, hzcast j] at hzI
      omega
    have heqI : (D.q : ℤ) * N.sqExponent i =
        (D.q : ℤ) * N.sqExponent j := by
      rw [D.residual_eq i, D.residual_eq j] at hr
      rw [hp] at hr
      omega
    have heqN : D.q * N.sqExponent i = D.q * N.sqExponent j := by
      exact_mod_cast heqI
    apply N.sqExponent.injective
    exact Nat.eq_of_mul_eq_mul_left D.q_pos heqN
  let F : BiPolynomial K :=
    ∑ j, biMonomial (D.p j) (zExponent j)
      ((N.poly ^ 2).coeff (N.sqExponent j))
  have hc : ∀ j, (N.poly ^ 2).coeff (N.sqExponent j) ≠ 0 := by
    intro j
    exact Polynomial.mem_support_iff.mp (N.sqExponent_mem j)
  have hFpair : exponentPairs F =
      Finset.univ.image (fun j ↦ (D.p j, zExponent j)) := by
    exact exponentPairs_sum_biMonomial D.p zExponent _ hc hpairinj
  have hzquarter : ∀ j, 4 * zExponent j < (N.poly ^ 2).natDegree := by
    intro j
    obtain ⟨k, hk⟩ := hshift_mem
    have hjabs := D.residual_abs_lt j
    have hkabs := D.residual_abs_lt k
    have hshift : shift = D.residual k := hk
    have hzR : (zExponent j : ℝ) =
        (D.residual j : ℝ) - (shift : ℝ) := by
      exact_mod_cast hzcast j
    have hjle : (D.residual j : ℝ) ≤ |(D.residual j : ℝ)| := le_abs_self _
    have hkle : -(D.residual k : ℝ) ≤ |(D.residual k : ℝ)| := neg_le_abs _
    have hzreal : (4 : ℝ) * zExponent j < (N.poly ^ 2).natDegree := by
      rw [hzR, hshift]
      nlinarith
    exact_mod_cast hzreal
  have hZdeg : ZDegreeLT (N.poly ^ 2).natDegree F := by
    intro a ha
    have hca : F.coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
    have hlead : (F.coeff a).coeff (F.coeff a).natDegree ≠ 0 :=
      by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hca
    have hab : (a, (F.coeff a).natDegree) ∈ exponentPairs F := by
      rw [mem_exponentPairs_iff]
      exact hlead
    rw [hFpair] at hab
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hab
    have hb : (F.coeff a).natDegree = zExponent j := (congrArg Prod.snd hj).symm
    rw [hb]
    exact (show zExponent j ≤ 4 * zExponent j by omega).trans_lt (hzquarter j)
  have hcoeff_y : biCoeff F 0 (zExponent N.firstSqIndex) ≠ 0 := by
    apply (mem_exponentPairs_iff F 0 (zExponent N.firstSqIndex)).mp
    rw [hFpair]
    refine Finset.mem_image.mpr ⟨N.firstSqIndex, Finset.mem_univ _, ?_⟩
    simp [D.p_zero]
  have hcoeff_z : ∃ a, biCoeff F a 0 ≠ 0 := by
    obtain ⟨k, hk⟩ := hshift_mem
    have hzk : zExponent k = 0 := by
      have hzI : (zExponent k : ℤ) = 0 := by
        rw [hzcast, ← hk]
        ring
      exact_mod_cast hzI
    refine ⟨D.p k, ?_⟩
    apply (mem_exponentPairs_iff F (D.p k) 0).mp
    rw [hFpair]
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
    simp [hzk]
  have hshiftNat : (Int.toNat (-shift) : ℤ) = -shift :=
    Int.toNat_of_nonneg (neg_nonneg.mpr hshift_nonpos)
  have hweight : ∀ j,
      (N.poly ^ 2).natDegree * D.p j + zExponent j =
        D.q * N.sqExponent j + Int.toNat (-shift) := by
    intro j
    have hInt : ((N.poly ^ 2).natDegree : ℤ) * D.p j + zExponent j =
        (D.q : ℤ) * N.sqExponent j + Int.toNat (-shift) := by
      rw [hzcast, hshiftNat, D.residual_eq]
      ring
    exact_mod_cast hInt
  have hFspec : specialize (N.poly ^ 2).natDegree F =
      ∑ j, monomial (D.q * N.sqExponent j + Int.toNat (-shift))
        ((N.poly ^ 2).coeff (N.sqExponent j)) := by
    dsimp [F]
    change (evalRingHom (X ^ (N.poly ^ 2).natDegree))
      (∑ j, biMonomial (D.p j) (zExponent j)
        ((N.poly ^ 2).coeff (N.sqExponent j))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hs := specialize_biMonomial (K := K) (N.poly ^ 2).natDegree
      (D.p j) (zExponent j) ((N.poly ^ 2).coeff (N.sqExponent j))
    change (evalRingHom (X ^ (N.poly ^ 2).natDegree))
      (biMonomial (D.p j) (zExponent j)
        ((N.poly ^ 2).coeff (N.sqExponent j))) = _ at hs
    rw [hs]
    rw [hweight]
  have hsqcomp : (N.poly.comp (X ^ D.q)) ^ 2 =
      ∑ j, monomial (D.q * N.sqExponent j)
        ((N.poly ^ 2).coeff (N.sqExponent j)) := by
    rw [show (N.poly.comp (X ^ D.q)) ^ 2 =
      (N.poly ^ 2).comp (X ^ D.q) by simp [pow_two, Polynomial.mul_comp]]
    exact comp_X_pow_eq_sum_sqExponent N D.q
  have hspec : specialize (N.poly ^ 2).natDegree F =
      (N.poly.comp (X ^ D.q)) ^ 2 * X ^ Int.toNat (-shift) := by
    rw [hFspec, hsqcomp, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [monomial_mul_X_pow]
  exact ⟨{
    q := D.q
    q_pos := D.q_pos
    q_le := D.q_le
    p := D.p
    p_zero := D.p_zero
    p_last := D.p_last
    residual := D.residual
    residual_eq := D.residual_eq
    residual_zero := D.residual_zero
    residual_last := D.residual_last
    residual_abs_lt := D.residual_abs_lt
    some_residual_ne := hsome
    shift := shift
    shift_le := hshift_le
    shift_mem := hshift_mem
    shift_nonpos := hshift_nonpos
    zExponent := zExponent
    zExponent_eq := by intro j; rfl
    pair_injective := hpairinj
    F := F
    F_eq := rfl
    exponentPairs_eq := hFpair
    card_exponentPairs := by
      rw [hFpair, Finset.card_image_of_injective _ hpairinj]
      simp
    four_mul_zExponent_lt := hzquarter
    zDegreeLT := hZdeg
    coeff_y_zero_ne := hcoeff_y
    coeff_z_zero_ne := hcoeff_z
    specialize_eq := hspec }⟩

/-- The complete Dirichlet-deformation alternative for a normalized square. -/
theorem primitiveNormalization_deformation
    {K : Type*} [Field K] [CharZero K] {P : K[X]}
    (N : PrimitiveNormalization P)
    (ht : 4 ≤ (N.poly ^ 2).support.card) :
    N.poly.support.card ≤
        1 + 8 ^ ((N.poly ^ 2).support.card - 2) / 2 ∨
      Nonempty (Deformation N) := by
  obtain ⟨D⟩ := exists_dirichletData N ht
  by_cases hall : ∀ j, D.residual j = 0
  · exact Or.inl (D.small_bound_of_all_residual_zero hall)
  · push Not at hall
    exact Or.inr (D.toDeformation_of_some_residual_ne hall)

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/SquarefreeFactor.lean` -/

/-!
# Squarefree cofactors in a unique factorization monoid

This file supplies the elementary factorization step used in the proof of
Erdős Problem 485.  It is deliberately stated for an arbitrary commutative
unique factorization monoid with zero, so it applies in particular to
iterated polynomial rings over `ℂ`.
-/

section

open UniqueFactorizationMonoid

section Multiset

variable {α : Type*}

/-- Every multiset is the sum of twice another multiset and a multiset with
no repetitions.  This is the parity decomposition of its multiplicities. -/
private theorem multiset_exists_twice_add_nodup (s : Multiset α) :
    ∃ t u : Multiset α, s = 2 • t + u ∧ u.Nodup := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
      exact ⟨0, 0, by simp, Multiset.nodup_zero⟩
  | @cons a s ih =>
      obtain ⟨t, u, hstu, hu⟩ := ih
      by_cases hau : a ∈ u
      · refine ⟨a ::ₘ t, u.erase a, ?_, hu.erase _⟩
        rw [hstu]
        have hua : a ::ₘ u.erase a = u := Multiset.cons_erase hau
        calc
          a ::ₘ (2 • t + u) = a ::ₘ (2 • t + (a ::ₘ u.erase a)) := by rw [hua]
          _ = 2 • (a ::ₘ t) + u.erase a := by
            simp only [two_nsmul, Multiset.cons_add, Multiset.add_cons]
      · refine ⟨t, a ::ₘ u, ?_, Multiset.nodup_cons.mpr ⟨hau, hu⟩⟩
        rw [hstu]
        simp only [Multiset.add_cons]

end Multiset

section UFM

variable {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
  [UniqueFactorizationMonoid R]

/-- A nonzero element of a commutative unique factorization monoid is,
up to a unit, a square times a squarefree element.  The squarefree cofactor
is also exhibited as a divisor of the original element.

The last field is the useful ``multiplicity one'' form of squarefreeness:
if an irreducible `p` is split off from `h`, it cannot divide the remaining
cofactor. -/
theorem exists_sq_mul_squarefree_factor (F : R) (hF : F ≠ 0) :
    ∃ A H : R,
      Associated F (A ^ 2 * H) ∧
      Squarefree H ∧
      H ∣ F ∧
      ∀ ⦃p K : R⦄, Irreducible p → H = p * K → ¬p ∣ K := by
  let _ : Nontrivial R := nontrivial_of_ne F 0 hF
  let s := normalizedFactors F
  obtain ⟨t, u, hstu, hu⟩ := multiset_exists_twice_add_nodup s
  let A : R := t.prod
  let H : R := u.prod
  have hsirr : ∀ p ∈ s, Irreducible p := fun p hp =>
    irreducible_of_normalized_factor p hp
  have hsnorm : ∀ p ∈ s, normalize p = p := fun p hp =>
    normalize_normalized_factor p hp
  have hu_le : u ≤ s := by
    rw [hstu]
    exact Multiset.le_add_left _ _
  have huirr : ∀ p ∈ u, Irreducible p := fun p hp =>
    hsirr p (Multiset.mem_of_le hu_le hp)
  have hunorm : ∀ p ∈ u, normalize p = p := fun p hp =>
    hsnorm p (Multiset.mem_of_le hu_le hp)
  have hH0 : H ≠ 0 := by
    exact Multiset.prod_ne_zero fun hp => (huirr 0 hp).ne_zero rfl
  have hHfactors : normalizedFactors H = u := by
    dsimp [H]
    rw [normalizedFactors_prod_eq u huirr]
    calc
      u.map normalize = u.map id := Multiset.map_congr rfl hunorm
      _ = u := Multiset.map_id u
  have hHsq : Squarefree H := by
    rw [squarefree_iff_nodup_normalizedFactors hH0, hHfactors]
    exact hu
  have hprod : s.prod = A ^ 2 * H := by
    rw [hstu]
    simp only [Multiset.prod_add, Multiset.prod_nsmul]
    simp [A, H, pow_two]
  have hassoc : Associated F (A ^ 2 * H) := by
    rw [← hprod]
    exact (prod_normalizedFactors hF).symm
  have hHdF : H ∣ F := by
    exact (dvd_mul_left H (A ^ 2)).trans hassoc.dvd'
  refine ⟨A, H, hassoc, hHsq, hHdF, ?_⟩
  intro p K hp hHK hpK
  exact hp.not_isUnit (hHsq p <| hHK.symm ▸ mul_dvd_mul_left p hpK)

end UFM

section Consequences

variable {R : Type*} [CommMonoidWithZero R]

/-- An irreducible factor occurs at most once in a squarefree element: after
it is split off, it cannot divide the remaining cofactor. -/
theorem _root_.Squarefree.irreducible_not_dvd_cofactor {H p K : R}
    (hH : Squarefree H) (hp : Irreducible p) (hHK : H = p * K) :
    ¬p ∣ K := by
  intro hpK
  exact hp.not_isUnit (hH p <| hHK.symm ▸ mul_dvd_mul_left p hpK)

/-- Nondivisibility descends from an element to any of its factors.  In
particular this transfers the absence of a polynomial variable from `F` to
the squarefree cofactor supplied by `exists_sq_mul_squarefree_factor`. -/
theorem not_dvd_of_dvd_of_not_dvd {F H q : R} (hHF : H ∣ F) (hqF : ¬q ∣ F) :
    ¬q ∣ H := fun hqH => hqF (hqH.trans hHF)

end Consequences

end

/-! ### Upstream module `ErdosProblems/Erdos485/ResultantDegree.lean` -/

/-!
# Degree bounds for bivariate resultants

A bivariate polynomial is written as `Polynomial (Polynomial K)`, with the outer variable
playing the role of `y` and the coefficient variable playing the role of `z`.  This file records
the elementary determinant estimate

`deg_z Res_y(F,G) ≤ deg_y(F) * maxdeg_z(G) + deg_y(G) * maxdeg_z(F)`.

It also packages the two resultant facts used in the squarefree-gap argument: nonvanishing after
passing to the fraction field of `K[z]`, and the Sylvester-adjugate Bezout identity.
-/

noncomputable section

/-- The largest `z`-degree among the (nonzero) `y`-coefficients of a bivariate polynomial. -/
def maxCoeffDegree {K : Type*} [Semiring K] (F : Polynomial (Polynomial K)) : ℕ :=
  F.support.sup fun i ↦ (F.coeff i).natDegree

/-- Every `y`-coefficient has `z`-degree at most `maxCoeffDegree`. -/
theorem coeff_natDegree_le_maxCoeffDegree {K : Type*} [Semiring K]
    (F : Polynomial (Polynomial K)) (i : ℕ) :
    (F.coeff i).natDegree ≤ maxCoeffDegree F := by
  by_cases hi : i ∈ F.support
  · exact Finset.le_sup (f := fun j ↦ (F.coeff j).natDegree) hi
  · rw [not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hi)]
    exact Nat.zero_le _

/-- A determinant over `K[z]` has degree bounded by the sum of uniform column bounds. -/
theorem natDegree_det_le_sum_column_bounds {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial K)) (d : ι → ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le
    (s := Finset.univ)
    (fun σ : Equiv.Perm ι ↦ Equiv.Perm.sign σ • ∏ i, A (σ i) i) ?_
  intro σ _
  calc
    (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natDegree ≤
        (∏ i, A (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
      · rw [hσ, one_smul]
      · rw [hσ, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
    _ ≤ ∑ i, (A (σ i) i).natDegree :=
      Polynomial.natDegree_prod_le (Finset.univ : Finset ι) fun i ↦ A (σ i) i
    _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ ↦ hA (σ i) i

/-- The `z`-degree of a bivariate resultant, with freely supplied upper bounds on the two
`y`-degrees.  Supplying bounds instead of requiring equality makes the lemma useful for zero or
degree-dropped special cases too. -/
theorem natDegree_resultant_le {K : Type*} [CommRing K]
    (F G : Polynomial (Polynomial K)) (m n dF dG : ℕ)
    (_hF : F.natDegree ≤ m) (_hG : G.natDegree ≤ n)
    (hFd : maxCoeffDegree F ≤ dF) (hGd : maxCoeffDegree G ≤ dG) :
    (F.resultant G m n).natDegree ≤ m * dG + n * dF := by
  rw [Polynomial.resultant]
  refine (natDegree_det_le_sum_column_bounds (F.sylvester G m n)
    (fun j ↦ j.addCases (fun _ ↦ dG) (fun _ ↦ dF)) ?_).trans ?_
  · intro i j
    induction j using Fin.addCases with
    | left j =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact (coeff_natDegree_le_maxCoeffDegree G _).trans hGd
        · simp
    | right j =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact (coeff_natDegree_le_maxCoeffDegree F _).trans hFd
        · simp
  · simp [Fin.sum_univ_add]

/-- The sharp coefficient-degree form of `natDegree_resultant_le`. -/
theorem natDegree_resultant_le_maxCoeffDegree {K : Type*} [CommRing K]
    (F G : Polynomial (Polynomial K)) :
    (F.resultant G).natDegree ≤
      F.natDegree * maxCoeffDegree G + G.natDegree * maxCoeffDegree F := by
  exact natDegree_resultant_le F G F.natDegree G.natDegree
    (maxCoeffDegree F) (maxCoeffDegree G) le_rfl le_rfl le_rfl le_rfl

/-- The Sylvester adjugate supplies a Bezout identity for the resultant. -/
theorem exists_bivariate_bezout_resultant {K : Type*} [CommRing K]
    (F G : Polynomial (Polynomial K)) (m n : ℕ)
    (hF : F.natDegree ≤ m) (hG : G.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) :
    ∃ A B : Polynomial (Polynomial K),
      A.degree < n ∧ B.degree < m ∧
        F * A + G * B = Polynomial.C (F.resultant G m n) := by
  exact Polynomial.exists_mul_add_mul_eq_C_resultant F G hF hG hmn

/-- If the images of two polynomials are coprime over a fraction field, their original
resultant is nonzero.  This is the convenient Gauss-lemma-facing form: the caller proves
coprimality after mapping, while injectivity brings nonvanishing back to `K[z]`. -/
theorem resultant_ne_zero_of_fractionRing_isCoprime
    {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (algebraMapRL : R →+* L) (hinj : Function.Injective algebraMapRL)
    (F G : Polynomial R)
    (hcop : IsCoprime (F.map algebraMapRL) (G.map algebraMapRL)) :
    F.resultant G ≠ 0 := by
  intro hres
  have hmapped : (F.map algebraMapRL).resultant (G.map algebraMapRL) = 0 := by
    rw [Polynomial.resultant_map_map,
      Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, hres, map_zero]
  exact Polynomial.resultant_ne_zero _ _ hcop hmapped

/-- `resultant_ne_zero_of_fractionRing_isCoprime` for the canonical fraction field. -/
theorem resultant_ne_zero_of_isCoprime_fractionRing
    {R : Type*} [CommRing R] [IsDomain R] (F G : Polynomial R)
    (hcop : IsCoprime
      (F.map (algebraMap R (FractionRing R)))
      (G.map (algebraMap R (FractionRing R)))) :
    F.resultant G ≠ 0 := by
  exact resultant_ne_zero_of_fractionRing_isCoprime
    (algebraMap R (FractionRing R)) (IsFractionRing.injective R (FractionRing R)) F G hcop

end

/-! ### Upstream module `ErdosProblems/Erdos485/Weighted.lean` -/

/-!
# Weighted Euler derivation for Erdős problem 485

For the nested representation `Polynomial (Polynomial K)` (outer variable `y`, inner
variable `z`), this file constructs the derivation

`D = n y ∂/∂y + z ∂/∂z`.

The coefficient formula shows that `D` acts diagonally on `y^a z^b`, with eigenvalue
`n * a + b`.  We record the consequences used in Schinzel's squarefree-gap argument.
-/

section

open _root_.Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The inner Euler derivation `z ∂/∂z` on `K[z]`. -/
def innerEulerDerivation : Derivation K (Polynomial K) (Polynomial K) :=
  (X : Polynomial K) • (Polynomial.derivative' : Derivation K (Polynomial K) (Polynomial K))

/-- Apply `z ∂/∂z` coefficientwise to a polynomial in the outer variable `y`. -/
def innerWeightedDerivation : Derivation K (BiPolynomial K) (BiPolynomial K) :=
  PolynomialModule.equivPolynomialSelf.compDer innerEulerDerivation.mapCoeffs

/-- The outer Euler derivation `n y ∂/∂y`, viewed as a `K`-derivation. -/
def outerWeightedDerivation (n : ℕ) : Derivation K (BiPolynomial K) (BiPolynomial K) :=
  (Polynomial.mkDerivation (Polynomial K)
    (C (C (n : K)) * X : BiPolynomial K)).restrictScalars K

/-- The weighted Euler derivation `n y ∂/∂y + z ∂/∂z`. -/
def weightedEulerDerivation (n : ℕ) : Derivation K (BiPolynomial K) (BiPolynomial K) :=
  outerWeightedDerivation n + innerWeightedDerivation

/-- Function notation for the weighted Euler derivation. -/
def weightedEuler (n : ℕ) (F : BiPolynomial K) : BiPolynomial K :=
  weightedEulerDerivation n F

@[simp] theorem innerWeightedDerivation_coeff (F : BiPolynomial K) (a : ℕ) :
    (innerWeightedDerivation F).coeff a = X * (F.coeff a).derivative := by
  change (PolynomialModule.equivPolynomialSelf
      (innerEulerDerivation.mapCoeffs F)).coeff a = _
  rw [PolynomialModule.equivPolynomialSelf_apply_eq]
  rfl

theorem weightedEuler_apply (n : ℕ) (F : BiPolynomial K) :
    weightedEuler n F =
      F.derivative * (C (C (n : K)) * X) + innerWeightedDerivation F := by
  rfl

@[simp] theorem weightedEuler_one (n : ℕ) :
    weightedEuler n (1 : BiPolynomial K) = 0 := by
  exact Derivation.map_one_eq_zero (weightedEulerDerivation n)

@[simp] theorem weightedEuler_add (n : ℕ) (F G : BiPolynomial K) :
    weightedEuler n (F + G) = weightedEuler n F + weightedEuler n G := by
  exact map_add (weightedEulerDerivation n) F G

@[simp] theorem weightedEuler_mul (n : ℕ) (F G : BiPolynomial K) :
    weightedEuler n (F * G) = F * weightedEuler n G + G * weightedEuler n F := by
  simp [weightedEuler, smul_eq_mul]

@[simp] theorem innerWeightedDerivation_C (p : Polynomial K) :
    innerWeightedDerivation (C p) = C (X * p.derivative) := by
  ext (_ | a) b <;> simp

@[simp] theorem innerWeightedDerivation_X :
    innerWeightedDerivation (X : BiPolynomial K) = 0 := by
  ext a b
  rcases a with _ | (_ | a) <;> simp [coeff_X]

@[simp] theorem weightedEuler_C (n : ℕ) (p : Polynomial K) :
    weightedEuler n (C p) = C (X * p.derivative) := by
  rw [weightedEuler_apply]
  simp

@[simp] theorem weightedEuler_X (n : ℕ) :
    weightedEuler n (X : BiPolynomial K) = C (C (n : K)) * X := by
  rw [weightedEuler_apply]
  simp

@[simp] theorem weightedEuler_X_pow (n a : ℕ) :
    weightedEuler n (X ^ a : BiPolynomial K) = C (C ((n * a : ℕ) : K)) * X ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [pow_succ, weightedEuler_mul, ih, weightedEuler_X]
      have hc : C (C (((n * (a + 1) : ℕ) : K))) =
          C (C (n : K)) + C (C (((n * a : ℕ) : K))) := by
        push_cast
        simp only [← C_add]
        congr 2
        ring
      rw [hc]
      ring

@[simp] theorem weightedEuler_biMonomial [CharZero K]
    (n a b : ℕ) (c : K) :
    weightedEuler n (biMonomial a b c) =
      biMonomial a b (((n * a + b : ℕ) : K) * c) := by
  unfold biMonomial
  rw [← C_mul_X_pow_eq_monomial, weightedEuler_mul,
    weightedEuler_C, weightedEuler_X_pow]
  rcases b with _ | b
  · rw [derivative_monomial]
    simp only [Nat.cast_zero, mul_zero, map_zero]
    rw [← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
    ext i j
    simp [coeff_monomial]
    split_ifs <;> ring_nf
  · rw [derivative_monomial_succ, X_mul_monomial]
    rw [← mul_assoc, mul_comm (X ^ a) (C (monomial (b + 1) (c * (b + 1)))),
      ← add_mul, ← C_mul, ← C_add, C_mul_X_pow_eq_monomial]
    simp only [monomial_mul_C]
    ext i j
    by_cases hi : i = a
    · subst i
      simp [coeff_monomial]
      split_ifs <;> ring
    · have hai : a ≠ i := Ne.symm hi
      simp [coeff_monomial, hai]

theorem coeff_X_mul_derivative [CharZero K] (p : Polynomial K) (b : ℕ) :
    (X * p.derivative).coeff b = (b : K) * p.coeff b := by
  rcases b with _ | b
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- Outer coefficient formula for the weighted Euler derivation. -/
theorem weightedEuler_coeff [CharZero K] (n : ℕ) (F : BiPolynomial K) (a : ℕ) :
    (weightedEuler n F).coeff a =
      C (((n * a : ℕ) : K)) * F.coeff a + X * (F.coeff a).derivative := by
  rcases a with _ | a
  · rw [weightedEuler_apply]
    simp
  · rw [weightedEuler_apply, coeff_add, innerWeightedDerivation_coeff]
    rw [← mul_assoc, coeff_mul_X, coeff_mul_C, coeff_derivative]
    have hc : C ((((n * (a + 1) : ℕ) : K))) =
        C (((a + 1 : ℕ) : K)) * C (n : K) := by
      rw [← C_mul]
      congr 1
      push_cast
      ring
    rw [hc]
    simp only [← C_eq_natCast]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- The diagonal coefficient action `D(y^a z^b) = (na+b)y^a z^b`. -/
theorem biCoeff_weightedEuler [CharZero K] (n : ℕ) (F : BiPolynomial K) (a b : ℕ) :
    biCoeff (weightedEuler n F) a b = ((n * a + b : ℕ) : K) * biCoeff F a b := by
  rw [biCoeff, weightedEuler_coeff, coeff_add, coeff_C_mul, coeff_X_mul_derivative]
  unfold biCoeff
  push_cast
  ring

/-- The weighted Euler derivation does not increase degree in the outer variable. -/
theorem weightedEuler_natDegree_le [CharZero K] (n : ℕ) (F : BiPolynomial K) :
    (weightedEuler n F).natDegree ≤ F.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro a ha
  rw [weightedEuler_coeff]
  have hFa : F.coeff a = 0 := coeff_eq_zero_of_natDegree_lt ha
  simp [hFa]

theorem weightedEuler_coeff_natDegree_le [CharZero K] (n : ℕ) (F : BiPolynomial K) (a : ℕ) :
    ((weightedEuler n F).coeff a).natDegree ≤ (F.coeff a).natDegree := by
  rw [weightedEuler_coeff]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact natDegree_C_mul_le _ _
  · by_cases hd : (F.coeff a).derivative = 0
    · simp [hd]
    · rw [natDegree_X_mul hd]
      have hpos : 0 < (F.coeff a).natDegree := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hd (derivative_of_natDegree_zero hz)
      exact (Nat.add_le_add_right (natDegree_derivative_le (F.coeff a)) 1).trans
        (Nat.sub_add_cancel hpos).le

theorem maxCoeffDegree_weightedEuler_le [CharZero K] (n : ℕ) (F : BiPolynomial K) :
    maxCoeffDegree (weightedEuler n F) ≤ maxCoeffDegree F := by
  unfold maxCoeffDegree
  apply Finset.sup_le
  intro a ha
  have hcoeff : (weightedEuler n F).coeff a ≠ 0 := mem_support_iff.mp ha
  have hFa : F.coeff a ≠ 0 := by
    intro hz
    apply hcoeff
    rw [weightedEuler_coeff, hz]
    simp
  exact (weightedEuler_coeff_natDegree_le n F a).trans
    (Finset.le_sup (f := fun i ↦ (F.coeff i).natDegree) (mem_support_iff.mpr hFa))

/-- Chain rule for the Kronecker specialization `y = x^n`, `z = x`. -/
theorem specialize_weightedEuler [CharZero K] (n : ℕ) (F : BiPolynomial K) :
    specialize n (weightedEuler n F) = X * (specialize n F).derivative := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simp only [weightedEuler_add, map_add, mul_add, hP, hQ]
  | monomial a p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          simp only [map_add, weightedEuler_add, mul_add, hp, hq]
      | monomial b c =>
          change specialize n (weightedEuler n (biMonomial a b c)) =
            X * (specialize n (biMonomial a b c)).derivative
          rw [weightedEuler_biMonomial, specialize_biMonomial, specialize_biMonomial]
          rcases n * a + b with _ | w
          · simp
          · rw [derivative_monomial_succ, X_mul_monomial]
            congr 1
            push_cast
            ring

theorem eq_C_C_of_weightedEuler_eq_zero [CharZero K] {n : ℕ} (hn : 0 < n)
    {G : BiPolynomial K} (hG : weightedEuler n G = 0) :
    G = C (C (biCoeff G 0 0)) := by
  ext a b
  change biCoeff G a b = biCoeff (C (C (biCoeff G 0 0))) a b
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      simp [biCoeff]
    · have hc := congrArg (fun P : BiPolynomial K ↦ biCoeff P 0 b) hG
      rw [biCoeff_weightedEuler] at hc
      have hc' : (b : K) * biCoeff G 0 b = 0 := by simpa [biCoeff] using hc
      have hbK : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb
      have hz : biCoeff G 0 b = 0 := (mul_eq_zero.mp hc').resolve_left hbK
      rw [hz]
      simp [biCoeff, coeff_C, hb]
  · have hc := congrArg (fun P : BiPolynomial K ↦ biCoeff P a b) hG
    rw [biCoeff_weightedEuler] at hc
    have hc' : ((n * a + b : ℕ) : K) * biCoeff G a b = 0 := by
      simpa [biCoeff] using hc
    have hwNat : n * a + b ≠ 0 :=
      Nat.ne_of_gt (Nat.add_pos_left (Nat.mul_pos hn (Nat.pos_of_ne_zero ha)) b)
    have hw : ((n * a + b : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hwNat
    have hz : biCoeff G a b = 0 := (mul_eq_zero.mp hc').resolve_left hw
    rw [hz]
    simp [biCoeff, coeff_C, ha]

theorem weightedEuler_ne_zero_of_not_constant [CharZero K] {n : ℕ} (hn : 0 < n)
    {G : BiPolynomial K} (hG : ∀ c : K, G ≠ C (C c)) :
    weightedEuler n G ≠ 0 := by
  intro hzero
  exact hG _ (eq_C_C_of_weightedEuler_eq_zero hn hzero)

/-- A nonzero polynomial dividing its weighted Euler derivative is an eigenvector of that
derivation.  The proof uses both partial-degree bounds: first the quotient is constant in `y`,
then its inner degree is zero. -/
theorem exists_scalar_of_dvd_weightedEuler [CharZero K]
    {n : ℕ} {G : BiPolynomial K} (hG : G ≠ 0)
    (hD : weightedEuler n G ≠ 0) (hdiv : G ∣ weightedEuler n G) :
    ∃ lam : K, weightedEuler n G = C (C lam) * G := by
  obtain ⟨Q, hQ⟩ := hdiv
  have hQ0 : Q ≠ 0 := by
    intro hz
    apply hD
    simpa [hz] using hQ
  have hle := weightedEuler_natDegree_le n G
  rw [hQ, natDegree_mul hG hQ0] at hle
  have hQdeg : Q.natDegree = 0 := by omega
  have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQdeg
  have hEq : weightedEuler n G = G * C (Q.coeff 0) :=
    hQ.trans (congrArg (fun R : BiPolynomial K ↦ G * R) hQC)
  have hq0 : Q.coeff 0 ≠ 0 := by
    intro hz
    apply hD
    rw [hEq, hz]
    simp
  have hc := congrArg (fun P : BiPolynomial K ↦ P.coeff G.natDegree) hEq
  rw [coeff_mul_C] at hc
  have hp : G.coeff G.natDegree ≠ 0 := by
    change G.leadingCoeff ≠ 0
    exact leadingCoeff_ne_zero.mpr hG
  have hpqle : (G.coeff G.natDegree * Q.coeff 0).natDegree ≤
      (G.coeff G.natDegree).natDegree := by
    rw [← hc]
    exact weightedEuler_coeff_natDegree_le n G G.natDegree
  rw [natDegree_mul hp hq0] at hpqle
  have hqdeg : (Q.coeff 0).natDegree = 0 := by omega
  obtain ⟨lam, hlam⟩ := natDegree_eq_zero.mp hqdeg
  refine ⟨lam, ?_⟩
  rw [hEq, ← hlam, mul_comm]

/-- Every nonzero monomial of a weighted-Euler eigenvector has the eigenvalue's weight. -/
theorem weight_eq_of_weightedEuler_eq_smul [CharZero K]
    {n : ℕ} {G : BiPolynomial K} {lam : K}
    (h : weightedEuler n G = C (C lam) * G) {a b : ℕ}
    (hab : biCoeff G a b ≠ 0) : ((n * a + b : ℕ) : K) = lam := by
  have hc := congrArg (fun P : BiPolynomial K ↦ biCoeff P a b) h
  rw [biCoeff_weightedEuler] at hc
  simp only [biCoeff, coeff_C_mul] at hc
  exact (mul_right_cancel₀ hab) hc

theorem weights_eq_of_weightedEuler_eq_smul [CharZero K]
    {n : ℕ} {G : BiPolynomial K} {lam : K}
    (h : weightedEuler n G = C (C lam) * G)
    {a b a' b' : ℕ} (hab : biCoeff G a b ≠ 0) (hab' : biCoeff G a' b' ≠ 0) :
    n * a + b = n * a' + b' := by
  apply Nat.cast_injective (R := K)
  exact (weight_eq_of_weightedEuler_eq_smul h hab).trans
    (weight_eq_of_weightedEuler_eq_smul h hab').symm

/-- If an irreducible divides a squarefree polynomial and its Euler derivative, then it also
divides its own Euler derivative. -/
theorem irreducible_dvd_own_weightedEuler_of_squarefree [CharZero K]
    {n : ℕ} {H p : BiPolynomial K} (hH : Squarefree H) (hp : Irreducible p)
    (hpH : p ∣ H) (hpD : p ∣ weightedEuler n H) : p ∣ weightedEuler n p := by
  obtain ⟨U, hHU⟩ := hpH
  have hnot : ¬p ∣ U := Squarefree.irreducible_not_dvd_cofactor hH hp hHU
  rw [hHU, weightedEuler_mul] at hpD
  obtain ⟨W, hW⟩ := hpD
  have hsecond : p ∣ U * weightedEuler n p := by
    refine ⟨W - weightedEuler n U, ?_⟩
    calc
      U * weightedEuler n p =
          (p * weightedEuler n U + U * weightedEuler n p) - p * weightedEuler n U := by ring
      _ = p * W - p * weightedEuler n U := by rw [hW]
      _ = p * (W - weightedEuler n U) := by ring
  exact (hp.prime.dvd_mul.mp hsecond).resolve_left hnot

/-- Common irreducible factors in the squarefree case are weighted-homogeneous. -/
theorem common_irreducible_factor_weightedHomogeneous [CharZero K]
    {n : ℕ} (hn : 0 < n) {H p : BiPolynomial K}
    (hH : Squarefree H) (hp : Irreducible p) (hpH : p ∣ H)
    (hpD : p ∣ weightedEuler n H) (hpconst : ∀ c : K, p ≠ C (C c)) :
    ∃ lam : K, weightedEuler n p = C (C lam) * p := by
  apply exists_scalar_of_dvd_weightedEuler hp.ne_zero
  · exact weightedEuler_ne_zero_of_not_constant hn hpconst
  · exact irreducible_dvd_own_weightedEuler_of_squarefree hH hp hpH hpD

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/WeightedCoprime.lean` -/

/-!
# Coprimality for the weighted Euler derivative

This file proves the distinct-weight coprimality input in Schinzel's
squarefree-gap argument.  The final statement is over `K(z)[y]`, because
that is the coefficient field used by the resultant.
-/

section

open _root_.Polynomial
noncomputable section

variable {K : Type*} [Field K]

/-- The two-variable weight, in Mathlib's bivariate convention: coordinate
`0` is the inner variable and coordinate `1` is the outer variable. -/
def mvWeight (n : ℕ) : Fin 2 → ℕ := ![1, n]

/-- The exponent vector corresponding to `y^a z^b`. -/
def mvExponent (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 b + Finsupp.single 1 a

@[simp] theorem mvExponent_zero_apply (a b : ℕ) : mvExponent a b 0 = b := by
  simp [mvExponent]

@[simp] theorem mvExponent_one_apply (a b : ℕ) : mvExponent a b 1 = a := by
  simp [mvExponent]

theorem mvExponent_eq (d : Fin 2 →₀ ℕ) : d = mvExponent (d 1) (d 0) := by
  ext i
  fin_cases i <;> simp

@[simp] theorem mv_weight_mvExponent (n a b : ℕ) :
    Finsupp.weight (mvWeight n) (mvExponent a b) = n * a + b := by
  simp [Finsupp.weight, mvWeight, mvExponent, Nat.add_comm, Nat.mul_comm]

theorem mvExponent_inj {a b a' b' : ℕ} :
    mvExponent a b = mvExponent a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h,
      by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] theorem equivMvPolynomial_biMonomial (a b : ℕ) (c : K) :
    Polynomial.Bivariate.equivMvPolynomial K (biMonomial a b c) =
      MvPolynomial.monomial (mvExponent a b) c := by
  rw [show biMonomial a b c = C (C c) * (C X) ^ b * X ^ a by
    simp [biMonomial, ← C_mul_X_pow_eq_monomial]]
  simp only [map_mul, map_pow, Polynomial.Bivariate.equivMvPolynomial_C_C,
    Polynomial.Bivariate.equivMvPolynomial_C_X,
    Polynomial.Bivariate.equivMvPolynomial_X]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul]
  simp [mvExponent]

@[simp] theorem coeff_equivMvPolynomial_mvExponent (F : BiPolynomial K) (a b : ℕ) :
    MvPolynomial.coeff (mvExponent a b)
        (Polynomial.Bivariate.equivMvPolynomial K F) = biCoeff F a b := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, biCoeff]
  | monomial i p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq, biCoeff]
      | monomial j c =>
          rw [show monomial i (monomial j c) = biMonomial i j c by rfl,
            equivMvPolynomial_biMonomial]
          simp only [MvPolynomial.coeff_monomial, biCoeff_biMonomial]
          simp [mvExponent_inj, eq_comm]

theorem mem_support_equivMvPolynomial_iff (F : BiPolynomial K) (d : Fin 2 →₀ ℕ) :
    d ∈ (Polynomial.Bivariate.equivMvPolynomial K F).support ↔
      (d 1, d 0) ∈ exponentPairs F := by
  rw [MvPolynomial.mem_support_iff, mem_exponentPairs_iff]
  rw [← coeff_equivMvPolynomial_mvExponent F (d 1) (d 0), ← mvExponent_eq d]

theorem mv_weight_eq_exponentWeight (n : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (mvWeight n) d = exponentWeight n (d 1, d 0) := by
  rw [mvExponent_eq d, mv_weight_mvExponent]
  simp [exponentWeight]

variable [CharZero K]

/-- A weighted-Euler eigenvector becomes weighted homogeneous after the
bivariate polynomial is identified with an `MvPolynomial`. -/
theorem isWeightedHomogeneous_equivMvPolynomial_of_eigen
    {n : ℕ} {G : BiPolynomial K} {lam : K}
    (hG : G ≠ 0) (heig : weightedEuler n G = C (C lam) * G) :
    ∃ m : ℕ, MvPolynomial.IsWeightedHomogeneous (mvWeight n)
      (Polynomial.Bivariate.equivMvPolynomial K G) m := by
  let P := Polynomial.Bivariate.equivMvPolynomial K G
  have hP : P ≠ 0 := by
    intro hz
    apply hG
    apply (Polynomial.Bivariate.equivMvPolynomial K).injective
    simpa [P] using hz
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.exists_coeff_ne_zero hP
  refine ⟨Finsupp.weight (mvWeight n) d₀, ?_⟩
  intro d hd
  have hdG : biCoeff G (d 1) (d 0) ≠ 0 := by
    rw [← coeff_equivMvPolynomial_mvExponent G (d 1) (d 0), ← mvExponent_eq d]
    exact hd
  have hd₀G : biCoeff G (d₀ 1) (d₀ 0) ≠ 0 := by
    rw [← coeff_equivMvPolynomial_mvExponent G (d₀ 1) (d₀ 0), ← mvExponent_eq d₀]
    exact hd₀
  rw [mv_weight_eq_exponentWeight, mv_weight_eq_exponentWeight]
  exact weights_eq_of_weightedEuler_eq_smul heig hdG hd₀G

omit [CharZero K] in
/-- If a polynomial has at most one monomial in each weight and is divisible
by a nonzero weighted-homogeneous polynomial, that divisor divides a variable
monomial.  This is the graded-ideal form of the distinct-weight argument. -/
theorem exists_dvd_X_of_weightedHomogeneous_dvd_weightInjective
    {n m : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (_hP : P ≠ 0)
    (hPirred : Irreducible P)
    (hQ : Q ≠ 0)
    (hhom : MvPolynomial.IsWeightedHomogeneous (mvWeight n) P m)
    (hPQ : P ∣ Q)
    (hinj : Set.InjOn (Finsupp.weight (mvWeight n)) (Q.support : Set (Fin 2 →₀ ℕ))) :
    ∃ i : Fin 2, P ∣ MvPolynomial.X i := by
  classical
  obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero hQ
  let w := mvWeight n
  let := MvPolynomial.weightedGradedAlgebra K w
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {P}
  have hIhom : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K w) := by
    apply Ideal.homogeneous_span
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨m, hhom⟩
  have hQI : Q ∈ I := by
    rw [show I = Ideal.span {P} by rfl, Ideal.mem_span_singleton]
    exact hPQ
  let Qd := MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w d) Q
  have hQdI : Qd ∈ I :=
    MvPolynomial.weightedHomogeneousComponent_mem_of_mem K w hIhom hQI _
  have hQdEq : Qd = MvPolynomial.monomial d (MvPolynomial.coeff d Q) := by
    calc
      Qd = MvPolynomial.monomial d (MvPolynomial.coeff d Qd) := by
        apply MvPolynomial.eq_monomial_of_support_subset_singleton
        intro e he
        have hec := MvPolynomial.mem_support_iff.mp he
        have hc := MvPolynomial.coeff_weightedHomogeneousComponent
          (w := w) (Finsupp.weight w d) Q e
        have hwt : Finsupp.weight w e = Finsupp.weight w d :=
          (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous
            (w := w) (Finsupp.weight w d) Q) hec
        rw [show Qd = MvPolynomial.weightedHomogeneousComponent w
          (Finsupp.weight w d) Q by rfl, hc, if_pos hwt] at hec
        have heQ : e ∈ Q.support := MvPolynomial.mem_support_iff.mpr hec
        exact hinj heQ (MvPolynomial.mem_support_iff.mpr hd) hwt
      _ = MvPolynomial.monomial d (MvPolynomial.coeff d Q) := by
        congr 1
        simp [Qd, MvPolynomial.coeff_weightedHomogeneousComponent]
  have hPmono : P ∣ MvPolynomial.monomial d (MvPolynomial.coeff d Q) := by
    rw [← hQdEq, ← Ideal.mem_span_singleton]
    exact hQdI
  have hcUnit : IsUnit (MvPolynomial.C (MvPolynomial.coeff d Q) : MvPolynomial (Fin 2) K) :=
    (isUnit_iff_ne_zero.mpr hd).map MvPolynomial.C
  rw [MvPolynomial.monomial_eq] at hPmono
  have hPprod : P ∣ d.prod (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ e) :=
    (IsUnit.dvd_mul_left hcUnit).mp hPmono
  -- A prime factor of a finite product divides one of its variable factors.
  have hPprime : Prime P := hPirred.prime
  have hPprod' : P ∣ ∏ i ∈ d.support,
      (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ d i := by
    simpa only [Finsupp.prod] using hPprod
  obtain ⟨i, _hi, hpi⟩ := (hPprime.dvd_finsetProd_iff
    (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ d i)).mp hPprod'
  exact ⟨i, hPprime.dvd_of_dvd_pow hpi⟩

/-- In the bivariate UFD, a squarefree factor of a nonzero thin polynomial
has no common irreducible factor with its weighted Euler derivative. -/
theorem isRelPrime_weightedEuler_of_squarefree_dvd_weightInjective
    {n : ℕ} (hn : 0 < n) {F H : BiPolynomial K}
    (hF : F ≠ 0) (hsq : Squarefree H) (hHF : H ∣ F)
    (hY : ¬(X : BiPolynomial K) ∣ H)
    (hZ : ¬(C X : BiPolynomial K) ∣ H)
    (hinj : Set.InjOn (exponentWeight n) (exponentPairs F : Set (ℕ × ℕ))) :
    IsRelPrime H (weightedEuler n H) := by
  apply WfDvdMonoid.isRelPrime_of_no_irreducible_factors
  · exact fun hz ↦ hsq.ne_zero hz.1
  · intro p hp hpH hpD
    have hpconst : ∀ c : K, p ≠ C (C c) := by
      intro c hpc
      by_cases hc : c = 0
      · subst c
        apply hp.ne_zero
        simpa using hpc
      · apply hp.not_isUnit
        rw [hpc]
        exact Polynomial.isUnit_C.mpr
          (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
    obtain ⟨lam, heig⟩ :=
      common_irreducible_factor_weightedHomogeneous hn hsq hp hpH hpD hpconst
    obtain ⟨m, hhom⟩ :=
      isWeightedHomogeneous_equivMvPolynomial_of_eigen hp.ne_zero heig
    let e := Polynomial.Bivariate.equivMvPolynomial K
    have hpMv : Irreducible (e p) := hp.map e.toMulEquiv
    have hFMv : e F ≠ 0 := by
      intro hz
      apply hF
      apply e.injective
      simpa using hz
    have hpFMv : e p ∣ e F := by
      exact map_dvd e.toMonoidHom (hpH.trans hHF)
    have hinjMv : Set.InjOn (Finsupp.weight (mvWeight n))
        ((e F).support : Set (Fin 2 →₀ ℕ)) := by
      intro d hd d' hd' hwt
      have hpair : (d 1, d 0) = (d' 1, d' 0) := by
        apply hinj
        · exact (mem_support_equivMvPolynomial_iff F d).mp hd
        · exact (mem_support_equivMvPolynomial_iff F d').mp hd'
        · simpa only [mv_weight_eq_exponentWeight] using hwt
      apply Finsupp.ext
      intro i
      fin_cases i
      · exact congrArg Prod.snd hpair
      · exact congrArg Prod.fst hpair
    obtain ⟨i, hpi⟩ :=
      exists_dvd_X_of_weightedHomogeneous_dvd_weightInjective
        hpMv.ne_zero hpMv hFMv hhom hpFMv hinjMv
    have hXi : Irreducible (MvPolynomial.X i : MvPolynomial (Fin 2) K) :=
      MvPolynomial.X_prime.irreducible
    have hassocMv : Associated (e p) (MvPolynomial.X i) :=
      hpMv.associated_of_dvd hXi hpi
    have haxisP : e.symm (MvPolynomial.X i) ∣ p := by
      obtain ⟨q, hq⟩ := hassocMv.dvd'
      refine ⟨e.symm q, ?_⟩
      apply e.injective
      simpa only [map_mul, e.apply_symm_apply] using hq
    by_cases hi : i = 0
    · subst i
      apply hZ
      rw [Polynomial.Bivariate.equivMvPolynomial_symm_X_0] at haxisP
      exact haxisP.trans hpH
    · rw [Fin.eq_one_of_ne_zero i hi] at haxisP
      apply hY
      rw [Polynomial.Bivariate.equivMvPolynomial_symm_X_1] at haxisP
      exact haxisP.trans hpH

/-- The localized coprimality statement used by the resultant.  Passing to
the fraction field turns relative primality into Bezout coprimality.  The
only subtle point is descent of a possible common factor; its primitive
integer normalization descends by Gauss's lemma. -/
theorem weightedEuler_isCoprime_fractionRing_of_squarefree_dvd_weightInjective
    {n : ℕ} (hn : 0 < n) {F H : BiPolynomial K}
    (hF : F ≠ 0) (hsq : Squarefree H) (hHF : H ∣ F)
    (hY : ¬(X : BiPolynomial K) ∣ H)
    (hZ : ¬(C X : BiPolynomial K) ∣ H)
    (hinj : Set.InjOn (exponentWeight n) (exponentPairs F : Set (ℕ × ℕ))) :
    IsCoprime
      (H.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
      ((weightedEuler n H).map
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)))) := by
  let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  let : NormalizedGCDMonoid (Polynomial K) := Nonempty.some inferInstance
  have hrel : IsRelPrime H (weightedEuler n H) :=
    isRelPrime_weightedEuler_of_squarefree_dvd_weightInjective
      hn hF hsq hHF hY hZ hinj
  apply isCoprime_of_irreducible_dvd
  · intro hz
    exact ((Polynomial.map_ne_zero_iff (IsFractionRing.injective
      (Polynomial K) (FractionRing (Polynomial K)))).2 hsq.ne_zero) hz.1
  · intro g hg hgH hgD
    let J : Polynomial (Polynomial K) :=
      IsLocalization.integerNormalization (nonZeroDivisors (Polynomial K)) g
    let p : Polynomial (Polynomial K) := J.primPart
    obtain ⟨b, hb, hJ⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial K)) g
    have hb0 : (b : Polynomial K) ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbι0 : ι (b : Polynomial K) ≠ 0 := by
      intro hz
      apply hb0
      exact (map_eq_zero_iff ι (IsFractionRing.injective
        (Polynomial K) (FractionRing (Polynomial K)))).mp hz
    have hsmul : (b : Polynomial K) • g ≠ 0 := by
      rw [Algebra.smul_def]
      change C (ι (b : Polynomial K)) * g ≠ 0
      exact mul_ne_zero (C_ne_zero.mpr hbι0) hg.ne_zero
    have hJmap0 : J.map ι ≠ 0 := by
      rw [show J.map ι = (b : Polynomial K) • g by simpa [J] using hJ]
      exact hsmul
    have hJ0 : J ≠ 0 := by
      intro hz
      apply hJmap0
      simp [hz]
    have hc0 : J.content ≠ 0 := by
      intro hz
      apply hJ0
      exact content_eq_zero_iff.mp hz
    have hcι0 : ι J.content ≠ 0 :=
      fun hz ↦ hc0 ((map_eq_zero_iff ι (IsFractionRing.injective
        (Polynomial K) (FractionRing (Polynomial K)))).mp hz)
    have hcUnit : IsUnit
        (C (ι J.content) : Polynomial (FractionRing (Polynomial K))) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcι0)
    have hbUnit : IsUnit
        (C (ι (b : Polynomial K)) : Polynomial (FractionRing (Polynomial K))) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hbι0)
    have hfac : J.map ι = C (ι J.content) * p.map ι := by
      calc
        J.map ι = (C J.content * p).map ι := by
          congr 1
          simpa [p] using J.eq_C_content_mul_primPart
        _ = C (ι J.content) * p.map ι := by
          rw [Polynomial.map_mul, Polynomial.map_C]
    have hscalar : J.map ι = C (ι (b : Polynomial K)) * g := by
      simpa [J, Algebra.smul_def] using hJ
    have hJp : Associated (J.map ι) (p.map ι) := by
      rw [hfac, mul_comm]
      exact associated_mul_unit_left _ _ hcUnit
    have hJg : Associated (J.map ι) g := by
      rw [hscalar, mul_comm]
      exact associated_mul_unit_left _ _ hbUnit
    have hpg : Associated (p.map ι) g := hJp.symm.trans hJg
    have hpHmap : p.map ι ∣ H.map ι := hpg.dvd.trans hgH
    have hpDmap : p.map ι ∣ (weightedEuler n H).map ι := hpg.dvd.trans hgD
    have hpH : p ∣ H :=
      J.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map hpHmap
    have hpD : p ∣ weightedEuler n H :=
      J.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map hpDmap
    have hpUnit : IsUnit p := hrel hpH hpD
    have hpMapUnit : IsUnit (p.map ι) :=
      hpUnit.map (Polynomial.mapRingHom ι)
    exact hg.not_isUnit (hpg.isUnit_iff.mp hpMapUnit)

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/EvenMultiplicity.lean` -/

/-!
# Even root multiplicities after the one-variable specialization

This file contains the univariate bridge in the squarefree-gap argument for
Erdős Problem 485.  A specialized square identity makes every nonzero root
of the squarefree cofactor occur with even multiplicity.  The weighted Euler
derivative has enough multiplicity at those roots, while its extra factor `X`
handles the root at zero.
-/

section

open _root_.Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- A cleared Laurent square identity forces the cofactor to have even
multiplicity at every nonzero root.

The two powers of `X` allow either sign of the Laurent exponent after
clearing denominators.  They contribute no multiplicity at a nonzero point;
the remaining identity says that the multiplicity of `h` is a difference of
two even numbers. -/
theorem even_rootMultiplicity_of_X_pow_mul_sq_eq_C_mul_X_pow_mul_sq_mul
    (A B h : K[X]) (u v : ℕ) {c : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0)
    (hsq : X ^ u * A ^ 2 = C c * X ^ v * B ^ 2 * h) :
    ∀ a : K, a ≠ 0 → Even (h.rootMultiplicity a) := by
  classical
  intro a ha
  have hXu : (X : K[X]) ^ u ≠ 0 := pow_ne_zero u X_ne_zero
  have hXv : (X : K[X]) ^ v ≠ 0 := pow_ne_zero v X_ne_zero
  have hA2 : A * A ≠ 0 := mul_ne_zero hA hA
  have hB2 : B * B ≠ 0 := mul_ne_zero hB hB
  have hleft : X ^ u * (A * A) ≠ (0 : K[X]) := mul_ne_zero hXu hA2
  have hcX : C c * X ^ v ≠ (0 : K[X]) :=
    mul_ne_zero (C_ne_zero.mpr hc) hXv
  have hcXB : (C c * X ^ v) * (B * B) ≠ (0 : K[X]) :=
    mul_ne_zero hcX hB2
  have hright : ((C c * X ^ v) * (B * B)) * h ≠ (0 : K[X]) :=
    mul_ne_zero hcXB hh
  have hXua : Polynomial.rootMultiplicity a ((X : K[X]) ^ u) = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_ne_zero u ha
  have hXva : Polynomial.rootMultiplicity a ((X : K[X]) ^ v) = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_ne_zero v ha
  have hm := congrArg (Polynomial.rootMultiplicity a) hsq
  simp only [pow_two] at hm
  rw [Polynomial.rootMultiplicity_mul hleft,
    Polynomial.rootMultiplicity_mul hA2,
    Polynomial.rootMultiplicity_mul hright,
    Polynomial.rootMultiplicity_mul hcXB,
    Polynomial.rootMultiplicity_mul hcX,
    Polynomial.rootMultiplicity_mul hB2,
    Polynomial.rootMultiplicity_C, hXua, hXva] at hm
  refine ⟨A.rootMultiplicity a - B.rootMultiplicity a, ?_⟩
  omega

section AlgebraicallyClosed

variable [IsAlgClosed K] [CharZero K]

/-- If all nonzero roots of `h` have even multiplicity, then `h` divides the
square of its Euler derivative `X * h.derivative`.

At a nonzero root of multiplicity `2e`, differentiation leaves multiplicity
`2e - 1`, which is enough after squaring.  At zero, the factor `X` restores
the multiplicity lost by differentiation.  The explicit split at zero is the
point that prevents the usual informal multiplicity argument from omitting a
case. -/
theorem dvd_sq_X_mul_derivative_of_even_nonzero_rootMultiplicity
    {h : K[X]} (hh : h ≠ 0)
    (heven : ∀ a : K, a ≠ 0 → Even (h.rootMultiplicity a)) :
    h ∣ (X * h.derivative) ^ 2 := by
  classical
  by_cases hd : h.derivative = 0
  · simp [hd]
  have hX : (X : K[X]) ≠ 0 := X_ne_zero
  have hE : X * h.derivative ≠ (0 : K[X]) := mul_ne_zero hX hd
  have hE2 : (X * h.derivative) ^ 2 ≠ (0 : K[X]) := pow_ne_zero 2 hE
  have hEmul : (X * h.derivative) * (X * h.derivative) ≠ (0 : K[X]) :=
    mul_ne_zero hE hE
  rw [IsAlgClosed.dvd_iff_roots_le_roots hh hE2, Multiset.le_iff_count]
  intro a
  simp only [Polynomial.count_roots]
  rw [pow_two, Polynomial.rootMultiplicity_mul hEmul,
    Polynomial.rootMultiplicity_mul hE]
  by_cases ha0 : a = 0
  · subst a
    have hXm : Polynomial.rootMultiplicity 0 (X : K[X]) = 1 := by
      simpa using
        (Polynomial.rootMultiplicity_X_sub_C_self (R := K) (x := (0 : K)))
    rw [hXm]
    by_cases hroot : h.IsRoot 0
    · rw [Polynomial.derivative_rootMultiplicity_of_root hroot]
      have hpos : 0 < h.rootMultiplicity 0 :=
        (Polynomial.rootMultiplicity_pos hh).mpr hroot
      omega
    · rw [Polynomial.rootMultiplicity_eq_zero hroot]
      omega
  · have hXm : Polynomial.rootMultiplicity a (X : K[X]) = 0 := by
      rw [show (X : K[X]) = X - C (0 : K) by simp,
        Polynomial.rootMultiplicity_X_sub_C]
      simp [ha0]
    rw [hXm, zero_add]
    by_cases hroot : h.IsRoot a
    · rw [Polynomial.derivative_rootMultiplicity_of_root hroot]
      have hpos : 0 < h.rootMultiplicity a :=
        (Polynomial.rootMultiplicity_pos hh).mpr hroot
      obtain ⟨e, he⟩ := heven a ha0
      omega
    · rw [Polynomial.rootMultiplicity_eq_zero hroot]
      omega

/-- Combined cleared-identity form of the univariate bridge.  This is the
statement consumed by the squarefree-gap proof after the chain-rule
specialization has identified the weighted Euler derivative with
`X * h.derivative`. -/
theorem dvd_sq_X_mul_derivative_of_X_pow_mul_sq_eq_C_mul_X_pow_mul_sq_mul
    (A B h : K[X]) (u v : ℕ) {c : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0)
    (hsq : X ^ u * A ^ 2 = C c * X ^ v * B ^ 2 * h) :
    h ∣ (X * h.derivative) ^ 2 :=
  dvd_sq_X_mul_derivative_of_even_nonzero_rootMultiplicity hh
    (even_rootMultiplicity_of_X_pow_mul_sq_eq_C_mul_X_pow_mul_sq_mul
      A B h u v hA hB hh hc hsq)

end AlgebraicallyClosed

section ArbitraryCharacteristicZeroField

variable [CharZero K]

/-- The complete cleared-identity bridge over any characteristic-zero field.
The proof maps the identity to the algebraic closure, applies the
root-multiplicity argument there, and descends divisibility along the
injective coefficient map. -/
theorem dvd_sq_X_mul_derivative_of_X_pow_mul_sq_eq_C_mul_X_pow_mul_sq_mul_charZero
    (A B h : K[X]) (u v : ℕ) {c : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0)
    (hsq : X ^ u * A ^ 2 = C c * X ^ v * B ^ 2 * h) :
    h ∣ (X * h.derivative) ^ 2 := by
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hAm : A.map ι ≠ 0 := Polynomial.map_ne_zero (f := ι) hA
  have hBm : B.map ι ≠ 0 := Polynomial.map_ne_zero (f := ι) hB
  have hhm : h.map ι ≠ 0 := Polynomial.map_ne_zero (f := ι) hh
  have hcm : ι c ≠ 0 := by
    intro hzero
    apply hc
    apply ι.injective
    simpa using hzero
  have hsqMap : X ^ u * (A.map ι) ^ 2 =
      C (ι c) * X ^ v * (B.map ι) ^ 2 * h.map ι := by
    have := congrArg (fun p : K[X] ↦ p.map ι) hsq
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C] using this
  have hdiv : h.map ι ∣ (X * (h.map ι).derivative) ^ 2 :=
    dvd_sq_X_mul_derivative_of_X_pow_mul_sq_eq_C_mul_X_pow_mul_sq_mul
      (A.map ι) (B.map ι) (h.map ι) u v hAm hBm hhm hcm hsqMap
  have hdivMap : h.map ι ∣ ((X * h.derivative) ^ 2).map ι := by
    simpa only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.derivative_map] using hdiv
  exact (Polynomial.map_dvd_map' ι).mp hdivMap

end ArbitraryCharacteristicZeroField

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/ResultantGap.lean` -/

/-!
# The resultant core of Schinzel's squarefree-gap lemma

We write a bivariate polynomial as `Polynomial (Polynomial K)`, with outer variable `y`
and coefficient variable `z`.  The substitution `y = x^n`, `z = x` is therefore simply
`H.eval (Polynomial.X ^ n)`.

This file isolates the two algebraic branches of the squarefree-gap argument.

* If `H` has positive `y`-degree, coprimality of `H` with a polynomial `D`, the divisibility
  `H(x^n,x) ∣ D(x^n,x)^2`, and the gap `4 * deg_z H < n` contradict the resultant degree
  estimate.
* If `H` has `y`-degree zero, the required conclusion is the elementary univariate fact that a
  squarefree `H` not divisible by `X` cannot divide `(X * H')^2` unless it is a unit.

The hypotheses involving `D` are exactly the interface supplied later by the weighted Euler
derivation and the distinct-weight argument.  No factorization or coprimality claim is hidden in
this module.
-/

section

open _root_.Polynomial

noncomputable section

/-! ## Kronecker substitution without collisions -/

/-- If every coefficient of `H(y)` has `z`-degree below `n`, the coefficient at the encoded
top exponent is the leading coefficient of the leading `y`-coefficient.  This is the precise
no-collision statement needed for the lower bound on `deg H(x^n,x)`. -/
theorem coeff_eval_X_pow_at_top_of_coeff_natDegree_lt
    {K : Type*} [Field K]
    (H : Polynomial (Polynomial K)) (n : ℕ)
    (hcoeff : ∀ i, (H.coeff i).natDegree < n) :
    (H.eval (X ^ n)).coeff (n * H.natDegree + H.leadingCoeff.natDegree) =
      H.leadingCoeff.leadingCoeff := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff,
    Finset.sum_range_succ]
  have hsum :
      ∑ x ∈ Finset.range H.natDegree,
          (H.coeff x * (X ^ n) ^ x).coeff
            (n * H.natDegree + H.leadingCoeff.natDegree) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    rw [← pow_mul, Polynomial.coeff_mul_X_pow']
    have hshift : n * x + n ≤ n * H.natDegree + H.leadingCoeff.natDegree := by
      calc
        n * x + n = n * (x + 1) := by ring
        _ ≤ n * H.natDegree :=
          Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr hx)
        _ ≤ n * H.natDegree + H.leadingCoeff.natDegree := Nat.le_add_right _ _
    have hbase : n * x ≤ n * H.natDegree + H.leadingCoeff.natDegree :=
      (Nat.le_add_right (n * x) n).trans hshift
    rw [if_pos hbase]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact (hcoeff x).trans_le
      (Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hshift))
  rw [hsum, zero_add, ← pow_mul]
  have htarget :
      n * H.natDegree + H.leadingCoeff.natDegree =
        H.leadingCoeff.natDegree + n * H.natDegree := by omega
  rw [Polynomial.coeff_natDegree, htarget, Polynomial.coeff_mul_X_pow,
    Polynomial.coeff_natDegree]

/-- The collision-free substitution `y = x^n`, `z = x` has degree at least
`n * deg_y H`. -/
theorem mul_natDegree_le_natDegree_eval_X_pow
    {K : Type*} [Field K]
    (H : Polynomial (Polynomial K)) (n : ℕ)
    (hH : H ≠ 0)
    (hcoeff : ∀ i, (H.coeff i).natDegree < n) :
    n * H.natDegree ≤ (H.eval (X ^ n)).natDegree := by
  have hinner : H.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH
  have htop : H.leadingCoeff.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hinner
  have hcoeffTop :
      (H.eval (X ^ n)).coeff
          (n * H.natDegree + H.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_eval_X_pow_at_top_of_coeff_natDegree_lt H n hcoeff]
    exact htop
  exact (Nat.le_add_right _ _).trans (Polynomial.le_natDegree_of_ne_zero hcoeffTop)

/-! ## Coefficient-degree bookkeeping for a square -/

/-! ## The positive-`y`-degree resultant contradiction -/

/-! ## The zero-`y`-degree branch -/

/-- A squarefree univariate polynomial not divisible by `X` cannot divide the square of its
Euler derivative unless it is a unit.  This is the `deg_y H = 0` branch of the squarefree-gap
lemma. -/
theorem squarefree_dvd_eulerSquare_isUnit
    {K : Type*} [Field K] [PerfectField K]
    (H : Polynomial K)
    (hsq : Squarefree H)
    (hX : ¬ X ∣ H)
    (hdiv : H ∣ (X * H.derivative) ^ 2) : IsUnit H := by
  have hsep : H.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hcopDeriv : IsCoprime H H.derivative := hsep
  have hcopX : IsCoprime H X := by
    rcases EuclideanDomain.dvd_or_coprime X H Polynomial.irreducible_X with h | h
    · exact False.elim (hX h)
    · exact h.symm
  have hcopEuler : IsCoprime H (X * H.derivative) :=
    hcopX.mul_right hcopDeriv
  exact hcopEuler.pow_right.isUnit_of_dvd hdiv

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/ResultantSpecialize.lean` -/

/-!
# Specializing the resultant identity

This file packages the exact elimination argument used in the positive outer-degree branch of
Schinzel's squarefree-gap lemma.  Coprimality is required only after passing from `K[z]` to its
fraction field; the Sylvester-adjugate identity is then specialized at `y = x^n`.
-/

section

open _root_.Polynomial

noncomputable section

@[simp] theorem specialize_eq_eval {K : Type*} [CommSemiring K]
    (n : ℕ) (H : BiPolynomial K) :
    specialize n H = H.eval (X ^ n) := by
  rfl

/-- The resultant-specialization degree squeeze.  This is the direct interface needed after
the weighted Euler construction: `D` has no larger bidegree than `H`, the two polynomials are
coprime over `K(z)`, and `H(x^n,x)` divides `D(x^n,x)^2`. -/
theorem resultant_specialize_le_four_mul
    {K : Type*} [Field K]
    (H D : BiPolynomial K) (n dZ : ℕ)
    (hH : H ≠ 0)
    (hHy : 0 < H.natDegree)
    (hDy : D.natDegree ≤ H.natDegree)
    (hHz : maxCoeffDegree H ≤ dZ)
    (hDz : maxCoeffDegree D ≤ dZ)
    (hcop : IsCoprime
      (H.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
      (D.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))))
    (hdiv : specialize n H ∣ (specialize n D) ^ 2)
    (hdeg : ZDegreeLT n H) :
    n ≤ 4 * dZ := by
  let dY := H.natDegree
  let R : Polynomial K := H.resultant D
  have hR0 : R ≠ 0 := by
    exact resultant_ne_zero_of_isCoprime_fractionRing H D hcop
  have hn : 0 < n := by
    exact Nat.zero_lt_of_lt
      (hdeg H.natDegree (Polynomial.natDegree_mem_support_of_nonzero hH))
  have hcoeff : ∀ i, (H.coeff i).natDegree < n := by
    intro i
    by_cases hi : i ∈ H.support
    · exact hdeg i hi
    · rw [not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hi)]
      exact hn
  have hlower : n * dY ≤ (specialize n H).natDegree := by
    rw [specialize_eq_eval]
    exact mul_natDegree_le_natDegree_eval_X_pow H n hH hcoeff
  have hRdeg : R.natDegree ≤ 2 * dY * dZ := by
    calc
      R.natDegree ≤
          H.natDegree * maxCoeffDegree D + D.natDegree * maxCoeffDegree H :=
        natDegree_resultant_le_maxCoeffDegree H D
      _ ≤ dY * dZ + dY * dZ := by
        exact Nat.add_le_add (Nat.mul_le_mul le_rfl hDz) (Nat.mul_le_mul hDy hHz)
      _ = 2 * dY * dZ := by ring
  obtain ⟨A, B, _hAdeg, _hBdeg, hbez⟩ :=
    exists_bivariate_bezout_resultant H D H.natDegree D.natDegree le_rfl le_rfl
      (Or.inl hHy.ne')
  have hbezSpec := congrArg (specialize n) hbez
  simp only [map_add, map_mul] at hbezSpec
  have hbezSpec' :
      specialize n H * specialize n A + specialize n D * specialize n B = R := by
    simpa [R] using hbezSpec
  have hdivR : specialize n H ∣ R ^ 2 := by
    obtain ⟨Q, hQ⟩ := hdiv
    refine ⟨specialize n H * (specialize n A) ^ 2 +
        2 * specialize n A * specialize n D * specialize n B +
        Q * (specialize n B) ^ 2, ?_⟩
    calc
      R ^ 2 =
          (specialize n H * specialize n A +
            specialize n D * specialize n B) ^ 2 := by rw [hbezSpec']
      _ = (specialize n H * specialize n A) ^ 2 +
          2 * (specialize n H * specialize n A) *
            (specialize n D * specialize n B) +
          (specialize n D) ^ 2 * (specialize n B) ^ 2 := by ring
      _ = _ := by rw [hQ]; ring
  have hR20 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR0
  have hmid : (specialize n H).natDegree ≤ (R ^ 2).natDegree :=
    Polynomial.natDegree_le_of_dvd hdivR hR20
  have hupper : (R ^ 2).natDegree ≤ 4 * dY * dZ := by
    calc
      (R ^ 2).natDegree ≤ 2 * R.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * (2 * dY * dZ) := Nat.mul_le_mul_left 2 hRdeg
      _ = 4 * dY * dZ := by ring
  have hmul : n * dY ≤ (4 * dZ) * dY := by
    calc
      n * dY ≤ (specialize n H).natDegree := hlower
      _ ≤ (R ^ 2).natDegree := hmid
      _ ≤ 4 * dY * dZ := hupper
      _ = (4 * dZ) * dY := by ring
  exact Nat.le_of_mul_le_mul_right hmul hHy

/-! ## Removing a unit squarefree cofactor -/

/-- If a bivariate polynomial is associated to a square times a unit, then it is literally a
nonzero scalar times a square.  Both polynomial layers have to be removed: units of `K[z][y]`
are constant in `y`, and units of `K[z]` are nonzero constants in `z`. -/
theorem eq_scalar_mul_sq_of_associated_sq_mul_isUnit
    {K : Type*} [Field K]
    (F A H : BiPolynomial K)
    (hassoc : Associated F (A ^ 2 * H))
    (hH : IsUnit H) :
    ∃ c : K, c ≠ 0 ∧ F = C (C c) * A ^ 2 := by
  have hFA : Associated F (A ^ 2) :=
    hassoc.trans (associated_mul_unit_left (A ^ 2) H hH)
  obtain ⟨u, hu⟩ := hFA.symm
  obtain ⟨p, hp, hpu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, hc, hcp⟩ := Polynomial.isUnit_iff.mp hp
  refine ⟨c, hc.ne_zero, ?_⟩
  rw [← hu, ← hpu, ← hcp]
  ring

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/Laurent.lean` -/

/-!
# Laurent-polynomial support and square descent for Erdős Problem 485

This file isolates the elementary bookkeeping with integer exponents used in
the Laurent-polynomial part of the proof.  In particular, it records that
multiplication by a nonzero scalar monomial merely translates support, gives
an exact formula for the least exponent of a product, and compares square
roots across a scalar Laurent monomial.
-/

section

open LaurentPolynomial
noncomputable section

section Support

variable {K : Type*} [Field K]

/-- Multiplication by a nonzero scalar Laurent monomial translates support. -/
theorem support_C_mul_T_mul (f : K[T;T⁻¹]) {c : K} (hc : c ≠ 0) (r : ℤ) :
    (C c * T r * f).coeff.support =
      f.coeff.support.map (addLeftEmbedding r) := by
  rw [← single_eq_C_mul_T]
  exact AddMonoidAlgebra.support_coeff_single_mul f c
    (fun y ↦ by simp [hc]) r

/-- A nonzero scalar Laurent monomial does not change the number of terms. -/
theorem card_support_C_mul_T_mul (f : K[T;T⁻¹]) {c : K} (hc : c ≠ 0) (r : ℤ) :
    (C c * T r * f).coeff.support.card = f.coeff.support.card := by
  rw [support_C_mul_T_mul f hc r, Finset.card_map]

/-- In particular, multiplication by a Laurent power preserves term count. -/
theorem card_support_T_mul (f : K[T;T⁻¹]) (r : ℤ) :
    (T r * f).coeff.support.card = f.coeff.support.card := by
  simpa only [map_one, one_mul] using
    card_support_C_mul_T_mul f (one_ne_zero : (1 : K) ≠ 0) r

end Support

section LeastExponent

variable {K : Type*} [Field K]

/-- The least exponent occurring in a nonzero Laurent polynomial. -/
def leastExponent (f : K[T;T⁻¹]) (hf : f ≠ 0) : ℤ :=
  f.coeff.support.min' (by
    rw [Finsupp.support_nonempty_iff]
    simpa only [ne_eq, AddMonoidAlgebra.coeff_eq_zero] using hf)

/-- The least exponent of a product is the sum of the least exponents. -/
theorem leastExponent_mul (f g : K[T;T⁻¹]) (hf : f ≠ 0) (hg : g ≠ 0) :
    leastExponent (f * g) (mul_ne_zero hf hg) =
      leastExponent f hf + leastExponent g hg := by
  let a := leastExponent f hf
  let b := leastExponent g hg
  have hfa : a ∈ f.coeff.support := by
    exact Finset.min'_mem _ _
  have hgb : b ∈ g.coeff.support := by
    exact Finset.min'_mem _ _
  have hamin : ∀ x ∈ f.coeff.support, a ≤ x := by
    intro x hx
    exact Finset.min'_le _ x hx
  have hbmin : ∀ y ∈ g.coeff.support, b ≤ y := by
    intro y hy
    exact Finset.min'_le _ y hy
  have hunique : UniqueAdd f.coeff.support g.coeff.support a b := by
    intro x y hx hy hxy
    have hax := hamin x hx
    have hby := hbmin y hy
    omega
  have habcoeff : (f * g).coeff (a + b) = f.coeff a * g.coeff b :=
    AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hunique
  have habmem : a + b ∈ (f * g).coeff.support := by
    rw [Finsupp.mem_support_iff, habcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hfa) (Finsupp.mem_support_iff.mp hgb)
  apply le_antisymm
  · exact Finset.min'_le _ (a + b) habmem
  · apply Finset.le_min'
    intro z hz
    have hz' := AddMonoidAlgebra.support_coeff_mul_subset f g hz
    simp only [Finset.mem_add] at hz'
    obtain ⟨x, hx, y, hy, rfl⟩ := hz'
    exact add_le_add (hamin x hx) (hbmin y hy)

/-- The coefficient at the least exponent of a nonzero Laurent polynomial. -/
def leastCoeff (f : K[T;T⁻¹]) (hf : f ≠ 0) : K :=
  f.coeff (leastExponent f hf)

/-- The least coefficient is nonzero. -/
theorem leastCoeff_ne_zero (f : K[T;T⁻¹]) (hf : f ≠ 0) :
    leastCoeff f hf ≠ 0 := by
  unfold leastCoeff
  apply Finsupp.mem_support_iff.mp
  exact Finset.min'_mem _ _

/-- The coefficient at the least exponent of a product is the product of the
two least coefficients. -/
theorem leastCoeff_mul (f g : K[T;T⁻¹]) (hf : f ≠ 0) (hg : g ≠ 0) :
    leastCoeff (f * g) (mul_ne_zero hf hg) = leastCoeff f hf * leastCoeff g hg := by
  let a := leastExponent f hf
  let b := leastExponent g hg
  have hamin : ∀ x ∈ f.coeff.support, a ≤ x := by
    intro x hx
    exact Finset.min'_le _ x hx
  have hbmin : ∀ y ∈ g.coeff.support, b ≤ y := by
    intro y hy
    exact Finset.min'_le _ y hy
  have hunique : UniqueAdd f.coeff.support g.coeff.support a b := by
    intro x y hx hy hxy
    have hax := hamin x hx
    have hby := hbmin y hy
    omega
  unfold leastCoeff
  rw [leastExponent_mul f g hf hg]
  exact AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hunique

/-- The least exponent of a nonzero scalar Laurent monomial is its monomial
exponent. -/
theorem leastExponent_C_mul_T {c : K} (hc : c ≠ 0) (r : ℤ) :
    leastExponent (C c * T r)
      (mul_ne_zero ((map_ne_zero C).2 hc) (isUnit_T r).ne_zero) = r := by
  have hsupp := support_C_mul_T_mul (1 : K[T;T⁻¹]) hc r
  simp only [mul_one] at hsupp
  have hsupp' : (C c * T r).coeff.support = {r} := by
    simpa using hsupp
  unfold leastExponent
  simp only [hsupp', Finset.min'_singleton]

/-- The least coefficient of a nonzero scalar Laurent monomial is its scalar. -/
theorem leastCoeff_C_mul_T {c : K} (hc : c ≠ 0) (r : ℤ) :
    leastCoeff (C c * T r)
      (mul_ne_zero ((map_ne_zero C).2 hc) (isUnit_T r).ne_zero) = c := by
  unfold leastCoeff
  rw [leastExponent_C_mul_T hc r]
  calc
    (C c * T r).coeff r = (AddMonoidAlgebra.single r c : K[T;T⁻¹]).coeff r :=
      congrArg (fun F : K[T;T⁻¹] ↦ F.coeff r) (single_eq_C_mul_T c r).symm
    _ = c := Finsupp.single_eq_same

/-- Translating by a nonzero scalar Laurent monomial adds its exponent to the
least exponent. -/
theorem leastExponent_C_mul_T_mul (f : K[T;T⁻¹]) (hf : f ≠ 0)
    {c : K} (hc : c ≠ 0) (r : ℤ) :
    leastExponent (C c * T r * f)
      (mul_ne_zero (mul_ne_zero ((map_ne_zero C).2 hc) (isUnit_T r).ne_zero) hf) =
      r + leastExponent f hf := by
  have hmono : C c * T r ≠ (0 : K[T;T⁻¹]) :=
    mul_ne_zero ((map_ne_zero C).2 hc) (isUnit_T r).ne_zero
  calc
    leastExponent (C c * T r * f) _ =
        leastExponent (C c * T r) hmono + leastExponent f hf :=
      leastExponent_mul (C c * T r) f hmono hf
    _ = r + leastExponent f hf := by rw [leastExponent_C_mul_T hc r]

/-- Equality of nonzero Laurent polynomials preserves their least exponent. -/
theorem leastExponent_eq_of_eq {f g : K[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : f = g) : leastExponent f hf = leastExponent g hg := by
  subst g
  rfl

/-- Equality of nonzero Laurent polynomials preserves their least
coefficient. -/
theorem leastCoeff_eq_of_eq {f g : K[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : f = g) : leastCoeff f hf = leastCoeff g hg := by
  subst g
  rfl

/-- The valuation comparison used in the square-root argument: if two
squares differ by a nonzero scalar monomial of exponent `r`, their least
exponents satisfy `2ℓ(A) = r + 2ℓ(B)`. -/
theorem twice_leastExponent_eq_of_sq_eq_C_mul_T_mul_sq
    (A B : K[T;T⁻¹]) (hA : A ≠ 0) (hB : B ≠ 0)
    {c : K} (hc : c ≠ 0) (r : ℤ)
    (h : A ^ 2 = C c * T r * B ^ 2) :
    leastExponent A hA + leastExponent A hA =
      r + (leastExponent B hB + leastExponent B hB) := by
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero _ hA
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero _ hB
  have hmono : C c * T r ≠ (0 : K[T;T⁻¹]) :=
    mul_ne_zero ((map_ne_zero C).2 hc) (isUnit_T r).ne_zero
  have hrhs : C c * T r * B ^ 2 ≠ (0 : K[T;T⁻¹]) :=
    mul_ne_zero hmono hB2
  have he := leastExponent_eq_of_eq hA2 hrhs h
  calc
    leastExponent A hA + leastExponent A hA = leastExponent (A ^ 2) hA2 := by
      simpa only [pow_two] using (leastExponent_mul A A hA hA).symm
    _ = leastExponent (C c * T r * B ^ 2) hrhs := he
    _ = r + leastExponent (B ^ 2) hB2 := by
      exact leastExponent_C_mul_T_mul (B ^ 2) hB2 hc r
    _ = r + (leastExponent B hB + leastExponent B hB) := by
      congr 1
      simpa only [pow_two] using leastExponent_mul B B hB hB

end LeastExponent

section SquareRoot

variable {K : Type*} [Field K]

/-- If two nonzero Laurent-polynomial squares differ by a nonzero scalar
monomial, its exponent is even and the roots differ by a scalar monomial.

The scalar is nonzero.  This is the precise Laurent cancellation statement
used after specializing the bivariate identity in the proof of Problem 485.
-/
theorem eq_C_mul_T_mul_of_sq_eq_C_mul_T_mul_sq
    (A B : K[T;T⁻¹]) (hA : A ≠ 0) (hB : B ≠ 0)
    {c : K} (hc : c ≠ 0) (r : ℤ)
    (h : A ^ 2 = C c * T r * B ^ 2) :
    ∃ s : ℤ, ∃ u : K, r = s + s ∧ u ≠ 0 ∧ A = C u * T s * B := by
  have hval := twice_leastExponent_eq_of_sq_eq_C_mul_T_mul_sq A B hA hB hc r h
  let s : ℤ := leastExponent A hA - leastExponent B hB
  have hrs : r = s + s := by
    dsimp [s]
    omega
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero _ hA
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero _ hB
  have hmono : C c * T r ≠ (0 : K[T;T⁻¹]) :=
    mul_ne_zero ((map_ne_zero C).2 hc) (isUnit_T r).ne_zero
  have hrhs : C c * T r * B ^ 2 ≠ (0 : K[T;T⁻¹]) :=
    mul_ne_zero hmono hB2
  have hcoeff :
      leastCoeff A hA * leastCoeff A hA =
        c * (leastCoeff B hB * leastCoeff B hB) := by
    calc
      leastCoeff A hA * leastCoeff A hA = leastCoeff (A ^ 2) hA2 := by
        simpa only [pow_two] using (leastCoeff_mul A A hA hA).symm
      _ = leastCoeff (C c * T r * B ^ 2) hrhs :=
        leastCoeff_eq_of_eq hA2 hrhs h
      _ = leastCoeff (C c * T r) hmono * leastCoeff (B ^ 2) hB2 :=
        leastCoeff_mul (C c * T r) (B ^ 2) hmono hB2
      _ = c * leastCoeff (B ^ 2) hB2 := by rw [leastCoeff_C_mul_T hc r]
      _ = c * (leastCoeff B hB * leastCoeff B hB) := by
        congr 1
        simpa only [pow_two] using leastCoeff_mul B B hB hB
  let u : K := leastCoeff A hA / leastCoeff B hB
  have hu0 : u ≠ 0 := by
    exact div_ne_zero (leastCoeff_ne_zero A hA) (leastCoeff_ne_zero B hB)
  have huSq : u ^ 2 = c := by
    dsimp [u]
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 (leastCoeff_ne_zero B hB))).2
    simpa only [pow_two] using hcoeff
  let D : K[T;T⁻¹] := C u * T s * B
  have hsq : A ^ 2 = D ^ 2 := by
    rw [h]
    dsimp [D]
    rw [hrs, T_add]
    rw [← huSq, map_pow]
    ring
  rcases eq_or_eq_neg_of_sq_eq_sq A D hsq with hAD | hAD
  · exact ⟨s, u, hrs, hu0, hAD⟩
  · refine ⟨s, -u, hrs, neg_ne_zero.mpr hu0, ?_⟩
    rw [hAD]
    dsimp [D]
    simp only [map_neg]
    ring

end SquareRoot

section OrdinaryNormalization

open _root_.Polynomial

variable {K : Type*} [Field K]

private theorem toLaurent_trunc_of_nonnegative_support (F : K[T;T⁻¹])
    (hF : ∀ z ∈ F.coeff.support, 0 ≤ z) :
    Polynomial.toLaurent (trunc F) = F := by
  have hrange : (F.coeff.support : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ (n : ℤ)) := by
    intro z hz
    refine ⟨z.toNat, ?_⟩
    exact Int.toNat_of_nonneg (hF z hz)
  apply AddMonoidAlgebra.coeff_injective
  rw [Polynomial.toLaurent_apply]
  change Finsupp.mapDomain (fun n : ℕ ↦ (n : ℤ))
      (Finsupp.comapDomain (fun n : ℕ ↦ (n : ℤ)) F.coeff
        Nat.cast_injective.injOn) = F.coeff
  exact Finsupp.mapDomain_comapDomain _ Nat.cast_injective F.coeff hrange

/-- Shift a nonzero Laurent polynomial by the negative of its least exponent.
The result is the Laurent image of an ordinary polynomial, whose constant
coefficient is nonzero and whose number of terms is unchanged. -/
theorem exists_polynomial_normalization (f : K[T;T⁻¹]) (hf : f ≠ 0) :
    ∃ G : K[X],
      G.coeff 0 ≠ 0 ∧
      Polynomial.toLaurent G = T (-leastExponent f hf) * f ∧
      G.support.card = f.coeff.support.card := by
  let ell : ℤ := leastExponent f hf
  let F : K[T;T⁻¹] := T (-ell) * f
  have hF0 : F ≠ 0 := mul_ne_zero (isUnit_T (-ell)).ne_zero hf
  have hsupport : F.coeff.support =
      f.coeff.support.map (addLeftEmbedding (-ell)) := by
    dsimp [F]
    simpa only [map_one, one_mul] using
      support_C_mul_T_mul f (one_ne_zero : (1 : K) ≠ 0) (-ell)
  have hnonnegative : ∀ z ∈ F.coeff.support, 0 ≤ z := by
    intro z hz
    rw [hsupport] at hz
    obtain ⟨x, hx, hxz⟩ := Finset.mem_map.mp hz
    change -ell + x = z at hxz
    have hellx : ell ≤ x := by
      dsimp [ell]
      exact Finset.min'_le _ x hx
    omega
  let G : K[X] := trunc F
  have hto : Polynomial.toLaurent G = F := by
    exact toLaurent_trunc_of_nonnegative_support F hnonnegative
  have hleastF : leastExponent F hF0 = 0 := by
    dsimp [F]
    calc
      leastExponent (T (-ell) * f) _ =
          leastExponent (LaurentPolynomial.C (1 : K) * T (-ell) * f)
            (mul_ne_zero
              (mul_ne_zero ((_root_.map_ne_zero LaurentPolynomial.C).2 one_ne_zero)
                (isUnit_T (-ell)).ne_zero) hf) := by
              simp only [map_one, one_mul]
      _ = -ell + leastExponent f hf :=
        leastExponent_C_mul_T_mul f hf one_ne_zero (-ell)
      _ = 0 := by dsimp [ell]; omega
  have hG0 : G.coeff 0 ≠ 0 := by
    have hleastCoeff := leastCoeff_ne_zero F hF0
    unfold leastCoeff at hleastCoeff
    rw [hleastF] at hleastCoeff
    intro hzero
    apply hleastCoeff
    have hcoeff := congrArg (fun H : K[T;T⁻¹] ↦ H.coeff 0) hto
    rw [← hcoeff]
    apply Finsupp.notMem_support_iff.mp
    rw [LaurentPolynomial.support_coeff_toLaurent]
    simpa [Polynomial.mem_support_iff] using hzero
  refine ⟨G, hG0, ?_, ?_⟩
  · simpa [F, ell] using hto
  · calc
      G.support.card = (Polynomial.toLaurent G).coeff.support.card := by
        rw [LaurentPolynomial.support_coeff_toLaurent, Finset.card_map]
      _ = F.coeff.support.card := by rw [hto]
      _ = f.coeff.support.card := by
        dsimp [F]
        exact card_support_T_mul f (-ell)

end OrdinaryNormalization

section PolynomialDescent

open _root_.Polynomial

variable {K : Type*} [Field K]

/-- Laurent-support form of the divisibility hypothesis in polynomial square
descent.  It lets callers that have converted a polynomial identity to
Laurent polynomials feed the result to
`square_support_dvd_imp_support_dvd` or its composition-form corollary. -/
theorem square_support_dvd_of_toLaurent_square_support_dvd
    (A : K[X]) (q : ℕ)
    (hSq : ∀ z ∈ (Polynomial.toLaurent (A ^ 2)).coeff.support, (q : ℤ) ∣ z) :
    ∀ n ∈ (A ^ 2).support, q ∣ n := by
  intro n hn
  have hnL : (n : ℤ) ∈ (Polynomial.toLaurent (A ^ 2)).coeff.support := by
    rw [LaurentPolynomial.support_coeff_toLaurent]
    simpa using hn
  exact_mod_cast hSq (n : ℤ) hnL

end PolynomialDescent

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/SquarefreeGap.lean` -/

/-!
# The squarefree-gap lemma for Erdős problem 485

This file assembles the weighted Euler and resultant ingredients of Schinzel's
squarefree-gap argument.  A squarefree bivariate polynomial `H` whose Kronecker
specialization divides the square of its weighted Euler derivative is a unit,
provided `H` is coprime to that derivative and its `z`-degree is less than one
quarter of the Kronecker base.

The positive outer-degree case is the resultant contradiction.  When the
outer degree is zero, `H` is an inner univariate polynomial and the conclusion
is the elementary squarefree Euler-derivative lemma.  Keeping the latter case
separate is essential: a resultant of two outer constants contains no useful
degree information.
-/

section

open _root_.Polynomial
noncomputable section

variable {K : Type*} [Field K]

/-- Over a field, association in the iterated polynomial ring differs by a
nonzero scalar from the ground field.  This turns the UFD factorization API,
which naturally returns `Associated`, into the exact identity used by the
specialized-square calculation. -/
theorem exists_eq_C_C_mul_of_associated {F G : BiPolynomial K}
    (h : Associated F G) :
    ∃ c : K, c ≠ 0 ∧ F = C (C c) * G := by
  rcases h.symm with ⟨u, hu⟩
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.mp hr
  refine ⟨c, isUnit_iff_ne_zero.mp hc, ?_⟩
  rw [← hu, ← hru, ← hcr]
  ring

/-! ## Inner-degree bookkeeping for factors -/

/-- Swapping the two polynomial variables transposes bivariate coefficients. -/
theorem biCoeff_swap (F : BiPolynomial K) (a b : ℕ) :
    biCoeff (Polynomial.Bivariate.swap F) a b = biCoeff F b a := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ =>
      rw [map_add]
      change biCoeff (Polynomial.Bivariate.swap P) a b +
        biCoeff (Polynomial.Bivariate.swap Q) a b =
        biCoeff P b a + biCoeff Q b a
      rw [hP, hQ]
  | monomial i p =>
      induction p using Polynomial.induction_on' with
      | add P Q hP hQ =>
          have hm : monomial i (P + Q) = monomial i P + monomial i Q := by
            ext k
            simp [coeff_monomial]
          rw [hm, map_add]
          change biCoeff (Polynomial.Bivariate.swap (monomial i P)) a b +
            biCoeff (Polynomial.Bivariate.swap (monomial i Q)) a b =
            biCoeff (monomial i P) b a + biCoeff (monomial i Q) b a
          rw [hP, hQ]
      | monomial j c =>
          rw [Polynomial.Bivariate.swap_monomial_monomial]
          by_cases hbi : b = i
          · subst b
            by_cases haj : a = j
            · subst a
              simp [biCoeff]
            · simp [biCoeff, coeff_monomial, Ne.symm haj]
          · by_cases haj : a = j
            · subst a
              simp [biCoeff, coeff_monomial, Ne.symm hbi]
            · simp [biCoeff, coeff_monomial, Ne.symm hbi, Ne.symm haj]

/-- `maxCoeffDegree` is the ordinary outer degree after swapping the two
variables. -/
theorem maxCoeffDegree_eq_natDegree_swap (F : BiPolynomial K) :
    maxCoeffDegree F = (Polynomial.Bivariate.swap F).natDegree := by
  apply le_antisymm
  · unfold maxCoeffDegree
    apply Finset.sup_le
    intro a ha
    have hFa : F.coeff a ≠ 0 := mem_support_iff.mp ha
    have hlead : (F.coeff a).coeff (F.coeff a).natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hFa
    apply le_natDegree_of_ne_zero
    intro hz
    apply hlead
    have hs := congrArg (fun p : Polynomial K ↦ p.coeff a) hz
    rw [coeff_zero] at hs
    change biCoeff F a (F.coeff a).natDegree = 0
    rw [← biCoeff_swap F (F.coeff a).natDegree a]
    exact hs
  · by_cases hs : Polynomial.Bivariate.swap F = 0
    · rw [hs, natDegree_zero]
      exact Nat.zero_le _
    · have hlc : (Polynomial.Bivariate.swap F).coeff
          (Polynomial.Bivariate.swap F).natDegree ≠ 0 := by
        change (Polynomial.Bivariate.swap F).leadingCoeff ≠ 0
        exact leadingCoeff_ne_zero.mpr hs
      obtain ⟨a, ha⟩ := nonempty_support_iff.mpr hlc
      have ha0 : ((Polynomial.Bivariate.swap F).coeff
          (Polynomial.Bivariate.swap F).natDegree).coeff a ≠ 0 := mem_support_iff.mp ha
      have hFa : biCoeff F a (Polynomial.Bivariate.swap F).natDegree ≠ 0 := by
        rw [← biCoeff_swap F (Polynomial.Bivariate.swap F).natDegree a]
        exact ha0
      have haF : a ∈ F.support := mem_support_iff.mpr
        (fun hz ↦ hFa (by simp [biCoeff, hz]))
      exact (le_natDegree_of_ne_zero hFa).trans
        (Finset.le_sup (f := fun i ↦ (F.coeff i).natDegree) haF)

/-- A bivariate factor cannot have larger inner degree than a nonzero
multiple. -/
theorem maxCoeffDegree_le_of_dvd {H F : BiPolynomial K}
    (hHF : H ∣ F) (hF : F ≠ 0) : maxCoeffDegree H ≤ maxCoeffDegree F := by
  rw [maxCoeffDegree_eq_natDegree_swap, maxCoeffDegree_eq_natDegree_swap]
  obtain ⟨Q, hQ⟩ := hHF
  have hdvd : Polynomial.Bivariate.swap H ∣ Polynomial.Bivariate.swap F := by
    refine ⟨Polynomial.Bivariate.swap Q, ?_⟩
    rw [← map_mul, hQ]
  have hsF : Polynomial.Bivariate.swap F ≠ 0 :=
    by simpa using Polynomial.Bivariate.swap.injective.ne hF
  exact Polynomial.natDegree_le_of_dvd hdvd hsF

/-- A pointwise strict inner-exponent bound controls `maxCoeffDegree`. -/
theorem four_mul_maxCoeffDegree_lt_of_exponentPairs
    (F : BiPolynomial K) (n : ℕ) (hF : F ≠ 0)
    (hpair : ∀ ab ∈ exponentPairs F, 4 * ab.2 < n) :
    4 * maxCoeffDegree F < n := by
  have hsF : Polynomial.Bivariate.swap F ≠ 0 :=
    by simpa using Polynomial.Bivariate.swap.injective.ne hF
  have hlc : (Polynomial.Bivariate.swap F).coeff
      (Polynomial.Bivariate.swap F).natDegree ≠ 0 := by
    change (Polynomial.Bivariate.swap F).leadingCoeff ≠ 0
    exact leadingCoeff_ne_zero.mpr hsF
  obtain ⟨a, ha⟩ := nonempty_support_iff.mpr hlc
  have ha0 : ((Polynomial.Bivariate.swap F).coeff
      (Polynomial.Bivariate.swap F).natDegree).coeff a ≠ 0 := mem_support_iff.mp ha
  have hpairmem : (a, (Polynomial.Bivariate.swap F).natDegree) ∈ exponentPairs F := by
    rw [mem_exponentPairs_iff]
    rw [← biCoeff_swap F (Polynomial.Bivariate.swap F).natDegree a]
    exact ha0
  rw [maxCoeffDegree_eq_natDegree_swap]
  exact hpair _ hpairmem

/-- A maximum inner-degree bound strictly below `n` supplies `ZDegreeLT`. -/
theorem zDegreeLT_of_maxCoeffDegree_lt
    (H : BiPolynomial K) (n dZ : ℕ)
    (hHz : maxCoeffDegree H ≤ dZ) (hdZn : dZ < n) : ZDegreeLT n H := by
  intro a _ha
  exact (coeff_natDegree_le_maxCoeffDegree H a).trans hHz |>.trans_lt hdZn

/-- A nonzero coefficient with outer exponent zero excludes the outer variable
as a factor. -/
theorem outer_X_not_dvd_of_biCoeff_zero_ne {F : BiPolynomial K} {b : ℕ}
    (h : biCoeff F 0 b ≠ 0) : ¬(X : BiPolynomial K) ∣ F := by
  rintro ⟨Q, rfl⟩
  apply h
  simp [biCoeff]

/-- A nonzero coefficient with inner exponent zero excludes the inner variable
as a factor. -/
theorem inner_X_not_dvd_of_biCoeff_zero_ne {F : BiPolynomial K} {a : ℕ}
    (h : biCoeff F a 0 ≠ 0) : ¬(C X : BiPolynomial K) ∣ F := by
  rintro ⟨Q, rfl⟩
  apply h
  simp [biCoeff]

/-- Squarefreeness of an outer constant polynomial descends to its coefficient. -/
theorem squarefree_coeff_zero_of_squarefree_of_natDegree_eq_zero
    {H : BiPolynomial K} (hsq : Squarefree H) (hHy : H.natDegree = 0) :
    Squarefree (H.coeff 0) := by
  intro p hp
  apply Polynomial.isUnit_C.mp
  apply hsq (C p)
  obtain ⟨q, hq⟩ := hp
  refine ⟨C q, ?_⟩
  rw [eq_C_of_natDegree_eq_zero hHy, hq, map_mul, map_mul]

/-- If the inner variable does not divide an outer constant `H`, it does not
divide the unique inner coefficient of `H`. -/
theorem X_not_dvd_coeff_zero_of_C_X_not_dvd_of_natDegree_eq_zero
    {H : BiPolynomial K} (hX : ¬(C X : BiPolynomial K) ∣ H)
    (hHy : H.natDegree = 0) : ¬(X : Polynomial K) ∣ H.coeff 0 := by
  intro hp
  apply hX
  obtain ⟨q, hq⟩ := hp
  refine ⟨C q, ?_⟩
  rw [eq_C_of_natDegree_eq_zero hHy, hq, map_mul]

variable [CharZero K]

/-- The specialized-square identity and an exact square-times-squarefree
factorization force the specialization of `H` to divide the square of the
specialized weighted Euler derivative.

This is the multiplicity bridge in the squarefree-gap proof.  The monomial
factor `X^v` is put on the left of the cleared identity; the arbitrary-field
version of the even-multiplicity lemma then handles all irreducible factors,
including those without roots in the ground field. -/
theorem specialize_dvd_weightedEuler_sq_of_factorization
    (F A H : BiPolynomial K) (U : Polynomial K) (n v : ℕ) {c : K}
    (hc : c ≠ 0)
    (hfac : F = C (C c) * A ^ 2 * H)
    (hspec : specialize n F = U ^ 2 * X ^ v)
    (hU : U ≠ 0) :
    specialize n H ∣ (specialize n (weightedEuler n H)) ^ 2 := by
  have hfacSpec :
      specialize n F = C c * (specialize n A) ^ 2 * specialize n H := by
    rw [hfac]
    simp
  have hFspec : specialize n F ≠ 0 := by
    rw [hspec]
    exact mul_ne_zero (pow_ne_zero 2 hU) (pow_ne_zero v X_ne_zero)
  have hAspec : specialize n A ≠ 0 := by
    intro hzero
    apply hFspec
    rw [hfacSpec, hzero]
    simp
  have hHspec : specialize n H ≠ 0 := by
    intro hzero
    apply hFspec
    rw [hfacSpec, hzero]
    simp
  have hsq :
      X ^ v * U ^ 2 =
        C c * X ^ 0 * (specialize n A) ^ 2 * specialize n H := by
    calc
      X ^ v * U ^ 2 = specialize n F := by rw [hspec]; ring
      _ = C c * (specialize n A) ^ 2 * specialize n H := hfacSpec
      _ = C c * X ^ 0 * (specialize n A) ^ 2 * specialize n H := by ring
  have hdiv :=
    dvd_sq_X_mul_derivative_of_X_pow_mul_sq_eq_C_mul_X_pow_mul_sq_mul_charZero
      U (specialize n A) (specialize n H) v 0
      hU hAspec hHspec hc hsq
  rw [specialize_weightedEuler]
  exact hdiv

/-- The structural squarefree-gap theorem.

The hypotheses `hcop`, `hDy`, and `hDz` are supplied by the weighted Euler
lemmas.  The hypothesis `hdiv` is supplied by the cleared specialized-square
identity and the even-root-multiplicity lemma. -/
theorem squarefree_gap_isUnit_of_coprime_of_specialize_dvd
    (H : BiPolynomial K) (n dZ : ℕ)
    (hH : H ≠ 0)
    (hsq : Squarefree H)
    (hX : ¬(C X : BiPolynomial K) ∣ H)
    (hHz : maxCoeffDegree H ≤ dZ)
    (hDy : (weightedEuler n H).natDegree ≤ H.natDegree)
    (hDz : maxCoeffDegree (weightedEuler n H) ≤ dZ)
    (hcop : IsCoprime
      (H.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
      ((weightedEuler n H).map
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)))))
    (hdiv : specialize n H ∣ (specialize n (weightedEuler n H)) ^ 2)
    (hdeg : ZDegreeLT n H)
    (hgap : 4 * dZ < n) : IsUnit H := by
  by_cases hY : H.natDegree = 0
  · have hsq0 : Squarefree (H.coeff 0) :=
      squarefree_coeff_zero_of_squarefree_of_natDegree_eq_zero hsq hY
    have hX0 : ¬(X : Polynomial K) ∣ H.coeff 0 :=
      X_not_dvd_coeff_zero_of_C_X_not_dvd_of_natDegree_eq_zero hX hY
    have hdiv0 :
        H.coeff 0 ∣ (X * (H.coeff 0).derivative) ^ 2 := by
      have hc : H = C (H.coeff 0) := eq_C_of_natDegree_eq_zero hY
      rw [hc] at hdiv
      simpa only [weightedEuler_C, specialize_apply, eval₂_C, RingHom.id_apply] using hdiv
    have hu0 : IsUnit (H.coeff 0) :=
      squarefree_dvd_eulerSquare_isUnit (H.coeff 0) hsq0 hX0 hdiv0
    rw [eq_C_of_natDegree_eq_zero hY]
    exact Polynomial.isUnit_C.mpr hu0
  · have hYpos : 0 < H.natDegree := Nat.pos_of_ne_zero hY
    have hle : n ≤ 4 * dZ :=
      resultant_specialize_le_four_mul H (weightedEuler n H) n dZ
        hH hYpos hDy hHz hDz hcop hdiv hdeg
    omega

/-- Fully assembled squarefree-gap theorem once fraction-field coprimality is
available.  It consumes the `Associated` factorization returned by
`exists_sq_mul_squarefree_factor`, extracts its nonzero scalar, obtains Euler
divisibility from the specialized square, and supplies both Euler degree
bounds automatically. -/
theorem squarefree_gap_isUnit_of_associated_factorization
    (F A H : BiPolynomial K) (U : Polynomial K) (n v dZ : ℕ)
    (hassoc : Associated F (A ^ 2 * H))
    (hsq : Squarefree H)
    (hX : ¬(C X : BiPolynomial K) ∣ H)
    (hHz : maxCoeffDegree H ≤ dZ)
    (hcop : IsCoprime
      (H.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
      ((weightedEuler n H).map
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)))))
    (hdeg : ZDegreeLT n H)
    (hgap : 4 * dZ < n)
    (hspec : specialize n F = U ^ 2 * X ^ v)
    (hU : U ≠ 0) : IsUnit H := by
  have hH : H ≠ 0 := hsq.ne_zero
  obtain ⟨c, hc, hfac'⟩ := exists_eq_C_C_mul_of_associated hassoc
  have hfac : F = C (C c) * A ^ 2 * H := by
    rw [hfac']
    ring
  have hdiv :
      specialize n H ∣ (specialize n (weightedEuler n H)) ^ 2 :=
    specialize_dvd_weightedEuler_sq_of_factorization
      F A H U n v hc hfac hspec hU
  exact squarefree_gap_isUnit_of_coprime_of_specialize_dvd H n dZ
    hH hsq hX hHz (weightedEuler_natDegree_le n H)
    ((maxCoeffDegree_weightedEuler_le n H).trans hHz) hcop hdiv hdeg hgap

/-! ## The complete bridge from a Dirichlet deformation -/

/-- Fraction-field Euler coprimality for every squarefree factor of `F` that
misses the two coordinate axes.  This is separated as a named predicate so
the weighted-support lemma can be used without exposing its long type at each
call site. -/
def FactorsFractionCoprimeWeighted (n : ℕ) (F : BiPolynomial K) : Prop :=
  ∀ H : BiPolynomial K,
    Squarefree H → H ∣ F →
    ¬(X : BiPolynomial K) ∣ H → ¬(C X : BiPolynomial K) ∣ H →
    IsCoprime
      (H.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
      ((weightedEuler n H).map
        (algebraMap (Polynomial K) (FractionRing (Polynomial K))))

/-- A nontrivial Dirichlet deformation is a nonzero scalar times a bivariate
square, assuming the localized weighted-Euler coprimality statement.

All other hypotheses of the squarefree-gap argument are derived here from
the fields of `Deformation`: nonvanishing, avoidance of both coordinate
axes, the strict one-quarter inner-degree gap, inheritance of that degree
bound by a factor, the specialized square identity, and nonvanishing of its
one-variable square root. -/
theorem Deformation.exists_eq_scalar_mul_sq_of_factorsFractionCoprimeWeighted
    {P : K[X]} (N : PrimitiveNormalization P) (D : Deformation N)
    (hcop : FactorsFractionCoprimeWeighted (N.poly ^ 2).natDegree D.F) :
    ∃ A : BiPolynomial K, ∃ c : K, c ≠ 0 ∧ D.F = C (C c) * A ^ 2 := by
  let : StrongNormalizationMonoid (Polynomial K) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let : StrongNormalizationMonoid (BiPolynomial K) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  have hF : D.F ≠ 0 := by
    intro hzero
    apply D.coeff_y_zero_ne
    simp [hzero, biCoeff]
  have hYF : ¬(X : BiPolynomial K) ∣ D.F :=
    outer_X_not_dvd_of_biCoeff_zero_ne D.coeff_y_zero_ne
  obtain ⟨a0, ha0⟩ := D.coeff_z_zero_ne
  have hZF : ¬(C X : BiPolynomial K) ∣ D.F :=
    inner_X_not_dvd_of_biCoeff_zero_ne ha0
  have hpair : ∀ ab ∈ exponentPairs D.F,
      4 * ab.2 < (N.poly ^ 2).natDegree := by
    intro ab hab
    rw [D.exponentPairs_eq] at hab
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hab
    exact D.four_mul_zExponent_lt j
  have hgap : 4 * maxCoeffDegree D.F < (N.poly ^ 2).natDegree :=
    four_mul_maxCoeffDegree_lt_of_exponentPairs D.F _ hF hpair
  obtain ⟨A, H, hassoc, hsq, hHF, _hmult⟩ :=
    exists_sq_mul_squarefree_factor D.F hF
  have hYH : ¬(X : BiPolynomial K) ∣ H :=
    not_dvd_of_dvd_of_not_dvd hHF hYF
  have hZH : ¬(C X : BiPolynomial K) ∣ H :=
    not_dvd_of_dvd_of_not_dvd hHF hZF
  have hHmax : maxCoeffDegree H ≤ maxCoeffDegree D.F :=
    maxCoeffDegree_le_of_dvd hHF hF
  have hdZn : maxCoeffDegree D.F < (N.poly ^ 2).natDegree := by omega
  have hHdeg : ZDegreeLT (N.poly ^ 2).natDegree H :=
    zDegreeLT_of_maxCoeffDegree_lt H _ _ hHmax hdZn
  have hn : 0 < (N.poly ^ 2).natDegree := by
    rw [Polynomial.natDegree_pow]
    exact Nat.mul_pos (by omega) N.natDegree_pos
  have hspecF : specialize (N.poly ^ 2).natDegree D.F ≠ 0 :=
    specialize_ne_zero hn D.zDegreeLT hF
  have hU : N.poly.comp (X ^ D.q) ≠ 0 := by
    intro hzero
    apply hspecF
    rw [D.specialize_eq, hzero]
    simp
  have hcopH : IsCoprime
      (H.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
      ((weightedEuler (N.poly ^ 2).natDegree H).map
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)))) :=
    hcop H hsq hHF hYH hZH
  have hHunit : IsUnit H :=
    squarefree_gap_isUnit_of_associated_factorization
      D.F A H (N.poly.comp (X ^ D.q)) (N.poly ^ 2).natDegree
      (Int.toNat (-D.shift)) (maxCoeffDegree D.F)
      hassoc hsq hZH hHmax hcopH hHdeg hgap D.specialize_eq hU
  obtain ⟨c, hc, heq⟩ :=
    eq_scalar_mul_sq_of_associated_sq_mul_isUnit D.F A H hassoc hHunit
  exact ⟨A, c, hc, heq⟩

/-- Every nontrivial Dirichlet deformation is a nonzero scalar times a
bivariate square.  The pairwise-distinct-weight hypothesis needed by the
squarefree-gap argument follows from the strict inner-degree bound carried by
`Deformation`. -/
theorem Deformation.exists_eq_scalar_mul_sq
    {P : K[X]} (N : PrimitiveNormalization P) (D : Deformation N) :
    ∃ A : BiPolynomial K, ∃ c : K, c ≠ 0 ∧ D.F = C (C c) * A ^ 2 := by
  apply D.exists_eq_scalar_mul_sq_of_factorsFractionCoprimeWeighted N
  intro H hsq hHF hY hZ
  have hn : 0 < (N.poly ^ 2).natDegree := by
    rw [Polynomial.natDegree_pow]
    exact Nat.mul_pos (by omega) N.natDegree_pos
  have hF : D.F ≠ 0 := by
    intro hzero
    apply D.coeff_y_zero_ne
    simp [hzero, biCoeff]
  exact weightedEuler_isCoprime_fractionRing_of_squarefree_dvd_weightInjective
    hn hF hsq hHF hY hZ (exponentWeight_injOn hn D.zDegreeLT)

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/Specialization.lean` -/

/-!
# Generic specialization for Erdős problem 485

This file contains the finite-cardinality and generic-point ingredients used in the
specialization step of Schinzel's argument.  Bivariate polynomials use the convention of
`Erdos485.Bivariate`: the outer variable is `y`, and the variable inside the coefficients is
`z`.
-/

section

open _root_.Polynomial
open _root_.Cardinal

noncomputable section

/-- The values taken by a function on a finite set. -/
def finiteImage {α β : Type*} [DecidableEq β] (S : Finset α) (L : α → β) : Finset β :=
  S.image L

/-- An injective pair of finite-valued functions gives the elementary product bound. -/
theorem card_le_card_finiteImage_mul_card_finiteImage
    {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (L₁ : α → β) (L₂ : α → γ)
    (hinj : Set.InjOn (fun x => (L₁ x, L₂ x)) S) :
    S.card ≤ (finiteImage S L₁).card * (finiteImage S L₂).card := by
  rw [← Finset.card_product]
  calc
    S.card = (S.image fun x => (L₁ x, L₂ x)).card :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ ((S.image L₁) ×ˢ (S.image L₂)).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    _ = _ := rfl

/-- Evaluation of a bivariate polynomial at `(y,z) = (η,ζ)`. -/
def biEval {K : Type*} [CommSemiring K] (η ζ : K) : BiPolynomial K →+* K :=
  eval₂RingHom (evalRingHom ζ) η

@[simp] theorem biEval_biMonomial {K : Type*} [CommSemiring K]
    (η ζ : K) (a b : ℕ) (c : K) :
    biEval η ζ (biMonomial a b c) = c * η ^ a * ζ ^ b := by
  simp [biEval, biMonomial, mul_assoc, mul_comm, mul_left_comm]

/-- The part of `F` on which an integer-valued weight has the prescribed value. -/
def weightPiece {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) (e : ℤ) : BiPolynomial K :=
  ∑ ab ∈ (exponentPairs F).filter (fun ab => L ab = e),
    biMonomial ab.1 ab.2 (biCoeff F ab.1 ab.2)

/-- The grouped coefficient after specializing `y = η x^r`, `z = ζ x^{-p}`. -/
def groupedCoeff {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) (e : ℤ) (η ζ : K) : K :=
  ∑ ab ∈ (exponentPairs F).filter (fun ab => L ab = e),
    biCoeff F ab.1 ab.2 * η ^ ab.1 * ζ ^ ab.2

/-- Coefficient extraction, packaged as an additive homomorphism so it commutes with finite
sums without unfolding the polynomial representation. -/
def biCoeffAddHom {K : Type*} [Semiring K] (a b : ℕ) : BiPolynomial K →+ K where
  toFun F := biCoeff F a b
  map_zero' := by simp [biCoeff]
  map_add' F G := by simp [biCoeff]

theorem biEval_weightPiece {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) (e : ℤ) (η ζ : K) :
    biEval η ζ (weightPiece F L e) = groupedCoeff F L e η ζ := by
  simp [weightPiece, groupedCoeff]

/-- A weight piece belonging to a value actually attained on the support is nonzero. -/
theorem weightPiece_ne_zero {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) (e : ℤ)
    (he : e ∈ finiteImage (exponentPairs F) L) :
    weightPiece F L e ≠ 0 := by
  obtain ⟨ab, hab, hL⟩ := Finset.mem_image.mp he
  have hc : biCoeff F ab.1 ab.2 ≠ 0 := by
    simpa using (mem_exponentPairs_iff F ab.1 ab.2).mp hab
  intro hzero
  classical
  have hab' : ab ∈ (exponentPairs F).filter (fun uv => L uv = e) :=
    Finset.mem_filter.mpr ⟨hab, hL⟩
  have hcoeff : biCoeff (weightPiece F L e) ab.1 ab.2 =
      biCoeff F ab.1 ab.2 := by
    change biCoeffAddHom ab.1 ab.2
      (∑ uv ∈ (exponentPairs F).filter (fun uv => L uv = e),
        biMonomial uv.1 uv.2 (biCoeff F uv.1 uv.2)) = _
    rw [map_sum, Finset.sum_eq_single ab]
    · change biCoeff (biMonomial ab.1 ab.2 (biCoeff F ab.1 ab.2))
          ab.1 ab.2 = biCoeff F ab.1 ab.2
      simp
    · intro uv huv huvne
      have hpair : uv.1 ≠ ab.1 ∨ uv.2 ≠ ab.2 := by
        by_contra h
        push Not at h
        exact huvne (Prod.ext h.1 h.2)
      rcases hpair with hfirst | hsecond
      · change biCoeff (biMonomial uv.1 uv.2 (biCoeff F uv.1 uv.2))
            ab.1 ab.2 = 0
        simp [Ne.symm hfirst]
      · by_cases hfirst : uv.1 = ab.1
        · change biCoeff (biMonomial uv.1 uv.2 (biCoeff F uv.1 uv.2))
              ab.1 ab.2 = 0
          simp [hfirst, Ne.symm hsecond]
        · change biCoeff (biMonomial uv.1 uv.2 (biCoeff F uv.1 uv.2))
              ab.1 ab.2 = 0
          simp [Ne.symm hfirst]
    · exact fun h => (h hab').elim
  apply hc
  rw [← hcoeff, hzero]
  rfl

/-- A nonzero univariate polynomial over an infinite field has a nonzero value at a nonzero
argument. -/
theorem exists_nonzero_eval {K : Type*} [Field K] [Infinite K]
    (P : Polynomial K) (hP : P ≠ 0) : ∃ x : K, x ≠ 0 ∧ P.eval x ≠ 0 := by
  have hXP : X * P ≠ 0 := mul_ne_zero X_ne_zero hP
  have hcard : (X * P).natDegree < #K :=
    Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K)
  obtain ⟨x, hx⟩ := (X * P).exists_eval_ne_zero_of_natDegree_lt_card hXP hcard
  rw [eval_mul, eval_X] at hx
  exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩

/-- A nonzero bivariate polynomial over an infinite field has a nonzero value on the torus. -/
theorem exists_biEval_ne_zero {K : Type*} [Field K] [Infinite K]
    (F : BiPolynomial K) (hF : F ≠ 0) :
    ∃ η ζ : K, η ≠ 0 ∧ ζ ≠ 0 ∧ biEval η ζ F ≠ 0 := by
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF
  obtain ⟨ζ, hζ, hlcζ⟩ := exists_nonzero_eval F.leadingCoeff hlc
  let Fζ : Polynomial K := F.map (evalRingHom ζ)
  have hFζ : Fζ ≠ 0 := by
    intro h
    have hc := congrArg (fun P : Polynomial K => P.coeff F.natDegree) h
    apply hlcζ
    simpa [Fζ] using hc
  obtain ⟨η, hη, hηF⟩ := exists_nonzero_eval Fζ hFζ
  refine ⟨η, ζ, hη, hζ, ?_⟩
  simpa [biEval, Fζ, eval₂_eq_eval_map] using hηF

/-- The product of all nonempty weight pieces. -/
def weightProduct {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) : BiPolynomial K :=
  ∏ e ∈ finiteImage (exponentPairs F) L, weightPiece F L e

/-- Generic torus specialization: every grouped coefficient indexed by a value attained by
`L` survives simultaneously. -/
theorem exists_torus_groupedCoeff_ne_zero {K : Type*} [Field K] [Infinite K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) :
    ∃ η ζ : K, η ≠ 0 ∧ ζ ≠ 0 ∧
      ∀ e ∈ finiteImage (exponentPairs F) L, groupedCoeff F L e η ζ ≠ 0 := by
  have hprod : weightProduct F L ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    exact weightPiece_ne_zero F L e he
  obtain ⟨η, ζ, hη, hζ, hval⟩ := exists_biEval_ne_zero (weightProduct F L) hprod
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro e he hzero
  apply hval
  simp only [weightProduct, map_prod, biEval_weightPiece]
  apply Finset.prod_eq_zero he
  exact hzero

/-- Laurent specialization grouped by an arbitrary integer-valued linear form.  It is modeled
as a finitely supported coefficient function on `ℤ`, avoiding any dependence on a Laurent
polynomial library. -/
def laurentSpecialize {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) (η ζ : K) : ℤ →₀ K :=
  ∑ ab ∈ exponentPairs F,
    Finsupp.single (L ab) (biCoeff F ab.1 ab.2 * η ^ ab.1 * ζ ^ ab.2)

@[simp] theorem laurentSpecialize_apply {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) (η ζ : K) (e : ℤ) :
    laurentSpecialize F L η ζ e = groupedCoeff F L e η ζ := by
  classical
  unfold laurentSpecialize groupedCoeff
  change (Finsupp.applyAddHom e)
      (∑ ab ∈ exponentPairs F,
        Finsupp.single (L ab) (biCoeff F ab.1 ab.2 * η ^ ab.1 * ζ ^ ab.2)) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]
  rw [Finset.sum_filter]

/-- If all grouped coefficients survive, the Laurent specialization has exactly one support
point for every value of the weight on the original support. -/
theorem laurentSpecialize_support_eq {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) (η ζ : K)
    (hgroup : ∀ e ∈ finiteImage (exponentPairs F) L,
      groupedCoeff F L e η ζ ≠ 0) :
    (laurentSpecialize F L η ζ).support = finiteImage (exponentPairs F) L := by
  ext e
  rw [Finsupp.mem_support_iff, laurentSpecialize_apply]
  constructor
  · intro hne
    by_contra he
    apply hne
    simp only [groupedCoeff]
    apply Finset.sum_eq_zero
    intro ab hab
    have hL : L ab ≠ e := by
      intro h
      apply he
      exact Finset.mem_image.mpr ⟨ab, (Finset.mem_filter.mp hab).1, h⟩
    exact (hL (Finset.mem_filter.mp hab).2).elim
  · exact hgroup e

/-- Cardinal form of `laurentSpecialize_support_eq`. -/
theorem laurentSpecialize_card_support {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) (η ζ : K)
    (hgroup : ∀ e ∈ finiteImage (exponentPairs F) L,
      groupedCoeff F L e η ζ ≠ 0) :
    (laurentSpecialize F L η ζ).support.card =
      (finiteImage (exponentPairs F) L).card := by
  rw [laurentSpecialize_support_eq F L η ζ hgroup]

/-- Bundled generic specialization theorem: the chosen torus point produces a Laurent
specialization with exactly as many terms as there are values of the weight on the bivariate
support. -/
theorem exists_torus_laurent_card_support {K : Type*} [Field K] [Infinite K]
    (F : BiPolynomial K) (L : ℕ × ℕ → ℤ) :
    ∃ η ζ : K, η ≠ 0 ∧ ζ ≠ 0 ∧
      (laurentSpecialize F L η ζ).support.card =
        (finiteImage (exponentPairs F) L).card := by
  obtain ⟨η, ζ, hη, hζ, hgroup⟩ := exists_torus_groupedCoeff_ne_zero F L
  exact ⟨η, ζ, hη, hζ, laurentSpecialize_card_support F L η ζ hgroup⟩

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/RecursiveSpecialization.lean` -/

/-!
# The recursive specialization in Schinzel's argument

This file implements the passage from a scalar bivariate square produced by
the deformation to a one-variable polynomial whose square has fewer terms.
The bivariate convention is the one from `Bivariate`: the outer variable is
`y` and the coefficient variable is `z`.
-/

section

open _root_.Polynomial LaurentPolynomial
noncomputable section

/-- The integral weight induced by `y = η x^r`, `z = ζ x^{-p}`. -/
def specializationWeight (r : ℤ) (p : ℕ) (ab : ℕ × ℕ) : ℤ :=
  (ab.1 : ℤ) * r - (ab.2 : ℤ) * p

/-- Laurent evaluation at `y = η T^r`, `z = ζ T^{-p}`. -/
def biLaurentEval {K : Type*} [CommSemiring K]
    (r : ℤ) (p : ℕ) (η ζ : K) : BiPolynomial K →+* K[T;T⁻¹] :=
  eval₂RingHom
    (eval₂RingHom LaurentPolynomial.C
      (LaurentPolynomial.C ζ * T (-(p : ℤ))))
    (LaurentPolynomial.C η * T r)

@[simp] theorem biLaurentEval_biMonomial {K : Type*} [CommSemiring K]
    (r : ℤ) (p a b : ℕ) (η ζ c : K) :
    biLaurentEval r p η ζ (biMonomial a b c) =
      LaurentPolynomial.C (c * η ^ a * ζ ^ b) *
        T (specializationWeight r p (a, b)) := by
  change (monomial a (monomial b c)).eval₂
    (eval₂RingHom LaurentPolynomial.C
      (LaurentPolynomial.C ζ * T (-(p : ℤ))))
    (LaurentPolynomial.C η * T r) = _
  rw [eval₂_monomial]
  simp only [coe_eval₂RingHom, eval₂_monomial]
  rw [mul_pow, mul_pow, T_pow, T_pow]
  simp only [map_mul, specializationWeight]
  calc
    _ = LaurentPolynomial.C c * LaurentPolynomial.C ζ ^ b *
        LaurentPolynomial.C η ^ a *
        (T ((b : ℤ) * -(p : ℤ)) * T ((a : ℤ) * r)) := by ring
    _ = LaurentPolynomial.C c * LaurentPolynomial.C ζ ^ b *
        LaurentPolynomial.C η ^ a *
        T ((b : ℤ) * -(p : ℤ) + (a : ℤ) * r) := by rw [T_add]
    _ = _ := by
      congr 1
      · simp only [← map_pow]
        ring
      · congr 1
        ring

/-- Expansion of a bivariate polynomial over its exponent-pair support. -/
theorem eq_sum_exponentPairs_biMonomial {K : Type*} [Semiring K]
    (F : BiPolynomial K) :
    F = ∑ ab ∈ exponentPairs F,
      biMonomial ab.1 ab.2 (biCoeff F ab.1 ab.2) := by
  classical
  apply Polynomial.ext
  intro a
  apply Polynomial.ext
  intro b
  simp only [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (a, b)]
  · simp [biMonomial, biCoeff]
  · intro uv huv huvne
    by_cases h1 : a = uv.1
    · by_cases h2 : b = uv.2
      · exact False.elim (huvne (Prod.ext h1.symm h2.symm))
      · simp [biMonomial, biCoeff, coeff_monomial, h1, Ne.symm h2]
    · simp [biMonomial, biCoeff, coeff_monomial, Ne.symm h1]
  · intro hab
    have hz : biCoeff F a b = 0 := by
      simpa [mem_exponentPairs_iff] using hab
    simpa [biMonomial, biCoeff] using hz

/-- The ring-hom Laurent evaluation agrees coefficientwise with the grouped
finite-support specialization used by `Specialization.lean`. -/
theorem biLaurentEval_coeff_eq_laurentSpecialize {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (r : ℤ) (p : ℕ) (η ζ : K) :
    (biLaurentEval r p η ζ F).coeff =
      laurentSpecialize F (specializationWeight r p) η ζ := by
  classical
  apply Finsupp.ext
  intro e
  calc
    (biLaurentEval r p η ζ F).coeff e =
        (biLaurentEval r p η ζ
          (∑ ab ∈ exponentPairs F,
            biMonomial ab.1 ab.2 (biCoeff F ab.1 ab.2))).coeff e := by
              rw [← eq_sum_exponentPairs_biMonomial F]
    _ = ∑ ab ∈ exponentPairs F,
          if specializationWeight r p ab = e then
            biCoeff F ab.1 ab.2 * η ^ ab.1 * ζ ^ ab.2 else 0 := by
          simp only [map_sum, AddMonoidAlgebra.coeff_sum,
            biLaurentEval_biMonomial, ← single_eq_C_mul_T,
            AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
            Finsupp.single_apply]
    _ = laurentSpecialize F (specializationWeight r p) η ζ e := by
          rw [laurentSpecialize_apply]
          unfold groupedCoeff
          rw [Finset.sum_filter]

/-- Laurent evaluation has no support outside the image of the exponent-pair
support under the specialization weight. -/
theorem support_biLaurentEval_subset {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (r : ℤ) (p : ℕ) (η ζ : K) :
    (biLaurentEval r p η ζ F).coeff.support ⊆
      finiteImage (exponentPairs F) (specializationWeight r p) := by
  rw [biLaurentEval_coeff_eq_laurentSpecialize]
  intro e he
  rw [Finsupp.mem_support_iff, laurentSpecialize_apply] at he
  by_contra himage
  apply he
  unfold groupedCoeff
  apply Finset.sum_eq_zero
  intro ab hab
  have hne : specializationWeight r p ab ≠ e := by
    intro h
    apply himage
    exact Finset.mem_image.mpr ⟨ab, (Finset.mem_filter.mp hab).1, h⟩
  exact (hne (Finset.mem_filter.mp hab).2).elim

/-- Arbitrary Kronecker specialization cannot create more support points than
the bivariate polynomial has monomials. -/
theorem card_support_specialize_le_exponentPairs {K : Type*} [CommSemiring K]
    (F : BiPolynomial K) (n : ℕ) :
    (specialize n F).support.card ≤ (exponentPairs F).card := by
  classical
  have hEq : specialize n F =
      ∑ ab ∈ exponentPairs F,
        specialize n (biMonomial ab.1 ab.2 (biCoeff F ab.1 ab.2)) := by
    calc
      specialize n F = specialize n
          (∑ ab ∈ exponentPairs F,
            biMonomial ab.1 ab.2 (biCoeff F ab.1 ab.2)) := by
              rw [← eq_sum_exponentPairs_biMonomial F]
      _ = _ := map_sum _ _ _
  calc
    (specialize n F).support.card =
        (∑ ab ∈ exponentPairs F,
          specialize n (biMonomial ab.1 ab.2 (biCoeff F ab.1 ab.2))).support.card :=
      congrArg (fun Q : K[X] ↦ Q.support.card) hEq
    _
        ≤ ((exponentPairs F).image (exponentWeight n)).card := by
          apply Finset.card_le_card
          intro e he
          rw [mem_support_iff] at he
          simp only [Polynomial.finsetSum_coeff] at he
          obtain ⟨ab, hab, habne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
          refine Finset.mem_image.mpr ⟨ab, hab, ?_⟩
          rw [specialize_biMonomial, coeff_monomial] at habne
          simpa [exponentWeight] using (ite_ne_right_iff.mp habne).1
    _ ≤ (exponentPairs F).card := Finset.card_image_le

/-- In the shifted deformation, `zExponent j` is exactly the nonnegative
integer represented by `residual j - shift`. -/
theorem Deformation.zExponent_cast {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {N : PrimitiveNormalization P} (D : Deformation N)
    (j : Fin (N.poly ^ 2).support.card) :
    (D.zExponent j : ℤ) = D.residual j - D.shift := by
  rw [D.zExponent_eq, Int.toNat_of_nonneg]
  exact sub_nonneg.mpr (D.shift_le j)

/-- All deformation monomials have one fixed residue modulo `q` after the
specialization attached to an index `k`. -/
theorem Deformation.specializationWeight_eq {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {N : PrimitiveNormalization P} (D : Deformation N)
    (k j : Fin (N.poly ^ 2).support.card) :
    specializationWeight (D.residual k) (D.p k) (D.p j, D.zExponent j) =
      (D.q : ℤ) * ((D.p j : ℤ) * N.sqExponent k -
        (N.sqExponent j : ℤ) * D.p k) + D.shift * D.p k := by
  unfold specializationWeight
  rw [D.zExponent_cast, D.residual_eq k, D.residual_eq j]
  ring

/-- The first deformation term and the term indexed by `k` collide under
the specialization attached to `k`. -/
theorem Deformation.weight_first_eq_self {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {N : PrimitiveNormalization P} (D : Deformation N)
    (k : Fin (N.poly ^ 2).support.card) :
    specializationWeight (D.residual k) (D.p k)
        (D.p N.firstSqIndex, D.zExponent N.firstSqIndex) =
      specializationWeight (D.residual k) (D.p k)
        (D.p k, D.zExponent k) := by
  rw [D.specializationWeight_eq, D.specializationWeight_eq]
  simp only [N.sqExponent_zero, D.p_zero, Nat.cast_zero, zero_mul]
  ring

/-- A nonzero residual together with the final residual gives two independent
integer linear forms on exponent pairs. -/
theorem Deformation.weight_pair_injective {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {N : PrimitiveNormalization P} (D : Deformation N)
    (i : Fin (N.poly ^ 2).support.card) (hi : D.residual i ≠ 0) :
    Function.Injective (fun ab : ℕ × ℕ ↦
      (specializationWeight (D.residual i) (D.p i) ab,
       specializationWeight (D.residual N.lastSqIndex) (D.p N.lastSqIndex) ab)) := by
  intro ab cd h
  have hlast := congrArg Prod.snd h
  have hq : (D.q : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt D.q_pos)
  have hbmul : (ab.2 : ℤ) * D.q = (cd.2 : ℤ) * D.q := by
    simpa [specializationWeight, D.residual_last, D.p_last] using hlast
  have hbI : (ab.2 : ℤ) = cd.2 := mul_right_cancel₀ hq hbmul
  have hb : ab.2 = cd.2 := Int.ofNat_inj.mp hbI
  have hfirst := congrArg Prod.fst h
  have himul : (ab.1 : ℤ) * D.residual i =
      (cd.1 : ℤ) * D.residual i := by
    simpa [specializationWeight, hb] using hfirst
  have haI : (ab.1 : ℤ) = cd.1 := mul_right_cancel₀ hi himul
  exact Prod.ext (Int.ofNat_inj.mp haI) hb

/-- The bivariate square root has at least as many monomials as the original
normalized polynomial.  This is the Laurent square-root comparison of §9. -/
theorem support_le_exponentPairs_of_deformation_scalar_square
    {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {N : PrimitiveNormalization P} (D : Deformation N)
    (c : K) (hc : c ≠ 0) (F₀ : BiPolynomial K)
    (hsquare : D.F = Polynomial.C (Polynomial.C c) * F₀ ^ 2) :
    N.poly.support.card ≤ (exponentPairs F₀).card := by
  let A : K[X] := N.poly.comp (X ^ D.q)
  let B : K[X] := specialize (N.poly ^ 2).natDegree F₀
  have hAcard : A.support.card = N.poly.support.card := by
    exact card_support_comp_X_pow N.poly D.q_pos
  have hA : A ≠ 0 := by
    intro h
    have : A.support.card = 0 := by simp [h]
    rw [hAcard] at this
    have htwo := N.two_le_support
    omega
  have hEq : A ^ 2 * X ^ Int.toNat (-D.shift) = Polynomial.C c * B ^ 2 := by
    calc
      A ^ 2 * X ^ Int.toNat (-D.shift) =
          specialize (N.poly ^ 2).natDegree D.F := D.specialize_eq.symm
      _ = specialize (N.poly ^ 2).natDegree
          (Polynomial.C (Polynomial.C c) * F₀ ^ 2) := by rw [hsquare]
      _ = Polynomial.C c * B ^ 2 := by simp [B]
  have hB : B ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at hEq
    exact mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ X_ne_zero) hEq
  have hmapEq := congrArg Polynomial.toLaurent hEq
  have hmapEq' : Polynomial.toLaurent A ^ 2 *
      T (Int.toNat (-D.shift) : ℤ) =
      LaurentPolynomial.C c * Polynomial.toLaurent B ^ 2 := by
    calc
      Polynomial.toLaurent A ^ 2 * T (Int.toNat (-D.shift) : ℤ) =
          Polynomial.toLaurent (A ^ 2 * X ^ Int.toNat (-D.shift)) := by
            rw [map_mul, map_pow, Polynomial.toLaurent_X_pow]
      _ = Polynomial.toLaurent (Polynomial.C c * B ^ 2) := hmapEq
      _ = LaurentPolynomial.C c * Polynomial.toLaurent B ^ 2 := by
            rw [map_mul, Polynomial.toLaurent_C, map_pow]
  have hLaurent : Polynomial.toLaurent B ^ 2 =
      LaurentPolynomial.C c⁻¹ * T (Int.toNat (-D.shift) : ℤ) *
        Polynomial.toLaurent A ^ 2 := by
    calc
      Polynomial.toLaurent B ^ 2 =
          LaurentPolynomial.C c⁻¹ *
            (LaurentPolynomial.C c * Polynomial.toLaurent B ^ 2) := by
              rw [← mul_assoc, ← map_mul]
              simp [hc]
      _ = LaurentPolynomial.C c⁻¹ *
          (Polynomial.toLaurent A ^ 2 *
            T (Int.toNat (-D.shift) : ℤ)) := by
              exact congrArg
                (fun Q : K[T;T⁻¹] ↦ LaurentPolynomial.C c⁻¹ * Q) hmapEq'.symm
      _ = _ := by ring
  have hAL : Polynomial.toLaurent A ≠ 0 :=
    Polynomial.toLaurent_ne_zero.mpr hA
  have hBL : Polynomial.toLaurent B ≠ 0 :=
    Polynomial.toLaurent_ne_zero.mpr hB
  obtain ⟨s, u, -, hu, hroot⟩ :=
    eq_C_mul_T_mul_of_sq_eq_C_mul_T_mul_sq
      (Polynomial.toLaurent B) (Polynomial.toLaurent A) hBL hAL
      (inv_ne_zero hc) (Int.toNat (-D.shift) : ℤ) hLaurent
  have hBcard : B.support.card = A.support.card := by
    calc
      B.support.card = (Polynomial.toLaurent B).coeff.support.card := by
        rw [LaurentPolynomial.support_coeff_toLaurent, Finset.card_map]
      _ = (LaurentPolynomial.C u * T s * Polynomial.toLaurent A).coeff.support.card := by
        rw [hroot]
      _ = (Polynomial.toLaurent A).coeff.support.card :=
        card_support_C_mul_T_mul (Polynomial.toLaurent A) hu s
      _ = A.support.card := by
        rw [LaurentPolynomial.support_coeff_toLaurent, Finset.card_map]
  calc
    N.poly.support.card = B.support.card := by rw [hBcard, hAcard]
    _ ≤ (exponentPairs F₀).card :=
      card_support_specialize_le_exponentPairs F₀ (N.poly ^ 2).natDegree

/-- Schinzel's recursive alternative after the squarefree-gap argument has
shown that the deformation polynomial is a scalar square. -/
theorem deformation_recursive_step_of_scalar_square
    {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {N : PrimitiveNormalization P} (D : Deformation N)
    (c : K) (hc : c ≠ 0) (F₀ : BiPolynomial K)
    (hsquare : D.F = Polynomial.C (Polynomial.C c) * F₀ ^ 2) :
    ∃ G : K[X],
      2 ≤ G.support.card ∧
      (G ^ 2).support.card < (N.poly ^ 2).support.card ∧
      N.poly.support.card ≤ G.support.card ^ 2 := by
  classical
  let t := (N.poly ^ 2).support.card
  let first := N.firstSqIndex
  let last := N.lastSqIndex
  obtain ⟨i, hi⟩ := D.some_residual_ne
  let L (k : Fin t) : ℕ × ℕ → ℤ :=
    specializationWeight (D.residual k) (D.p k)
  have hindependent : Function.Injective (fun ab : ℕ × ℕ ↦ (L i ab, L last ab)) := by
    simpa [L, t, last] using D.weight_pair_injective i hi
  let T₀ := (exponentPairs F₀).card
  let Ti := (finiteImage (exponentPairs F₀) (L i)).card
  let Tl := (finiteImage (exponentPairs F₀) (L last)).card
  have hproduct : T₀ ≤ Ti * Tl := by
    exact card_le_card_finiteImage_mul_card_finiteImage
      (exponentPairs F₀) (L i) (L last) hindependent.injOn
  obtain ⟨k, hk, hTk⟩ : ∃ k : Fin t,
      (k = i ∨ k = last) ∧
      T₀ ≤ (finiteImage (exponentPairs F₀) (L k)).card ^ 2 := by
    by_cases hil : Ti ≤ Tl
    · refine ⟨last, Or.inr rfl, ?_⟩
      dsimp [Ti, Tl] at hil
      dsimp [T₀, Tl]
      rw [pow_two]
      exact hproduct.trans (Nat.mul_le_mul hil le_rfl)
    · have hli : Tl ≤ Ti := Nat.le_of_lt (Nat.lt_of_not_ge hil)
      refine ⟨i, Or.inl rfl, ?_⟩
      dsimp [Ti, Tl] at hli
      dsimp [T₀, Ti]
      rw [pow_two]
      exact hproduct.trans (Nat.mul_le_mul le_rfl hli)
  have hkfirst : k ≠ first := by
    rcases hk with rfl | rfl
    · intro hif
      apply hi
      rw [hif]
      exact D.residual_zero
    · intro hlf
      have hcard := N.three_le_sq_support
      have hv := congrArg Fin.val hlf
      dsimp [last, first, PrimitiveNormalization.lastSqIndex,
        PrimitiveNormalization.firstSqIndex, t] at hv
      omega
  have hrootSupport : N.poly.support.card ≤ T₀ := by
    exact support_le_exponentPairs_of_deformation_scalar_square D c hc F₀ hsquare
  obtain ⟨η, ζ, hη, hζ, hgeneric⟩ :=
    exists_torus_laurent_card_support F₀ (L k)
  let A : K[T;T⁻¹] := biLaurentEval (D.residual k) (D.p k) η ζ F₀
  have hAcard : A.coeff.support.card =
      (finiteImage (exponentPairs F₀) (L k)).card := by
    calc
      A.coeff.support.card =
          (laurentSpecialize F₀
            (specializationWeight (D.residual k) (D.p k)) η ζ).support.card := by
            rw [biLaurentEval_coeff_eq_laurentSpecialize]
      _ = (finiteImage (exponentPairs F₀) (L k)).card := by
            simpa [L] using hgeneric
  have hA : A ≠ 0 := by
    intro hzero
    have hzcard : A.coeff.support.card = 0 := by simp [hzero]
    have hNtwo := N.two_le_support
    have hTk' := hTk
    rw [← hAcard, hzcard] at hTk'
    omega
  let W : Fin t → ℤ := fun j ↦ L k (D.p j, D.zExponent j)
  let S : K[T;T⁻¹] := biLaurentEval (D.residual k) (D.p k) η ζ D.F
  have hSsubset : S.coeff.support ⊆ Finset.univ.image W := by
    intro e he
    have he' := support_biLaurentEval_subset D.F (D.residual k) (D.p k) η ζ he
    dsimp [finiteImage] at he'
    rw [D.exponentPairs_eq] at he'
    obtain ⟨ab, hab, habW⟩ := Finset.mem_image.mp he'
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hab
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    simpa [W, L, ← hj] using habW
  have hcollision : W first = W k := by
    dsimp [W, L, first]
    exact D.weight_first_eq_self k
  have himage_lt : (Finset.univ.image W).card < t := by
    have hle : (Finset.univ.image W).card ≤ t := by
      simpa [t] using (Finset.card_image_le :
        (Finset.univ.image W).card ≤ Finset.univ.card)
    have hne : (Finset.univ.image W).card ≠ t := by
      intro heq
      have hinj : Set.InjOn W (Finset.univ : Finset (Fin t)) := by
        apply Finset.card_image_iff.mp
        simpa [t] using heq
      exact hkfirst (hinj (Finset.mem_univ first) (Finset.mem_univ k) hcollision).symm
    omega
  have hSeval : S = LaurentPolynomial.C c * A ^ 2 := by
    calc
      S = biLaurentEval (D.residual k) (D.p k) η ζ
          (Polynomial.C (Polynomial.C c) * F₀ ^ 2) := by rw [← hsquare]
      _ = LaurentPolynomial.C c * A ^ 2 := by
        rw [map_mul, map_pow]
        have hconst :
            biLaurentEval (D.residual k) (D.p k) η ζ
              (Polynomial.C (Polynomial.C c)) = LaurentPolynomial.C c := by
          simp [biLaurentEval]
        rw [hconst]
  have hSsupport : S.coeff.support = (A ^ 2).coeff.support := by
    rw [hSeval]
    have htranslate := support_C_mul_T_mul (A ^ 2) hc 0
    have htranslate' : (LaurentPolynomial.C c * A ^ 2).coeff.support =
        (A ^ 2).coeff.support.map (addLeftEmbedding 0) := by
      simpa only [T_zero, mul_one] using htranslate
    rw [htranslate']
    ext e
    simp [addLeftEmbedding]
  have hAsq_lt : (A ^ 2).coeff.support.card < t := by
    rw [← hSsupport]
    exact (Finset.card_le_card hSsubset).trans_lt himage_lt
  have hcongr : ∀ e ∈ (A ^ 2).coeff.support,
      ∀ e' ∈ (A ^ 2).coeff.support, (D.q : ℤ) ∣ e - e' := by
    intro e he e' he'
    have heS : e ∈ S.coeff.support := by simpa [hSsupport] using he
    have heS' : e' ∈ S.coeff.support := by simpa [hSsupport] using he'
    obtain ⟨j, -, hje⟩ := Finset.mem_image.mp (hSsubset heS)
    obtain ⟨j', -, hje'⟩ := Finset.mem_image.mp (hSsubset heS')
    refine ⟨
      ((D.p j : ℤ) * N.sqExponent k - (N.sqExponent j : ℤ) * D.p k) -
      ((D.p j' : ℤ) * N.sqExponent k - (N.sqExponent j' : ℤ) * D.p k), ?_⟩
    have hjformula := D.specializationWeight_eq k j
    have hjformula' := D.specializationWeight_eq k j'
    dsimp [W, L] at hje hje'
    rw [← hje, ← hje', hjformula, hjformula']
    ring
  obtain ⟨G, hGzero, hGto, hGcard⟩ := exists_polynomial_normalization A hA
  let ell : ℤ := leastExponent A hA
  have hleastSq : leastExponent (A ^ 2) (pow_ne_zero _ hA) = ell + ell := by
    simpa [ell, pow_two] using leastExponent_mul A A hA hA
  have hleastMem : ell + ell ∈ (A ^ 2).coeff.support := by
    rw [← hleastSq]
    exact Finset.min'_mem _ _
  have hGsqTo : Polynomial.toLaurent (G ^ 2) =
      T (-(ell + ell)) * A ^ 2 := by
    rw [map_pow, hGto]
    dsimp [ell]
    rw [pow_two]
    calc
      (T (-leastExponent A hA) * A) * (T (-leastExponent A hA) * A) =
          (T (-leastExponent A hA) * T (-leastExponent A hA)) * (A * A) := by ring
      _ = T (-(leastExponent A hA + leastExponent A hA)) * A ^ 2 := by
          rw [pow_two]
          rw [← T_add]
          apply congrArg (fun z : ℤ ↦ T z * (A * A))
          ring
  have hGsqDivL : ∀ z ∈ (Polynomial.toLaurent (G ^ 2)).coeff.support,
      (D.q : ℤ) ∣ z := by
    intro z hz
    have htrans : (T (-(ell + ell)) * A ^ 2).coeff.support =
        (A ^ 2).coeff.support.map (addLeftEmbedding (-(ell + ell))) := by
      simpa only [map_one, one_mul] using
        support_C_mul_T_mul (A ^ 2) (one_ne_zero : (1 : K) ≠ 0) (-(ell + ell))
    rw [hGsqTo, htrans] at hz
    obtain ⟨e, he, hez⟩ := Finset.mem_map.mp hz
    have hd := hcongr e he (ell + ell) hleastMem
    change -(ell + ell) + e = z at hez
    rw [← hez]
    simpa [sub_eq_add_neg, add_comm] using hd
  have hGsqDiv : ∀ n ∈ (G ^ 2).support, D.q ∣ n :=
    square_support_dvd_of_toLaurent_square_support_dvd G D.q hGsqDivL
  obtain ⟨G₀, hGcomp⟩ :=
    exists_eq_comp_X_pow_of_square_support_dvd G D.q hGzero D.q_pos hGsqDiv
  have hGcardA : G.support.card = A.coeff.support.card := hGcard
  have hG₀card : G₀.support.card = G.support.card := by
    have hccomp := card_support_comp_X_pow G₀ D.q_pos
    rw [← hGcomp] at hccomp
    exact hccomp.symm
  have hGsqCardA : (G ^ 2).support.card = (A ^ 2).coeff.support.card := by
    calc
      (G ^ 2).support.card =
          (Polynomial.toLaurent (G ^ 2)).coeff.support.card := by
            rw [LaurentPolynomial.support_coeff_toLaurent, Finset.card_map]
      _ = (T (-(ell + ell)) * A ^ 2).coeff.support.card := by rw [hGsqTo]
      _ = (A ^ 2).coeff.support.card := card_support_T_mul (A ^ 2) (-(ell + ell))
  have hG₀sqCard : (G₀ ^ 2).support.card = (G ^ 2).support.card := by
    have hpowcomp : G ^ 2 = (G₀ ^ 2).comp (X ^ D.q) := by
      rw [hGcomp]
      simp [pow_two, Polynomial.mul_comp]
    have hccomp := card_support_comp_X_pow (G₀ ^ 2) D.q_pos
    rw [← hpowcomp] at hccomp
    exact hccomp.symm
  refine ⟨G₀, ?_, ?_, ?_⟩
  · have hNtwo := N.two_le_support
    have hbound : N.poly.support.card ≤ G₀.support.card ^ 2 := by
      calc
        N.poly.support.card ≤ T₀ := hrootSupport
        _ ≤ (finiteImage (exponentPairs F₀) (L k)).card ^ 2 := hTk
        _ = G₀.support.card ^ 2 := by rw [hG₀card, hGcardA, hAcard]
    nlinarith [sq_nonneg (G₀.support.card : ℤ)]
  · rw [hG₀sqCard, hGsqCardA]
    exact hAsq_lt
  · calc
      N.poly.support.card ≤ T₀ := hrootSupport
      _ ≤ (finiteImage (exponentPairs F₀) (L k)).card ^ 2 := hTk
      _ = G₀.support.card ^ 2 := by rw [hG₀card, hGcardA, hAcard]

end

end

/-! ### Upstream module `ErdosProblems/Erdos485/Schinzel.lean` -/

/-!
# Schinzel's support bound: induction wrapper

This file contains the natural-number induction which turns Schinzel's
algebraic reduction into the explicit support estimate used for Erdős
Problem 485.  Keeping this part separate is useful: all analytic and
polynomial-algebra input is concentrated in `SchinzelReduction`, while the
argument below only uses the two numerical estimates from `Arithmetic`.
-/

section

open _root_.Polynomial

noncomputable section

/-- A polynomial with at least two terms has a square with at least three
terms.  This is the form of Hajós' lemma used to split the induction into its
trinomial base case and the range `t ≥ 4`. -/
theorem three_le_square_termCount (P : ℚ[X]) (hP : 2 ≤ termCount P) :
    3 ≤ termCount (P ^ 2) := by
  exact three_le_sq_support_card hP

/-- The normalized-trinomial base case required by the induction. -/
def TrinomialSquareProperty : Prop :=
  ∀ P : ℚ[X], 2 ≤ termCount P → termCount (P ^ 2) = 3 → termCount P = 2

/-- Normalized form of the trinomial-square base case. -/
def PrimitiveTrinomialProperty : Prop :=
  ∀ {P : ℚ[X]} (N : PrimitiveNormalization P),
    2 ≤ N.poly.support.card →
    (N.poly ^ 2).support.card = 3 →
    N.poly.support.card = 2

/-- Schinzel's normalized trinomial base case. -/
theorem primitiveTrinomialProperty : PrimitiveTrinomialProperty := by
  intro P N hN hthree
  exact primitive_trinomial_support_card_eq_two N hN hthree

/-- The output of the deformation and generic-specialization argument in the
non-base range. -/
def SchinzelInductionStep : Prop :=
  ∀ P : ℚ[X], 2 ≤ termCount P → 4 ≤ termCount (P ^ 2) →
    termCount P ≤ 1 + 8 ^ (termCount (P ^ 2) - 2) / 2 ∨
      ∃ G : ℚ[X],
        2 ≤ termCount G ∧
        termCount (G ^ 2) < termCount (P ^ 2) ∧
        termCount P ≤ termCount G ^ 2

/-- Normalized form of the non-base algebraic step. -/
def PrimitiveSchinzelInductionStep : Prop :=
  ∀ {P : ℚ[X]} (N : PrimitiveNormalization P),
    2 ≤ N.poly.support.card →
    4 ≤ (N.poly ^ 2).support.card →
    N.poly.support.card ≤ 1 + 8 ^ ((N.poly ^ 2).support.card - 2) / 2 ∨
      ∃ G : ℚ[X],
        2 ≤ termCount G ∧
        termCount (G ^ 2) < (N.poly ^ 2).support.card ∧
        N.poly.support.card ≤ termCount G ^ 2

/-- The single remaining output expected from the squarefree-gap and generic
specialization part of the proof. -/
def DeformationRecursiveProperty : Prop :=
  ∀ {P : ℚ[X]} {N : PrimitiveNormalization P},
    Deformation N →
      ∃ G : ℚ[X],
        2 ≤ G.support.card ∧
        (G ^ 2).support.card < (N.poly ^ 2).support.card ∧
        N.poly.support.card ≤ G.support.card ^ 2

/-- Unconditional recursive output of Schinzel's deformation and generic
specialization. -/
theorem deformationRecursiveProperty : DeformationRecursiveProperty := by
  intro P N D
  obtain ⟨F₀, c, hc, hsquare⟩ := Deformation.exists_eq_scalar_mul_sq N D
  exact deformation_recursive_step_of_scalar_square D c hc F₀ hsquare

/-- The complete Dirichlet alternative turns a recursive-specialization
theorem into the normalized induction step. -/
theorem primitiveSchinzelInductionStep_of_deformation
    (hrecursive : DeformationRecursiveProperty) :
    PrimitiveSchinzelInductionStep := by
  intro P N _hN ht
  rcases primitiveNormalization_deformation N ht with hsmall | hD
  · exact Or.inl hsmall
  · obtain ⟨D⟩ := hD
    rcases hrecursive D with ⟨G, hG, hG2, hNG⟩
    exact Or.inr ⟨G, hG, hG2, hNG⟩

/-- Primitive normalization transports the normalized trinomial result back
to the original polynomial. -/
theorem trinomialSquareProperty_of_primitive
    (hbase : PrimitiveTrinomialProperty) : TrinomialSquareProperty := by
  intro P hP hP2
  obtain ⟨N⟩ := exists_primitiveNormalization P hP
  have hN : 2 ≤ N.poly.support.card := by
    rw [N.card_support_eq]
    exact hP
  have hN2 : (N.poly ^ 2).support.card = 3 := by
    rw [N.card_sq_support_eq]
    exact hP2
  rw [termCount, ← N.card_support_eq]
  exact hbase N hN hN2

/-- Primitive normalization transports the normalized non-base step back to
the original polynomial. -/
theorem schinzelInductionStep_of_primitive
    (hstep : PrimitiveSchinzelInductionStep) : SchinzelInductionStep := by
  intro P hP hP2
  obtain ⟨N⟩ := exists_primitiveNormalization P hP
  have hN : 2 ≤ N.poly.support.card := by
    rw [N.card_support_eq]
    exact hP
  have hN2 : 4 ≤ (N.poly ^ 2).support.card := by
    rw [N.card_sq_support_eq]
    exact hP2
  rcases hstep N hN hN2 with hsmall | ⟨G, hG, hG2, hNG⟩
  · left
    simpa only [termCount, N.card_support_eq, N.card_sq_support_eq] using hsmall
  · right
    refine ⟨G, hG, ?_, ?_⟩
    · simpa only [termCount, N.card_sq_support_eq] using hG2
    · simpa only [termCount, N.card_support_eq] using hNG

/-- The exact output needed from Schinzel's algebraic reduction.

For a polynomial `P` with at least two terms, put `t = terms(P²)`.  Either
`t = 3` and `P` is a binomial, or `t ≥ 4` and one of the following holds:

* the elementary all-zero estimate already bounds `terms(P)`; or
* a new polynomial `G` has at least two terms, its square has strictly fewer
  than `t` terms, and `terms(P) ≤ terms(G)²`.

The latter alternative is precisely the result of the generic Laurent
specialization in Schinzel's proof. -/
def SchinzelReduction : Prop :=
  ∀ P : ℚ[X], 2 ≤ termCount P →
    let t := termCount (P ^ 2)
    (t = 3 ∧ termCount P = 2) ∨
      (4 ≤ t ∧
        (termCount P ≤ 1 + 8 ^ (t - 2) / 2 ∨
          ∃ G : ℚ[X],
            2 ≤ termCount G ∧
            termCount (G ^ 2) < t ∧
            termCount P ≤ termCount G ^ 2))

/-- Assemble the exact reduction property from the trinomial base case and
the non-base algebraic step. -/
theorem schinzelReduction_of_base_step
    (hbase : TrinomialSquareProperty) (hstep : SchinzelInductionStep) :
    SchinzelReduction := by
  intro P hP
  let t := termCount (P ^ 2)
  have ht3 : 3 ≤ t := three_le_square_termCount P hP
  by_cases ht : t = 3
  · exact Or.inl ⟨ht, hbase P hP ht⟩
  · have ht4 : 4 ≤ t := by omega
    exact Or.inr ⟨ht4, hstep P hP ht4⟩

/-- The entire induction step, conditional only on the algebraic reduction.

This theorem is intentionally independent of the implementation details of
the normalization, resultant, and specialization arguments. -/
theorem schinzel_support_bound_of_reduction
    (hred : SchinzelReduction) (P : ℚ[X]) (hP : 2 ≤ termCount P) :
    termCount P ≤ B (termCount (P ^ 2)) := by
  generalize ht : termCount (P ^ 2) = t
  induction t using Nat.strong_induction_on generalizing P with
  | h t ih =>
      have hreduce := hred P hP
      simp only [ht] at hreduce
      rcases hreduce with hbase | ⟨ht4, hsmall | hrecursive⟩
      · rcases hbase with ⟨rfl, hterms⟩
        simp [hterms]
      · exact hsmall.trans (all_zero_estimate ht4)
      · obtain ⟨G, hG, hGt, hPG⟩ := hrecursive
        have hGB : termCount G ≤ B (termCount (G ^ 2)) :=
          ih (termCount (G ^ 2)) hGt G hG rfl
        have hGt_pred : termCount (G ^ 2) ≤ t - 1 := by omega
        have hGBpred : termCount G ≤ B (t - 1) :=
          hGB.trans (B_mono hGt_pred)
        have hsq : termCount G ^ 2 ≤ B (t - 1) ^ 2 :=
          Nat.pow_le_pow_left hGBpred 2
        exact (hPG.trans hsq).trans (Nat.le_of_lt (B_pred_sq_lt ht4))

/-- Coarse subtraction-free form of Schinzel's estimate. -/
theorem schinzel_coarse_bound_of_reduction
    (hred : SchinzelReduction) (P : ℚ[X]) (hP : 2 ≤ termCount P) :
    termCount P ≤ 1 + 32 ^ (2 ^ termCount (P ^ 2)) :=
  (schinzel_support_bound_of_reduction hred P hP).trans
    (B_le_coarse (termCount (P ^ 2)))

/-- Conditional end-to-end resolution, useful as the final integration
check for the algebraic reduction. -/
theorem erdos_485_of_reduction (hred : SchinzelReduction) :
    Filter.Tendsto f Filter.atTop Filter.atTop :=
  tendsto_f_atTop_of_uniform_bound (schinzel_coarse_bound_of_reduction hred)

/-! ## Unconditional Schinzel bound and resolution of Problem 485 -/

/-- The normalized non-base induction step, with all deformation,
squarefree-gap, and specialization inputs discharged. -/
theorem primitiveSchinzelInductionStep : PrimitiveSchinzelInductionStep :=
  primitiveSchinzelInductionStep_of_deformation deformationRecursiveProperty

/-- Schinzel's complete algebraic reduction for rational polynomials. -/
theorem schinzel_reduction : SchinzelReduction :=
  schinzelReduction_of_base_step
    (trinomialSquareProperty_of_primitive primitiveTrinomialProperty)
    (schinzelInductionStep_of_primitive primitiveSchinzelInductionStep)

/-- The final limit theorem, packaged for the top-level Problem 485 file. -/
theorem erdos_485_from_schinzel : Filter.Tendsto f Filter.atTop Filter.atTop :=
  erdos_485_of_reduction schinzel_reduction

end

end

/-! ### Upstream module `ErdosProblems/Erdos485.lean` -/

/-!
# Erdős Problem 485

For a rational polynomial `P`, `termCount P` is the cardinality of its
coefficient support.  The function `f k` is the attained minimum of
`termCount (P ^ 2)` over all rational polynomials having exactly `k` nonzero
terms.  Schinzel's support estimate, proved in the imported development,
implies that this minimum tends to infinity.

The quantitative theorem `schinzel_support_bound` formalizes the square case
of Schinzel's 1987 estimate.  The theorem below is the affirmative resolution
of the question asked in Problem 485.
-/

section

open _root_.Filter

/-- Erdős Problem 485: the minimum number of terms in the square of a
rational polynomial with exactly `k` nonzero terms tends to infinity as
`k → ∞`. -/
theorem erdos_485 : Tendsto f atTop atTop :=
  erdos_485_from_schinzel

end

#print axioms erdos_485
-- 'Erdos485.erdos_485' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos485
