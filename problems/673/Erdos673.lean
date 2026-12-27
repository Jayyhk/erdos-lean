import Mathlib

namespace Erdos673

/-
# Erdős Problem 673

Let $1=d_1<\cdots <d_{\tau(n)}=n$ be the divisors of $n$ and
\[G(n) = \sum_{1\leq i<\tau(n)}\frac{d_i}{d_{i+1}}.\]
Is it true that $G(n)\to \infty$ for almost all $n$? Can one prove an asymptotic formula for
$\sum_{n\leq X}G(n)$?

The answer to the first question is **yes**, and the sum has leading term $X \log X$: `erdos_673`
shows that $G(n) \to \infty$ on a set of natural density one, that $\sum_{n \leq X} G(n) \sim X \log
X$, and hence that the average of $G(n)$ tends to infinity.

Formalised in `plby/lean-proofs` (`src/latest/ErdosProblems/Erdos673.lean`), with Codex and GPT-5.6
Sol as formal authors; the 12 modules forming its import closure are flattened here in dependency
order, with the upstream trust-base print lines and trailing `alias` removed. No mathematical
content is changed.

Declarations that `erdos_673` does not depend on have been removed.
-/
/-! ### Upstream module `ErdosProblems/Erdos448/HalberstamLean.lean` -/

/-!
A fully proved finite Euler-product layer toward the Halberstam--Richert
mean-value estimate used by Erdős--Tenenbaum.  The theorem proved here is the
Rankin/Euler-product bound with exact constant `1`.  Its missing factor
`1 / log x` is precisely the genuinely sieve-theoretic part of the classical
Halberstam--Richert lemma.
-/

namespace HalberstamScratch

/-- Divide an arithmetic weight by its argument.  The value at zero is `0`. -/
private noncomputable def recipWeight (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  h n / (n : ℝ)

/-- Exact local Euler-factor estimate implied by the prime-power hypothesis. -/
theorem prime_power_local_mass
    (h : ℕ → ℝ) (p : ℕ) (lambda1 lambda2 : ℝ)
    (hp : Nat.Prime p)
    (hh_nonneg : ∀ n, 0 ≤ h n)
    (hh_one : h 1 = 1)
    (hlambda1 : 0 ≤ lambda1)
    (hlambda2 : 0 ≤ lambda2)
    (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ j : ℕ,
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j) :
    Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖) ∧
      (∑' j : ℕ, ‖recipWeight h (p ^ j)‖) ≤
        1 + lambda1 / ((p : ℝ) - lambda2) := by
  let r : ℝ := lambda2 / (p : ℝ)
  let c : ℝ := lambda1 / (p : ℝ)
  have hpReal : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpTwo : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr_nonneg : 0 ≤ r := div_nonneg hlambda2 hpReal.le
  have hr_lt : r < 1 := by
    dsimp [r]
    exact (div_lt_one hpReal).2 (hlambda2_lt.trans_le hpTwo)
  have hc_nonneg : 0 ≤ c := div_nonneg hlambda1 hpReal.le
  have hbound : ∀ j : ℕ,
      ‖recipWeight h (p ^ (j + 1))‖ ≤ c * r ^ j := by
    intro j
    have hdenom_nonneg : 0 ≤ (((p ^ (j + 1) : ℕ) : ℝ)) := by positivity
    calc
      ‖recipWeight h (p ^ (j + 1))‖
          = h (p ^ (j + 1)) / ((p ^ (j + 1) : ℕ) : ℝ) := by
              rw [recipWeight, Real.norm_eq_abs, abs_of_nonneg]
              exact div_nonneg (hh_nonneg _) hdenom_nonneg
      _ ≤ (lambda1 * lambda2 ^ j) /
            ((p ^ (j + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hpow j) hdenom_nonneg
      _ = c * r ^ j := by
          rw [Nat.cast_pow, pow_succ]
          dsimp [c, r]
          have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpReal
          rw [div_pow]
          field_simp [hpNe]
  have hgeom : Summable (fun j : ℕ => r ^ j) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  have hmajor : Summable (fun j : ℕ => c * r ^ j) := hgeom.mul_left c
  have htail : Summable (fun j : ℕ => ‖recipWeight h (p ^ (j + 1))‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hbound hmajor
  have hseries : Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖) := by
    apply (summable_nat_add_iff 1).mp
    simpa [Nat.add_comm] using htail
  refine ⟨hseries, ?_⟩
  rw [hseries.tsum_eq_zero_add]
  have hzero : ‖recipWeight h (p ^ 0)‖ = 1 := by
    simp [recipWeight, hh_one]
  rw [hzero]
  have htail_le :
      (∑' j : ℕ, ‖recipWeight h (p ^ (j + 1))‖) ≤
        ∑' j : ℕ, c * r ^ j :=
    htail.tsum_le_tsum hbound hmajor
  have hmajor_sum : (∑' j : ℕ, c * r ^ j) = c * (1 - r)⁻¹ :=
    ((hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left c).tsum_eq
  calc
    1 + ∑' j : ℕ, ‖recipWeight h (p ^ (j + 1))‖
        ≤ 1 + ∑' j : ℕ, c * r ^ j := by linarith
    _ = 1 + c * (1 - r)⁻¹ := by rw [hmajor_sum]
    _ = 1 + lambda1 / ((p : ℝ) - lambda2) := by
      dsimp [c, r]
      have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpReal
      have hdiffPos : 0 < (p : ℝ) - lambda2 :=
        sub_pos.mpr (hlambda2_lt.trans_le hpTwo)
      field_simp [hpNe, ne_of_gt hdiffPos]

/-- Explicit constant in the linear prime-power mass estimate, using the
indexing `h(p^(j+1)) ≤ lambda1 * lambda2^j`. -/
noncomputable def explicitMassConstant (lambda1 lambda2 : ℝ) : ℝ :=
  lambda1 *
    (Real.log 4 +
      8 * lambda2 * Real.log 2 / (1 - lambda2 / 2) ^ 2)

lemma explicitMassConstant_nonneg {lambda1 lambda2 : ℝ}
    (h1 : 0 ≤ lambda1) (h2 : 0 ≤ lambda2) :
    0 ≤ explicitMassConstant lambda1 lambda2 := by
  unfold explicitMassConstant
  positivity

private lemma recipWeight_one {h : ℕ → ℝ} (h1 : h 1 = 1) :
    recipWeight h 1 = 1 := by
  simp [recipWeight, h1]

private lemma recipWeight_mul {h : ℕ → ℝ} (h0 : h 0 = 0)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    {m n : ℕ} (hmn : m.Coprime n) :
    recipWeight h (m * n) = recipWeight h m * recipWeight h n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using hmn
    subst n
    simp [recipWeight, h0]
  by_cases hn : n = 0
  · subst n
    have hm1 : m = 1 := by simpa [Nat.coprime_comm] using hmn
    subst m
    simp [recipWeight, h0]
  simp only [recipWeight, hmul hmn, Nat.cast_mul]
  field_simp [hm, hn]

private lemma nat_Icc_mem_smoothNumbers {x n : ℕ}
    (hn : n ∈ Finset.Icc 1 x) : n ∈ (x + 1).smoothNumbers := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
  rw [Nat.mem_smoothNumbers]
  refine ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn1), ?_⟩
  intro p hp
  exact (Nat.le_of_mem_primeFactorsList hp).trans_lt (Nat.lt_succ_of_le hnx)

/-- The reciprocal partial sum is bounded by its finite Euler product. -/
theorem reciprocal_sum_le_euler_product
    (h : ℕ → ℝ)
    (h0 : h 0 = 0)
    (h1 : h 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hnonneg : ∀ n, 0 ≤ h n)
    (hloc : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖))
    (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, h n / (n : ℝ)) ≤
      ∏ p ∈ (x + 1).primesBelow,
        ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
  let f : ℕ → ℝ := recipWeight h
  have hf1 : f 1 = 1 := recipWeight_one h1
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    exact recipWeight_mul h0 hmul hmn
  have hEuler :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      hf1 hfmul hloc (x + 1)
  let e : {n // n ∈ Finset.Icc 1 x} ↪ (x + 1).smoothNumbers :=
    { toFun := fun n => ⟨n, nat_Icc_mem_smoothNumbers n.property⟩
      inj' := by
        intro a b hab
        apply Subtype.ext
        exact congrArg (fun z : (x + 1).smoothNumbers => (z : ℕ)) hab }
  let s : Finset ((x + 1).smoothNumbers) := (Finset.Icc 1 x).attach.map e
  have hs_sum :
      (∑ n ∈ Finset.Icc 1 x, f n) = ∑ n ∈ s, f n := by
    calc
      (∑ n ∈ Finset.Icc 1 x, f n) =
          ∑ n ∈ (Finset.Icc 1 x).attach, f n :=
        (Finset.sum_attach (Finset.Icc 1 x) f).symm
      _ = ∑ n ∈ s, f n := by
        change (∑ n ∈ (Finset.Icc 1 x).attach, f n) =
          ∑ n ∈ (Finset.Icc 1 x).attach.map e, f n
        rw [Finset.sum_map]
        rfl
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n
    exact div_nonneg (hnonneg n) (Nat.cast_nonneg n)
  calc
    (∑ n ∈ Finset.Icc 1 x, h n / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 x, f n := by rfl
    _ = ∑ n ∈ s, f n := hs_sum
    _ ≤ ∑' n : (x + 1).smoothNumbers, f n :=
      hEuler.1.of_norm.sum_le_tsum s (fun n _ => hf_nonneg n)
    _ = ∏ p ∈ (x + 1).primesBelow,
        ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
      rw [hEuler.2.tsum_eq]
      rfl

/-- The ordinary partial sum of a nonnegative arithmetic weight. -/
def partialSum (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, h n

/-- The reciprocal-weighted partial sum. -/
noncomputable def reciprocalPartialSum (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, h n / (n : ℝ)

/-- The logarithmically weighted partial sum. -/
noncomputable def logPartialSum (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, h n * Real.log (n : ℝ)

/--
The exact final summation step in the Halberstam--Richert proof.  A uniform
bound

`sum h(n) log n ≤ K N sum h(n)/n`

implies the crucial `N / log N` saving, with completely explicit constant
`K + 1`.  The extra `1` comes from bounding `log (N/n)` by `N/n`.
-/
theorem mean_le_of_log_moment
    (h : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ h n) (K : ℝ) (N : ℕ)
    (hN : 2 ≤ N)
    (hlog : logPartialSum h N ≤
      K * (N : ℝ) * reciprocalPartialSum h N) :
    partialSum h N ≤
      (K + 1) * (N : ℝ) / Real.log (N : ℝ) *
        reciprocalPartialSum h N := by
  have hNpos : 0 < (N : ℝ) := by positivity
  have hlogNpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast hN)
  have hrecip_nonneg : 0 ≤ reciprocalPartialSum h N := by
    unfold reciprocalPartialSum
    exact Finset.sum_nonneg fun n hn =>
      div_nonneg (hnonneg n) (Nat.cast_nonneg n)
  have hcomplement :
      (∑ n ∈ Finset.Icc 1 N,
          h n * (Real.log (N : ℝ) - Real.log (n : ℝ))) ≤
        (N : ℝ) * reciprocalPartialSum h N := by
    unfold reciprocalPartialSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro n hn
    have hnpos_nat : 0 < n :=
      lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnpos_nat
    have hratio_nonneg : 0 ≤ (N : ℝ) / (n : ℝ) :=
      div_nonneg hNpos.le hnpos.le
    have hlog_div :
        Real.log (N : ℝ) - Real.log (n : ℝ) =
          Real.log ((N : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hNpos.ne' hnpos.ne']
    calc
      h n * (Real.log (N : ℝ) - Real.log (n : ℝ))
          = h n * Real.log ((N : ℝ) / (n : ℝ)) := by rw [hlog_div]
      _ ≤ h n * ((N : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_self hratio_nonneg) (hnonneg n)
      _ = (N : ℝ) * (h n / (n : ℝ)) := by ring
  have hidentity :
      partialSum h N * Real.log (N : ℝ) =
        (∑ n ∈ Finset.Icc 1 N,
          h n * (Real.log (N : ℝ) - Real.log (n : ℝ))) +
          logPartialSum h N := by
    unfold partialSum logPartialSum
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have hweighted :
      partialSum h N * Real.log (N : ℝ) ≤
        (K + 1) * (N : ℝ) * reciprocalPartialSum h N := by
    rw [hidentity]
    calc
      (∑ n ∈ Finset.Icc 1 N,
          h n * (Real.log (N : ℝ) - Real.log (n : ℝ))) +
          logPartialSum h N
          ≤ (N : ℝ) * reciprocalPartialSum h N +
              K * (N : ℝ) * reciprocalPartialSum h N :=
        add_le_add hcomplement hlog
      _ = (K + 1) * (N : ℝ) * reciprocalPartialSum h N := by ring
  rw [show
    (K + 1) * (N : ℝ) / Real.log (N : ℝ) * reciprocalPartialSum h N =
      ((K + 1) * (N : ℝ) * reciprocalPartialSum h N) /
        Real.log (N : ℝ) by ring]
  exact (le_div_iff₀ hlogNpos).2 hweighted

/--
The prime-power-mass-to-log-moment step, stated independently of the concrete
encoding of prime powers.  In the Halberstam--Richert proof, `W Q` is
`sum_{p^ν ≤ Q} h(p^ν) log(p^ν)`.  Unique factorization gives `hconv`, and the
Chebyshev/geometric calculation gives `hW`.  This lemma performs the remaining
finite summation with exact constant `K`.
-/
theorem log_moment_of_mass_convolution
    (h : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ h n)
    (W : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (hconv : logPartialSum h N ≤
      ∑ m ∈ Finset.Icc 1 N, h m * W (N / m))
    (hW : ∀ Q : ℕ, W Q ≤ K * (Q : ℝ)) :
    logPartialSum h N ≤
      K * (N : ℝ) * reciprocalPartialSum h N := by
  calc
    logPartialSum h N
        ≤ ∑ m ∈ Finset.Icc 1 N, h m * W (N / m) := hconv
    _ ≤ ∑ m ∈ Finset.Icc 1 N, h m * (K * ((N / m : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro m hm
      exact mul_le_mul_of_nonneg_left (hW (N / m)) (hnonneg m)
    _ ≤ ∑ m ∈ Finset.Icc 1 N,
        K * (N : ℝ) * (h m / (m : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hmpos_nat : 0 < m :=
        lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hm).1
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast hmpos_nat
      have hcastdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        Nat.cast_div_le
      calc
        h m * (K * ((N / m : ℕ) : ℝ))
            ≤ h m * (K * ((N : ℝ) / (m : ℝ))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcastdiv hK) (hnonneg m)
        _ = K * (N : ℝ) * (h m / (m : ℝ)) := by ring
    _ = K * (N : ℝ) * reciprocalPartialSum h N := by
      unfold reciprocalPartialSum
      rw [Finset.mul_sum]

/--
Consumer-shaped explicit Halberstam--Richert theorem, reduced to the
logarithmic-moment estimate.  Once the standard prime-power mass calculation
provides `hlog`, the constant is exactly `K + 1` and the Euler product is the
one used in Erdős--Tenenbaum Lemma 1.
-/
theorem halberstam_richert_of_log_moment
    (h : ℕ → ℝ)
    (h0 : h 0 = 0)
    (h1 : h 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hnonneg : ∀ n, 0 ≤ h n)
    (hloc : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖))
    (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 2 ≤ N)
    (hlog : logPartialSum h N ≤
      K * (N : ℝ) * reciprocalPartialSum h N) :
    partialSum h N ≤
      (K + 1) * (N : ℝ) / Real.log (N : ℝ) *
        ∏ p ∈ (N + 1).primesBelow,
          ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
  have hmean := mean_le_of_log_moment h hnonneg K N hN hlog
  have heuler : reciprocalPartialSum h N ≤
      ∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
    simpa [reciprocalPartialSum] using
      reciprocal_sum_le_euler_product h h0 h1 hmul hnonneg hloc N
  have hfactor_nonneg :
      0 ≤ (K + 1) * (N : ℝ) / Real.log (N : ℝ) := by
    exact div_nonneg
      (mul_nonneg (by linarith) (Nat.cast_nonneg N))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  exact hmean.trans (mul_le_mul_of_nonneg_left heuler hfactor_nonneg)

/--
Fully assembled explicit mean-value bound from the two concrete obligations
that remain in a prime-power implementation: the convolution inequality and
the linear prime-power mass bound.
-/
theorem halberstam_richert_of_mass_convolution
    (h : ℕ → ℝ)
    (h0 : h 0 = 0)
    (h1 : h 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hnonneg : ∀ n, 0 ≤ h n)
    (hloc : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖recipWeight h (p ^ j)‖))
    (W : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 2 ≤ N)
    (hconv : logPartialSum h N ≤
      ∑ m ∈ Finset.Icc 1 N, h m * W (N / m))
    (hW : ∀ Q : ℕ, W Q ≤ K * (Q : ℝ)) :
    partialSum h N ≤
      (K + 1) * (N : ℝ) / Real.log (N : ℝ) *
        ∏ p ∈ (N + 1).primesBelow,
          ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
  apply halberstam_richert_of_log_moment h h0 h1 hmul hnonneg hloc K hK N hN
  exact log_moment_of_mass_convolution h hnonneg W K hK N hconv hW

end HalberstamScratch

/-! ### Upstream module `ErdosProblems/Erdos448/PrimePowerConvolution448.lean` -/

namespace PrimePowerConvolution448

noncomputable def logPartialSum (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, h n * Real.log (n : ℝ)

noncomputable def primePowerMass (h : ℕ → ℝ) (Q : ℕ) : ℝ :=
  ∑ p ∈ (Q + 1).primesBelow,
    ∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
      h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ)

lemma log_eq_sum_primeFactors (n : ℕ) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors,
        Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  simp only [Finsupp.sum, Nat.support_factorization]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_pow, Real.log_pow]

lemma weighted_log_eq_sum_primeFactors
    (h : ℕ → ℝ)
    (hmul : ∀ {a b : ℕ}, a.Coprime b → h (a * b) = h a * h b)
    {n : ℕ} (hn : n ≠ 0) :
    h n * Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors,
        h (ordCompl[p] n) *
          (h (ordProj[p] n) * Real.log ((ordProj[p] n : ℕ) : ℝ)) := by
  rw [log_eq_sum_primeFactors, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hcop : (ordProj[p] n).Coprime (ordCompl[p] n) :=
    (Nat.coprime_ordCompl hp hn).pow_left _
  have hdecomp : ordProj[p] n * ordCompl[p] n = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  calc
    h n * Real.log ((ordProj[p] n : ℕ) : ℝ) =
        h (ordProj[p] n * ordCompl[p] n) *
          Real.log ((ordProj[p] n : ℕ) : ℝ) := by rw [hdecomp]
    _ = (h (ordProj[p] n) * h (ordCompl[p] n)) *
          Real.log ((ordProj[p] n : ℕ) : ℝ) := by rw [hmul hcop]
    _ = h (ordCompl[p] n) *
          (h (ordProj[p] n) * Real.log ((ordProj[p] n : ℕ) : ℝ)) := by ring

private abbrev SourceIndex := Sigma fun _ : ℕ => ℕ
private abbrev TargetIndex := Sigma fun _ : ℕ => Sigma fun _ : ℕ => ℕ

private def sourceSet (N : ℕ) : Finset SourceIndex :=
  (Finset.Icc 1 N).sigma fun n => n.primeFactors

private def targetSet (N : ℕ) : Finset TargetIndex :=
  (Finset.Icc 1 N).sigma fun m =>
    ((N / m + 1).primesBelow).sigma fun p =>
      Finset.Icc 1 (Nat.log p (N / m))

private noncomputable def sourceWeight (h : ℕ → ℝ) (a : SourceIndex) : ℝ :=
  h (ordCompl[a.2] a.1) *
    (h (ordProj[a.2] a.1) * Real.log ((ordProj[a.2] a.1 : ℕ) : ℝ))

private noncomputable def targetWeight (h : ℕ → ℝ) (a : TargetIndex) : ℝ :=
  h a.1 * (h (a.2.1 ^ a.2.2) * Real.log ((a.2.1 ^ a.2.2 : ℕ) : ℝ))

private def sourceToTarget (a : SourceIndex) : TargetIndex :=
  ⟨ordCompl[a.2] a.1, ⟨a.2, a.1.factorization a.2⟩⟩

lemma sourceToTarget_injective_on (N : ℕ) :
    Set.InjOn sourceToTarget ↑(sourceSet N) := by
  intro a ha b hb hab
  rcases a with ⟨n, p⟩
  rcases b with ⟨n', p'⟩
  have hn : n = n' := by
    calc
      n = (sourceToTarget ⟨n, p⟩).2.1 ^ (sourceToTarget ⟨n, p⟩).2.2 *
          (sourceToTarget ⟨n, p⟩).1 :=
        (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      _ = (sourceToTarget ⟨n', p'⟩).2.1 ^ (sourceToTarget ⟨n', p'⟩).2.2 *
          (sourceToTarget ⟨n', p'⟩).1 := congrArg
            (fun z : TargetIndex => z.2.1 ^ z.2.2 * z.1) hab
      _ = n' := Nat.ordProj_mul_ordCompl_eq_self n' p'
  have hp : p = p' := congrArg (fun z : TargetIndex => z.2.1) hab
  subst n'
  subst p'
  rfl

lemma sourceToTarget_mem_targetSet {N : ℕ} {a : SourceIndex}
    (ha : a ∈ sourceSet N) : sourceToTarget a ∈ targetSet N := by
  rcases a with ⟨n, p⟩
  simp only [sourceSet, Finset.mem_sigma] at ha
  rcases ha with ⟨hnIcc, hp_mem⟩
  rcases Finset.mem_Icc.mp hnIcc with ⟨hn_one, hnN⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn_one)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp_mem).2.1
  have hnu : 0 < n.factorization p :=
    hp.factorization_pos_of_dvd hn0 hp_dvd
  have hmpos : 0 < ordCompl[p] n := Nat.ordCompl_pos p hn0
  have hmN : ordCompl[p] n ≤ N :=
    (Nat.div_le_self n (ordProj[p] n)).trans hnN
  have hpow_mul : p ^ n.factorization p * ordCompl[p] n ≤ N := by
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact hnN
  have hpowQ : p ^ n.factorization p ≤ N / ordCompl[p] n := by
    rw [Nat.le_div_iff_mul_le hmpos]
    simpa [Nat.mul_comm] using hpow_mul
  have hpQ : p < N / ordCompl[p] n + 1 :=
    Nat.lt_succ_of_le ((Nat.le_self_pow hnu.ne' p).trans hpowQ)
  have hp_below : p ∈ (N / ordCompl[p] n + 1).primesBelow := by
    simpa [Nat.mem_primesBelow] using ⟨Nat.le_of_lt_succ hpQ, hp⟩
  have hnu_log : n.factorization p ≤ Nat.log p (N / ordCompl[p] n) :=
    Nat.le_log_of_pow_le hp.one_lt hpowQ
  simp only [sourceToTarget, targetSet, Finset.mem_sigma]
  exact ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hmpos.ne', hmN⟩,
    hp_below, Finset.mem_Icc.mpr ⟨hnu, hnu_log⟩⟩

lemma sourceWeight_eq_targetWeight_sourceToTarget
    (h : ℕ → ℝ) (a : SourceIndex) :
    sourceWeight h a = targetWeight h (sourceToTarget a) := by
  rfl

lemma targetWeight_nonneg
    (h : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ h n)
    {N : ℕ} {a : TargetIndex} (ha : a ∈ targetSet N) :
    0 ≤ targetWeight h a := by
  rcases a with ⟨m, ⟨p, nu⟩⟩
  simp only [targetSet, Finset.mem_sigma] at ha
  rcases ha with ⟨hm, hp, hnu⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hnu_one : 1 ≤ nu := (Finset.mem_Icc.mp hnu).1
  have hpow_one : 1 ≤ p ^ nu := by
    exact one_le_pow₀ hp_prime.one_lt.le
  unfold targetWeight
  exact mul_nonneg (hnonneg m)
    (mul_nonneg (hnonneg (p ^ nu)) (Real.log_nonneg (by exact_mod_cast hpow_one)))

theorem logPartialSum_le_primePowerMass_convolution
    (h : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ h n)
    (hmul : ∀ {a b : ℕ}, a.Coprime b → h (a * b) = h a * h b)
    (N : ℕ) :
    logPartialSum h N ≤
      ∑ m ∈ Finset.Icc 1 N, h m * primePowerMass h (N / m) := by
  let e : {a // a ∈ sourceSet N} ↪ TargetIndex :=
    ⟨fun a => sourceToTarget a.1,
      fun a b hab => Subtype.ext (sourceToTarget_injective_on N a.2 b.2 hab)⟩
  let U : Finset TargetIndex := (sourceSet N).attach.map e
  have hsource : logPartialSum h N = ∑ a ∈ sourceSet N, sourceWeight h a := by
    unfold logPartialSum sourceSet
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro n hn
    exact weighted_log_eq_sum_primeFactors h hmul
      (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
  have himage :
      (∑ a ∈ sourceSet N, sourceWeight h a) =
        ∑ b ∈ U, targetWeight h b := by
    rw [← Finset.sum_attach]
    change (∑ a ∈ (sourceSet N).attach, sourceWeight h a.1) =
      ∑ b ∈ (sourceSet N).attach.map e, targetWeight h b
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a ha =>
      sourceWeight_eq_targetWeight_sourceToTarget h a.1
  have hUT : U ⊆ targetSet N := by
    intro b hb
    rw [Finset.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact sourceToTarget_mem_targetSet a.2
  have hsubsum :
      (∑ b ∈ U, targetWeight h b) ≤
        ∑ b ∈ targetSet N, targetWeight h b := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hUT fun b hbT hbU =>
      targetWeight_nonneg h hnonneg hbT
  have htarget :
      (∑ b ∈ targetSet N, targetWeight h b) =
        ∑ m ∈ Finset.Icc 1 N, h m * primePowerMass h (N / m) := by
    unfold targetSet primePowerMass targetWeight
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_sigma, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only
    rw [Finset.mul_sum]
  rw [hsource, himage]
  exact hsubsum.trans_eq htarget

end PrimePowerConvolution448

/-! ### Upstream module `ErdosProblems/Erdos448/PrimePowerMassLinear448.lean` -/

namespace PrimePowerMassLinear448

/-- A deliberately generous but completely explicit dyadic estimate. -/
lemma dyadic_weight_sum_eq (n : ℕ) :
    (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) =
      4 - (((2 * n + 4 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hpow]
      ring

lemma dyadic_weight_sum_le_four (n : ℕ) :
    (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) ≤ 4 := by
  rw [dyadic_weight_sum_eq]
  exact sub_le_self _ (div_nonneg (by positivity) (by positivity))

lemma prime_log_div_sq_dyadic_block_le (k : ℕ) :
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
      (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
  classical
  let B : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcard : B.card ≤ 2 ^ k := by
    calc
      B.card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card :=
        Finset.card_filter_le _ _
      _ = 2 ^ k := by
        rw [Nat.card_Ico, pow_succ]
        omega
  have hpoint : ∀ p ∈ B,
      Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
        (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) := by
    intro p hp
    have hpB := Finset.mem_filter.mp hp
    have hpIco := Finset.mem_Ico.mp hpB.1
    have hpPos : 0 < (p : ℝ) := by exact_mod_cast hpB.2.pos
    have hlow : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpIco.1
    have hupp : (p : ℝ) ≤ (((2 ^ (k + 1) : ℕ) : ℝ)) := by
      exact_mod_cast hpIco.2.le
    have hlog : Real.log (p : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc
        Real.log (p : ℝ) ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ)) :=
          Real.log_le_log hpPos hupp
        _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [show (((2 ^ (k + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ (k + 1) by norm_num,
            Real.log_pow]
    have hlowSq : (((2 ^ k : ℕ) : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by gcongr
    have hnumNonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_nonneg (by positivity) hlog2
    calc
      Real.log (p : ℝ) / (p : ℝ) ^ 2
          ≤ (((k + 1 : ℕ) : ℝ) * Real.log 2) / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hlog (sq_nonneg _)
      _ ≤ (((k + 1 : ℕ) : ℝ) * Real.log 2) /
            (((2 ^ k : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hnumNonneg (by positivity) hlowSq
      _ = (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) := by
          rw [show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k by norm_num, ← pow_mul]
          simp [Nat.mul_comm]
  calc
    (∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ^ 2)
        = ∑ p ∈ B, Real.log (p : ℝ) / (p : ℝ) ^ 2 := rfl
    _ ≤ ∑ p ∈ B,
          (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k) :=
      Finset.sum_le_sum hpoint
    _ = (B.card : ℝ) *
          ((((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ k : ℕ) : ℝ) *
          ((((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (2 * k)) := by
      gcongr
    _ = (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
      rw [show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k by norm_num]
      have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
        rw [two_mul, pow_add]]
      field_simp [hpow]

theorem sum_primesLE_log_div_sq_le (Y : ℕ) :
    (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
      4 * Real.log 2 := by
  classical
  let S : Finset ℕ := Nat.primesLE Y
  let T : Finset ℕ := Finset.range (Nat.log 2 Y + 1)
  have hmaps : ∀ p ∈ S, Nat.log 2 p ∈ T := by
    intro p hp
    have hpS := Nat.mem_primesLE.mp hp
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right hpS.1))
  have hdecomp :
      (∑ k ∈ T, ∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2) =
        ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
    Finset.sum_fiberwise_of_maps_to hmaps
      (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ) ^ 2)
  have hfiber : ∀ k ∈ T,
      (∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
        ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
    intro k hk
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      have hpFilter := Finset.mem_filter.mp hp
      have hpS := Nat.mem_primesLE.mp hpFilter.1
      have hpPrime : Nat.Prime p := hpS.2
      have hpNe : p ≠ 0 := hpPrime.ne_zero
      have hlog : Nat.log 2 p = k := hpFilter.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr
          ⟨by simpa [hlog] using Nat.pow_log_le_self 2 hpNe,
            by simpa [hlog, Nat.succ_eq_add_one] using
              Nat.lt_pow_succ_log_self Nat.one_lt_two p⟩,
          hpPrime⟩
    · intro p hp _hnot
      have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpPrime.one_le))
        (sq_nonneg _)
  calc
    (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / (p : ℝ) ^ 2)
        = ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ^ 2 := rfl
    _ = ∑ k ∈ T, ∑ p ∈ S.filter (fun p => Nat.log 2 p = k),
          Real.log (p : ℝ) / (p : ℝ) ^ 2 := hdecomp.symm
    _ ≤ ∑ k ∈ T,
          ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
            Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum hfiber
    _ ≤ ∑ k ∈ T,
          (((k + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ k := by
      exact Finset.sum_le_sum (fun k hk => prime_log_div_sq_dyadic_block_le k)
    _ = Real.log 2 *
          ∑ k ∈ T, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ Real.log 2 * 4 := by
      exact mul_le_mul_of_nonneg_left
        (by simpa [T] using dyadic_weight_sum_le_four (Nat.log 2 Y + 1))
        (Real.log_nonneg (by norm_num))
    _ = 4 * Real.log 2 := by ring

/-- The exact mass used by `PrimePowerConvolution448`: the prime `p` runs
below `Q+1` and the positive exponent runs through `1,...,log_p Q`. -/
noncomputable def primePowerMass (h : ℕ → ℝ) (Q : ℕ) : ℝ :=
  ∑ p ∈ (Q + 1).primesBelow,
    ∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
      h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ)

/-- Explicit constant for the linear prime-power mass bound. -/
noncomputable def massConstant (lambda1 lambda2 : ℝ) : ℝ :=
  lambda1 *
    (Real.log 4 +
      8 * lambda2 * Real.log 2 / (1 - lambda2 / 2) ^ 2)

lemma sum_Icc_one_eq_sum_range_succ (f : ℕ → ℝ) (L : ℕ) :
    (∑ nu ∈ Finset.Icc 1 L, f nu) =
      ∑ j ∈ Finset.range L, f (j + 1) := by
  have hIcc : Finset.Icc 1 L = Finset.Ico 1 (L + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hlen : L + 1 - 1 = L := by omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_comm]

lemma primesBelow_succ_eq_primesLE (Q : ℕ) :
    (Q + 1).primesBelow = Nat.primesLE Q := by
  ext p
  simp [Nat.mem_primesBelow, Nat.mem_primesLE]

lemma weighted_geometric_tail_le
    (lambda2 : ℝ) (hlambda2 : 0 ≤ lambda2) (hlambda2_lt : lambda2 < 2)
    (N : ℕ) :
    (∑ k ∈ Finset.range N,
        lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) ≤
      2 * lambda2 / (1 - lambda2 / 2) ^ 2 := by
  let r : ℝ := lambda2 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hnat := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hrnorm
  have hgeom := hasSum_geometric_of_lt_one hr0 hr1
  have hsum : HasSum (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * r ^ k)
      (r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹) := by
    convert hnat.add (hgeom.mul_left 2) using 1 <;> ext k <;> push_cast <;> ring
  have hnonneg : ∀ k : ℕ, 0 ≤ ((k + 2 : ℕ) : ℝ) * r ^ k := by
    intro k
    positivity
  have hfinite :
      (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) * r ^ k) ≤
        r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹ := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range N) (fun k _hk => hnonneg k)
  have hone : 0 < 1 - r := sub_pos.mpr hr1
  have hcoarse : r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹ ≤
      2 / (1 - r) ^ 2 := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (sq_pos_of_pos hone)).2
    field_simp [ne_of_gt hone]
    nlinarith
  calc
    (∑ k ∈ Finset.range N,
        lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) =
        lambda2 * ∑ k ∈ Finset.range N,
          (((k + 2 : ℕ) : ℝ) * r ^ k) := by
      simp only [r, Finset.mul_sum]
    _ ≤ lambda2 * (2 / (1 - r) ^ 2) :=
      mul_le_mul_of_nonneg_left (hfinite.trans hcoarse) hlambda2
    _ = 2 * lambda2 / (1 - lambda2 / 2) ^ 2 := by
      dsimp [r]
      ring

lemma tail_prime_power_term_le
    (h : ℕ → ℝ) (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1) (hlambda2 : 0 ≤ lambda2)
    (hpow : ∀ (p j : ℕ), p.Prime →
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j)
    {Q p k : ℕ} (hp : p.Prime) :
    (if p ^ (k + 2) ≤ Q then
        h (p ^ (k + 2)) * Real.log ((p ^ (k + 2) : ℕ) : ℝ)
      else 0) ≤
      lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) *
        (lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpTwo : 2 ≤ p := hp.two_le
  have hlogp : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hright : 0 ≤
      lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) *
        (lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) := by
    positivity
  split_ifs with hpQ
  · have hpowLowerNat : p ^ 2 * 2 ^ k ≤ p ^ (k + 2) := by
      rw [show k + 2 = 2 + k by omega, pow_add]
      exact Nat.mul_le_mul_left (p ^ 2) (Nat.pow_le_pow_left hpTwo k)
    have hbaseQNat : p ^ 2 * 2 ^ k ≤ Q := hpowLowerNat.trans hpQ
    have hbasePos : 0 < (p : ℝ) ^ 2 * (2 : ℝ) ^ k := by positivity
    have hbaseQ : (p : ℝ) ^ 2 * (2 : ℝ) ^ k ≤ (Q : ℝ) := by
      exact_mod_cast hbaseQNat
    have hratio : 1 ≤ (Q : ℝ) / ((p : ℝ) ^ 2 * (2 : ℝ) ^ k) :=
      (le_div_iff₀ hbasePos).2 (by simpa using hbaseQ)
    have hA : 0 ≤ lambda1 * lambda2 ^ (k + 1) *
        (((k + 2 : ℕ) : ℝ) * Real.log (p : ℝ)) := by positivity
    calc
      h (p ^ (k + 2)) * Real.log ((p ^ (k + 2) : ℕ) : ℝ)
          ≤ (lambda1 * lambda2 ^ (k + 1)) *
              Real.log ((p ^ (k + 2) : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (by simpa [Nat.add_assoc] using hpow p (k + 1) hp)
              (Real.log_nonneg (by
                exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
                  (pow_ne_zero _ hp.ne_zero))))
      _ = lambda1 * lambda2 ^ (k + 1) *
            (((k + 2 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
          rw [Nat.cast_pow, Real.log_pow]
      _ ≤ (lambda1 * lambda2 ^ (k + 1) *
            (((k + 2 : ℕ) : ℝ) * Real.log (p : ℝ))) *
            ((Q : ℝ) / ((p : ℝ) ^ 2 * (2 : ℝ) ^ k)) := by
          nlinarith
      _ = lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) *
            (lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) := by
          rw [div_pow, pow_succ]
          have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
          have htwone : (2 : ℝ) ≠ 0 := by norm_num
          field_simp [hpne, htwone]
  · exact hright

lemma prime_inner_mass_le
    (h : ℕ → ℝ) (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1) (hlambda2 : 0 ≤ lambda2)
    (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ (p j : ℕ), p.Prime →
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j)
    {Q p : ℕ} (hp : p.Prime) (hpQ : p ≤ Q) :
    (∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
        h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ)) ≤
      lambda1 * Real.log (p : ℝ) +
        (lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) *
          (2 * lambda2 / (1 - lambda2 / 2) ^ 2) := by
  let L := Nat.log p Q
  let A : ℝ := lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2)
  have hLpos : 0 < L := Nat.log_pos hp.one_lt hpQ
  have hpowlog : p ^ L ≤ Q := by
    exact Nat.pow_log_le_self p (Nat.ne_of_gt (hp.pos.trans_le hpQ))
  have hlogp : 0 ≤ Real.log (p : ℝ) := hp.log_pos.le
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  rw [sum_Icc_one_eq_sum_range_succ]
  have hL : L = (L - 1) + 1 := by omega
  rw [show Nat.log p Q = L by rfl, hL, Finset.sum_range_succ']
  have htail :
      (∑ k ∈ Finset.range (L - 1),
          h (p ^ (k + 1 + 1)) *
            Real.log ((p ^ (k + 1 + 1) : ℕ) : ℝ)) ≤
        A * (2 * lambda2 / (1 - lambda2 / 2) ^ 2) := by
    calc
      (∑ k ∈ Finset.range (L - 1),
          h (p ^ (k + 1 + 1)) *
            Real.log ((p ^ (k + 1 + 1) : ℕ) : ℝ))
          ≤ ∑ k ∈ Finset.range (L - 1),
              A * (lambda2 *
                (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k)) := by
            refine Finset.sum_le_sum ?_
            intro k hk
            have hkL : k + 2 ≤ L := by
              have := Finset.mem_range.mp hk
              omega
            have hpkQ : p ^ (k + 2) ≤ Q :=
              (Nat.pow_le_pow_right hp.pos hkL).trans hpowlog
            simpa [A, Nat.add_assoc, hpkQ] using
              tail_prime_power_term_le h lambda1 lambda2
                hlambda1 hlambda2 hpow (Q := Q) (p := p) (k := k) hp
      _ = A * ∑ k ∈ Finset.range (L - 1),
            lambda2 * (((k + 2 : ℕ) : ℝ) * (lambda2 / 2) ^ k) := by
          rw [Finset.mul_sum]
      _ ≤ A * (2 * lambda2 / (1 - lambda2 / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (weighted_geometric_tail_le lambda2 hlambda2 hlambda2_lt (L - 1)) hA
  have hfirst :
      h (p ^ (0 + 1)) * Real.log ((p ^ (0 + 1) : ℕ) : ℝ) ≤
        lambda1 * Real.log (p : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right (hpow p 0 hp) hlogp
  simpa [add_comm] using add_le_add htail hfirst

/-- The explicit linear prime-power mass estimate in exactly the indexing and
finite encoding used by `PrimePowerConvolution448.primePowerMass`. -/
theorem primePowerMass_le_linear
    (h : ℕ → ℝ) (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1) (hlambda2 : 0 ≤ lambda2)
    (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ (p j : ℕ), p.Prime →
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j) :
    ∀ Q : ℕ,
      primePowerMass h Q ≤ massConstant lambda1 lambda2 * (Q : ℝ) := by
  intro Q
  let C : ℝ := 2 * lambda2 / (1 - lambda2 / 2) ^ 2
  have hden : 0 < 1 - lambda2 / 2 := by linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hinner : ∀ p ∈ Nat.primesLE Q,
      (∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
          h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ)) ≤
        lambda1 * Real.log (p : ℝ) +
          (lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) * C := by
    intro p hpMem
    have hpData := Nat.mem_primesLE.mp hpMem
    exact prime_inner_mass_le h lambda1 lambda2 hlambda1 hlambda2
      hlambda2_lt hpow hpData.2 hpData.1
  have htheta :
      lambda1 * (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) ≤
        lambda1 * (Real.log 4 * (Q : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hlambda1
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have htailCoeff : 0 ≤ lambda1 * (Q : ℝ) * C := by positivity
  have hprimeSq :
      (lambda1 * (Q : ℝ) * C) *
          (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) / (p : ℝ) ^ 2) ≤
        (lambda1 * (Q : ℝ) * C) * (4 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (sum_primesLE_log_div_sq_le Q) htailCoeff
  calc
    primePowerMass h Q =
        ∑ p ∈ Nat.primesLE Q,
          ∑ nu ∈ Finset.Icc 1 (Nat.log p Q),
            h (p ^ nu) * Real.log ((p ^ nu : ℕ) : ℝ) := by
      rw [primePowerMass, primesBelow_succ_eq_primesLE]
    _ ≤ ∑ p ∈ Nat.primesLE Q,
          (lambda1 * Real.log (p : ℝ) +
            (lambda1 * (Q : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2)) * C) :=
      Finset.sum_le_sum hinner
    _ = lambda1 * (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) +
          (lambda1 * (Q : ℝ) * C) *
            (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ lambda1 * (Real.log 4 * (Q : ℝ)) +
          (lambda1 * (Q : ℝ) * C) * (4 * Real.log 2) :=
      add_le_add htheta hprimeSq
    _ = massConstant lambda1 lambda2 * (Q : ℝ) := by
      dsimp [C, massConstant]
      ring

end PrimePowerMassLinear448

/-! ### Upstream module `ErdosProblems/Erdos448/HalberstamComplete448.lean` -/

/-!
A fully explicit, unconditional finite Halberstam--Richert mean-value bound.
This file assembles the three independently checked ingredients:

* the exact logarithmic prime-power convolution;
* the linear bound for the prime-power logarithmic mass;
* partial summation and the finite Euler-product majorant.

The first theorem uses the shifted prime-power indexing
`h (p^(j+1)) ≤ lambda1 * lambda2^j`.  The second restates the result in
the source-style indexing `h (p^nu) ≤ A * B^nu`.
-/

namespace HalberstamComplete448

/-- An explicit Halberstam--Richert mean-value theorem, with the prime-power
hypothesis indexed from the first nontrivial power. -/
theorem halberstam_richert_explicit
    (h : ℕ → ℝ)
    (h0 : h 0 = 0)
    (h1 : h 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hnonneg : ∀ n, 0 ≤ h n)
    (lambda1 lambda2 : ℝ)
    (hlambda1 : 0 ≤ lambda1)
    (hlambda2 : 0 ≤ lambda2)
    (hlambda2_lt : lambda2 < 2)
    (hpow : ∀ (p : ℕ), p.Prime → ∀ j : ℕ,
      h (p ^ (j + 1)) ≤ lambda1 * lambda2 ^ j)
    (N : ℕ) (hN : 2 ≤ N) :
    HalberstamScratch.partialSum h N ≤
      (HalberstamScratch.explicitMassConstant lambda1 lambda2 + 1) *
        (N : ℝ) / Real.log (N : ℝ) *
          ∏ p ∈ (N + 1).primesBelow,
            ∑' j : ℕ, h (p ^ j) / ((p ^ j : ℕ) : ℝ) := by
  apply HalberstamScratch.halberstam_richert_of_mass_convolution
      h h0 h1 hmul hnonneg
      (W := PrimePowerConvolution448.primePowerMass h)
      (K := HalberstamScratch.explicitMassConstant lambda1 lambda2)
      (N := N)
  · intro p hp
    exact (HalberstamScratch.prime_power_local_mass h p lambda1 lambda2 hp
      hnonneg h1 hlambda1 hlambda2 hlambda2_lt (hpow p hp)).1
  · exact HalberstamScratch.explicitMassConstant_nonneg hlambda1 hlambda2
  · exact hN
  · simpa [HalberstamScratch.logPartialSum,
        PrimePowerConvolution448.logPartialSum] using
      (PrimePowerConvolution448.logPartialSum_le_primePowerMass_convolution
        h hnonneg hmul N)
  · intro Q
    simpa [HalberstamScratch.explicitMassConstant,
        PrimePowerConvolution448.primePowerMass,
        PrimePowerMassLinear448.primePowerMass,
        PrimePowerMassLinear448.massConstant] using
      (PrimePowerMassLinear448.primePowerMass_le_linear h lambda1 lambda2
        hlambda1 hlambda2 hlambda2_lt (fun p j hp => hpow p hp j) Q)

end HalberstamComplete448

/-! ### Upstream module `UnitFractions/ForMathlib/IntegralRPow.lean` -/

noncomputable section

/-!
This file is mostly a compatibility layer for the old Lean 3 `for_mathlib/integral_rpow` file.
All of the main half-line `rpow` lemmas are now available in Mathlib 4 under standard names.
-/

end
/-! ### Upstream module `UnitFractions/ForMathlib/Misc.lean` -/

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

/-! ### Upstream module `UnitFractions/ForMathlib/BasicEstimates.lean` -/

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

theorem tendsto_log_coe_at_top : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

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
    Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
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

end
/-! ### Upstream module `ErdosProblems/Erdos448/MertensEulerProduct448.lean` -/

section
open _root_.Asymptotics _root_.Filter _root_.Finset _root_.Real
namespace Erdos448

/-! A sharp-enough consequence of the formalized second Mertens theorem. -/

lemma eventually_prime_reciprocal_sum_le_loglog_add_one :
    ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) ≤
        Real.log (Real.log (N : ℝ)) + meissel_mertens + 1 := by
  obtain ⟨c, hc⟩ := prime_reciprocal.bound
  have hcnat := tendsto_natCast_atTop_atTop.eventually hc
  have hlarge : ∀ᶠ N : ℕ in atTop,
      max 1 |c| ≤ Real.log (N : ℝ) :=
    tendsto_log_coe_at_top.eventually_ge_atTop (max 1 |c|)
  filter_upwards [hcnat, hlarge] with N hN hlog
  have hlogpos : 0 < Real.log (N : ℝ) :=
    zero_lt_one.trans_le ((le_max_left 1 |c|).trans hlog)
  have hnorm_inv : ‖(Real.log (N : ℝ))⁻¹‖ = (Real.log (N : ℝ))⁻¹ :=
    norm_of_nonneg (inv_nonneg.mpr hlogpos.le)
  have hc_le_log : c ≤ Real.log (N : ℝ) :=
    (le_abs_self c).trans ((le_max_right 1 |c|).trans hlog)
  have hmul : c * ‖(Real.log (N : ℝ))⁻¹‖ ≤ 1 := by
    rw [hnorm_inv]
    change c / Real.log (N : ℝ) ≤ 1
    exact (div_le_one hlogpos).2 hc_le_log
  have herr :
      prime_summatory (fun p : ℕ => (p : ℝ)⁻¹) 1 (N : ℝ) -
          (Real.log (Real.log (N : ℝ)) + meissel_mertens) ≤ 1 :=
    (le_norm_self _).trans (hN.trans hmul)
  simpa [prime_summatory] using (sub_le_iff_le_add'.mp herr)

lemma sum_Icc_two_inv_mul_pred_eq {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 2 N,
        (((n : ℝ) * ((n : ℝ) - 1))⁻¹)) = 1 - (N : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hmem : n + 1 ∉ Finset.Icc 2 n := by simp
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext m
        simp
        omega
      rw [hIcc, Finset.sum_insert hmem, ih]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hspos : (0 : ℝ) < n + 1 := by positivity
      push_cast
      field_simp [hnpos.ne', hspos.ne']
      ring

lemma prime_correction_sum_le_one (N : ℕ) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (((p : ℝ) * ((p : ℝ) - 1))⁻¹)) ≤ 1 := by
  classical
  by_cases hN : 2 ≤ N
  · have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ Finset.Icc 2 N := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.two_le, (Finset.mem_Icc.mp hp'.1).2⟩
    calc
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (((p : ℝ) * ((p : ℝ) - 1))⁻¹))
          ≤ ∑ n ∈ Finset.Icc 2 N, (((n : ℝ) * ((n : ℝ) - 1))⁻¹) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
            intro n hn _
            have hn' := Finset.mem_Icc.mp hn
            have hncast : (2 : ℝ) ≤ n := by exact_mod_cast hn'.1
            exact inv_nonneg.mpr
              (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by linarith)))
      _ = 1 - (N : ℝ)⁻¹ := sum_Icc_two_inv_mul_pred_eq hN
      _ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N))
  · have hNle : N ≤ 1 := by omega
    have hempty : (Finset.Icc 1 N).filter Nat.Prime = ∅ := by
      ext p
      constructor
      · intro hp
        have hp' := Finset.mem_filter.mp hp
        have hp2 := hp'.2.two_le
        have hpN := (Finset.mem_Icc.mp hp'.1).2
        omega
      · intro hp
        simp at hp
    simp [hempty]

lemma finite_product_one_add_le_exp_sum
    (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ s, 0 ≤ f n) :
    s.prod (fun n => 1 + f n) ≤ Real.exp (s.sum f) := by
  calc
    s.prod (fun n => 1 + f n) ≤ s.prod (fun n => Real.exp (f n)) := by
      exact Finset.prod_le_prod
        (fun n hn => add_nonneg zero_le_one (hf n hn))
        (fun n hn => by simpa [add_comm] using Real.add_one_le_exp (f n))
    _ = Real.exp (s.sum f) := by rw [← Real.exp_sum]

end Erdos448

end

/-! ### Upstream module `ErdosProblems/Erdos459.lean` -/

namespace Erdos459

/-
f(u) is the smallest number v > u such that all prime factors of v are factors of u.
-/
attribute [local instance] Classical.propDecidable

def has_natural_density (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun n => (Finset.filter (fun k => k ∈ A) (Finset.range n)).card / (n : ℝ))
    Filter.atTop (nhds d)

/-
The natural density of the set of integers coprime to $k$ is $\phi(k)/k$.
-/
set_option linter.flexible false in
lemma density_coprime (k : ℕ) (hk : k > 0) :
  has_natural_density {n | k.Coprime n} ((Nat.totient k : ℝ) / k) := by
    have h_density :
        Filter.Tendsto
          (fun n => ∑ i ∈ Finset.range n,
            (if Nat.Coprime k i then 1 else 0) / (n : ℝ))
          Filter.atTop (nhds ((Nat.totient k : ℝ) / k)) := by
      -- We'll use the fact that the number of integers up to $n$ that are
      -- coprime to $k$ is approximately $\frac{n}{k} \phi(k)$ to show the
      -- limit.
      have h_approx :
          ∀ m : ℕ,
            ∑ i ∈ Finset.range (m * k), (if k.Coprime i then 1 else 0) =
              m * Nat.totient k := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [ Nat.succ_mul, Finset.sum_range_add, ih ];
          simp +decide [add_mul];
          exact congr_arg Finset.card
            ( Finset.filter_congr fun x hx => by rw [ Nat.coprime_comm ] )
      -- Using the approximation, we can bound the sum.
      have h_bound :
          ∀ n : ℕ, n ≥ k →
            |∑ i ∈ Finset.range n, (if k.Coprime i then 1 else 0) -
              (n : ℝ) * Nat.totient k / k| ≤ k := by
        intros n hn
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m * k ≤ n ∧ n < (m + 1) * k := by
          exact ⟨
            n / k,
            Nat.div_mul_le_self _ _,
            by linarith [ Nat.div_add_mod n k, Nat.mod_lt n hk ]⟩
        -- Using the approximation, we can bound the sum for $n$ between
        -- $m * k$ and $(m + 1) * k$.
        have h_bound :
            ∑ i ∈ Finset.range n, (if k.Coprime i then 1 else 0) ≥
                m * Nat.totient k ∧
              ∑ i ∈ Finset.range n, (if k.Coprime i then 1 else 0) ≤
                (m + 1) * Nat.totient k := by
          exact ⟨
            by
              rw [ ← h_approx m ]
              exact Finset.sum_le_sum_of_subset ( Finset.range_mono hm.1 ),
            by
              rw [ ← h_approx ( m + 1 ) ]
              exact Finset.sum_le_sum_of_subset ( Finset.range_mono hm.2.le )⟩
        rw [ abs_le ]
        constructor <;>
          nlinarith [
            show ( k : ℝ ) > 0 by positivity,
            show ( Nat.totient k : ℝ ) ≤ k by exact_mod_cast Nat.totient_le k,
            mul_div_cancel₀ ( ( n : ℝ ) * Nat.totient k )
              ( by positivity : ( k : ℝ ) ≠ 0 ),
            show ( ∑ i ∈ Finset.range n, if k.Coprime i then 1 else 0 : ℝ ) ≥
                m * Nat.totient k by exact_mod_cast h_bound.1,
            show ( ∑ i ∈ Finset.range n, if k.Coprime i then 1 else 0 : ℝ ) ≤
                ( m + 1 ) * Nat.totient k by exact_mod_cast h_bound.2,
            show ( n : ℝ ) ≥ m * k by exact_mod_cast hm.1,
            show ( n : ℝ ) < ( m + 1 ) * k by exact_mod_cast hm.2]
      -- Using the bound, we can show that the limit of the average is $\frac{\phi(k)}{k}$.
      have h_limit :
          Filter.Tendsto
            (fun n =>
              (∑ i ∈ Finset.range n, (if k.Coprime i then 1 else 0) : ℝ) / n)
            Filter.atTop (nhds ((Nat.totient k : ℝ) / k)) := by
        have h_limit :
            Filter.Tendsto
              (fun n =>
                ((∑ i ∈ Finset.range n,
                    (if k.Coprime i then 1 else 0) : ℝ) -
                  (n : ℝ) * Nat.totient k / k) / n)
              Filter.atTop (nhds 0) := by
          refine squeeze_zero_norm' (a := fun n : ℕ => (k : ℝ) / n) ?_ ?_
          · exact Filter.eventually_atTop.mpr ⟨ k, fun n hn => by
              simpa [ abs_div ] using
                div_le_div_of_nonneg_right ( h_bound n hn ) ( Nat.cast_nonneg n )⟩
          · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using
          (h_limit.add_const ( k.totient / k : ℝ ) |>
            Filter.Tendsto.congr' (by
              filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn
              simp +decide [ sub_div, mul_div_assoc, hn.ne' ]))
      simpa only [ Finset.sum_div _ _ _ ] using h_limit;
    refine h_density.congr' ?_
    filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn using by
      rw [ ← Finset.sum_div, Finset.card_filter ]
      aesop

/-
If a set $A$ has natural density $d$, then the set scaled by $p$ has natural density $d/p$.
-/
set_option linter.flexible false in
lemma density_scaled (A : Set ℕ) (d : ℝ) (p : ℕ) (hp : p > 0)
    (hA : has_natural_density A d) :
  has_natural_density {n | ∃ a ∈ A, n = p * a} (d / p) := by
    -- By definition of natural density, we know that the density of $A$ is $d$.
    have hA_density :
        Filter.Tendsto
          (fun n => ((Finset.filter (fun k => k ∈ A) (Finset.range n)).card : ℝ) / n)
          Filter.atTop (nhds d) := by
      exact hA;
    -- We'll use the fact that if the density of $A$ is $d$, then the density
    -- of $pA$ is $d/p$.
    have h_subset :
        Filter.Tendsto
          (fun n =>
            ((Finset.filter (fun k => p * k ∈ {n | ∃ a ∈ A, n = p * a})
              (Finset.range n)).card : ℝ) / n)
          Filter.atTop (nhds d) := by
      simp_all +decide [hp.ne'];
    -- Let's simplify the expression inside the limit further.
    suffices h_simplified' :
        Filter.Tendsto
          (fun n =>
            ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
              (Finset.range (n * p))).card : ℝ) / (n * p))
          Filter.atTop (nhds (d / p)) by
      have h_final :
          Filter.Tendsto
            (fun n =>
              ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                (Finset.range n)).card : ℝ) / n)
            Filter.atTop (nhds (d / p)) := by
        have h_final :
            Filter.Tendsto
              (fun n =>
                ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                  (Finset.range (n * p))).card : ℝ) / (n * p))
              Filter.atTop (nhds (d / p)) →
            Filter.Tendsto
              (fun n =>
                ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                  (Finset.range n)).card : ℝ) / n)
              Filter.atTop (nhds (d / p)) := by
          intro h
          have :
              ∀ n,
                ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                  (Finset.range n)).card : ℝ) / n =
                ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                  (Finset.range (⌊n / p⌋₊ * p))).card : ℝ) /
                    (⌊n / p⌋₊ * p) * (⌊n / p⌋₊ * p / n) +
                  ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                    (Finset.Ico (⌊n / p⌋₊ * p) n)).card : ℝ) / n := by
            intro n
            by_cases hn : n < p;
            · simp +decide [ Nat.div_eq_of_lt hn ];
            · rw [ div_mul_div_cancel₀ ];
              · rw [ ← add_div, ← Nat.cast_add, Finset.card_filter,
                  Finset.card_filter, Finset.card_filter ];
                rw [ Finset.sum_range_add_sum_Ico _
                  ( show ⌊n / p⌋₊ * p ≤ n from Nat.div_mul_le_self _ _ ) ];
              · exact mul_ne_zero
                  ( Nat.cast_ne_zero.mpr <| Nat.ne_of_gt <|
                    Nat.floor_pos.mpr <| Nat.div_pos ( le_of_not_gt hn ) hp )
                  ( Nat.cast_ne_zero.mpr hp.ne' )
          -- The second term tends to zero as $n$ tends to infinity.
          have h_second_term :
              Filter.Tendsto
                (fun n =>
                  ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                    (Finset.Ico (⌊n / p⌋₊ * p) n)).card : ℝ) / n)
                Filter.atTop (nhds 0) := by
            -- The cardinality of the set in this short interval is at most $p$.
            have h_card_bound :
                ∀ n,
                  ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                    (Finset.Ico (⌊n / p⌋₊ * p) n)).card : ℝ) ≤ p := by
              intro n
              have h_card_bound :
                  ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                    (Finset.Ico (⌊n / p⌋₊ * p) n)).card : ℝ) ≤
                    Finset.card (Finset.Ico (⌊n / p⌋₊ * p) n) := by
                exact_mod_cast Finset.card_filter_le _ _;
              simp +zetaDelta at *
              exact h_card_bound.trans
                ( Nat.sub_le_of_le_add <| by
                  nlinarith [ Nat.div_add_mod n p, Nat.mod_lt n hp ] )
            exact squeeze_zero
              ( fun n => by positivity )
              ( fun n => mul_le_mul_of_nonneg_right ( h_card_bound n ) ( by positivity ) )
              ( tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop )
          -- The first term tends to $d/p$ as $n$ tends to infinity.
          have h_first_term :
              Filter.Tendsto
                (fun n =>
                  ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                    (Finset.range (⌊n / p⌋₊ * p))).card : ℝ) /
                      (⌊n / p⌋₊ * p) * (⌊n / p⌋₊ * p / n))
                Filter.atTop (nhds (d / p)) := by
            have h_first_term :
                Filter.Tendsto
                  (fun n =>
                    ((Finset.filter (fun k => k ∈ {n | ∃ a ∈ A, n = p * a})
                      (Finset.range (⌊n / p⌋₊ * p))).card : ℝ) /
                        (⌊n / p⌋₊ * p))
                  Filter.atTop (nhds (d / p)) := by
              exact h.comp <| tendsto_nat_floor_atTop.comp <|
                Filter.tendsto_atTop_atTop.mpr fun x =>
                  ⟨ x * p, fun n hn => Nat.le_div_iff_mul_le hp |>.2 <| by nlinarith ⟩
            have h_second_term :
                Filter.Tendsto (fun n => (⌊n / p⌋₊ * p : ℝ) / n)
                  Filter.atTop (nhds 1) := by
              have h_second_term :
                  Filter.Tendsto (fun n => (⌊n / p⌋₊ : ℝ) / (n / p))
                    Filter.atTop (nhds 1) := by
                have h_second_term :
                    Filter.Tendsto (fun n => (⌊n⌋₊ : ℝ) / n) Filter.atTop
                      (nhds 1) := by
                  rw [ Metric.tendsto_nhds ];
                  intro ε hε
                  filter_upwards
                    [ Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop ( ε⁻¹ ) ]
                    with x hx₁ hx₂ using abs_lt.mpr ⟨
                      by
                        nlinarith [ Nat.floor_le hx₁.le, Nat.lt_floor_add_one x,
                          mul_inv_cancel₀ hε.ne',
                          div_mul_cancel₀ ( Nat.floor x : ℝ ) hx₁.ne' ],
                      by
                        nlinarith [ Nat.floor_le hx₁.le, Nat.lt_floor_add_one x,
                          mul_inv_cancel₀ hε.ne',
                          div_mul_cancel₀ ( Nat.floor x : ℝ ) hx₁.ne' ]⟩
                field_simp;
                convert h_second_term.comp
                  ( show Filter.Tendsto ( fun n : ℕ => ( n : ℝ ) / p ) Filter.atTop
                      Filter.atTop from
                    Filter.Tendsto.atTop_div_const ( by positivity )
                      tendsto_natCast_atTop_atTop )
                  using 2
                norm_num [ hp.ne' ];
                field_simp [mul_comm, mul_assoc, mul_left_comm];
                erw [ Nat.floor_div_natCast, Nat.floor_natCast ];
              simpa [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, hp.ne' ] using
                h_second_term
            simpa using h_first_term.mul h_second_term;
          simpa only [ this, add_zero ] using h_first_term.add h_second_term;
        exact h_final h_simplified';
      exact h_final;
    convert h_subset.comp
      ( show Filter.Tendsto ( fun n => n ) Filter.atTop Filter.atTop from
        Filter.tendsto_id ) |> fun h => h.div_const p using 2
    norm_num
    ring_nf
    rw [
        show
            ( Finset.filter ( fun n => ∃ a ∈ A, n = p * a ) ( Finset.range ( _ * p ) ) ) =
              Finset.image ( fun k => p * k )
              ( Finset.filter ( fun k => ∃ a ∈ A, k = a ∨ p = 0 )
                ( Finset.range ‹_› ) ) from ?_,
        Finset.card_image_of_injective _ fun x y hxy => mul_left_cancel₀ hp.ne' hxy]
    · ring
    · ext n
      constructor
      · intro hn
        rcases Finset.mem_filter.mp hn with ⟨hn_range, a, haA, rfl⟩
        refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, a, haA, Or.inl rfl⟩
        exact Finset.mem_range.mpr <| (Nat.mul_lt_mul_left hp).mp <| by
          simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Finset.mem_range.mp hn_range
      · intro hn
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        rcases Finset.mem_filter.mp hk with ⟨hk_range, a, haA, hka | hp0⟩
        · refine Finset.mem_filter.mpr ⟨?_, a, haA, ?_⟩
          · exact Finset.mem_range.mpr <| by
              have hk_lt := Finset.mem_range.mp hk_range
              simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
                mul_lt_mul_of_pos_right hk_lt hp
          · rw [hka]
        · exact False.elim (hp.ne' hp0)

/-
The density of integers divisible by $p \in S$ and no other prime in $S$ is
$\frac{1}{p} \prod_{q \in S \setminus \{p\}} (1 - \frac{1}{q})$.
-/
set_option linter.flexible false in
lemma density_no_prime (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
  has_natural_density {n | ∀ p ∈ S, ¬ p ∣ n} (∏ p ∈ S, (1 - 1 / (p : ℝ))) := by
    by_contra h_contra;
    -- Let $q = \prod_{p \in S} p$.
    set q := ∏ p ∈ S, p with hq_def;
    -- Let $A$ be the set of integers coprime to $q$.
    set A := {n | Nat.Coprime n q} with hA_def;
    have hA_density : has_natural_density A ((Nat.totient q : ℝ) / q) := by
      convert density_coprime q ( Finset.prod_pos fun p hp => Nat.Prime.pos ( hS p hp ) ) using 1;
      exact Set.ext fun x => Nat.coprime_comm;
    refine h_contra ?_;
    convert hA_density using 2;
    · ext n; simp [hq_def];
      rw [ Nat.coprime_prod_right_iff ];
      exact ⟨
        fun h p hp =>
          Nat.Coprime.symm <| Nat.Prime.coprime_iff_not_dvd ( hS p hp ) |>.2 <|
            h p hp,
        fun h p hp => fun hpn =>
          Nat.Prime.not_dvd_one ( hS p hp ) <| h p hp ▸ Nat.dvd_gcd hpn ( dvd_refl _ )⟩
    · -- By definition of totient function, we know that
      -- $\phi(q) = q \prod_{p \in S} (1 - 1/p)$.
      have h_totient : Nat.totient q = q * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
        have hphi_q : Nat.totient q = q * (∏ p ∈ Nat.primeFactors q, (1 - 1 / (p : ℝ))) := by
          convert Nat.totient_eq_mul_prod_factors q using 1;
          norm_num [ ← @Rat.cast_inj ℝ ];
        rw [ hphi_q, Nat.primeFactors_prod ] ; aesop;
      rw [ h_totient, mul_div_cancel_left₀ _
        ( Nat.cast_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp =>
          Nat.Prime.ne_zero <| hS p hp ) ]

/-
If two disjoint sets have natural densities, their union has the sum of their densities.
-/
set_option linter.flexible false in
lemma density_disjoint_union (A B : Set ℕ) (dA dB : ℝ)
    (hA : has_natural_density A dA) (hB : has_natural_density B dB)
    (hdisj : Disjoint A B) :
  has_natural_density (A ∪ B) (dA + dB) := by
    convert Filter.Tendsto.add hA hB using 1;
    unfold has_natural_density;
    congr! 1;
    ext; simp +decide [Finset.filter_or] ;
    rw [ ← add_div, Finset.card_union_of_disjoint ]
    focus aesop
    exact Finset.disjoint_filter.mpr fun _ _ _ _ =>
      hdisj.le_bot ⟨ by assumption, by assumption ⟩

/-
The natural density of a finite disjoint union of sets is the sum of their natural densities.
-/
lemma sum_prime_recip_diverges :
  Filter.Tendsto
    (fun M => ∑ p ∈ (Finset.range M).filter Nat.Prime, (1 / (p : ℝ)))
    Filter.atTop Filter.atTop := by
    -- The sum of the reciprocals of the primes diverges.
    have h_sum_diverges : ¬ Summable (fun p : ℕ => if Nat.Prime p then (1 / (p : ℝ)) else 0) := by
      intro h;
      convert not_summable_one_div_on_primes ?_;
      convert h using 1;
      ext; aesop;
    convert
      not_summable_iff_tendsto_nat_atTop_of_nonneg ( fun _ => by positivity ) |>.1
        h_sum_diverges using 1
    norm_num [ Finset.sum_filter ]

/-
The quantity $\left(\prod_{p < M} (1 - 1/p)\right)
\left(1 + \sum_{p < M} \frac{1}{p-1}\right)$ tends to 0 as
$M \to \infty$.
-/
lemma density_bound_tends_to_zero :
  Filter.Tendsto
    (fun M =>
      (∏ p ∈ (Finset.range M).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
        (1 + ∑ p ∈ (Finset.range M).filter Nat.Prime, (1 / (p - 1 : ℝ))))
    Filter.atTop (nhds 0) := by
    -- Let $P_M = (Finset.range M).filter Nat.Prime$.
    set P := fun M => (Finset.range M).filter Nat.Prime;
    -- We have the inequality $1 - x \le e^{-x}$ for all $x$.
    have h_exp_bound :
        ∀ M : ℕ,
          (∏ p ∈ P M, (1 - 1 / (p : ℝ))) ≤
            Real.exp (-∑ p ∈ P M, (1 / (p : ℝ))) := by
      intro M
      rw [
        Real.exp_neg,
        ← Real.log_le_log_iff
          ( Finset.prod_pos fun p hp => by
            exact sub_pos.mpr <| by
              simpa using inv_lt_one_of_one_lt₀ <|
                Nat.one_lt_cast.mpr <|
                  Nat.Prime.one_lt (Finset.mem_filter.mp hp).2 )
          ( inv_pos.mpr <| Real.exp_pos _ ),
        Real.log_prod fun p hp => ne_of_gt <| sub_pos.mpr <| by
          simpa using inv_lt_one_of_one_lt₀ <|
            Nat.one_lt_cast.mpr <|
              Nat.Prime.one_lt (Finset.mem_filter.mp hp).2]
      norm_num
      rw [ ← Finset.sum_neg_distrib ]
      exact Finset.sum_le_sum fun x hx => by
        linarith [
          Real.log_le_sub_one_of_pos ( show 0 < 1 - ( x : ℝ ) ⁻¹ by
            exact sub_pos.mpr <| inv_lt_one_of_one_lt₀ <|
              Nat.one_lt_cast.mpr <|
                Nat.Prime.one_lt (Finset.mem_filter.mp hx).2 )]
    -- For $p \ge 2$, $p-1 \ge p/2$, so $\frac{1}{p-1} \le \frac{2}{p}$.
    have h_inv_bound :
        ∀ M : ℕ,
          (∑ p ∈ P M, (1 / (p - 1 : ℝ))) ≤
            2 * (∑ p ∈ P M, (1 / (p : ℝ))) := by
      exact fun M => by
        rw [ Finset.mul_sum _ _ _ ]
        exact Finset.sum_le_sum fun p hp => by
          rw [ div_le_iff₀ ] <;>
            nlinarith only [
              show ( p : ℝ ) ≥ 2 by
                exact_mod_cast Nat.Prime.two_le (Finset.mem_filter.mp hp).2,
              one_div_mul_cancel <| show ( p : ℝ ) ≠ 0 by
                exact_mod_cast Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2]
    -- Let $f(x) = e^{-x}(1+2x)$. We have $\lim_{x \to \infty} f(x) = 0$.
    have h_lim :
        Filter.Tendsto (fun x : ℝ => Real.exp (-x) * (1 + 2 * x))
          Filter.atTop (nhds 0) := by
      ring_nf;
      simpa using Filter.Tendsto.add
        ( Filter.Tendsto.mul
          ( Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 ) tendsto_const_nhds )
        ( Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot )
    -- Since $S_M \to \infty$, the composition tends to 0.
    have h_comp :
        Filter.Tendsto
          (fun M : ℕ =>
            Real.exp (-∑ p ∈ P M, (1 / (p : ℝ))) *
              (1 + 2 * ∑ p ∈ P M, (1 / (p : ℝ))))
          Filter.atTop (nhds 0) := by
      refine h_lim.comp ?_;
      convert sum_prime_recip_diverges using 1;
    refine squeeze_zero
      ( fun M =>
        mul_nonneg
          ( Finset.prod_nonneg fun _ _ =>
            sub_nonneg.2 <| div_le_self zero_le_one <| mod_cast Nat.Prime.pos <| by
              aesop )
          ( add_nonneg zero_le_one <|
            Finset.sum_nonneg fun _ _ =>
              one_div_nonneg.2 <| sub_nonneg.2 <| mod_cast Nat.Prime.pos <| by
                aesop ) )
      ( fun M =>
        mul_le_mul
          ( h_exp_bound M )
          ( show
              1 + ∑ p ∈ P M, (1 / (p - 1 : ℝ)) ≤
                1 + 2 * ∑ p ∈ P M, (1 / (p : ℝ)) from by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_left ( h_inv_bound M ) 1 )
          ( add_nonneg zero_le_one <|
            Finset.sum_nonneg fun _ _ =>
              one_div_nonneg.2 <| sub_nonneg.2 <| mod_cast Nat.Prime.pos <| by
                aesop )
          ( by positivity ) )
      h_comp

/-
For every $\delta>0$ there exists $M$ such that the natural density of integers
$n$ divisible by at least two distinct primes $p,q < M$ is at least
$1-\delta/2$.
-/
end Erdos459

/-! ### Upstream module `ErdosProblems/Erdos673/Mean.lean` -/

section
open _root_.Asymptotics _root_.Filter _root_.Finset

/-!
Analytic helper estimates for Erdős Problem 673.  The main file supplies the
ordered-divisor statistic and applies the weighted deficit theorem proved here.
-/

namespace Erdos673Mean

noncomputable def sqrtTau (n : ℕ) : ℝ :=
  Real.sqrt (n.divisors.card : ℝ)

@[simp] lemma sqrtTau_zero : sqrtTau 0 = 0 := by
  simp [sqrtTau]

@[simp] lemma sqrtTau_one : sqrtTau 1 = 1 := by
  norm_num [sqrtTau]

lemma sqrtTau_nonneg (n : ℕ) : 0 ≤ sqrtTau n :=
  Real.sqrt_nonneg _

lemma sqrtTau_mul {m n : ℕ} (hmn : m.Coprime n) :
    sqrtTau (m * n) = sqrtTau m * sqrtTau n := by
  rw [sqrtTau, sqrtTau, sqrtTau, hmn.card_divisors_mul, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _)]

lemma nat_succ_le_nine_four_pow : ∀ j : ℕ,
    ((j + 1 : ℕ) : ℝ) ≤ (9 / 4 : ℝ) ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih =>
      rw [pow_succ]
      calc
        ((j + 1 + 1 : ℕ) : ℝ) ≤ (9 / 4 : ℝ) * (j + 1 : ℕ) := by
          push_cast
          nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
        _ ≤ (9 / 4 : ℝ) * (9 / 4 : ℝ) ^ j := by
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (9 / 4 : ℝ) ^ j * (9 / 4 : ℝ) := by ring

lemma sqrt_nat_succ_le_three_halves_pow (j : ℕ) :
    Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ j := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    ((j + 1 : ℕ) : ℝ) ≤ (9 / 4 : ℝ) ^ j := nat_succ_le_nine_four_pow j
    _ = ((3 / 2 : ℝ) ^ j) ^ 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num,
        ← pow_mul, ← pow_mul, Nat.mul_comm]

lemma sqrtTau_prime_pow {p j : ℕ} (hp : p.Prime) :
    sqrtTau (p ^ j) = Real.sqrt ((j + 1 : ℕ) : ℝ) := by
  rw [sqrtTau, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp]

lemma sqrtTau_prime_pow_succ {p : ℕ} (hp : p.Prime) (j : ℕ) :
    sqrtTau (p ^ (j + 1)) ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ j := by
  rw [sqrtTau_prime_pow hp]
  simpa [pow_succ'] using sqrt_nat_succ_le_three_halves_pow (j + 1)

lemma sqrtTau_local_summable {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ =>
      sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)) := by
  have hnorm := (HalberstamScratch.prime_power_local_mass
    sqrtTau p (3 / 2) (3 / 2) hp sqrtTau_nonneg sqrtTau_one
    (by norm_num) (by norm_num) (by norm_num)
    (sqrtTau_prime_pow_succ hp)).1
  exact hnorm.of_norm

lemma sqrtTau_local_split {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)) =
      1 + Real.sqrt 2 / (p : ℝ) +
        ∑' j : ℕ, sqrtTau (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ) := by
  let f : ℕ → ℝ := fun j => sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)
  have hf : Summable f := sqrtTau_local_summable hp
  rw [← hf.sum_add_tsum_nat_add 2]
  change (∑ i ∈ Finset.range 2, f i) + ∑' i : ℕ, f (i + 2) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  norm_num [f, sqrtTau_prime_pow hp, Nat.add_comm]
  apply tsum_congr
  intro i
  congr 2
  ring

lemma sqrtTau_local_tail_le {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, sqrtTau (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)) ≤
      (9 : ℝ) / (p : ℝ) ^ 2 := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let r : ℝ := (3 / 2 : ℝ) / p
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    exact (div_lt_one hpR).2 ((show (3 / 2 : ℝ) < 2 by norm_num).trans_le hpTwo)
  have hmajor : Summable (fun j : ℕ => r ^ (j + 2)) := by
    exact ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2)).congr
      (fun j => by rw [pow_add]; ring)
  have hpoint : ∀ j : ℕ,
      sqrtTau (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ) ≤ r ^ (j + 2) := by
    intro j
    calc
      sqrtTau (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)
          = Real.sqrt (((j + 2 + 1 : ℕ) : ℝ)) /
              ((p ^ (j + 2) : ℕ) : ℝ) := by rw [sqrtTau_prime_pow hp]
      _ ≤ (3 / 2 : ℝ) ^ (j + 2) / ((p ^ (j + 2) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right
          (sqrt_nat_succ_le_three_halves_pow (j + 2)) (by positivity)
      _ = r ^ (j + 2) := by
        dsimp [r]
        rw [Nat.cast_pow, ← div_pow]
  have htail : Summable (fun j : ℕ =>
      sqrtTau (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)) :=
    (summable_nat_add_iff 2).2 (sqrtTau_local_summable hp)
  calc
    (∑' j : ℕ, sqrtTau (p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℝ)) ≤
        ∑' j : ℕ, r ^ (j + 2) := htail.tsum_le_tsum hpoint hmajor
    _ = r ^ 2 / (1 - r) := by
      rw [show (fun j : ℕ => r ^ (j + 2)) = fun j => r ^ 2 * r ^ j by
        funext j; rw [pow_add]; ring]
      rw [tsum_mul_left, (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq]
      ring
    _ ≤ 9 / (p : ℝ) ^ 2 := by
      dsimp [r]
      have hden : 0 < 1 - (3 / 2 : ℝ) / p := by
        rw [sub_pos]
        exact (div_lt_one hpR).2
          ((show (3 / 2 : ℝ) < 2 by norm_num).trans_le hpTwo)
      rw [div_le_iff₀ hden]
      have hpne : (p : ℝ) ≠ 0 := hpR.ne'
      field_simp [hpne]
      nlinarith

lemma sqrt_two_le_seventeen_twelfths :
    Real.sqrt 2 ≤ (17 / 12 : ℝ) := by
  rw [Real.sqrt_le_iff]
  norm_num

lemma sqrtTau_localFactor_le {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
      1 + (17 / 12 : ℝ) / p + 9 / (p : ℝ) ^ 2 := by
  rw [sqrtTau_local_split hp]
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hfirst := div_le_div_of_nonneg_right sqrt_two_le_seventeen_twelfths hpR.le
  have htail := sqrtTau_local_tail_le hp
  linarith

lemma primesBelow_succ_eq_primeIcc (N : ℕ) :
    (N + 1).primesBelow = (Finset.Icc 1 N).filter Nat.Prime := by
  ext p
  rw [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hpN⟩, hp⟩
  · rintro ⟨⟨_hp1, hpN⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hpN, hp⟩

lemma prime_inv_sq_le_correction {p : ℕ} (hp : p.Prime) :
    1 / (p : ℝ) ^ 2 ≤ (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) :=
    mul_pos hpR (sub_pos.mpr hpOne)
  simpa only [one_div] using
    (one_div_le_one_div_of_le hden (by nlinarith) :
      1 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)))

lemma sum_prime_inv_sq_le_one (N : ℕ) :
    (∑ p ∈ (N + 1).primesBelow, 1 / (p : ℝ) ^ 2) ≤ 1 := by
  rw [primesBelow_succ_eq_primeIcc]
  calc
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 1 / (p : ℝ) ^ 2) ≤
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
      apply Finset.sum_le_sum
      intro p hp
      exact prime_inv_sq_le_correction (Finset.mem_filter.mp hp).2
    _ ≤ 1 := Erdos448.prime_correction_sum_le_one N

lemma sqrtTau_eulerProduct_le_exp (N : ℕ) :
    (∏ p ∈ (N + 1).primesBelow,
      ∑' j : ℕ, sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
      Real.exp ((17 / 12 : ℝ) *
          (∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹) + 9) := by
  let S := (N + 1).primesBelow
  let u : ℕ → ℝ := fun p => (17 / 12 : ℝ) / p + 9 / (p : ℝ) ^ 2
  have hu : ∀ p ∈ S, 0 ≤ u p := by
    intro p hp
    dsimp [u]
    positivity
  have hfactor :
      (∏ p ∈ S, ∑' j : ℕ,
        sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
        ∏ p ∈ S, (1 + u p) := by
    apply Finset.prod_le_prod
    · intro p hp
      exact tsum_nonneg fun j =>
        div_nonneg (sqrtTau_nonneg _) (by positivity)
    · intro p hp
      simpa only [u, add_assoc] using
        (sqrtTau_localFactor_le (Nat.prime_of_mem_primesBelow hp))
  have hsum :
      (∑ p ∈ S, u p) ≤
        (17 / 12 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) + 9 := by
    have hsquare := sum_prime_inv_sq_le_one N
    calc
      (∑ p ∈ S, u p) =
          (17 / 12 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) +
            9 * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
        dsimp [u]
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        simp
      _ ≤ (17 / 12 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) + 9 * 1 := by
        gcongr
      _ = (17 / 12 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) + 9 := by ring
  calc
    (∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
        ∏ p ∈ S, (1 + u p) := hfactor
    _ ≤ Real.exp (∑ p ∈ S, u p) :=
      Erdos448.finite_product_one_add_le_exp_sum S u hu
    _ ≤ Real.exp ((17 / 12 : ℝ) *
        (∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹) + 9) := by
      exact Real.exp_le_exp.mpr hsum

noncomputable def sqrtTauEulerConstant : ℝ :=
  Real.exp ((17 / 12 : ℝ) * (meissel_mertens + 1) + 9)

theorem eventually_sqrtTau_eulerProduct_le :
    ∀ᶠ N : ℕ in atTop,
      (∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
        sqrtTauEulerConstant *
          (Real.log (N : ℝ)).rpow (17 / 12 : ℝ) := by
  filter_upwards [Erdos448.eventually_prime_reciprocal_sum_le_loglog_add_one,
      tendsto_log_coe_at_top.eventually_gt_atTop 0] with N hrec hlog
  have hraw := sqrtTau_eulerProduct_le_exp N
  have hsumEq :
      (∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹) =
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹ := by
    rw [primesBelow_succ_eq_primeIcc]
  calc
    (∏ p ∈ (N + 1).primesBelow,
        ∑' j : ℕ, sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ)) ≤
        Real.exp ((17 / 12 : ℝ) *
          (∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹) + 9) := hraw
    _ =
        Real.exp ((17 / 12 : ℝ) *
          (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) + 9) := by
      rw [hsumEq]
    _ ≤ Real.exp ((17 / 12 : ℝ) *
        (Real.log (Real.log (N : ℝ)) + meissel_mertens + 1) + 9) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = sqrtTauEulerConstant *
        (Real.log (N : ℝ)).rpow (17 / 12 : ℝ) := by
      unfold sqrtTauEulerConstant
      change Real.exp _ = Real.exp _ * (Real.log (N : ℝ)) ^ (17 / 12 : ℝ)
      rw [Real.rpow_def_of_pos hlog, ← Real.exp_add]
      congr 1
      ring

noncomputable def sqrtTauMeanConstant : ℝ :=
  (HalberstamScratch.explicitMassConstant (3 / 2) (3 / 2) + 1) *
    sqrtTauEulerConstant

theorem eventually_partialSum_sqrtTau_le :
    ∀ᶠ N : ℕ in atTop,
      HalberstamScratch.partialSum sqrtTau N ≤
        sqrtTauMeanConstant * (N : ℝ) *
          (Real.log (N : ℝ)).rpow (5 / 12 : ℝ) := by
  filter_upwards [eventually_sqrtTau_eulerProduct_le,
      eventually_ge_atTop (2 : ℕ),
      tendsto_log_coe_at_top.eventually_gt_atTop 0] with N heuler hN hlog
  have hHR := HalberstamComplete448.halberstam_richert_explicit
    sqrtTau sqrtTau_zero sqrtTau_one
    (fun {_m _n} hmn => sqrtTau_mul hmn) sqrtTau_nonneg
    (3 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun p hp j => sqrtTau_prime_pow_succ hp j) N hN
  have hcoeff :
      0 ≤ (HalberstamScratch.explicitMassConstant (3 / 2) (3 / 2) + 1) *
        (N : ℝ) / Real.log (N : ℝ) := by
    have hmass := HalberstamScratch.explicitMassConstant_nonneg
      (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    positivity
  calc
    HalberstamScratch.partialSum sqrtTau N ≤
        (HalberstamScratch.explicitMassConstant (3 / 2) (3 / 2) + 1) *
          (N : ℝ) / Real.log (N : ℝ) *
            ∏ p ∈ (N + 1).primesBelow,
              ∑' j : ℕ, sqrtTau (p ^ j) / ((p ^ j : ℕ) : ℝ) := hHR
    _ ≤ (HalberstamScratch.explicitMassConstant (3 / 2) (3 / 2) + 1) *
          (N : ℝ) / Real.log (N : ℝ) *
            (sqrtTauEulerConstant *
              (Real.log (N : ℝ)).rpow (17 / 12 : ℝ)) :=
      mul_le_mul_of_nonneg_left heuler hcoeff
    _ = sqrtTauMeanConstant * (N : ℝ) *
          (Real.log (N : ℝ)).rpow (5 / 12 : ℝ) := by
      unfold sqrtTauMeanConstant
      have hrpow :
          (Real.log (N : ℝ)).rpow (17 / 12 : ℝ) /
              Real.log (N : ℝ) =
            (Real.log (N : ℝ)).rpow (5 / 12 : ℝ) := by
        calc
          (Real.log (N : ℝ)).rpow (17 / 12 : ℝ) /
              Real.log (N : ℝ) =
              (Real.log (N : ℝ)).rpow (17 / 12 : ℝ) /
                (Real.log (N : ℝ)).rpow 1 := by
            congr 1
            exact (Real.rpow_one _).symm
          _ = (Real.log (N : ℝ)).rpow ((17 / 12 : ℝ) - 1) :=
            (Real.rpow_sub hlog (17 / 12 : ℝ) 1).symm
          _ = (Real.log (N : ℝ)).rpow (5 / 12 : ℝ) := by norm_num
      rw [show
        (HalberstamScratch.explicitMassConstant (3 / 2) (3 / 2) + 1) *
            (N : ℝ) / Real.log (N : ℝ) *
              (sqrtTauEulerConstant *
                (Real.log (N : ℝ)).rpow (17 / 12 : ℝ)) =
          ((HalberstamScratch.explicitMassConstant (3 / 2) (3 / 2) + 1) *
            sqrtTauEulerConstant) * (N : ℝ) *
              ((Real.log (N : ℝ)).rpow (17 / 12 : ℝ) /
                Real.log (N : ℝ)) by ring,
        hrpow]

lemma sqrt_one_add_log_le
    {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hN : 3 ≤ N) :
    Real.sqrt (1 + Real.log (n : ℝ)) ≤
      Real.sqrt 2 * (Real.log (N : ℝ)).rpow (1 / 2 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnNR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hlogle : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hnNR
  have hlogOne : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact Real.exp_one_lt_d9.le.trans
      ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans h3R)
  have hinside : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    linarith
  calc
    Real.sqrt (1 + Real.log (n : ℝ)) ≤
        Real.sqrt (2 * Real.log (N : ℝ)) := Real.sqrt_le_sqrt hinside
    _ = Real.sqrt 2 * Real.sqrt (Real.log (N : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = Real.sqrt 2 * (Real.log (N : ℝ)).rpow (1 / 2 : ℝ) := by
      congr 1
      change Real.sqrt (Real.log (N : ℝ)) =
        (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)
      exact Real.sqrt_eq_rpow _

theorem eventually_weighted_deficit_partialSum_le
    (D : ℕ → ℝ)
    (_hDnonneg : ∀ n, 0 ≤ D n)
    (hDle : ∀ n,
      D n ≤ sqrtTau n * Real.sqrt (1 + Real.log (n : ℝ))) :
    ∀ᶠ N : ℕ in atTop,
      HalberstamScratch.partialSum D N ≤
        (Real.sqrt 2 * sqrtTauMeanConstant) * (N : ℝ) *
          (Real.log (N : ℝ)).rpow (11 / 12 : ℝ) := by
  filter_upwards [eventually_partialSum_sqrtTau_le,
      eventually_ge_atTop (3 : ℕ)] with N hsqrt hN
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let w : ℝ := Real.sqrt 2 * (Real.log (N : ℝ)).rpow (1 / 2 : ℝ)
  have hw : 0 ≤ w := mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hlog.le _)
  have hsum : HalberstamScratch.partialSum D N ≤
      w * HalberstamScratch.partialSum sqrtTau N := by
    unfold HalberstamScratch.partialSum
    calc
      (∑ n ∈ Finset.Icc 1 N, D n) ≤
          ∑ n ∈ Finset.Icc 1 N, sqrtTau n * w := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := Finset.mem_Icc.mp hn
        exact (hDle n).trans (mul_le_mul_of_nonneg_left
          (sqrt_one_add_log_le hn'.1 hn'.2 hN) (sqrtTau_nonneg n))
      _ = w * ∑ n ∈ Finset.Icc 1 N, sqrtTau n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        ring
  calc
    HalberstamScratch.partialSum D N ≤
        w * HalberstamScratch.partialSum sqrtTau N := hsum
    _ ≤ w * (sqrtTauMeanConstant * (N : ℝ) *
        (Real.log (N : ℝ)).rpow (5 / 12 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt hw
    _ = (Real.sqrt 2 * sqrtTauMeanConstant) * (N : ℝ) *
        (Real.log (N : ℝ)).rpow (11 / 12 : ℝ) := by
      dsimp [w]
      have hrpow :
          (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) *
              (Real.log (N : ℝ)) ^ (5 / 12 : ℝ) =
            (Real.log (N : ℝ)) ^ (11 / 12 : ℝ) := by
        rw [← Real.rpow_add hlog]
        norm_num
      change Real.sqrt 2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) *
          (sqrtTauMeanConstant * (N : ℝ) *
            (Real.log (N : ℝ)) ^ (5 / 12 : ℝ)) =
        (Real.sqrt 2 * sqrtTauMeanConstant) * (N : ℝ) *
          (Real.log (N : ℝ)) ^ (11 / 12 : ℝ)
      calc
        _ = (Real.sqrt 2 * sqrtTauMeanConstant) * (N : ℝ) *
            ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ) *
              (Real.log (N : ℝ)) ^ (5 / 12 : ℝ)) := by ring
        _ = _ := by rw [hrpow]

theorem weighted_deficit_partialSum_isBigO
    (D : ℕ → ℝ)
    (hDnonneg : ∀ n, 0 ≤ D n)
    (hDle : ∀ n,
      D n ≤ sqrtTau n * Real.sqrt (1 + Real.log (n : ℝ))) :
    (fun N : ℕ => HalberstamScratch.partialSum D N) =O[atTop]
      (fun N : ℕ => (N : ℝ) *
        (Real.log (N : ℝ)).rpow (11 / 12 : ℝ)) := by
  refine IsBigO.of_bound (Real.sqrt 2 * sqrtTauMeanConstant) ?_
  filter_upwards [eventually_weighted_deficit_partialSum_le D hDnonneg hDle,
      eventually_ge_atTop (3 : ℕ)] with N hbound hN
  have hsum : 0 ≤ HalberstamScratch.partialSum D N :=
    Finset.sum_nonneg fun n hn => hDnonneg n
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hbase : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)).rpow (11 / 12 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hlog _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsum,
    abs_of_nonneg hbase]
  simpa [mul_assoc] using hbound

lemma rpow_eleven_twelfths_isLittleO_rpow_one :
    (fun x : ℝ => x.rpow (11 / 12 : ℝ)) =o[atTop]
      (fun x : ℝ => x.rpow 1) := by
  rw [isLittleO_iff_tendsto']
  · apply (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    convert Real.rpow_sub hx (11 / 12 : ℝ) 1 using 1 <;> norm_num
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hzero
    exact ((Real.rpow_pos_of_pos hx _).ne' hzero).elim

lemma weighted_mean_model_isLittleO :
    (fun N : ℕ => (N : ℝ) *
      (Real.log (N : ℝ)).rpow (11 / 12 : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ) * Real.log (N : ℝ)) := by
  have hlog := rpow_eleven_twelfths_isLittleO_rpow_one.comp_tendsto
    tendsto_log_coe_at_top
  have hlog' :
      (fun N : ℕ => (Real.log (N : ℝ)).rpow (11 / 12 : ℝ)) =o[atTop]
        (fun N : ℕ => Real.log (N : ℝ)) :=
    hlog.congr' (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun N => Real.rpow_one _)
  exact (isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul_isLittleO hlog'

theorem weighted_deficit_partialSum_isLittleO
    (D : ℕ → ℝ)
    (hDnonneg : ∀ n, 0 ≤ D n)
    (hDle : ∀ n,
      D n ≤ sqrtTau n * Real.sqrt (1 + Real.log (n : ℝ))) :
    (fun N : ℕ => HalberstamScratch.partialSum D N) =o[atTop]
      (fun N : ℕ => (N : ℝ) * Real.log (N : ℝ)) :=
  (weighted_deficit_partialSum_isBigO D hDnonneg hDle).trans_isLittleO
    weighted_mean_model_isLittleO

noncomputable def tauSum (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ)

lemma tauSum_eq_floorSum (X : ℕ) :
    tauSum X = ∑ d ∈ Finset.Ioc 0 X, ((X / d : ℕ) : ℝ) := by
  rw [tauSum, show Finset.Icc 1 X = Finset.Ioc 0 X by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega]
  norm_cast
  simpa only [ArithmeticFunction.sigma_zero_apply] using
    ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div X

lemma mul_harmonic_eq (X : ℕ) :
    (X : ℝ) * (harmonic X : ℝ) =
      ∑ d ∈ Finset.Ioc 0 X, (X : ℝ) / d := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [Finset.mul_sum,
    show Finset.Icc 1 X = Finset.Ioc 0 X by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega]
  simp only [div_eq_mul_inv]

lemma floorSum_le_mul_harmonic (X : ℕ) :
    (∑ d ∈ Finset.Ioc 0 X, ((X / d : ℕ) : ℝ)) ≤
      (X : ℝ) * (harmonic X : ℝ) := by
  rw [mul_harmonic_eq]
  exact Finset.sum_le_sum fun _ _ => Nat.cast_div_le

lemma mul_harmonic_le_floorSum_add (X : ℕ) :
    (X : ℝ) * (harmonic X : ℝ) ≤
      (∑ d ∈ Finset.Ioc 0 X, ((X / d : ℕ) : ℝ)) + X := by
  rw [mul_harmonic_eq]
  calc
    ∑ d ∈ Finset.Ioc 0 X, (X : ℝ) / d
        ≤ ∑ d ∈ Finset.Ioc 0 X, (((X / d : ℕ) : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
          exact le_of_lt <| by
            rw [div_lt_iff₀ (Nat.cast_pos.mpr hdpos)]
            norm_cast
            simpa [mul_comm] using Nat.lt_mul_div_succ X hdpos
    _ = (∑ d ∈ Finset.Ioc 0 X, ((X / d : ℕ) : ℝ)) + X := by
      simp [Finset.sum_add_distrib]

lemma tauSum_sub_mul_harmonic_isBigO :
    (fun X : ℕ => tauSum X - (X : ℝ) * (harmonic X : ℝ))
      =O[atTop] (fun X : ℕ => (X : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun X => ?_)
  simp only [Real.norm_eq_abs, one_mul]
  nth_rewrite 2 [abs_of_nonneg (Nat.cast_nonneg X)]
  rw [tauSum_eq_floorSum]
  have hle := floorSum_le_mul_harmonic X
  have hlt := mul_harmonic_le_floorSum_add X
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

lemma natCast_isLittleO_natCast_mul_log :
    (fun X : ℕ => (X : ℝ)) =o[atTop]
      (fun X : ℕ => (X : ℝ) * Real.log X) := by
  have hlog : (fun _ : ℕ => (1 : ℝ)) =o[atTop]
      (fun X : ℕ => Real.log X) := by
    rw [Asymptotics.isLittleO_const_left]
    right
    have ht := tendsto_norm_atTop_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact ht.congr' (Filter.Eventually.of_forall fun _ => rfl)
  simpa only [mul_one] using
    (Asymptotics.isBigO_refl (fun X : ℕ => (X : ℝ)) atTop).mul_isLittleO hlog

lemma harmonic_isEquivalent_log :
    (fun X : ℕ => (harmonic X : ℝ)) ~[atTop]
      (fun X : ℕ => Real.log X) := by
  apply Asymptotics.IsLittleO.isEquivalent
  exact (Real.tendsto_harmonic_sub_log.isBigO_one ℝ).trans_isLittleO
    ((Real.isLittleO_const_log_atTop (c := (1 : ℝ))).comp_tendsto
      tendsto_natCast_atTop_atTop)

theorem tauSum_isEquivalent :
    (fun X : ℕ => tauSum X) ~[atTop]
      (fun X : ℕ => (X : ℝ) * Real.log X) := by
  have hmain :
      (fun X : ℕ => (X : ℝ) * (harmonic X : ℝ)) ~[atTop]
        (fun X : ℕ => (X : ℝ) * Real.log X) :=
    (Asymptotics.IsEquivalent.refl :
      (fun X : ℕ => (X : ℝ)) ~[atTop] (fun X : ℕ => (X : ℝ))).mul
        harmonic_isEquivalent_log
  rw [Asymptotics.IsEquivalent]
  have herr :
      (fun X : ℕ => tauSum X - (X : ℝ) * (harmonic X : ℝ))
        =o[atTop] (fun X : ℕ => (X : ℝ) * Real.log X) :=
    tauSum_sub_mul_harmonic_isBigO.trans_isLittleO
      natCast_isLittleO_natCast_mul_log
  have hsum := herr.add hmain.isLittleO
  refine hsum.congr' ?_ (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards with X
  simp only [Pi.sub_apply]
  ring

noncomputable def statisticSum (G : ℕ → ℝ) (X : ℕ) : ℝ :=
  HalberstamScratch.partialSum G X

theorem statisticSum_isEquivalent_of_weighted_sqrtTau_deficit
    (G : ℕ → ℝ)
    (hdef_nonneg : ∀ n, 0 ≤ (n.divisors.card : ℝ) - G n)
    (hdef_le : ∀ n,
      (n.divisors.card : ℝ) - G n ≤
        sqrtTau n * Real.sqrt (1 + Real.log (n : ℝ))) :
    (fun X : ℕ => statisticSum G X) ~[atTop]
      (fun X : ℕ => (X : ℝ) * Real.log X) := by
  let D : ℕ → ℝ := fun n => (n.divisors.card : ℝ) - G n
  have hDsmall :
      (fun X : ℕ => HalberstamScratch.partialSum D X) =o[atTop]
        (fun X : ℕ => (X : ℝ) * Real.log X) :=
    weighted_deficit_partialSum_isLittleO D hdef_nonneg hdef_le
  have hsub := tauSum_isEquivalent.sub_isLittleO hDsmall
  refine hsub.congr_left (Filter.Eventually.of_forall ?_)
  intro X
  simp only [Pi.sub_apply]
  unfold statisticSum tauSum HalberstamScratch.partialSum D
  rw [Finset.sum_sub_distrib]
  ring

end Erdos673Mean

end

/-! ### Upstream module `Util/Density.lean` -/

section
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

/-! ### Upstream module `ErdosProblems/Erdos673.lean` -/

section
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
This is a Lean formalization of a solution to Erdős Problem 673.
https://www.erdosproblems.com/forum/thread/673

Informal authors:
- Paul Erdős
- Gérald Tenenbaum

Formal authors:
- Codex
- GPT-5.6 Sol

URLs:
- https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos673.md
-/
/-
Erdős Problem 673.

The mathematical proof, including the correction that Tao's lower bound
requires a divisor `m > 1`, is documented in `tex/673.tex`.
-/

open _root_.Filter _root_.Finset _root_.Set _root_.Asymptotics

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The increasing enumeration of the positive divisors of `n`. -/
def divisorSequence (n : ℕ) : Fin n.divisors.card ↪o ℕ :=
  n.divisors.orderEmbOfFin rfl

/-- Short internal name for the ordered divisor enumeration. -/
abbrev orderedDivisor := divisorSequence

/-- The sum of the ratios of consecutive divisors from Erdős Problem 673.
For `n = 0` the divisor finset is empty and the sum is zero. -/
def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((divisorSequence n ⟨i.1, by omega⟩ : ℕ) : ℝ) /
      ((divisorSequence n ⟨i.1 + 1, by omega⟩ : ℕ) : ℝ)

/-- The source-faithful meaning of tending to infinity for almost all
natural numbers. -/
def TendsToInfinityAlmostAll (f : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, {n : ℕ | C < f n}.HasDensity 1

/-- The summatory function in Problem 673. -/
def GSum (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, G n

/-- Positive integers with fewer than `r` prime factors counted with
multiplicity. -/
def omegaLow (r : ℕ) : Set ℕ :=
  {n | n ≠ 0 ∧ ArithmeticFunction.cardFactors n < r}

lemma divisorSequence_mem (n : ℕ) (i : Fin n.divisors.card) :
    divisorSequence n i ∈ n.divisors :=
  Finset.orderEmbOfFin_mem n.divisors rfl i

lemma divisorSequence_pos (n : ℕ) (i : Fin n.divisors.card) :
    0 < divisorSequence n i :=
  Nat.pos_of_mem_divisors (divisorSequence_mem n i)

lemma card_divisors_pos {n : ℕ} (hn : n ≠ 0) : 0 < n.divisors.card :=
  Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)

/-- The first term of the increasing divisor sequence is one. -/
lemma divisorSequence_zero {n : ℕ} (hn : n ≠ 0) :
    divisorSequence n ⟨0, card_divisors_pos hn⟩ = 1 := by
  rw [divisorSequence, Finset.orderEmbOfFin_zero rfl (card_divisors_pos hn)]
  apply (Finset.min'_eq_iff _ _ _).2
  refine ⟨Nat.one_mem_divisors.mpr hn, ?_⟩
  intro d hd
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))

/-- The final term of the increasing divisor sequence is `n`. -/
lemma divisorSequence_last {n : ℕ} (hn : n ≠ 0) :
    divisorSequence n
      ⟨n.divisors.card - 1,
        Nat.sub_lt (card_divisors_pos hn) (Nat.succ_pos 0)⟩ = n := by
  rw [divisorSequence, Finset.orderEmbOfFin_last rfl (card_divisors_pos hn)]
  apply (Finset.max'_eq_iff _ _ _).2
  exact ⟨Nat.mem_divisors_self n hn, fun d hd ↦ Nat.divisor_le hd⟩

lemma G_nonneg (n : ℕ) : 0 ≤ G n := by
  unfold G
  exact Finset.sum_nonneg fun i _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every consecutive-divisor ratio is at most one. -/
lemma G_le_card_divisors (n : ℕ) : G n ≤ (n.divisors.card : ℝ) := by
  unfold G
  calc
    (∑ i : Fin (n.divisors.card - 1),
        ((divisorSequence n ⟨i.1, by omega⟩ : ℕ) : ℝ) /
          ((divisorSequence n ⟨i.1 + 1, by omega⟩ : ℕ) : ℝ))
        ≤ ∑ _i : Fin (n.divisors.card - 1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _hi
          have hlt :
              divisorSequence n ⟨i.1, by omega⟩ <
                divisorSequence n ⟨i.1 + 1, by omega⟩ :=
            (divisorSequence n).strictMono (by simp)
          have hpos :
              (0 : ℝ) < divisorSequence n ⟨i.1 + 1, by omega⟩ := by
            exact_mod_cast divisorSequence_pos n ⟨i.1 + 1, by omega⟩
          exact (div_le_one hpos).2 (by exact_mod_cast hlt.le)
    _ = (n.divisors.card - 1 : ℕ) := by simp
    _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast Nat.sub_le _ _

lemma orderedDivisor_dvd (n : ℕ) (i : Fin n.divisors.card) :
    orderedDivisor n i ∣ n :=
  Nat.dvd_of_mem_divisors (divisorSequence_mem n i)

lemma orderedDivisor_pos {n : ℕ} (hn : n ≠ 0) (i : Fin n.divisors.card) :
    0 < orderedDivisor n i :=
  Nat.pos_of_dvd_of_pos (orderedDivisor_dvd n i) (Nat.pos_of_ne_zero hn)

@[simp] lemma orderedDivisor_zero {n : ℕ} (hn : n ≠ 0) :
    orderedDivisor n ⟨0, card_divisors_pos hn⟩ = 1 :=
  divisorSequence_zero hn

@[simp] lemma orderedDivisor_last {n : ℕ} (hn : n ≠ 0) :
    orderedDivisor n ⟨n.divisors.card - 1,
      Nat.sub_lt (card_divisors_pos hn) Nat.zero_lt_one⟩ = n :=
  divisorSequence_last hn

noncomputable def divisorIndex (n d : ℕ) (hd : d ∈ n.divisors) :
    Fin n.divisors.card :=
  (n.divisors.orderIsoOfFin rfl).symm ⟨d, hd⟩

@[simp] lemma orderedDivisor_divisorIndex (n d : ℕ) (hd : d ∈ n.divisors) :
    orderedDivisor n (divisorIndex n d hd) = d := by
  exact congrArg Subtype.val
    ((n.divisors.orderIsoOfFin rfl).apply_symm_apply ⟨d, hd⟩)

lemma divisorIndex_lt_card_sub_one {n d : ℕ} (hn : n ≠ 0)
    (hd : d ∈ n.divisors) (hdn : d < n) :
    (divisorIndex n d hd : ℕ) < n.divisors.card - 1 := by
  have hlt :
      orderedDivisor n (divisorIndex n d hd) <
        orderedDivisor n ⟨n.divisors.card - 1,
          Nat.sub_lt (card_divisors_pos hn) Nat.zero_lt_one⟩ := by
    rw [orderedDivisor_divisorIndex, orderedDivisor_last hn]
    exact hdn
  exact ((orderedDivisor n).lt_iff_lt).mp hlt

lemma orderedDivisor_succ_le_of_le {n e : ℕ} (_hn : n ≠ 0)
    (i : Fin (n.divisors.card - 1)) (he : e ∈ n.divisors)
    (hde : orderedDivisor n ⟨i, by omega⟩ < e) :
    orderedDivisor n ⟨i + 1, by omega⟩ ≤ e := by
  let j := divisorIndex n e he
  have hij : (⟨i, by omega⟩ : Fin n.divisors.card) < j := by
    apply ((orderedDivisor n).lt_iff_lt).mp
    simpa [j] using hde
  have hij' : (⟨i + 1, by omega⟩ : Fin n.divisors.card) ≤ j := hij
  simpa [j] using (orderedDivisor n).monotone hij'

lemma ratio_pos {n : ℕ} (hn : n ≠ 0) (i : Fin (n.divisors.card - 1)) :
    0 < (orderedDivisor n ⟨i, by omega⟩ : ℝ) /
      orderedDivisor n ⟨i + 1, by omega⟩ := by
  exact div_pos (by exact_mod_cast orderedDivisor_pos hn ⟨i, by omega⟩)
    (by exact_mod_cast orderedDivisor_pos hn ⟨i + 1, by omega⟩)

lemma quotient_ne_zero {n m : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) :
    n / m ≠ 0 := by
  intro hq
  have hmul := Nat.div_mul_cancel hmn
  rw [hq, zero_mul] at hmul
  exact hn hmul.symm

lemma divisor_quotient_lt {n m d : ℕ} (hn : n ≠ 0) (hm : 1 < m)
    (hmn : m ∣ n) (hd : d ∈ (n / m).divisors) : d < n := by
  have hqpos : 0 < n / m := Nat.pos_of_ne_zero (quotient_ne_zero hn hmn)
  have hdle : d ≤ n / m :=
    Nat.le_of_dvd hqpos (Nat.dvd_of_mem_divisors hd)
  have hmul : n / m * m = n := Nat.div_mul_cancel hmn
  have hq_lt : n / m < n / m * m := by nlinarith
  exact hdle.trans_lt (hq_lt.trans_eq hmul)

lemma quotient_divisor_mem {n m d : ℕ} (hn : n ≠ 0) (hmn : m ∣ n)
    (hd : d ∈ (n / m).divisors) : d ∈ n.divisors := by
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨hd.1.trans ⟨m, (Nat.div_mul_cancel hmn).symm⟩, hn⟩

lemma mul_quotient_divisor_mem {n m d : ℕ} (hn : n ≠ 0) (hmn : m ∣ n)
    (hd : d ∈ (n / m).divisors) : d * m ∈ n.divisors := by
  rw [Nat.mem_divisors] at hd ⊢
  rcases hd.1 with ⟨c, hc⟩
  refine ⟨⟨c, ?_⟩, hn⟩
  calc
    n = n / m * m := (Nat.div_mul_cancel hmn).symm
    _ = (d * c) * m := by rw [hc]
    _ = d * m * c := by ac_rfl

lemma tao_pointwise {n m d : ℕ} (hn : n ≠ 0) (hm : 1 < m)
    (hmn : m ∣ n) (hd : d ∈ (n / m).divisors) :
    ∃ i : Fin (n.divisors.card - 1),
      orderedDivisor n ⟨i, by omega⟩ = d ∧
        (1 : ℝ) / m ≤
          (orderedDivisor n ⟨i, by omega⟩ : ℝ) /
            orderedDivisor n ⟨i + 1, by omega⟩ := by
  have hdN : d ∈ n.divisors := quotient_divisor_mem hn hmn hd
  have hdn : d < n := divisor_quotient_lt hn hm hmn hd
  let i : Fin (n.divisors.card - 1) :=
    ⟨divisorIndex n d hdN, divisorIndex_lt_card_sub_one hn hdN hdn⟩
  refine ⟨i, by simp [i], ?_⟩
  have hdpos : 0 < d :=
    Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero (quotient_ne_zero hn hmn))
  have himem : d * m ∈ n.divisors := mul_quotient_divisor_mem hn hmn hd
  have hilt : orderedDivisor n ⟨i, by omega⟩ < d * m := by
    change orderedDivisor n (divisorIndex n d hdN) < d * m
    rw [orderedDivisor_divisorIndex]
    nlinarith
  have hsucc : orderedDivisor n ⟨i + 1, by omega⟩ ≤ d * m :=
    orderedDivisor_succ_le_of_le hn i himem hilt
  have hsuccpos : (0 : ℝ) < orderedDivisor n ⟨i + 1, by omega⟩ := by
    exact_mod_cast orderedDivisor_pos hn ⟨i + 1, by omega⟩
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
  calc
    (1 : ℝ) / m = (d : ℝ) / (d * m) := by field_simp
    _ ≤ (d : ℝ) / orderedDivisor n ⟨i + 1, by omega⟩ := by
      exact div_le_div_of_nonneg_left hdposR.le hsuccpos
        (by exact_mod_cast hsucc)
    _ = (orderedDivisor n ⟨i, by omega⟩ : ℝ) /
        orderedDivisor n ⟨i + 1, by omega⟩ := by simp [i]

/-- Tao's lower comparison, with the necessary hypothesis `m > 1`. -/
theorem tao_lower_bound {n m : ℕ} (hn : n ≠ 0) (hm : 1 < m)
    (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n := by
  classical
  let f : (n / m).divisors → Fin (n.divisors.card - 1) := fun d ↦
    ⟨divisorIndex n d (quotient_divisor_mem hn hmn d.property),
      divisorIndex_lt_card_sub_one hn
        (quotient_divisor_mem hn hmn d.property)
        (divisor_quotient_lt hn hm hmn d.property)⟩
  have hf_value (d : (n / m).divisors) :
      orderedDivisor n ⟨f d, by omega⟩ = d := by simp [f]
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    let g : Fin (n.divisors.card - 1) → ℕ := fun i ↦
      orderedDivisor n ⟨i, by omega⟩
    have hg := congrArg g hab
    simpa [g, hf_value] using hg
  have hf_bound (d : (n / m).divisors) :
      (1 : ℝ) / m ≤
        (orderedDivisor n ⟨f d, by omega⟩ : ℝ) /
          orderedDivisor n ⟨f d + 1, by omega⟩ := by
    obtain ⟨i, hi, hibound⟩ := tao_pointwise hn hm hmn d.property
    have hw : (⟨i, by omega⟩ : Fin n.divisors.card) =
        ⟨f d, by omega⟩ := by
      apply (orderedDivisor n).injective
      rw [hi, hf_value]
    have hif : i = f d := by
      apply Fin.ext
      simpa using congrArg Fin.val hw
    simpa [hif] using hibound
  calc
    ((n / m).divisors.card : ℝ) / m =
        ∑ _d : (n / m).divisors, (1 : ℝ) / m := by simp [div_eq_mul_inv]
    _ ≤ ∑ d : (n / m).divisors,
        (orderedDivisor n ⟨f d, by omega⟩ : ℝ) /
          orderedDivisor n ⟨f d + 1, by omega⟩ := by
      exact Finset.sum_le_sum fun d _ ↦ hf_bound d
    _ = ∑ i ∈ Finset.image f Finset.univ,
        (orderedDivisor n ⟨i, by omega⟩ : ℝ) /
          orderedDivisor n ⟨i + 1, by omega⟩ := by
      rw [Finset.sum_image]
      exact fun a _ b _ hab ↦ hf_inj hab
    _ ≤ ∑ i : Fin (n.divisors.card - 1),
        (orderedDivisor n ⟨i, by omega⟩ : ℝ) /
          orderedDivisor n ⟨i + 1, by omega⟩ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
        (fun i _ _ ↦ (ratio_pos hn i).le)
    _ = G n := rfl

noncomputable def orderedLog (n i : ℕ) : ℝ :=
  if hi : i < n.divisors.card then
    Real.log (orderedDivisor n ⟨i, hi⟩) else 0

lemma orderedLog_eq {n i : ℕ} (hi : i < n.divisors.card) :
    orderedLog n i = Real.log (orderedDivisor n ⟨i, hi⟩) := by
  simp [orderedLog, hi]

lemma sum_range_succ_sub (u : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (u (i + 1) - u i) = u k - u 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma log_ratio_eq_orderedLog_sub {n : ℕ} (hn : n ≠ 0)
    (i : Fin (n.divisors.card - 1)) :
    Real.log ((orderedDivisor n ⟨i + 1, by omega⟩ : ℝ) /
        orderedDivisor n ⟨i, by omega⟩) =
      orderedLog n (i + 1) - orderedLog n i := by
  rw [Real.log_div]
  · rw [orderedLog_eq (by omega), orderedLog_eq (by omega)]
  · exact_mod_cast Nat.ne_of_gt (orderedDivisor_pos hn ⟨i + 1, by omega⟩)
  · exact_mod_cast Nat.ne_of_gt (orderedDivisor_pos hn ⟨i, by omega⟩)

lemma sum_log_ratios {n : ℕ} (hn : n ≠ 0) :
    ∑ i : Fin (n.divisors.card - 1),
        Real.log ((orderedDivisor n ⟨i + 1, by omega⟩ : ℝ) /
          orderedDivisor n ⟨i, by omega⟩) = Real.log n := by
  calc
    ∑ i : Fin (n.divisors.card - 1),
        Real.log ((orderedDivisor n ⟨i + 1, by omega⟩ : ℝ) /
          orderedDivisor n ⟨i, by omega⟩) =
        ∑ i : Fin (n.divisors.card - 1),
          (orderedLog n (i + 1) - orderedLog n i) := by
      exact Finset.sum_congr rfl fun i _ ↦ log_ratio_eq_orderedLog_sub hn i
    _ = ∑ i ∈ Finset.range (n.divisors.card - 1),
          (orderedLog n (i + 1) - orderedLog n i) := by
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ orderedLog n (i + 1) - orderedLog n i))
          (n.divisors.card - 1)
    _ = orderedLog n (n.divisors.card - 1) - orderedLog n 0 :=
      sum_range_succ_sub (orderedLog n) (n.divisors.card - 1)
    _ = Real.log n := by
      rw [orderedLog_eq (Nat.sub_lt (card_divisors_pos hn) Nat.zero_lt_one),
        orderedLog_eq (card_divisors_pos hn), orderedDivisor_last hn,
        orderedDivisor_zero hn, Nat.cast_one, Real.log_one, sub_zero]

lemma one_sub_ratio_le_log_ratio {n : ℕ} (hn : n ≠ 0)
    (i : Fin (n.divisors.card - 1)) :
    1 - (orderedDivisor n ⟨i, by omega⟩ : ℝ) /
        orderedDivisor n ⟨i + 1, by omega⟩ ≤
      Real.log ((orderedDivisor n ⟨i + 1, by omega⟩ : ℝ) /
        orderedDivisor n ⟨i, by omega⟩) := by
  have hcur : (0 : ℝ) < orderedDivisor n ⟨i, by omega⟩ := by
    exact_mod_cast orderedDivisor_pos hn ⟨i, by omega⟩
  have hnxt : (0 : ℝ) < orderedDivisor n ⟨i + 1, by omega⟩ := by
    exact_mod_cast orderedDivisor_pos hn ⟨i + 1, by omega⟩
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hnxt hcur)
  convert h using 1
  all_goals field_simp

lemma card_sub_G_eq {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ℝ) - G n =
      1 + ∑ i : Fin (n.divisors.card - 1),
        (1 - (orderedDivisor n ⟨i, by omega⟩ : ℝ) /
          orderedDivisor n ⟨i + 1, by omega⟩) := by
  rw [G, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hc : 1 ≤ n.divisors.card := card_divisors_pos hn
  rw [Nat.cast_sub hc]
  ring

/-- The total deficit from the divisor count telescopes logarithmically. -/
theorem logarithmic_deficit_bound {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ℝ) - G n ≤ 1 + Real.log n := by
  rw [card_sub_G_eq hn]
  gcongr
  calc
    ∑ i : Fin (n.divisors.card - 1),
        (1 - (orderedDivisor n ⟨i, by omega⟩ : ℝ) /
          orderedDivisor n ⟨i + 1, by omega⟩) ≤
        ∑ i : Fin (n.divisors.card - 1),
          Real.log ((orderedDivisor n ⟨i + 1, by omega⟩ : ℝ) /
            orderedDivisor n ⟨i, by omega⟩) := by
      exact Finset.sum_le_sum fun i _ ↦ one_sub_ratio_le_log_ratio hn i
    _ = Real.log n := sum_log_ratios hn

/-- The elementary inequality `1 + ∑ eᵢ ≤ ∏ (eᵢ + 1)`. -/
lemma one_add_sum_le_prod_succ {α : Type*}
    (s : Finset α) (e : α → ℕ) :
    1 + ∑ a ∈ s, e a ≤ ∏ a ∈ s, (e a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hprod : 1 + ∑ x ∈ s, e x ≤ ∏ x ∈ s, (e x + 1) := ih
      have hsum : 0 ≤ ∑ x ∈ s, e x := Nat.zero_le _
      nlinarith

/-- The divisor count is at least one plus the number of prime factors
counted with multiplicity. -/
lemma cardFactors_add_one_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.cardFactors n + 1 ≤ n.divisors.card := by
  rw [Nat.card_divisors hn,
    ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization]
  simpa [add_comm] using
    one_add_sum_le_prod_succ n.primeFactors n.factorization

/-- Removing one prime factor lowers `Ω` by exactly one. -/
lemma cardFactors_div_prime_add_one {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpn : p ∣ n) :
    ArithmeticFunction.cardFactors (n / p) + 1 =
      ArithmeticFunction.cardFactors n := by
  have hq : n / p ≠ 0 := by
    intro hzero
    apply hn
    rw [← Nat.mul_div_cancel' hpn, hzero, mul_zero]
  conv_rhs => rw [← Nat.mul_div_cancel' hpn]
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq,
    ArithmeticFunction.cardFactors_apply_prime hp]
  omega

/-- A prime quotient has at least `Ω(n)` divisors. -/
lemma cardFactors_le_card_divisors_div_prime {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpn : p ∣ n) :
    ArithmeticFunction.cardFactors n ≤ (n / p).divisors.card := by
  have hq : n / p ≠ 0 := by
    intro hzero
    apply hn
    rw [← Nat.mul_div_cancel' hpn, hzero, mul_zero]
  rw [← cardFactors_div_prime_add_one hn hp hpn]
  exact cardFactors_add_one_le_card_divisors hq

def primePrefix (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter Nat.Prime

def avoidsPrimePrefix (M : ℕ) : Set ℕ :=
  {n | ∀ p ∈ primePrefix M, ¬ p ∣ n}

private def densityRatio (A : Set ℕ) (N : ℕ) : ℝ :=
  ((Finset.filter (fun n ↦ n ∈ A) (Finset.range N)).card : ℝ) / N

private lemma densityRatio_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ densityRatio A N := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma densityRatio_mono {A B : Set ℕ} (hAB : A ⊆ B) (N : ℕ) :
    densityRatio A N ≤ densityRatio B N := by
  unfold densityRatio
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hAB hn.2⟩)

lemma naturalDensity_zero_mono {A B : Set ℕ} (hAB : A ⊆ B)
    (hB : Erdos459.has_natural_density B 0) :
    Erdos459.has_natural_density A 0 := by
  rw [Erdos459.has_natural_density] at hB ⊢
  change Tendsto (densityRatio A) atTop (nhds 0)
  change Tendsto (densityRatio B) atTop (nhds 0) at hB
  exact squeeze_zero (densityRatio_nonneg A) (densityRatio_mono hAB) hB

lemma naturalDensity_zero_union {A B : Set ℕ}
    (hA : Erdos459.has_natural_density A 0)
    (hB : Erdos459.has_natural_density B 0) :
    Erdos459.has_natural_density (A ∪ B) 0 := by
  have hdiff : Erdos459.has_natural_density (B \ A) 0 :=
    naturalDensity_zero_mono Set.sdiff_subset hB
  have hdisj : Disjoint A (B \ A) := Set.disjoint_sdiff_right
  simpa [Set.union_sdiff_self] using
    Erdos459.density_disjoint_union A (B \ A) 0 0 hA hdiff hdisj

lemma naturalDensity_zero_biUnion {α : Type*} (s : Finset α) (A : α → Set ℕ)
    (hA : ∀ a ∈ s, Erdos459.has_natural_density (A a) 0) :
    Erdos459.has_natural_density (⋃ a ∈ s, A a) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Erdos459.has_natural_density]
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact naturalDensity_zero_union (hA a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hA b (Finset.mem_insert_of_mem hb))

lemma naturalDensity_union_zero_right {A Z : Set ℕ} {d : ℝ}
    (hA : Erdos459.has_natural_density A d)
    (hZ : Erdos459.has_natural_density Z 0) :
    Erdos459.has_natural_density (A ∪ Z) d := by
  have hdiff : Erdos459.has_natural_density (Z \ A) 0 :=
    naturalDensity_zero_mono Set.sdiff_subset hZ
  have hdisj : Disjoint A (Z \ A) := Set.disjoint_sdiff_right
  simpa [Set.union_sdiff_self] using
    Erdos459.density_disjoint_union A (Z \ A) d 0 hA hdiff hdisj

private lemma primeAvoidanceDensity_nonneg (M : ℕ) :
    0 ≤ ∏ p ∈ primePrefix M, (1 - 1 / (p : ℝ)) := by
  apply Finset.prod_nonneg
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  exact sub_nonneg.mpr (by
    simpa [one_div] using inv_le_one_of_one_le₀ hpone)

private lemma primeAvoidanceDensity_le_bound (M : ℕ) :
    (∏ p ∈ primePrefix M, (1 - 1 / (p : ℝ))) ≤
      (∏ p ∈ primePrefix M, (1 - 1 / (p : ℝ))) *
        (1 + ∑ p ∈ primePrefix M, (1 / (p - 1 : ℝ))) := by
  have hsum : 0 ≤ ∑ p ∈ primePrefix M, (1 / (p - 1 : ℝ)) := by
    apply Finset.sum_nonneg
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpcast : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    exact one_div_nonneg.mpr (sub_pos.mpr hpcast).le
  nth_rw 1 [← mul_one (∏ p ∈ primePrefix M, (1 - 1 / (p : ℝ)))]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (primeAvoidanceDensity_nonneg M)

lemma naturalDensity_zero_of_primePrefix_covers (B : Set ℕ)
    (hcover : ∀ M, ∃ Z : Set ℕ,
      Erdos459.has_natural_density Z 0 ∧ B ⊆ avoidsPrimePrefix M ∪ Z) :
    Erdos459.has_natural_density B 0 := by
  rw [Erdos459.has_natural_density, Metric.tendsto_nhds]
  change ∀ ε > 0, ∀ᶠ N in atTop, dist (densityRatio B N) 0 < ε
  intro ε hε
  let bound : ℕ → ℝ := fun M ↦
    (∏ p ∈ primePrefix M, (1 - 1 / (p : ℝ))) *
      (1 + ∑ p ∈ primePrefix M, (1 / (p - 1 : ℝ)))
  have hbound : Tendsto bound atTop (nhds 0) := by
    simpa [bound, primePrefix] using Erdos459.density_bound_tends_to_zero
  have hevent : ∀ᶠ M in atTop, dist (bound M) 0 < ε / 2 :=
    (Metric.tendsto_nhds.mp hbound) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := hevent.exists
  obtain ⟨Z, hZ, hBZ⟩ := hcover M
  let d : ℝ := ∏ p ∈ primePrefix M, (1 - 1 / (p : ℝ))
  have hAd : Erdos459.has_natural_density (avoidsPrimePrefix M) d := by
    simpa [avoidsPrimePrefix, d, primePrefix] using
      Erdos459.density_no_prime (primePrefix M) (fun p hp ↦
        (Finset.mem_filter.mp hp).2)
  have hAZ : Erdos459.has_natural_density (avoidsPrimePrefix M ∪ Z) d :=
    naturalDensity_union_zero_right hAd hZ
  rw [Erdos459.has_natural_density] at hAZ
  change Tendsto (densityRatio (avoidsPrimePrefix M ∪ Z)) atTop (nhds d) at hAZ
  have hAZevent : ∀ᶠ N in atTop,
      dist (densityRatio (avoidsPrimePrefix M ∪ Z) N) d < ε / 2 :=
    (Metric.tendsto_nhds.mp hAZ) (ε / 2) (half_pos hε)
  have hdlt : d < ε / 2 := by
    have hdle : d ≤ bound M := by
      simpa [d, bound] using primeAvoidanceDensity_le_bound M
    have hbabs : |bound M| < ε / 2 := by simpa [Real.dist_eq] using hM
    exact hdle.trans_lt ((le_abs_self (bound M)).trans_lt hbabs)
  filter_upwards [hAZevent] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityRatio_nonneg B N)]
  have hmono := densityRatio_mono hBZ N
  have hupper : densityRatio (avoidsPrimePrefix M ∪ Z) N < d + ε / 2 := by
    rw [Real.dist_eq] at hN
    linarith [le_abs_self (densityRatio (avoidsPrimePrefix M ∪ Z) N - d)]
  linarith

/-- For each fixed `r`, positive integers with `Ω(n) < r` have density zero. -/
theorem omegaLow_hasNaturalDensity_zero (r : ℕ) :
    Erdos459.has_natural_density (omegaLow r) 0 := by
  induction r with
  | zero =>
      have hempty : omegaLow 0 = ∅ := by ext n; simp [omegaLow]
      rw [hempty]
      simp [Erdos459.has_natural_density]
  | succ r ih =>
      apply naturalDensity_zero_of_primePrefix_covers
      intro M
      let scaled : ℕ → Set ℕ := fun p ↦
        {n | ∃ a ∈ omegaLow r, n = p * a}
      let Z : Set ℕ := ⋃ p ∈ primePrefix M, scaled p
      refine ⟨Z, ?_, ?_⟩
      · apply naturalDensity_zero_biUnion
        intro p hp
        have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
        simpa [scaled] using
          Erdos459.density_scaled (omegaLow r) 0 p hpprime.pos ih
      · intro n hn
        by_cases hav : ∀ p ∈ primePrefix M, ¬ p ∣ n
        · exact Or.inl hav
        · right
          push Not at hav
          obtain ⟨p, hpS, hpn⟩ := hav
          refine Set.mem_iUnion_of_mem p (Set.mem_iUnion_of_mem hpS ?_)
          refine ⟨n / p, ?_, (Nat.mul_div_cancel' hpn).symm⟩
          have hpprime : p.Prime := (Finset.mem_filter.mp hpS).2
          have hq0 : n / p ≠ 0 := by
            intro hzero
            exact hn.1 (by rw [← Nat.mul_div_cancel' hpn, hzero, mul_zero])
          refine ⟨hq0, ?_⟩
          have hcard := cardFactors_div_prime_add_one hn.1 hpprime hpn
          change ArithmeticFunction.cardFactors (n / p) < r
          apply Nat.lt_of_add_lt_add_right (n := 1)
          rw [hcard]
          simpa [Nat.succ_eq_add_one] using hn.2

theorem sublevel_hasNaturalDensity_zero_of_cardFactors_div_prime_lower
    (f : ℕ → ℝ)
    (hlower : ∀ {n p : ℕ}, n ≠ 0 → p.Prime → p ∣ n →
      (ArithmeticFunction.cardFactors n : ℝ) / p ≤ f n)
    (C : ℝ) :
    Erdos459.has_natural_density {n : ℕ | n ≠ 0 ∧ f n ≤ C} 0 := by
  apply naturalDensity_zero_of_primePrefix_covers
  intro M
  obtain ⟨R, hR⟩ := exists_nat_gt (max C 0 * (M : ℝ))
  refine ⟨omegaLow R, omegaLow_hasNaturalDensity_zero R, ?_⟩
  intro n hn
  by_cases hav : ∀ p ∈ primePrefix M, ¬ p ∣ n
  · exact Or.inl hav
  · by_cases hlow : n ∈ omegaLow R
    · exact Or.inr hlow
    · exfalso
      push Not at hav
      obtain ⟨p, hpS, hpn⟩ := hav
      have hpprime : p.Prime := (Finset.mem_filter.mp hpS).2
      have hpM : p < M := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
      have hOmega : R ≤ ArithmeticFunction.cardFactors n := by
        have : ¬ ArithmeticFunction.cardFactors n < R := by
          intro hlt
          exact hlow ⟨hn.1, hlt⟩
        omega
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      have hCp : C * (p : ℝ) < (ArithmeticFunction.cardFactors n : ℝ) := by
        calc
          C * (p : ℝ) ≤ max C 0 * (p : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg p)
          _ ≤ max C 0 * (M : ℝ) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpM.le)
              (le_max_right C 0)
          _ < (R : ℕ) := hR
          _ ≤ (ArithmeticFunction.cardFactors n : ℕ) := by exact_mod_cast hOmega
      have hClower : C < (ArithmeticFunction.cardFactors n : ℝ) / p :=
        (lt_div_iff₀ hp0).2 hCp
      exact (not_lt_of_ge hn.2) (hClower.trans_le (hlower hn.1 hpprime hpn))

/-- Combining Tao's comparison with `τ(n / p) ≥ Ω(n)`. -/
lemma cardFactors_div_prime_le_G {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpn : p ∣ n) :
    (ArithmeticFunction.cardFactors n : ℝ) / p ≤ G n := by
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc
    (ArithmeticFunction.cardFactors n : ℝ) / p ≤
        ((n / p).divisors.card : ℝ) / p := by
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast cardFactors_le_card_divisors_div_prime hn hp hpn) hpR
    _ ≤ G n := tao_lower_bound hn hp.one_lt hpn

lemma zeroSingleton_hasNaturalDensity_zero :
    Erdos459.has_natural_density ({0} : Set ℕ) 0 := by
  change Erdos459.has_natural_density {n : ℕ | n = 0} 0
  refine squeeze_zero_norm' (a := fun n : ℕ => 1 / (n : ℝ)) ?_ ?_
  · norm_num [Finset.filter_eq']
    exact ⟨1, fun n hn ↦ by rw [if_pos (by omega)]; norm_num⟩
  · exact tendsto_one_div_atTop_nhds_zero_nat

/-- Every fixed sublevel set of `G` has natural density zero. -/
theorem G_sublevel_hasNaturalDensity_zero (C : ℝ) :
    Erdos459.has_natural_density {n : ℕ | G n ≤ C} 0 := by
  let B : Set ℕ := {n : ℕ | n ≠ 0 ∧ G n ≤ C}
  have hB : Erdos459.has_natural_density B 0 :=
    sublevel_hasNaturalDensity_zero_of_cardFactors_div_prime_lower
      G cardFactors_div_prime_le_G C
  apply naturalDensity_zero_mono
    (B := B ∪ ({0} : Set ℕ))
  · intro n hn
    by_cases hn0 : n = 0
    · exact Or.inr (by simp [hn0])
    · exact Or.inl ⟨hn0, hn⟩
  · exact naturalDensity_zero_union hB zeroSingleton_hasNaturalDensity_zero

lemma hasDensity_of_hasNaturalDensity (S : Set ℕ) (d : ℝ)
    (h : Erdos459.has_natural_density S d) : S.HasDensity d := by
  classical
  rw [Set.HasDensity]
  rw [Erdos459.has_natural_density] at h
  exact h.congr' (Filter.Eventually.of_forall fun n ↦ by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter,
      Set.ncard_Iio_nat]
    have hcard : (S ∩ Set.Iio n).ncard =
        ((Finset.range n).filter fun m ↦ m ∈ S).card := by
      rw [Set.ncard_eq_toFinset_card _
        ((Set.finite_Iio n).subset Set.inter_subset_right)]
      congr 1
      ext m
      simp [and_comm]
    rw [hcard])

lemma hasDensity_one_of_compl_ratio_tendsto_zero (S : Set ℕ)
    (h : Tendsto
      (fun N : ℕ ↦ (((Sᶜ ∩ Set.Iio N).ncard : ℕ) : ℝ) / N)
      atTop (nhds 0)) :
    S.HasDensity 1 := by
  rw [Set.HasDensity]
  have ht : Tendsto
      (fun N : ℕ ↦ (1 : ℝ) - (((Sᶜ ∩ Set.Iio N).ncard : ℕ) : ℝ) / N)
      atTop (nhds ((1 : ℝ) - 0)) := tendsto_const_nhds.sub h
  simpa only [sub_zero] using ht.congr' (by
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter,
      Set.ncard_Iio_nat]
    have hdisj : Disjoint (S ∩ Set.Iio N) (Sᶜ ∩ Set.Iio N) := by
      exact Set.disjoint_left.mpr fun x hxS hxC ↦ hxC.1 hxS.1
    have hunion : (S ∩ Set.Iio N) ∪ (Sᶜ ∩ Set.Iio N) = Set.Iio N := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    have hcard : (S ∩ Set.Iio N).ncard + (Sᶜ ∩ Set.Iio N).ncard = N := by
      rw [← Set.ncard_union_eq hdisj, hunion]
      simp
    have hcardR : ((S ∩ Set.Iio N).ncard : ℝ) +
        ((Sᶜ ∩ Set.Iio N).ncard : ℝ) = (N : ℝ) := by
      exact_mod_cast hcard
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    linarith [hcardR])

/-- The affirmative answer to the first question of Problem 673. -/
theorem G_tendsToInfinityAlmostAll : TendsToInfinityAlmostAll G := by
  intro C
  let B : Set ℕ := {n : ℕ | G n ≤ C}
  have hBnat : Erdos459.has_natural_density B 0 :=
    G_sublevel_hasNaturalDensity_zero C
  have hB : B.HasDensity 0 := hasDensity_of_hasNaturalDensity B 0 hBnat
  apply hasDensity_one_of_compl_ratio_tendsto_zero
  have hBt : Tendsto
      (fun N : ℕ ↦ (((B ∩ Set.Iio N).ncard : ℕ) : ℝ) / N)
      atTop (nhds 0) := by
    rw [Set.HasDensity] at hB
    simpa only [Set.partialDensity, Set.inter_univ, Set.univ_inter,
      Set.ncard_Iio_nat] using hB
  have hset : ({n : ℕ | C < G n}ᶜ : Set ℕ) = B := by
    ext n
    change (¬ C < G n) ↔ G n ≤ C
    exact not_lt
  simpa only [hset] using hBt

/-- The deficit between the divisor count and `G` is nonnegative. -/
lemma G_deficit_nonneg (n : ℕ) :
    0 ≤ (n.divisors.card : ℝ) - G n :=
  sub_nonneg.mpr (G_le_card_divisors n)

/-- The two elementary deficit bounds, combined geometrically.  This is the
pointwise estimate used by the fractional-moment argument in
`Erdos673Mean`. -/
lemma G_deficit_le_weighted_sqrtTau (n : ℕ) :
    (n.divisors.card : ℝ) - G n ≤
      Erdos673Mean.sqrtTau n * Real.sqrt (1 + Real.log (n : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    have hG0 : G 0 = 0 :=
      le_antisymm (by simpa using G_le_card_divisors 0) (G_nonneg 0)
    simp [hG0, Erdos673Mean.sqrtTau]
  · let D : ℝ := (n.divisors.card : ℝ) - G n
    let L : ℝ := 1 + Real.log (n : ℝ)
    have hD0 : 0 ≤ D := G_deficit_nonneg n
    have hDtau : D ≤ (n.divisors.card : ℝ) := by
      dsimp [D]
      linarith [G_nonneg n]
    have hDL : D ≤ L := by
      simpa only [D, L] using logarithmic_deficit_bound hn
    have hsq : D ^ 2 ≤ (n.divisors.card : ℝ) * L := by
      simpa only [pow_two] using
        mul_le_mul hDtau hDL hD0 (Nat.cast_nonneg n.divisors.card)
    calc
      D ≤ Real.sqrt ((n.divisors.card : ℝ) * L) :=
        Real.le_sqrt_of_sq_le hsq
      _ = Real.sqrt (n.divisors.card : ℝ) * Real.sqrt L := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n.divisors.card)]
      _ = Erdos673Mean.sqrtTau n *
          Real.sqrt (1 + Real.log (n : ℝ)) := by
        rfl

/-- The asymptotic formula requested in Problem 673:
`∑_{n ≤ X} G(n) ∼ X log X`. -/
theorem GSum_isEquivalent :
    (fun X : ℕ ↦ GSum X) ~[atTop]
      (fun X : ℕ ↦ (X : ℝ) * Real.log X) := by
  simpa only [GSum, Erdos673Mean.statisticSum,
      HalberstamScratch.partialSum] using
    Erdos673Mean.statisticSum_isEquivalent_of_weighted_sqrtTau_deficit
      G G_deficit_nonneg G_deficit_le_weighted_sqrtTau

/-- Erdős's ``easy'' consequence: the mean value of `G` tends to infinity. -/
theorem G_average_tendsto_atTop :
    Tendsto (fun X : ℕ ↦ GSum X / (X : ℝ)) atTop atTop := by
  have hdiv :
      (fun X : ℕ ↦ GSum X / (X : ℝ)) ~[atTop]
        (fun X : ℕ ↦ ((X : ℝ) * Real.log X) / (X : ℝ)) :=
    GSum_isEquivalent.div
      (Asymptotics.IsEquivalent.refl :
        (fun X : ℕ ↦ (X : ℝ)) ~[atTop] (fun X : ℕ ↦ (X : ℝ)))
  have hcancel :
      (fun X : ℕ ↦ ((X : ℝ) * Real.log X) / (X : ℝ)) =ᶠ[atTop]
        (fun X : ℕ ↦ Real.log X) := by
    filter_upwards [eventually_gt_atTop 0] with X hX
    field_simp
  have havg := hdiv.congr_right hcancel
  exact havg.symm.tendsto_atTop tendsto_log_coe_at_top

/-- Complete formal resolution of Erdős Problem 673: `G(n)` tends to infinity
on a set of natural density one, and its summatory function has leading term
`X log X`. -/
theorem erdos_673 :
    TendsToInfinityAlmostAll G ∧
      (fun X : ℕ ↦ GSum X) ~[atTop]
        (fun X : ℕ ↦ (X : ℝ) * Real.log X) ∧
      Tendsto (fun X : ℕ ↦ GSum X / (X : ℝ)) atTop atTop :=
  ⟨G_tendsToInfinityAlmostAll, GSum_isEquivalent,
    G_average_tendsto_atTop⟩

end

end

#print axioms erdos_673
-- 'Erdos673.erdos_673' depends on axioms: [propext, Classical.choice, Quot.sound]

end Erdos673
